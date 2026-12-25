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
s 2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
= 12 5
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
imp 24 7"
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
s 286
= 287 465
imp 466 83
all 467
imp 468 83
= 59 465
imp 470 83
all 471
imp 472 83
= 1 465
imp 297 474
imp 473 475
all 476
imp 477 83
imp 469 478
imp 479 83
hyp
intro 481
= 8 51
imp 483 83
all 484
imp 485 83
imp 473 83
imp 486 487
imp 291 488
all 489
s 465
+ 491 1
* 286 286
= 492 493
imp 494 83
all 495
imp 496 83
= 492 230
imp 498 83
all 499
imp 500 83
imp 189 487
imp 291 502
all 503
imp 504 480
imp 501 505
imp 469 506
spec 463 465 481
spec 507 51 508
+ 286 51
= 510 465
spec 467 51 481
= 510 1
+ 51 51
+ 51 514
= 465 1
+ 514 51
+ 514 1
+ 51 207
= 518 519
+ 51 5
+ 521 1
+ 51 8
= 522 523
all 524
spec 23 51 481
spec 525 51 526
spec 520 51 527
s 514
= 1 517
= 517 1
+ 514 0
s 532
= 533 178
add0 514
law 535
refl 533
law 537
subst 534 532 514 536 538
addS 514 0
law 540
subst 531 533 529 539 541
refl 517
law 543
subst 530 517 529 542 544
= 465 178
= 1 514
= 514 1
+ 51 0
s 549
= 550 178
add0 51
law 552
refl 550
law 554
subst 551 549 51 553 555
addS 51 0
law 557
subst 548 550 286 556 558
refl 514
law 560
subst 547 514 286 559 561
refl 465
law 563
subst 546 286 514 562 564
subst 516 529 517 545 565
subst 516 517 515 528 566
subst 474 465 515 567 564
+ 1 51
= 510 569
refl 510
law 571
subst 570 286 514 562 572
subst 513 517 515 528 573
subst 513 515 465 568 574
mp 511 512 575
intro 576
mp 469 509 577
+ 491 0
= 579 493
spec 495 0 481
= 579 1
+ 51 515
= 1 493
= 493 1
* 514 514
= 586 1
+ 514 514
spec 520 514 527
* 51 514
+ 590 590
= 591 1
+ 514 590
= 593 518
= 590 1
+ 208 208
= 596 1
+ 51 208
= 598 207
spec 56 51 481
refl 598
law 601
subst 599 208 51 600 602
+ 1 208
= 596 604
refl 596
law 606
subst 605 208 51 600 607
subst 597 598 514 603 608
* 51 207
+ 208 55
= 610 611
* 51 8
* 51 5
+ 614 55
= 613 615
all 616
spec 74 51 481
spec 617 51 618
spec 612 51 619
subst 595 596 514 609 620
refl 593
law 622
subst 594 590 514 621 623
+ 1 590
= 591 625
refl 591
law 627
subst 626 590 514 621 628
subst 592 593 588 624 629
* 514 1
+ 55 55
= 631 632
* 521 1
+ 55 59
= 634 635
all 636
spec 80 51 481
spec 637 51 638
spec 633 514 639
subst 587 591 588 630 640
subst 587 588 583 589 641
* 514 286
= 643 631
refl 643
law 645
subst 644 286 514 562 646
* 1 286
= 493 648
refl 493
law 650
subst 649 286 514 562 651
subst 585 643 586 647 652
subst 585 586 583 642 653
subst 584 493 583 654 651
+ 583 0
add0 583
law 657
+ 1 0
= 579 659
= 491 1
+ 515 51
= 662 1
+ 51 517
= 664 207
refl 664
law 666
subst 665 517 515 528 667
+ 515 1
+ 51 518
= 669 670
spec 525 514 526
spec 671 51 672
subst 663 664 583 668 673
s 515
= 1 662
+ 515 0
s 677
= 678 178
add0 515
law 680
refl 678
law 682
subst 679 677 515 681 683
addS 515 0
law 685
subst 663 678 675 684 686
refl 662
law 688
subst 676 662 675 687 689
= 491 178
refl 491
law 692
subst 691 465 515 567 693
subst 661 675 662 690 694
subst 661 662 583 674 695
refl 579
law 697
subst 660 491 583 696 698
subst 582 656 583 658 699
subst 582 583 493 655 700
mp 580 581 701
intro 702
mp 497 578 703
= 287 51
imp 705 83
all 706
imp 707 83
spec 166 51 481
imp 102 291
imp 314 710
all 711
spec 119 286 481
spec 712 1 713
spec 711 51 714
mp 291 715 481
mp 486 716 481
mp 708 709 717
intro 718
intro 719
intro 720
gen 721
mp 490 704 722
mp 480 482 723
intro 724
= 236 121
imp 726 83
all 727
imp 728 83
= 321 230
imp 730 83
all 731
imp 732 83
imp 733 83
imp 729 734
imp 735 83
imp 736 102
all 737
imp 738 449
imp 291 739
all 740
imp 741 83
imp 314 742
imp 743 83
imp 459 744
imp 744 459
imp 746 83
imp 745 747
spec 443 5 481
mp 746 481 481
intro 750
intro 751
mp 748 749 752
intro 753
dne 754
mp 314 481 481
= 8 106
imp 757 83
all 758
imp 759 83
= 59 121
imp 761 83
all 762
imp 763 83
imp 764 83
imp 760 765
imp 291 766
spec 767 1 481
mp 291 768 481
= 418 5
imp 770 83
all 771
imp 772 83
imp 773 83
imp 774 760
spec 225 5 481
spec 775 1 776
imp 736 83
all 778
spec 278 17 481
= 321 121
imp 781 83
all 782
imp 783 83
spec 166 106 481
* 256 256
+ 786 1
= 787 121
imp 788 83
all 789
imp 790 83
= 321 786
imp 792 83
all 793
imp 794 83
v n5
s 796
+ 797 1
* 320 320
= 798 799
imp 800 83
all 801
imp 802 83
+ 799 1
= 804 5
imp 805 83
all 806
imp 807 83
= 798 5
imp 809 83
all 810
imp 811 83
imp 808 812
imp 803 813
v n6
s 815
+ 816 1
= 817 17
imp 818 83
all 819
imp 820 83
= 817 5
imp 822 83
all 823
imp 824 83
imp 102 825
imp 821 826
all 827
* 153 153
spec 119 256 481
spec 828 829 830
spec 814 106 831
mp 795 832 481
= 787 227
imp 834 83
all 835
imp 836 83
= 804 408
imp 838 83
all 839
imp 840 83
= 409 5
imp 842 83
all 843
imp 844 83
imp 845 808
imp 841 846
* 797 797
+ 848 1
= 849 17
imp 850 83
all 851
imp 852 83
= 849 5
imp 854 83
all 855
imp 856 83
imp 102 857
imp 853 858
all 859
* 1 1
spec 119 829 481
spec 860 861 862
spec 847 106 863
= 321 17
imp 865 83
all 866
imp 867 83
= 321 5
imp 869 83
all 870
imp 871 83
= 804 69
imp 873 83
all 874
imp 875 83
imp 872 876
imp 868 877
= 798 106
imp 879 83
all 880
imp 881 83
* 797 17
+ 883 1
= 884 142
imp 885 83
all 886
imp 887 83
imp 102 888
imp 882 889
all 890
= 817 106
imp 892 83
all 893
imp 894 83
* 816 17
+ 896 1
= 897 142
imp 898 83
all 899
imp 900 83
imp 102 901
imp 895 902
all 903
all 904
spec 151 153 481
spec 905 1 906
spec 891 153 907
spec 878 1 908
= 418 17
imp 910 83
all 911
imp 912 83
imp 115 872
imp 325 914
= 798 17
imp 916 83
all 917
imp 918 83
imp 102 812
imp 919 920
all 921
spec 119 153 481
spec 922 5 923
spec 915 1 924
mp 913 925 481
= 236 796
imp 927 83
all 928
imp 929 83
= 798 230
imp 931 83
all 932
imp 933 83
imp 934 83
imp 930 935
imp 936 83
imp 937 115
spec 938 1 481
mp 736 939 481
mp 102 926 940
mp 773 909 941
mp 773 942 941
mp 837 864 943
mp 729 481 481
intro 945
intro 946
mp 735 481 947
intro 948
dne 949
mp 729 944 950
mp 791 833 951
mp 784 785 952
mp 83 481 953
intro 954
gen 955
mp 779 780 956
intro 957
dne 958
intro 959
mp 223 777 960
mp 189 769 961
mp 448 962 481
intro 963
intro 964
intro 965
gen 966
mp 741 756 967
intro 968
mp 744 755 969
intro 970
intro 971
intro 972
gen 973
gen 974
mp 464 725 975
intro 976
mp 291 481 481
intro 978
intro 979
mp 303 481 980
intro 981
dne 982
mp 291 481 983
imp 425 83
all 985
spec 278 5 481
= 287 106
imp 988 83
all 989
imp 990 83
= 1 106
imp 297 992
imp 764 993
all 994
imp 995 83
imp 991 996
imp 997 83
= 154 106
imp 999 83
all 1000
imp 1001 83
= 70 106
imp 1003 83
all 1004
imp 1005 83
* 106 1
= 1007 5
imp 1008 83
all 1009
imp 1010 83
imp 773 305
imp 991 1012
imp 1011 1013
spec 318 5 481
spec 1014 17 1015
mp 1006 1016 481
mp 314 1017 481
= 7 106
imp 1019 83
all 1020
imp 1021 83
= 418 153
imp 1023 83
all 1024
imp 1025 83
imp 171 773
imp 1026 1027
imp 102 872
imp 868 1029
all 1030
spec 119 6 481
spec 1031 178 1032
spec 1028 17 1033
= 418 6
imp 1035 83
all 1036
imp 1037 83
imp 115 1038
spec 160 5 481
spec 1039 1 1040
imp 736 115
spec 1042 1 481
mp 425 1043 481
mp 102 1041 1044
mp 158 1034 1045
= 7 121
imp 1047 83
all 1048
imp 1049 83
imp 736 1050
spec 354 17 481
mp 991 481 481
intro 1053
intro 1054
mp 997 481 1055
intro 1056
dne 1057
mp 991 1052 1058
spec 1051 1 1059
mp 425 1060 481
mp 1022 1046 1061
mp 1002 1018 1062
mp 998 1063 481
mp 83 481 1064
intro 1065
gen 1066
mp 986 987 1067
intro 1068
dne 1069
intro 1070
intro 1071
intro 1072
gen 1073
mp 435 984 1074
intro 1075
intro 1076
mp 439 481 1077
spec 406 1 481
mp 291 1079 481
mp 305 1080 481
imp 937 102
all 1082
imp 1083 765
imp 291 1084
spec 1085 1 481
= 51 1
imp 1087 83
imp 1088 291
imp 384 1089
spec 195 51 481
spec 1090 1 1091
= 0 1
imp 1093 83
imp 1094 384
imp 91 1095
spec 195 0 481
spec 1096 1 1097
spec 91 1 481
mp 91 1098 1099
= 17 0
imp 1101 83
spec 379 1 481
spec 378 17 1103
= 64 17
spec 446 5 481
* 5 17
= 1107 1
= 1 69
* 1 17
= 70 1110
spec 66 5 481
spec 1111 1 1112
refl 59
law 1114
subst 1109 59 64 1113 1115
subst 1108 59 17 481 1116
mp 1105 1106 1117
intro 1118
mp 448 1104 1119
= 0 17
= 207 106
imp 1122 83
all 1123
imp 1124 83
imp 384 1094
spec 174 0 481
spec 1126 17 1127
= 207 286
imp 1129 83
all 1130
imp 1131 83
imp 291 384
imp 1132 1133
imp 102 384
imp 329 1135
all 1136
spec 119 51 481
spec 1137 286 1138
spec 1134 17 1139
spec 96 51 481
mp 1132 1140 1141
mp 991 1142 481
mp 1125 1128 1143
refl 17
law 1145
subst 992 17 0 481 1146
mp 1121 1144 1147
intro 1148
mp 1102 1120 1149
refl 0
law 1151
subst 176 0 1 481 1152
mp 176 1150 1153
intro 1154
mp 1094 1100 1155
mp 384 1092 1156
= 5 17
= 17 1
imp 1159 83
imp 773 1160
spec 174 5 481
spec 1161 17 1162
mp 1002 1163 481
= 70 17
refl 1
law 1166
subst 298 1 51 481 1167
spec 53 5 481
subst 1165 51 1 1168 1169
subst 1109 59 5 1170 1115
subst 1159 59 17 481 1171
mp 1158 1164 1172
intro 1173
refl 51
law 1175
subst 296 51 1 481 1176
mp 296 1174 1177
intro 1178
mp 1088 1157 1179
mp 291 1086 1180
= 409 121
imp 1182 83
all 1183
imp 1184 83
* 106 106
+ 1186 1
= 1187 796
imp 1188 83
all 1189
imp 1190 83
imp 1191 938
= 409 815
imp 1193 83
all 1194
imp 1195 83
= 236 815
imp 1197 83
all 1198
imp 1199 83
= 817 230
imp 1201 83
all 1202
imp 1203 83
imp 1204 83
imp 1200 1205
imp 1206 83
imp 1207 102
imp 1196 1208
all 1209
spec 429 106 481
spec 1210 5 1211
spec 1192 1 1212
* 106 17
+ 1214 1
= 1215 121
imp 1216 83
all 1217
imp 1218 83
= 409 1214
imp 1220 83
all 1221
imp 1222 83
* 121 106
= 1187 1224
imp 1225 83
all 1226
imp 1227 83
+ 1224 1
= 1229 5
imp 1230 83
all 1231
imp 1232 83
= 1187 5
imp 1234 83
all 1235
imp 1236 83
imp 1233 1237
imp 1228 1238
* 121 121
+ 1240 1
= 1241 17
imp 1242 83
all 1243
imp 1244 83
= 1241 5
imp 1246 83
all 1247
imp 1248 83
imp 102 1249
imp 1245 1250
all 1251
spec 119 227 481
spec 1252 69 1253
spec 1239 106 1254
= 25 17
imp 1256 83
all 1257
imp 1258 83
= 25 106
imp 1260 83
all 1261
imp 1262 83
= 107 121
imp 1264 83
all 1265
imp 1266 83
* 121 5
= 1187 1268
imp 1269 83
all 1270
imp 1271 83
imp 115 1272
imp 1267 1273
= 122 796
imp 1275 83
all 1276
imp 1277 83
* 796 5
= 141 1279
imp 1280 83
all 1281
imp 1282 83
imp 102 1283
imp 1278 1284
all 1285
+ 796 1
= 1287 106
imp 1288 83
all 1289
imp 1290 83
* 796 17
+ 1292 1
= 1293 142
imp 1294 83
all 1295
imp 1296 83
imp 102 1297
imp 1291 1298
all 1299
all 1300
spec 151 5 481
spec 1301 17 1302
spec 1286 5 1303
spec 1274 5 1304
imp 111 83
= 122 5
imp 1307 83
all 1308
imp 1309 83
imp 1310 83
= 8 121
imp 1312 83
all 1313
imp 1314 83
imp 1311 1315
spec 191 17 481
spec 1316 5 1317
mp 1306 1318 481
mp 1263 1305 1319
spec 86 5 481
mp 1259 1320 1321
mp 1223 1255 1322
= 69 106
= 1214 1
imp 1325 1233
spec 104 69 481
spec 1326 106 1327
mp 1324 1328 481
mp 1219 1323 1329
mp 1185 1213 1330
mp 736 1331 481
intro 1332
gen 1333
mp 738 1181 1334
mp 448 1335 1119
mp 83 481 1336
intro 1337
all 1042
spec 1085 5 481
mp 314 1340 481
= 1187 121
imp 1342 83
all 1343
imp 1344 83
= 1241 796
imp 1346 83
all 1347
imp 1348 83
imp 937 1310
imp 1349 1350
spec 1210 17 1211
spec 1351 1 1352
= 1187 1214
imp 1354 83
all 1355
imp 1356 83
= 1241 1224
imp 1358 83
all 1359
imp 1360 83
imp 1233 1249
imp 1361 1362
* 796 796
+ 1364 1
= 1365 17
imp 1366 83
all 1367
imp 1368 83
= 1365 5
imp 1370 83
all 1371
imp 1372 83
imp 102 1373
imp 1369 1374
all 1375
spec 119 408 481
spec 1376 69 1377
spec 1363 106 1378
= 107 106
imp 1380 83
all 1381
imp 1382 83
= 122 121
imp 1384 83
all 1385
imp 1386 83
= 1241 1268
imp 1388 83
all 1389
imp 1390 83
imp 1310 1391
imp 1387 1392
= 1287 796
imp 1394 83
all 1395
imp 1396 83
= 1293 1279
imp 1398 83
all 1399
imp 1400 83
imp 102 1401
imp 1397 1402
all 1403
+ 815 1
= 1405 106
imp 1406 83
all 1407
imp 1408 83
* 815 17
+ 1410 1
= 1411 142
imp 1412 83
all 1413
imp 1414 83
imp 102 1415
imp 1409 1416
all 1417
all 1418
spec 151 17 481
spec 1419 17 1420
spec 1404 17 1421
spec 1393 5 1422
spec 86 17 481
mp 1383 1423 1424
mp 111 1425 481
mp 1357 1379 1426
mp 1219 1427 1329
mp 1345 1353 1428
mp 736 1429 481
intro 1430
gen 1431
mp 1339 1341 1432
mp 1006 1433 481
mp 83 481 1434
intro 1435
mp 185 1338 1436
intro 1437
dne 1438
mp 83 481 1439
intro 1440
gen 1441
mp 294 481 1442
intro 1443
dne 1444
intro 1445
mp 219 481 481
intro 1447
intro 1448
mp 397 481 1449
intro 1450
dne 1451
mp 219 1446 1452
intro 1453
mp 397 481 980
intro 1455
dne 1456
mp 291 1454 1457
intro 1458
mp 398 481 481
intro 1460
intro 1461
mp 400 481 1462
intro 1463
dne 1464
mp 398 1459 1465
intro 1466
mp 295 481 481
intro 1468
intro 1469
mp 400 481 1470
intro 1471
dne 1472
mp 295 1467 1473
intro 1474
mp 401 1475 481
mp 83 481 1476
intro 1477
gen 1478
mp 403 1081 1479
intro 1480
dne 1481
intro 1482
dne 1483
intro 1484
mp 435 481 481
intro 1486
intro 1487
mp 437 481 1488
intro 1489
dne 1490
mp 435 1485 1491
intro 1492
mp 437 481 980
intro 1494
dne 1495
mp 291 1493 1496
intro 1497
mp 438 1498 481
intro 1499
mp 440 1078 1500
intro 1501
gen 1502
mp 444 977 1503
intro 1504
spec 225 1 481
spec 224 5 1506
= 418 106
imp 1508 83
all 1509
imp 1510 83
spec 166 17 481
+ 230 1
= 1513 106
imp 1514 83
all 1515
imp 1516 83
= 321 829
imp 1518 83
all 1519
imp 1520 83
+ 829 1
= 1522 5
imp 1523 83
all 1524
imp 1525 83
imp 1526 872
imp 1521 1527
* 178 178
spec 922 1529 923
spec 1528 17 1530
mp 422 481 481
intro 1532
intro 1533
mp 424 481 1534
intro 1535
dne 1536
mp 422 1531 1537
= 1513 408
imp 1539 83
all 1540
imp 1541 83
= 1522 1186
imp 1543 83
all 1544
imp 1545 83
imp 1237 1526
imp 1546 1547
= 787 17
imp 1549 83
all 1550
imp 1551 83
= 787 5
imp 1553 83
all 1554
imp 1555 83
imp 102 1556
imp 1552 1557
all 1558
spec 119 1529 481
spec 1559 227 1560
spec 1548 17 1561
= 1522 142
imp 1563 83
all 1564
imp 1565 83
imp 171 1566
imp 1002 1567
= 418 121
imp 1569 83
all 1570
imp 1571 83
* 256 17
+ 1573 1
= 1574 1268
imp 1575 83
all 1576
imp 1577 83
imp 102 1578
imp 1572 1579
all 1580
* 320 17
+ 1582 1
= 1583 142
imp 1584 83
all 1585
imp 1586 83
imp 102 1587
imp 325 1588
all 1589
all 1590
spec 151 178 481
spec 1591 5 1592
spec 1581 178 1593
spec 1568 5 1594
mp 219 1595 481
mp 219 1596 481
mp 1542 1562 1597
mp 413 1598 481
mp 1517 1538 1599
mp 1511 1512 1600
intro 1601
mp 396 1507 1602
intro 1603
intro 1604
gen 1605
gen 1606
gen 1607
mp 430 1505 1608
intro 1609
spec 367 1 481
mp 291 1611 481
mp 305 1612 481
imp 1022 83
imp 291 1614
imp 1615 83
imp 1616 83
imp 448 1617
imp 1618 83
imp 1619 83
all 1620
imp 1621 83
spec 1620 1 481
spec 378 5 1103
mp 295 1624 481
= 0 5
spec 1126 5 1127
spec 1134 5 1139
mp 1132 1628 1141
mp 314 1629 481
mp 329 1627 1630
refl 5
law 1632
subst 453 5 0 481 1633
mp 1626 1631 1634
intro 1635
mp 376 1625 1636
mp 176 1637 1153
intro 1638
mp 1094 1100 1639
mp 384 1092 1640
mp 296 481 1177
intro 1642
mp 1088 1641 1643
mp 291 481 1644
spec 195 1 481
spec 194 5 1646
spec 394 1 481
spec 393 5 1648
mp 295 1649 481
mp 376 1650 1636
mp 189 1647 1651
mp 356 1652 481
mp 219 1645 1653
intro 1654
mp 398 1468 1655
intro 1656
mp 401 1623 1657
intro 1658
intro 1659
mp 356 481 481
intro 1661
intro 1662
mp 358 481 1663
intro 1664
dne 1665
mp 356 1660 1666
intro 1667
mp 297 481 481
intro 1669
intro 1670
mp 358 481 1671
intro 1672
dne 1673
mp 297 1668 1674
intro 1675
mp 359 481 481
intro 1677
intro 1678
mp 361 481 1679
intro 1680
dne 1681
mp 359 1676 1682
intro 1683
mp 361 481 1470
intro 1685
dne 1686
mp 295 1684 1687
intro 1688
mp 362 1689 481
mp 1622 481 1690
intro 1691
gen 1692
mp 364 1613 1693
intro 1694
dne 1695
intro 1696
intro 1697
gen 1698
mp 407 1610 1699
intro 1700
+ 142 1
= 1702 17
imp 1703 83
all 1704
imp 1705 83
= 107 142
imp 1707 83
all 1708
imp 1709 83
= 122 140
imp 1711 83
all 1712
imp 1713 83
= 141 5
imp 1715 83
all 1716
imp 1717 83
imp 1718 1310
imp 1714 1719
= 1287 17
imp 1721 83
all 1722
imp 1723 83
= 1287 5
imp 1725 83
all 1726
imp 1727 83
imp 102 1728
imp 1724 1729
all 1730
spec 119 17 481
spec 1731 70 1732
spec 1720 5 1733
= 122 1268
imp 1735 83
all 1736
imp 1737 83
imp 384 1738
spec 390 17 481
spec 1739 1 1740
mp 176 481 1153
intro 1742
mp 1094 1100 1743
mp 384 1741 1744
mp 1710 1734 1745
= 142 1
imp 1747 1718
spec 104 70 481
spec 1748 5 1749
mp 280 1750 481
mp 1706 1746 1751
intro 1752
* 17 0
mul0 17
law 1755
= 142 1007
refl 70
law 1758
subst 1757 1 0 481 1759
subst 1747 1754 0 1756 1760
= 1 142
subst 1762 70 5 481 1759
subst 1159 70 0 1761 1763
mp 375 481 1764
intro 1765
mp 177 1753 1766
mp 111 481 1767
intro 1768
gen 1769
mp 282 481 1770
intro 1771
dne 1772
intro 1773
intro 1774
gen 1775
gen 1776
mp 395 1701 1777
intro 1778
* 17 51
+ 1780 1
= 1781 69
imp 1782 83
all 1783
imp 1784 83
= 25 1780
imp 1786 83
all 1787
imp 1788 83
* 106 51
= 107 1790
imp 1791 83
all 1792
imp 1793 83
+ 1790 1
= 1795 5
imp 1796 83
all 1797
imp 1798 83
imp 1799 115
imp 1794 1800
= 122 17
imp 1802 83
all 1803
imp 1804 83
imp 102 1310
imp 1805 1806
all 1807
* 5 51
spec 119 5 481
spec 1808 1809 1810
spec 1801 59 1811
= 5 1809
imp 1159 115
spec 104 5 481
spec 1814 1809 1815
= 1 1780
refl 1809
law 1818
subst 1817 1809 5 1169 1819
mp 1813 1816 1820
mp 1789 1812 1821
= 1795 142
imp 1823 83
all 1824
imp 1825 83
imp 384 1826
imp 1383 1827
= 141 1268
imp 1829 83
all 1830
imp 1831 83
imp 102 1832
imp 1387 1833
all 1834
spec 1301 5 1302
spec 1835 51 1836
spec 1828 1 1837
mp 1259 1838 1321
mp 384 1839 481
mp 1785 1822 1840
intro 1841
gen 1842
gen 1843
mp 391 1779 1844
intro 1845
spec 373 1 481
subst 295 5 0 481 481
mp 372 1847 1848
mp 176 481 1849
intro 1850
intro 1851
intro 1852
gen 1853
gen 1854
mp 380 1846 1855
intro 1856
spec 49 1 481
* 0 5
= 1 1859
refl 48
law 1861
subst 1860 48 5 481 1862
subst 1159 48 0 1858 1863
mp 375 481 1864
intro 1865
gen 1866
mp 371 481 1867
intro 1868
dne 1869
intro 1870
gen 1871
mp 374 1857 1872
intro 1873
imp 453 83
imp 1875 83
imp 297 1876
imp 1877 83
imp 1878 83
imp 448 1879
imp 1880 83
imp 1881 83
all 1882
imp 1883 83
spec 1882 1 481
mp 356 1669 481
intro 1886
mp 359 1468 1887
intro 1888
mp 362 1885 1889
intro 1890
mp 1884 481 1891
intro 1892
dne 1893
intro 1894
intro 1895
gen 1896
mp 301 978 1897
intro 1898
mp 304 481 1899
intro 1900
dne 1901
intro 1902
intro 1903
gen 1904
mp 368 1874 1905
intro 1906
imp 425 1022
imp 991 1908
spec 351 5 481
spec 1909 1 1910
mp 314 1911 481
mp 255 1912 481
intro 1913
gen 1914
intro 1915
gen 1916
mp 355 1907 1917
intro 1918
imp 115 83
imp 1920 1022
spec 221 5 481
spec 1921 1 1922
= 154 17
imp 1924 83
all 1925
imp 1926 83
spec 166 5 481
= 409 17
imp 1929 83
all 1930
imp 1931 83
= 154 408
imp 1933 83
all 1934
imp 1935 83
= 418 1186
imp 1937 83
all 1938
imp 1939 83
imp 1237 773
imp 1940 1941
spec 1031 227 1032
spec 1942 5 1943
spec 347 5 481
mp 314 1945 481
mp 1936 1944 1946
= 409 227
imp 1948 83
all 1949
imp 1950 83
= 1187 408
imp 1952 83
all 1953
imp 1954 83
imp 845 1237
imp 1955 1956
spec 1252 861 1253
spec 1957 5 1958
= 1187 69
imp 1960 83
all 1961
imp 1962 83
imp 115 1963
imp 111 1964
spec 1301 1 1302
spec 149 5 1966
spec 1965 1 1967
mp 102 1968 481
mp 102 1969 481
mp 1951 1959 1970
mp 248 481 481
intro 1972
intro 1973
mp 254 481 1974
intro 1975
dne 1976
mp 248 1971 1977
mp 1932 1947 1978
mp 1927 1928 1979
intro 1980
mp 185 1923 1981
intro 1982
intro 1983
gen 1984
gen 1985
mp 352 1919 1986
intro 1987
s 614
+ 1989 1
= 1990 227
imp 1991 83
all 1992
imp 1993 83
= 7 1989
imp 1995 83
all 1996
imp 1997 83
* 51 17
s 1999
= 154 2000
imp 2001 83
all 2002
imp 2003 83
+ 2000 1
= 2005 5
imp 2006 83
all 2007
imp 2008 83
imp 2009 171
imp 2004 2010
imp 102 773
imp 913 2012
all 2013
s 55
spec 119 178 481
spec 2014 2015 2016
spec 2011 861 2017
= 178 2015
= 6 1
imp 2020 171
spec 104 178 481
spec 2021 2015 2022
= 1 1989
= 1989 1
spec 15 1 481
spec 14 51 2026
+ 5 51
= 1 2028
= 2028 1
s 659
+ 5 0
s 2032
= 2033 178
add0 1
law 2035
refl 2031
law 2037
subst 2034 659 1 2036 2038
addS 1 0
law 2040
subst 2030 2031 178 2039 2041
refl 569
law 2043
subst 2029 569 178 2042 2044
= 1989 178
spec 56 1 481
refl 2015
law 2048
subst 2046 55 1 2047 2049
subst 2025 178 569 2045 2050
subst 2025 569 207 2027 2051
subst 2024 2015 207 2052 2049
subst 2020 569 207 2027 2045
subst 2020 207 2015 2053 2054
mp 2019 2023 2055
mp 1998 2018 2056
= 2005 408
imp 2058 83
all 2059
imp 2060 83
imp 845 2009
imp 2061 2062
* 51 106
s 2064
+ 2065 1
= 2066 17
imp 2067 83
all 2068
imp 2069 83
= 2066 5
imp 2071 83
all 2072
imp 2073 83
imp 102 2074
imp 2070 2075
all 2076
spec 119 2015 481
spec 2077 861 2078
spec 2063 861 2079
= 2005 69
imp 2081 83
all 2082
imp 2083 83
imp 102 2084
imp 329 2085
imp 314 2086
= 2005 142
imp 2088 83
all 2089
imp 2090 83
imp 102 2091
imp 329 2092
imp 991 2093
all 2094
all 2095
spec 341 51 481
spec 2096 1 2097
spec 2095 1 2098
spec 2087 1 2099
mp 291 2100 481
spec 1134 1 1139
mp 1132 2102 1141
mp 291 2103 481
mp 384 2101 2104
spec 86 1 481
mp 86 2105 2106
mp 1994 2080 2107
= 861 861
= 227 1
imp 2110 845
spec 104 861 481
spec 2111 861 2112
refl 861
law 2114
mp 2109 2113 2115
mp 240 2108 2116
mp 1994 2057 2117
intro 2118
gen 2119
mp 348 1988 2120
intro 2121
= 331 1582
imp 2123 83
all 2124
imp 2125 83
* 796 106
s 2127
+ 2128 1
* 797 106
= 2129 2130
imp 2131 83
all 2132
imp 2133 83
+ 2130 1
= 2135 5
imp 2136 83
all 2137
imp 2138 83
= 2129 5
imp 2140 83
all 2141
imp 2142 83
imp 2139 2143
imp 2134 2144
* 815 121
s 2146
+ 2147 1
= 2148 17
imp 2149 83
all 2150
imp 2151 83
= 2148 5
imp 2153 83
all 2154
imp 2155 83
imp 102 2156
imp 2152 2157
all 2158
* 256 5
s 142
spec 119 2161 481
spec 2159 2160 2162
spec 2145 70 2163
+ 140 51
+ 2165 1
= 2166 1582
imp 2167 83
all 2168
imp 2169 83
= 331 2165
imp 2171 83
all 2172
imp 2173 83
+ 2127 51
= 2129 2175
imp 2176 83
all 2177
imp 2178 83
+ 2175 1
= 2180 5
imp 2181 83
all 2182
imp 2183 83
imp 2184 2143
imp 2179 2185
+ 142 51
spec 2159 2187 2162
spec 2186 2160 2188
= 2161 2187
= 330 1
imp 2191 2143
spec 104 2161 481
spec 2192 2187 2193
* 5 106
+ 51 2195
= 1 2165
= 2165 1
+ 2195 51
* 17 121
+ 2200 1
+ 1 2200
= 2201 2202
spec 15 2195 481
spec 2203 51 2204
= 2165 569
* 121 1
* 1 121
= 2207 2208
spec 66 106 481
spec 2209 5 2210
refl 2187
law 2212
subst 2206 142 2195 2211 2213
subst 2198 2199 2196 2205 2214
subst 2197 2187 2196 2215 2213
s 2195
+ 2200 51
= 1 2218
= 2218 1
+ 2195 0
s 2221
+ 2200 0
s 2223
= 2224 178
add0 2195
law 2226
refl 2222
law 2228
subst 2225 2221 2195 2227 2229
addS 2195 0
law 2231
subst 2220 2222 2217 2230 2232
refl 2199
law 2234
subst 2219 2199 2217 2233 2235
= 330 178
refl 2161
law 2238
subst 2237 142 2195 2211 2239
subst 2191 2217 2199 2236 2240
subst 2191 2199 2196 2205 2241
subst 2191 2196 2187 2216 2242
mp 2190 2194 2243
mp 2174 2189 2244
+ 140 17
+ 2246 1
= 2247 1582
imp 2248 83
all 2249
imp 2250 83
= 2166 2246
imp 2252 83
all 2253
imp 2254 83
+ 2127 106
= 2180 2256
imp 2257 83
all 2258
imp 2259 83
+ 2256 1
= 2261 5
imp 2262 83
all 2263
imp 2264 83
imp 2265 2184
imp 2260 2266
+ 2146 51
+ 2268 1
= 2269 17
imp 2270 83
all 2271
imp 2272 83
= 2269 5
imp 2274 83
all 2275
imp 2276 83
imp 102 2277
imp 2273 2278
all 2279
+ 142 5
spec 119 2187 481
spec 2280 2281 2282
spec 2267 2160 2283
= 141 140
imp 2285 83
all 2286
imp 2287 83
+ 2127 1
= 2289 2127
imp 2290 83
all 2291
imp 2292 83
+ 2127 5
= 2180 2294
imp 2295 83
all 2296
imp 2297 83
imp 384 2298
imp 2293 2299
+ 2146 1
= 2301 2146
imp 2302 83
all 2303
imp 2304 83
+ 2146 17
+ 2306 1
+ 2146 5
= 2307 2308
imp 2309 83
all 2310
imp 2311 83
imp 102 2312
imp 2305 2313
all 2314
v n7
* 2316 796
+ 2317 1
= 2318 106
imp 2319 83
all 2320
imp 2321 83
+ 2317 17
+ 2323 1
= 2324 129
imp 2325 83
all 2326
imp 2327 83
imp 102 2328
imp 2322 2329
all 2330
all 2331
spec 138 142 481
spec 2332 142 2333
spec 2315 51 2334
spec 2300 5 2335
spec 86 142 481
mp 2288 2336 2337
mp 329 2338 481
mp 2255 2284 2339
= 2281 2160
= 2246 1
imp 2342 2265
spec 104 2281 481
spec 2343 2160 2344
+ 5 2195
= 1 1582
= 1582 1
+ 51 106
* 2349 5
+ 51 121
* 2351 17
= 2352 1
+ 614 142
+ 1999 140
= 2355 1
+ 5 142
+ 17 140
= 2358 25
refl 2357
law 2360
subst 2359 142 2195 2211 2361
+ 1 140
= 2355 2363
spec 56 5 481
refl 2354
law 2366
subst 2364 614 5 2365 2367
subst 2356 2357 2346 2362 2368
* 2351 1
+ 55 2207
= 2370 2371
spec 637 106 638
spec 2372 5 2373
subst 2353 2354 2346 2369 2374
= 1582 1110
= 320 1
+ 106 51
+ 1 121
= 122 2379
spec 15 106 481
spec 2380 51 2381
+ 121 51
= 1 2383
= 2383 1
+ 106 0
s 2386
+ 121 0
s 2388
= 2389 178
add0 106
law 2391
refl 2387
law 2393
subst 2390 2386 106 2392 2394
addS 106 0
law 2396
subst 2385 2387 256 2395 2397
refl 2378
law 2399
subst 2384 2378 256 2398 2400
subst 2377 2378 2349 2382 2401
refl 2160
law 2403
subst 2376 256 2349 2402 2404
subst 2348 2350 2346 2375 2405
subst 2347 2160 2346 2406 2404
+ 2195 5
spec 2203 5 2204
= 2246 42
refl 2281
law 2411
subst 2410 142 2195 2211 2412
subst 2342 2408 2346 2409 2413
subst 2342 2346 2160 2407 2414
mp 2341 2345 2415
mp 2251 2340 2416
mp 2170 2245 2417
mp 2126 2164 2418
= 798 121
imp 2420 83
all 2421
imp 2422 83
= 2135 1268
imp 2424 83
all 2425
imp 2426 83
imp 115 2427
imp 2423 2428
= 817 796
imp 2430 83
all 2431
imp 2432 83
= 897 1279
imp 2434 83
all 2435
imp 2436 83
imp 102 2437
imp 2433 2438
all 2439
s 2316
+ 2441 1
= 2442 106
imp 2443 83
all 2444
imp 2445 83
* 2441 17
+ 2447 1
= 2448 142
imp 2449 83
all 2450
imp 2451 83
imp 102 2452
imp 2446 2453
all 2454
all 2455
spec 151 256 481
spec 2456 17 2457
spec 2440 5 2458
spec 2429 1 2459
mp 325 2460 481
mp 102 2461 481
mp 1587 2419 2462
intro 2463
intro 2464
intro 2465
gen 2466
gen 2467
gen 2468
gen 2469
mp 342 2122 2470
intro 2471
= 17 51
imp 2473 83
imp 1160 305
imp 2474 2475
imp 1011 2476
spec 309 5 481
spec 2477 1 2478
mp 283 2479 481
= 51 5
imp 291 1088
spec 174 51 481
spec 2482 5 2483
mp 314 2484 481
subst 453 5 51 481 1633
mp 2481 2485 2486
intro 2487
mp 285 2480 2488
spec 1161 1 1162
mp 171 2490 481
mp 172 2489 2491
intro 2492
intro 2493
intro 2494
gen 2495
gen 2496
mp 319 2472 2497
intro 2498
mp 301 481 481
intro 2500
intro 2501
mp 303 481 2502
intro 2503
dne 2504
spec 300 5 2505
mp 283 2506 481
mp 285 2507 481
mp 98 481 2508
intro 2509
intro 2510
intro 2511
intro 2512
gen 2513
gen 2514
mp 310 2499 2515
intro 2516
= 236 153
imp 2518 83
all 2519
imp 2520 83
s 153
+ 2522 1
= 2523 230
imp 2524 83
all 2525
imp 2526 83
imp 2527 83
imp 2521 2528
imp 2529 83
imp 2530 83
all 2531
imp 2532 83
imp 278 2533
all 2534
= 236 0
imp 2536 83
all 2537
imp 2538 83
= 207 230
imp 2540 83
all 2541
imp 2542 83
imp 2543 83
imp 2539 2544
imp 2545 83
imp 2546 83
all 2547
imp 2548 83
ind 278
spec 2547 0 481
mp 215 2551 481
intro 2552
mp 2549 2550 2553
= 236 320
imp 2555 83
all 2556
imp 2557 83
s 320
+ 2559 1
= 2560 230
imp 2561 83
all 2562
imp 2563 83
imp 2564 83
imp 2558 2565
imp 2566 83
imp 2567 83
all 2568
imp 2569 83
imp 425 2570
spec 274 5 481
spec 2571 1 2572
mp 255 2573 481
mp 272 481 2574
intro 2575
gen 2576
mp 277 481 2577
intro 2578
dne 2579
intro 2580
gen 2581
mp 2535 2554 2582
mp 279 2517 2583
intro 2584
= 1513 153
imp 2586 83
all 2587
imp 2588 83
s 6
* 2590 2590
= 2523 2591
imp 2592 83
all 2593
imp 2594 83
imp 2595 83
imp 2589 2596
imp 2597 83
spec 270 178 481
* 2522 2522
= 7 2600
imp 2601 83
all 2602
imp 2603 83
imp 2604 83
imp 1526 2605
imp 2606 83
= 8 829
imp 2608 83
all 2609
imp 2610 83
= 230 1
imp 2611 2612
imp 1526 2613
spec 199 1529 481
spec 2614 6 2615
= 262 5
imp 2617 83
all 2618
imp 2619 83
imp 2620 83
= 8 256
imp 2622 83
all 2623
imp 2624 83
imp 2621 2625
spec 225 6 481
spec 2626 1529 2627
mp 2528 2628 481
mp 2589 2616 2629
mp 252 481 481
intro 2631
intro 2632
mp 254 481 2633
intro 2634
dne 2635
mp 252 2630 2636
spec 243 178 481
subst 2607 1529 6 2637 2638
mp 2598 2599 2639
intro 2640
mp 272 481 2641
intro 2642
spec 270 1 481
= 25 153
imp 2645 83
all 2646
imp 2647 83
imp 115 845
imp 413 2649
= 1187 17
imp 2651 83
all 2652
imp 2653 83
imp 102 1237
imp 2654 2655
all 2656
spec 119 861 481
spec 2657 5 2658
spec 2650 6 2659
mp 248 2660 1977
spec 96 5 481
mp 2648 2661 2662
mp 2521 481 2663
mp 2527 2664 481
intro 2665
mp 2530 2644 2666
intro 2667
mp 272 481 2668
intro 2669
mp 2528 2643 2670
intro 2671
dne 2672
intro 2673
gen 2674
gen 2675
mp 275 2585 2676
intro 2677
spec 86 861 481
mp 240 481 2679
spec 234 1 481
mp 234 2680 2681
intro 2682
gen 2683
mp 244 2678 2684
intro 2685
s 861
+ 1 1
+ 2687 2688
= 2689 1529
spec 232 2688 481
+ 5 5
+ 228 2692
= 2693 1
+ 1 861
+ 1 2695
+ 51 2696
= 1 230
* 207 207
* 521 521
= 2700 1
+ 207 2695
spec 525 1 526
spec 524 2695 2703
* 1 207
+ 610 2705
* 51 521
* 5 521
+ 2707 2708
= 2709 1
+ 207 2705
+ 521 2708
= 2712 522
= 2708 1
+ 52 861
+ 1809 227
+ 1 227
= 2716 2717
spec 53 1 481
refl 2715
law 2720
subst 2718 52 1 2719 2721
* 5 207
+ 1809 59
= 2723 2724
spec 74 1 481
spec 73 51 2726
spec 2725 1 2727
subst 2714 2715 2695 2722 2728
refl 2711
law 2730
subst 2713 2705 2695 2729 2731
+ 1 2708
= 2709 2733
= 2707 1
+ 208 614
= 2736 1
+ 51 55
+ 51 614
= 2739 207
refl 2738
law 2741
subst 2740 55 1 2047 2742
+ 1 614
= 2736 2744
refl 611
law 2746
subst 2745 208 51 600 2747
subst 2737 2738 207 2743 2748
spec 612 1 619
subst 2735 611 207 2749 2750
refl 2706
law 2752
subst 2734 610 207 2751 2753
subst 2710 2711 2702 2732 2754
spec 637 1 638
spec 636 207 2756
subst 2701 2706 2702 2755 2757
subst 2701 2702 2697 2704 2758
* 207 178
* 521 6
= 2761 634
refl 2760
law 2763
subst 2762 178 207 2054 2764
* 1 6
= 230 2766
refl 1529
law 2768
subst 2767 178 207 2054 2769
subst 2612 2760 2699 2765 2770
subst 2612 2699 2697 2759 2771
subst 2698 1529 2697 2772 2769
+ 51 861
+ 2774 2688
+ 51 227
+ 2776 2692
= 2777 1
+ 861 2688
+ 51 2779
+ 227 2692
+ 51 2781
= 2782 207
= 2781 1
+ 861 1
+ 1 2785
+ 227 5
+ 5 2787
= 2788 8
= 236 2717
spec 15 861 481
spec 2790 1 2791
refl 2786
law 2793
subst 2789 2785 2695 2792 2794
+ 227 8
+ 5 236
= 2796 2797
+ 408 8
+ 5 409
= 2799 2800
all 2801
spec 34 861 481
spec 2802 1 2803
spec 2798 1 2804
subst 2784 2786 2696 2795 2805
refl 2780
law 2807
subst 2783 2779 2696 2806 2808
+ 2776 1
+ 51 236
= 2810 2811
spec 525 861 526
spec 2812 2688 2813
subst 2778 2780 2697 2809 2814
+ 1 2692
= 2693 2816
= 228 1
+ 861 51
spec 2790 51 2791
+ 227 51
= 1 2821
= 2821 1
+ 861 0
s 2824
+ 227 0
s 2826
= 2827 178
add0 861
law 2829
refl 2825
law 2831
subst 2828 2824 861 2830 2832
addS 861 0
law 2834
subst 2823 2825 2687 2833 2835
refl 2819
law 2837
subst 2822 2819 2687 2836 2838
subst 2818 2819 2774 2820 2839
refl 2689
law 2841
subst 2817 2687 2774 2840 2842
subst 2694 2775 2697 2815 2843
subst 2694 2697 1529 2773 2844
mp 2690 2691 2845
intro 2846
gen 2847
mp 235 2686 2848
intro 2849
imp 189 83
spec 221 1 481
spec 220 5 2852
mp 2851 2853 481
mp 171 481 2854
intro 2855
dne 2856
intro 2857
gen 2858
gen 2859
mp 226 2850 2860
intro 2861
imp 1920 760
spec 191 5 481
spec 2863 1 2864
mp 185 2865 481
mp 189 1647 2866
spec 1814 1 1815
subst 298 1 5 481 1167
mp 98 2868 2869
mp 102 481 2870
intro 2871
mp 356 2867 2872
intro 2873
gen 2874
gen 2875
mp 222 2862 2876
intro 2877
+ 201 0
= 2879 0
spec 204 0 481
= 2879 1
+ 0 0
add0 0
law 2884
= 2879 659
mul0 0
law 2887
refl 2879
law 2889
subst 2886 201 0 2888 2890
subst 2882 2883 0 2885 2891
mp 2880 2881 2892
intro 2893
mp 206 481 2894
= 549 208
spec 210 0 481
= 549 1
= 1 208
refl 208
law 2900
subst 2899 208 51 600 2901
subst 2898 51 208 2902 553
mp 2896 2897 2903
intro 2904
mp 212 2895 2905
intro 2906
mp 215 2878 2907
intro 2908
spec 1031 1 1032
spec 2013 5 2910
imp 1160 773
imp 115 2912
spec 195 5 481
spec 2913 1 2914
mp 102 2915 481
mp 172 2916 481
mp 171 2911 2917
mp 189 2918 481
mp 1927 1928 2919
intro 2920
dne 2921
intro 2922
intro 2923
gen 2924
gen 2925
mp 200 2909 2926
intro 2927
spec 183 1 481
mp 177 2929 481
spec 323 1 481
+ 320 5
= 2932 1
= 1 127
refl 129
law 2935
subst 2934 129 17 481 2936
subst 992 17 129 2937 1146
= 2932 122
subst 453 5 178 481 1633
+ 1 106
+ 51 2941
+ 106 178
+ 121 6
= 1 2944
= 2944 1
+ 106 207
+ 121 521
= 2948 1
+ 51 107
+ 121 5
+ 51 2951
= 2952 207
spec 2380 1 2381
refl 2950
law 2955
subst 2953 107 2941 2954 2956
+ 121 207
+ 51 122
= 2958 2959
+ 796 8
+ 5 1287
= 2961 2962
all 2963
spec 34 106 481
spec 2964 51 2965
spec 2960 1 2966
subst 2949 2950 2942 2957 2967
= 2944 122
refl 2943
law 2970
subst 2969 178 207 2054 2971
subst 2946 2947 2942 2968 2972
subst 2945 2943 2942 2973 2971
+ 2349 1
+ 2351 5
= 2976 1
+ 2351 1
= 2978 2959
spec 525 106 526
spec 2979 1 2980
subst 2977 2950 2942 2957 2981
= 2932 13
refl 418
law 2984
subst 2983 256 2349 2402 2985
subst 2933 2975 2942 2982 2986
subst 2933 2942 2943 2974 2987
subst 2939 178 5 2940 2988
subst 2933 129 17 2938 2989
mp 910 2931 2990
intro 2991
mp 325 481 2992
intro 2993
gen 2994
mp 181 2930 2995
intro 2996
dne 2997
mp 913 481 2998
intro 2999
= 106 1
= 106 107
subst 298 1 0 481 1167
= 1 2386
+ 17 0
add0 17
law 3006
refl 3005
law 3008
subst 3004 3005 17 3007 3009
subst 3002 0 1 3003 3010
subst 3001 25 5 481 3011
mp 37 481 3012
intro 3013
dne 3014
mp 913 481 3015
intro 3016
mp 177 3000 3017
intro 3018
dne 3019
mp 913 481 3020
intro 3021
gen 3022
mp 101 481 3023
intro 3024
dne 3025
intro 3026
intro 3027
gen 3028
gen 3029
mp 196 2928 3030
intro 3031
= 8 153
imp 3033 83
all 3034
imp 3035 83
imp 223 3036
all 3037
imp 191 3038
all 3039
imp 91 83
= 8 0
imp 3042 83
all 3043
imp 3044 83
imp 3041 3045
all 3046
ind 191
mp 91 481 1099
intro 3049
dne 3050
intro 3051
gen 3052
mp 3047 3048 3053
= 25 256
imp 3055 83
all 3056
imp 3057 83
= 8 320
imp 3059 83
all 3060
imp 3061 83
spec 160 1 481
spec 159 17 3063
spec 1316 1 481
= 321 6
imp 3066 83
all 3067
imp 3068 83
imp 1310 3069
spec 160 17 481
spec 3070 1 3071
mp 115 3072 481
subst 872 178 5 2940 3073
mp 913 481 3074
intro 3075
mp 1920 3065 3076
mp 760 3064 3077
subst 3062 178 5 2940 3078
mp 3058 481 3079
intro 3080
gen 3081
mp 181 2930 3082
intro 3083
dne 3084
mp 3036 481 3085
intro 3086
spec 91 6 481
subst 2625 0 1 3003 3088
mp 3036 481 3089
intro 3090
mp 177 3087 3091
intro 3092
dne 3093
intro 3094
gen 3095
intro 3096
gen 3097
mp 3040 3054 3098
mp 192 3032 3099
intro 3100
= 178 0
imp 3102 83
= 6 178
imp 3104 83
all 3105
imp 3106 83
imp 3103 3107
imp 183 3108
all 3109
= 0 0
imp 3111 83
= 0 178
imp 3113 83
all 3114
imp 3115 83
imp 3112 3116
ind 183
mp 3111 481 1152
intro 3119
dne 3120
intro 3121
mp 3117 3118 3122
= 178 178
spec 3105 1 481
refl 178
law 3126
mp 3124 3125 3127
intro 3128
intro 3129
intro 3130
gen 3131
mp 3110 3123 3132
mp 184 3101 3133
intro 3134
mp 171 2911 481
spec 104 1 481
spec 103 5 3137
subst 453 5 1 481 1633
mp 298 3138 3139
mp 189 3136 3140
mp 1927 1928 3141
intro 3142
intro 3143
gen 3144
gen 3145
mp 175 3135 3146
intro 3147
nz 1
law 3149
+ 5 178
= 3151 2032
+ 1 6
= 3153 659
= 6 0
imp 3154 3155
+ 1 153
= 3157 13
= 153 5
imp 3158 3159
all 3160
spec 46 178 481
spec 3161 0 3162
spec 3156 5 3163
+ 17 6
= 3165 1
+ 153 5
= 3167 1
= 1 3005
add0 5
law 3170
refl 2032
law 3172
subst 3169 2032 5 3171 3173
subst 3168 5 2032 3174 481
+ 51 13
= 1 3167
+ 51 17
+ 3178 5
= 3179 1
+ 51 18
= 3181 207
= 25 42
spec 15 5 481
spec 3183 1 3184
refl 523
law 3186
subst 3182 8 13 3185 3187
+ 3178 1
+ 51 25
= 3189 3190
spec 525 5 526
spec 3191 1 3192
subst 3180 523 3176 3188 3193
= 3167 13
= 153 1
spec 3183 51 3184
+ 17 51
= 1 3198
= 3198 1
s 3005
= 3201 178
refl 2033
law 3203
subst 3202 2032 5 3171 3204
addS 5 0
law 3206
subst 3200 2033 6 3205 3207
refl 2028
law 3209
subst 3199 2028 6 3208 3210
subst 3196 2028 521 3197 3211
refl 7
law 3213
subst 3195 6 521 3212 3214
subst 3168 522 3176 3194 3215
subst 3177 7 3176 3216 3214
+ 5 207
+ 17 521
= 3219 1
+ 17 207
= 3221 3190
+ 106 8
+ 5 107
= 3223 3224
all 3225
spec 34 5 481
spec 3226 51 3227
spec 3222 1 3228
subst 3220 523 3176 3188 3229
= 3165 25
refl 3151
law 3232
subst 3231 178 207 2054 3233
subst 3166 3218 3176 3230 3234
subst 3166 3176 7 3217 3235
subst 3166 7 2032 3175 3236
mp 3152 3164 3237
mp 3102 3150 3238
mp 83 481 3239
intro 3240
gen 3241
mp 164 481 3242
intro 3243
dne 3244
intro 3245
gen 3246
mp 167 3148 3247
intro 3248
spec 1024 1 481
+ 256 5
= 3251 178
= 1 129
refl 25
law 3254
subst 3253 25 5 481 3255
subst 453 5 25 3256 1633
= 3251 1
+ 51 42
s 25
s 129
= 1 3261
= 3261 1
+ 42 51
+ 5 106
+ 3265 51
= 3266 1
+ 1 3178
= 3218 523
spec 34 1 481
spec 33 51 3270
spec 3269 17 3271
+ 1 3198
+ 5 2378
= 3274 8
= 107 2941
spec 15 17 481
spec 3276 51 3277
refl 3273
law 3279
subst 3275 3198 3178 3278 3280
+ 3265 1
= 3282 3224
spec 23 1 481
spec 22 17 3284
spec 3283 51 3285
subst 3267 3273 3268 3281 3286
subst 3267 3268 3259 3272 3287
s 42
= 1 3266
+ 42 0
s 3291
+ 3265 0
s 3293
= 3294 178
add0 42
law 3296
refl 3292
law 3298
subst 3295 3291 42 3297 3299
addS 42 0
law 3301
subst 3267 3292 3289 3300 3302
refl 3264
law 3304
subst 3290 3264 3289 3303 3305
= 3261 178
spec 3276 1 3277
refl 3260
law 3309
subst 3307 25 42 3308 3310
subst 3263 3289 3264 3306 3311
subst 3263 3264 3259 3288 3312
subst 3262 3260 3259 3313 3310
+ 2349 5
= 3315 1
+ 51 129
= 3317 207
refl 3190
law 3319
subst 3318 25 42 3308 3320
= 2975 2950
spec 525 17 526
spec 3322 1 3323
subst 3316 3190 3259 3321 3324
= 3251 13
= 256 1
= 1 2378
= 2378 1
= 2387 178
refl 3201
law 3331
subst 3330 3005 17 3007 3332
addS 17 0
law 3334
subst 3329 3201 153 3333 3335
refl 3198
law 3337
subst 3328 3198 153 3336 3338
subst 3327 3198 3178 3278 3339
refl 154
law 3341
subst 3326 153 3178 3340 3342
subst 3258 3189 3259 3325 3343
subst 3258 3259 3260 3314 3344
subst 3252 25 5 3257 3345
mp 155 3250 3346
intro 3347
mp 1026 481 3348
intro 3349
gen 3350
mp 101 481 3351
intro 3352
dne 3353
intro 3354
gen 3355
gen 3356
mp 161 3249 3357
intro 3358
= 2289 140
imp 3360 83
all 3361
imp 3362 83
= 2301 2127
imp 3364 83
all 3365
imp 3366 83
+ 2195 2207
+ 2127 3368
= 3369 140
spec 3365 3368 481
+ 2200 64
+ 2146 3372
* 1 106
= 3373 3374
+ 796 5
= 1 796
+ 815 17
= 1 3378
refl 3376
law 3380
subst 3379 3376 121 481 3381
refl 121
law 3383
subst 3377 121 3376 3382 3384
* 3378 5
+ 2200 3386
+ 2146 3387
* 3378 1
= 3388 3389
= 1 2951
refl 107
law 3392
subst 3391 107 17 481 3393
subst 992 17 107 3394 1146
= 3388 1
* 1 796
* 106 796
+ 2195 3398
+ 3397 3399
+ 64 3400
* 3376 107
* 3378 2951
= 1 3403
= 3403 1
+ 5 796
* 3406 2941
+ 17 815
+ 5 121
* 3408 3409
= 3410 1
+ 64 2195
+ 3397 3398
+ 3412 3413
+ 1107 2200
* 5 815
* 121 815
+ 3416 3417
+ 3415 3418
= 3419 1
+ 2195 3413
+ 64 3421
+ 2200 3418
+ 1107 3423
+ 1107 1
= 3424 3425
+ 3416 1
+ 2200 3427
+ 3416 2201
= 3428 3429
+ 3398 8
+ 3398 1
+ 5 3432
= 3431 3433
all 3434
spec 34 2195 481
spec 3435 3397 3436
spec 3430 3398 3437
refl 3422
law 3439
subst 3426 3421 3400 3438 3440
+ 3415 1
+ 1107 2201
= 3442 3443
* 17 106
+ 3445 5
+ 3446 1
+ 3445 8
= 3447 3448
all 3449
spec 23 64 481
spec 3450 2195 3451
spec 3444 3413 3452
subst 3420 3422 3401 3441 3453
* 5 2941
* 796 2941
+ 3455 3456
* 17 3409
* 815 3409
+ 3458 3459
= 3460 1
+ 3412 3456
+ 3415 3459
= 3463 3442
= 3459 1
* 796 1
+ 3466 2127
* 815 5
+ 3468 2146
= 3469 1
+ 3397 2127
+ 3416 2146
= 3472 3427
* 815 1
* 1 815
= 3474 3475
spec 66 796 481
spec 3476 106 3477
refl 3471
law 3479
subst 3473 2127 3398 3478 3480
+ 1 2146
= 3469 3482
spec 3476 1 3477
refl 3467
law 3485
subst 3483 3466 3397 3484 3486
subst 3470 3471 3413 3481 3487
* 815 8
+ 3468 3474
= 3489 3490
* 2316 8
* 2316 5
* 2316 1
+ 3493 3494
= 3492 3495
all 3496
spec 74 796 481
spec 3497 1 3498
spec 3491 106 3499
subst 3465 3467 3413 3488 3500
refl 3462
law 3502
subst 3464 3456 3413 3501 3503
+ 1 3459
= 3460 3505
= 3458 1
+ 59 2195
+ 69 2200
= 3509 2202
refl 3508
law 3511
subst 3510 59 64 1113 3512
* 106 8
+ 142 1007
= 3514 3515
all 3516
spec 74 5 481
spec 3517 1 3518
spec 72 106 3519
subst 3507 3508 3412 3513 3520
refl 3457
law 3522
subst 3506 3455 3412 3521 3523
subst 3461 3462 3414 3504 3524
* 3408 1
+ 70 3474
= 3526 3527
* 129 1
+ 1007 59
= 3529 3530
all 3531
spec 80 5 481
spec 3532 796 3533
spec 3528 2941 3534
subst 3411 3457 3414 3525 3535
subst 3411 3414 3401 3454 3536
* 3406 107
* 3408 2951
= 3539 3526
refl 3538
law 3541
subst 3540 107 2941 2954 3542
* 1 2951
= 3403 3544
+ 1 815
= 1405 3546
spec 15 796 481
spec 3547 5 3548
refl 3402
law 3550
subst 3545 3376 3406 3549 3551
subst 3405 3538 3407 3543 3552
subst 3405 3407 3401 3537 3553
subst 3404 3402 3401 3554 3551
+ 3397 2195
+ 64 3556
+ 3398 3557
+ 3416 2200
+ 1107 3559
+ 3417 3560
= 3561 1
+ 3398 3556
+ 64 3563
+ 3417 3559
+ 1107 3565
= 3566 3425
= 3565 1
+ 3398 2195
+ 3397 3569
+ 3417 2200
+ 3416 3571
= 3572 3427
+ 3417 1
+ 1 3417
= 3574 3575
spec 15 3398 481
spec 3576 2195 3577
refl 3570
law 3579
subst 3573 3569 3399 3578 3580
+ 3417 3427
+ 3416 3574
= 3582 3583
* 796 2316
+ 3585 8
+ 3585 1
+ 5 3587
= 3586 3588
all 3589
spec 34 3398 481
spec 3590 3397 3591
spec 3584 2195 3592
subst 3568 3570 3400 3581 3593
refl 3564
law 3595
subst 3567 3563 3400 3594 3596
+ 3417 3425
+ 1107 3574
= 3598 3599
spec 3590 64 3591
spec 3600 3556 3601
subst 3562 3564 3401 3597 3602
* 3376 1
+ 2195 3604
+ 3398 3605
+ 3417 3387
= 3607 3574
= 3387 1
+ 64 3397
+ 2195 3610
+ 1107 3416
+ 2200 3612
= 3613 1
+ 2195 3397
+ 64 3615
+ 2200 3416
+ 1107 3617
= 3618 3425
spec 2203 3397 2204
refl 3616
law 3621
subst 3619 3615 3556 3620 3622
+ 2200 3425
= 3624 3443
spec 3435 64 3436
spec 3625 3397 3626
subst 3614 3616 3557 3623 3627
= 3387 2201
= 3386 1
* 3406 1
* 3408 5
= 3632 1
+ 59 3466
+ 69 3468
= 3635 1
+ 64 3466
+ 1107 3468
= 3638 3425
refl 3637
law 3640
subst 3639 3466 3397 3484 3641
+ 1 3468
= 3635 3643
refl 3634
law 3645
subst 3644 59 64 1113 3646
subst 3636 3637 3610 3642 3647
spec 3528 1 3534
subst 3633 3634 3610 3648 3649
= 3386 64
refl 3604
law 3652
subst 3651 3376 3406 3549 3653
subst 3630 3631 3610 3650 3654
refl 3605
law 3656
subst 3629 3604 3610 3655 3657
subst 3609 3611 3557 3628 3658
refl 3606
law 3660
subst 3608 3605 3557 3659 3661
+ 1 3387
= 3388 3663
+ 2127 3605
refl 3665
law 3666
subst 3664 2127 3398 3478 3667
subst 3396 3606 3558 3662 3668
subst 3396 3558 3401 3603 3669
subst 3396 3401 3402 3555 3670
subst 3390 107 17 3395 3671
subst 3375 3376 121 3385 3672
mp 3370 3371 3673
intro 3674
mp 3367 481 3675
intro 3676
gen 3677
mp 110 481 3678
intro 3679
dne 3680
mp 3363 481 3681
intro 3682
gen 3683
mp 125 481 3684
intro 3685
dne 3686
intro 3687
intro 3688
gen 3689
gen 3690
gen 3691
gen 3692
mp 152 3359 3693
intro 3694
+ 796 106
+ 3696 1
= 3697 127
imp 3698 83
all 3699
imp 3700 83
+ 815 121
+ 3702 1
= 3703 3696
imp 3704 83
all 3705
imp 3706 83
+ 3696 8
= 3708 127
spec 3705 8 481
+ 3702 18
= 3711 2941
+ 3378 1
= 3711 3713
= 3711 1
+ 106 796
+ 5 3716
+ 1 3717
+ 3376 107
+ 3378 2951
= 1 3720
= 3720 1
+ 3406 2941
+ 3408 3409
= 3724 1
+ 1 3716
+ 5 3726
spec 3226 1 3227
spec 32 3716 3728
+ 796 2941
+ 5 3730
+ 815 3409
+ 17 3732
= 3733 25
= 3732 1
+ 1 3696
+ 5 3702
= 3737 8
spec 3547 106 3548
refl 3736
law 3740
subst 3738 3696 3716 3739 3741
+ 815 8
+ 5 1405
= 3743 3744
+ 2316 8
+ 2316 1
+ 5 3747
= 3746 3748
all 3749
spec 34 796 481
spec 3750 1 3751
spec 3745 106 3752
subst 3735 3736 3726 3742 3753
refl 3731
law 3755
subst 3734 3730 3726 3754 3756
+ 3408 1
+ 17 1405
= 3758 3759
+ 129 1
= 3761 3223
all 3762
spec 23 5 481
spec 3763 796 3764
spec 3760 2941 3765
subst 3725 3731 3727 3757 3766
subst 3725 3727 3718 3729 3767
+ 3406 107
+ 3408 2951
= 3770 3758
refl 3769
law 3772
subst 3771 107 2941 2954 3773
+ 1 2951
= 3720 3775
refl 3719
law 3777
subst 3776 3376 3406 3549 3778
subst 3722 3769 3723 3774 3779
subst 3722 3723 3718 3768 3780
subst 3721 3719 3718 3781 3778
+ 3716 13
+ 121 815
+ 5 17
+ 3784 3785
= 3786 1
+ 1 3406
+ 106 3788
+ 5 3408
+ 121 3790
= 3791 1
+ 106 3406
+ 1 3793
+ 121 3408
+ 5 3795
= 3796 8
+ 121 25
+ 17 122
= 3798 3799
spec 2964 5 2965
spec 3800 796 3801
refl 3794
law 3803
subst 3797 3793 3717 3802 3804
+ 121 8
+ 5 122
= 3806 3807
spec 2964 1 2965
spec 3808 3406 3809
subst 3792 3794 3718 3805 3810
+ 796 13
+ 106 3812
+ 815 3785
+ 121 3814
= 3815 122
= 3814 1
+ 1 3376
+ 5 3378
= 3819 8
refl 3818
law 3821
subst 3820 3376 3406 3549 3822
spec 3745 5 3752
subst 3817 3818 3788 3823 3824
refl 3813
law 3826
subst 3816 3812 3788 3825 3827
+ 3784 1
+ 121 1405
= 3829 3830
+ 3376 1
= 3832 2961
all 3833
spec 23 106 481
spec 3834 796 3835
spec 3831 13 3836
subst 3787 3813 3789 3828 3837
subst 3787 3789 3718 3811 3838
+ 3716 8
+ 3784 18
= 3841 3829
refl 3840
law 3843
subst 3842 8 13 3185 3844
+ 1 18
= 3711 3846
refl 3708
law 3848
subst 3847 3696 3716 3739 3849
subst 3715 3840 3783 3845 3850
subst 3715 3783 3718 3839 3851
subst 3715 3718 3719 3782 3852
subst 3714 107 17 3395 3853
subst 3712 3376 121 3385 3854
mp 3709 3710 3855
intro 3856
mp 3707 481 3857
intro 3858
gen 3859
mp 110 481 3860
intro 3861
dne 3862
mp 3701 481 3863
intro 3864
gen 3865
mp 125 481 3866
intro 3867
dne 3868
intro 3869
intro 3870
gen 3871
gen 3872
gen 3873
gen 3874
mp 139 3695 3875
intro 3876
= 3806 17
spec 1289 8 481
+ 796 18
= 3880 1
= 3880 13
= 1 121
+ 796 17
= 1 3884
refl 2951
law 3886
subst 3885 2951 106 481 3887
refl 106
law 3889
subst 3883 106 2951 3888 3890
+ 1 3409
+ 2951 1
+ 3884 5
= 1 3894
= 3894 1
+ 3409 1
+ 17 796
+ 3898 5
= 3899 1
+ 5 2379
spec 32 121 3728
+ 17 3376
= 3903 25
+ 1 796
= 1287 3905
spec 15 121 481
spec 3906 1 3907
refl 3807
law 3909
subst 3904 122 2379 3908 3910
+ 3898 1
+ 17 1287
= 3912 3913
spec 3763 121 3764
spec 3914 1 3915
subst 3900 3807 3901 3911 3916
subst 3900 3901 3892 3902 3917
= 3894 13
spec 3906 5 3907
refl 3893
law 3921
subst 3919 2951 3409 3920 3922
subst 3896 3897 3892 3918 3923
subst 3895 3893 3892 3924 3922
+ 121 13
+ 796 3785
= 3927 1
+ 5 3884
= 3929 8
refl 3775
law 3931
subst 3930 2951 3409 3920 3932
all 3745
spec 34 121 481
spec 3934 1 3935
spec 2963 5 3936
subst 3928 3775 3892 3933 3937
= 3880 1287
refl 3806
law 3940
subst 3939 8 13 3185 3941
subst 3881 3926 3892 3938 3942
subst 3881 3892 3893 3925 3943
subst 3882 2951 106 3891 3944
subst 3881 107 17 3395 3945
mp 3878 3879 3946
intro 3947
mp 1291 481 3948
intro 3949
gen 3950
mp 110 481 3951
intro 3952
dne 3953
mp 1805 481 3954
intro 3955
gen 3956
mp 110 481 3957
intro 3958
dne 3959
intro 3960
intro 3961
gen 3962
gen 3963
gen 3964
mp 120 3877 3965
intro 3966
= 2032 1
spec 100 0 481
= 3005 1
subst 3970 5 1 481 3171
mp 3968 3969 3971
intro 3972
intro 3973
gen 3974
gen 3975
mp 105 3967 3976
intro 3977
= 569 178
spec 94 51 481
= 1 6
subst 3981 178 207 2054 3127
subst 2030 207 178 3982 2027
mp 3979 3980 3983
intro 3984
gen 3985
mp 97 3978 3986
intro 3987
spec 89 1 481
spec 3 1 481
mp 3 3989 3990
intro 3991
gen 3992
mp 92 3988 3993
intro 3994
= 659 1
spec 84 0 481
mp 3996 3997 2036
intro 3998
gen 3999
mp 87 3995 4000
intro 4001
+ 106 17
* 4003 5
= 4004 1
* 1 18
* 5 4003
= 4007 1
+ 1110 64
+ 2195 1107
= 4010 1
+ 70 64
+ 142 1107
= 4013 1702
spec 66 1 481
spec 65 5 4015
refl 4012
law 4017
subst 4014 64 59 4016 4018
+ 1 1107
= 4010 4020
spec 65 17 4015
refl 4009
law 4023
subst 4021 1110 70 4022 4024
subst 4011 4012 77 4019 4025
* 5 107
+ 2195 59
= 4027 4028
spec 73 17 2726
spec 4029 5 4030
subst 4008 4009 77 4026 4031
* 4003 1
* 1 4003
= 4033 4034
spec 66 18 481
spec 4035 1 4036
subst 4005 4006 77 4032 4037
gen 4038
gen 4039
gen 4040
mp 81 4002 4041
intro 4042
* 17 3151
* 17 178
+ 69 4045
= 4044 4046
imp 72 4047
all 4048
* 5 659
* 5 0
+ 59 4051
= 4050 4052
ind 72
* 17 2032
= 4055 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4059 4060
= 1 1754
mul0 5
law 4063
refl 4051
law 4065
subst 4062 4051 0 4064 4066
refl 4058
law 4068
subst 4061 0 4051 4067 4069
= 1 4059
add0 59
law 4072
subst 4071 4058 59 4073 4069
subst 4057 4058 4052 4070 4074
= 4055 70
refl 4050
law 4077
subst 4076 659 1 2036 4078
subst 4056 59 4052 4075 4079
mp 4053 4054 4080
* 106 3165
= 4082 1
* 17 9
s 18
* 106 4085
= 4086 1
+ 68 17
* 106 18
+ 4089 106
= 4090 1
+ 71 17
+ 1214 142
+ 4093 106
= 4094 1
+ 70 17
+ 69 4096
+ 142 106
+ 1214 4098
= 4099 1215
* 106 6
= 1 4101
mulS 17 1
law 4103
refl 4045
law 4105
subst 4102 4045 4096 4104 4106
refl 4097
law 4108
subst 4100 4096 4045 4107 4109
+ 4093 1
+ 1214 1702
= 4111 4112
+ 1224 5
+ 4114 1
+ 1224 8
= 4115 4116
all 4117
spec 23 69 481
spec 4118 70 4119
spec 4113 17 4120
subst 4095 4097 4046 4110 4121
= 4090 2941
refl 4088
law 4124
subst 4123 68 71 481 4125
subst 4091 4092 4046 4122 4126
mulS 17 8
law 4128
subst 4087 4088 4046 4127 4129
= 4082 1007
addS 5 1
law 4132
refl 4044
law 4134
subst 4131 3151 9 4133 4135
subst 4083 4084 4046 4130 4136
intro 4137
gen 4138
mp 4049 4081 4139
gen 4140
gen 4141
mp 75 4043 4142
intro 4143
* 5 178
* 178 5
= 4145 4146
imp 65 4147
all 4148
* 1 0
= 4150 48
ind 65
= 4051 1
subst 1860 48 0 1858 1862
mul0 1
law 4155
subst 4153 0 48 4154 4156
mp 4151 4152 4157
* 17 6
= 4159 1
+ 59 5
+ 69 17
= 4162 1
+ 64 5
* 6 17
= 1 4165
spec 62 1 481
spec 61 5 4167
refl 4146
law 4169
subst 4166 4146 4164 4168 4170
= 4162 42
refl 4161
law 4173
subst 4172 59 64 481 4174
subst 4163 4164 4146 4171 4175
mulS 5 1
law 4177
subst 4160 4161 4146 4176 4178
intro 4179
gen 4180
mp 4149 4158 4181
gen 4182
mp 67 4144 4183
intro 4184
* 6 178
+ 4145 178
= 4186 4187
imp 61 4188
all 4189
* 178 0
+ 4150 0
= 4191 4192
ind 61
* 6 0
= 4195 1
+ 4051 0
= 1 4197
add0 4150
law 4199
refl 4192
law 4201
subst 4198 4192 4150 4200 4202
= 1 4051
refl 4150
law 4205
subst 4204 4150 0 4156 4206
subst 1093 4150 4192 4203 4207
mul0 178
law 4209
subst 4196 0 4192 4208 4210
mp 4193 4194 4211
* 153 6
= 4213 1
+ 58 6
* 153 5
+ 4216 153
= 4217 1
+ 60 6
+ 69 5
+ 4220 153
= 4221 1
+ 60 5
s 4223
+ 4220 17
s 4225
= 4226 1
+ 4161 1
s 4228
+ 4162 5
s 4230
= 4231 1
+ 4161 178
+ 4162 6
= 4234 3153
= 1 4159
refl 4145
law 4237
subst 4236 4145 4161 4178 4238
refl 4233
law 4240
subst 4235 4161 4145 4239 4241
= 1 4234
addS 4161 1
law 4244
subst 4243 4233 4229 4245 4241
subst 4232 4233 4187 4242 4246
= 4226 178
+ 4220 1
+ 4060 5
= 4249 4250
+ 1214 5
+ 4252 1
+ 1215 5
= 4253 4254
all 4255
spec 29 59 481
spec 4256 1 4257
spec 4251 5 4258
refl 4224
law 4260
subst 4248 4223 4228 4259 4261
subst 4227 4229 4187 4247 4262
addS 60 5
law 4264
subst 4222 4224 4187 4263 4265
= 4217 3157
refl 4215
law 4268
subst 4267 58 60 481 4269
subst 4218 4219 4187 4266 4270
mulS 6 1
law 4272
subst 4214 4215 4187 4271 4273
intro 4274
gen 4275
mp 4190 4212 4276
gen 4277
mp 63 4185 4278
intro 4279
* 51 178
= 4281 178
imp 56 4282
all 4283
* 51 0
= 4285 0
ind 56
mul0 51
law 4288
mp 4286 4287 4289
* 51 6
= 4291 1
+ 55 51
+ 614 51
= 4294 1
+ 55 0
s 4296
+ 614 0
s 4298
= 4299 1
subst 2046 55 1 481 2049
= 4299 178
add0 55
law 4303
refl 4297
law 4305
subst 4302 4296 55 4304 4306
subst 4300 2015 178 4301 4307
addS 55 0
law 4309
subst 4295 4297 178 4308 4310
mulS 51 1
law 4312
subst 4292 4293 178 4311 4313
intro 4314
gen 4315
mp 4284 4290 4316
mp 57 4280 4317
intro 4318
= 1809 1
+ 4150 1
+ 4051 5
= 4322 1
= 4322 13
refl 4321
law 4325
subst 4324 4150 0 4156 4326
subst 4323 2 1 3990 4327
mulS 1 0
law 4329
subst 4320 4321 1 4328 4330
gen 4331
mp 54 4319 4332
intro 4333
* 0 178
= 4335 0
imp 49 4336
all 4337
= 201 0
ind 49
mp 4339 4340 2888
* 0 6
= 4342 1
+ 48 0
+ 1859 0
= 4345 1
add0 48
law 4347
subst 4346 48 0 481 4348
mulS 0 1
law 4350
subst 4343 4344 0 4349 4351
intro 4352
gen 4353
mp 4338 4341 4354
mp 50 4334 4355
intro 4356
= 107 25
= 106 17
imp 4358 4359
= 122 8
= 121 5
imp 4361 4362
all 4363
spec 40 17 481
spec 4364 5 4365
spec 4360 1 4366
= 129 1
= 3265 1
spec 14 5 2026
subst 4369 13 8 4370 481
subst 4368 42 8 4371 3308
mp 36 4367 4372
intro 4373
gen 4374
gen 4375
gen 4376
mp 47 4357 4377
intro 4378
+ 17 178
= 4380 3151
imp 4381 37
imp 38 4382
all 4383
= 2032 659
imp 4385 98
ind 38
subst 3970 659 1 2036 481
subst 1159 2032 1 4388 3174
intro 4389
mp 4386 4387 4390
= 3260 9
inj 25 8
law 4393
+ 106 6
= 4395 1
subst 4396 3151 9 4133 481
= 1 4395
addS 17 1
law 4399
refl 4380
law 4401
subst 4398 4380 3260 4400 4402
subst 3263 4380 9 4397 4403
mp 4392 4394 4404
mp 36 481 4405
intro 4406
intro 4407
gen 4408
mp 4384 4391 4409
gen 4410
gen 4411
mp 41 4379 4412
intro 4413
+ 106 18
= 4415 1
+ 4003 5
= 4417 1
+ 3785 1
+ 17 106
+ 4420 1
+ 17 107
= 4421 4422
spec 3763 17 3764
spec 4423 1 4424
= 4417 13
spec 3276 5 3277
refl 19
law 4428
subst 4426 18 3785 4427 4429
subst 4418 4419 31 4425 4430
= 1 4417
+ 4003 1
+ 106 25
= 4433 4434
= 3893 3806
all 4436
spec 23 17 481
spec 4437 5 4438
spec 4435 1 4439
subst 4432 19 20 4440 4429
subst 4416 19 31 4431 4441
gen 4442
gen 4443
gen 4444
mp 35 4414 4445
intro 4446
+ 17 13
+ 129 17
= 1 4449
spec 4437 1 4438
spec 3762 5 4451
refl 26
law 4453
subst 4450 26 4448 4452 4454
= 4415 107
refl 20
law 4457
subst 4456 8 13 3185 4458
subst 4416 4448 26 4455 4459
subst 4418 20 26 4460 4440
gen 4461
gen 4462
gen 4463
mp 30 4447 4464
intro 4465
+ 18 178
+ 17 3151
= 4467 4468
imp 21 4469
all 4470
+ 8 0
+ 5 659
= 4472 4473
ind 21
+ 18 0
= 4476 1
= 18 25
= 1 2032
refl 659
law 4480
subst 4479 659 1 2036 4481
refl 8
law 4483
subst 4478 1 659 4482 4484
add0 8
law 4486
subst 4477 8 4473 4485 4487
mp 4474 4475 4488
+ 4003 6
= 4490 1
s 19
s 4417
= 4493 1
s 20
s 4415
= 4496 1
+ 17 9
+ 106 4085
= 4499 107
= 1 3165
subst 4501 3151 9 4133 3233
refl 4498
law 4503
subst 4500 9 3151 4502 4504
= 1 4499
addS 17 8
law 4507
subst 4506 4498 4495 4508 4504
subst 4497 4498 4468 4505 4509
= 4493 178
refl 4492
law 4512
subst 4511 19 20 481 4513
subst 4494 4495 4468 4510 4514
addS 18 1
law 4516
subst 4491 4492 4468 4515 4517
intro 4518
gen 4519
mp 4471 4489 4520
gen 4521
gen 4522
mp 24 4466 4523
intro 4524
+ 178 5
= 3151 4526
imp 14 4527
all 4528
= 659 2
ind 14
+ 0 5
= 1 4532
refl 2
law 4534
subst 4533 2 1 3990 4535
subst 3968 1 2 4536 2036
mp 4530 4531 4537
= 4085 1
s 13
+ 6 17
= 1 4541
spec 11 1 481
spec 10 5 4543
refl 4526
law 4545
subst 4542 4526 4540 4544 4546
= 4085 178
refl 9
law 4549
subst 4548 8 13 481 4550
subst 4539 4540 4526 4547 4551
subst 3166 9 4526 4552 4133
intro 4553
gen 4554
mp 4529 4538 4555
gen 4556
mp 16 4525 4557
intro 4558
+ 6 178
s 3151
= 4560 4561
imp 10 4562
all 4563
+ 178 0
= 4565 2031
ind 10
+ 6 0
= 4568 1
subst 3104 1 659 4482 3127
add0 178
law 4571
subst 4569 178 2031 4570 4572
mp 4566 4567 4573
+ 153 6
= 4575 1
s 7
s 3167
= 4578 1
s 9
s 4085
= 4581 178
refl 4580
law 4583
subst 4582 9 3151 4502 4584
= 4578 178
refl 4577
law 4587
subst 4586 7 9 481 4588
subst 4579 4580 4561 4585 4589
addS 6 1
law 4591
subst 4576 4577 4561 4590 4592
intro 4593
gen 4594
mp 4564 4574 4595
gen 4596
mp 12 4559 4597
intro 4598
+ 0 178
= 4600 178
imp 3 4601
all 4602
= 2883 0
ind 3
mp 4604 4605 2885
+ 0 6
= 4607 1
s 2
s 4532
= 4610 178
refl 4609
law 4612
subst 4611 2 1 481 4613
addS 0 1
law 4615
subst 4608 4609 178 4614 4616
intro 4617
gen 4618
mp 4603 4606 4619
mp 4 4599 4620"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0)))))))) :=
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
