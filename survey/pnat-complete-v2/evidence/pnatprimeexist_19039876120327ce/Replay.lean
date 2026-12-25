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
= 2 1
imp 10 6
+ 4 2
v n2
= 12 13
imp 14 6
all 15
imp 16 6
s 1
+ 18 2
= 19 4
imp 20 6
all 21
imp 22 6
* 4 2
= 24 13
imp 25 6
all 26
imp 27 6
= 2 4
imp 11 29
imp 28 30
imp 17 31
all 32
imp 33 6
imp 23 34
imp 35 6
imp 28 6
imp 36 37
imp 38 6
imp 39 6
imp 17 40
imp 41 6
imp 42 6
all 43
imp 44 6
imp 11 45
imp 9 46
all 47"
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
= 62 1
imp 97 92
all 98
imp 99 92
all 100
= 11 8
imp 102 92
all 103
imp 104 92
all 105
= 5 8
imp 107 92
all 108
imp 109 92
all 110
= 11 9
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
imp 186 121
all 229
all 230
s 54
+ 232 0
= 233 8
imp 234 92
all 235
imp 236 92
= 62 20
imp 238 92
all 239
imp 240 92
= 0 54
imp 242 92
= 0 8
imp 243 244
imp 241 245
all 246
imp 247 92
imp 237 248
imp 249 92
imp 250 92
imp 244 92
imp 252 92
imp 243 253
imp 254 92
imp 255 92
imp 241 256
imp 257 92
imp 258 92
all 259
imp 260 92
imp 251 261
imp 237 262
all 263
= 51 8
imp 265 92
all 266
imp 267 92
imp 268 204
all 269
= 73 8
imp 271 92
all 272
imp 273 92
= 8 1
imp 275 92
imp 205 276
imp 274 277
all 278
all 279
+ 54 0
= 281 8
imp 282 92
all 283
imp 284 92
= 28 72
imp 286 92
all 287
imp 288 92
imp 285 289
all 290
all 291
imp 205 121
imp 274 293
all 294
all 295
= 10 20
imp 297 92
all 298
imp 299 92
imp 300 92
imp 237 301
imp 302 92
imp 303 92
imp 241 304
imp 305 92
imp 306 92
all 307
imp 308 92
imp 251 309
imp 237 310
all 311
* 125 0
= 313 20
imp 314 92
all 315
imp 316 92
= 313 8
imp 318 92
all 319
imp 320 92
imp 274 321
imp 317 322
all 323
all 324
all 325
* 1 1
+ 327 0
= 328 1
imp 329 92
all 330
imp 331 92
* 54 54
= 281 333
imp 334 92
all 335
imp 336 92
imp 337 92
imp 332 338
imp 339 92
imp 213 300
all 341
all 342
imp 199 92
imp 344 217
all 345
all 346
* 8 8
s 348
+ 349 0
* 9 9
= 350 351
imp 352 92
all 353
imp 354 92
all 355
+ 348 0
= 357 348
imp 358 92
all 359
imp 360 92
imp 355 92
imp 361 362
imp 363 92
all 364
= 357 20
imp 366 92
all 367
imp 368 92
= 182 351
imp 370 92
all 371
imp 372 92
imp 373 92
imp 369 374
imp 375 92
s 125
= 357 377
imp 378 92
all 379
imp 380 92
s 377
+ 382 0
= 383 351
imp 384 92
all 385
imp 386 92
imp 387 92
imp 381 388
imp 389 92
imp 390 92
all 391
imp 392 92
imp 376 393
all 394
all 395
imp 376 92
all 397
imp 398 92
all 399
= 8 54
imp 401 92
imp 200 251
imp 402 403
imp 274 404
all 405
all 406
= 233 20
imp 408 92
all 409
imp 410 92
imp 199 251
imp 411 412
imp 274 413
all 414
all 415
s 140
+ 417 0
= 418 125
imp 419 92
all 420
imp 421 92
= 281 20
imp 423 92
all 424
imp 425 92
s 159
+ 427 0
= 428 161
imp 429 92
all 430
imp 431 92
imp 121 432
imp 426 433
imp 422 434
all 435
all 436
all 437
all 438
= 10 348
imp 440 92
all 441
imp 442 92
imp 237 443
all 444
imp 376 300
imp 411 446
all 447
all 448
all 446
imp 237 450
all 451
* 20 20
+ 453 0
= 454 125
imp 455 92
all 456
imp 457 92
= 357 125
imp 459 92
all 460
imp 461 92
+ 377 0
= 463 351
imp 464 92
all 465
imp 466 92
imp 467 92
imp 462 468
imp 469 92
imp 470 121
imp 458 471
all 472
all 473
all 474
all 471
imp 241 92
imp 476 477
imp 237 478
all 479
imp 480 92
imp 237 481
imp 482 92
imp 250 483
imp 483 250
imp 485 92
imp 484 486
imp 487 92
all 488
= 62 125
imp 490 92
all 491
imp 492 92
imp 493 92
imp 217 494
imp 237 495
all 496
= 0 20
imp 243 498
imp 493 499
all 500
imp 501 92
imp 411 502
imp 503 92
imp 497 504
imp 373 505
imp 411 506
all 507
all 508
= 233 232
imp 510 92
all 511
imp 512 92
= 62 232
imp 514 92
all 515
imp 516 92
= 0 232
imp 243 518
imp 517 519
all 520
imp 521 92
imp 513 522
imp 523 92
imp 250 477
imp 525 92
imp 526 92
all 527
imp 528 92
imp 243 529
all 530
= 125 8
= 20 0
+ 125 20
= 534 11
imp 533 535
imp 532 536
all 537
all 538
all 539
all 540
= 206 281
all 542
* 1 20
+ 544 0
= 8 545
imp 117 546
all 547
all 548
all 549
v n6
v n5
+ 551 552
= 553 20
+ 140 125
= 555 8
* 551 0
+ 557 140
* 552 0
+ 559 125
+ 558 560
+ 73 8
= 561 562
imp 556 563
imp 554 564
all 565
all 566
all 567
all 568
all 569
all 570
all 571
hyp
spec 530 0 573
mp 243 574 573
= 11 125
imp 576 92
all 577
imp 578 92
imp 217 246
all 580
imp 581 92
imp 237 582
imp 583 92
imp 584 494
imp 585 92
imp 586 92
imp 579 587
imp 588 92
imp 589 92
all 590
imp 591 92
imp 584 477
imp 593 92
imp 594 92
imp 217 595
imp 596 92
spec 590 0 573
spec 295 0 573
spec 294 8 599
mp 241 600 573
+ 20 1
s 602
+ 603 0
= 604 602
imp 605 92
all 606
imp 607 92
+ 8 1
spec 194 609 573
+ 54 20
+ 611 0
= 612 602
imp 613 92
all 614
imp 615 92
= 604 611
imp 617 92
all 618
imp 619 92
+ 125 1
s 621
+ 622 0
+ 54 125
= 623 624
imp 625 92
all 626
imp 627 92
+ 624 0
= 629 8
imp 630 92
all 631
imp 632 92
= 623 8
imp 634 92
all 635
imp 636 92
imp 633 637
imp 628 638
+ 140 1
s 640
+ 641 0
= 642 20
imp 643 92
all 644
imp 645 92
= 642 8
imp 647 92
all 648
imp 649 92
imp 121 650
imp 646 651
all 652
+ 54 8
s 609
spec 138 655 573
spec 653 654 656
spec 639 609 657
+ 655 1
= 659 654
spec 618 1 573
+ 603 1
= 662 0
* 54 8
+ 664 54
+ 51 665
= 0 611
= 611 0
* 1 8
+ 669 54
+ 51 670
+ 664 1
+ 51 672
+ 671 673
+ 670 672
= 675 665
+ 1 1
= 677 1
+ 544 54
* 54 20
+ 680 1
+ 679 681
+ 680 54
= 682 683
+ 51 679
+ 51 681
+ 685 686
+ 51 683
= 687 688
imp 684 689
imp 678 690
* 1 125
+ 692 54
* 54 125
+ 694 1
+ 693 695
= 696 8
+ 51 693
+ 51 695
+ 698 699
+ 51 8
= 700 701
imp 697 702
imp 678 703
all 704
= 677 20
* 1 140
+ 707 54
* 54 140
+ 709 1
+ 708 710
= 711 8
+ 51 708
+ 51 710
+ 713 714
= 715 562
imp 712 716
imp 706 717
all 718
all 719
* 1 552
+ 721 54
+ 722 125
= 723 8
+ 51 722
+ 51 125
+ 725 726
= 727 562
imp 724 728
imp 706 729
all 730
all 731
all 732
+ 51 140
+ 734 726
= 735 562
imp 556 736
imp 706 737
all 738
all 739
all 740
all 741
+ 1 552
= 743 20
+ 734 560
= 745 562
imp 556 746
imp 744 747
all 748
all 749
all 750
all 751
all 752
spec 571 1 573
spec 753 1 754
spec 742 670 755
spec 733 672 756
spec 720 1 757
spec 705 665 758
spec 691 0 759
spec 3 1 573
mp 678 760 761
+ 54 1
= 763 54
+ 1 54
= 765 54
+ 51 54
+ 58 1
+ 767 768
+ 58 54
= 769 770
imp 764 771
imp 766 772
= 763 8
+ 58 8
= 769 775
imp 774 776
imp 766 777
all 778
= 765 20
= 769 562
imp 774 781
imp 780 782
all 783
all 784
= 624 8
+ 58 125
+ 767 787
= 788 562
imp 786 789
imp 780 790
all 791
all 792
all 793
+ 734 787
= 795 562
imp 556 796
imp 780 797
all 798
all 799
all 800
all 801
spec 753 54 754
spec 802 54 803
spec 794 1 804
spec 785 54 805
spec 779 54 806
spec 773 8 807
spec 6 54 573
mp 766 808 809
spec 3 54 573
mp 764 810 811
mp 676 762 812
= 8 673
= 54 671
+ 669 679
= 54 816
+ 816 0
= 611 818
imp 533 819
imp 817 820
= 54 8
= 125 0
= 624 11
imp 823 824
imp 822 825
all 826
= 611 11
imp 533 828
imp 822 829
all 830
all 831
spec 540 54 573
spec 832 8 833
spec 827 671 834
spec 821 673 835
= 54 0
= 763 0
+ 669 1
+ 51 839
+ 671 840
+ 670 839
= 842 670
+ 544 1
+ 679 844
= 845 679
+ 51 844
+ 685 847
= 848 685
imp 846 849
imp 678 850
+ 692 1
+ 693 852
= 853 8
+ 51 852
+ 698 855
= 856 701
imp 854 857
imp 678 858
all 859
+ 707 1
+ 708 861
= 862 8
+ 51 861
+ 713 864
= 865 562
imp 863 866
imp 706 867
all 868
all 869
spec 733 839 756
spec 870 1 871
spec 860 670 872
spec 851 0 873
mp 678 874 761
+ 51 1
+ 767 876
= 877 767
imp 764 878
imp 678 879
= 877 701
imp 774 881
imp 678 882
all 883
= 877 562
imp 774 885
imp 706 886
all 887
all 888
+ 767 726
= 890 562
imp 786 891
imp 706 892
all 893
all 894
all 895
spec 742 54 755
spec 896 1 897
spec 889 1 898
spec 884 54 899
spec 880 8 900
mp 678 901 761
mp 764 902 811
mp 843 875 903
= 1 840
= 1 0
= 763 818
imp 906 907
imp 817 908
= 763 11
imp 906 910
imp 822 911
all 912
spec 832 1 833
spec 913 671 914
spec 909 840 915
= 54 670
+ 669 0
= 54 918
imp 837 919
spec 549 0 573
spec 548 54 921
spec 920 670 922
= 54 54
= 54 545
imp 837 925
+ 692 0
= 8 927
imp 117 928
all 929
spec 549 8 573
spec 930 54 931
spec 926 54 932
refl 54
law 934
mp 924 933 935
mp 917 923 936
mp 815 916 937
= 1 839
= 1 918
imp 906 940
spec 548 1 921
spec 941 839 942
= 1 1
= 1 545
imp 906 945
spec 930 1 931
spec 946 1 947
refl 1
law 949
mp 944 948 950
mp 939 943 951
mp 905 938 952
subst 838 841 671 904 953
spec 542 1 573
subst 837 763 671 954 955
mp 815 836 956
+ 669 681
= 0 958
= 958 0
+ 1 8
spec 6 8 573
+ 1 672
+ 1 681
= 964 5
= 681 0
add0 8
law 967
= 681 2
spec 59 8 573
refl 672
law 971
subst 969 664 8 970 972
subst 966 609 8 968 973
refl 963
law 975
subst 965 672 8 974 976
+ 0 681
= 958 978
spec 52 0 573
refl 673
law 981
subst 979 51 1 980 982
subst 960 963 961 977 983
subst 960 961 8 962 984
subst 959 673 8 985 982
mp 814 957 986
subst 668 674 666 813 987
refl 654
law 989
subst 667 654 666 988 990
+ 666 840
+ 665 839
= 993 665
+ 683 844
= 995 683
+ 688 847
= 997 688
imp 996 998
imp 678 999
+ 694 54
+ 1001 852
= 1002 8
+ 51 1001
+ 1004 855
= 1005 701
imp 1003 1006
imp 678 1007
all 1008
+ 709 54
+ 1010 861
= 1011 8
+ 51 1010
+ 1013 864
= 1014 562
imp 1012 1015
imp 706 1016
all 1017
all 1018
* 54 552
+ 1020 54
+ 1021 125
= 1022 8
+ 51 1021
+ 1024 726
= 1025 562
imp 1023 1026
imp 706 1027
all 1028
all 1029
all 1030
spec 742 665 755
spec 1031 839 1032
spec 1019 1 1033
spec 1009 665 1034
spec 1000 0 1035
mp 678 1036 761
+ 770 876
= 1038 770
imp 764 1039
imp 764 1040
= 1038 775
imp 774 1042
imp 764 1043
all 1044
= 763 20
= 1038 562
imp 774 1047
imp 1046 1048
all 1049
all 1050
+ 770 726
= 1052 562
imp 786 1053
imp 1046 1054
all 1055
all 1056
all 1057
+ 58 140
+ 1059 726
= 1060 562
imp 556 1061
imp 1046 1062
all 1063
all 1064
all 1065
all 1066
+ 54 552
= 1068 20
+ 1059 560
= 1070 562
imp 556 1071
imp 1069 1072
all 1073
all 1074
all 1075
all 1076
all 1077
spec 571 54 573
spec 1078 1 1079
spec 1067 54 1080
spec 1058 1 1081
spec 1051 54 1082
spec 1045 54 1083
spec 1041 8 1084
mp 764 1085 811
mp 764 1086 811
mp 994 1037 1087
= 655 666
+ 669 683
= 603 1090
+ 1090 0
= 662 1092
imp 906 1093
imp 1091 1094
= 622 8
+ 622 1
= 1097 11
imp 906 1098
imp 1096 1099
all 1100
= 641 8
+ 641 20
= 1103 11
imp 533 1104
imp 1102 1105
all 1106
all 1107
spec 540 655 573
spec 1108 1 1109
spec 1101 666 1110
spec 1095 840 1111
= 603 0
+ 54 609
+ 54 602
= 1115 0
= 609 673
= 602 0
= 1115 818
imp 1118 1119
imp 817 1120
= 621 0
+ 54 621
= 1123 11
imp 1122 1124
imp 822 1125
all 1126
spec 832 609 833
spec 1127 671 1128
spec 1121 673 1129
mp 815 1130 937
+ 673 840
+ 672 839
= 1133 672
+ 681 844
= 1135 681
+ 686 847
= 1137 686
imp 1136 1138
imp 678 1139
+ 695 852
= 1141 8
+ 699 855
= 1143 701
imp 1142 1144
imp 678 1145
all 1146
+ 710 861
= 1148 8
+ 714 864
= 1150 562
imp 1149 1151
imp 706 1152
all 1153
all 1154
+ 1020 1
+ 1156 125
= 1157 8
+ 51 1156
+ 1159 726
= 1160 562
imp 1158 1161
imp 706 1162
all 1163
all 1164
all 1165
spec 742 672 755
spec 1166 839 1167
spec 1155 1 1168
spec 1147 672 1169
spec 1140 0 1170
mp 678 1171 761
+ 768 876
= 1173 768
imp 678 1174
imp 764 1175
= 677 8
= 1173 775
imp 1177 1178
imp 764 1179
all 1180
= 1173 562
imp 1177 1182
imp 1046 1183
all 1184
all 1185
+ 1 125
= 1187 8
+ 768 726
= 1189 562
imp 1188 1190
imp 1046 1191
all 1192
all 1193
all 1194
spec 1067 1 1080
spec 1195 1 1196
spec 1186 54 1197
spec 1181 1 1198
spec 1176 8 1199
mp 764 1200 811
mp 678 1201 761
mp 1134 1172 1202
= 20 958
+ 958 0
= 602 1205
imp 906 1206
imp 1204 1207
= 621 11
imp 906 1209
imp 532 1210
all 1211
= 140 8
= 146 11
imp 533 1214
imp 1213 1215
all 1216
all 1217
spec 540 8 573
spec 1218 1 1219
spec 1212 673 1220
spec 1208 840 1221
mp 814 1222 986
mp 905 1223 952
subst 1118 1132 673 1203 1224
mp 1117 1131 1225
subst 1116 674 666 813 1226
spec 542 609 573
subst 1113 1114 666 1227 1228
mp 1089 1112 1229
mp 905 1230 952
subst 663 992 666 1088 1231
subst 663 666 654 991 1232
mp 660 661 1233
intro 1234
mp 620 658 1235
= 28 1
imp 1237 92
all 1238
imp 1239 92
= 281 125
imp 1241 92
all 1242
imp 1243 92
= 629 148
imp 1245 92
all 1246
imp 1247 92
imp 134 1248
imp 1244 1249
= 281 140
imp 1251 92
all 1252
imp 1253 92
+ 140 8
= 612 1255
imp 1256 92
all 1257
imp 1258 92
imp 121 1259
imp 1254 1260
all 1261
= 612 148
imp 1263 92
all 1264
imp 1265 92
imp 121 1266
imp 1244 1267
all 1268
all 1269
spec 157 54 573
spec 1270 8 1271
spec 1262 8 1272
spec 1250 1 1273
mp 426 1274 573
imp 533 134
spec 123 8 573
spec 1276 1 1277
mp 275 1278 573
mp 1240 1275 1279
mp 616 1236 1280
mp 608 610 1281
intro 1282
mp 276 601 1283
mp 217 573 1284
mp 237 573 573
intro 1286
intro 1287
mp 249 573 1288
intro 1289
dne 1290
mp 237 573 1291
mp 501 573 573
intro 1293
intro 1294
mp 503 573 1295
intro 1296
dne 1297
spec 500 0 1298
intro 1299
gen 1300
mp 581 1292 1301
intro 1302
mp 584 573 1303
mp 241 1304 573
intro 1305
mp 594 1285 1306
intro 1307
mp 597 598 1308
intro 1309
intro 1310
mp 241 573 573
intro 1312
intro 1313
mp 525 573 1314
intro 1315
dne 1316
mp 241 1311 1317
intro 1318
mp 250 573 573
intro 1320
intro 1321
mp 525 573 1322
intro 1323
dne 1324
mp 250 1319 1325
mp 592 573 1326
intro 1327
gen 1328
mp 528 575 1329
intro 1330
dne 1331
intro 1332
intro 1333
gen 1334
intro 1335
v n7
* 1337 8
+ 1338 552
* 551 8
+ 1340 140
+ 1339 1341
= 1342 0
* 553 0
+ 1344 555
+ 1337 551
* 1346 8
+ 552 140
+ 1347 1348
= 1349 0
+ 73 555
+ 161 1348
+ 161 0
= 1352 1353
refl 1351
law 1355
subst 1354 555 8 573 1356
+ 67 1348
= 1349 1358
refl 1345
law 1360
subst 1359 553 20 573 1361
subst 1350 1351 562 1357 1362
* 0 552
* 0 551
+ 125 140
+ 1365 1366
+ 1364 1367
= 0 1349
+ 1364 1365
+ 1370 1366
* 8 551
* 8 1337
+ 1372 1373
+ 1374 0
+ 1373 0
+ 1372 1376
= 1375 1377
* 20 1337
+ 1379 8
+ 1380 0
+ 1379 11
= 1381 1382
all 1383
spec 26 1364 573
spec 1384 1365 1385
spec 1378 1366 1386
+ 1370 555
+ 1374 1348
= 1389 1375
+ 552 0
+ 0 552
= 1391 1392
spec 18 140 573
spec 1393 125 1394
refl 1388
law 1396
subst 1390 555 1366 1395 1397
+ 0 1348
= 1349 1399
= 1347 0
+ 552 551
* 1402 0
+ 551 1337
* 1404 8
= 1405 0
+ 559 557
+ 1340 1338
= 1408 0
+ 1364 557
+ 1372 1338
+ 1372 0
= 1411 1412
* 1337 0
* 0 1337
= 1414 1415
spec 69 551 573
spec 1416 0 1417
refl 1410
law 1419
subst 1413 557 1365 1418 1420
+ 0 1338
= 1408 1422
= 557 1365
spec 69 552 573
spec 1424 0 1425
refl 1407
law 1427
subst 1423 559 1364 1426 1428
subst 1409 1410 1370 1421 1429
* 1404 0
+ 557 1414
= 1431 1432
+ 1337 8
* 1434 0
+ 1414 62
= 1435 1436
all 1437
spec 83 552 573
spec 1438 551 1439
spec 1433 0 1440
subst 1406 1407 1370 1430 1441
= 1347 67
+ 1337 0
+ 0 1337
= 1444 1445
spec 18 551 573
spec 1446 552 1447
refl 1344
law 1449
subst 1443 553 1402 1448 1450
subst 1401 1403 1370 1442 1451
subst 1400 1344 1370 1452 1361
subst 1350 1388 1371 1398 1453
subst 1350 1371 1368 1387 1454
subst 1369 1345 1368 1455 1361
+ 1365 140
+ 1364 125
+ 1457 1458
+ 1373 552
+ 1372 140
+ 1460 1461
= 1462 0
+ 1364 1366
+ 1365 1464
+ 1373 1412
= 1466 1377
v n8
* 20 1468
+ 1469 11
+ 1469 0
+ 8 1471
= 1470 1472
all 1473
spec 37 1365 573
spec 1474 1364 1475
spec 1467 1366 1476
+ 140 1458
+ 1365 1478
+ 552 1461
+ 1373 1480
= 1481 1376
= 1480 0
+ 1364 555
+ 1372 1348
= 1485 1412
refl 1484
law 1487
subst 1486 555 1366 1395 1488
+ 552 1412
+ 1372 1391
= 1490 1491
+ 551 11
+ 551 0
+ 8 1494
= 1493 1495
all 1496
spec 37 140 573
spec 1497 1364 1498
spec 1492 125 1499
subst 1483 1484 1464 1489 1500
refl 1479
law 1502
subst 1482 1478 1464 1501 1503
+ 1460 0
+ 1373 1391
= 1505 1506
+ 1469 8
+ 1508 0
= 1509 1470
all 1510
spec 26 1365 573
spec 1511 140 1512
spec 1507 1458 1513
subst 1463 1479 1465 1504 1514
subst 1463 1465 1368 1477 1515
+ 1457 560
+ 1460 1341
= 1518 1505
+ 0 140
= 1341 1520
refl 560
law 1522
subst 1521 559 1364 1426 1523
refl 1517
law 1525
subst 1519 560 1458 1524 1526
+ 0 1341
= 1342 1528
= 1339 1392
refl 558
law 1531
subst 1530 557 1365 1418 1532
refl 561
law 1534
subst 1529 558 1457 1533 1535
subst 1343 1517 1459 1527 1536
subst 1343 1459 1368 1516 1537
subst 1343 1368 1345 1456 1538
subst 1343 1345 562 1363 1539
intro 1540
intro 1541
gen 1542
gen 1543
gen 1544
gen 1545
gen 1546
gen 1547
gen 1548
mp 572 1336 1549
intro 1550
+ 692 8
= 0 1552
= 1552 0
spec 6 0 573
= 1552 16
spec 52 20 573
refl 545
law 1558
subst 1556 544 1 1557 1559
subst 1554 5 0 1555 1560
subst 1553 545 0 1561 1559
subst 533 0 545 1562 573
intro 1563
gen 1564
gen 1565
gen 1566
mp 550 1551 1567
intro 1568
= 9 0
+ 0 54
spec 18 0 573
spec 17 54 1572
+ 8 54
= 0 1574
= 1574 0
s 2
= 655 206
add0 0
law 1579
refl 1577
law 1581
subst 1578 2 0 1580 1582
addS 0 1
law 1584
subst 1576 1577 206 1583 1585
refl 1571
law 1587
subst 1575 1571 206 1586 1588
subst 1570 1571 281 1573 1589
gen 1590
mp 543 1569 1591
intro 1592
= 555 0
+ 8 20
+ 20 125
= 1596 28
refl 1595
law 1598
subst 1597 20 0 573 1599
+ 0 125
= 555 1601
refl 534
law 1603
subst 1602 125 8 573 1604
subst 1594 1595 11 1600 1605
intro 1606
intro 1607
gen 1608
gen 1609
gen 1610
gen 1611
mp 541 1593 1612
intro 1613
imp 300 530
all 1615
all 1616
= 10 9
imp 1618 92
all 1619
imp 1620 92
= 10 181
imp 1622 92
all 1623
imp 1624 92
imp 1625 530
spec 1616 206 573
spec 1626 0 1627
spec 105 206 573
mp 1621 1628 1629
gen 1630
intro 1631
all 1626
imp 1616 1633
all 1634
= 10 1
imp 1636 92
all 1637
imp 1638 92
imp 1639 530
all 1640
ind 1616
spec 194 0 573
= 182 1
imp 1644 92
all 1645
imp 1646 92
imp 110 199
imp 1647 1648
= 463 20
imp 1650 92
all 1651
imp 1652 92
= 463 8
imp 1654 92
all 1655
imp 1656 92
imp 121 1657
imp 1653 1658
all 1659
spec 138 206 573
spec 1660 1 1661
spec 1649 0 1662
mp 1639 1663 573
spec 110 0 573
mp 110 1664 1665
mp 193 1643 1666
intro 1667
dne 1668
intro 1669
gen 1670
mp 1641 1642 1671
spec 311 0 573
imp 837 92
imp 1674 237
imp 285 1675
spec 223 54 573
spec 1676 0 1677
imp 906 92
imp 1679 285
imp 110 1680
spec 223 1 573
spec 1681 0 1682
mp 110 1683 1665
subst 204 1 0 573 950
mp 204 573 1685
intro 1686
mp 1679 1684 1687
mp 285 1678 1688
subst 242 54 0 573 935
mp 242 573 1690
intro 1691
mp 1674 1689 1692
mp 237 1673 1693
mp 251 1694 573
imp 250 494
imp 1696 92
imp 1697 92
all 1698
imp 1699 92
= 10 125
imp 1701 92
all 1702
imp 1703 92
imp 1704 530
spec 1705 0 573
mp 300 1706 573
imp 237 1674
spec 202 54 573
spec 1708 0 1709
mp 237 1710 573
refl 0
law 1712
subst 244 0 54 573 1713
mp 837 1711 1714
intro 1715
mp 243 1707 1716
= 62 140
imp 1718 92
all 1719
imp 1720 92
imp 1721 92
imp 250 1722
imp 1723 92
imp 1724 92
all 1725
imp 1726 92
spec 1725 0 573
= 73 125
imp 1729 92
all 1730
imp 1731 92
imp 321 274
imp 1732 1733
spec 325 0 573
spec 324 8 1735
spec 1734 20 1736
mp 241 1737 573
mp 1732 1738 573
mp 493 1320 1739
intro 1740
mp 1697 1728 1741
intro 1742
intro 1743
mp 241 1744 1317
intro 1745
mp 250 1746 1325
intro 1747
mp 526 1748 573
mp 1727 573 1749
intro 1750
gen 1751
mp 528 1717 1752
intro 1753
dne 1754
intro 1755
mp 300 573 573
intro 1757
intro 1758
mp 302 573 1759
intro 1760
dne 1761
mp 300 1756 1762
intro 1763
mp 302 573 1288
intro 1765
dne 1766
mp 237 1764 1767
intro 1768
mp 303 573 573
intro 1770
intro 1771
mp 305 573 1772
intro 1773
dne 1774
mp 303 1769 1775
intro 1776
mp 305 573 1314
intro 1778
dne 1779
mp 241 1777 1780
intro 1781
mp 306 1782 573
mp 1700 573 1783
intro 1784
gen 1785
mp 308 1695 1786
intro 1787
dne 1788
mp 529 573 1789
intro 1790
imp 95 92
imp 250 1792
imp 1793 92
spec 527 0 573
spec 95 0 573
mp 95 1320 1796
intro 1797
mp 1794 1795 1798
intro 1799
mp 529 573 1800
intro 1801
mp 251 1791 1802
intro 1803
dne 1804
mp 529 573 1805
intro 1806
* 232 0
= 1808 8
imp 1809 92
all 1810
imp 1811 92
imp 1812 92
imp 524 1813
imp 1814 92
spec 527 232 573
mp 524 573 573
subst 244 0 1 573 1713
spec 100 232 573
subst 1812 1 0 1818 1819
mp 1812 1817 1820
intro 1821
mp 1815 1816 1822
intro 1823
mp 529 573 1824
intro 1825
mp 205 1807 1826
intro 1827
dne 1828
intro 1829
intro 1830
= 10 140
imp 1832 92
all 1833
imp 1834 92
imp 1835 530
spec 1836 0 573
= 28 125
imp 1838 92
all 1839
imp 1840 92
= 182 125
imp 1842 92
all 1843
imp 1844 92
imp 134 199
imp 1845 1846
spec 1660 8 1661
spec 1847 20 1848
mp 300 1849 573
= 182 377
imp 1851 92
all 1852
imp 1853 92
= 463 9
imp 1855 92
all 1856
imp 1857 92
imp 1858 134
spec 230 8 573
spec 1859 20 1860
mp 1854 1861 573
mp 1841 1850 1862
mp 1704 1837 1863
intro 1864
gen 1865
mp 1616 1831 1866
intro 1867
gen 1868
intro 1869
gen 1870
mp 1635 1672 1871
mp 1617 1632 1872
mp 531 1614 1873
intro 1874
= 11 54
imp 1876 92
all 1877
imp 1878 92
imp 517 92
imp 1879 1880
imp 237 1881
all 1882
s 232
+ 1884 0
* 232 232
= 1885 1886
imp 1887 92
all 1888
imp 1889 92
= 1885 351
imp 1891 92
all 1892
imp 1893 92
imp 217 1880
imp 237 1895
all 1896
imp 1897 524
imp 1894 1898
imp 513 1899
spec 508 232 573
spec 1900 54 1901
+ 232 1
= 1903 232
spec 511 1 573
= 1903 0
+ 54 54
= 0 1907
= 1907 0
s 763
= 1910 206
add0 54
law 1912
refl 1910
law 1914
subst 1911 763 54 1913 1915
addS 54 1
law 1917
subst 1909 1910 232 1916 1918
refl 1907
law 1920
subst 1908 1907 232 1919 1921
refl 232
law 1923
subst 518 232 1907 1922 1924
+ 1907 1
add0 1907
law 1927
= 1903 2
refl 1903
law 1930
subst 1929 232 1907 1922 1931
subst 1906 1926 1907 1928 1932
subst 1906 1907 232 1925 1933
mp 1904 1905 1934
intro 1935
mp 513 1902 1936
+ 1884 54
= 1938 1886
spec 1888 54 573
= 1938 0
+ 54 1907
+ 54 1942
= 0 1886
= 1886 0
* 1907 1907
= 1946 0
+ 1907 1907
+ 1907 0
+ 54 281
= 1949 1950
+ 654 0
+ 54 11
= 1952 1953
all 1954
spec 26 54 573
spec 1955 54 1956
spec 1951 1907 1957
* 54 1907
+ 1959 1959
= 1960 0
+ 1907 1959
= 1962 1949
= 1959 0
+ 333 333
= 1965 0
+ 54 333
= 1967 281
spec 59 54 573
refl 1967
law 1970
subst 1968 333 54 1969 1971
+ 0 333
= 1965 1973
refl 1965
law 1975
subst 1974 333 54 1969 1976
subst 1966 1967 1907 1972 1977
* 54 281
+ 333 58
= 1979 1980
* 54 11
+ 664 58
= 1982 1983
all 1984
spec 77 54 573
spec 1985 54 1986
spec 1981 54 1987
subst 1964 1965 1907 1978 1988
refl 1962
law 1990
subst 1963 1959 1907 1989 1991
+ 0 1959
= 1960 1993
refl 1960
law 1995
subst 1994 1959 1907 1989 1996
subst 1961 1962 1948 1992 1997
* 1907 0
+ 58 58
= 1999 2000
* 654 0
+ 58 62
= 2002 2003
all 2004
spec 83 54 573
spec 2005 54 2006
spec 2001 1907 2007
subst 1947 1960 1948 1998 2008
subst 1947 1948 1943 1958 2009
* 1907 232
= 2011 1999
refl 2011
law 2013
subst 2012 232 1907 1922 2014
* 0 232
= 1886 2016
refl 1886
law 2018
subst 2017 232 1907 1922 2019
subst 1945 2011 1946 2015 2020
subst 1945 1946 1943 2010 2021
subst 1944 1886 1943 2022 2019
+ 1942 54
= 2024 0
+ 1907 54
+ 54 2026
= 2027 281
spec 1951 54 1957
refl 2027
law 2030
subst 2028 2026 1942 2029 2031
+ 1942 0
+ 54 1949
= 2033 2034
spec 1955 1907 1956
spec 2035 54 2036
subst 2025 2027 1943 2032 2037
= 1938 1571
= 1884 0
s 1907
= 0 2026
= 2026 0
s 1926
= 2044 206
refl 2044
law 2046
subst 2045 1926 1907 1928 2047
addS 1907 1
law 2049
subst 2043 2044 2041 2048 2050
refl 2026
law 2052
subst 2042 2026 2041 2051 2053
= 1884 206
refl 1884
law 2056
subst 2055 232 1907 1922 2057
subst 2040 2041 2026 2054 2058
subst 2040 2026 1942 2029 2059
refl 1938
law 2061
subst 2039 1884 1942 2060 2062
subst 1941 2024 1943 2038 2063
subst 1941 1943 1886 2023 2064
mp 1939 1940 2065
intro 2066
mp 1890 1937 2067
= 233 54
imp 2069 92
all 2070
imp 2071 92
spec 194 54 573
imp 121 237
imp 411 2074
all 2075
spec 138 232 573
spec 2076 0 2077
spec 2075 54 2078
mp 237 2079 573
mp 1879 2080 573
mp 2072 2073 2081
intro 2082
intro 2083
intro 2084
gen 2085
mp 1883 2068 2086
mp 524 1875 2087
intro 2088
= 357 140
imp 2090 92
all 2091
imp 2092 92
= 418 351
imp 2094 92
all 2095
imp 2096 92
imp 2097 92
imp 2093 2098
imp 2099 92
imp 2100 121
all 2101
imp 2102 494
imp 237 2103
all 2104
imp 2105 92
imp 411 2106
imp 2107 92
imp 504 2108
imp 2108 504
imp 2110 92
imp 2109 2111
spec 488 8 573
mp 2110 573 573
intro 2114
intro 2115
mp 2112 2113 2116
intro 2117
dne 2118
mp 411 573 573
imp 579 1722
imp 237 2121
spec 2122 0 573
mp 237 2123 573
imp 1657 92
imp 2125 579
spec 346 8 573
spec 2126 0 2127
imp 2100 92
all 2129
spec 399 20 573
= 418 140
imp 2132 92
all 2133
imp 2134 92
spec 194 125 573
* 377 377
+ 2137 0
= 2138 140
imp 2139 92
all 2140
imp 2141 92
= 418 2137
imp 2143 92
all 2144
imp 2145 92
s 552
+ 2147 0
* 417 417
= 2148 2149
imp 2150 92
all 2151
imp 2152 92
+ 2149 0
= 2154 8
imp 2155 92
all 2156
imp 2157 92
= 2148 8
imp 2159 92
all 2160
imp 2161 92
imp 2158 2162
imp 2153 2163
s 551
+ 2165 0
= 2166 20
imp 2167 92
all 2168
imp 2169 92
= 2166 8
imp 2171 92
all 2172
imp 2173 92
imp 121 2174
imp 2170 2175
all 2176
* 181 181
spec 138 377 573
spec 2177 2178 2179
spec 2164 125 2180
mp 2146 2181 573
= 2138 348
imp 2183 92
all 2184
imp 2185 92
= 2154 453
imp 2187 92
all 2188
imp 2189 92
= 454 8
imp 2191 92
all 2192
imp 2193 92
imp 2194 2158
imp 2190 2195
* 2147 2147
+ 2197 0
= 2198 20
imp 2199 92
all 2200
imp 2201 92
= 2198 8
imp 2203 92
all 2204
imp 2205 92
imp 121 2206
imp 2202 2207
all 2208
* 0 0
spec 138 2178 573
spec 2209 2210 2211
spec 2196 125 2212
= 418 20
imp 2214 92
all 2215
imp 2216 92
= 418 8
imp 2218 92
all 2219
imp 2220 92
= 2154 72
imp 2222 92
all 2223
imp 2224 92
imp 2221 2225
imp 2217 2226
= 2148 125
imp 2228 92
all 2229
imp 2230 92
* 2147 20
+ 2232 0
= 2233 161
imp 2234 92
all 2235
imp 2236 92
imp 121 2237
imp 2231 2238
all 2239
= 2166 125
imp 2241 92
all 2242
imp 2243 92
* 2165 20
+ 2245 0
= 2246 161
imp 2247 92
all 2248
imp 2249 92
imp 121 2250
imp 2244 2251
all 2252
all 2253
spec 170 181 573
spec 2254 0 2255
spec 2240 181 2256
spec 2227 0 2257
imp 134 2221
imp 422 2259
= 2148 20
imp 2261 92
all 2262
imp 2263 92
imp 121 2162
imp 2264 2265
all 2266
spec 138 181 573
spec 2267 8 2268
spec 2260 0 2269
mp 1653 2270 573
= 357 552
imp 2272 92
all 2273
imp 2274 92
= 2148 351
imp 2276 92
all 2277
imp 2278 92
imp 2279 92
imp 2275 2280
imp 2281 92
imp 2282 134
spec 2283 0 573
mp 2100 2284 573
mp 121 2271 2285
mp 1657 2258 2286
mp 1657 2287 2286
mp 2186 2213 2288
mp 2093 573 573
intro 2290
intro 2291
mp 2099 573 2292
intro 2293
dne 2294
mp 2093 2289 2295
mp 2142 2182 2296
mp 2135 2136 2297
mp 92 573 2298
intro 2299
gen 2300
mp 2130 2131 2301
intro 2302
dne 2303
intro 2304
mp 344 2128 2305
mp 217 2124 2306
mp 493 2307 573
intro 2308
intro 2309
intro 2310
gen 2311
mp 2105 2120 2312
intro 2313
mp 2108 2119 2314
intro 2315
intro 2316
intro 2317
gen 2318
gen 2319
mp 509 2089 2320
intro 2321
imp 470 92
all 2323
spec 399 8 573
= 233 125
imp 2326 92
all 2327
imp 2328 92
= 0 125
imp 243 2330
imp 1721 2331
all 2332
imp 2333 92
imp 2329 2334
imp 2335 92
imp 1657 251
imp 2329 2337
imp 321 2338
spec 415 8 573
spec 2339 20 2340
mp 1732 2341 573
mp 411 2342 573
= 463 181
imp 2344 92
all 2345
imp 2346 92
imp 199 1657
imp 2347 2348
imp 121 2221
imp 2217 2350
all 2351
spec 138 9 573
spec 2352 206 2353
spec 2349 20 2354
imp 134 1858
spec 188 8 573
spec 2356 0 2357
imp 2100 134
spec 2359 0 573
mp 470 2360 573
mp 121 2358 2361
mp 186 2355 2362
imp 2100 1835
spec 451 20 573
mp 2329 573 573
intro 2366
intro 2367
mp 2335 573 2368
intro 2369
dne 2370
mp 2329 2365 2371
spec 2364 0 2372
mp 470 2373 573
mp 1704 2363 2374
mp 1845 2343 2375
mp 2336 2376 573
mp 92 573 2377
intro 2378
gen 2379
mp 2324 2325 2380
intro 2381
dne 2382
intro 2383
intro 2384
intro 2385
gen 2386
mp 480 1292 2387
intro 2388
intro 2389
mp 484 573 2390
mp 237 1673 573
mp 251 2392 573
imp 2282 121
all 2394
imp 2395 1722
imp 237 2396
spec 2397 0 573
= 20 1
imp 2399 92
spec 279 0 573
spec 278 20 2401
= 67 20
spec 491 8 573
* 8 20
= 2405 0
= 0 72
* 0 20
= 73 2408
spec 69 8 573
spec 2409 0 2410
refl 62
law 2412
subst 2407 62 67 2411 2413
subst 2406 62 20 573 2414
mp 2403 2404 2415
intro 2416
mp 493 2402 2417
= 1 20
imp 285 1679
spec 202 1 573
spec 2420 20 2421
= 281 232
imp 2423 92
all 2424
imp 2425 92
imp 237 285
imp 2426 2427
imp 121 285
imp 426 2429
all 2430
spec 138 54 573
spec 2431 232 2432
spec 2428 20 2433
spec 115 54 573
mp 2426 2434 2435
mp 2329 2436 573
mp 1244 2422 2437
refl 20
law 2439
subst 2330 20 1 573 2440
mp 2419 2438 2441
intro 2442
mp 2400 2418 2443
mp 204 2444 1685
intro 2445
mp 1679 1684 2446
mp 285 1678 2447
= 8 20
imp 533 92
imp 1657 2450
spec 202 8 573
spec 2451 20 2452
mp 1845 2453 573
= 73 20
spec 56 8 573
subst 2455 54 0 1714 2456
subst 2407 62 8 2457 2413
subst 533 62 20 573 2458
mp 2449 2454 2459
intro 2460
mp 242 2461 1690
intro 2462
mp 1674 2448 2463
mp 237 2398 2464
= 454 140
imp 2466 92
all 2467
imp 2468 92
* 125 125
+ 2470 0
= 2471 552
imp 2472 92
all 2473
imp 2474 92
imp 2475 2283
= 454 551
imp 2477 92
all 2478
imp 2479 92
= 357 551
imp 2481 92
all 2482
imp 2483 92
= 2166 351
imp 2485 92
all 2486
imp 2487 92
imp 2488 92
imp 2484 2489
imp 2490 92
imp 2491 121
imp 2480 2492
all 2493
spec 474 125 573
spec 2494 8 2495
spec 2476 0 2496
* 125 20
+ 2498 0
= 2499 140
imp 2500 92
all 2501
imp 2502 92
= 454 2498
imp 2504 92
all 2505
imp 2506 92
* 140 125
= 2471 2508
imp 2509 92
all 2510
imp 2511 92
+ 2508 0
= 2513 8
imp 2514 92
all 2515
imp 2516 92
= 2471 8
imp 2518 92
all 2519
imp 2520 92
imp 2517 2521
imp 2512 2522
* 140 140
+ 2524 0
= 2525 20
imp 2526 92
all 2527
imp 2528 92
= 2525 8
imp 2530 92
all 2531
imp 2532 92
imp 121 2533
imp 2529 2534
all 2535
spec 138 348 573
spec 2536 72 2537
spec 2523 125 2538
= 28 20
imp 2540 92
all 2541
imp 2542 92
= 126 140
imp 2544 92
all 2545
imp 2546 92
* 140 8
= 2471 2548
imp 2549 92
all 2550
imp 2551 92
imp 134 2552
imp 2547 2553
= 141 552
imp 2555 92
all 2556
imp 2557 92
* 552 8
= 160 2559
imp 2560 92
all 2561
imp 2562 92
imp 121 2563
imp 2558 2564
all 2565
= 1391 125
imp 2567 92
all 2568
imp 2569 92
* 552 20
+ 2571 0
= 2572 161
imp 2573 92
all 2574
imp 2575 92
imp 121 2576
imp 2570 2577
all 2578
all 2579
spec 170 8 573
spec 2580 20 2581
spec 2566 8 2582
spec 2554 8 2583
imp 130 92
= 141 8
imp 2586 92
all 2587
imp 2588 92
imp 2589 92
= 11 140
imp 2591 92
all 2592
imp 2593 92
imp 2590 2594
spec 219 20 573
spec 2595 8 2596
mp 2585 2597 573
mp 1841 2584 2598
spec 105 8 573
mp 2543 2599 2600
mp 2507 2539 2601
= 72 125
= 2498 0
imp 2604 2517
spec 123 72 573
spec 2605 125 2606
mp 2603 2607 573
mp 2503 2602 2608
mp 2469 2497 2609
mp 2100 2610 573
intro 2611
gen 2612
mp 2102 2465 2613
mp 493 2614 2417
mp 92 573 2615
intro 2616
all 2359
spec 2397 8 573
mp 411 2619 573
= 2471 140
imp 2621 92
all 2622
imp 2623 92
= 2525 552
imp 2625 92
all 2626
imp 2627 92
imp 2282 2589
imp 2628 2629
spec 2494 20 2495
spec 2630 0 2631
= 2471 2498
imp 2633 92
all 2634
imp 2635 92
= 2525 2508
imp 2637 92
all 2638
imp 2639 92
imp 2517 2533
imp 2640 2641
* 552 552
+ 2643 0
= 2644 20
imp 2645 92
all 2646
imp 2647 92
= 2644 8
imp 2649 92
all 2650
imp 2651 92
imp 121 2652
imp 2648 2653
all 2654
spec 138 453 573
spec 2655 72 2656
spec 2642 125 2657
= 126 125
imp 2659 92
all 2660
imp 2661 92
= 141 140
imp 2663 92
all 2664
imp 2665 92
= 2525 2548
imp 2667 92
all 2668
imp 2669 92
imp 2589 2670
imp 2666 2671
= 1391 552
imp 2673 92
all 2674
imp 2675 92
= 2572 2559
imp 2677 92
all 2678
imp 2679 92
imp 121 2680
imp 2676 2681
all 2682
= 1494 125
imp 2684 92
all 2685
imp 2686 92
* 551 20
+ 2688 0
= 2689 161
imp 2690 92
all 2691
imp 2692 92
imp 121 2693
imp 2687 2694
all 2695
all 2696
spec 170 20 573
spec 2697 20 2698
spec 2683 20 2699
spec 2672 8 2700
spec 105 20 573
mp 2662 2701 2702
mp 130 2703 573
mp 2636 2658 2704
mp 2503 2705 2608
mp 2624 2632 2706
mp 2100 2707 573
intro 2708
gen 2709
mp 2618 2620 2710
mp 1732 2711 573
mp 92 573 2712
intro 2713
mp 213 2617 2714
intro 2715
dne 2716
mp 92 573 2717
intro 2718
gen 2719
mp 240 573 2720
intro 2721
dne 2722
intro 2723
mp 300 2724 1762
intro 2725
mp 237 2726 1767
intro 2727
mp 303 2728 1775
intro 2729
mp 241 2730 1780
intro 2731
mp 306 2732 573
mp 92 573 2733
intro 2734
gen 2735
mp 308 2393 2736
intro 2737
dne 2738
intro 2739
dne 2740
intro 2741
mp 480 573 573
intro 2743
intro 2744
mp 482 573 2745
intro 2746
dne 2747
mp 480 2742 2748
intro 2749
mp 482 573 1288
intro 2751
dne 2752
mp 237 2750 2753
intro 2754
mp 483 2755 573
intro 2756
mp 485 2391 2757
intro 2758
gen 2759
mp 489 2322 2760
intro 2761
spec 346 0 573
spec 345 8 2763
= 463 125
imp 2765 92
all 2766
imp 2767 92
spec 194 20 573
+ 351 0
= 2770 125
imp 2771 92
all 2772
imp 2773 92
= 418 2178
imp 2775 92
all 2776
imp 2777 92
+ 2178 0
= 2779 8
imp 2780 92
all 2781
imp 2782 92
imp 2783 2221
imp 2778 2784
* 206 206
spec 2267 2786 2268
spec 2785 20 2787
mp 467 573 573
intro 2789
intro 2790
mp 469 573 2791
intro 2792
dne 2793
mp 467 2788 2794
= 2770 453
imp 2796 92
all 2797
imp 2798 92
= 2779 2470
imp 2800 92
all 2801
imp 2802 92
imp 2521 2783
imp 2803 2804
= 2138 20
imp 2806 92
all 2807
imp 2808 92
= 2138 8
imp 2810 92
all 2811
imp 2812 92
imp 121 2813
imp 2809 2814
all 2815
spec 138 2786 573
spec 2816 348 2817
spec 2805 20 2818
= 2779 161
imp 2820 92
all 2821
imp 2822 92
imp 199 2823
imp 1845 2824
= 463 140
imp 2826 92
all 2827
imp 2828 92
* 377 20
+ 2830 0
= 2831 2548
imp 2832 92
all 2833
imp 2834 92
imp 121 2835
imp 2829 2836
all 2837
* 417 20
+ 2839 0
= 2840 161
imp 2841 92
all 2842
imp 2843 92
imp 121 2844
imp 422 2845
all 2846
all 2847
spec 170 206 573
spec 2848 8 2849
spec 2838 206 2850
spec 2825 8 2851
mp 300 2852 573
mp 300 2853 573
mp 2799 2819 2854
mp 458 2855 573
mp 2774 2795 2856
mp 2768 2769 2857
intro 2858
mp 301 2764 2859
intro 2860
intro 2861
gen 2862
gen 2863
gen 2864
mp 475 2762 2865
intro 2866
imp 470 1704
imp 2329 2868
spec 448 8 573
spec 2869 0 2870
mp 411 2871 573
mp 376 2872 573
intro 2873
gen 2874
intro 2875
gen 2876
mp 452 2867 2877
intro 2878
imp 134 92
imp 2880 1704
spec 342 8 573
spec 2881 0 2882
= 182 20
imp 2884 92
all 2885
imp 2886 92
spec 194 8 573
= 454 20
imp 2889 92
all 2890
imp 2891 92
= 182 453
imp 2893 92
all 2894
imp 2895 92
= 463 2470
imp 2897 92
all 2898
imp 2899 92
imp 2521 1657
imp 2900 2901
spec 2352 348 2353
spec 2902 8 2903
spec 444 8 573
mp 411 2905 573
mp 2896 2904 2906
= 454 348
imp 2908 92
all 2909
imp 2910 92
= 2471 453
imp 2912 92
all 2913
imp 2914 92
imp 2194 2521
imp 2915 2916
spec 2536 2210 2537
spec 2917 8 2918
= 2471 72
imp 2920 92
all 2921
imp 2922 92
imp 134 2923
imp 130 2924
spec 2580 0 2581
spec 168 8 2926
spec 2925 0 2927
mp 121 2928 573
mp 121 2929 573
mp 2911 2919 2930
mp 369 573 573
intro 2932
intro 2933
mp 375 573 2934
intro 2935
dne 2936
mp 369 2931 2937
mp 2892 2907 2938
mp 2887 2888 2939
intro 2940
mp 213 2883 2941
intro 2942
intro 2943
gen 2944
gen 2945
mp 449 2879 2946
intro 2947
s 664
+ 2949 0
= 2950 348
imp 2951 92
all 2952
imp 2953 92
= 10 2949
imp 2955 92
all 2956
imp 2957 92
s 680
= 182 2959
imp 2960 92
all 2961
imp 2962 92
+ 2959 0
= 2964 8
imp 2965 92
all 2966
imp 2967 92
imp 2968 199
imp 2963 2969
s 58
spec 1660 2971 1661
spec 2970 2210 2972
= 206 2971
imp 1570 199
spec 123 206 573
spec 2975 2971 2976
= 0 2949
= 2949 0
= 2949 206
spec 59 0 573
refl 2971
law 2982
subst 2980 58 0 2981 2983
subst 2979 206 1571 1589 2984
subst 2979 1571 281 1573 2985
subst 2978 2971 281 2986 2983
subst 1570 281 2971 2987 1590
mp 2974 2977 2988
mp 2958 2973 2989
= 2964 453
imp 2991 92
all 2992
imp 2993 92
imp 2194 2968
imp 2994 2995
s 694
+ 2997 0
= 2998 20
imp 2999 92
all 3000
imp 3001 92
= 2998 8
imp 3003 92
all 3004
imp 3005 92
imp 121 3006
imp 3002 3007
all 3008
spec 138 2971 573
spec 3009 2210 3010
spec 2996 2210 3011
= 2964 72
imp 3013 92
all 3014
imp 3015 92
imp 121 3016
imp 426 3017
imp 411 3018
= 2964 161
imp 3020 92
all 3021
imp 3022 92
imp 121 3023
imp 426 3024
imp 2329 3025
all 3026
all 3027
spec 438 54 573
spec 3028 0 3029
spec 3027 0 3030
spec 3019 0 3031
mp 237 3032 573
spec 2428 0 2433
mp 2426 3034 2435
mp 237 3035 573
mp 285 3033 3036
spec 105 0 573
mp 105 3037 3038
mp 2954 3012 3039
= 2210 2210
= 348 0
imp 3042 2194
spec 123 2210 573
spec 3043 2210 3044
refl 2210
law 3046
mp 3041 3045 3047
mp 361 3040 3048
mp 2954 2990 3049
intro 3050
gen 3051
mp 445 2948 3052
intro 3053
= 428 2839
imp 3055 92
all 3056
imp 3057 92
* 552 125
s 3059
+ 3060 0
* 2147 125
= 3061 3062
imp 3063 92
all 3064
imp 3065 92
+ 3062 0
= 3067 8
imp 3068 92
all 3069
imp 3070 92
= 3061 8
imp 3072 92
all 3073
imp 3074 92
imp 3071 3075
imp 3066 3076
* 551 140
s 3078
+ 3079 0
= 3080 20
imp 3081 92
all 3082
imp 3083 92
= 3080 8
imp 3085 92
all 3086
imp 3087 92
imp 121 3088
imp 3084 3089
all 3090
* 377 8
s 161
spec 138 3093 573
spec 3091 3092 3094
spec 3077 73 3095
+ 159 54
+ 3097 0
= 3098 2839
imp 3099 92
all 3100
imp 3101 92
= 428 3097
imp 3103 92
all 3104
imp 3105 92
+ 3059 54
= 3061 3107
imp 3108 92
all 3109
imp 3110 92
+ 3107 0
= 3112 8
imp 3113 92
all 3114
imp 3115 92
imp 3116 3075
imp 3111 3117
+ 161 54
spec 3091 3119 3094
spec 3118 3092 3120
= 3093 3119
= 427 0
imp 3123 3075
spec 123 3093 573
spec 3124 3119 3125
* 8 125
+ 54 3127
= 0 3097
= 3097 0
+ 3127 54
* 20 140
+ 3132 0
+ 0 3132
= 3133 3134
spec 18 3127 573
spec 3135 54 3136
= 3097 1571
* 140 0
* 0 140
= 3139 3140
spec 69 125 573
spec 3141 8 3142
refl 3119
law 3144
subst 3138 161 3127 3143 3145
subst 3130 3131 3128 3137 3146
subst 3129 3119 3128 3147 3145
s 3127
+ 3132 54
= 0 3150
= 3150 0
+ 3127 1
s 3153
+ 3132 1
s 3155
= 3156 206
add0 3127
law 3158
refl 3154
law 3160
subst 3157 3153 3127 3159 3161
addS 3127 1
law 3163
subst 3152 3154 3149 3162 3164
refl 3131
law 3166
subst 3151 3131 3149 3165 3167
= 427 206
refl 3093
law 3170
subst 3169 161 3127 3143 3171
subst 3123 3149 3131 3168 3172
subst 3123 3131 3128 3137 3173
subst 3123 3128 3119 3148 3174
mp 3122 3126 3175
mp 3106 3121 3176
+ 159 20
+ 3178 0
= 3179 2839
imp 3180 92
all 3181
imp 3182 92
= 3098 3178
imp 3184 92
all 3185
imp 3186 92
+ 3059 125
= 3112 3188
imp 3189 92
all 3190
imp 3191 92
+ 3188 0
= 3193 8
imp 3194 92
all 3195
imp 3196 92
imp 3197 3116
imp 3192 3198
+ 3078 54
+ 3200 0
= 3201 20
imp 3202 92
all 3203
imp 3204 92
= 3201 8
imp 3206 92
all 3207
imp 3208 92
imp 121 3209
imp 3205 3210
all 3211
+ 161 8
spec 138 3119 573
spec 3212 3213 3214
spec 3199 3092 3215
= 160 159
imp 3217 92
all 3218
imp 3219 92
+ 3059 0
= 3221 3059
imp 3222 92
all 3223
imp 3224 92
+ 3059 8
= 3112 3226
imp 3227 92
all 3228
imp 3229 92
imp 285 3230
imp 3225 3231
+ 3078 0
= 3233 3078
imp 3234 92
all 3235
imp 3236 92
+ 3078 20
+ 3238 0
+ 3078 8
= 3239 3240
imp 3241 92
all 3242
imp 3243 92
imp 121 3244
imp 3237 3245
all 3246
* 1337 552
+ 3248 0
= 3249 125
imp 3250 92
all 3251
imp 3252 92
+ 3248 20
+ 3254 0
= 3255 148
imp 3256 92
all 3257
imp 3258 92
imp 121 3259
imp 3253 3260
all 3261
all 3262
spec 157 161 573
spec 3263 161 3264
spec 3247 54 3265
spec 3232 8 3266
spec 105 161 573
mp 3220 3267 3268
mp 426 3269 573
mp 3187 3216 3270
= 3213 3092
= 3178 0
imp 3273 3197
spec 123 3213 573
spec 3274 3092 3275
+ 8 3127
= 0 2839
= 2839 0
* 624 8
+ 54 140
* 3281 20
= 3282 0
+ 664 161
+ 680 159
= 3285 0
+ 8 161
+ 20 159
= 3288 28
refl 3287
law 3290
subst 3289 161 3127 3143 3291
+ 0 159
= 3285 3293
refl 3284
law 3295
subst 3294 664 8 970 3296
subst 3286 3287 3277 3292 3297
* 3281 0
+ 58 3139
= 3299 3300
spec 2005 125 2006
spec 3301 8 3302
subst 3283 3284 3277 3298 3303
= 2839 2408
= 417 0
+ 125 54
= 141 1520
spec 18 125 573
spec 3308 54 3309
+ 140 54
= 0 3311
= 3311 0
= 641 206
add0 125
law 3315
refl 622
law 3317
subst 3314 621 125 3316 3318
addS 125 1
law 3320
subst 3313 622 377 3319 3321
refl 3307
law 3323
subst 3312 3307 377 3322 3324
subst 3306 3307 624 3310 3325
refl 3092
law 3327
subst 3305 377 624 3326 3328
subst 3279 3280 3277 3304 3329
subst 3278 3092 3277 3330 3328
+ 3127 8
spec 3135 8 3136
= 3178 45
refl 3213
law 3335
subst 3334 161 3127 3143 3336
subst 3273 3332 3277 3333 3337
subst 3273 3277 3092 3331 3338
mp 3272 3276 3339
mp 3183 3271 3340
mp 3102 3177 3341
mp 3058 3096 3342
= 2148 140
imp 3344 92
all 3345
imp 3346 92
= 3067 2548
imp 3348 92
all 3349
imp 3350 92
imp 134 3351
imp 3347 3352
= 2166 552
imp 3354 92
all 3355
imp 3356 92
= 2246 2559
imp 3358 92
all 3359
imp 3360 92
imp 121 3361
imp 3357 3362
all 3363
s 1337
+ 3365 0
= 3366 125
imp 3367 92
all 3368
imp 3369 92
* 3365 20
+ 3371 0
= 3372 161
imp 3373 92
all 3374
imp 3375 92
imp 121 3376
imp 3370 3377
all 3378
all 3379
spec 170 377 573
spec 3380 20 3381
spec 3364 8 3382
spec 3353 0 3383
mp 422 3384 573
mp 121 3385 573
mp 2844 3343 3386
intro 3387
intro 3388
intro 3389
gen 3390
gen 3391
gen 3392
gen 3393
mp 439 3054 3394
intro 3395
= 20 54
imp 3397 92
imp 2450 251
imp 3398 3399
imp 321 3400
spec 406 8 573
spec 3401 0 3402
mp 274 3403 573
spec 1708 8 1709
mp 411 3405 573
refl 8
law 3407
subst 498 8 54 573 3408
mp 822 3406 3409
intro 3410
mp 402 3404 3411
spec 2451 0 2452
mp 199 3413 573
mp 200 3412 3414
intro 3415
intro 3416
intro 3417
gen 3418
gen 3419
mp 416 3396 3420
intro 3421
mp 247 573 573
intro 3423
intro 3424
mp 249 573 3425
intro 3426
dne 3427
spec 246 8 3428
mp 274 3429 573
mp 402 3430 573
mp 117 573 3431
intro 3432
intro 3433
intro 3434
intro 3435
gen 3436
gen 3437
mp 407 3422 3438
intro 3439
= 357 181
imp 3441 92
all 3442
imp 3443 92
s 181
+ 3445 0
= 3446 351
imp 3447 92
all 3448
imp 3449 92
imp 3450 92
imp 3444 3451
imp 3452 92
imp 3453 92
all 3454
imp 3455 92
imp 399 3456
all 3457
= 357 1
imp 3459 92
all 3460
imp 3461 92
= 281 351
imp 3463 92
all 3464
imp 3465 92
imp 3466 92
imp 3462 3467
imp 3468 92
imp 3469 92
all 3470
imp 3471 92
ind 399
spec 3470 1 573
mp 340 3474 573
intro 3475
mp 3472 3473 3476
= 357 417
imp 3478 92
all 3479
imp 3480 92
s 417
+ 3482 0
= 3483 351
imp 3484 92
all 3485
imp 3486 92
imp 3487 92
imp 3481 3488
imp 3489 92
imp 3490 92
all 3491
imp 3492 92
imp 470 3493
spec 395 8 573
spec 3494 0 3495
mp 376 3496 573
mp 393 573 3497
intro 3498
gen 3499
mp 398 573 3500
intro 3501
dne 3502
intro 3503
gen 3504
mp 3458 3477 3505
mp 400 3440 3506
intro 3507
= 2770 181
imp 3509 92
all 3510
imp 3511 92
s 9
* 3513 3513
= 3446 3514
imp 3515 92
all 3516
imp 3517 92
imp 3518 92
imp 3512 3519
imp 3520 92
spec 391 206 573
* 3445 3445
= 10 3523
imp 3524 92
all 3525
imp 3526 92
imp 3527 92
imp 2783 3528
imp 3529 92
= 11 2178
imp 3531 92
all 3532
imp 3533 92
= 351 0
imp 3534 3535
imp 2783 3536
spec 227 2786 573
spec 3537 9 3538
= 383 8
imp 3540 92
all 3541
imp 3542 92
imp 3543 92
= 11 377
imp 3545 92
all 3546
imp 3547 92
imp 3544 3548
spec 346 9 573
spec 3549 2786 3550
mp 3451 3551 573
mp 3512 3539 3552
mp 373 573 573
intro 3554
intro 3555
mp 375 573 3556
intro 3557
dne 3558
mp 373 3553 3559
spec 364 206 573
subst 3530 2786 9 3560 3561
mp 3521 3522 3562
intro 3563
mp 393 573 3564
intro 3565
spec 391 0 573
= 28 181
imp 3568 92
all 3569
imp 3570 92
imp 134 2194
imp 458 3572
= 2471 20
imp 3574 92
all 3575
imp 3576 92
imp 121 2521
imp 3577 3578
all 3579
spec 138 2210 573
spec 3580 8 3581
spec 3573 9 3582
mp 369 3583 2937
spec 115 8 573
mp 3571 3584 3585
mp 3444 573 3586
mp 3450 3587 573
intro 3588
mp 3453 3567 3589
intro 3590
mp 393 573 3591
intro 3592
mp 3451 3566 3593
intro 3594
dne 3595
intro 3596
gen 3597
gen 3598
mp 396 3508 3599
intro 3600
spec 105 2210 573
mp 361 573 3602
spec 355 0 573
mp 355 3603 3604
intro 3605
gen 3606
mp 365 3601 3607
intro 3608
s 2210
+ 0 0
+ 3610 3611
= 3612 2786
spec 353 3611 573
+ 8 8
+ 349 3615
= 3616 0
+ 0 2210
+ 0 3618
+ 54 3619
= 0 351
* 281 281
* 654 654
= 3623 0
+ 281 3618
spec 1955 0 1956
spec 1954 3618 3626
* 0 281
+ 1979 3628
* 54 654
* 8 654
+ 3630 3631
= 3632 0
+ 281 3628
+ 654 3631
= 3635 1952
= 3631 0
+ 55 2210
* 8 54
+ 3639 348
+ 0 348
= 3640 3641
spec 56 0 573
refl 3638
law 3644
subst 3642 55 0 3643 3645
* 8 281
+ 3639 62
= 3647 3648
spec 77 0 573
spec 76 54 3650
spec 3649 0 3651
subst 3637 3638 3618 3646 3652
refl 3634
law 3654
subst 3636 3628 3618 3653 3655
+ 0 3631
= 3632 3657
= 3630 0
+ 333 664
= 3660 0
+ 54 58
+ 54 664
= 3663 281
refl 3662
law 3665
subst 3664 58 0 2981 3666
+ 0 664
= 3660 3668
refl 1980
law 3670
subst 3669 333 54 1969 3671
subst 3661 3662 281 3667 3672
spec 1981 0 1987
subst 3659 1980 281 3673 3674
refl 3629
law 3676
subst 3658 1979 281 3675 3677
subst 3633 3634 3625 3656 3678
spec 2005 0 2006
spec 2004 281 3680
subst 3624 3629 3625 3679 3681
subst 3624 3625 3620 3627 3682
* 281 206
* 654 9
= 3685 2002
refl 3684
law 3687
subst 3686 206 281 1590 3688
* 0 9
= 351 3690
refl 2786
law 3692
subst 3691 206 281 1590 3693
subst 3535 3684 3622 3689 3694
subst 3535 3622 3620 3683 3695
subst 3621 2786 3620 3696 3693
+ 54 2210
+ 3698 3611
+ 54 348
+ 3700 3615
= 3701 0
+ 2210 3611
+ 54 3703
+ 348 3615
+ 54 3705
= 3706 281
= 3705 0
+ 2210 0
+ 0 3709
+ 348 8
+ 8 3711
= 3712 11
= 357 3641
spec 18 2210 573
spec 3714 0 3715
refl 3710
law 3717
subst 3713 3709 3618 3716 3718
+ 348 11
+ 8 357
= 3720 3721
+ 453 11
+ 8 454
= 3723 3724
all 3725
spec 37 2210 573
spec 3726 0 3727
spec 3722 0 3728
subst 3708 3710 3619 3719 3729
refl 3704
law 3731
subst 3707 3703 3619 3730 3732
+ 3700 0
+ 54 357
= 3734 3735
spec 1955 2210 1956
spec 3736 3611 3737
subst 3702 3704 3620 3733 3738
+ 0 3615
= 3616 3740
= 349 0
+ 2210 54
spec 3714 54 3715
+ 348 54
= 0 3745
= 3745 0
+ 2210 1
s 3748
+ 348 1
s 3750
= 3751 206
add0 2210
law 3753
refl 3749
law 3755
subst 3752 3748 2210 3754 3756
addS 2210 1
law 3758
subst 3747 3749 3610 3757 3759
refl 3743
law 3761
subst 3746 3743 3610 3760 3762
subst 3742 3743 3698 3744 3763
refl 3612
law 3765
subst 3741 3610 3698 3764 3766
subst 3617 3699 3620 3739 3767
subst 3617 3620 2786 3697 3768
mp 3613 3614 3769
intro 3770
gen 3771
mp 356 3609 3772
intro 3773
imp 217 92
spec 342 0 573
spec 341 8 3776
mp 3775 3777 573
mp 199 573 3778
intro 3779
dne 3780
intro 3781
gen 3782
gen 3783
mp 347 3774 3784
intro 3785
spec 223 0 573
spec 222 8 3787
imp 2880 579
spec 219 8 573
spec 3789 0 3790
mp 213 3791 573
mp 217 3788 3792
spec 1276 0 1277
subst 244 0 8 573 1713
mp 117 3794 3795
mp 121 573 3796
intro 3797
mp 252 3793 3798
intro 3799
gen 3800
gen 3801
mp 343 3786 3802
intro 3803
+ 327 1
= 3805 1
spec 330 1 573
= 3805 0
add0 1
law 3809
= 3805 2
mul0 1
law 3812
refl 3805
law 3814
subst 3811 327 1 3813 3815
subst 3808 677 1 3810 3816
mp 3806 3807 3817
intro 3818
mp 332 573 3819
= 763 333
spec 335 1 573
= 0 333
refl 333
law 3824
subst 3823 333 54 1969 3825
subst 838 54 333 3826 1913
mp 3821 3822 3827
intro 3828
mp 337 3820 3829
intro 3830
mp 340 3804 3831
intro 3832
= 3139 20
imp 3834 92
all 3835
imp 3836 92
= 559 125
imp 3838 92
all 3839
imp 3840 92
* 140 62
= 3842 20
spec 3839 62 573
* 552 72
= 3845 0
* 2548 0
* 2571 8
= 3848 0
= 3848 67
refl 3847
law 3851
subst 3850 2548 125 573 3852
subst 3849 313 20 573 3853
= 0 3848
* 2571 0
* 552 73
= 3856 3857
* 1340 0
* 551 62
= 3859 3860
all 3861
spec 89 140 573
spec 3862 8 3863
spec 3858 0 3864
subst 3855 3847 3842 3865 3852
subst 3846 3847 20 3854 3866
mp 3843 3844 3867
intro 3868
mp 3841 573 3869
intro 3870
gen 3871
mp 316 573 3872
intro 3873
dne 3874
mp 3837 573 3875
intro 3876
gen 3877
mp 316 573 3878
intro 3879
dne 3880
intro 3881
intro 3882
gen 3883
gen 3884
gen 3885
mp 326 3833 3886
intro 3887
spec 263 0 573
mp 237 3889 573
mp 251 3890 573
imp 1704 92
imp 237 3892
imp 3893 92
imp 3894 92
imp 493 3895
imp 3896 92
imp 3897 92
all 3898
imp 3899 92
spec 3898 0 573
spec 278 8 2401
mp 241 3902 573
= 1 8
spec 2420 8 2421
spec 2428 8 2433
mp 2426 3906 2435
mp 411 3907 573
mp 426 3905 3908
subst 498 8 1 573 3408
mp 3904 3909 3910
intro 3911
mp 276 3903 3912
mp 204 3913 1685
intro 3914
mp 1679 1684 3915
mp 285 1678 3916
mp 1674 3917 1692
mp 237 573 3918
mp 276 601 3912
mp 217 3788 3920
mp 252 3921 573
mp 300 3919 3922
intro 3923
mp 303 1312 3924
intro 3925
mp 306 3901 3926
intro 3927
intro 3928
mp 252 573 573
intro 3930
intro 3931
mp 254 573 3932
intro 3933
dne 3934
mp 252 3929 3935
intro 3936
mp 243 573 573
intro 3938
intro 3939
mp 254 573 3940
intro 3941
dne 3942
mp 243 3937 3943
intro 3944
mp 255 573 573
intro 3946
intro 3947
mp 257 573 3948
intro 3949
dne 3950
mp 255 3945 3951
intro 3952
mp 257 573 1314
intro 3954
dne 3955
mp 241 3953 3956
intro 3957
mp 258 3958 573
mp 3900 573 3959
intro 3960
gen 3961
mp 260 3891 3962
intro 3963
dne 3964
intro 3965
intro 3966
gen 3967
mp 312 3888 3968
intro 3969
= 1353 20
imp 3971 92
all 3972
imp 3973 92
= 126 161
imp 3975 92
all 3976
imp 3977 92
= 141 159
imp 3979 92
all 3980
imp 3981 92
= 160 8
imp 3983 92
all 3984
imp 3985 92
imp 3986 2589
imp 3982 3987
= 1391 20
imp 3989 92
all 3990
imp 3991 92
= 1391 8
imp 3993 92
all 3994
imp 3995 92
imp 121 3996
imp 3992 3997
all 3998
spec 138 20 573
spec 3999 73 4000
spec 3988 8 4001
= 141 2548
imp 4003 92
all 4004
imp 4005 92
imp 285 4006
spec 291 20 573
spec 4007 0 4008
mp 285 4009 1688
mp 3978 4002 4010
= 161 0
imp 4012 3986
spec 123 73 573
spec 4013 8 4014
mp 271 4015 573
mp 3974 4011 4016
intro 4017
* 20 1
mul0 20
law 4020
= 161 313
refl 73
law 4023
subst 4022 0 1 573 4024
subst 4012 4019 1 4021 4025
= 0 161
subst 4027 73 8 573 4024
subst 533 73 1 4026 4028
mp 275 573 4029
intro 4030
mp 205 4018 4031
mp 130 573 4032
intro 4033
gen 4034
mp 273 573 4035
intro 4036
dne 4037
intro 4038
intro 4039
gen 4040
gen 4041
mp 296 3970 4042
intro 4043
* 20 54
+ 4045 0
= 4046 72
imp 4047 92
all 4048
imp 4049 92
= 28 4045
imp 4051 92
all 4052
imp 4053 92
* 125 54
= 126 4055
imp 4056 92
all 4057
imp 4058 92
+ 4055 0
= 4060 8
imp 4061 92
all 4062
imp 4063 92
imp 4064 134
imp 4059 4065
= 141 20
imp 4067 92
all 4068
imp 4069 92
imp 121 2589
imp 4070 4071
all 4072
spec 138 8 573
spec 4073 3639 4074
spec 4066 62 4075
= 8 3639
spec 1276 3639 1277
= 0 4045
refl 3639
law 4080
subst 4079 3639 8 2456 4081
mp 4077 4078 4082
mp 4054 4076 4083
= 4060 161
imp 4085 92
all 4086
imp 4087 92
imp 285 4088
imp 2662 4089
= 160 2548
imp 4091 92
all 4092
imp 4093 92
imp 121 4094
imp 2666 4095
all 4096
spec 2580 8 2581
spec 4097 54 4098
spec 4090 0 4099
mp 2543 4100 2600
mp 285 4101 573
mp 4050 4084 4102
intro 4103
gen 4104
gen 4105
mp 292 4044 4106
intro 4107
spec 269 0 573
subst 241 8 1 573 573
mp 268 4109 4110
mp 204 573 4111
intro 4112
intro 4113
intro 4114
gen 4115
gen 4116
mp 280 4108 4117
intro 4118
= 0 669
refl 51
law 4121
subst 4120 51 8 573 4122
subst 533 51 1 980 4123
mp 275 573 4124
intro 4125
gen 4126
mp 267 573 4127
intro 4128
dne 4129
intro 4130
gen 4131
mp 270 4119 4132
intro 4133
imp 498 92
imp 4135 92
imp 243 4136
imp 4137 92
imp 4138 92
imp 493 4139
imp 4140 92
imp 4141 92
all 4142
imp 4143 92
spec 4142 0 573
mp 252 3938 573
intro 4146
mp 255 1312 4147
intro 4148
mp 258 4145 4149
intro 4150
mp 4144 573 4151
intro 4152
dne 4153
intro 4154
intro 4155
gen 4156
mp 247 1286 4157
intro 4158
mp 250 573 4159
intro 4160
dne 4161
intro 4162
intro 4163
gen 4164
mp 264 4134 4165
intro 4166
+ 20 54
+ 4168 0
= 4169 1574
imp 4170 92
all 4171
imp 4172 92
+ 1255 0
= 4174 21
imp 4175 92
all 4176
imp 4177 92
imp 4178 4070
all 4179
spec 179 8 573
spec 4180 0 4181
spec 177 54 4182
= 182 1574
imp 4184 92
all 4185
imp 4186 92
= 4169 181
imp 4188 92
all 4189
imp 4190 92
+ 3307 0
= 4192 377
imp 4193 92
all 4194
imp 4195 92
= 4192 8
imp 4197 92
all 4198
imp 4199 92
imp 1657 4200
imp 4196 4201
+ 3311 0
= 4203 20
imp 4204 92
all 4205
imp 4206 92
= 4203 8
imp 4208 92
all 4209
imp 4210 92
imp 121 4211
imp 4207 4212
all 4213
spec 138 1574 573
spec 4214 9 4215
spec 4202 1571 4216
= 1574 9
= 4168 0
imp 4219 4200
spec 123 1574 573
spec 4220 9 4221
= 0 181
= 181 0
= 28 45
spec 18 8 573
spec 4225 54 4226
= 0 4168
= 603 206
refl 655
law 4230
subst 4229 609 8 968 4231
addS 8 1
law 4233
subst 4219 655 9 4232 4234
refl 1574
law 4236
subst 4228 1574 9 4235 4237
subst 4224 1574 654 4227 4238
refl 9
law 4240
subst 4223 9 654 4239 4241
subst 4219 654 9 4242 4227
mp 4218 4222 4243
mp 4191 4217 4244
= 10 1574
imp 4246 92
all 4247
imp 4248 92
spec 2349 1571 2354
mp 186 4250 573
= 206 1571
spec 2975 1571 2976
subst 1575 1571 281 1573 1588
subst 1570 281 1571 4254 1590
mp 4252 4253 4255
mp 4249 4251 4256
mp 4187 4245 4257
mp 4173 4183 4258
intro 4259
gen 4260
gen 4261
mp 231 4167 4262
intro 4263
spec 2352 0 2353
spec 1659 8 4265
imp 2450 1657
imp 134 4267
spec 223 8 573
spec 4268 0 4269
mp 121 4270 573
mp 200 4271 573
mp 199 4266 4272
mp 217 4273 573
mp 2887 2888 4274
intro 4275
dne 4276
intro 4277
intro 4278
gen 4279
gen 4280
mp 228 4264 4281
intro 4282
spec 211 0 573
mp 205 4284 573
spec 420 0 573
+ 417 8
= 4287 0
= 0 146
refl 148
law 4290
subst 4289 148 20 573 4291
subst 2330 20 148 4292 2440
= 4287 141
subst 498 8 206 573 3408
+ 54 1601
+ 125 206
+ 140 9
= 0 4298
= 4298 0
+ 125 281
+ 140 654
= 4302 0
+ 54 126
+ 54 1255
= 4305 281
spec 3308 0 3309
refl 4304
law 4308
subst 4306 126 1601 4307 4309
+ 140 281
+ 54 141
= 4311 4312
+ 552 11
+ 8 1391
= 4314 4315
all 4316
spec 37 125 573
spec 4317 54 4318
spec 4313 0 4319
subst 4303 4304 4296 4310 4320
= 4298 141
refl 4297
law 4323
subst 4322 206 281 1590 4324
subst 4300 4301 4296 4321 4325
subst 4299 4297 4296 4326 4324
+ 3281 8
= 4328 0
+ 3281 0
= 4330 4312
spec 1955 125 1956
spec 4331 0 4332
subst 4329 4304 4296 4310 4333
= 4287 16
refl 463
law 4336
subst 4335 377 624 3326 4337
subst 4288 629 4296 4334 4338
subst 4288 4296 4297 4327 4339
subst 4294 206 8 4295 4340
subst 4288 148 20 4293 4341
mp 1650 4286 4342
intro 4343
mp 422 573 4344
intro 4345
gen 4346
mp 209 4285 4347
intro 4348
dne 4349
mp 1653 573 4350
intro 4351
= 125 126
= 0 621
add0 20
law 4355
refl 602
law 4357
subst 4354 602 20 4356 4358
subst 4353 1 0 1818 4359
subst 823 28 8 573 4360
mp 40 573 4361
intro 4362
dne 4363
mp 1653 573 4364
intro 4365
mp 205 4352 4366
intro 4367
dne 4368
mp 1653 573 4369
intro 4370
gen 4371
mp 120 573 4372
intro 4373
dne 4374
intro 4375
intro 4376
gen 4377
gen 4378
mp 224 4283 4379
intro 4380
= 11 181
imp 4382 92
all 4383
imp 4384 92
imp 344 4385
all 4386
imp 219 4387
all 4388
imp 110 92
= 11 1
imp 4391 92
all 4392
imp 4393 92
imp 4390 4394
all 4395
ind 219
mp 110 573 1665
intro 4398
dne 4399
intro 4400
gen 4401
mp 4396 4397 4402
= 28 377
imp 4404 92
all 4405
imp 4406 92
= 11 417
imp 4408 92
all 4409
imp 4410 92
spec 188 0 573
spec 187 20 4412
spec 2595 0 573
= 418 9
imp 4415 92
all 4416
imp 4417 92
imp 2589 4418
spec 188 20 573
spec 4419 0 4420
mp 134 4421 573
subst 2221 206 8 4295 4422
mp 1653 573 4423
intro 4424
mp 2880 4414 4425
mp 579 4413 4426
subst 4411 206 8 4295 4427
mp 4407 573 4428
intro 4429
gen 4430
mp 209 4285 4431
intro 4432
dne 4433
mp 4385 573 4434
intro 4435
spec 110 9 573
subst 3548 1 0 1818 4437
mp 4385 573 4438
intro 4439
mp 205 4436 4440
intro 4441
dne 4442
intro 4443
gen 4444
intro 4445
gen 4446
mp 4389 4403 4447
mp 220 4381 4448
intro 4449
= 206 1
imp 4451 92
= 9 206
imp 4453 92
all 4454
imp 4455 92
imp 4452 4456
imp 211 4457
all 4458
imp 944 92
= 1 206
imp 4461 92
all 4462
imp 4463 92
imp 4460 4464
ind 211
mp 944 573 950
intro 4467
dne 4468
intro 4469
mp 4465 4466 4470
= 206 206
spec 4454 0 573
refl 206
law 4474
mp 4472 4473 4475
intro 4476
intro 4477
intro 4478
gen 4479
mp 4459 4471 4480
mp 212 4450 4481
intro 4482
mp 199 4266 573
spec 123 0 573
spec 122 8 4485
subst 498 8 0 573 3408
mp 244 4486 4487
mp 217 4484 4488
mp 2887 2888 4489
intro 4490
intro 4491
gen 4492
gen 4493
mp 203 4483 4494
intro 4495
nz 0
law 4497
+ 8 206
= 4499 609
+ 0 9
= 4501 2
= 9 1
imp 4502 4503
+ 0 181
= 4505 16
= 181 8
imp 4506 4507
all 4508
spec 49 206 573
spec 4509 1 4510
spec 4504 8 4511
+ 20 9
= 4513 0
+ 181 8
= 4515 0
= 0 602
refl 609
law 4518
subst 4517 609 8 968 4519
subst 4516 8 609 4520 573
+ 54 16
= 0 4515
+ 611 8
= 4524 0
+ 54 21
= 4526 281
spec 4225 0 4226
refl 1953
law 4529
subst 4527 11 16 4528 4530
+ 54 28
= 612 4532
spec 1955 8 1956
spec 4533 0 4534
subst 4525 1953 4522 4531 4535
= 4515 16
refl 10
law 4538
subst 4537 9 654 4239 4539
subst 4516 1952 4522 4536 4540
subst 4523 10 4522 4541 4539
+ 8 281
+ 20 654
= 4544 0
+ 20 281
= 4546 4532
+ 125 11
+ 8 126
= 4548 4549
all 4550
spec 37 8 573
spec 4551 54 4552
spec 4547 0 4553
subst 4545 1953 4522 4531 4554
= 4513 28
refl 4499
law 4557
subst 4556 206 281 1590 4558
subst 4514 4543 4522 4555 4559
subst 4514 4522 10 4542 4560
subst 4514 10 609 4521 4561
mp 4500 4512 4562
mp 4451 4498 4563
mp 92 573 4564
intro 4565
gen 4566
mp 192 573 4567
intro 4568
dne 4569
intro 4570
gen 4571
mp 195 4496 4572
intro 4573
spec 2345 0 573
+ 377 8
= 4576 206
= 0 148
refl 28
law 4579
subst 4578 28 8 573 4580
subst 498 8 28 4581 3408
= 4576 0
+ 54 45
s 28
s 148
= 0 4586
= 4586 0
+ 45 54
+ 8 125
+ 4590 54
= 4591 0
+ 0 611
= 4543 1953
spec 37 0 573
spec 36 54 4595
spec 4594 20 4596
+ 0 4168
+ 8 3307
= 4599 11
= 126 1601
spec 18 20 573
spec 4601 54 4602
refl 4598
law 4604
subst 4600 4168 611 4603 4605
+ 4590 0
= 4607 4549
spec 26 0 573
spec 25 20 4609
spec 4608 54 4610
subst 4592 4598 4593 4606 4611
subst 4592 4593 4584 4597 4612
s 45
= 0 4591
+ 45 1
s 4616
+ 4590 1
s 4618
= 4619 206
add0 45
law 4621
refl 4617
law 4623
subst 4620 4616 45 4622 4624
addS 45 1
law 4626
subst 4592 4617 4614 4625 4627
refl 4589
law 4629
subst 4615 4589 4614 4628 4630
= 4586 206
spec 4601 0 4602
refl 4585
law 4634
subst 4632 28 45 4633 4635
subst 4588 4614 4589 4631 4636
subst 4588 4589 4584 4613 4637
subst 4587 4585 4584 4638 4635
+ 624 8
= 4640 0
+ 54 148
= 4642 281
refl 4532
law 4644
subst 4643 28 45 4633 4645
= 629 4304
spec 1955 20 1956
spec 4647 0 4648
subst 4641 4532 4584 4646 4649
= 4576 16
= 377 0
= 0 3307
= 3307 0
= 622 206
refl 603
law 4656
subst 4655 602 20 4356 4657
addS 20 1
law 4659
subst 4654 603 181 4658 4660
refl 4168
law 4662
subst 4653 4168 181 4661 4663
subst 4652 4168 611 4603 4664
refl 182
law 4666
subst 4651 181 611 4665 4667
subst 4583 612 4584 4650 4668
subst 4583 4584 4585 4639 4669
subst 4577 28 8 4582 4670
mp 183 4575 4671
intro 4672
mp 2347 573 4673
intro 4674
gen 4675
mp 120 573 4676
intro 4677
dne 4678
intro 4679
gen 4680
gen 4681
mp 189 4574 4682
intro 4683
spec 143 0 573
+ 126 8
= 4686 21
= 4174 126
= 1255 125
imp 4688 4689
+ 552 20
+ 4691 0
= 4692 11
= 4691 8
imp 4693 4694
all 4695
spec 43 126 573
spec 4696 20 4697
spec 4690 8 4698
+ 1255 20
= 4700 0
+ 0 4590
+ 146 8
= 0 4703
= 4703 0
+ 20 140
+ 4706 8
= 4707 0
+ 8 1601
spec 4551 0 4552
spec 35 125 4710
+ 20 1255
= 4712 28
refl 4549
law 4714
subst 4713 126 1601 4307 4715
+ 4706 0
+ 20 141
= 4717 4718
= 172 4548
all 4720
spec 26 8 573
spec 4721 125 4722
spec 4719 0 4723
subst 4708 4549 4709 4716 4724
subst 4708 4709 4702 4711 4725
= 4703 16
spec 3308 8 3309
refl 172
law 4729
subst 4727 148 4590 4728 4730
subst 4705 4607 4702 4726 4731
subst 4704 172 4702 4732 4730
+ 1601 8
+ 8 140
+ 4735 20
= 4736 0
+ 0 148
+ 8 146
= 4739 11
refl 4738
law 4741
subst 4740 148 4590 4728 4742
+ 4735 0
+ 8 141
= 4744 4745
spec 25 125 4609
spec 4746 8 4747
subst 4737 4738 4702 4743 4748
= 4700 45
refl 4686
law 4751
subst 4750 126 1601 4307 4752
subst 4701 4734 4702 4749 4753
subst 4701 4702 172 4733 4754
subst 4701 172 21 573 4755
mp 4687 4699 4756
mp 127 4685 4757
intro 4758
mp 145 573 4759
intro 4760
gen 4761
mp 175 573 4762
intro 4763
dne 4764
intro 4765
gen 4766
gen 4767
gen 4768
mp 180 4684 4769
intro 4770
= 3221 159
imp 4772 92
all 4773
imp 4774 92
= 3233 3059
imp 4776 92
all 4777
imp 4778 92
+ 3127 3139
+ 3059 4780
= 4781 159
spec 4777 4780 573
+ 3132 67
+ 3078 4784
* 0 125
= 4785 4786
+ 552 8
= 0 552
+ 551 20
= 0 4790
refl 4788
law 4792
subst 4791 4788 140 573 4793
refl 140
law 4795
subst 4789 140 4788 4794 4796
* 4790 8
+ 3132 4798
+ 3078 4799
* 4790 0
= 4800 4801
= 0 1255
refl 126
law 4804
subst 4803 126 20 573 4805
subst 2330 20 126 4806 2440
= 4800 0
* 125 552
+ 3127 4809
+ 1364 4810
+ 67 4811
* 4788 126
* 4790 1255
= 0 4814
= 4814 0
+ 8 552
* 4817 1601
+ 20 551
* 4819 4735
= 4820 0
+ 67 3127
+ 1364 4809
+ 4822 4823
+ 2405 3132
* 140 551
+ 1372 4826
+ 4825 4827
= 4828 0
+ 3127 4823
+ 67 4830
+ 3132 4827
+ 2405 4832
+ 2405 0
= 4833 4834
+ 3132 1412
+ 1372 3133
= 4836 4837
+ 4809 11
+ 4809 0
+ 8 4840
= 4839 4841
all 4842
spec 37 3127 573
spec 4843 1364 4844
spec 4838 4809 4845
refl 4831
law 4847
subst 4835 4830 4811 4846 4848
+ 4825 0
+ 2405 3133
= 4850 4851
* 20 125
+ 4853 8
+ 4854 0
+ 4853 11
= 4855 4856
all 4857
spec 26 67 573
spec 4858 3127 4859
spec 4852 4823 4860
subst 4829 4831 4812 4849 4861
* 8 1601
* 552 1601
+ 4863 4864
* 20 4735
* 551 4735
+ 4866 4867
= 4868 0
+ 4822 4864
+ 4825 4867
= 4871 4850
= 4867 0
+ 559 3059
+ 1340 3078
= 4875 0
+ 1364 3059
+ 1372 3078
= 4878 1412
spec 1424 125 1425
refl 4877
law 4881
subst 4879 3059 4809 4880 4882
+ 0 3078
= 4875 4884
refl 4874
law 4886
subst 4885 559 1364 1426 4887
subst 4876 4877 4823 4883 4888
* 551 11
+ 1340 557
= 4890 4891
* 1337 11
+ 1338 1414
= 4893 4894
all 4895
spec 77 552 573
spec 4896 0 4897
spec 4892 125 4898
subst 4873 4874 4823 4889 4899
refl 4870
law 4901
subst 4872 4864 4823 4900 4902
+ 0 4867
= 4868 4904
= 4866 0
+ 62 3127
+ 72 3132
= 4908 3134
refl 4907
law 4910
subst 4909 62 67 2411 4911
* 125 11
+ 161 313
= 4913 4914
all 4915
spec 77 8 573
spec 4916 0 4917
spec 75 125 4918
subst 4906 4907 4822 4912 4919
refl 4865
law 4921
subst 4905 4863 4822 4920 4922
subst 4869 4870 4824 4903 4923
* 4819 0
+ 73 557
= 4925 4926
* 148 0
+ 313 62
= 4928 4929
all 4930
spec 83 8 573
spec 4931 552 4932
spec 4927 1601 4933
subst 4821 4865 4824 4924 4934
subst 4821 4824 4812 4862 4935
* 4817 126
* 4819 1255
= 4938 4925
refl 4937
law 4940
subst 4939 126 1601 4307 4941
* 0 1255
= 4814 4943
+ 0 551
= 1494 4945
spec 18 552 573
spec 4946 8 4947
refl 4813
law 4949
subst 4944 4788 4817 4948 4950
subst 4816 4937 4818 4942 4951
subst 4816 4818 4812 4936 4952
subst 4815 4813 4812 4953 4950
+ 1364 3127
+ 67 4955
+ 4809 4956
+ 1372 3132
+ 2405 4958
+ 4826 4959
= 4960 0
+ 4809 4955
+ 67 4962
+ 4826 4958
+ 2405 4964
= 4965 4834
= 4964 0
+ 4809 3127
+ 1364 4968
+ 4826 3132
+ 1372 4970
= 4971 1412
+ 4826 0
+ 0 4826
= 4973 4974
spec 18 4809 573
spec 4975 3127 4976
refl 4969
law 4978
subst 4972 4968 4810 4977 4979
+ 4826 1412
+ 1372 4973
= 4981 4982
* 552 1337
+ 4984 11
+ 4984 0
+ 8 4986
= 4985 4987
all 4988
spec 37 4809 573
spec 4989 1364 4990
spec 4983 3127 4991
subst 4967 4969 4811 4980 4992
refl 4963
law 4994
subst 4966 4962 4811 4993 4995
+ 4826 4834
+ 2405 4973
= 4997 4998
spec 4989 67 4990
spec 4999 4955 5000
subst 4961 4963 4812 4996 5001
* 4788 0
+ 3127 5003
+ 4809 5004
+ 4826 4799
= 5006 4973
= 4799 0
+ 67 1364
+ 3127 5009
+ 2405 1372
+ 3132 5011
= 5012 0
+ 3127 1364
+ 67 5014
+ 3132 1372
+ 2405 5016
= 5017 4834
spec 3135 1364 3136
refl 5015
law 5020
subst 5018 5014 4955 5019 5021
+ 3132 4834
= 5023 4851
spec 4843 67 4844
spec 5024 1364 5025
subst 5013 5015 4956 5022 5026
= 4799 3133
= 4798 0
* 4817 0
* 4819 8
= 5031 0
+ 62 559
+ 72 1340
= 5034 0
+ 67 559
+ 2405 1340
= 5037 4834
refl 5036
law 5039
subst 5038 559 1364 1426 5040
+ 0 1340
= 5034 5042
refl 5033
law 5044
subst 5043 62 67 2411 5045
subst 5035 5036 5009 5041 5046
spec 4927 0 4933
subst 5032 5033 5009 5047 5048
= 4798 67
refl 5003
law 5051
subst 5050 4788 4817 4948 5052
subst 5029 5030 5009 5049 5053
refl 5004
law 5055
subst 5028 5003 5009 5054 5056
subst 5008 5010 4956 5027 5057
refl 5005
law 5059
subst 5007 5004 4956 5058 5060
+ 0 4799
= 4800 5062
+ 3059 5004
refl 5064
law 5065
subst 5063 3059 4809 4880 5066
subst 4808 5005 4957 5061 5067
subst 4808 4957 4812 5002 5068
subst 4808 4812 4813 4954 5069
subst 4802 126 20 4807 5070
subst 4787 4788 140 4797 5071
mp 4782 4783 5072
intro 5073
mp 4779 573 5074
intro 5075
gen 5076
mp 129 573 5077
intro 5078
dne 5079
mp 4775 573 5080
intro 5081
gen 5082
mp 144 573 5083
intro 5084
dne 5085
intro 5086
intro 5087
gen 5088
gen 5089
gen 5090
gen 5091
mp 171 4771 5092
intro 5093
+ 552 125
+ 5095 0
= 5096 146
imp 5097 92
all 5098
imp 5099 92
+ 551 140
+ 5101 0
= 5102 5095
imp 5103 92
all 5104
imp 5105 92
+ 5095 11
= 5107 146
spec 5104 11 573
+ 5101 21
= 5110 1601
+ 4790 0
= 5110 5112
= 5110 0
+ 125 552
+ 8 5115
+ 0 5116
+ 4788 126
+ 4790 1255
= 0 5119
= 5119 0
+ 4817 1601
+ 4819 4735
= 5123 0
+ 0 5115
+ 8 5125
spec 35 5115 4710
+ 552 1601
+ 8 5128
+ 551 4735
+ 20 5130
= 5131 28
= 5130 0
+ 0 5095
+ 8 5101
= 5135 11
spec 4946 125 4947
refl 5134
law 5138
subst 5136 5095 5115 5137 5139
+ 1337 11
+ 8 1444
= 5141 5142
all 5143
spec 37 552 573
spec 5144 0 5145
spec 1496 125 5146
subst 5133 5134 5125 5140 5147
refl 5129
law 5149
subst 5132 5128 5125 5148 5150
+ 4819 0
+ 20 1494
= 5152 5153
spec 4721 552 4722
spec 5154 1601 5155
subst 5124 5129 5126 5151 5156
subst 5124 5126 5117 5127 5157
+ 4817 126
+ 4819 1255
= 5160 5152
refl 5159
law 5162
subst 5161 126 1601 4307 5163
+ 0 1255
= 5119 5165
refl 5118
law 5167
subst 5166 4788 4817 4948 5168
subst 5121 5159 5122 5164 5169
subst 5121 5122 5117 5158 5170
subst 5120 5118 5117 5171 5168
+ 5115 16
+ 140 551
+ 5174 1595
= 5175 0
+ 0 4817
+ 125 5177
+ 8 4819
+ 140 5179
= 5180 0
+ 125 4817
+ 0 5182
+ 140 4819
+ 8 5184
= 5185 11
+ 140 28
= 5187 4718
spec 4317 8 4318
spec 5188 552 5189
refl 5183
law 5191
subst 5186 5182 5116 5190 5192
+ 140 11
= 5194 4745
spec 4317 0 4318
spec 5195 4817 5196
subst 5181 5183 5117 5193 5197
+ 552 16
+ 125 5199
+ 551 1595
+ 140 5201
= 5202 141
= 5201 0
+ 0 4788
+ 8 4790
= 5206 11
refl 5205
law 5208
subst 5207 4788 4817 4948 5209
spec 1496 8 5146
subst 5204 5205 5177 5210 5211
refl 5200
law 5213
subst 5203 5199 5177 5212 5214
+ 5174 0
+ 140 1494
= 5216 5217
+ 4788 0
= 5219 4314
all 5220
spec 26 125 573
spec 5221 552 5222
spec 5218 16 5223
subst 5176 5200 5178 5215 5224
subst 5176 5178 5117 5198 5225
+ 5115 11
+ 5174 21
= 5228 5216
refl 5227
law 5230
subst 5229 11 16 4528 5231
+ 0 21
= 5110 5233
refl 5107
law 5235
subst 5234 5095 5115 5137 5236
subst 5114 5227 5173 5232 5237
subst 5114 5173 5117 5226 5238
subst 5114 5117 5118 5172 5239
subst 5113 126 20 4807 5240
subst 5111 4788 140 4797 5241
mp 5108 5109 5242
intro 5243
mp 5106 573 5244
intro 5245
gen 5246
mp 129 573 5247
intro 5248
dne 5249
mp 5100 573 5250
intro 5251
gen 5252
mp 144 573 5253
intro 5254
dne 5255
intro 5256
intro 5257
gen 5258
gen 5259
gen 5260
gen 5261
mp 158 5094 5262
intro 5263
= 5194 20
spec 2568 11 573
+ 552 21
= 5267 0
= 5267 16
= 0 140
= 0 4691
refl 1255
law 5272
subst 5271 1255 125 573 5273
refl 125
law 5275
subst 5270 125 1255 5274 5276
+ 0 4735
+ 4691 8
= 0 5279
= 5279 0
+ 20 552
+ 5282 8
= 5283 0
+ 8 1520
spec 35 140 4710
+ 20 4788
= 5287 28
spec 1393 0 1394
refl 4745
law 5290
subst 5288 141 1520 5289 5291
+ 5282 0
+ 20 1391
= 5293 5294
spec 4721 140 4722
spec 5295 0 5296
subst 5284 4745 5285 5292 5297
subst 5284 5285 5278 5286 5298
= 5279 16
spec 1393 8 1394
refl 4174
law 5302
subst 5300 1255 4735 5301 5303
subst 5281 4744 5278 5299 5304
subst 5280 4174 5278 5305 5303
+ 140 16
+ 552 1595
= 5308 0
+ 8 4691
= 5310 11
refl 5165
law 5312
subst 5311 1255 4735 5301 5313
spec 1497 0 1498
spec 4316 8 5315
subst 5309 5165 5278 5314 5316
= 5267 1391
refl 5194
law 5319
subst 5318 11 16 4528 5320
subst 5268 5307 5278 5317 5321
subst 5268 5278 4174 5306 5322
subst 5269 1255 125 5277 5323
subst 5268 126 20 4807 5324
mp 5265 5266 5325
intro 5326
mp 2570 573 5327
intro 5328
gen 5329
mp 129 573 5330
intro 5331
dne 5332
mp 4070 573 5333
intro 5334
gen 5335
mp 129 573 5336
intro 5337
dne 5338
intro 5339
intro 5340
gen 5341
gen 5342
gen 5343
mp 139 5264 5344
intro 5345
= 609 0
spec 119 1 573
subst 1118 8 0 573 968
mp 5347 5348 5349
intro 5350
intro 5351
gen 5352
gen 5353
mp 124 5346 5354
intro 5355
= 1571 206
spec 113 54 573
= 0 9
subst 5359 206 281 1590 4475
subst 1576 281 206 5360 1573
mp 5357 5358 5361
intro 5362
gen 5363
mp 116 5356 5364
intro 5365
spec 108 0 573
mp 6 5367 1555
intro 5368
gen 5369
mp 111 5366 5370
intro 5371
spec 103 1 573
mp 3 5373 1580
intro 5374
gen 5375
mp 106 5372 5376
intro 5377
* 0 1
= 5379 1
spec 98 1 573
mul0 0
law 5382
mp 5380 5381 5383
intro 5384
gen 5385
mp 101 5378 5386
intro 5387
spec 93 54 573
mp 56 5389 3643
intro 5390
gen 5391
mp 96 5388 5392
intro 5393
* 72 206
* 8 206
* 20 5396
= 5395 5397
imp 87 5398
all 5399
* 62 1
* 8 5379
= 5401 5402
ind 87
* 72 1
= 5405 0
* 8 1
= 4019 73
= 0 5407
refl 5379
law 5410
subst 5409 5379 1 5383 5411
refl 5407
law 5413
subst 5408 1 5379 5412 5414
= 0 4019
mul0 8
law 5417
subst 5416 5407 1 5418 5414
subst 906 5407 5402 5415 5419
mul0 62
law 5421
subst 5406 1 5402 5420 5422
mp 5403 5404 5423
* 2498 9
= 5425 0
+ 85 72
* 2498 8
+ 5428 2498
= 5429 0
+ 86 72
* 125 72
+ 5432 2498
= 5433 0
+ 62 8
* 20 5435
+ 72 20
* 125 5437
= 5438 313
* 20 9
= 0 5440
mulS 8 0
law 5442
refl 5396
law 5444
subst 5441 5396 5435 5443 5445
refl 5436
law 5447
subst 5439 5435 5396 5446 5448
= 0 5438
+ 72 0
* 125 5451
+ 5432 313
= 5452 5453
* 140 11
+ 2548 3139
= 5455 5456
all 5457
spec 77 20 573
spec 5458 62 5459
spec 5454 8 5460
subst 5450 5436 5431 5461 5448
subst 5434 5436 5397 5449 5462
+ 0 2498
= 5429 5464
refl 5427
law 5466
subst 5465 85 86 573 5467
subst 5430 5431 5397 5463 5468
mulS 72 0
law 5470
subst 5426 5427 5397 5469 5471
intro 5472
gen 5473
mp 5400 5424 5474
gen 5475
gen 5476
mp 90 5394 5477
intro 5478
* 534 8
= 5480 0
* 0 21
* 8 534
= 5483 0
+ 2408 67
+ 3127 2405
= 5486 0
+ 73 67
+ 161 2405
= 5489 1353
spec 69 0 573
spec 68 8 5491
refl 5488
law 5493
subst 5490 67 62 5492 5494
+ 0 2405
= 5486 5496
spec 68 20 5491
refl 5485
law 5499
subst 5497 2408 73 5498 5500
subst 5487 5488 80 5495 5501
* 8 126
+ 3127 62
= 5503 5504
spec 76 20 3650
spec 5505 8 5506
subst 5484 5485 80 5502 5507
* 534 0
* 0 534
= 5509 5510
spec 69 21 573
spec 5511 0 5512
subst 5481 5482 80 5508 5513
gen 5514
gen 5515
gen 5516
mp 84 5479 5517
intro 5518
* 20 4499
* 20 206
+ 72 5521
= 5520 5522
imp 75 5523
all 5524
* 8 2
+ 62 5407
= 5526 5527
ind 75
* 20 609
= 5530 0
= 72 0
+ 62 1
+ 72 1
= 5534 5451
refl 5533
law 5536
subst 5535 1 5407 5419 5537
= 0 5534
add0 62
law 5540
subst 5539 5533 62 5541 5537
subst 5532 5533 5527 5538 5542
= 5530 73
refl 5526
law 5545
subst 5544 2 0 1580 5546
subst 5531 62 5527 5543 5547
mp 5528 5529 5548
* 125 4513
= 5550 0
* 20 12
s 21
* 125 5553
= 5554 0
+ 71 20
* 125 21
+ 5557 125
= 5558 0
+ 74 20
+ 2498 161
+ 5561 125
= 5562 0
+ 73 20
+ 72 5564
+ 161 125
+ 2498 5566
= 5567 2499
* 125 9
= 0 5569
mulS 20 0
law 5571
refl 5521
law 5573
subst 5570 5521 5564 5572 5574
refl 5565
law 5576
subst 5568 5564 5521 5575 5577
+ 5561 0
+ 2498 1353
= 5579 5580
+ 2508 8
+ 5582 0
+ 2508 11
= 5583 5584
all 5585
spec 26 72 573
spec 5586 73 5587
spec 5581 20 5588
subst 5563 5565 5522 5578 5589
= 5558 1601
refl 5556
law 5592
subst 5591 71 74 573 5593
subst 5559 5560 5522 5590 5594
mulS 20 11
law 5596
subst 5555 5556 5522 5595 5597
= 5550 313
addS 8 0
law 5600
refl 5520
law 5602
subst 5599 4499 12 5601 5603
subst 5551 5552 5522 5598 5604
intro 5605
gen 5606
mp 5525 5549 5607
gen 5608
gen 5609
mp 78 5519 5610
intro 5611
* 206 8
= 5396 5613
imp 68 5614
all 5615
= 5379 51
ind 68
= 5407 0
subst 4120 51 1 980 4122
subst 5619 1 51 5620 5383
mp 5617 5618 5621
= 5440 0
= 5437 0
+ 67 8
* 9 20
= 0 5626
spec 65 0 573
spec 64 8 5628
refl 5613
law 5630
subst 5627 5613 5625 5629 5631
= 5437 45
refl 5435
law 5634
subst 5633 62 67 573 5635
subst 5624 5625 5613 5632 5636
subst 5623 5435 5613 5637 5443
intro 5638
gen 5639
mp 5616 5622 5640
gen 5641
mp 70 5612 5642
intro 5643
* 9 206
+ 5396 206
= 5645 5646
imp 64 5647
all 5648
* 206 1
+ 5379 1
= 5650 5651
ind 64
* 9 1
= 5654 0
+ 5407 1
= 0 5656
add0 5379
law 5658
refl 5651
law 5660
subst 5657 5651 5379 5659 5661
subst 906 5379 5651 5662 5412
mul0 206
law 5664
subst 5655 1 5651 5663 5665
mp 5652 5653 5666
* 181 9
= 5668 0
+ 61 9
* 181 8
+ 5671 181
= 5672 0
+ 63 9
+ 72 8
+ 5675 181
= 5676 0
+ 63 8
s 5678
+ 5675 20
s 5680
= 5681 0
+ 5435 0
s 5683
+ 5437 8
s 5685
= 5686 0
+ 5435 206
+ 5437 9
= 5689 4501
refl 5688
law 5691
subst 5690 5435 5396 5446 5692
= 0 5689
addS 5435 0
law 5695
subst 5694 5688 5684 5696 5692
subst 5687 5688 5646 5693 5697
= 5681 206
+ 5675 0
+ 5451 8
= 5700 5701
+ 2498 8
+ 5703 0
+ 2499 8
= 5704 5705
all 5706
spec 32 62 573
spec 5707 0 5708
spec 5702 8 5709
refl 5679
law 5711
subst 5699 5678 5683 5710 5712
subst 5682 5684 5646 5698 5713
addS 63 8
law 5715
subst 5677 5679 5646 5714 5716
= 5672 4505
refl 5670
law 5719
subst 5718 61 63 573 5720
subst 5673 5674 5646 5717 5721
mulS 9 0
law 5723
subst 5669 5670 5646 5722 5724
intro 5725
gen 5726
mp 5649 5667 5727
gen 5728
mp 66 5644 5729
intro 5730
* 54 206
= 5732 206
imp 59 5733
all 5734
* 54 1
= 5736 1
ind 59
mul0 54
law 5739
mp 5737 5738 5740
* 54 9
= 5742 0
= 665 0
s 768
s 672
= 5746 0
subst 2980 58 0 573 2983
= 5746 206
add0 58
law 5750
refl 5745
law 5752
subst 5749 768 58 5751 5753
subst 5747 2971 206 5748 5754
addS 58 1
law 5756
subst 5744 5745 206 5755 5757
mulS 54 0
law 5759
subst 5743 770 206 5758 5760
intro 5761
gen 5762
mp 5735 5741 5763
mp 60 5731 5764
intro 5765
= 3639 0
+ 5379 0
+ 5407 8
= 5769 0
= 5769 16
refl 5768
law 5772
subst 5771 5379 1 5383 5773
subst 5770 5 0 1555 5774
mulS 0 1
law 5776
subst 5767 5768 0 5775 5777
gen 5778
mp 57 5766 5779
intro 5780
* 1 206
= 5782 1
imp 52 5783
all 5784
= 327 1
ind 52
mp 5786 5787 3813
* 1 9
= 5789 0
= 839 0
add0 51
law 5792
subst 5791 51 1 573 5793
mulS 1 0
law 5795
subst 5790 876 1 5794 5796
intro 5797
gen 5798
mp 5785 5788 5799
mp 53 5781 5800
intro 5801
= 126 28
= 125 20
imp 5803 5804
= 141 11
imp 5806 1213
all 5807
spec 43 20 573
spec 5808 8 5809
spec 5805 0 5810
= 148 0
= 4590 0
spec 17 8 1572
subst 5813 16 11 5814 573
subst 5812 45 11 5815 4633
mp 39 5811 5816
intro 5817
gen 5818
gen 5819
gen 5820
mp 50 5802 5821
intro 5822
+ 20 206
= 5824 4499
imp 5825 40
imp 41 5826
all 5827
= 609 2
imp 5829 117
ind 41
subst 1118 2 0 1580 573
subst 533 609 0 5832 4520
intro 5833
mp 5830 5831 5834
= 4585 12
inj 28 11
law 5837
+ 125 9
= 5839 0
subst 5840 4499 12 5601 573
= 0 5839
addS 20 0
law 5843
refl 5824
law 5845
subst 5842 5824 4585 5844 5846
subst 4588 5824 12 5841 5847
mp 5836 5838 5848
mp 39 573 5849
intro 5850
intro 5851
gen 5852
mp 5828 5835 5853
gen 5854
gen 5855
mp 44 5823 5856
intro 5857
+ 125 21
= 5859 0
+ 534 8
= 5861 0
+ 1595 0
+ 1596 0
+ 20 126
= 5864 5865
spec 4721 20 4722
spec 5866 0 5867
= 5861 16
spec 4601 8 4602
refl 22
law 5871
subst 5869 21 1595 5870 5872
subst 5862 5863 34 5868 5873
= 0 5861
+ 534 0
+ 125 28
= 5876 5877
= 4174 5194
all 5879
spec 26 20 573
spec 5880 8 5881
spec 5878 0 5882
subst 5875 22 23 5883 5872
subst 5860 22 34 5874 5884
gen 5885
gen 5886
gen 5887
mp 38 5858 5888
intro 5889
+ 20 16
+ 148 20
= 0 5892
spec 5880 0 5881
spec 4720 8 5894
refl 29
law 5896
subst 5893 29 5891 5895 5897
= 5859 126
refl 23
law 5900
subst 5899 11 16 4528 5901
subst 5860 5891 29 5898 5902
subst 5862 23 29 5903 5883
gen 5904
gen 5905
gen 5906
mp 33 5890 5907
intro 5908
+ 21 206
+ 20 4499
= 5910 5911
imp 24 5912
all 5913
+ 11 1
+ 8 2
= 5915 5916
ind 24
+ 21 1
= 5919 0
= 21 28
= 0 609
refl 2
law 5923
subst 5922 2 0 1580 5924
refl 11
law 5926
subst 5921 0 2 5925 5927
add0 11
law 5929
subst 5920 11 5916 5928 5930
mp 5917 5918 5931
+ 534 9
= 5933 0
s 22
s 5861
= 5936 0
s 23
s 5859
= 5939 0
+ 20 12
+ 125 5553
= 5942 126
= 0 4513
subst 5944 4499 12 5601 4558
refl 5941
law 5946
subst 5943 12 4499 5945 5947
= 0 5942
addS 20 11
law 5950
subst 5949 5941 5938 5951 5947
subst 5940 5941 5911 5948 5952
= 5936 206
refl 5935
law 5955
subst 5954 22 23 573 5956
subst 5937 5938 5911 5953 5957
addS 21 0
law 5959
subst 5934 5935 5911 5958 5960
intro 5961
gen 5962
mp 5914 5932 5963
gen 5964
gen 5965
mp 27 5909 5966
intro 5967
+ 206 8
= 4499 5969
imp 17 5970
all 5971
= 2 5
ind 17
= 0 961
refl 5
law 5976
subst 5975 5 0 1555 5977
subst 5347 0 5 5978 1580
mp 5973 5974 5979
= 5553 0
s 16
+ 9 20
= 0 5983
spec 14 0 573
spec 13 8 5985
refl 5969
law 5987
subst 5984 5969 5982 5986 5988
= 5553 206
refl 12
law 5991
subst 5990 11 16 573 5992
subst 5981 5982 5969 5989 5993
subst 4514 12 5969 5994 5601
intro 5995
gen 5996
mp 5972 5980 5997
gen 5998
mp 19 5968 5999
intro 6000
+ 9 206
s 4499
= 6002 6003
imp 13 6004
all 6005
+ 206 1
= 6007 1577
ind 13
+ 9 1
= 6010 0
subst 4453 0 2 5925 4475
add0 206
law 6013
subst 6011 206 1577 6012 6014
mp 6008 6009 6015
+ 181 9
= 6017 0
s 10
s 4515
= 6020 0
s 12
s 5553
= 6023 206
refl 6022
law 6025
subst 6024 12 4499 5945 6026
= 6020 206
refl 6019
law 6029
subst 6028 10 12 573 6030
subst 6021 6022 6003 6027 6031
addS 9 0
law 6033
subst 6018 6019 6003 6032 6034
intro 6035
gen 6036
mp 6006 6016 6037
gen 6038
mp 15 6001 6039
intro 6040
+ 1 206
= 6042 206
imp 6 6043
all 6044
ind 6
mp 678 6046 3810
+ 1 9
= 6048 0
s 5
s 961
= 6051 206
refl 6050
law 6053
subst 6052 5 0 573 6054
addS 1 0
law 6056
subst 6049 6050 206 6055 6057
intro 6058
gen 6059
mp 6045 6047 6060
mp 7 6041 6061
intro 6062
gen 1580
mp 4 6063 6064"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 17
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 17 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 5 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (((n0 = (Nat.succ 0)) → False) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))))))) :=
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
