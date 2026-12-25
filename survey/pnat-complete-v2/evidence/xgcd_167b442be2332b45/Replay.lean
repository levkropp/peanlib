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
  peanis_table% "v n4
v n1
+ 0 1
* 0 1
+ 2 3
v n3
v n2
* 5 6
= 4 7
v n0
* 6 9
+ 10 1
+ 0 11
* 0 11
+ 12 13
s 0
* 15 9
+ 16 5
* 17 6
= 14 18
imp 8 19
all 20
all 21
all 22
all 23
all 24"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
* 54 1
* 17 44
= 67 68
all 69
all 70
all 71
v n5
v n3
* 74 5
+ 75 17
+ 73 76
* 73 76
+ 77 78
= 79 1
v n4
+ 81 5
* 81 5
+ 82 83
s 81
* 85 17
* 86 1
+ 84 87
* 85 1
+ 89 74
* 90 17
+ 73 17
* 73 17
+ 92 93
s 73
* 95 74
* 96 5
+ 94 97
= 98 1
* 74 17
+ 100 87
* 81 74
+ 102 97
= 103 1
* 1 17
* 17 81
* 1 106
* 17 74
+ 107 108
+ 105 109
* 95 5
+ 111 81
* 112 74
= 1 113
= 113 1
* 1 81
+ 116 74
+ 1 117
* 118 17
* 5 73
+ 120 81
+ 5 121
* 122 74
= 123 1
* 117 17
+ 105 125
* 5 74
* 121 74
+ 127 128
+ 127 1
= 129 130
= 128 1
* 116 17
+ 133 100
* 120 74
+ 135 102
= 136 1
+ 107 100
* 74 73
* 5 139
+ 140 102
+ 140 1
= 141 142
* 81 1
= 144 116
hyp
spec 51 74 146
spec 145 17 147
refl 138
law 149
subst 143 100 108 148 150
+ 1 102
= 136 152
= 135 1
* 81 17
* 1 155
* 73 74
* 5 157
= 158 44
* 73 1
* 1 73
= 160 161
spec 51 81 146
spec 162 17 163
refl 156
law 165
subst 159 155 106 164 166
* 120 1
* 5 160
= 168 169
spec 71 1 146
spec 70 81 171
spec 170 17 172
subst 154 156 107 167 173
refl 134
law 175
subst 153 133 107 174 176
subst 137 138 109 151 177
* 121 1
+ 168 144
= 179 180
v n6
* 17 182
+ 183 5
* 184 1
* 183 1
+ 186 44
= 185 187
all 188
spec 65 116 146
spec 189 74 190
spec 181 17 191
subst 132 134 109 178 192
refl 126
law 194
subst 131 125 109 193 195
* 122 1
+ 44 179
= 197 198
spec 65 1 146
spec 64 117 200
spec 199 17 201
subst 124 126 110 196 202
* 1 74
= 113 204
= 112 1
+ 1 116
+ 207 74
+ 5 120
+ 209 1
+ 120 1
+ 5 211
= 210 212
spec 23 1 146
spec 22 116 214
spec 213 74 215
+ 1 81
= 112 217
= 111 1
+ 39 81
* 220 1
+ 39 73
* 222 5
= 223 1
+ 40 144
* 39 5
* 73 5
+ 226 227
= 228 1
+ 1 144
+ 5 227
= 231 8
spec 162 1 163
refl 230
law 234
subst 232 144 116 233 235
+ 1 227
= 228 237
spec 41 1 146
refl 225
law 240
subst 238 40 1 239 241
subst 229 230 207 236 242
* 222 1
+ 40 160
= 244 245
+ 39 5
* 247 1
+ 40 44
= 248 249
all 250
spec 65 39 146
spec 251 81 252
spec 246 1 253
subst 224 225 207 243 254
= 111 49
= 95 1
+ 81 39
+ 73 1
+ 1 73
= 259 260
spec 15 81 146
spec 261 39 262
+ 73 39
= 1 264
= 264 1
+ 81 0
s 267
+ 73 0
s 269
s 1
= 270 271
add0 81
law 273
refl 268
law 275
subst 272 267 81 274 276
addS 81 0
law 278
subst 266 268 85 277 279
refl 258
law 281
subst 265 258 85 280 282
subst 257 258 220 263 283
refl 89
law 285
subst 256 85 220 284 286
subst 219 221 207 255 287
refl 90
law 289
subst 218 89 207 288 290
subst 206 208 118 216 291
refl 91
law 293
subst 205 90 118 292 294
subst 115 119 110 203 295
subst 114 91 110 296 294
+ 105 107
+ 108 298
* 74 81
+ 127 140
+ 300 301
= 302 1
+ 108 107
+ 105 304
+ 300 140
+ 127 306
= 307 130
+ 300 1
+ 1 300
= 309 310
spec 15 108 146
spec 311 107 312
refl 305
law 314
subst 308 304 109 313 315
+ 300 130
+ 127 309
= 317 318
* 81 73
+ 320 8
+ 320 1
+ 5 322
= 321 323
all 324
spec 34 108 146
spec 325 105 326
spec 319 107 327
subst 303 305 110 316 328
+ 108 87
+ 300 97
= 331 309
= 97 1
+ 17 106
* 334 1
+ 74 139
* 336 5
= 337 1
* 106 1
+ 55 339
* 139 5
+ 75 341
= 342 1
+ 105 339
+ 127 341
= 345 130
= 341 1
* 17 116
* 74 120
= 349 1
* 105 81
* 127 1
* 74 1
* 5 353
= 352 354
spec 70 17 171
spec 355 81 356
* 55 81
* 75 73
= 359 161
= 353 204
spec 51 17 146
spec 361 1 362
refl 358
law 364
subst 360 55 105 363 365
= 1 359
* 75 1
* 74 44
= 368 369
* 83 1
* 81 44
= 371 372
all 373
spec 71 17 146
spec 374 1 375
spec 370 81 376
subst 367 358 348 377 365
subst 350 358 351 366 378
subst 350 351 107 357 379
* 17 144
* 74 227
= 382 353
refl 381
law 384
subst 383 144 116 233 385
* 139 1
* 74 160
= 387 388
spec 374 81 375
spec 389 1 390
subst 347 381 348 386 391
subst 347 348 107 380 392
refl 344
law 394
subst 346 339 107 393 395
+ 1 341
= 342 397
refl 340
law 399
subst 398 55 105 363 400
subst 343 344 298 396 401
* 336 1
+ 353 387
= 403 404
* 82 1
+ 144 44
= 406 407
all 408
spec 65 17 146
spec 409 106 410
spec 405 1 411
subst 338 340 298 402 412
= 97 49
= 96 1
* 220 17
* 222 74
= 417 1
* 39 17
+ 419 155
* 39 74
+ 421 157
= 422 1
+ 17 155
+ 74 157
+ 74 1
= 425 426
refl 424
law 428
subst 427 155 106 164 429
+ 1 157
= 422 431
spec 41 17 146
refl 420
law 434
subst 432 419 17 433 435
subst 423 424 334 430 436
spec 246 17 253
subst 418 420 334 437 438
= 96 204
refl 86
law 441
subst 440 85 220 284 442
subst 415 416 334 439 443
refl 87
law 445
subst 414 86 334 444 446
subst 333 335 298 413 447
refl 330
law 449
subst 332 87 298 448 450
+ 1 97
= 103 452
refl 101
law 454
subst 453 100 108 148 455
subst 104 330 299 451 456
subst 104 299 110 329 457
subst 104 110 91 297 458
= 98 452
refl 88
law 461
subst 460 84 100 146 462
subst 99 101 91 459 463
* 5 81
+ 465 81
+ 5 466
+ 107 467
+ 105 468
= 1 98
+ 467 298
* 17 73
+ 472 73
+ 17 473
+ 474 301
= 475 1
+ 107 466
+ 105 477
+ 5 478
+ 140 473
+ 127 480
+ 17 481
= 482 1
+ 5 477
+ 105 484
+ 17 480
+ 127 486
= 487 130
+ 17 142
+ 140 25
= 489 490
+ 74 8
+ 5 426
= 492 493
all 494
spec 34 5 146
spec 495 107 496
spec 491 466 497
refl 485
law 499
subst 488 484 468 498 500
+ 17 130
+ 127 25
= 502 503
spec 495 105 496
spec 504 477 505
subst 483 485 469 501 506
+ 466 298
+ 5 508
+ 473 301
+ 17 510
= 511 25
= 510 1
+ 107 81
+ 105 514
+ 465 515
+ 140 73
+ 127 517
+ 472 518
= 519 1
+ 465 514
+ 105 521
+ 472 517
+ 127 523
= 524 130
+ 472 142
+ 472 1
+ 140 527
= 526 528
* 74 182
+ 530 8
+ 530 1
+ 5 532
= 531 533
all 534
spec 34 465 146
spec 535 107 536
spec 529 81 537
refl 522
law 539
subst 525 521 477 538 540
+ 472 130
+ 127 527
= 542 543
spec 535 105 536
spec 544 514 545
subst 520 522 478 541 546
+ 81 298
+ 465 548
+ 73 301
+ 472 550
= 551 527
= 550 1
+ 81 107
+ 105 554
+ 73 140
+ 127 556
= 557 130
spec 261 107 262
refl 555
law 560
subst 558 554 514 559 561
+ 73 130
+ 127 259
= 563 564
+ 182 8
+ 182 1
+ 5 567
= 566 568
all 569
spec 34 81 146
spec 570 105 571
spec 565 107 572
subst 553 555 515 562 573
refl 549
law 575
subst 552 548 515 574 576
+ 473 1
+ 472 259
= 578 579
+ 530 5
+ 581 1
= 582 531
all 583
spec 23 465 146
spec 584 81 585
spec 580 298 586
subst 513 549 516 577 587
subst 513 516 478 547 588
refl 509
law 590
subst 512 508 478 589 591
+ 474 1
+ 17 578
= 593 594
+ 74 5
+ 596 1
= 597 492
all 598
spec 23 5 146
spec 599 466 600
spec 595 298 601
subst 476 509 479 592 602
subst 476 479 469 507 603
+ 467 87
+ 474 97
= 606 593
refl 605
law 608
subst 607 87 298 448 609
= 94 1
+ 5 81
+ 612 465
+ 17 73
+ 614 472
= 615 1
+ 81 465
+ 5 617
+ 73 472
+ 17 619
= 620 25
spec 261 465 262
refl 618
law 623
subst 621 617 466 622 624
+ 614 1
+ 17 259
= 626 627
spec 599 81 600
spec 628 465 629
subst 616 618 467 625 630
+ 612 83
+ 614 93
= 633 626
spec 162 5 163
refl 632
law 636
subst 634 83 465 635 637
+ 1 93
= 94 639
spec 261 5 262
refl 84
law 642
subst 640 82 612 641 643
subst 611 632 613 638 644
subst 611 613 467 631 645
subst 460 84 467 646 462
subst 99 605 471 610 647
subst 99 471 469 604 648
subst 470 88 469 649 462
+ 105 612
+ 107 465
+ 651 652
+ 127 614
+ 140 472
+ 654 655
= 656 1
+ 612 652
+ 105 658
+ 614 655
+ 127 660
= 661 130
= 660 1
+ 81 652
+ 5 664
+ 73 655
+ 17 666
= 667 25
= 666 1
+ 107 617
+ 140 619
= 671 142
refl 670
law 673
subst 672 617 466 622 674
+ 73 142
+ 140 259
= 676 677
spec 570 107 571
spec 678 465 679
subst 669 670 477 675 680
refl 665
law 682
subst 668 664 477 681 683
spec 628 652 629
subst 663 665 484 684 685
subst 663 484 468 498 686
refl 659
law 688
subst 662 658 468 687 689
+ 654 1
+ 127 626
= 691 692
+ 106 5
+ 694 1
+ 106 8
= 695 696
all 697
spec 23 105 146
spec 698 612 699
spec 693 652 700
subst 657 659 469 690 701
+ 55 5
* 81 703
+ 651 704
+ 654 78
= 706 691
= 78 1
+ 105 5
* 81 709
+ 127 17
* 73 711
= 712 1
* 81 105
+ 714 83
* 73 127
+ 716 93
= 717 1
+ 107 83
+ 140 93
= 720 142
refl 719
law 722
subst 721 83 465 635 723
= 717 639
= 716 1
* 144 17
* 227 74
= 728 204
refl 727
law 730
subst 729 144 116 233 731
= 1 728
* 227 1
* 73 44
= 734 735
* 182 5
* 737 1
* 182 44
= 738 739
all 740
spec 71 81 146
spec 741 1 742
spec 736 17 743
subst 733 727 714 744 731
subst 726 727 133 732 745
subst 726 133 156 173 746
subst 726 156 107 167 747
refl 715
law 749
subst 725 714 107 748 750
subst 718 719 652 724 751
* 73 130
+ 716 160
= 753 754
* 182 8
* 182 1
+ 737 757
= 756 758
all 759
spec 59 81 146
spec 760 105 761
spec 755 5 762
subst 713 715 652 752 763
= 78 160
+ 1 17
= 76 766
refl 703
law 768
subst 767 55 105 363 769
refl 704
law 771
subst 765 703 709 770 772
subst 708 710 652 764 773
refl 705
law 775
subst 707 704 652 774 776
+ 1 78
= 79 778
+ 81 703
= 77 1
+ 81 709
+ 73 711
= 783 1
+ 105 82
+ 127 92
= 786 130
refl 785
law 788
subst 787 82 612 641 789
spec 565 5 572
subst 784 785 651 790 791
= 77 259
refl 780
law 794
subst 793 703 709 770 795
subst 781 782 651 792 796
+ 780 704
refl 798
law 799
subst 779 780 651 797 800
subst 80 705 653 777 801
subst 80 653 469 702 802
subst 80 469 88 650 803
subst 80 88 91 464 804
intro 805
gen 806
gen 807
gen 808
gen 809
gen 810
intro 811
* 54 271
* 5 271
* 17 814
= 813 815
imp 69 816
all 817
* 44 0
* 1 0
* 5 820
= 819 821
ind 69
* 54 0
= 824 1
= 0 1
* 5 0
* 17 0
= 828 55
= 1 827
mul0 1
law 831
refl 820
law 833
subst 830 820 0 832 834
refl 827
law 836
subst 829 0 820 835 837
= 1 828
mul0 5
law 840
subst 839 827 0 841 837
subst 826 827 821 838 842
mul0 44
law 844
subst 825 0 821 843 845
mp 822 823 846
* 100 6
= 848 1
+ 67 54
* 100 5
+ 851 100
= 852 1
+ 68 54
* 74 54
+ 855 100
= 856 1
+ 44 5
* 17 858
+ 54 17
* 74 860
= 861 353
* 17 6
= 1 863
mulS 5 1
law 865
refl 814
law 867
subst 864 814 858 866 868
refl 859
law 870
subst 862 858 814 869 871
= 1 861
+ 54 1
* 74 874
+ 855 353
= 875 876
* 81 8
+ 83 144
= 878 879
all 880
spec 59 17 146
spec 881 44 882
spec 877 5 883
subst 873 859 854 884 871
subst 857 859 815 872 885
+ 1 100
= 852 887
refl 850
law 889
subst 888 67 68 146 890
subst 853 854 815 886 891
mulS 54 1
law 893
subst 849 850 815 892 894
intro 895
gen 896
mp 818 847 897
gen 898
gen 899
mp 72 812 900
intro 901
+ 74 17
* 903 5
= 904 1
* 1 18
* 5 903
= 907 1
+ 105 49
* 5 17
+ 127 910
= 911 1
+ 55 49
+ 75 910
+ 75 1
= 914 915
spec 51 1 146
spec 50 5 917
refl 913
law 919
subst 916 49 44 918 920
+ 1 910
= 911 922
spec 50 17 917
refl 909
law 925
subst 923 105 55 924 926
subst 912 913 62 921 927
* 5 426
+ 127 44
= 929 930
spec 59 1 146
spec 58 17 932
spec 931 5 933
subst 908 909 62 928 934
* 903 1
* 1 903
= 936 937
spec 51 18 146
spec 938 1 939
subst 905 906 62 935 940
gen 941
gen 942
gen 943
mp 66 902 944
intro 945
+ 5 271
* 17 947
* 17 271
+ 54 949
= 948 950
imp 57 951
all 952
+ 1 0
* 5 954
+ 44 827
= 955 956
ind 57
+ 5 0
* 17 959
= 960 1
= 54 1
+ 44 0
+ 54 0
= 964 874
refl 963
law 966
subst 965 0 827 842 967
= 1 964
add0 44
law 970
subst 969 963 44 971 967
subst 962 963 956 968 972
= 960 55
add0 1
law 975
refl 955
law 977
subst 974 954 1 976 978
subst 961 44 956 973 979
mp 957 958 980
+ 17 6
* 74 982
= 983 1
* 17 9
s 18
* 74 986
= 987 1
+ 53 17
* 74 18
+ 990 74
= 991 1
+ 56 17
+ 100 75
+ 994 74
= 995 1
+ 55 17
+ 54 997
+ 75 74
+ 100 999
+ 100 1
= 1000 1001
* 74 6
= 1 1003
mulS 17 1
law 1005
refl 949
law 1007
subst 1004 949 997 1006 1008
refl 998
law 1010
subst 1002 997 949 1009 1011
+ 994 1
+ 100 915
= 1013 1014
+ 102 5
+ 1016 1
+ 102 8
= 1017 1018
all 1019
spec 23 54 146
spec 1020 55 1021
spec 1015 17 1022
subst 996 998 950 1012 1023
+ 1 74
= 991 1025
refl 989
law 1027
subst 1026 53 56 146 1028
subst 992 993 950 1024 1029
mulS 17 8
law 1031
subst 988 989 950 1030 1032
= 983 353
addS 5 1
law 1035
refl 948
law 1037
subst 1034 947 9 1036 1038
subst 984 985 950 1033 1039
intro 1040
gen 1041
mp 953 981 1042
gen 1043
gen 1044
mp 60 946 1045
intro 1046
* 271 5
= 814 1048
imp 50 1049
all 1050
= 820 36
ind 50
= 827 1
* 0 5
= 1 1055
spec 37 1 146
refl 36
law 1058
subst 1056 36 0 1057 1059
subst 1054 0 36 1060 832
mp 1052 1053 1061
= 863 1
= 860 1
+ 49 5
* 6 17
= 1 1066
spec 47 1 146
spec 46 5 1068
refl 1048
law 1070
subst 1067 1048 1065 1069 1071
= 860 766
refl 858
law 1074
subst 1073 44 49 146 1075
subst 1064 1065 1048 1072 1076
subst 1063 858 1048 1077 866
intro 1078
gen 1079
mp 1051 1062 1080
gen 1081
mp 52 1047 1082
intro 1083
* 6 271
+ 814 271
= 1085 1086
imp 46 1087
all 1088
* 271 0
+ 820 0
= 1090 1091
ind 46
* 6 0
= 1094 1
+ 827 0
= 1 1096
add0 820
law 1098
refl 1091
law 1100
subst 1097 1091 820 1099 1101
subst 826 820 1091 1102 835
mul0 271
law 1104
subst 1095 0 1091 1103 1105
mp 1092 1093 1106
s 17
* 1108 6
= 1109 1
+ 43 6
* 1108 5
+ 1112 1108
= 1113 1
+ 45 6
+ 54 5
+ 1116 1108
= 1117 1
+ 45 5
s 1119
+ 1116 17
s 1121
= 1122 1
+ 858 1
s 1124
+ 860 5
s 1126
= 1127 1
+ 858 271
+ 860 6
+ 1 6
= 1130 1131
refl 1129
law 1133
subst 1132 858 814 869 1134
= 1 1130
addS 858 1
law 1137
subst 1136 1129 1125 1138 1134
subst 1128 1129 1086 1135 1139
= 1122 271
+ 1116 1
+ 874 5
= 1142 1143
+ 100 5
+ 1145 1
+ 1001 5
= 1146 1147
all 1148
spec 29 44 146
spec 1149 1 1150
spec 1144 5 1151
refl 1120
law 1153
subst 1141 1119 1124 1152 1154
subst 1123 1125 1086 1140 1155
addS 45 5
law 1157
subst 1118 1120 1086 1156 1158
+ 1 1108
= 1113 1160
refl 1111
law 1162
subst 1161 43 45 146 1163
subst 1114 1115 1086 1159 1164
mulS 6 1
law 1166
subst 1110 1111 1086 1165 1167
intro 1168
gen 1169
mp 1089 1107 1170
gen 1171
mp 48 1084 1172
intro 1173
* 39 271
= 1175 271
imp 41 1176
all 1177
* 39 0
= 1179 0
ind 41
mul0 39
law 1182
mp 1180 1181 1183
* 39 6
= 1185 1
+ 40 39
+ 226 39
= 1188 1
+ 40 0
s 1190
+ 226 0
s 1192
= 1193 1
s 40
s 226
= 1196 271
refl 1195
law 1198
subst 1197 40 1 146 1199
= 1193 271
add0 40
law 1202
refl 1191
law 1204
subst 1201 1190 40 1203 1205
subst 1194 1195 271 1200 1206
addS 40 0
law 1208
subst 1189 1191 271 1207 1209
mulS 39 1
law 1211
subst 1186 1187 271 1210 1212
intro 1213
gen 1214
mp 1178 1184 1215
mp 42 1174 1216
intro 1217
* 0 271
= 1219 0
imp 37 1220
all 1221
* 0 0
= 1223 0
ind 37
mul0 0
law 1226
mp 1224 1225 1227
* 0 6
= 1229 1
+ 36 0
+ 1055 0
= 1232 1
add0 36
law 1234
subst 1233 36 0 146 1235
mulS 0 1
law 1237
subst 1230 1231 0 1236 1238
intro 1239
gen 1240
mp 1222 1228 1241
mp 38 1218 1242
intro 1243
+ 74 18
= 1245 1
+ 903 5
= 1247 1
+ 5 17
+ 1249 1
+ 17 74
+ 1251 1
+ 17 426
= 1252 1253
spec 599 17 600
spec 1254 1 1255
= 1247 13
= 426 1025
spec 15 17 146
spec 1258 5 1259
refl 19
law 1261
subst 1257 18 1249 1260 1262
subst 1248 1250 31 1256 1263
= 1 1247
+ 903 1
+ 74 25
= 1266 1267
+ 82 1
+ 81 8
= 1269 1270
all 1271
spec 23 17 146
spec 1272 5 1273
spec 1268 1 1274
subst 1265 19 20 1275 1262
subst 1246 19 31 1264 1276
gen 1277
gen 1278
gen 1279
mp 35 1244 1280
intro 1281
+ 17 13
+ 596 17
= 1 1284
spec 1272 1 1273
spec 598 5 1286
refl 26
law 1288
subst 1285 26 1283 1287 1289
= 1245 426
= 25 766
spec 15 5 146
spec 1292 1 1293
refl 20
law 1295
subst 1291 8 13 1294 1296
subst 1246 1283 26 1290 1297
subst 1248 20 26 1298 1275
gen 1299
gen 1300
gen 1301
mp 30 1282 1302
intro 1303
+ 18 271
+ 17 947
= 1305 1306
imp 21 1307
all 1308
+ 8 0
+ 5 954
= 1310 1311
ind 21
+ 18 0
= 1314 1
= 18 25
= 1 959
refl 954
law 1318
subst 1317 954 1 976 1319
refl 8
law 1321
subst 1316 1 954 1320 1322
add0 8
law 1324
subst 1315 8 1311 1323 1325
mp 1312 1313 1326
+ 903 6
= 1328 1
s 19
s 1247
= 1331 1
s 20
s 1245
= 1334 1
+ 17 9
+ 74 986
= 1337 426
= 1 982
refl 947
law 1340
subst 1339 947 9 1036 1341
refl 1336
law 1343
subst 1338 9 947 1342 1344
= 1 1337
addS 17 8
law 1347
subst 1346 1336 1333 1348 1344
subst 1335 1336 1306 1345 1349
= 1331 271
refl 1330
law 1352
subst 1351 19 20 146 1353
subst 1332 1333 1306 1350 1354
addS 18 1
law 1356
subst 1329 1330 1306 1355 1357
intro 1358
gen 1359
mp 1309 1327 1360
gen 1361
gen 1362
mp 24 1304 1363
intro 1364
+ 271 5
= 947 1366
imp 14 1367
all 1368
= 954 2
ind 14
= 959 1
+ 0 5
= 1 1373
spec 3 1 146
refl 2
law 1376
subst 1374 2 1 1375 1377
subst 1372 1 2 1378 976
mp 1370 1371 1379
= 982 1
= 986 1
s 13
+ 6 17
= 1 1384
spec 11 1 146
spec 10 5 1386
refl 1366
law 1388
subst 1385 1366 1383 1387 1389
= 986 271
refl 9
law 1392
subst 1391 8 13 146 1393
subst 1382 1383 1366 1390 1394
subst 1381 9 1366 1395 1036
intro 1396
gen 1397
mp 1369 1380 1398
gen 1399
mp 16 1365 1400
intro 1401
+ 6 271
s 947
= 1403 1404
imp 10 1405
all 1406
+ 271 0
s 954
= 1408 1409
ind 10
+ 6 0
= 1412 1
= 6 271
refl 271
law 1415
subst 1414 1 954 1320 1416
add0 271
law 1418
subst 1413 271 1409 1417 1419
mp 1410 1411 1420
+ 1108 6
= 1422 1
s 7
+ 1108 5
s 1425
= 1426 1
s 9
s 986
= 1429 271
refl 1428
law 1431
subst 1430 9 947 1342 1432
= 1426 271
refl 1424
law 1435
subst 1434 7 9 146 1436
subst 1427 1428 1404 1433 1437
addS 6 1
law 1439
subst 1423 1424 1404 1438 1440
intro 1441
gen 1442
mp 1407 1421 1443
gen 1444
mp 12 1402 1445
intro 1446
+ 0 271
= 1448 271
imp 3 1449
all 1450
+ 0 0
= 1452 0
ind 3
add0 0
law 1455
mp 1453 1454 1456
+ 0 6
= 1458 1
s 2
s 1373
= 1461 271
refl 1460
law 1463
subst 1462 2 1 146 1464
addS 0 1
law 1466
subst 1459 1460 271 1465 1467
intro 1468
gen 1469
mp 1451 1457 1470
mp 4 1447 1471"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 + n3) + (n0 * n3)) = (n1 * n2)) → (((n0 + ((n2 * n4) + n3)) + (n0 * ((n2 * n4) + n3))) = ((((Nat.succ n0) * n4) + n1) * n2)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 + n3) + (n0 * n3)) = (n1 * n2)) → (((n0 + ((n2 * n4) + n3)) + (n0 * ((n2 * n4) + n3))) = ((((Nat.succ n0) * n4) + n1) * n2)))))))) :=
  exportedNegative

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
