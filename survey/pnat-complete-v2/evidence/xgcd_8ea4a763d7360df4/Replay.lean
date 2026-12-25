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
v n1
+ 1 2
v n3
= 3 4
v n0
+ 1 6
v n2
= 7 8
s 2
* 1 10
s 6
* 0 12
+ 11 13
= 14 4
* 0 10
* 1 12
+ 16 17
= 18 8
bot
imp 19 20
imp 15 21
imp 22 20
imp 9 23
imp 5 24
all 25
all 26
all 27
all 28"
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
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
* 1 9
* 54 147
+ 228 229
= 230 20
* 54 9
* 1 147
+ 232 233
= 234 96
hyp
* 54 130
+ 237 228
= 238 0
+ 54 8
= 240 96
= 196 111
= 147 111
imp 242 243
= 196 8
= 147 8
imp 245 246
all 247
= 28 9
imp 249 83
all 250
imp 251 83
= 11 130
imp 253 83
all 254
imp 255 83
= 9 0
imp 256 257
imp 166 258
spec 173 147 236
spec 259 8 260
imp 135 83
s 96
+ 263 0
= 264 8
imp 265 83
all 266
imp 267 83
imp 268 83
= 11 96
imp 270 83
all 271
imp 272 83
imp 269 273
spec 184 8 236
spec 274 147 275
+ 20 9
s 277
+ 278 0
= 279 277
imp 280 83
all 281
imp 282 83
+ 8 147
spec 143 284 236
+ 240 130
+ 286 0
= 287 277
imp 288 83
all 289
imp 290 83
= 279 286
imp 292 83
all 293
imp 294 83
+ 96 130
s 296
+ 297 0
+ 54 20
+ 299 263
= 298 300
imp 301 83
all 302
imp 303 83
+ 300 0
= 305 8
imp 306 83
all 307
imp 308 83
= 298 8
imp 310 83
all 311
imp 312 83
imp 309 313
imp 304 314
+ 111 263
s 316
+ 317 0
= 318 20
imp 319 83
all 320
imp 321 83
= 318 8
imp 323 83
all 324
imp 325 83
imp 92 326
imp 322 327
all 328
+ 196 9
s 284
spec 109 331 236
spec 329 330 332
spec 315 284 333
+ 331 1
= 335 330
spec 293 1 236
+ 278 1
= 338 0
* 54 8
s 54
+ 340 341
+ 55 342
= 0 286
= 286 0
* 1 8
+ 346 54
+ 55 347
+ 340 54
+ 51 349
+ 348 350
+ 347 349
= 352 342
+ 54 1
= 354 54
+ 199 54
* 54 20
+ 357 54
+ 356 358
+ 357 341
= 359 360
+ 55 356
+ 51 358
+ 362 363
+ 55 360
= 364 365
imp 361 366
imp 355 367
* 1 96
+ 369 54
* 54 96
+ 371 54
+ 370 372
= 373 8
+ 55 370
+ 51 372
+ 375 376
+ 55 8
= 377 378
imp 374 379
imp 355 380
all 381
= 354 20
* 1 111
+ 384 54
* 54 111
+ 386 54
+ 385 387
= 388 8
+ 55 385
+ 51 387
+ 390 391
= 392 217
imp 389 393
imp 383 394
all 395
all 396
* 1 207
+ 398 54
+ 399 96
= 400 8
+ 55 399
+ 51 96
+ 402 403
= 404 217
imp 401 405
imp 383 406
all 407
all 408
all 409
+ 55 111
+ 411 403
= 412 217
imp 211 413
imp 383 414
all 415
all 416
all 417
all 418
+ 54 207
= 420 20
+ 411 215
= 422 217
imp 211 423
imp 421 424
all 425
all 426
all 427
all 428
all 429
spec 226 54 236
spec 430 1 431
spec 419 347 432
spec 410 349 433
spec 397 54 434
spec 382 342 435
spec 368 0 436
spec 3 54 236
mp 355 437 438
+ 54 54
= 440 341
+ 1 54
= 442 54
+ 51 54
+ 55 54
+ 444 445
+ 55 341
= 446 447
imp 441 448
imp 443 449
= 440 8
= 446 378
imp 451 452
imp 443 453
all 454
= 442 20
= 446 217
imp 451 457
imp 456 458
all 459
all 460
+ 54 96
= 462 8
+ 55 96
+ 444 464
= 465 217
imp 463 466
imp 456 467
all 468
all 469
all 470
+ 51 111
+ 472 464
= 473 217
imp 211 474
imp 456 475
all 476
all 477
all 478
all 479
+ 1 207
= 481 20
+ 472 215
= 483 217
imp 211 484
imp 482 485
all 486
all 487
all 488
all 489
all 490
spec 226 1 236
spec 491 54 492
spec 480 54 493
spec 471 54 494
spec 461 54 495
spec 455 341 496
spec 450 8 497
spec 6 54 236
mp 443 498 499
= 440 0
s 354
= 502 147
refl 502
law 504
subst 503 354 54 438 505
addS 54 1
law 507
subst 501 502 341 506 508
mp 441 500 509
mp 353 439 510
= 9 350
= 196 348
+ 340 356
= 240 514
= 130 0
+ 514 0
= 286 517
imp 516 518
imp 515 519
= 299 8
= 263 0
= 300 11
imp 522 523
imp 521 524
all 525
+ 462 20
= 527 11
imp 187 528
imp 463 529
all 530
all 531
spec 194 196 236
spec 532 9 533
spec 526 348 534
spec 520 350 535
= 240 0
+ 51 347
+ 346 1
+ 55 539
+ 538 540
+ 347 539
= 542 347
+ 199 1
+ 356 544
= 545 356
+ 51 356
+ 55 544
+ 547 548
= 549 362
imp 546 550
imp 443 551
+ 369 1
+ 370 553
= 554 8
+ 51 370
+ 55 553
+ 556 557
= 558 378
imp 555 559
imp 443 560
all 561
+ 384 1
+ 385 563
= 564 8
+ 51 385
+ 55 563
+ 566 567
= 568 217
imp 565 569
imp 456 570
all 571
all 572
+ 51 399
+ 574 464
= 575 217
imp 401 576
imp 456 577
all 578
all 579
all 580
spec 480 347 493
spec 581 539 582
spec 573 54 583
spec 562 347 584
spec 552 0 585
mp 443 586 499
+ 1 1
= 588 1
+ 51 1
+ 444 590
= 591 444
imp 355 592
imp 589 593
= 354 8
+ 51 8
= 591 596
imp 595 597
imp 589 598
all 599
= 588 20
= 591 217
imp 595 602
imp 601 603
all 604
all 605
+ 444 403
= 607 217
imp 463 608
imp 601 609
all 610
all 611
all 612
+ 472 403
= 614 217
imp 211 615
imp 601 616
all 617
all 618
all 619
all 620
spec 491 1 492
spec 621 54 622
spec 613 1 623
spec 606 1 624
spec 600 54 625
spec 594 8 626
spec 3 1 236
mp 589 627 628
mp 355 629 438
mp 543 587 630
= 0 540
= 54 538
+ 346 356
= 54 634
+ 634 0
= 240 636
imp 88 637
imp 635 638
= 54 8
= 299 11
imp 187 641
imp 640 642
all 643
all 644
spec 194 54 236
spec 645 0 646
spec 644 538 647
spec 639 540 648
= 54 347
= 54 0
+ 346 0
= 54 652
imp 651 653
spec 204 0 236
spec 203 54 655
spec 654 347 656
= 54 54
= 54 200
imp 651 659
+ 369 0
= 8 661
imp 88 662
all 663
spec 204 8 236
spec 664 54 665
spec 660 54 666
refl 54
law 668
mp 658 667 669
mp 650 657 670
mp 633 649 671
+ 340 544
= 0 673
= 673 0
add0 0
law 676
+ 0 539
+ 8 544
= 679 11
= 544 0
add0 1
law 682
= 544 2
spec 52 8 236
refl 539
law 686
subst 684 346 1 685 687
subst 681 588 1 683 688
refl 678
law 690
subst 680 539 1 689 691
+ 0 544
= 673 693
spec 56 0 236
refl 540
law 696
subst 694 55 0 695 697
subst 675 678 2 692 698
subst 675 2 0 677 699
subst 674 540 0 700 697
mp 632 672 701
subst 537 541 348 631 702
mp 513 536 703
= 299 0
+ 340 1
+ 51 706
+ 538 707
+ 347 706
= 709 349
+ 357 1
+ 356 711
= 712 358
+ 51 711
+ 547 714
= 715 363
imp 713 716
imp 589 717
+ 371 1
+ 370 719
= 720 8
+ 51 719
+ 556 722
= 723 596
imp 721 724
imp 589 725
all 726
+ 386 1
+ 385 728
= 729 8
+ 51 728
+ 566 731
= 732 217
imp 730 733
imp 601 734
all 735
all 736
+ 574 403
= 738 217
imp 401 739
imp 601 740
all 741
all 742
all 743
spec 621 347 622
spec 744 706 745
spec 737 1 746
spec 727 349 747
spec 718 0 748
mp 589 749 628
+ 55 1
+ 444 751
= 752 445
imp 355 753
imp 443 754
= 752 378
imp 595 756
imp 443 757
all 758
= 752 217
imp 595 760
imp 456 761
all 762
all 763
spec 471 1 494
spec 764 54 765
spec 759 54 766
spec 755 8 767
mp 443 768 499
mp 355 769 438
mp 710 750 770
= 8 707
= 299 636
imp 187 773
imp 635 774
= 96 0
= 462 11
imp 776 777
imp 640 778
all 779
spec 645 8 646
spec 780 538 781
spec 775 707 782
mp 633 783 671
+ 346 711
= 0 785
= 785 0
+ 1 8
spec 6 8 236
+ 1 706
+ 1 711
= 791 5
= 711 0
+ 8 1
add0 8
law 795
= 711 2
spec 56 8 236
refl 706
law 799
subst 797 340 8 798 800
subst 793 794 8 796 801
refl 790
law 803
subst 792 706 8 802 804
+ 0 711
= 785 806
spec 52 0 236
refl 707
law 809
subst 807 51 1 808 810
subst 787 790 788 805 811
subst 787 788 8 789 812
subst 786 707 8 813 810
mp 772 784 814
subst 705 708 350 771 815
spec 197 8 236
subst 516 240 350 816 817
mp 512 704 818
subst 345 351 343 511 819
refl 330
law 821
subst 344 330 343 820 822
+ 51 539
+ 343 824
+ 342 539
= 826 342
+ 360 544
= 828 360
+ 51 544
+ 365 830
= 831 365
imp 829 832
imp 355 833
+ 371 341
+ 835 553
= 836 8
+ 55 835
+ 51 553
+ 838 839
= 840 378
imp 837 841
imp 355 842
all 843
+ 386 341
+ 845 563
= 846 8
+ 55 845
+ 51 563
+ 848 849
= 850 217
imp 847 851
imp 383 852
all 853
all 854
* 54 207
+ 856 341
+ 857 96
= 858 8
+ 55 857
+ 860 403
= 861 217
imp 859 862
imp 383 863
all 864
all 865
all 866
spec 419 342 432
spec 867 539 868
spec 855 54 869
spec 844 342 870
spec 834 0 871
mp 355 872 438
+ 341 1
= 874 341
+ 447 590
= 876 447
imp 875 877
imp 355 878
= 874 8
= 876 378
imp 880 881
imp 355 882
all 883
= 876 217
imp 880 885
imp 383 886
all 887
all 888
+ 341 96
= 890 8
+ 447 403
= 892 217
imp 891 893
imp 383 894
all 895
all 896
all 897
spec 419 341 432
spec 898 1 899
spec 889 54 900
spec 884 341 901
spec 879 8 902
mp 355 903 438
spec 3 341 236
mp 875 904 905
mp 827 873 906
= 1 824
= 331 343
+ 340 360
= 278 910
= 1 0
+ 910 0
= 338 913
imp 912 914
imp 911 915
= 297 8
+ 297 1
= 918 11
imp 912 919
imp 917 920
all 921
= 317 8
+ 317 20
= 924 11
imp 187 925
imp 923 926
all 927
all 928
spec 194 331 236
spec 929 1 930
spec 922 343 931
spec 916 824 932
= 278 0
+ 54 284
+ 54 277
= 936 0
+ 55 349
+ 538 938
+ 55 358
+ 547 940
= 941 365
imp 361 942
imp 443 943
+ 55 372
+ 556 945
= 946 378
imp 374 947
imp 443 948
all 949
+ 55 387
+ 566 951
= 952 217
imp 389 953
imp 456 954
all 955
all 956
spec 581 349 582
spec 957 54 958
spec 950 342 959
spec 944 0 960
mp 443 961 499
mp 353 962 510
= 284 938
= 277 0
= 936 636
imp 965 966
imp 635 967
= 296 0
+ 54 296
= 970 11
imp 969 971
imp 640 972
all 973
spec 645 284 646
spec 974 538 975
spec 968 938 976
mp 633 977 671
+ 707 348
+ 706 347
= 980 349
+ 711 356
= 982 358
+ 714 362
= 984 940
imp 983 985
imp 443 986
+ 719 370
= 988 8
+ 722 375
= 990 378
imp 989 991
imp 443 992
all 993
+ 728 385
= 995 8
+ 731 390
= 997 217
imp 996 998
imp 456 999
all 1000
all 1001
+ 856 1
+ 1003 96
= 1004 8
+ 51 1003
+ 1006 464
= 1007 217
imp 1005 1008
imp 456 1009
all 1010
all 1011
all 1012
spec 480 706 493
spec 1013 347 1014
spec 1002 54 1015
spec 994 349 1016
spec 987 0 1017
mp 443 1018 499
+ 751 444
= 1020 445
imp 443 1021
imp 355 1022
= 442 8
= 1020 378
imp 1024 1025
imp 355 1026
all 1027
= 1020 217
imp 1024 1029
imp 383 1030
all 1031
all 1032
+ 1 96
= 1034 8
+ 751 403
= 1036 217
imp 1035 1037
imp 383 1038
all 1039
all 1040
all 1041
spec 419 1 432
spec 1042 54 1043
spec 1033 54 1044
spec 1028 54 1045
spec 1023 8 1046
mp 355 1047 438
mp 443 1048 499
mp 981 1019 1049
= 147 348
= 20 785
+ 785 0
= 277 1053
imp 257 1054
imp 1052 1055
= 296 11
imp 516 1057
imp 186 1058
all 1059
= 111 8
= 117 11
imp 187 1062
imp 1061 1063
all 1064
all 1065
spec 194 8 236
spec 1066 147 1067
spec 1060 707 1068
spec 1056 348 1069
mp 772 1070 814
spec 197 0 236
subst 257 196 348 703 1072
mp 1051 1071 1073
subst 965 979 938 1050 1074
mp 964 978 1075
subst 937 939 343 963 1076
spec 197 284 236
subst 934 935 343 1077 1078
mp 909 933 1079
= 1 539
= 1 652
imp 912 1082
spec 203 1 655
spec 1083 539 1084
= 1 1
= 1 200
imp 912 1087
spec 664 1 665
spec 1088 1 1089
refl 1
law 1091
mp 1086 1090 1092
mp 1081 1085 1093
mp 908 1080 1094
subst 339 825 343 907 1095
subst 339 343 330 823 1096
mp 336 337 1097
intro 1098
mp 295 334 1099
+ 240 0
= 1101 20
imp 1102 83
all 1103
imp 1104 83
+ 299 0
= 1106 96
imp 1107 83
all 1108
imp 1109 83
= 305 119
imp 1111 83
all 1112
imp 1113 83
imp 268 1114
imp 1110 1115
+ 462 0
= 1117 111
imp 1118 83
all 1119
imp 1120 83
+ 527 0
+ 111 8
= 1122 1123
imp 1124 83
all 1125
imp 1126 83
imp 92 1127
imp 1121 1128
all 1129
+ 54 111
+ 1131 0
= 1132 96
imp 1133 83
all 1134
imp 1135 83
+ 1131 20
+ 1137 0
= 1138 119
imp 1139 83
all 1140
imp 1141 83
imp 92 1142
imp 1136 1143
all 1144
all 1145
spec 128 196 236
spec 1146 8 1147
spec 1130 9 1148
spec 1116 147 1149
= 1106 8
imp 1151 83
all 1152
imp 1153 83
imp 537 1154
spec 94 196 236
spec 1155 8 1156
mp 245 1157 236
mp 1105 1150 1158
mp 135 1159 236
mp 291 1100 1160
mp 283 285 1161
intro 1162
mp 262 276 1163
mp 178 261 1164
s 9
+ 1166 0
= 1167 20
imp 1168 83
all 1169
imp 1170 83
imp 1171 83
s 130
+ 1173 0
= 1174 8
imp 1175 83
all 1176
imp 1177 83
imp 1178 83
imp 1179 256
spec 184 147 236
spec 1180 8 1181
+ 240 20
s 1183
+ 1184 0
= 1185 1183
imp 1186 83
all 1187
imp 1188 83
+ 196 8
spec 143 1190 236
+ 20 1166
+ 1192 0
= 1193 1183
imp 1194 83
all 1195
imp 1196 83
= 1185 1192
imp 1198 83
all 1199
imp 1200 83
+ 299 96
s 1202
+ 1203 0
+ 96 1173
= 1204 1205
imp 1206 83
all 1207
imp 1208 83
+ 1205 0
= 1210 8
imp 1211 83
all 1212
imp 1213 83
= 1204 8
imp 1215 83
all 1216
imp 1217 83
imp 1214 1218
imp 1209 1219
+ 462 111
s 1221
+ 1222 0
= 1223 20
imp 1224 83
all 1225
imp 1226 83
= 1223 8
imp 1228 83
all 1229
imp 1230 83
imp 92 1231
imp 1227 1232
all 1233
s 147
+ 8 1235
s 1190
spec 109 1237 236
spec 1234 1236 1238
spec 1220 1190 1239
+ 1237 1
= 1241 1236
spec 1199 1 236
+ 1184 1
= 1244 0
= 0 1192
= 1192 0
+ 346 341
+ 55 1248
+ 707 1249
+ 706 1248
= 1251 342
+ 199 341
+ 711 1253
= 1254 360
+ 55 1253
+ 714 1256
= 1257 365
imp 1255 1258
imp 443 1259
+ 369 341
+ 719 1261
= 1262 8
+ 55 1261
+ 722 1264
= 1265 378
imp 1263 1266
imp 443 1267
all 1268
+ 384 341
+ 728 1270
= 1271 8
+ 55 1270
+ 731 1273
= 1274 217
imp 1272 1275
imp 456 1276
all 1277
all 1278
spec 1013 1248 1014
spec 1279 54 1280
spec 1269 342 1281
spec 1260 0 1282
mp 443 1283 499
+ 1 341
= 1285 341
+ 51 341
+ 751 1287
= 1288 447
imp 1286 1289
imp 355 1290
= 1285 8
= 1288 378
imp 1292 1293
imp 355 1294
all 1295
= 1288 217
imp 1292 1297
imp 383 1298
all 1299
all 1300
spec 1042 341 1043
spec 1301 54 1302
spec 1296 341 1303
spec 1291 8 1304
mp 355 1305 438
spec 6 341 236
mp 1286 1306 1307
mp 1252 1284 1308
= 1235 1249
= 1166 0
= 1192 1053
imp 1311 1312
imp 1052 1313
= 1173 0
= 1205 11
imp 1315 1316
imp 186 1317
all 1318
spec 1066 1235 1067
spec 1319 707 1320
spec 1314 1249 1321
mp 772 1322 814
+ 54 147
+ 54 9
= 1325 0
+ 538 348
+ 347 347
= 1328 1248
+ 356 356
= 1330 1253
+ 547 362
= 1332 1256
imp 1331 1333
imp 443 1334
+ 370 370
= 1336 8
+ 556 375
= 1338 378
imp 1337 1339
imp 443 1340
all 1341
+ 385 385
= 1343 8
+ 566 390
= 1345 217
imp 1344 1346
imp 456 1347
all 1348
all 1349
spec 581 347 582
spec 1350 54 1351
spec 1342 1248 1352
spec 1335 0 1353
mp 443 1354 499
+ 444 444
= 1356 1287
imp 441 1357
imp 589 1358
= 1356 596
imp 451 1360
imp 589 1361
all 1362
= 1356 217
imp 451 1364
imp 601 1365
all 1366
all 1367
spec 613 54 623
spec 1368 1 1369
spec 1363 341 1370
spec 1359 8 1371
mp 589 1372 628
mp 441 1373 509
mp 1329 1355 1374
= 1325 636
imp 257 1376
imp 635 1377
+ 54 130
= 1379 11
imp 516 1380
imp 640 1381
all 1382
spec 645 147 646
spec 1383 538 1384
spec 1378 348 1385
mp 633 1386 671
mp 1051 1387 1073
subst 1326 1327 1249 1375 1388
spec 197 147 236
subst 1311 1324 1249 1389 1390
mp 1310 1323 1391
subst 1247 1250 343 1309 1392
refl 1236
law 1394
subst 1246 1236 343 1393 1395
= 1237 343
= 1184 910
= 1244 913
imp 912 1399
imp 1398 1400
= 1203 8
+ 1203 1
= 1403 11
imp 912 1404
imp 1402 1405
all 1406
= 1222 8
+ 1222 20
= 1409 11
imp 187 1410
imp 1408 1411
all 1412
all 1413
spec 194 1237 236
spec 1414 1 1415
spec 1407 343 1416
spec 1401 824 1417
= 1184 0
+ 54 1190
+ 54 1183
= 1421 0
= 1190 938
= 1183 0
= 1421 636
imp 1424 1425
imp 635 1426
= 1202 0
+ 54 1202
= 1429 11
imp 1428 1430
imp 640 1431
all 1432
spec 645 1190 646
spec 1433 538 1434
spec 1427 938 1435
mp 633 1436 671
+ 348 707
+ 362 714
= 1439 940
imp 713 1440
imp 355 1441
+ 375 722
= 1443 378
imp 721 1444
imp 355 1445
all 1446
+ 390 731
= 1448 217
imp 730 1449
imp 383 1450
all 1451
all 1452
spec 410 706 433
spec 1453 54 1454
spec 1447 349 1455
spec 1442 0 1456
mp 355 1457 438
mp 710 1458 770
= 1183 517
imp 187 1460
imp 515 1461
= 1202 11
imp 776 1463
imp 521 1464
all 1465
spec 532 8 533
spec 1466 348 1467
spec 1462 707 1468
mp 513 1469 703
mp 772 1470 814
subst 1424 1438 938 1459 1471
mp 1423 1437 1472
subst 1422 939 343 963 1473
spec 197 1190 236
subst 1419 1420 343 1474 1475
mp 1397 1418 1476
mp 908 1477 1094
subst 1245 825 343 907 1478
subst 1245 343 1236 1396 1479
mp 1242 1243 1480
intro 1481
mp 1201 1240 1482
= 28 240
imp 1484 83
all 1485
imp 1486 83
= 97 299
imp 1488 83
all 1489
imp 1490 83
+ 299 8
= 1210 1492
imp 1493 83
all 1494
imp 1495 83
imp 1178 1496
imp 1491 1497
= 112 462
imp 1499 83
all 1500
imp 1501 83
+ 462 8
= 118 1503
imp 1504 83
all 1505
imp 1506 83
imp 92 1507
imp 1502 1508
all 1509
+ 207 0
= 1511 96
imp 1512 83
all 1513
imp 1514 83
+ 207 20
+ 1516 0
= 1517 119
imp 1518 83
all 1519
imp 1520 83
imp 92 1521
imp 1515 1522
all 1523
all 1524
spec 128 8 236
spec 1525 196 1526
spec 1510 1235 1527
spec 1498 8 1528
= 8 196
imp 187 105
spec 94 8 236
spec 1531 196 1532
= 0 240
refl 196
law 1535
subst 1534 196 8 236 1536
mp 1530 1533 1537
mp 1487 1529 1538
mp 1171 1539 236
mp 1197 1483 1540
mp 1189 1191 1541
intro 1542
mp 1172 1182 1543
mp 252 1165 1544
intro 1545
gen 1546
gen 1547
spec 248 96 1548
spec 244 8 1549
mp 241 1550 236
= 0 130
+ 8 54
= 28 45
spec 18 8 236
spec 1554 54 1555
+ 20 54
= 0 1557
= 1557 0
s 794
+ 20 1
s 1561
= 1562 147
refl 1560
law 1564
subst 1563 794 8 796 1565
addS 8 1
law 1567
subst 1559 1560 9 1566 1568
refl 1553
law 1570
subst 1558 1553 9 1569 1571
subst 516 1553 240 1556 1572
refl 9
law 1574
subst 1552 9 240 1573 1575
+ 240 1
add0 240
law 1578
+ 240 233
+ 299 228
= 1581 1106
= 228 0
* 1 196
spec 52 196 236
= 228 51
+ 0 54
spec 18 0 236
spec 17 54 1588
= 0 1553
= 1553 0
s 2
= 1560 147
refl 1592
law 1594
subst 1593 2 0 677 1595
addS 0 1
law 1597
subst 1591 1592 147 1596 1598
refl 1587
law 1600
subst 1590 1587 147 1599 1601
subst 257 1587 196 1589 1602
refl 233
law 1604
subst 1586 147 196 1603 1605
subst 1583 1584 1 1585 1606
refl 1580
law 1608
subst 1582 233 1 1607 1609
+ 0 228
= 238 1611
= 237 0
* 54 240
* 54 299
= 1615 0
* 54 54
+ 1617 340
+ 1617 357
= 1619 0
+ 54 340
+ 54 357
= 1622 196
refl 1621
law 1624
subst 1623 340 8 798 1625
+ 0 357
= 1619 1627
spec 56 54 236
refl 1618
law 1630
subst 1628 1617 54 1629 1631
subst 1620 1621 240 1626 1632
* 54 196
+ 1617 55
= 1634 1635
* 54 11
+ 340 55
= 1637 1638
all 1639
spec 74 54 236
spec 1640 54 1641
spec 1636 8 1642
subst 1616 1618 240 1633 1643
= 237 55
refl 232
law 1646
subst 1645 9 240 1573 1647
subst 1613 1614 240 1644 1648
refl 234
law 1650
subst 1612 232 240 1649 1651
subst 239 1580 1577 1610 1652
subst 239 1577 240 1579 1653
subst 239 240 9 1576 1654
subst 239 9 96 1551 1655
mp 235 236 1656
* 1 130
+ 1658 232
= 1659 0
= 196 20
= 196 96
= 147 96
imp 1662 1663
spec 248 20 1548
spec 1664 0 1665
mp 1661 1666 236
= 0 9
refl 147
law 1669
subst 1668 147 196 1603 1670
+ 1 196
spec 6 196 236
+ 1 229
+ 1 232
= 1675 5
= 232 0
= 1614 0
= 1618 0
+ 54 55
= 1621 196
refl 1680
law 1682
subst 1681 55 0 695 1683
+ 0 340
= 1618 1685
refl 1635
law 1687
subst 1686 1617 54 1629 1688
subst 1679 1680 196 1684 1689
spec 1636 0 1642
subst 1678 1635 196 1690 1691
= 232 55
refl 229
law 1694
subst 1693 147 196 1603 1695
subst 1677 1634 196 1692 1696
refl 1674
law 1698
subst 1676 229 196 1697 1699
+ 0 232
= 1659 1701
= 1658 0
* 1 240
spec 52 240 236
= 1658 51
refl 228
law 1707
subst 1706 9 240 1573 1708
subst 1703 1704 1 1705 1709
refl 230
law 1711
subst 1702 228 1 1710 1712
subst 1660 1674 1672 1700 1713
subst 1660 1672 196 1673 1714
subst 1660 196 147 1671 1715
subst 1660 147 20 1667 1716
mp 231 1657 1717
intro 1718
intro 1719
intro 1720
gen 1721
gen 1722
gen 1723
gen 1724
intro 1725
v n7
* 1727 8
+ 1728 207
* 206 8
+ 1730 111
+ 1729 1731
= 1732 0
* 208 0
+ 1734 210
+ 1727 206
* 1736 8
+ 207 111
+ 1737 1738
= 1739 0
+ 70 210
* 96 8
+ 1742 1738
+ 1742 0
= 1743 1744
refl 1741
law 1746
subst 1745 210 8 236 1747
+ 64 1738
= 1739 1749
refl 1735
law 1751
subst 1750 208 20 236 1752
subst 1740 1741 217 1748 1753
* 0 207
* 0 206
+ 96 111
+ 1756 1757
+ 1755 1758
= 0 1739
+ 1755 1756
+ 1761 1757
* 8 206
* 8 1727
+ 1763 1764
+ 1765 0
+ 1764 0
+ 1763 1767
= 1766 1768
* 20 1727
+ 1770 8
+ 1771 0
+ 1770 11
= 1772 1773
all 1774
spec 26 1755 236
spec 1775 1756 1776
spec 1769 1757 1777
+ 1761 210
+ 1765 1738
= 1780 1766
+ 0 207
= 1511 1782
spec 18 111 236
spec 1783 96 1784
refl 1779
law 1786
subst 1781 210 1757 1785 1787
+ 0 1738
= 1739 1789
= 1737 0
+ 207 206
* 1792 0
+ 206 1727
* 1794 8
= 1795 0
+ 214 212
+ 1730 1728
= 1798 0
+ 1755 212
+ 1763 1728
+ 1763 0
= 1801 1802
* 1727 0
* 0 1727
= 1804 1805
spec 66 206 236
spec 1806 0 1807
refl 1800
law 1809
subst 1803 212 1756 1808 1810
+ 0 1728
= 1798 1812
= 212 1756
spec 66 207 236
spec 1814 0 1815
refl 1797
law 1817
subst 1813 214 1755 1816 1818
subst 1799 1800 1761 1811 1819
* 1794 0
+ 212 1804
= 1821 1822
+ 1727 8
* 1824 0
+ 1804 59
= 1825 1826
all 1827
spec 80 207 236
spec 1828 206 1829
spec 1823 0 1830
subst 1796 1797 1761 1820 1831
= 1737 64
+ 1727 0
+ 0 1727
= 1834 1835
spec 18 206 236
spec 1836 207 1837
refl 1734
law 1839
subst 1833 208 1792 1838 1840
subst 1791 1793 1761 1832 1841
subst 1790 1734 1761 1842 1752
subst 1740 1779 1762 1788 1843
subst 1740 1762 1759 1778 1844
subst 1760 1735 1759 1845 1752
+ 1756 111
+ 1755 96
+ 1847 1848
+ 1764 207
+ 1763 111
+ 1850 1851
= 1852 0
+ 1755 1757
+ 1756 1854
+ 1764 1802
= 1856 1768
v n8
* 20 1858
+ 1859 11
+ 1859 0
+ 8 1861
= 1860 1862
all 1863
spec 37 1756 236
spec 1864 1755 1865
spec 1857 1757 1866
+ 111 1848
+ 1756 1868
+ 207 1851
+ 1764 1870
= 1871 1767
= 1870 0
+ 1755 210
+ 1763 1738
= 1875 1802
refl 1874
law 1877
subst 1876 210 1757 1785 1878
+ 207 1802
+ 1763 1511
= 1880 1881
+ 206 11
+ 206 0
+ 8 1884
= 1883 1885
all 1886
spec 37 111 236
spec 1887 1755 1888
spec 1882 96 1889
subst 1873 1874 1854 1879 1890
refl 1869
law 1892
subst 1872 1868 1854 1891 1893
+ 1850 0
+ 1764 1511
= 1895 1896
+ 1859 8
+ 1898 0
= 1899 1860
all 1900
spec 26 1756 236
spec 1901 111 1902
spec 1897 1848 1903
subst 1853 1869 1855 1894 1904
subst 1853 1855 1759 1867 1905
+ 1847 215
+ 1850 1731
= 1908 1895
+ 0 111
= 1731 1910
refl 215
law 1912
subst 1911 214 1755 1816 1913
refl 1907
law 1915
subst 1909 215 1848 1914 1916
+ 0 1731
= 1732 1918
= 1729 1782
refl 213
law 1921
subst 1920 212 1756 1808 1922
refl 216
law 1924
subst 1919 213 1847 1923 1925
subst 1733 1907 1849 1917 1926
subst 1733 1849 1759 1906 1927
subst 1733 1759 1735 1846 1928
subst 1733 1735 217 1754 1929
intro 1930
intro 1931
gen 1932
gen 1933
gen 1934
gen 1935
gen 1936
gen 1937
gen 1938
mp 227 1726 1939
intro 1940
+ 369 8
= 0 1942
= 1942 0
spec 6 0 236
= 1942 16
spec 52 20 236
refl 200
law 1948
subst 1946 199 1 1947 1949
subst 1944 5 0 1945 1950
subst 1943 200 0 1951 1949
subst 187 0 200 1952 236
intro 1953
gen 1954
gen 1955
gen 1956
mp 205 1941 1957
intro 1958
gen 1603
mp 198 1959 1960
intro 1961
= 210 0
+ 8 20
+ 20 96
= 1965 28
refl 1964
law 1967
subst 1966 20 0 236 1968
+ 0 96
= 210 1970
refl 188
law 1972
subst 1971 96 8 236 1973
subst 1963 1964 11 1969 1974
intro 1975
intro 1976
gen 1977
gen 1978
gen 1979
gen 1980
mp 195 1962 1981
intro 1982
imp 158 83
spec 180 0 236
spec 179 8 1985
mp 1984 1986 236
mp 166 236 1987
intro 1988
dne 1989
intro 1990
gen 1991
gen 1992
mp 185 1983 1993
intro 1994
= 0 8
imp 1996 83
spec 169 0 236
spec 168 8 1998
imp 105 83
imp 2000 273
spec 160 8 236
spec 2001 0 2002
mp 154 2003 236
mp 158 1999 2004
spec 1531 0 1532
refl 0
law 2007
subst 1996 0 8 236 2008
mp 88 2006 2009
mp 92 236 2010
intro 2011
mp 1997 2005 2012
intro 2013
gen 2014
gen 2015
mp 181 1995 2016
intro 2017
= 131 20
imp 2019 83
all 2020
imp 2021 83
spec 143 8 236
= 264 20
imp 2024 83
all 2025
imp 2026 83
imp 92 268
imp 2027 2028
s 111
+ 2030 0
= 2031 20
imp 2032 83
all 2033
imp 2034 83
= 2031 8
imp 2036 83
all 2037
imp 2038 83
imp 92 2039
imp 2035 2040
all 2041
spec 109 9 236
spec 2042 0 2043
spec 2029 8 2044
imp 187 83
imp 2046 268
imp 105 2047
spec 169 8 236
spec 2048 0 2049
mp 92 2050 236
mp 162 2051 236
mp 166 2045 2052
mp 158 2053 236
mp 2022 2023 2054
intro 2055
dne 2056
intro 2057
intro 2058
gen 2059
gen 2060
mp 174 2018 2061
intro 2062
spec 152 0 236
mp 146 2064 236
= 2031 96
imp 2066 83
all 2067
imp 2068 83
spec 2067 0 236
+ 2030 8
= 2071 0
= 0 96
= 0 117
refl 119
law 2075
subst 2074 119 20 236 2076
refl 20
law 2078
subst 2073 20 119 2077 2079
= 2071 112
= 0 20
refl 8
law 2083
subst 2082 8 147 236 2084
+ 54 1970
+ 96 147
+ 111 9
= 0 2088
= 2088 0
+ 96 196
+ 111 240
= 2092 0
+ 54 97
+ 54 1123
= 2095 196
= 112 1910
spec 18 96 236
spec 2097 0 2098
refl 2094
law 2100
subst 2096 97 1970 2099 2101
+ 111 196
+ 54 112
= 2103 2104
+ 207 11
+ 8 1511
= 2106 2107
all 2108
spec 37 96 236
spec 2109 54 2110
spec 2105 0 2111
subst 2093 2094 2086 2102 2112
= 2088 112
refl 2087
law 2115
subst 2114 147 196 1603 2116
subst 2090 2091 2086 2113 2117
subst 2089 2087 2086 2118 2116
+ 1131 8
= 2120 0
= 1132 2104
+ 54 11
= 1101 2123
all 2124
spec 26 54 236
spec 2125 96 2126
spec 2122 0 2127
subst 2121 2094 2086 2102 2128
= 2071 16
= 2030 0
+ 96 54
spec 2097 54 2098
+ 111 54
= 0 2134
= 2134 0
+ 96 1
s 2137
+ 111 1
s 2139
= 2140 147
add0 96
law 2142
refl 2138
law 2144
subst 2141 2137 96 2143 2145
addS 96 1
law 2147
subst 2136 2138 263 2146 2148
refl 2132
law 2150
subst 2135 2132 263 2149 2151
subst 2131 2132 462 2133 2152
refl 264
law 2154
subst 2130 263 462 2153 2155
subst 2072 1117 2086 2129 2156
subst 2072 2086 2087 2119 2157
subst 2081 147 8 2085 2158
subst 2072 119 20 2080 2159
mp 2024 2070 2160
intro 2161
mp 2069 236 2162
intro 2163
gen 2164
mp 150 2065 2165
intro 2166
dne 2167
mp 2027 236 2168
intro 2169
= 96 97
subst 1996 0 1 236 2008
= 0 2137
add0 20
law 2174
refl 1561
law 2176
subst 2173 1561 20 2175 2177
subst 2171 1 0 2172 2178
subst 776 28 8 236 2179
mp 40 236 2180
intro 2181
dne 2182
mp 2027 236 2183
intro 2184
mp 146 2170 2185
intro 2186
dne 2187
mp 2027 236 2188
intro 2189
gen 2190
mp 91 236 2191
intro 2192
dne 2193
intro 2194
intro 2195
gen 2196
gen 2197
mp 170 2063 2198
intro 2199
imp 182 256
all 2201
imp 160 2202
all 2203
imp 86 83
= 11 1
imp 2206 83
all 2207
imp 2208 83
imp 2205 2209
all 2210
ind 160
spec 86 0 236
mp 86 236 2213
intro 2214
dne 2215
intro 2216
gen 2217
mp 2211 2212 2218
= 28 263
imp 2220 83
all 2221
imp 2222 83
= 11 2030
imp 2224 83
all 2225
imp 2226 83
spec 137 0 236
spec 136 20 2228
= 112 8
imp 2230 83
all 2231
imp 2232 83
imp 2233 83
= 11 111
imp 2235 83
all 2236
imp 2237 83
imp 2234 2238
spec 2239 0 236
= 2031 9
imp 2241 83
all 2242
imp 2243 83
imp 2233 2244
spec 137 20 236
spec 2245 0 2246
mp 105 2247 236
subst 2039 147 8 2085 2248
mp 2027 236 2249
intro 2250
mp 2000 2240 2251
mp 273 2229 2252
subst 2227 147 8 2085 2253
mp 2223 236 2254
intro 2255
gen 2256
mp 150 2065 2257
intro 2258
dne 2259
mp 256 236 2260
intro 2261
= 11 263
imp 2263 83
all 2264
imp 2265 83
spec 86 9 236
subst 2266 1 0 2172 2267
mp 256 236 2268
intro 2269
mp 146 2262 2270
intro 2271
dne 2272
intro 2273
gen 2274
intro 2275
gen 2276
mp 2204 2219 2277
mp 161 2200 2278
intro 2279
= 147 1
imp 2281 83
= 9 147
imp 2283 83
all 2284
imp 2285 83
imp 2282 2286
imp 152 2287
all 2288
imp 1086 83
= 1 147
imp 2291 83
all 2292
imp 2293 83
imp 2290 2294
ind 152
mp 1086 236 1092
intro 2297
dne 2298
intro 2299
mp 2295 2296 2300
= 147 147
spec 2284 0 236
mp 2302 2303 1670
intro 2304
intro 2305
intro 2306
gen 2307
mp 2289 2301 2308
mp 153 2280 2309
intro 2310
nz 0
law 2312
= 284 794
+ 0 9
= 2315 2
= 9 1
imp 2316 2317
+ 0 130
= 2319 16
= 130 8
imp 2320 2321
all 2322
spec 49 147 236
spec 2323 1 2324
spec 2318 8 2325
+ 130 8
= 2327 0
= 0 1561
refl 794
law 2330
subst 2329 794 8 796 2331
subst 2328 8 794 2332 236
+ 54 16
= 0 2327
= 1492 0
+ 54 21
= 2337 196
spec 1554 0 1555
refl 2123
law 2340
subst 2338 11 16 2339 2341
+ 54 28
= 1106 2343
spec 2125 8 2126
spec 2344 0 2345
subst 2336 2123 2334 2342 2346
= 2327 16
refl 10
law 2349
subst 2348 9 240 1573 2350
subst 2328 1101 2334 2347 2351
subst 2335 10 2334 2352 2350
+ 8 196
+ 20 240
= 2355 0
+ 20 196
= 2357 2343
+ 96 11
+ 8 97
= 2359 2360
all 2361
spec 37 8 236
spec 2362 54 2363
spec 2358 0 2364
subst 2356 2123 2334 2342 2365
= 277 28
refl 284
law 2368
subst 2367 147 196 1603 2369
subst 965 2354 2334 2366 2370
subst 965 2334 10 2353 2371
subst 965 10 794 2333 2372
mp 2314 2326 2373
mp 2281 2313 2374
mp 83 236 2375
intro 2376
gen 2377
mp 141 236 2378
intro 2379
dne 2380
intro 2381
gen 2382
mp 144 2311 2383
intro 2384
= 264 130
imp 2386 83
all 2387
imp 2388 83
spec 2387 0 236
+ 263 8
= 2391 147
= 0 119
refl 28
law 2394
subst 2393 28 8 236 2395
subst 2082 8 28 2396 2084
= 2391 0
+ 54 45
s 28
s 119
= 0 2401
= 2401 0
+ 45 54
+ 8 96
+ 2405 54
= 2406 0
+ 0 299
= 2354 2123
spec 37 0 236
spec 36 54 2410
spec 2409 20 2411
+ 0 1557
+ 8 2132
= 2414 11
= 97 1970
spec 18 20 236
spec 2416 54 2417
refl 2413
law 2419
subst 2415 1557 299 2418 2420
+ 2405 0
= 2422 2360
spec 26 0 236
spec 25 20 2424
spec 2423 54 2425
subst 2407 2413 2408 2421 2426
subst 2407 2408 2399 2412 2427
s 45
= 0 2406
+ 45 1
s 2431
+ 2405 1
s 2433
= 2434 147
add0 45
law 2436
refl 2432
law 2438
subst 2435 2431 45 2437 2439
addS 45 1
law 2441
subst 2407 2432 2429 2440 2442
refl 2404
law 2444
subst 2430 2404 2429 2443 2445
= 2401 147
spec 2416 0 2417
refl 2400
law 2449
subst 2447 28 45 2448 2450
subst 2403 2429 2404 2446 2451
subst 2403 2404 2399 2428 2452
subst 2402 2400 2399 2453 2450
= 1503 0
+ 54 119
= 2456 196
refl 2343
law 2458
subst 2457 28 45 2448 2459
= 1117 2094
spec 2125 20 2126
spec 2461 0 2462
subst 2455 2343 2399 2460 2463
= 2391 16
= 0 2132
= 2132 0
= 2138 147
refl 1562
law 2469
subst 2468 1561 20 2175 2470
addS 20 1
law 2472
subst 2467 1562 130 2471 2473
refl 1557
law 2475
subst 2466 1557 130 2474 2476
subst 522 1557 299 2418 2477
refl 131
law 2479
subst 2465 130 299 2478 2480
subst 2398 1106 2399 2464 2481
subst 2398 2399 2400 2454 2482
subst 2392 28 8 2397 2483
mp 132 2390 2484
intro 2485
mp 2389 236 2486
intro 2487
gen 2488
mp 91 236 2489
intro 2490
dne 2491
intro 2492
gen 2493
gen 2494
mp 138 2385 2495
intro 2496
+ 207 96
+ 2498 0
= 2499 117
imp 2500 83
all 2501
imp 2502 83
+ 206 111
+ 2504 0
= 2505 2498
imp 2506 83
all 2507
imp 2508 83
+ 2498 11
= 2510 117
spec 2507 11 236
+ 2504 21
= 2513 1970
+ 207 8
= 0 207
+ 206 20
= 0 2517
refl 2515
law 2519
subst 2518 2515 111 236 2520
refl 111
law 2522
subst 2516 111 2515 2521 2523
+ 2517 0
= 2513 2525
= 0 1123
refl 97
law 2528
subst 2527 97 20 236 2529
subst 2073 20 97 2530 2079
= 2513 0
+ 96 207
+ 8 2533
+ 0 2534
+ 2515 97
+ 2517 1123
= 0 2537
= 2537 0
+ 8 207
+ 2540 1970
+ 20 206
+ 8 111
+ 2542 2543
= 2544 0
+ 0 2533
+ 8 2546
spec 2362 0 2363
spec 35 2533 2548
+ 207 1970
+ 8 2550
+ 206 2543
+ 20 2552
= 2553 28
= 2552 0
+ 0 2498
+ 8 2504
= 2557 11
+ 0 206
= 1884 2559
spec 18 207 236
spec 2560 96 2561
refl 2556
law 2563
subst 2558 2498 2533 2562 2564
+ 1727 11
+ 8 1834
= 2566 2567
all 2568
spec 37 207 236
spec 2569 0 2570
spec 1886 96 2571
subst 2555 2556 2546 2565 2572
refl 2551
law 2574
subst 2554 2550 2546 2573 2575
+ 2542 0
+ 20 1884
= 2577 2578
+ 119 0
= 2580 2359
all 2581
spec 26 8 236
spec 2582 207 2583
spec 2579 1970 2584
subst 2545 2551 2547 2576 2585
subst 2545 2547 2535 2549 2586
+ 2540 97
+ 2542 1123
= 2589 2577
refl 2588
law 2591
subst 2590 97 1970 2099 2592
+ 0 1123
= 2537 2594
spec 2560 8 2561
refl 2536
law 2597
subst 2595 2515 2540 2596 2598
subst 2539 2588 2541 2593 2599
subst 2539 2541 2535 2587 2600
subst 2538 2536 2535 2601 2598
+ 2533 16
+ 111 206
+ 2604 1964
= 2605 0
+ 0 2540
+ 96 2607
+ 8 2542
+ 111 2609
= 2610 0
+ 96 2540
+ 0 2612
+ 111 2542
+ 8 2614
= 2615 11
+ 111 28
+ 20 112
= 2617 2618
spec 2109 8 2110
spec 2619 207 2620
refl 2613
law 2622
subst 2616 2612 2534 2621 2623
+ 111 11
+ 8 112
= 2625 2626
spec 2109 0 2110
spec 2627 2540 2628
subst 2611 2613 2535 2624 2629
+ 207 16
+ 96 2631
+ 206 1964
+ 111 2633
= 2634 112
= 2633 0
+ 0 2515
+ 8 2517
= 2638 11
refl 2637
law 2640
subst 2639 2515 2540 2596 2641
spec 1886 8 2571
subst 2636 2637 2607 2642 2643
refl 2632
law 2645
subst 2635 2631 2607 2644 2646
+ 2604 0
+ 111 1884
= 2648 2649
+ 2515 0
= 2651 2106
all 2652
spec 26 96 236
spec 2653 207 2654
spec 2650 16 2655
subst 2606 2632 2608 2647 2656
subst 2606 2608 2535 2630 2657
+ 2533 11
+ 2604 21
= 2660 2648
refl 2659
law 2662
subst 2661 11 16 2339 2663
+ 0 21
= 2513 2665
refl 2510
law 2667
subst 2666 2498 2533 2562 2668
subst 2532 2659 2603 2664 2669
subst 2532 2603 2535 2658 2670
subst 2532 2535 2536 2602 2671
subst 2526 97 20 2531 2672
subst 2514 2515 111 2524 2673
mp 2511 2512 2674
intro 2675
mp 2509 236 2676
intro 2677
gen 2678
mp 100 236 2679
intro 2680
dne 2681
mp 2503 236 2682
intro 2683
gen 2684
mp 115 236 2685
intro 2686
dne 2687
intro 2688
intro 2689
gen 2690
gen 2691
gen 2692
gen 2693
mp 129 2497 2694
intro 2695
= 112 20
imp 2697 83
all 2698
imp 2699 83
= 2625 20
spec 1513 11 236
+ 207 21
= 2703 0
= 2703 16
= 0 111
= 0 1516
refl 1123
law 2708
subst 2707 1123 96 236 2709
refl 96
law 2711
subst 2706 96 1123 2710 2712
+ 0 2543
+ 1123 0
+ 1516 8
= 0 2716
= 2716 0
+ 2543 0
+ 20 207
+ 2720 8
= 2721 0
+ 8 1910
spec 35 111 2548
+ 20 2515
= 2725 28
spec 1783 0 1784
refl 2626
law 2728
subst 2726 112 1910 2727 2729
+ 2720 0
+ 20 1511
= 2731 2732
spec 2582 111 2583
spec 2733 0 2734
subst 2722 2626 2723 2730 2735
subst 2722 2723 2714 2724 2736
= 2716 16
spec 1783 8 1784
refl 2715
law 2740
subst 2738 1123 2543 2739 2741
subst 2718 2719 2714 2737 2742
subst 2717 2715 2714 2743 2741
+ 111 16
+ 207 1964
= 2746 0
+ 8 1516
= 2748 11
refl 2594
law 2750
subst 2749 1123 2543 2739 2751
spec 1887 0 1888
spec 2108 8 2753
subst 2747 2594 2714 2752 2754
= 2703 1511
refl 2625
law 2757
subst 2756 11 16 2339 2758
subst 2704 2745 2714 2755 2759
subst 2704 2714 2715 2744 2760
subst 2705 1123 96 2713 2761
subst 2704 97 20 2531 2762
mp 2701 2702 2763
intro 2764
mp 1515 236 2765
intro 2766
gen 2767
mp 100 236 2768
intro 2769
dne 2770
mp 2700 236 2771
intro 2772
gen 2773
mp 100 236 2774
intro 2775
dne 2776
intro 2777
intro 2778
gen 2779
gen 2780
gen 2781
mp 110 2696 2782
intro 2783
= 794 0
spec 90 1 236
= 1561 0
subst 2787 8 0 236 796
mp 2785 2786 2788
intro 2789
intro 2790
gen 2791
gen 2792
mp 95 2784 2793
intro 2794
spec 84 0 236
mp 6 2796 1945
intro 2797
gen 2798
mp 87 2795 2799
intro 2800
* 188 8
= 2802 0
* 0 21
* 8 188
= 2805 0
* 0 20
+ 2807 64
* 8 96
* 8 20
+ 2809 2810
= 2811 0
+ 70 64
+ 1742 2810
= 2814 1744
spec 66 0 236
spec 65 8 2816
refl 2813
law 2818
subst 2815 64 59 2817 2819
+ 0 2810
= 2811 2821
spec 65 20 2816
refl 2808
law 2824
subst 2822 2807 70 2823 2825
subst 2812 2813 77 2820 2826
* 8 97
+ 2809 59
= 2828 2829
spec 74 0 236
spec 73 20 2831
spec 2830 8 2832
subst 2806 2808 77 2827 2833
* 188 0
* 0 188
= 2835 2836
spec 66 21 236
spec 2837 0 2838
subst 2803 2804 77 2834 2839
gen 2840
gen 2841
gen 2842
mp 81 2801 2843
intro 2844
* 20 284
* 20 147
+ 69 2847
= 2846 2848
imp 72 2849
all 2850
* 8 2
* 8 1
+ 59 2853
= 2852 2854
ind 72
* 20 794
= 2857 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2861 2862
* 20 1
= 0 2864
mul0 8
law 2866
refl 2853
law 2868
subst 2865 2853 1 2867 2869
refl 2860
law 2871
subst 2863 1 2853 2870 2872
= 0 2861
add0 59
law 2875
subst 2874 2860 59 2876 2872
subst 2859 2860 2854 2873 2877
= 2857 70
refl 2852
law 2880
subst 2879 2 0 677 2881
subst 2858 59 2854 2878 2882
mp 2855 2856 2883
* 96 277
= 2885 0
* 20 12
s 21
* 96 2888
= 2889 0
+ 68 20
* 96 21
+ 2892 96
= 2893 0
+ 71 20
* 96 20
+ 2896 1742
+ 2897 96
= 2898 0
+ 70 20
+ 69 2900
+ 1742 96
+ 2896 2902
+ 2896 0
= 2903 2904
* 96 9
= 0 2906
mulS 20 0
law 2908
refl 2847
law 2910
subst 2907 2847 2900 2909 2911
refl 2901
law 2913
subst 2905 2900 2847 2912 2914
+ 2897 0
+ 2896 1744
= 2916 2917
* 111 96
+ 2919 8
+ 2920 0
+ 2919 11
= 2921 2922
all 2923
spec 26 69 236
spec 2924 70 2925
spec 2918 20 2926
subst 2899 2901 2848 2915 2927
= 2893 1970
refl 2891
law 2930
subst 2929 68 71 236 2931
subst 2894 2895 2848 2928 2932
mulS 20 11
law 2934
subst 2890 2891 2848 2933 2935
* 96 0
= 2885 2937
addS 8 0
law 2939
refl 2846
law 2941
subst 2938 284 12 2940 2942
subst 2886 2887 2848 2936 2943
intro 2944
gen 2945
mp 2851 2884 2946
gen 2947
gen 2948
mp 75 2845 2949
intro 2950
* 8 147
* 147 8
= 2952 2953
imp 65 2954
all 2955
* 0 1
= 2957 51
ind 65
= 2853 0
= 0 346
refl 51
law 2962
subst 2961 51 1 808 2963
mul0 0
law 2965
subst 2960 1 51 2964 2966
mp 2958 2959 2967
* 20 9
= 2969 0
+ 59 8
+ 69 20
= 2972 0
+ 64 8
* 9 20
= 0 2975
spec 62 0 236
spec 61 8 2977
refl 2953
law 2979
subst 2976 2953 2974 2978 2980
= 2972 45
refl 2971
law 2983
subst 2982 59 64 236 2984
subst 2973 2974 2953 2981 2985
mulS 8 0
law 2987
subst 2970 2971 2953 2986 2988
intro 2989
gen 2990
mp 2956 2968 2991
gen 2992
mp 67 2951 2993
intro 2994
* 9 147
+ 2952 147
= 2996 2997
imp 61 2998
all 2999
* 147 1
+ 2957 1
= 3001 3002
ind 61
* 9 1
= 3005 0
+ 2853 1
= 0 3007
add0 2957
law 3009
refl 3002
law 3011
subst 3008 3002 2957 3010 3012
= 0 2853
refl 2957
law 3015
subst 3014 2957 1 2966 3016
subst 912 2957 3002 3013 3017
mul0 147
law 3019
subst 3006 1 3002 3018 3020
mp 3003 3004 3021
* 130 9
= 3023 0
+ 58 9
* 130 8
+ 3026 130
= 3027 0
+ 60 9
+ 69 8
+ 3030 130
= 3031 0
+ 60 8
s 3033
+ 3030 20
s 3035
= 3036 0
+ 2971 0
s 3038
+ 2972 8
s 3040
= 3041 0
+ 2971 147
+ 2972 9
= 3044 2315
= 0 2969
refl 2952
law 3047
subst 3046 2952 2971 2988 3048
refl 3043
law 3050
subst 3045 2971 2952 3049 3051
= 0 3044
addS 2971 0
law 3054
subst 3053 3043 3039 3055 3051
subst 3042 3043 2997 3052 3056
= 3036 147
+ 3030 0
+ 2862 8
= 3059 3060
+ 2896 8
+ 3062 0
+ 2904 8
= 3063 3064
all 3065
spec 32 59 236
spec 3066 0 3067
spec 3061 8 3068
refl 3034
law 3070
subst 3058 3033 3038 3069 3071
subst 3037 3039 2997 3057 3072
addS 60 8
law 3074
subst 3032 3034 2997 3073 3075
= 3027 2319
refl 3025
law 3078
subst 3077 58 60 236 3079
subst 3028 3029 2997 3076 3080
mulS 9 0
law 3082
subst 3024 3025 2997 3081 3083
intro 3084
gen 3085
mp 3000 3022 3086
gen 3087
mp 63 2995 3088
intro 3089
= 229 147
imp 56 3091
all 3092
* 54 1
= 3094 1
ind 56
mul0 54
law 3097
mp 3095 3096 3098
= 349 0
s 751
s 706
= 3102 0
s 55
s 340
= 3105 147
refl 3104
law 3107
subst 3106 55 0 236 3108
= 3102 147
add0 55
law 3111
refl 3101
law 3113
subst 3110 751 55 3112 3114
subst 3103 3104 147 3109 3115
addS 55 1
law 3117
subst 3100 3101 147 3116 3118
mulS 54 0
law 3120
subst 1677 445 147 3119 3121
intro 3122
gen 3123
mp 3093 3099 3124
mp 57 3090 3125
intro 3126
= 233 1
imp 52 3128
all 3129
* 1 1
= 3131 1
ind 52
mul0 1
law 3134
mp 3132 3133 3135
= 539 0
add0 51
law 3138
subst 3137 51 1 236 3139
mulS 1 0
law 3141
subst 1583 590 1 3140 3142
intro 3143
gen 3144
mp 3130 3136 3145
mp 53 3127 3146
intro 3147
= 97 28
= 96 20
imp 3149 3150
= 112 11
imp 3152 1061
all 3153
spec 43 20 236
spec 3154 8 3155
spec 3151 0 3156
= 119 0
= 2405 0
spec 17 8 1588
subst 3159 16 11 3160 236
subst 3158 45 11 3161 2448
mp 39 3157 3162
intro 3163
gen 3164
gen 3165
gen 3166
mp 50 3148 3167
intro 3168
+ 20 147
= 3170 284
imp 3171 40
imp 41 3172
all 3173
= 794 2
imp 3175 88
ind 41
subst 2787 2 0 677 236
subst 187 794 0 3178 2332
intro 3179
mp 3176 3177 3180
= 2400 12
inj 28 11
law 3183
+ 96 9
= 3185 0
subst 3186 284 12 2940 236
= 0 3185
addS 20 0
law 3189
refl 3170
law 3191
subst 3188 3170 2400 3190 3192
subst 2403 3170 12 3187 3193
mp 3182 3184 3194
mp 39 236 3195
intro 3196
intro 3197
gen 3198
mp 3174 3181 3199
gen 3200
gen 3201
mp 44 3169 3202
intro 3203
+ 96 21
= 3205 0
+ 188 8
= 3207 0
+ 1964 0
+ 1965 0
+ 20 97
= 3210 3211
spec 2582 20 2583
spec 3212 0 3213
= 3207 16
spec 2416 8 2417
refl 22
law 3217
subst 3215 21 1964 3216 3218
subst 3208 3209 34 3214 3219
= 0 3207
+ 188 0
+ 96 28
= 3222 3223
= 2715 2625
all 3225
spec 26 20 236
spec 3226 8 3227
spec 3224 0 3228
subst 3221 22 23 3229 3218
subst 3206 22 34 3220 3230
gen 3231
gen 3232
gen 3233
mp 38 3204 3234
intro 3235
+ 20 16
+ 119 20
= 0 3238
spec 3226 0 3227
spec 2581 8 3240
refl 29
law 3242
subst 3239 29 3237 3241 3243
= 3205 97
refl 23
law 3246
subst 3245 11 16 2339 3247
subst 3206 3237 29 3244 3248
subst 3208 23 29 3249 3229
gen 3250
gen 3251
gen 3252
mp 33 3236 3253
intro 3254
+ 21 147
+ 20 284
= 3256 3257
imp 24 3258
all 3259
+ 11 1
+ 8 2
= 3261 3262
ind 24
+ 21 1
= 3265 0
= 21 28
= 0 794
refl 2
law 3269
subst 3268 2 0 677 3270
refl 11
law 3272
subst 3267 0 2 3271 3273
add0 11
law 3275
subst 3266 11 3262 3274 3276
mp 3263 3264 3277
+ 188 9
= 3279 0
s 22
s 3207
= 3282 0
s 23
s 3205
= 3285 0
+ 20 12
+ 96 2888
= 3288 97
= 0 277
subst 3290 284 12 2940 2369
refl 3287
law 3292
subst 3289 12 284 3291 3293
= 0 3288
addS 20 11
law 3296
subst 3295 3287 3284 3297 3293
subst 3286 3287 3257 3294 3298
= 3282 147
refl 3281
law 3301
subst 3300 22 23 236 3302
subst 3283 3284 3257 3299 3303
addS 21 0
law 3305
subst 3280 3281 3257 3304 3306
intro 3307
gen 3308
mp 3260 3278 3309
gen 3310
gen 3311
mp 27 3255 3312
intro 3313
+ 147 8
= 284 3315
imp 17 3316
all 3317
= 2 5
ind 17
= 0 788
refl 5
law 3322
subst 3321 5 0 1945 3323
subst 2785 0 5 3324 677
mp 3319 3320 3325
= 2888 0
s 16
+ 9 20
= 0 3329
spec 14 0 236
spec 13 8 3331
refl 3315
law 3333
subst 3330 3315 3328 3332 3334
= 2888 147
refl 12
law 3337
subst 3336 11 16 236 3338
subst 3327 3328 3315 3335 3339
subst 965 12 3315 3340 2940
intro 3341
gen 3342
mp 3318 3326 3343
gen 3344
mp 19 3314 3345
intro 3346
+ 9 147
= 3348 331
imp 13 3349
all 3350
+ 147 1
= 3352 1592
ind 13
+ 9 1
= 3355 0
subst 2283 0 2 3271 1670
add0 147
law 3358
subst 3356 147 1592 3357 3359
mp 3353 3354 3360
+ 130 9
= 3362 0
s 10
s 2327
= 3365 0
s 12
s 2888
= 3368 147
refl 3367
law 3370
subst 3369 12 284 3291 3371
= 3365 147
refl 3364
law 3374
subst 3373 10 12 236 3375
subst 3366 3367 331 3372 3376
addS 9 0
law 3378
subst 3363 3364 331 3377 3379
intro 3380
gen 3381
mp 3351 3361 3382
gen 3383
mp 15 3347 3384
intro 3385
+ 1 147
= 3387 147
imp 6 3388
all 3389
ind 6
mp 589 3391 683
+ 1 9
= 3393 0
s 5
s 788
= 3396 147
refl 3395
law 3398
subst 3397 5 0 236 3399
addS 1 0
law 3401
subst 3394 3395 147 3400 3402
intro 3403
gen 3404
mp 3390 3392 3405
mp 7 3386 3406
intro 3407
gen 677
mp 4 3408 3409"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((Nat.succ 0) + n2) = n0) → ((((Nat.succ 0) + n3) = n1) → ((((((Nat.succ 0) * (Nat.succ n2)) + (0 * (Nat.succ n3))) = n0) → ((((0 * (Nat.succ n2)) + ((Nat.succ 0) * (Nat.succ n3))) = n1) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((Nat.succ 0) + n2) = n0) → ((((Nat.succ 0) + n3) = n1) → (((((Nat.succ 0) * (Nat.succ n2)) + (0 * (Nat.succ n3))) = n0) ∧ (((0 * (Nat.succ n2)) + ((Nat.succ 0) * (Nat.succ n3))) = n1)))))))) :=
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
