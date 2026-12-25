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
v n0
= 0 1
s 0
s 1
= 3 4
imp 2 5
imp 5 2
bot
imp 7 8
imp 6 9
imp 10 8
all 11
all 12"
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
= 9 147
imp 228 88
imp 88 228
hyp
= 0 8
= 147 9
imp 232 233
all 234
= 10 130
imp 236 83
all 237
imp 238 83
= 11 130
imp 240 83
all 241
imp 242 83
= 9 0
imp 243 244
imp 166 245
spec 173 147 231
spec 246 9 247
s 130
+ 249 0
= 250 9
imp 251 83
all 252
imp 253 83
imp 254 83
s 96
s 256
+ 257 0
= 258 8
imp 259 83
all 260
imp 261 83
imp 262 83
= 11 256
imp 264 83
all 265
imp 266 83
imp 263 267
spec 184 9 231
spec 268 147 269
+ 20 9
s 271
+ 272 0
= 273 271
imp 274 83
all 275
imp 276 83
+ 8 147
spec 143 278 231
+ 8 249
+ 280 0
= 281 271
imp 282 83
all 283
imp 284 83
= 273 280
imp 286 83
all 287
imp 288 83
+ 96 130
s 290
+ 291 0
+ 20 257
= 292 293
imp 294 83
all 295
imp 296 83
+ 293 0
= 298 8
imp 299 83
all 300
imp 301 83
= 292 8
imp 303 83
all 304
imp 305 83
imp 302 306
imp 297 307
+ 111 256
s 309
+ 310 0
= 311 20
imp 312 83
all 313
imp 314 83
= 311 8
imp 316 83
all 317
imp 318 83
imp 92 319
imp 315 320
all 321
s 9
+ 0 323
s 278
spec 109 325 231
spec 322 324 326
spec 308 278 327
+ 325 1
= 329 324
spec 287 1 231
+ 272 1
= 332 0
* 54 8
s 54
+ 334 335
+ 55 336
= 0 280
= 280 0
* 1 8
+ 340 1
+ 55 341
+ 51 336
+ 342 343
+ 341 336
= 345 336
+ 54 1
= 347 54
+ 199 1
* 54 20
+ 350 335
+ 349 351
= 352 351
+ 55 349
+ 51 351
+ 354 355
+ 55 351
= 356 357
imp 353 358
imp 348 359
* 1 96
+ 361 1
* 54 96
+ 363 335
+ 362 364
= 365 8
+ 55 362
+ 51 364
+ 367 368
+ 55 8
= 369 370
imp 366 371
imp 348 372
all 373
= 347 20
* 1 111
+ 376 1
* 54 111
+ 378 335
+ 377 379
= 380 8
+ 55 377
+ 51 379
+ 382 383
= 384 217
imp 381 385
imp 375 386
all 387
all 388
* 1 207
+ 390 1
+ 391 96
= 392 8
+ 55 391
+ 51 96
+ 394 395
= 396 217
imp 393 397
imp 375 398
all 399
all 400
all 401
+ 55 111
+ 403 395
= 404 217
imp 211 405
imp 375 406
all 407
all 408
all 409
all 410
+ 54 207
= 412 20
+ 403 215
= 414 217
imp 211 415
imp 413 416
all 417
all 418
all 419
all 420
all 421
spec 226 54 231
spec 422 1 423
spec 411 341 424
spec 402 336 425
spec 389 54 426
spec 374 336 427
spec 360 0 428
spec 3 54 231
mp 348 429 430
+ 1 335
= 432 335
+ 1 54
= 434 54
+ 51 1
+ 55 335
+ 436 437
= 438 437
imp 433 439
imp 435 440
= 432 8
= 438 370
imp 442 443
imp 435 444
all 445
= 434 20
= 438 217
imp 442 448
imp 447 449
all 450
all 451
+ 1 96
= 453 8
+ 55 96
+ 436 455
= 456 217
imp 454 457
imp 447 458
all 459
all 460
all 461
+ 51 111
+ 463 455
= 464 217
imp 211 465
imp 447 466
all 467
all 468
all 469
all 470
+ 1 207
= 472 20
+ 463 215
= 474 217
imp 211 475
imp 473 476
all 477
all 478
all 479
all 480
all 481
spec 226 1 231
spec 482 54 483
spec 471 1 484
spec 462 335 485
spec 452 54 486
spec 446 335 487
spec 441 8 488
spec 6 54 231
mp 435 489 490
spec 6 335 231
mp 433 491 492
mp 346 431 493
= 323 343
= 0 342
+ 334 349
= 8 497
= 249 0
+ 497 0
= 280 500
imp 499 501
imp 498 502
= 257 0
= 293 11
imp 504 505
imp 40 506
all 507
spec 194 0 231
spec 193 323 509
spec 508 342 510
spec 503 343 511
= 0 497
= 497 0
add0 0
law 515
+ 0 341
+ 8 349
= 518 11
= 349 0
+ 1 1
add0 1
law 522
= 349 2
spec 52 8 231
refl 341
law 526
subst 524 340 1 525 527
subst 520 521 1 523 528
refl 517
law 530
subst 519 341 1 529 531
+ 0 349
= 497 533
spec 56 0 231
refl 342
law 536
subst 534 55 0 535 537
subst 514 517 2 532 538
subst 514 2 0 516 539
subst 513 342 0 540 537
mp 496 512 541
+ 54 9
+ 54 130
= 544 0
+ 340 54
+ 51 546
+ 334 54
+ 51 548
+ 547 549
+ 546 548
= 551 336
= 521 1
+ 199 54
+ 350 54
+ 554 555
= 556 351
+ 51 554
+ 51 555
+ 558 559
= 560 355
imp 557 561
imp 553 562
+ 361 54
+ 363 54
+ 564 565
= 566 8
+ 51 564
+ 51 565
+ 568 569
+ 51 8
= 570 571
imp 567 572
imp 553 573
all 574
= 521 20
+ 376 54
+ 378 54
+ 577 578
= 579 8
+ 51 577
+ 51 578
+ 581 582
= 583 217
imp 580 584
imp 576 585
all 586
all 587
+ 390 54
+ 589 96
= 590 8
+ 51 589
+ 592 395
= 593 217
imp 591 594
imp 576 595
all 596
all 597
all 598
+ 463 395
= 600 217
imp 211 601
imp 576 602
all 603
all 604
all 605
all 606
spec 482 1 483
spec 607 546 608
spec 599 548 609
spec 588 1 610
spec 575 336 611
spec 563 0 612
spec 3 1 231
mp 553 613 614
+ 54 54
= 616 335
+ 51 54
+ 55 54
+ 618 619
= 620 437
imp 617 621
imp 435 622
= 616 8
= 620 370
imp 624 625
imp 435 626
all 627
= 620 217
imp 624 629
imp 447 630
all 631
all 632
+ 54 96
= 634 8
+ 618 455
= 636 217
imp 635 637
imp 447 638
all 639
all 640
all 641
spec 471 54 484
spec 642 54 643
spec 633 54 644
spec 628 335 645
spec 623 8 646
mp 435 647 490
= 616 0
s 347
= 650 147
refl 650
law 652
subst 651 347 54 430 653
addS 54 1
law 655
subst 649 650 335 654 656
mp 617 648 657
mp 552 615 658
= 9 549
= 54 547
+ 340 554
= 54 662
= 130 0
+ 662 0
= 544 665
imp 664 666
imp 663 667
= 54 8
= 256 0
+ 54 256
= 671 11
imp 670 672
imp 669 673
all 674
+ 54 20
= 676 11
imp 187 677
imp 669 678
all 679
all 680
spec 194 54 231
spec 681 9 682
spec 675 547 683
spec 668 549 684
= 54 546
= 54 0
+ 340 0
= 54 688
imp 687 689
spec 204 0 231
spec 203 54 691
spec 690 546 692
= 54 54
= 54 200
imp 687 695
+ 361 0
= 8 697
imp 88 698
all 699
spec 204 8 231
spec 700 54 701
spec 696 54 702
refl 54
law 704
mp 694 703 705
mp 686 693 706
mp 661 685 707
+ 54 8
= 676 0
+ 334 1
+ 51 711
+ 547 712
+ 546 711
= 714 548
+ 350 1
+ 554 716
= 717 555
+ 51 716
+ 558 719
= 720 559
imp 718 721
imp 553 722
+ 363 1
+ 564 724
= 725 8
+ 51 724
+ 568 727
= 728 571
imp 726 729
imp 553 730
all 731
+ 378 1
+ 577 733
= 734 8
+ 51 733
+ 581 736
= 737 217
imp 735 738
imp 576 739
all 740
all 741
spec 599 711 609
spec 742 1 743
spec 732 548 744
spec 723 0 745
mp 553 746 614
+ 55 1
+ 618 748
= 749 619
imp 348 750
imp 435 751
= 347 8
= 749 370
imp 753 754
imp 435 755
all 756
= 749 217
imp 753 758
imp 447 759
all 760
all 761
spec 642 1 643
spec 762 54 763
spec 757 54 764
spec 752 8 765
mp 435 766 490
mp 348 767 430
mp 715 747 768
= 8 712
= 676 665
imp 187 771
imp 663 772
= 96 0
= 634 11
imp 774 775
imp 669 776
all 777
spec 681 8 682
spec 778 547 779
spec 773 712 780
mp 661 781 707
+ 340 716
= 0 783
= 783 0
+ 1 8
spec 6 8 231
+ 1 711
+ 1 716
= 789 5
= 716 0
+ 8 1
add0 8
law 793
= 716 2
spec 56 8 231
refl 711
law 797
subst 795 334 8 796 798
subst 791 792 8 794 799
refl 788
law 801
subst 790 711 8 800 802
+ 0 716
= 783 804
spec 52 0 231
refl 712
law 807
subst 805 51 1 806 808
subst 785 788 786 803 809
subst 785 786 8 787 810
subst 784 712 8 811 808
mp 770 782 812
subst 710 713 549 769 813
spec 197 8 231
subst 664 709 549 814 815
mp 660 708 816
subst 545 550 343 659 817
spec 197 9 231
subst 499 543 343 818 819
mp 495 542 820
subst 339 344 337 494 821
refl 324
law 823
subst 338 324 337 822 824
+ 51 341
+ 337 826
+ 336 341
= 828 336
+ 351 349
= 830 351
+ 51 349
+ 357 832
= 833 357
imp 831 834
imp 348 835
+ 364 362
= 837 8
+ 55 364
+ 51 362
+ 839 840
= 841 370
imp 838 842
imp 348 843
all 844
+ 379 377
= 846 8
+ 55 379
+ 51 377
+ 848 849
= 850 217
imp 847 851
imp 375 852
all 853
all 854
* 54 207
+ 856 335
+ 857 96
= 858 8
+ 55 857
+ 860 395
= 861 217
imp 859 862
imp 375 863
all 864
all 865
all 866
spec 411 336 424
spec 867 341 868
spec 855 54 869
spec 845 336 870
spec 836 0 871
mp 348 872 430
+ 335 1
= 874 335
+ 437 436
= 876 437
imp 875 877
imp 348 878
= 874 8
= 876 370
imp 880 881
imp 348 882
all 883
= 876 217
imp 880 885
imp 375 886
all 887
all 888
+ 335 96
= 890 8
+ 437 395
= 892 217
imp 891 893
imp 375 894
all 895
all 896
all 897
spec 411 335 424
spec 898 1 899
spec 889 54 900
spec 884 335 901
spec 879 8 902
mp 348 903 430
spec 3 335 231
mp 875 904 905
mp 829 873 906
= 1 826
= 325 337
+ 334 351
= 272 910
= 1 0
+ 910 0
= 332 913
imp 912 914
imp 911 915
= 291 8
+ 291 1
= 918 11
imp 912 919
imp 917 920
all 921
= 310 8
+ 310 20
= 924 11
imp 187 925
imp 923 926
all 927
all 928
spec 194 325 231
spec 929 1 930
spec 922 337 931
spec 916 826 932
= 272 0
+ 54 278
+ 54 271
= 936 0
+ 55 548
+ 547 938
+ 55 555
+ 558 940
= 941 357
imp 557 942
imp 435 943
+ 55 565
+ 568 945
= 946 370
imp 567 947
imp 435 948
all 949
+ 55 578
+ 581 951
= 952 217
imp 580 953
imp 447 954
all 955
all 956
+ 592 455
= 958 217
imp 591 959
imp 447 960
all 961
all 962
all 963
spec 471 546 484
spec 964 548 965
spec 957 54 966
spec 950 336 967
spec 944 0 968
mp 435 969 490
mp 552 970 658
= 278 938
= 271 0
= 936 665
imp 973 974
imp 663 975
= 290 0
+ 54 290
= 978 11
imp 977 979
imp 669 980
all 981
spec 681 278 682
spec 982 547 983
spec 976 938 984
mp 661 985 707
+ 55 546
+ 712 987
+ 711 546
= 989 548
+ 716 554
= 991 555
+ 55 554
+ 719 993
= 994 940
imp 992 995
imp 435 996
+ 724 564
= 998 8
+ 55 564
+ 727 1000
= 1001 370
imp 999 1002
imp 435 1003
all 1004
+ 733 577
= 1006 8
+ 55 577
+ 736 1008
= 1009 217
imp 1007 1010
imp 447 1011
all 1012
all 1013
+ 856 1
+ 1015 96
= 1016 8
+ 51 1015
+ 1018 455
= 1019 217
imp 1017 1020
imp 447 1021
all 1022
all 1023
all 1024
spec 471 711 484
spec 1025 546 1026
spec 1014 54 1027
spec 1005 548 1028
spec 997 0 1029
mp 435 1030 490
+ 748 618
= 1032 619
imp 435 1033
imp 348 1034
= 434 8
= 1032 370
imp 1036 1037
imp 348 1038
all 1039
= 1032 217
imp 1036 1041
imp 375 1042
all 1043
all 1044
+ 748 395
= 1046 217
imp 454 1047
imp 375 1048
all 1049
all 1050
all 1051
spec 411 1 424
spec 1052 54 1053
spec 1045 54 1054
spec 1040 54 1055
spec 1035 8 1056
mp 348 1057 430
mp 435 1058 490
mp 990 1031 1059
= 147 987
= 20 783
+ 783 0
= 271 1063
imp 244 1064
imp 1062 1065
= 290 11
imp 664 1067
imp 186 1068
all 1069
= 111 8
= 117 11
imp 187 1072
imp 1071 1073
all 1074
all 1075
spec 194 8 231
spec 1076 147 1077
spec 1070 712 1078
spec 1066 987 1079
mp 770 1080 812
= 709 0
+ 547 342
+ 546 341
= 1084 546
+ 554 349
= 1086 554
+ 558 354
= 1088 993
imp 1087 1089
imp 435 1090
+ 564 362
= 1092 8
+ 568 367
= 1094 370
imp 1093 1095
imp 435 1096
all 1097
+ 577 377
= 1099 8
+ 581 382
= 1101 217
imp 1100 1102
imp 447 1103
all 1104
all 1105
spec 964 341 965
spec 1106 54 1107
spec 1098 546 1108
spec 1091 0 1109
mp 435 1110 490
+ 618 436
= 1112 618
imp 348 1113
imp 553 1114
= 1112 571
imp 753 1116
imp 553 1117
all 1118
= 1112 217
imp 753 1120
imp 576 1121
all 1122
all 1123
+ 618 395
= 1125 217
imp 635 1126
imp 576 1127
all 1128
all 1129
all 1130
spec 607 54 608
spec 1131 1 1132
spec 1124 1 1133
spec 1119 54 1134
spec 1115 8 1135
mp 553 1136 614
mp 348 1137 430
mp 1085 1111 1138
= 709 665
imp 88 1140
imp 663 1141
spec 681 0 682
spec 680 547 1143
spec 1142 342 1144
mp 661 1145 707
mp 496 1146 541
subst 1082 1083 987 1139 1147
spec 197 0 231
subst 244 196 987 1148 1149
mp 1061 1081 1150
subst 973 988 938 1060 1151
mp 972 986 1152
subst 937 939 337 971 1153
spec 197 278 231
subst 934 935 337 1154 1155
mp 909 933 1156
= 1 341
= 1 688
imp 912 1159
spec 203 1 691
spec 1160 341 1161
= 1 1
= 1 200
imp 912 1164
spec 700 1 701
spec 1165 1 1166
refl 1
law 1168
mp 1163 1167 1169
mp 1158 1162 1170
mp 908 1157 1171
subst 333 827 337 907 1172
subst 333 337 324 825 1173
mp 330 331 1174
intro 1175
mp 289 328 1176
= 28 96
imp 1178 83
all 1179
imp 1180 83
= 298 119
imp 1182 83
all 1183
imp 1184 83
imp 262 1185
imp 1181 1186
= 97 111
imp 1188 83
all 1189
imp 1190 83
+ 188 0
+ 111 8
= 1192 1193
imp 1194 83
all 1195
imp 1196 83
imp 92 1197
imp 1191 1198
all 1199
spec 128 0 231
spec 127 8 1201
spec 1200 323 1202
spec 1187 147 1203
spec 94 0 231
spec 93 8 1205
mp 232 1206 231
mp 158 1204 1207
mp 254 1208 231
mp 285 1177 1209
mp 277 279 1210
intro 1211
mp 255 270 1212
mp 239 248 1213
+ 323 0
= 1215 130
imp 1216 83
all 1217
imp 1218 83
imp 1219 83
= 250 8
imp 1221 83
all 1222
imp 1223 83
imp 1224 83
imp 1225 243
spec 184 147 231
spec 1226 9 1227
+ 8 130
s 1229
+ 1230 0
= 1231 1229
imp 1232 83
all 1233
imp 1234 83
+ 0 9
spec 143 1236 231
+ 20 323
+ 1238 0
= 1239 1229
imp 1240 83
all 1241
imp 1242 83
= 1231 1238
imp 1244 83
all 1245
imp 1246 83
+ 20 256
s 1248
+ 1249 0
+ 96 249
= 1250 1251
imp 1252 83
all 1253
imp 1254 83
+ 1251 0
= 1256 8
imp 1257 83
all 1258
imp 1259 83
= 1250 8
imp 1261 83
all 1262
imp 1263 83
imp 1260 1264
imp 1255 1265
s 111
+ 96 1267
s 1268
+ 1269 0
= 1270 20
imp 1271 83
all 1272
imp 1273 83
= 1270 8
imp 1275 83
all 1276
imp 1277 83
imp 92 1278
imp 1274 1279
all 1280
s 147
+ 8 1282
s 1236
spec 109 1284 231
spec 1281 1283 1285
spec 1266 1236 1286
+ 1284 1
= 1288 1283
spec 1245 1 231
+ 1230 1
= 1291 0
= 0 1238
= 1238 0
+ 340 335
+ 55 1295
+ 712 1296
+ 711 1295
= 1298 336
+ 199 335
+ 716 1300
= 1301 351
+ 55 1300
+ 719 1303
= 1304 357
imp 1302 1305
imp 435 1306
+ 361 335
+ 724 1308
= 1309 8
+ 55 1308
+ 727 1311
= 1312 370
imp 1310 1313
imp 435 1314
all 1315
+ 376 335
+ 733 1317
= 1318 8
+ 55 1317
+ 736 1320
= 1321 217
imp 1319 1322
imp 447 1323
all 1324
all 1325
spec 1025 1295 1026
spec 1326 54 1327
spec 1316 336 1328
spec 1307 0 1329
mp 435 1330 490
+ 51 335
+ 748 1332
= 1333 437
imp 433 1334
imp 348 1335
= 1333 370
imp 442 1337
imp 348 1338
all 1339
= 1333 217
imp 442 1341
imp 375 1342
all 1343
all 1344
spec 1052 335 1053
spec 1345 54 1346
spec 1340 335 1347
spec 1336 8 1348
mp 348 1349 430
mp 433 1350 492
mp 1299 1331 1351
= 1282 1296
= 323 0
= 1238 1063
imp 1354 1355
imp 1062 1356
= 1251 11
imp 499 1358
imp 186 1359
all 1360
spec 1076 1282 1077
spec 1361 712 1362
spec 1357 1296 1363
mp 770 1364 812
+ 54 147
= 543 0
+ 547 987
+ 546 546
= 1369 1295
+ 554 554
= 1371 1300
+ 558 993
= 1373 1303
imp 1372 1374
imp 435 1375
+ 564 564
= 1377 8
+ 568 1000
= 1379 370
imp 1378 1380
imp 435 1381
all 1382
+ 577 577
= 1384 8
+ 581 1008
= 1386 217
imp 1385 1387
imp 447 1388
all 1389
all 1390
spec 964 546 965
spec 1391 54 1392
spec 1383 1295 1393
spec 1376 0 1394
mp 435 1395 490
+ 618 618
= 1397 1332
imp 617 1398
imp 553 1399
= 1397 571
imp 624 1401
imp 553 1402
all 1403
= 1397 217
imp 624 1405
imp 576 1406
all 1407
all 1408
spec 1131 54 1132
spec 1409 1 1410
spec 1404 335 1411
spec 1400 8 1412
mp 553 1413 614
mp 617 1414 657
mp 1370 1396 1415
= 543 665
imp 244 1417
imp 663 1418
= 544 11
imp 664 1420
imp 669 1421
all 1422
spec 681 147 682
spec 1423 547 1424
spec 1419 987 1425
mp 661 1426 707
mp 1061 1427 1150
subst 1367 1368 1296 1416 1428
spec 197 147 231
subst 1354 1366 1296 1429 1430
mp 1353 1365 1431
subst 1294 1297 337 1352 1432
refl 1283
law 1434
subst 1293 1283 337 1433 1435
= 1284 337
= 1230 910
= 1291 913
imp 912 1439
imp 1438 1440
= 1249 8
+ 1249 1
= 1443 11
imp 912 1444
imp 1442 1445
all 1446
= 1269 8
+ 1269 20
= 1449 11
imp 187 1450
imp 1448 1451
all 1452
all 1453
spec 194 1284 231
spec 1454 1 1455
spec 1447 337 1456
spec 1441 826 1457
= 1230 0
+ 54 1236
+ 54 1229
= 1461 0
= 1236 938
= 1229 0
= 1461 665
imp 1464 1465
imp 663 1466
= 1248 0
+ 54 1248
= 1469 11
imp 1468 1470
imp 669 1471
all 1472
spec 681 1236 682
spec 1473 547 1474
spec 1467 938 1475
mp 661 1476 707
+ 342 549
+ 341 548
= 1479 548
+ 349 555
= 1481 555
+ 354 559
= 1483 940
imp 1482 1484
imp 348 1485
+ 362 565
= 1487 8
+ 367 569
= 1489 370
imp 1488 1490
imp 348 1491
all 1492
+ 377 578
= 1494 8
+ 382 582
= 1496 217
imp 1495 1497
imp 375 1498
all 1499
all 1500
spec 402 548 425
spec 1501 54 1502
spec 1493 548 1503
spec 1486 0 1504
mp 348 1505 430
+ 436 619
= 1507 619
imp 435 1508
imp 435 1509
= 1507 370
imp 1036 1511
imp 435 1512
all 1513
= 1507 217
imp 1036 1515
imp 447 1516
all 1517
all 1518
spec 462 54 485
spec 1519 54 1520
spec 1514 54 1521
spec 1510 8 1522
mp 435 1523 490
mp 435 1524 490
mp 1480 1506 1525
= 1229 500
imp 664 1527
imp 498 1528
= 1248 11
imp 670 1530
imp 40 1531
all 1532
spec 193 9 509
spec 1533 342 1534
spec 1529 549 1535
mp 496 1536 541
mp 660 1537 816
subst 1464 1478 938 1526 1538
mp 1463 1477 1539
subst 1462 939 337 971 1540
spec 197 1236 231
subst 1459 1460 337 1541 1542
mp 1437 1458 1543
mp 908 1544 1171
subst 1292 827 337 907 1545
subst 1292 337 1283 1436 1546
mp 1289 1290 1547
intro 1548
mp 1247 1287 1549
= 1256 21
imp 1551 83
all 1552
imp 1553 83
imp 1224 1554
imp 101 1555
+ 207 0
= 1557 96
imp 1558 83
all 1559
imp 1560 83
+ 207 20
+ 1562 0
= 1563 119
imp 1564 83
all 1565
imp 1566 83
imp 92 1567
imp 1561 1568
all 1569
all 1570
spec 128 8 231
spec 1571 0 1572
spec 126 1282 1573
spec 1556 9 1574
imp 187 105
spec 94 8 231
spec 1576 0 1577
refl 0
law 1579
subst 232 0 8 231 1580
mp 88 1578 1581
mp 92 1575 1582
mp 1219 1583 231
mp 1243 1550 1584
mp 1235 1237 1585
intro 1586
mp 1220 1228 1587
mp 135 1214 1588
intro 1589
gen 1590
gen 1591
spec 235 0 1592
spec 234 8 1593
mp 88 1594 231
intro 1595
mp 230 231 1596
imp 233 232
all 1598
spec 173 0 231
spec 172 8 1600
+ 256 0
= 1602 8
imp 1603 83
all 1604
imp 1605 83
imp 1606 83
= 11 96
imp 1608 83
all 1609
imp 1610 83
imp 1607 1611
spec 184 8 231
spec 1612 0 1613
+ 130 8
s 1615
+ 1616 0
= 1617 1615
imp 1618 83
all 1619
imp 1620 83
spec 143 10 231
+ 9 130
+ 1623 0
= 1624 1615
imp 1625 83
all 1626
imp 1627 83
= 1617 1623
imp 1629 83
all 1630
imp 1631 83
+ 256 20
s 1633
+ 1634 0
+ 130 256
= 1635 1636
imp 1637 83
all 1638
imp 1639 83
+ 1636 0
= 1641 8
imp 1642 83
all 1643
imp 1644 83
= 1635 8
imp 1646 83
all 1647
imp 1648 83
imp 1645 1649
imp 1640 1650
+ 1267 96
s 1652
+ 1653 0
= 1654 20
imp 1655 83
all 1656
imp 1657 83
= 1654 8
imp 1659 83
all 1660
imp 1661 83
imp 92 1662
imp 1658 1663
all 1664
+ 147 9
s 10
spec 109 1667 231
spec 1665 1666 1668
spec 1651 10 1669
+ 1667 1
= 1671 1666
spec 1630 1 231
+ 1616 1
= 1674 0
= 0 1623
= 1623 0
+ 987 549
+ 993 559
= 1679 357
imp 557 1680
imp 348 1681
+ 1000 569
= 1683 370
imp 567 1684
imp 348 1685
all 1686
+ 1008 582
= 1688 217
imp 580 1689
imp 375 1690
all 1691
all 1692
+ 55 589
+ 1694 395
= 1695 217
imp 591 1696
imp 375 1697
all 1698
all 1699
all 1700
spec 411 546 424
spec 1701 548 1702
spec 1693 54 1703
spec 1687 336 1704
spec 1682 0 1705
mp 348 1706 430
mp 552 1707 658
+ 334 554
= 9 1709
+ 1709 0
= 1623 1711
imp 664 1712
imp 1710 1713
= 130 8
= 1636 11
imp 670 1716
imp 1715 1717
all 1718
= 256 8
= 1633 11
imp 187 1721
imp 1720 1722
all 1723
all 1724
spec 194 147 231
spec 1725 9 1726
spec 1719 987 1727
spec 1714 549 1728
mp 1061 1729 1150
mp 660 1730 816
subst 1677 1678 337 1708 1731
refl 1666
law 1733
subst 1676 1666 337 1732 1734
= 1667 337
= 1616 910
= 1674 913
imp 912 1738
imp 1737 1739
= 1634 8
+ 1634 1
= 1742 11
imp 912 1743
imp 1741 1744
all 1745
= 1653 8
+ 1653 20
= 1748 11
imp 187 1749
imp 1747 1750
all 1751
all 1752
spec 194 1667 231
spec 1753 1 1754
spec 1746 337 1755
spec 1740 826 1756
= 1616 0
+ 54 10
+ 54 1615
= 1760 0
= 10 938
= 1615 0
= 1760 665
imp 1763 1764
imp 663 1765
= 1633 0
+ 54 1633
= 1768 11
imp 1767 1769
imp 669 1770
all 1771
spec 681 10 682
spec 1772 547 1773
spec 1766 938 1774
mp 661 1775 707
+ 549 342
+ 548 341
= 1778 548
+ 555 349
= 1780 555
+ 559 354
= 1782 940
imp 1781 1783
imp 435 1784
+ 565 362
= 1786 8
+ 569 367
= 1788 370
imp 1787 1789
imp 435 1790
all 1791
+ 578 377
= 1793 8
+ 582 382
= 1795 217
imp 1794 1796
imp 447 1797
all 1798
all 1799
+ 856 54
+ 1801 96
= 1802 8
+ 51 1801
+ 1804 455
= 1805 217
imp 1803 1806
imp 447 1807
all 1808
all 1809
all 1810
spec 471 548 484
spec 1811 341 1812
spec 1800 54 1813
spec 1792 548 1814
spec 1785 0 1815
mp 435 1816 490
+ 619 436
= 1818 619
imp 348 1819
imp 348 1820
= 1818 370
imp 753 1822
imp 348 1823
all 1824
= 1818 217
imp 753 1826
imp 375 1827
all 1828
all 1829
+ 619 395
= 1831 217
imp 635 1832
imp 375 1833
all 1834
all 1835
all 1836
spec 411 54 424
spec 1837 1 1838
spec 1830 54 1839
spec 1825 54 1840
spec 1821 8 1841
mp 348 1842 430
mp 348 1843 430
mp 1779 1817 1844
+ 340 555
= 130 1846
+ 1846 0
= 1615 1848
imp 88 1849
imp 1847 1850
= 1267 8
+ 1267 20
= 1853 11
imp 187 1854
imp 1852 1855
all 1856
all 1857
spec 194 9 231
spec 1858 0 1859
spec 1724 549 1860
spec 1851 342 1861
mp 660 1862 816
mp 496 1863 541
subst 1763 1777 938 1845 1864
mp 1762 1776 1865
subst 1761 939 337 971 1866
spec 197 10 231
subst 1758 1759 337 1867 1868
mp 1736 1757 1869
mp 908 1870 1171
subst 1675 827 337 907 1871
subst 1675 337 1666 1735 1872
mp 1672 1673 1873
intro 1874
mp 1632 1670 1875
= 131 256
imp 1877 83
all 1878
imp 1879 83
+ 256 8
= 1641 1881
imp 1882 83
all 1883
imp 1884 83
imp 1606 1885
imp 1880 1886
= 1602 1267
imp 1888 83
all 1889
imp 1890 83
+ 1633 0
+ 1267 8
= 1892 1893
imp 1894 83
all 1895
imp 1896 83
imp 92 1897
imp 1891 1898
all 1899
+ 1267 0
= 1901 96
imp 1902 83
all 1903
imp 1904 83
+ 1853 0
= 1906 119
imp 1907 83
all 1908
imp 1909 83
imp 92 1910
imp 1905 1911
all 1912
all 1913
spec 128 147 231
spec 1914 9 1915
spec 1900 9 1916
spec 1887 0 1917
imp 244 166
spec 94 147 231
spec 1919 9 1920
mp 233 1921 231
mp 239 1918 1922
mp 166 1923 231
mp 1628 1876 1924
mp 1621 1622 1925
intro 1926
mp 182 1614 1927
mp 158 1601 1928
imp 178 83
spec 184 0 231
spec 183 8 1931
+ 9 20
s 1933
+ 1934 0
= 1935 1933
imp 1936 83
all 1937
imp 1938 83
+ 147 8
spec 143 1940 231
+ 130 9
+ 1942 0
= 1943 1933
imp 1944 83
all 1945
imp 1946 83
= 1935 1942
imp 1948 83
all 1949
imp 1950 83
+ 130 96
s 1952
+ 1953 0
+ 256 130
= 1954 1955
imp 1956 83
all 1957
imp 1958 83
+ 1955 0
= 1960 8
imp 1961 83
all 1962
imp 1963 83
= 1954 8
imp 1965 83
all 1966
imp 1967 83
imp 1964 1968
imp 1959 1969
+ 256 111
s 1971
+ 1972 0
= 1973 20
imp 1974 83
all 1975
imp 1976 83
= 1973 8
imp 1978 83
all 1979
imp 1980 83
imp 92 1981
imp 1977 1982
all 1983
+ 9 147
s 1940
spec 109 1986 231
spec 1984 1985 1987
spec 1970 1940 1988
+ 1986 1
= 1990 1985
spec 1949 1 231
+ 1934 1
= 1993 0
= 0 1942
= 1942 0
+ 549 987
+ 548 546
= 1998 336
+ 555 554
= 2000 351
+ 559 993
= 2002 357
imp 2001 2003
imp 435 2004
+ 565 564
= 2006 8
+ 569 1000
= 2008 370
imp 2007 2009
imp 435 2010
all 2011
+ 578 577
= 2013 8
+ 582 1008
= 2015 217
imp 2014 2016
imp 447 2017
all 2018
all 2019
spec 1811 546 1812
spec 2020 54 2021
spec 2012 336 2022
spec 2005 0 2023
mp 435 2024 490
+ 619 618
= 2026 437
imp 617 2027
imp 348 2028
= 2026 370
imp 624 2030
imp 348 2031
all 2032
= 2026 217
imp 624 2034
imp 375 2035
all 2036
all 2037
spec 1837 54 1838
spec 2038 54 2039
spec 2033 335 2040
spec 2029 8 2041
mp 348 2042 430
mp 617 2043 657
mp 1999 2025 2044
= 1942 1848
imp 244 2046
imp 1847 2047
= 1955 11
imp 664 2049
imp 1720 2050
all 2051
spec 1858 147 1859
spec 2052 549 2053
spec 2048 987 2054
mp 660 2055 816
mp 1061 2056 1150
subst 1996 1997 337 2045 2057
refl 1985
law 2059
subst 1995 1985 337 2058 2060
= 1986 337
= 1934 910
= 1993 913
imp 912 2064
imp 2063 2065
= 1953 8
+ 1953 1
= 2068 11
imp 912 2069
imp 2067 2070
all 2071
= 1972 8
+ 1972 20
= 2074 11
imp 187 2075
imp 2073 2076
all 2077
all 2078
spec 194 1986 231
spec 2079 1 2080
spec 2072 337 2081
spec 2066 826 2082
= 1934 0
+ 54 1940
+ 54 1933
= 2086 0
= 1940 938
= 1933 0
= 2086 665
imp 2089 2090
imp 663 2091
= 1952 0
+ 54 1952
= 2094 11
imp 2093 2095
imp 669 2096
all 2097
spec 681 1940 682
spec 2098 547 2099
spec 2092 938 2100
mp 661 2101 707
+ 987 712
+ 993 719
= 2104 940
imp 718 2105
imp 348 2106
+ 1000 727
= 2108 370
imp 726 2109
imp 348 2110
all 2111
+ 1008 736
= 2113 217
imp 735 2114
imp 375 2115
all 2116
all 2117
spec 1701 711 1702
spec 2118 54 2119
spec 2112 548 2120
spec 2107 0 2121
mp 348 2122 430
mp 715 2123 768
= 1933 1711
imp 187 2125
imp 1710 2126
= 1952 11
imp 774 2128
imp 1715 2129
all 2130
spec 1725 8 1726
spec 2131 987 2132
spec 2127 712 2133
mp 1061 2134 1150
mp 770 2135 812
subst 2089 2103 938 2124 2136
mp 2088 2102 2137
subst 2087 939 337 971 2138
spec 197 1940 231
subst 2084 2085 337 2139 2140
mp 2062 2083 2141
mp 908 2142 1171
subst 1994 827 337 907 2143
subst 1994 337 1985 2061 2144
mp 1991 1992 2145
intro 2146
mp 1951 1989 2147
= 1602 130
imp 2149 83
all 2150
imp 2151 83
= 1960 1615
imp 2153 83
all 2154
imp 2155 83
imp 166 2156
imp 2152 2157
= 1901 256
imp 2159 83
all 2160
imp 2161 83
= 1906 1881
imp 2163 83
all 2164
imp 2165 83
imp 92 2166
imp 2162 2167
all 2168
s 207
+ 2170 0
= 2171 96
imp 2172 83
all 2173
imp 2174 83
+ 2170 20
+ 2176 0
= 2177 119
imp 2178 83
all 2179
imp 2180 83
imp 92 2181
imp 2175 2182
all 2183
all 2184
spec 128 9 231
spec 2185 147 2186
spec 2169 147 2187
spec 2158 8 2188
imp 664 1606
spec 94 9 231
spec 2190 147 2191
= 0 9
refl 147
law 2194
subst 2193 147 9 231 2195
mp 228 2192 2196
mp 135 2189 2197
mp 178 2198 231
mp 1947 2148 2199
mp 1939 1941 2200
intro 2201
mp 1930 1932 2202
mp 92 1929 2203
intro 2204
gen 2205
gen 2206
spec 1599 0 2207
spec 1598 8 2208
mp 228 2209 231
intro 2210
mp 229 1597 2211
intro 2212
gen 2213
gen 2214
intro 2215
v n7
* 2217 8
+ 2218 207
* 206 8
+ 2220 111
+ 2219 2221
= 2222 0
* 208 0
+ 2224 210
+ 2217 206
* 2226 8
+ 207 111
+ 2227 2228
= 2229 0
+ 70 210
* 96 8
+ 2232 2228
+ 2232 0
= 2233 2234
refl 2231
law 2236
subst 2235 210 8 231 2237
+ 64 2228
= 2229 2239
refl 2225
law 2241
subst 2240 208 20 231 2242
subst 2230 2231 217 2238 2243
* 0 207
* 0 206
+ 96 111
+ 2246 2247
+ 2245 2248
= 0 2229
+ 2245 2246
+ 2251 2247
* 8 206
* 8 2217
+ 2253 2254
+ 2255 0
+ 2254 0
+ 2253 2257
= 2256 2258
* 20 2217
+ 2260 8
+ 2261 0
+ 2260 11
= 2262 2263
all 2264
spec 26 2245 231
spec 2265 2246 2266
spec 2259 2247 2267
+ 2251 210
+ 2255 2228
= 2270 2256
+ 0 207
= 1557 2272
spec 18 111 231
spec 2273 96 2274
refl 2269
law 2276
subst 2271 210 2247 2275 2277
+ 0 2228
= 2229 2279
= 2227 0
+ 207 206
* 2282 0
+ 206 2217
* 2284 8
= 2285 0
+ 214 212
+ 2220 2218
= 2288 0
+ 2245 212
+ 2253 2218
+ 2253 0
= 2291 2292
* 2217 0
* 0 2217
= 2294 2295
spec 66 206 231
spec 2296 0 2297
refl 2290
law 2299
subst 2293 212 2246 2298 2300
+ 0 2218
= 2288 2302
= 212 2246
spec 66 207 231
spec 2304 0 2305
refl 2287
law 2307
subst 2303 214 2245 2306 2308
subst 2289 2290 2251 2301 2309
* 2284 0
+ 212 2294
= 2311 2312
+ 2217 8
* 2314 0
+ 2294 59
= 2315 2316
all 2317
spec 80 207 231
spec 2318 206 2319
spec 2313 0 2320
subst 2286 2287 2251 2310 2321
= 2227 64
+ 2217 0
+ 0 2217
= 2324 2325
spec 18 206 231
spec 2326 207 2327
refl 2224
law 2329
subst 2323 208 2282 2328 2330
subst 2281 2283 2251 2322 2331
subst 2280 2224 2251 2332 2242
subst 2230 2269 2252 2278 2333
subst 2230 2252 2249 2268 2334
subst 2250 2225 2249 2335 2242
+ 2246 111
+ 2245 96
+ 2337 2338
+ 2254 207
+ 2253 111
+ 2340 2341
= 2342 0
+ 2245 2247
+ 2246 2344
+ 2254 2292
= 2346 2258
v n8
* 20 2348
+ 2349 11
+ 2349 0
+ 8 2351
= 2350 2352
all 2353
spec 37 2246 231
spec 2354 2245 2355
spec 2347 2247 2356
+ 111 2338
+ 2246 2358
+ 207 2341
+ 2254 2360
= 2361 2257
= 2360 0
+ 2245 210
+ 2253 2228
= 2365 2292
refl 2364
law 2367
subst 2366 210 2247 2275 2368
+ 207 2292
+ 2253 1557
= 2370 2371
+ 206 11
+ 206 0
+ 8 2374
= 2373 2375
all 2376
spec 37 111 231
spec 2377 2245 2378
spec 2372 96 2379
subst 2363 2364 2344 2369 2380
refl 2359
law 2382
subst 2362 2358 2344 2381 2383
+ 2340 0
+ 2254 1557
= 2385 2386
+ 2349 8
+ 2388 0
= 2389 2350
all 2390
spec 26 2246 231
spec 2391 111 2392
spec 2387 2338 2393
subst 2343 2359 2345 2384 2394
subst 2343 2345 2249 2357 2395
+ 2337 215
+ 2340 2221
= 2398 2385
+ 0 111
= 2221 2400
refl 215
law 2402
subst 2401 214 2245 2306 2403
refl 2397
law 2405
subst 2399 215 2338 2404 2406
+ 0 2221
= 2222 2408
= 2219 2272
refl 213
law 2411
subst 2410 212 2246 2298 2412
refl 216
law 2414
subst 2409 213 2337 2413 2415
subst 2223 2397 2339 2407 2416
subst 2223 2339 2249 2396 2417
subst 2223 2249 2225 2336 2418
subst 2223 2225 217 2244 2419
intro 2420
intro 2421
gen 2422
gen 2423
gen 2424
gen 2425
gen 2426
gen 2427
gen 2428
mp 227 2216 2429
intro 2430
+ 361 8
= 0 2432
= 2432 0
spec 6 0 231
= 2432 16
spec 52 20 231
refl 200
law 2438
subst 2436 199 1 2437 2439
subst 2434 5 0 2435 2440
subst 2433 200 0 2441 2439
subst 187 0 200 2442 231
intro 2443
gen 2444
gen 2445
gen 2446
mp 205 2431 2447
intro 2448
+ 0 54
spec 18 0 231
spec 17 54 2451
+ 8 54
= 0 2453
= 2453 0
s 2
s 792
= 2457 147
refl 2456
law 2459
subst 2458 2 0 516 2460
addS 0 1
law 2462
subst 2455 2456 147 2461 2463
refl 2450
law 2465
subst 2454 2450 147 2464 2466
subst 244 2450 196 2452 2467
gen 2468
mp 198 2449 2469
intro 2470
= 210 0
+ 8 20
+ 20 96
= 2474 28
refl 2473
law 2476
subst 2475 20 0 231 2477
+ 0 96
= 210 2479
refl 188
law 2481
subst 2480 96 8 231 2482
subst 2472 2473 11 2478 2483
intro 2484
intro 2485
gen 2486
gen 2487
gen 2488
gen 2489
mp 195 2471 2490
intro 2491
imp 158 83
spec 180 0 231
spec 179 8 2494
mp 2493 2495 231
mp 166 231 2496
intro 2497
dne 2498
intro 2499
gen 2500
gen 2501
mp 185 2492 2502
intro 2503
imp 232 83
spec 169 0 231
spec 168 8 2506
imp 105 83
imp 2508 1611
spec 160 8 231
spec 2509 0 2510
mp 154 2511 231
mp 158 2507 2512
mp 92 231 1582
intro 2514
mp 2505 2513 2515
intro 2516
gen 2517
gen 2518
mp 181 2504 2519
intro 2520
= 131 20
imp 2522 83
all 2523
imp 2524 83
spec 143 8 231
= 1602 20
imp 2527 83
all 2528
imp 2529 83
imp 92 1606
imp 2530 2531
= 1901 20
imp 2533 83
all 2534
imp 2535 83
= 1901 8
imp 2537 83
all 2538
imp 2539 83
imp 92 2540
imp 2536 2541
all 2542
spec 109 9 231
spec 2543 0 2544
spec 2532 8 2545
imp 187 83
imp 2547 1606
imp 105 2548
spec 169 8 231
spec 2549 0 2550
mp 92 2551 231
mp 162 2552 231
mp 166 2546 2553
mp 158 2554 231
mp 2525 2526 2555
intro 2556
dne 2557
intro 2558
intro 2559
gen 2560
gen 2561
mp 174 2521 2562
intro 2563
spec 152 0 231
mp 146 2565 231
spec 1903 0 231
= 1893 0
= 0 96
= 0 117
refl 119
law 2571
subst 2570 119 20 231 2572
refl 20
law 2574
subst 2569 20 119 2573 2575
= 1893 112
= 0 20
refl 8
law 2579
subst 2578 8 147 231 2580
+ 54 2479
+ 96 147
+ 111 9
= 0 2584
= 2584 0
+ 96 196
+ 111 709
= 2588 0
+ 54 97
+ 54 1193
= 2591 196
= 112 2400
spec 18 96 231
spec 2593 0 2594
refl 2590
law 2596
subst 2592 97 2479 2595 2597
+ 111 196
+ 54 112
= 2599 2600
+ 207 11
+ 8 1557
= 2602 2603
all 2604
spec 37 96 231
spec 2605 54 2606
spec 2601 0 2607
subst 2589 2590 2582 2598 2608
= 2584 112
refl 2583
law 2611
subst 2610 147 196 2468 2612
subst 2586 2587 2582 2609 2613
subst 2585 2583 2582 2614 2612
+ 634 0
+ 54 111
+ 2617 8
= 2618 0
+ 2617 0
= 2620 2600
+ 709 0
+ 54 11
= 2622 2623
all 2624
spec 26 54 231
spec 2625 96 2626
spec 2621 0 2627
subst 2619 2590 2582 2598 2628
= 1893 16
= 1267 0
+ 96 54
spec 2593 54 2594
+ 111 54
= 0 2634
= 2634 0
+ 96 1
s 2637
+ 111 1
s 2639
= 2640 147
add0 96
law 2642
refl 2638
law 2644
subst 2641 2637 96 2643 2645
addS 96 1
law 2647
subst 2636 2638 256 2646 2648
refl 2632
law 2650
subst 2635 2632 256 2649 2651
subst 2631 2632 634 2633 2652
refl 1602
law 2654
subst 2630 256 634 2653 2655
subst 2568 2616 2582 2629 2656
subst 2568 2582 2583 2615 2657
subst 2577 147 8 2581 2658
subst 2568 119 20 2576 2659
mp 2527 2567 2660
intro 2661
mp 1905 231 2662
intro 2663
gen 2664
mp 150 2566 2665
intro 2666
dne 2667
mp 2530 231 2668
intro 2669
= 96 97
subst 232 0 1 231 1580
= 0 2637
+ 20 1
add0 20
law 2675
refl 2674
law 2677
subst 2673 2674 20 2676 2678
subst 2671 1 0 2672 2679
subst 774 28 8 231 2680
mp 40 231 2681
intro 2682
dne 2683
mp 2530 231 2684
intro 2685
mp 146 2670 2686
intro 2687
dne 2688
mp 2530 231 2689
intro 2690
gen 2691
mp 91 231 2692
intro 2693
dne 2694
intro 2695
intro 2696
gen 2697
gen 2698
mp 170 2564 2699
intro 2700
imp 182 243
all 2702
imp 160 2703
all 2704
imp 86 83
= 11 1
imp 2707 83
all 2708
imp 2709 83
imp 2706 2710
all 2711
ind 160
spec 86 0 231
mp 86 231 2714
intro 2715
dne 2716
intro 2717
gen 2718
mp 2712 2713 2719
= 28 256
imp 2721 83
all 2722
imp 2723 83
= 11 1267
imp 2725 83
all 2726
imp 2727 83
spec 137 0 231
spec 136 20 2729
= 112 8
imp 2731 83
all 2732
imp 2733 83
imp 2734 83
= 11 111
imp 2736 83
all 2737
imp 2738 83
imp 2735 2739
spec 2740 0 231
= 1901 9
imp 2742 83
all 2743
imp 2744 83
imp 2734 2745
spec 137 20 231
spec 2746 0 2747
mp 105 2748 231
subst 2540 147 8 2581 2749
mp 2530 231 2750
intro 2751
mp 2508 2741 2752
mp 1611 2730 2753
subst 2728 147 8 2581 2754
mp 2724 231 2755
intro 2756
gen 2757
mp 150 2566 2758
intro 2759
dne 2760
mp 243 231 2761
intro 2762
spec 86 9 231
subst 267 1 0 2672 2764
mp 243 231 2765
intro 2766
mp 146 2763 2767
intro 2768
dne 2769
intro 2770
gen 2771
intro 2772
gen 2773
mp 2705 2720 2774
mp 161 2701 2775
intro 2776
= 147 1
imp 2778 83
imp 228 83
all 2780
imp 2781 83
imp 2779 2782
imp 152 2783
all 2784
imp 1163 83
= 1 147
imp 2787 83
all 2788
imp 2789 83
imp 2786 2790
ind 152
mp 1163 231 1169
intro 2793
dne 2794
intro 2795
mp 2791 2792 2796
= 147 147
spec 2780 0 231
mp 2798 2799 2195
intro 2800
intro 2801
intro 2802
gen 2803
mp 2785 2797 2804
mp 153 2777 2805
intro 2806
nz 0
law 2808
= 278 792
= 1236 2
= 9 1
imp 2811 2812
+ 0 130
= 2814 16
imp 2815 1715
all 2816
spec 49 147 231
spec 2817 1 2818
spec 2813 8 2819
= 0 2674
refl 792
law 2822
subst 2821 792 8 794 2823
subst 1763 8 792 2824 231
+ 54 16
= 0 1615
+ 676 8
= 2828 0
+ 54 21
= 2830 196
= 28 45
spec 18 8 231
spec 2832 0 2833
refl 2623
law 2835
subst 2831 11 16 2834 2836
+ 676 0
+ 54 28
= 2838 2839
spec 2625 8 2626
spec 2840 0 2841
subst 2829 2623 2826 2837 2842
= 1615 16
spec 2832 54 2833
+ 20 54
= 0 2846
= 2846 0
s 2674
= 2849 147
refl 2457
law 2851
subst 2850 792 8 794 2852
addS 8 1
law 2854
subst 2848 2457 9 2853 2855
refl 2453
law 2857
subst 2847 2453 9 2856 2858
subst 664 2453 709 2845 2859
refl 10
law 2861
subst 2844 9 709 2860 2862
subst 1763 2622 2826 2843 2863
subst 2827 10 2826 2864 2862
+ 8 196
+ 20 709
= 2867 0
+ 20 196
= 2869 2839
+ 96 11
+ 8 97
= 2871 2872
all 2873
spec 37 8 231
spec 2874 54 2875
spec 2870 0 2876
subst 2868 2623 2826 2837 2877
= 271 28
refl 278
law 2880
subst 2879 147 196 2468 2881
subst 973 2866 2826 2878 2882
subst 973 2826 10 2865 2883
subst 973 10 792 2825 2884
mp 2810 2820 2885
mp 2778 2809 2886
mp 83 231 2887
intro 2888
gen 2889
mp 141 231 2890
intro 2891
dne 2892
intro 2893
gen 2894
mp 144 2807 2895
intro 2896
spec 2150 0 231
= 1881 147
= 0 119
refl 28
law 2901
subst 2900 28 8 231 2902
subst 2578 8 28 2903 2580
= 1881 0
+ 54 45
s 28
s 119
= 0 2908
= 2908 0
+ 45 54
+ 8 96
+ 2912 54
= 2913 0
+ 0 676
= 2866 2623
spec 37 0 231
spec 36 54 2917
spec 2916 20 2918
+ 0 2846
+ 8 2632
= 2921 11
= 97 2479
spec 18 20 231
spec 2923 54 2924
refl 2920
law 2926
subst 2922 2846 676 2925 2927
+ 2912 0
= 2929 2872
spec 26 0 231
spec 25 20 2931
spec 2930 54 2932
subst 2914 2920 2915 2928 2933
subst 2914 2915 2906 2919 2934
s 45
= 0 2913
+ 45 1
s 2938
+ 2912 1
s 2940
= 2941 147
add0 45
law 2943
refl 2939
law 2945
subst 2942 2938 45 2944 2946
addS 45 1
law 2948
subst 2914 2939 2936 2947 2949
refl 2911
law 2951
subst 2937 2911 2936 2950 2952
= 2908 147
spec 2923 0 2924
refl 2907
law 2956
subst 2954 28 45 2955 2957
subst 2910 2936 2911 2953 2958
subst 2910 2911 2906 2935 2959
subst 2909 2907 2906 2960 2957
+ 634 8
= 2962 0
+ 54 119
= 2964 196
refl 2839
law 2966
subst 2965 28 45 2955 2967
= 2616 2590
spec 2625 20 2626
spec 2969 0 2970
subst 2963 2839 2906 2968 2971
= 1881 16
= 0 2632
= 2632 0
= 2638 147
refl 2849
law 2977
subst 2976 2674 20 2676 2978
addS 20 1
law 2980
subst 2975 2849 130 2979 2981
refl 2846
law 2983
subst 2974 2846 130 2982 2984
subst 670 2846 676 2925 2985
refl 131
law 2987
subst 2973 130 676 2986 2988
subst 2905 2838 2906 2972 2989
subst 2905 2906 2907 2961 2990
subst 2899 28 8 2904 2991
mp 132 2898 2992
intro 2993
mp 2152 231 2994
intro 2995
gen 2996
mp 91 231 2997
intro 2998
dne 2999
intro 3000
gen 3001
gen 3002
mp 138 2897 3003
intro 3004
+ 207 96
+ 3006 0
= 3007 117
imp 3008 83
all 3009
imp 3010 83
+ 206 111
+ 3012 0
= 3013 3006
imp 3014 83
all 3015
imp 3016 83
+ 3006 11
= 3018 117
spec 3015 11 231
+ 3012 21
= 3021 2479
+ 207 8
= 0 207
+ 206 20
= 0 3025
refl 3023
law 3027
subst 3026 3023 111 231 3028
refl 111
law 3030
subst 3024 111 3023 3029 3031
+ 3025 0
= 3021 3033
= 0 1193
refl 97
law 3036
subst 3035 97 20 231 3037
subst 2569 20 97 3038 2575
= 3021 0
+ 96 207
+ 8 3041
+ 0 3042
+ 3023 97
+ 3025 1193
= 0 3045
= 3045 0
+ 8 207
+ 3048 2479
+ 20 206
+ 8 111
+ 3050 3051
= 3052 0
+ 0 3041
+ 8 3054
spec 2874 0 2875
spec 35 3041 3056
+ 207 2479
+ 8 3058
+ 206 3051
+ 20 3060
= 3061 28
= 3060 0
+ 0 3006
+ 8 3012
= 3065 11
+ 0 206
= 2374 3067
spec 18 207 231
spec 3068 96 3069
refl 3064
law 3071
subst 3066 3006 3041 3070 3072
+ 2217 11
+ 8 2324
= 3074 3075
all 3076
spec 37 207 231
spec 3077 0 3078
spec 2376 96 3079
subst 3063 3064 3054 3073 3080
refl 3059
law 3082
subst 3062 3058 3054 3081 3083
+ 3050 0
+ 20 2374
= 3085 3086
+ 119 0
= 3088 2871
all 3089
spec 26 8 231
spec 3090 207 3091
spec 3087 2479 3092
subst 3053 3059 3055 3084 3093
subst 3053 3055 3043 3057 3094
+ 3048 97
+ 3050 1193
= 3097 3085
refl 3096
law 3099
subst 3098 97 2479 2595 3100
+ 0 1193
= 3045 3102
spec 3068 8 3069
refl 3044
law 3105
subst 3103 3023 3048 3104 3106
subst 3047 3096 3049 3101 3107
subst 3047 3049 3043 3095 3108
subst 3046 3044 3043 3109 3106
+ 3041 16
+ 111 206
+ 3112 2473
= 3113 0
+ 0 3048
+ 96 3115
+ 8 3050
+ 111 3117
= 3118 0
+ 96 3048
+ 0 3120
+ 111 3050
+ 8 3122
= 3123 11
+ 111 28
+ 20 112
= 3125 3126
spec 2605 8 2606
spec 3127 207 3128
refl 3121
law 3130
subst 3124 3120 3042 3129 3131
+ 111 11
+ 8 112
= 3133 3134
spec 2605 0 2606
spec 3135 3048 3136
subst 3119 3121 3043 3132 3137
+ 207 16
+ 96 3139
+ 206 2473
+ 111 3141
= 3142 112
= 3141 0
+ 0 3023
+ 8 3025
= 3146 11
refl 3145
law 3148
subst 3147 3023 3048 3104 3149
spec 2376 8 3079
subst 3144 3145 3115 3150 3151
refl 3140
law 3153
subst 3143 3139 3115 3152 3154
+ 3112 0
+ 111 2374
= 3156 3157
+ 3023 0
= 3159 2602
all 3160
spec 26 96 231
spec 3161 207 3162
spec 3158 16 3163
subst 3114 3140 3116 3155 3164
subst 3114 3116 3043 3138 3165
+ 3041 11
+ 3112 21
= 3168 3156
refl 3167
law 3170
subst 3169 11 16 2834 3171
+ 0 21
= 3021 3173
refl 3018
law 3175
subst 3174 3006 3041 3070 3176
subst 3040 3167 3111 3172 3177
subst 3040 3111 3043 3166 3178
subst 3040 3043 3044 3110 3179
subst 3034 97 20 3039 3180
subst 3022 3023 111 3032 3181
mp 3019 3020 3182
intro 3183
mp 3017 231 3184
intro 3185
gen 3186
mp 100 231 3187
intro 3188
dne 3189
mp 3011 231 3190
intro 3191
gen 3192
mp 115 231 3193
intro 3194
dne 3195
intro 3196
intro 3197
gen 3198
gen 3199
gen 3200
gen 3201
mp 129 3005 3202
intro 3203
= 112 20
imp 3205 83
all 3206
imp 3207 83
= 3133 20
spec 1559 11 231
+ 207 21
= 3211 0
= 3211 16
= 0 111
= 0 1562
refl 1193
law 3216
subst 3215 1193 96 231 3217
refl 96
law 3219
subst 3214 96 1193 3218 3220
+ 0 3051
+ 1193 0
+ 1562 8
= 0 3224
= 3224 0
+ 3051 0
+ 20 207
+ 3228 8
= 3229 0
+ 8 2400
spec 35 111 3056
+ 20 3023
= 3233 28
spec 2273 0 2274
refl 3134
law 3236
subst 3234 112 2400 3235 3237
+ 3228 0
+ 20 1557
= 3239 3240
spec 3090 111 3091
spec 3241 0 3242
subst 3230 3134 3231 3238 3243
subst 3230 3231 3222 3232 3244
= 3224 16
spec 2273 8 2274
refl 3223
law 3248
subst 3246 1193 3051 3247 3249
subst 3226 3227 3222 3245 3250
subst 3225 3223 3222 3251 3249
+ 111 16
+ 207 2473
= 3254 0
+ 8 1562
= 3256 11
refl 3102
law 3258
subst 3257 1193 3051 3247 3259
spec 2377 0 2378
spec 2604 8 3261
subst 3255 3102 3222 3260 3262
= 3211 1557
refl 3133
law 3265
subst 3264 11 16 2834 3266
subst 3212 3253 3222 3263 3267
subst 3212 3222 3223 3252 3268
subst 3213 1193 96 3221 3269
subst 3212 97 20 3039 3270
mp 3209 3210 3271
intro 3272
mp 1561 231 3273
intro 3274
gen 3275
mp 100 231 3276
intro 3277
dne 3278
mp 3208 231 3279
intro 3280
gen 3281
mp 100 231 3282
intro 3283
dne 3284
intro 3285
intro 3286
gen 3287
gen 3288
gen 3289
mp 110 3204 3290
intro 3291
= 792 0
spec 90 1 231
= 2674 0
subst 3295 8 0 231 794
mp 3293 3294 3296
intro 3297
intro 3298
gen 3299
gen 3300
mp 95 3292 3301
intro 3302
spec 84 0 231
mp 6 3304 2435
intro 3305
gen 3306
mp 87 3303 3307
intro 3308
* 188 8
= 3310 0
* 0 21
* 8 188
= 3313 0
* 0 20
+ 3315 64
* 8 96
* 8 20
+ 3317 3318
= 3319 0
+ 70 64
+ 2232 3318
= 3322 2234
spec 66 0 231
spec 65 8 3324
refl 3321
law 3326
subst 3323 64 59 3325 3327
+ 0 3318
= 3319 3329
spec 65 20 3324
refl 3316
law 3332
subst 3330 3315 70 3331 3333
subst 3320 3321 77 3328 3334
* 8 97
+ 3317 59
= 3336 3337
spec 74 0 231
spec 73 20 3339
spec 3338 8 3340
subst 3314 3316 77 3335 3341
* 188 0
* 0 188
= 3343 3344
spec 66 21 231
spec 3345 0 3346
subst 3311 3312 77 3342 3347
gen 3348
gen 3349
gen 3350
mp 81 3309 3351
intro 3352
* 20 278
* 20 147
+ 69 3355
= 3354 3356
imp 72 3357
all 3358
* 8 2
* 8 1
+ 59 3361
= 3360 3362
ind 72
* 20 792
= 3365 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3369 3370
* 20 1
= 0 3372
mul0 8
law 3374
refl 3361
law 3376
subst 3373 3361 1 3375 3377
refl 3368
law 3379
subst 3371 1 3361 3378 3380
= 0 3369
add0 59
law 3383
subst 3382 3368 59 3384 3380
subst 3367 3368 3362 3381 3385
= 3365 70
refl 3360
law 3388
subst 3387 2 0 516 3389
subst 3366 59 3362 3386 3390
mp 3363 3364 3391
* 96 271
= 3393 0
* 20 12
s 21
* 96 3396
= 3397 0
+ 68 20
* 96 21
+ 3400 96
= 3401 0
+ 71 20
* 96 20
+ 3404 2232
+ 3405 96
= 3406 0
+ 70 20
+ 69 3408
+ 2232 96
+ 3404 3410
+ 3404 0
= 3411 3412
* 96 9
= 0 3414
mulS 20 0
law 3416
refl 3355
law 3418
subst 3415 3355 3408 3417 3419
refl 3409
law 3421
subst 3413 3408 3355 3420 3422
+ 3405 0
+ 3404 2234
= 3424 3425
* 111 96
+ 3427 8
+ 3428 0
+ 3427 11
= 3429 3430
all 3431
spec 26 69 231
spec 3432 70 3433
spec 3426 20 3434
subst 3407 3409 3356 3423 3435
= 3401 2479
refl 3399
law 3438
subst 3437 68 71 231 3439
subst 3402 3403 3356 3436 3440
mulS 20 11
law 3442
subst 3398 3399 3356 3441 3443
* 96 0
= 3393 3445
addS 8 0
law 3447
refl 3354
law 3449
subst 3446 278 12 3448 3450
subst 3394 3395 3356 3444 3451
intro 3452
gen 3453
mp 3359 3392 3454
gen 3455
gen 3456
mp 75 3353 3457
intro 3458
* 8 147
* 147 8
= 3460 3461
imp 65 3462
all 3463
* 0 1
= 3465 51
ind 65
= 3361 0
= 0 340
refl 51
law 3470
subst 3469 51 1 806 3471
mul0 0
law 3473
subst 3468 1 51 3472 3474
mp 3466 3467 3475
* 20 9
= 3477 0
+ 59 8
+ 69 20
= 3480 0
+ 64 8
* 9 20
= 0 3483
spec 62 0 231
spec 61 8 3485
refl 3461
law 3487
subst 3484 3461 3482 3486 3488
= 3480 45
refl 3479
law 3491
subst 3490 59 64 231 3492
subst 3481 3482 3461 3489 3493
mulS 8 0
law 3495
subst 3478 3479 3461 3494 3496
intro 3497
gen 3498
mp 3464 3476 3499
gen 3500
mp 67 3459 3501
intro 3502
* 9 147
+ 3460 147
= 3504 3505
imp 61 3506
all 3507
* 147 1
+ 3465 1
= 3509 3510
ind 61
* 9 1
= 3513 0
+ 3361 1
= 0 3515
add0 3465
law 3517
refl 3510
law 3519
subst 3516 3510 3465 3518 3520
= 0 3361
refl 3465
law 3523
subst 3522 3465 1 3474 3524
subst 912 3465 3510 3521 3525
mul0 147
law 3527
subst 3514 1 3510 3526 3528
mp 3511 3512 3529
* 130 9
= 3531 0
+ 58 9
* 130 8
+ 3534 130
= 3535 0
+ 60 9
+ 69 8
+ 3538 130
= 3539 0
+ 60 8
s 3541
+ 3538 20
s 3543
= 3544 0
+ 3479 0
s 3546
+ 3480 8
s 3548
= 3549 0
+ 3479 147
+ 3480 9
= 3552 1236
= 0 3477
refl 3460
law 3555
subst 3554 3460 3479 3496 3556
refl 3551
law 3558
subst 3553 3479 3460 3557 3559
= 0 3552
addS 3479 0
law 3562
subst 3561 3551 3547 3563 3559
subst 3550 3551 3505 3560 3564
= 3544 147
+ 3538 0
+ 3370 8
= 3567 3568
+ 3404 8
+ 3570 0
+ 3412 8
= 3571 3572
all 3573
spec 32 59 231
spec 3574 0 3575
spec 3569 8 3576
refl 3542
law 3578
subst 3566 3541 3546 3577 3579
subst 3545 3547 3505 3565 3580
addS 60 8
law 3582
subst 3540 3542 3505 3581 3583
= 3535 2814
refl 3533
law 3586
subst 3585 58 60 231 3587
subst 3536 3537 3505 3584 3588
mulS 9 0
law 3590
subst 3532 3533 3505 3589 3591
intro 3592
gen 3593
mp 3508 3530 3594
gen 3595
mp 63 3503 3596
intro 3597
* 54 147
= 3599 147
imp 56 3600
all 3601
* 54 1
= 3603 1
ind 56
mul0 54
law 3606
mp 3604 3605 3607
* 54 9
= 3609 0
= 548 0
s 748
s 711
= 3613 0
s 55
s 334
= 3616 147
refl 3615
law 3618
subst 3617 55 0 231 3619
= 3613 147
add0 55
law 3622
refl 3612
law 3624
subst 3621 748 55 3623 3625
subst 3614 3615 147 3620 3626
addS 55 1
law 3628
subst 3611 3612 147 3627 3629
mulS 54 0
law 3631
subst 3610 619 147 3630 3632
intro 3633
gen 3634
mp 3602 3608 3635
mp 57 3598 3636
intro 3637
* 1 147
= 3639 1
imp 52 3640
all 3641
* 1 1
= 3643 1
ind 52
mul0 1
law 3646
mp 3644 3645 3647
* 1 9
= 3649 0
= 341 0
add0 51
law 3652
subst 3651 51 1 231 3653
mulS 1 0
law 3655
subst 3650 436 1 3654 3656
intro 3657
gen 3658
mp 3642 3648 3659
mp 53 3638 3660
intro 3661
= 97 28
= 96 20
imp 3663 3664
= 112 11
imp 3666 1071
all 3667
spec 43 20 231
spec 3668 8 3669
spec 3665 0 3670
= 119 0
= 2912 0
spec 17 8 2451
subst 3673 16 11 3674 231
subst 3672 45 11 3675 2955
mp 39 3671 3676
intro 3677
gen 3678
gen 3679
gen 3680
mp 50 3662 3681
intro 3682
+ 20 147
= 3684 278
imp 3685 40
imp 41 3686
all 3687
= 792 2
imp 3689 88
ind 41
subst 3295 2 0 516 231
subst 187 792 0 3692 2824
intro 3693
mp 3690 3691 3694
= 2907 12
inj 28 11
law 3697
+ 96 9
= 3699 0
subst 3700 278 12 3448 231
= 0 3699
addS 20 0
law 3703
refl 3684
law 3705
subst 3702 3684 2907 3704 3706
subst 2910 3684 12 3701 3707
mp 3696 3698 3708
mp 39 231 3709
intro 3710
intro 3711
gen 3712
mp 3688 3695 3713
gen 3714
gen 3715
mp 44 3683 3716
intro 3717
+ 96 21
= 3719 0
+ 188 8
= 3721 0
+ 2473 0
+ 2474 0
+ 20 97
= 3724 3725
spec 3090 20 3091
spec 3726 0 3727
= 3721 16
spec 2923 8 2924
refl 22
law 3731
subst 3729 21 2473 3730 3732
subst 3722 3723 34 3728 3733
= 0 3721
+ 96 28
= 1192 3736
= 3223 3133
all 3738
spec 26 20 231
spec 3739 8 3740
spec 3737 0 3741
subst 3735 22 23 3742 3732
subst 3720 22 34 3734 3743
gen 3744
gen 3745
gen 3746
mp 38 3718 3747
intro 3748
+ 20 16
+ 119 20
= 0 3751
spec 3739 0 3740
spec 3089 8 3753
refl 29
law 3755
subst 3752 29 3750 3754 3756
= 3719 97
refl 23
law 3759
subst 3758 11 16 2834 3760
subst 3720 3750 29 3757 3761
subst 3722 23 29 3762 3742
gen 3763
gen 3764
gen 3765
mp 33 3749 3766
intro 3767
+ 21 147
+ 20 278
= 3769 3770
imp 24 3771
all 3772
+ 11 1
+ 8 2
= 3774 3775
ind 24
+ 21 1
= 3778 0
= 21 28
= 0 792
refl 2
law 3782
subst 3781 2 0 516 3783
refl 11
law 3785
subst 3780 0 2 3784 3786
add0 11
law 3788
subst 3779 11 3775 3787 3789
mp 3776 3777 3790
+ 188 9
= 3792 0
s 22
s 3721
= 3795 0
s 23
s 3719
= 3798 0
+ 20 12
+ 96 3396
= 3801 97
= 0 271
subst 3803 278 12 3448 2881
refl 3800
law 3805
subst 3802 12 278 3804 3806
= 0 3801
addS 20 11
law 3809
subst 3808 3800 3797 3810 3806
subst 3799 3800 3770 3807 3811
= 3795 147
refl 3794
law 3814
subst 3813 22 23 231 3815
subst 3796 3797 3770 3812 3816
addS 21 0
law 3818
subst 3793 3794 3770 3817 3819
intro 3820
gen 3821
mp 3773 3791 3822
gen 3823
gen 3824
mp 27 3768 3825
intro 3826
= 278 1940
imp 17 3828
all 3829
= 2 5
ind 17
= 0 786
refl 5
law 3834
subst 3833 5 0 2435 3835
subst 3293 0 5 3836 516
mp 3831 3832 3837
= 3396 0
s 16
= 0 1933
spec 14 0 231
spec 13 8 3842
refl 1940
law 3844
subst 3841 1940 3840 3843 3845
= 3396 147
refl 12
law 3848
subst 3847 11 16 231 3849
subst 3839 3840 1940 3846 3850
subst 973 12 1940 3851 3448
intro 3852
gen 3853
mp 3830 3838 3854
gen 3855
mp 19 3827 3856
intro 3857
= 1985 325
imp 13 3859
all 3860
+ 147 1
= 3862 2456
ind 13
+ 9 1
= 3865 0
subst 228 0 2 3784 2195
add0 147
law 3868
subst 3866 147 2456 3867 3869
mp 3863 3864 3870
s 12
s 3396
= 3873 147
refl 3872
law 3875
subst 3874 12 278 3804 3876
= 1616 147
refl 1667
law 3879
subst 3878 10 12 231 3880
subst 1758 3872 325 3877 3881
addS 9 0
law 3883
subst 1996 1667 325 3882 3884
intro 3885
gen 3886
mp 3861 3871 3887
gen 3888
mp 15 3858 3889
intro 3890
+ 1 147
= 3892 147
imp 6 3893
all 3894
ind 6
mp 553 3896 523
+ 1 9
= 3898 0
s 5
s 786
= 3901 147
refl 3900
law 3903
subst 3902 5 0 231 3904
addS 1 0
law 3906
subst 3899 3900 147 3905 3907
intro 3908
gen 3909
mp 3895 3897 3910
mp 7 3891 3911
intro 3912
gen 516
mp 4 3913 3914"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = n1) → ((Nat.succ n0) = (Nat.succ n1))) → ((((Nat.succ n0) = (Nat.succ n1)) → (n0 = n1)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = n1) → ((Nat.succ n0) = (Nat.succ n1))) ∧ (((Nat.succ n0) = (Nat.succ n1)) → (n0 = n1))))) :=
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
