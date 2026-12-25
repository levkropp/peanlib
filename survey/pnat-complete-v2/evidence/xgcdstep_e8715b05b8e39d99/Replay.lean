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
  peanis_table% "v n3
s 0
v n2
* 1 2
v n1
+ 3 4
v n4
s 6
= 5 7
z
= 4 9
s 9
v n0
+ 11 12
= 13 0
bot
imp 14 15
all 16
imp 17 15
= 13 2
imp 18 19
+ 0 12
= 21 11
imp 22 15
all 23
imp 24 15
= 12 9
imp 25 26
imp 27 15
imp 20 28
imp 29 15
v n8
s 31
* 32 1
* 32 12
v n7
+ 34 35
* 36 1
+ 33 37
* 32 7
* 35 1
+ 39 40
= 38 41
v n6
* 43 1
* 43 12
v n5
s 46
+ 45 47
* 48 1
+ 44 49
* 43 7
* 47 1
+ 51 52
= 50 53
imp 54 15
imp 42 55
imp 56 15
imp 30 57
imp 10 58
imp 8 59
all 60
all 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68"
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
= 5 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 8 0
= 28 8
imp 98 92
all 99
imp 100 92
imp 97 101
all 102
all 103
v n3
+ 105 0
= 106 20
imp 107 92
all 108
imp 109 92
= 106 8
imp 111 92
all 112
imp 113 92
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 0
= 121 105
imp 122 92
all 123
imp 124 92
+ 120 20
+ 126 0
+ 105 8
= 127 128
imp 129 92
all 130
imp 131 92
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
s 20
+ 139 0
= 140 9
imp 141 92
all 142
imp 143 92
imp 101 144
all 145
all 146
= 10 8
imp 148 92
all 149
imp 150 92
imp 151 92
all 152
= 0 1
imp 154 92
s 0
= 8 156
imp 157 92
all 158
imp 159 92
imp 155 160
all 161
imp 101 92
= 11 20
imp 164 92
all 165
imp 166 92
imp 163 167
all 168
all 169
imp 97 92
= 140 8
imp 172 92
all 173
imp 174 92
imp 171 175
imp 101 176
all 177
all 178
imp 167 97
imp 101 180
all 181
all 182
= 105 8
= 20 0
+ 105 20
= 186 11
imp 185 187
imp 184 188
all 189
all 190
all 191
all 192
+ 54 0
= 156 194
all 195
* 1 20
+ 197 0
= 8 198
imp 97 199
all 200
all 201
all 202
v n6
v n5
+ 204 205
= 206 20
+ 120 105
= 208 8
* 204 0
+ 210 120
* 205 0
+ 212 105
+ 211 213
+ 73 8
= 214 215
imp 209 216
imp 207 217
all 218
all 219
all 220
all 221
all 222
all 223
all 224
= 10 20
imp 226 92
all 227
imp 228 92
imp 163 229
all 230
all 231
imp 175 92
imp 233 167
all 234
all 235
+ 0 54
= 20 237
s 105
* 239 237
s 120
= 240 241
* 204 239
s 205
+ 210 244
* 245 239
+ 243 246
* 204 241
* 244 239
+ 248 249
= 247 250
v n8
s 252
* 253 239
* 253 0
v n7
+ 255 256
* 257 239
+ 254 258
* 253 241
* 256 239
+ 260 261
= 259 262
hyp
v n9
s 265
* 266 241
* 266 8
+ 268 252
* 269 241
+ 267 270
= 271 0
* 253 240
+ 273 261
+ 8 54
* 241 275
* 266 276
* 252 241
+ 277 278
* 266 0
+ 280 278
= 279 281
refl 274
law 283
subst 282 240 241 264 284
* 0 105
* 105 252
* 0 287
* 0 252
* 105 256
+ 256 252
+ 287 291
+ 290 292
+ 105 293
+ 289 294
+ 288 295
+ 286 296
+ 0 297
+ 54 298
= 0 279
= 279 0
+ 287 252
+ 105 302
+ 289 303
+ 288 304
+ 286 305
+ 0 306
+ 54 307
+ 290 256
+ 308 309
* 8 120
* 120 265
* 8 312
* 8 265
+ 312 265
+ 120 315
+ 314 316
+ 313 317
+ 311 318
+ 8 319
+ 54 320
* 120 252
+ 322 252
+ 321 323
= 324 0
+ 307 309
+ 54 326
+ 320 323
+ 54 328
= 329 194
= 328 0
+ 306 309
+ 0 332
+ 319 323
+ 8 334
= 335 11
= 334 0
+ 305 309
+ 286 338
+ 318 323
+ 311 340
+ 311 0
= 341 342
= 340 0
+ 304 309
+ 288 345
+ 317 323
+ 313 347
+ 313 0
= 348 349
= 347 0
+ 303 309
+ 289 352
+ 316 323
+ 314 354
+ 314 0
= 355 356
= 354 0
+ 302 309
+ 105 359
+ 315 323
+ 120 361
= 362 121
= 361 0
+ 290 291
+ 287 365
+ 322 0
+ 312 367
+ 312 0
+ 322 369
= 368 370
v n10
* 205 372
+ 373 11
+ 373 0
+ 8 375
= 374 376
all 377
spec 37 287 264
spec 378 290 379
spec 371 291 380
+ 252 309
+ 287 382
+ 265 323
+ 312 384
= 385 369
= 384 0
+ 252 256
+ 290 388
+ 265 252
+ 322 390
= 391 367
+ 265 0
+ 0 265
= 393 394
spec 18 252 264
spec 395 256 396
refl 389
law 398
subst 392 388 291 397 399
+ 265 367
+ 322 393
= 401 402
+ 372 11
+ 372 0
+ 8 405
= 404 406
all 407
spec 37 252 264
spec 408 290 409
spec 403 256 410
subst 387 389 365 400 411
refl 383
law 413
subst 386 382 365 412 414
+ 315 0
+ 312 393
= 416 417
+ 373 8
+ 419 0
= 420 374
all 421
spec 26 287 264
spec 422 252 423
spec 418 309 424
subst 364 383 366 415 425
subst 364 366 293 381 426
refl 360
law 428
subst 363 359 293 427 429
+ 316 0
+ 120 416
= 431 432
+ 205 8
+ 434 0
+ 205 11
= 435 436
all 437
spec 26 105 264
spec 438 302 439
spec 433 309 440
subst 358 360 294 430 441
refl 353
law 443
subst 357 352 294 442 444
+ 317 0
+ 314 431
= 446 447
* 20 372
+ 449 8
+ 450 0
+ 449 11
= 451 452
all 453
spec 26 289 264
spec 454 303 455
spec 448 309 456
subst 351 353 295 445 457
refl 346
law 459
subst 350 345 295 458 460
+ 318 0
+ 313 446
= 462 463
* 20 373
+ 465 8
+ 466 0
+ 465 11
= 467 468
all 469
spec 26 288 264
spec 470 304 471
spec 464 309 472
subst 344 346 296 461 473
refl 339
law 475
subst 343 338 296 474 476
+ 319 0
+ 311 462
= 478 479
* 20 205
+ 481 8
+ 482 0
+ 481 11
= 483 484
all 485
spec 26 286 264
spec 486 305 487
spec 480 309 488
subst 337 339 297 477 489
refl 333
law 491
subst 336 332 297 490 492
+ 320 0
+ 8 478
= 494 495
spec 26 0 264
spec 25 306 497
spec 496 309 498
subst 331 333 298 493 499
refl 327
law 501
subst 330 326 298 500 502
+ 321 0
+ 54 494
= 504 505
+ 54 8
+ 507 0
+ 54 11
= 508 509
all 510
spec 26 54 264
spec 511 307 512
spec 506 309 513
subst 325 327 299 503 514
+ 308 261
+ 321 278
= 517 504
= 278 0
+ 54 105
* 256 520
+ 54 120
* 252 522
= 523 0
+ 256 290
+ 252 0
+ 0 252
= 526 527
spec 18 256 264
spec 528 290 529
* 256 54
* 256 105
+ 531 532
* 252 54
* 252 120
+ 534 535
= 536 0
+ 256 532
+ 252 535
= 539 526
* 252 0
= 541 289
spec 69 256 264
spec 542 105 543
refl 538
law 545
subst 540 532 290 544 546
+ 0 535
= 536 548
spec 56 256 264
refl 533
law 551
subst 549 531 256 550 552
subst 537 538 525 547 553
* 252 194
+ 534 541
= 555 556
* 265 11
* 265 8
* 265 0
+ 559 560
= 558 561
all 562
spec 77 256 264
spec 563 54 564
spec 557 105 565
subst 524 533 525 554 566
subst 524 525 309 530 567
= 278 541
= 241 0
+ 105 54
+ 0 120
= 121 572
spec 18 105 264
spec 573 54 574
+ 120 54
= 0 576
= 576 0
+ 105 1
s 579
+ 120 1
s 581
= 582 156
add0 105
law 584
refl 580
law 586
subst 583 579 105 585 587
addS 105 1
law 589
subst 578 580 239 588 590
refl 571
law 592
subst 577 571 239 591 593
subst 570 571 520 575 594
refl 261
law 596
subst 569 239 520 595 597
subst 519 521 309 568 598
refl 516
law 600
subst 518 261 309 599 601
+ 0 278
= 279 603
= 277 0
+ 54 252
+ 286 105
+ 0 607
+ 54 608
* 606 609
+ 54 265
+ 311 120
+ 8 612
+ 54 613
* 611 614
= 615 0
+ 289 302
+ 288 617
+ 609 618
+ 314 315
+ 313 620
+ 614 621
= 622 0
+ 608 618
+ 54 624
+ 613 621
+ 54 626
= 627 194
= 626 0
+ 607 618
+ 0 630
+ 612 621
+ 8 632
= 633 11
= 632 0
+ 105 618
+ 286 636
+ 120 621
+ 311 638
= 639 342
= 638 0
+ 105 617
+ 288 642
+ 120 620
+ 313 644
= 645 349
+ 120 356
+ 314 121
= 647 648
+ 205 0
+ 8 650
= 436 651
all 652
spec 37 105 264
spec 653 289 654
spec 649 302 655
refl 643
law 657
subst 646 642 304 656 658
+ 120 349
+ 313 121
= 660 661
spec 653 288 654
spec 662 617 663
subst 641 643 305 659 664
refl 637
law 666
subst 640 636 305 665 667
+ 612 0
+ 311 121
= 669 670
spec 486 105 487
spec 671 618 672
subst 635 637 306 668 673
refl 631
law 675
subst 634 630 306 674 676
+ 613 0
+ 8 669
= 678 679
spec 25 607 497
spec 680 618 681
subst 629 631 307 677 682
refl 625
law 684
subst 628 624 307 683 685
+ 614 0
+ 54 678
= 687 688
spec 511 608 512
spec 689 618 690
subst 623 625 308 686 691
* 54 609
* 252 609
+ 693 694
* 54 614
* 265 614
+ 696 697
= 698 0
+ 609 694
+ 614 697
= 701 687
= 697 0
+ 289 287
+ 288 704
+ 252 705
+ 314 312
+ 313 707
+ 265 708
= 709 0
+ 252 704
+ 288 711
+ 265 707
+ 313 713
= 714 349
= 713 0
+ 252 287
+ 289 717
+ 265 312
+ 314 719
= 720 356
spec 395 287 396
refl 718
law 723
subst 721 717 302 722 724
+ 265 356
+ 314 393
= 726 727
spec 408 289 409
spec 728 287 729
subst 716 718 617 725 730
refl 712
law 732
subst 715 711 617 731 733
+ 265 349
+ 313 393
= 735 736
spec 408 288 409
spec 737 704 738
subst 710 712 618 734 739
* 252 608
+ 534 741
* 265 54
* 265 613
+ 743 744
= 745 0
+ 252 741
+ 265 744
= 748 393
= 744 0
+ 288 287
+ 289 751
+ 314 349
+ 313 356
= 753 754
+ 449 0
+ 8 756
= 452 757
all 758
spec 37 289 264
spec 759 288 760
spec 755 287 761
* 252 607
+ 541 763
* 265 612
+ 559 765
= 766 0
+ 289 763
+ 314 765
= 769 356
= 765 0
* 252 286
* 252 105
+ 772 773
* 265 311
* 265 120
+ 775 776
= 777 0
+ 288 773
+ 313 776
= 780 349
* 0 265
= 560 782
spec 69 252 264
spec 783 105 784
refl 779
law 786
subst 781 773 287 785 787
+ 0 776
= 777 789
= 775 0
* 0 773
* 8 776
= 793 62
refl 792
law 795
subst 794 773 287 785 796
* 289 105
* 314 0
* 8 560
= 799 800
spec 89 0 264
spec 88 252 802
spec 801 105 803
* 541 105
* 559 120
* 0 120
= 806 807
spec 783 0 784
refl 805
law 810
subst 808 541 289 809 811
= 0 806
* 559 0
* 265 62
= 814 815
* 372 8
* 817 0
* 372 62
= 818 819
all 820
spec 89 252 264
spec 821 0 822
spec 816 105 823
subst 813 805 772 824 811
subst 791 805 798 812 825
subst 791 798 792 804 826
subst 791 792 288 797 827
refl 774
law 829
subst 790 772 288 828 830
subst 778 779 751 788 831
* 265 342
+ 775 560
= 833 834
* 372 11
* 372 0
+ 817 837
= 836 838
all 839
spec 77 252 264
spec 840 286 841
spec 835 105 842
subst 771 774 751 832 843
refl 768
law 845
subst 770 763 751 844 846
+ 0 765
= 766 848
refl 764
law 850
subst 849 541 289 809 851
subst 767 768 752 847 852
spec 840 0 841
spec 562 607 854
subst 750 764 752 853 855
subst 750 752 705 762 856
refl 747
law 858
subst 749 741 705 857 859
+ 0 744
= 745 861
spec 56 252 264
refl 742
law 864
subst 862 534 252 863 865
subst 746 747 706 860 866
* 265 194
+ 743 560
= 868 869
spec 840 54 841
spec 870 608 871
subst 703 742 706 867 872
subst 703 706 618 740 873
refl 700
law 875
subst 702 694 618 874 876
+ 0 697
= 698 878
= 696 0
* 54 54
* 54 608
+ 881 882
* 54 613
+ 881 884
= 885 0
+ 54 882
+ 54 884
= 888 194
= 884 0
* 54 607
+ 58 891
* 54 8
* 54 612
+ 893 894
= 895 0
+ 0 891
+ 8 894
= 898 11
= 894 0
* 54 286
* 54 105
+ 901 902
* 54 311
* 54 120
+ 904 905
= 906 0
+ 286 902
+ 311 905
= 909 342
spec 59 105 264
refl 908
law 912
subst 910 902 105 911 913
+ 0 905
= 906 915
spec 59 286 264
refl 903
law 918
subst 916 901 286 917 919
subst 907 908 607 914 920
* 54 342
+ 904 58
= 922 923
* 54 11
+ 893 58
= 925 926
all 927
spec 77 54 264
spec 928 286 929
spec 924 105 930
subst 900 903 607 921 931
refl 897
law 933
subst 899 891 607 932 934
+ 0 894
= 895 936
spec 59 0 264
refl 892
law 939
subst 937 58 0 938 940
subst 896 897 608 935 941
spec 928 0 929
spec 927 607 943
subst 890 892 608 942 944
refl 887
law 946
subst 889 882 608 945 947
+ 0 884
= 885 949
spec 59 54 264
refl 883
law 952
subst 950 881 54 951 953
subst 886 887 609 948 954
* 54 194
+ 881 58
= 956 957
spec 928 54 929
spec 958 608 959
subst 880 883 609 955 960
refl 695
law 962
subst 879 693 609 961 963
subst 699 700 619 877 964
* 611 0
+ 58 560
= 966 967
* 507 0
+ 58 62
= 969 970
all 971
spec 83 54 264
spec 972 252 973
spec 968 609 974
subst 616 695 619 965 975
subst 616 619 308 692 976
* 606 240
* 611 276
= 979 966
= 276 0
* 520 194
* 522 507
= 983 0
+ 194 607
spec 511 0 512
spec 510 607 986
* 105 194
+ 956 988
* 54 507
* 120 507
+ 990 991
= 992 0
+ 194 988
+ 507 991
= 995 508
= 991 0
+ 105 286
spec 573 286 574
* 105 54
* 105 0
+ 1000 1001
* 120 54
* 120 8
+ 1003 1004
= 1005 0
+ 105 1001
+ 120 1004
= 1008 121
* 120 0
= 1010 807
spec 69 105 264
spec 1011 0 1012
refl 1007
law 1014
subst 1009 1001 286 1013 1015
+ 0 1004
= 1005 1017
spec 56 105 264
refl 1002
law 1020
subst 1018 1000 105 1019 1021
subst 1006 1007 998 1016 1022
* 120 194
+ 1003 1010
= 1024 1025
* 205 11
* 205 8
+ 1028 212
= 1027 1029
all 1030
spec 77 105 264
spec 1031 54 1032
spec 1026 0 1033
subst 997 1002 998 1023 1034
subst 997 998 607 999 1035
refl 994
law 1037
subst 996 988 607 1036 1038
+ 0 991
= 992 1040
= 990 0
+ 881 893
= 1043 0
+ 54 58
+ 54 893
= 1046 194
refl 1045
law 1048
subst 1047 58 0 938 1049
+ 0 893
= 1043 1051
refl 957
law 1053
subst 1052 881 54 951 1054
subst 1044 1045 194 1050 1055
spec 958 0 959
subst 1042 957 194 1056 1057
refl 989
law 1059
subst 1041 956 194 1058 1060
subst 993 994 985 1039 1061
* 522 0
+ 58 1010
= 1063 1064
spec 972 105 973
spec 1065 194 1066
subst 984 989 985 1062 1067
subst 984 985 609 987 1068
* 520 237
* 522 275
= 1071 1063
spec 18 0 264
spec 17 54 1073
refl 1070
law 1075
subst 1072 237 194 1074 1076
* 0 275
= 276 1078
refl 240
law 1080
subst 1079 239 520 595 1081
subst 981 1070 982 1077 1082
subst 981 982 609 1069 1083
refl 978
law 1085
subst 980 240 609 1084 1086
* 0 276
= 277 1088
= 266 0
+ 252 54
spec 395 54 396
+ 265 54
= 0 1093
= 1093 0
+ 252 1
s 1096
+ 265 1
s 1098
= 1099 156
add0 252
law 1101
refl 1097
law 1103
subst 1100 1096 252 1102 1104
addS 252 1
law 1106
subst 1095 1097 253 1105 1107
refl 1091
law 1109
subst 1094 1091 253 1108 1110
subst 1090 1091 606 1092 1111
refl 273
law 1113
subst 1089 253 606 1112 1114
subst 605 978 610 1087 1115
subst 605 610 308 977 1116
subst 604 273 308 1117 284
subst 301 516 310 602 1118
subst 301 310 299 515 1119
subst 300 274 299 1120 284
+ 54 303
+ 289 309
+ 288 1123
+ 286 1124
+ 0 1125
+ 1122 1126
+ 54 316
+ 314 323
+ 313 1129
+ 311 1130
+ 8 1131
+ 1128 1132
= 1133 0
+ 303 1126
+ 54 1135
+ 316 1132
+ 54 1137
= 1138 194
= 1137 0
+ 289 293
+ 288 1141
+ 286 1142
+ 0 1143
+ 105 1144
+ 252 265
+ 312 1146
+ 322 1147
+ 314 1148
+ 313 1149
+ 311 1150
+ 8 1151
+ 120 1152
= 1153 0
+ 105 1143
+ 0 1155
+ 120 1151
+ 8 1157
= 1158 11
= 1157 0
+ 105 1142
+ 286 1161
+ 120 1150
+ 311 1163
= 1164 342
= 1163 0
+ 105 1141
+ 288 1167
+ 120 1149
+ 313 1169
= 1170 349
spec 649 293 655
refl 1168
law 1173
subst 1171 1167 295 1172 1174
spec 662 1141 663
subst 1166 1168 296 1175 1176
refl 1162
law 1178
subst 1165 1161 296 1177 1179
+ 120 342
= 1181 670
spec 653 286 654
spec 1182 1142 1183
subst 1160 1162 297 1180 1184
refl 1156
law 1186
subst 1159 1155 297 1185 1187
+ 120 11
+ 8 121
= 1189 1190
spec 653 0 654
spec 1191 1143 1192
subst 1154 1156 298 1188 1193
+ 302 1126
+ 105 1195
+ 315 1132
+ 120 1197
= 1198 121
= 1197 0
+ 289 365
+ 288 1201
+ 286 1202
+ 0 1203
+ 287 1204
+ 322 1146
+ 314 1206
+ 313 1207
+ 311 1208
+ 8 1209
+ 312 1210
= 1211 0
+ 287 1203
+ 0 1213
+ 312 1209
+ 8 1215
= 1216 11
= 1215 0
+ 287 1202
+ 286 1219
+ 312 1208
+ 311 1221
= 1222 342
= 1221 0
+ 287 1201
+ 288 1225
+ 312 1207
+ 313 1227
= 1228 349
= 1227 0
+ 289 366
+ 312 1206
+ 314 1232
= 1233 356
refl 1231
law 1235
subst 1234 366 293 381 1236
+ 312 356
+ 314 369
= 1238 1239
spec 378 289 379
spec 1240 365 1241
subst 1230 1231 1141 1237 1242
refl 1226
law 1244
subst 1229 1225 1141 1243 1245
+ 312 349
+ 313 369
= 1247 1248
spec 378 288 379
spec 1249 1201 1250
subst 1224 1226 1142 1246 1251
refl 1220
law 1253
subst 1223 1219 1142 1252 1254
+ 312 342
+ 311 369
= 1256 1257
spec 378 286 379
spec 1258 1202 1259
subst 1218 1220 1143 1255 1260
refl 1214
law 1262
subst 1217 1213 1143 1261 1263
+ 312 11
+ 8 369
= 1265 1266
spec 378 0 379
spec 1267 1203 1268
subst 1212 1214 1144 1264 1269
+ 252 1126
+ 287 1271
+ 265 1132
+ 312 1273
= 1274 369
= 1273 0
+ 252 1125
+ 0 1277
+ 265 1131
+ 8 1279
= 1280 11
= 1279 0
+ 252 1124
+ 286 1283
+ 265 1130
+ 311 1285
= 1286 342
= 1285 0
+ 252 1123
+ 288 1289
+ 265 1129
+ 313 1291
= 1292 349
= 1291 0
+ 289 382
+ 314 384
= 1296 356
refl 1295
law 1298
subst 1297 382 365 412 1299
spec 728 309 729
subst 1294 1295 1201 1300 1301
refl 1290
law 1303
subst 1293 1289 1201 1302 1304
spec 737 1123 738
subst 1288 1290 1202 1305 1306
refl 1284
law 1308
subst 1287 1283 1202 1307 1309
+ 265 342
+ 311 393
= 1311 1312
spec 408 286 409
spec 1313 1124 1314
subst 1282 1284 1203 1310 1315
refl 1278
law 1317
subst 1281 1277 1203 1316 1318
+ 265 11
+ 8 393
= 1320 1321
spec 408 0 409
spec 1322 1125 1323
subst 1276 1278 1204 1319 1324
refl 1272
law 1326
subst 1275 1271 1204 1325 1327
spec 418 1126 424
subst 1200 1272 1205 1328 1329
subst 1200 1205 1144 1270 1330
refl 1196
law 1332
subst 1199 1195 1144 1331 1333
spec 433 1126 440
subst 1140 1196 1145 1334 1335
subst 1140 1145 298 1194 1336
refl 1136
law 1338
subst 1139 1135 298 1337 1339
+ 1128 0
+ 54 431
= 1341 1342
spec 511 303 512
spec 1343 1126 1344
subst 1134 1136 299 1340 1345
+ 1122 258
+ 1128 270
= 1348 1341
= 270 0
+ 289 256
+ 0 1351
* 1352 520
+ 314 252
+ 8 1354
* 1355 522
= 1356 0
+ 0 286
+ 1358 1124
+ 8 311
+ 1360 0
+ 8 342
= 1361 1362
spec 25 286 497
spec 1363 1124 1364
* 0 520
* 1351 520
+ 1366 1367
* 8 522
* 1354 522
+ 1369 1370
= 1371 0
+ 1358 1367
+ 1360 1370
= 1374 1361
= 1370 0
+ 288 289
+ 1377 309
+ 313 314
+ 1379 0
= 1380 754
spec 470 289 471
spec 1381 309 1382
* 289 520
+ 1384 521
* 314 522
+ 1386 523
= 1387 0
+ 1377 521
+ 1379 523
= 1390 1380
refl 1389
law 1392
subst 1391 521 309 568 1393
+ 0 523
= 1387 1395
= 1386 0
+ 289 288
+ 0 314
= 356 1399
spec 18 289 264
spec 1400 288 1401
* 289 54
+ 1403 798
* 314 54
* 314 120
+ 1405 1406
= 1407 0
+ 289 798
+ 314 1406
= 1410 356
= 1406 0
subst 1412 792 288 797 804
refl 1409
law 1414
subst 1411 798 288 1413 1415
+ 0 1406
= 1407 1417
spec 56 289 264
refl 1404
law 1420
subst 1418 1403 289 1419 1421
subst 1408 1409 1398 1416 1422
* 314 194
+ 1405 799
= 1424 1425
* 449 11
* 449 8
* 449 0
+ 1428 1429
= 1427 1430
all 1431
spec 77 289 264
spec 1432 54 1433
spec 1426 105 1434
subst 1397 1404 1398 1423 1435
subst 1397 1398 1377 1402 1436
refl 1385
law 1438
subst 1396 1384 1377 1437 1439
subst 1388 1389 1378 1394 1440
* 1354 0
+ 799 541
= 1442 1443
* 450 0
+ 1429 62
= 1445 1446
all 1447
spec 83 289 264
spec 1448 256 1449
spec 1444 520 1450
subst 1376 1385 1378 1441 1451
subst 1376 1378 1124 1383 1452
refl 1373
law 1454
subst 1375 1367 1124 1453 1455
+ 0 1370
= 1371 1457
= 1369 0
+ 55 286
* 8 54
+ 1461 311
+ 0 311
= 1462 1463
spec 56 0 264
refl 1460
law 1466
subst 1464 55 0 1465 1467
* 8 194
+ 1461 62
= 1469 1470
spec 77 0 264
spec 76 54 1472
spec 1471 105 1473
subst 1459 1460 1358 1468 1474
refl 1368
law 1476
subst 1458 1366 1358 1475 1477
subst 1372 1373 1359 1456 1478
* 1355 0
+ 62 1442
= 1480 1481
spec 83 0 264
spec 82 1351 1483
spec 1482 520 1484
subst 1357 1368 1359 1479 1485
subst 1357 1359 1126 1365 1486
* 1352 239
* 1355 241
= 1489 1480
refl 1488
law 1491
subst 1490 239 520 595 1492
* 0 241
= 270 1494
= 269 0
+ 0 289
+ 1497 256
+ 8 314
+ 1499 0
+ 8 356
= 1500 1501
spec 25 289 497
spec 1502 256 1503
= 269 527
= 268 0
* 606 0
* 611 8
= 1508 0
+ 58 541
+ 893 559
= 1511 0
+ 0 541
+ 8 559
= 1514 11
refl 1513
law 1516
subst 1515 541 289 809 1517
+ 0 559
= 1511 1519
refl 1510
law 1521
subst 1520 58 0 938 1522
subst 1512 1513 1497 1518 1523
spec 968 0 974
subst 1509 1510 1497 1524 1525
= 268 67
refl 255
law 1528
subst 1527 253 606 1112 1529
subst 1506 1507 1497 1526 1530
refl 257
law 1532
subst 1505 255 1497 1531 1533
subst 1496 1498 1352 1504 1534
refl 258
law 1536
subst 1495 257 1352 1535 1537
subst 1350 1488 1353 1493 1538
subst 1350 1353 1126 1487 1539
refl 1347
law 1541
subst 1349 258 1126 1540 1542
+ 0 270
= 271 1544
= 267 0
* 606 520
* 611 522
= 1548 0
+ 520 302
+ 522 0
+ 54 121
= 1551 1552
spec 511 105 512
spec 1553 302 1554
* 54 520
* 252 520
+ 1556 1557
* 54 522
* 265 522
+ 1559 1560
= 1561 0
+ 520 1557
+ 522 1560
= 1564 1551
= 1560 0
+ 534 773
+ 743 776
= 1568 0
+ 252 773
+ 265 776
= 1571 393
refl 1570
law 1573
subst 1572 773 287 785 1574
= 1568 789
refl 1567
law 1577
subst 1576 534 252 863 1578
subst 1569 1570 717 1575 1579
spec 870 105 871
subst 1566 1567 717 1580 1581
subst 1566 717 302 722 1582
refl 1563
law 1584
subst 1565 1557 302 1583 1585
+ 0 1560
= 1561 1587
= 1559 0
+ 881 902
+ 881 905
= 1591 0
+ 54 902
+ 54 905
= 1594 194
refl 1593
law 1596
subst 1595 902 105 911 1597
= 1591 915
refl 1590
law 1600
subst 1599 881 54 951 1601
subst 1592 1593 520 1598 1602
spec 958 105 959
subst 1589 1590 520 1603 1604
refl 1558
law 1606
subst 1588 1556 520 1605 1607
subst 1562 1563 1550 1586 1608
spec 968 520 974
subst 1549 1558 1550 1609 1610
subst 1549 1550 1122 1555 1611
* 606 239
* 611 241
= 1614 966
refl 1613
law 1616
subst 1615 239 520 595 1617
= 267 1494
refl 254
law 1620
subst 1619 253 606 1112 1621
subst 1546 1613 1547 1618 1622
subst 1546 1547 1122 1612 1623
refl 259
law 1625
subst 1545 254 1122 1624 1626
subst 272 1347 1127 1543 1627
subst 272 1127 299 1346 1628
subst 272 299 274 1121 1629
subst 272 274 262 285 1630
mp 263 264 1631
* 256 241
* 256 8
s 204
+ 1634 1635
* 1636 241
+ 1633 1637
= 1638 0
* 204 240
+ 1640 249
* 256 276
* 1635 241
+ 1642 1643
* 256 0
+ 1645 1643
= 1644 1646
refl 1641
law 1648
subst 1647 240 241 264 1649
* 105 204
* 0 1651
* 0 204
* 105 205
+ 205 204
+ 1651 1655
+ 1654 1656
+ 105 1657
+ 1653 1658
+ 1652 1659
+ 54 1660
= 0 1644
= 1644 0
+ 1651 204
+ 1653 1664
+ 1652 1665
+ 1654 205
+ 105 1667
+ 54 1668
+ 1666 1669
* 120 256
* 8 1671
* 8 256
+ 1671 256
+ 1673 1674
+ 1672 1675
* 120 204
+ 1677 204
+ 120 1678
+ 54 1679
+ 1676 1680
= 1681 0
+ 54 1659
+ 1652 1683
+ 1672 194
+ 1672 0
+ 54 1686
= 1685 1687
* 205 252
* 20 1689
+ 1690 11
+ 1690 0
+ 8 1692
= 1691 1693
all 1694
spec 37 1652 264
spec 1695 54 1696
spec 1688 1659 1697
+ 1665 1669
+ 1652 1699
+ 1675 1680
+ 1672 1701
= 1702 1686
= 1701 0
+ 54 1658
+ 1653 1705
+ 1673 194
+ 1673 0
+ 54 1708
= 1707 1709
* 20 252
+ 1711 11
+ 1711 0
+ 8 1713
= 1712 1714
all 1715
spec 37 1653 264
spec 1716 54 1717
spec 1710 1658 1718
+ 1664 1669
+ 1653 1720
+ 1674 1680
+ 1673 1722
= 1723 1708
= 1722 0
+ 1654 1655
+ 105 1726
+ 54 1727
+ 1651 1728
+ 204 256
+ 1677 1730
+ 120 1731
+ 54 1732
+ 1671 1733
= 1734 0
+ 1651 1727
+ 54 1736
+ 1671 1732
+ 54 1738
= 1739 194
= 1738 0
+ 1651 1726
+ 105 1742
+ 1671 1731
+ 120 1744
= 1745 121
+ 1677 0
+ 1671 1747
+ 1671 0
+ 1677 1749
= 1748 1750
+ 1689 11
+ 1689 0
+ 8 1753
= 1752 1754
all 1755
spec 37 1651 264
spec 1756 1654 1757
spec 1751 1655 1758
refl 1743
law 1760
subst 1746 1742 1657 1759 1761
+ 1671 121
+ 120 1749
= 1763 1764
spec 1756 105 1757
spec 1765 1726 1766
subst 1741 1743 1658 1762 1767
refl 1737
law 1769
subst 1740 1736 1658 1768 1770
+ 1671 194
+ 54 1749
= 1772 1773
spec 1756 54 1757
spec 1774 1727 1775
subst 1735 1737 1705 1771 1776
+ 204 1669
+ 1651 1778
+ 256 1680
+ 1671 1780
= 1781 1749
= 1780 0
+ 204 1668
+ 54 1784
+ 256 1679
+ 54 1786
= 1787 194
= 1786 0
+ 204 1667
+ 105 1790
+ 256 1678
+ 120 1792
= 1793 121
= 1792 0
+ 1654 206
+ 256 204
+ 1677 1797
= 1798 1747
+ 256 0
+ 0 256
= 1800 1801
spec 18 204 264
spec 1802 205 1803
refl 1796
law 1805
subst 1799 206 1655 1804 1806
+ 256 1747
+ 1677 1800
= 1808 1809
+ 252 11
+ 8 526
= 1811 1812
all 1813
spec 37 204 264
spec 1814 1654 1815
spec 1810 205 1816
subst 1795 1796 1726 1807 1817
refl 1791
law 1819
subst 1794 1790 1726 1818 1820
+ 256 121
+ 120 1800
= 1822 1823
spec 1814 105 1815
spec 1824 1667 1825
subst 1789 1791 1727 1821 1826
refl 1785
law 1828
subst 1788 1784 1727 1827 1829
+ 256 194
+ 54 1800
= 1831 1832
spec 1814 54 1815
spec 1833 1668 1834
subst 1783 1785 1728 1830 1835
refl 1779
law 1837
subst 1782 1778 1728 1836 1838
+ 1674 0
+ 1671 1800
= 1840 1841
+ 1689 8
+ 1843 0
= 1844 1752
all 1845
spec 26 1651 264
spec 1846 204 1847
spec 1842 1669 1848
subst 1725 1779 1729 1839 1849
subst 1725 1729 1705 1777 1850
refl 1721
law 1852
subst 1724 1720 1705 1851 1853
+ 1675 0
+ 1673 1840
= 1855 1856
+ 1711 8
+ 1858 0
= 1859 1712
all 1860
spec 26 1653 264
spec 1861 1664 1862
spec 1857 1669 1863
subst 1704 1721 1706 1854 1864
subst 1704 1706 1683 1719 1865
refl 1700
law 1867
subst 1703 1699 1683 1866 1868
+ 1676 0
+ 1672 1855
= 1870 1871
+ 1690 8
+ 1873 0
= 1874 1691
all 1875
spec 26 1652 264
spec 1876 1665 1877
spec 1872 1669 1878
subst 1682 1700 1684 1869 1879
subst 1682 1684 1661 1698 1880
+ 1666 249
+ 1676 1643
= 1883 1870
= 1643 0
+ 54 205
* 1886 520
+ 54 204
* 1888 522
= 1889 0
+ 520 1667
spec 1553 1667 1554
* 205 520
+ 1556 1893
* 204 522
+ 1559 1895
= 1896 0
+ 520 1893
+ 522 1895
= 1899 1551
= 1895 0
+ 205 1654
+ 204 0
+ 0 204
= 1903 1904
spec 18 205 264
spec 1905 1654 1906
* 205 54
* 205 105
+ 1908 1909
* 204 54
* 204 120
+ 1911 1912
= 1913 0
+ 205 1909
+ 204 1912
= 1916 1903
= 210 1653
spec 69 205 264
spec 1918 105 1919
refl 1915
law 1921
subst 1917 1909 1654 1920 1922
+ 0 1912
= 1913 1924
spec 56 205 264
refl 1910
law 1927
subst 1925 1908 205 1926 1928
subst 1914 1915 1902 1923 1929
* 204 194
+ 1911 210
= 1931 1932
* 256 11
+ 1634 1645
= 1934 1935
all 1936
spec 77 205 264
spec 1937 54 1938
spec 1933 105 1939
subst 1901 1910 1902 1930 1940
subst 1901 1902 1667 1907 1941
refl 1898
law 1943
subst 1900 1893 1667 1942 1944
+ 0 1895
= 1896 1946
refl 1894
law 1948
subst 1947 1556 520 1605 1949
subst 1897 1898 1891 1945 1950
* 1888 0
+ 58 210
= 1952 1953
spec 972 205 973
spec 1954 520 1955
subst 1890 1894 1891 1951 1956
subst 1890 1891 1669 1892 1957
* 1886 239
* 1888 241
= 1960 1952
refl 1959
law 1962
subst 1961 239 520 595 1963
= 1643 1494
= 1635 0
+ 205 54
spec 1905 54 1906
+ 204 54
= 0 1969
= 1969 0
+ 205 1
s 1972
+ 204 1
s 1974
= 1975 156
add0 205
law 1977
refl 1973
law 1979
subst 1976 1972 205 1978 1980
addS 205 1
law 1982
subst 1971 1973 244 1981 1983
refl 1967
law 1985
subst 1970 1967 244 1984 1986
subst 1966 1967 1886 1968 1987
refl 249
law 1989
subst 1965 244 1886 1988 1990
subst 1885 1959 1887 1964 1991
subst 1885 1887 1669 1958 1992
refl 1882
law 1994
subst 1884 249 1669 1993 1995
+ 0 1643
= 1644 1997
= 1642 0
* 204 609
* 256 614
= 2001 0
+ 1653 1651
+ 1652 2003
+ 204 2004
+ 1673 1671
+ 1672 2006
+ 256 2007
= 2008 0
+ 204 2003
+ 1652 2010
+ 256 2006
+ 1672 2012
= 2013 1686
= 2012 0
+ 204 1651
+ 1653 2016
+ 256 1671
+ 1673 2018
= 2019 1708
spec 1802 1651 1803
refl 2017
law 2022
subst 2020 2016 1664 2021 2023
+ 256 1708
+ 1673 1800
= 2025 2026
spec 1814 1653 1815
spec 2027 1651 2028
subst 2015 2017 1665 2024 2029
refl 2011
law 2031
subst 2014 2010 1665 2030 2032
+ 256 1686
+ 1672 1800
= 2034 2035
spec 1814 1652 1815
spec 2036 2003 2037
subst 2009 2011 1666 2033 2038
* 204 608
+ 1911 2040
* 256 613
+ 531 2042
= 2043 0
+ 204 2040
+ 256 2042
= 2046 1800
= 2042 0
+ 1652 1651
+ 1653 2049
+ 1673 1686
+ 1672 1708
= 2051 2052
spec 1716 1652 1717
spec 2053 1651 2054
* 204 607
+ 210 2056
* 256 612
+ 1634 2058
= 2059 0
+ 1653 2056
+ 1673 2058
= 2062 1708
= 2058 0
* 204 286
* 204 105
+ 2065 2066
* 256 311
* 256 120
+ 2068 2069
= 2070 0
+ 1652 2066
+ 1672 2069
= 2073 1686
* 0 256
= 1645 2075
spec 69 204 264
spec 2076 105 2077
refl 2072
law 2079
subst 2074 2066 1651 2078 2080
+ 0 2069
= 2070 2082
= 2068 0
* 0 2066
* 8 2069
= 2086 62
refl 2085
law 2088
subst 2087 2066 1651 2078 2089
* 1653 105
* 1673 0
* 8 1645
= 2092 2093
spec 88 204 802
spec 2094 105 2095
* 210 105
* 1634 120
= 2098 807
spec 2076 0 2077
refl 2097
law 2101
subst 2099 210 1653 2100 2102
= 0 2098
* 1634 0
* 256 62
= 2105 2106
* 252 8
* 2108 0
* 252 62
= 2109 2110
all 2111
spec 89 204 264
spec 2112 0 2113
spec 2107 105 2114
subst 2104 2097 2065 2115 2102
subst 2084 2097 2091 2103 2116
subst 2084 2091 2085 2096 2117
subst 2084 2085 1652 2090 2118
refl 2067
law 2120
subst 2083 2065 1652 2119 2121
subst 2071 2072 2049 2081 2122
* 256 342
+ 2068 1645
= 2124 2125
* 252 11
+ 2108 541
= 2127 2128
all 2129
spec 77 204 264
spec 2130 286 2131
spec 2126 105 2132
subst 2064 2067 2049 2123 2133
refl 2061
law 2135
subst 2063 2056 2049 2134 2136
+ 0 2058
= 2059 2138
refl 2057
law 2140
subst 2139 210 1653 2100 2141
subst 2060 2061 2050 2137 2142
spec 2130 0 2131
spec 1936 607 2144
subst 2048 2057 2050 2143 2145
subst 2048 2050 2004 2055 2146
refl 2045
law 2148
subst 2047 2040 2004 2147 2149
+ 0 2042
= 2043 2151
spec 56 204 264
refl 2041
law 2154
subst 2152 1911 204 2153 2155
subst 2044 2045 2005 2150 2156
* 256 194
+ 531 1645
= 2158 2159
spec 2130 54 2131
spec 2160 608 2161
subst 2002 2041 2005 2157 2162
subst 2002 2005 1666 2039 2163
= 1642 1645
refl 1640
law 2166
subst 2165 240 609 1084 2167
subst 1999 2000 1666 2164 2168
subst 1998 1640 1666 2169 1649
subst 1663 1882 1670 1996 2170
subst 1663 1670 1661 1881 2171
subst 1662 1641 1661 2172 1649
+ 1653 1668
+ 1652 2174
+ 54 2175
+ 1664 2176
+ 1673 1679
+ 1672 2178
+ 54 2179
+ 1674 2180
= 2181 0
+ 1653 1727
+ 1652 2183
+ 54 2184
+ 1651 2185
+ 1673 1732
+ 1672 2187
+ 54 2188
+ 1671 2189
= 2190 0
+ 1651 2184
+ 54 2192
+ 1671 2188
+ 54 2194
= 2195 194
= 2194 0
+ 1651 2183
+ 1652 2198
+ 1671 2187
+ 1672 2200
= 2201 1686
= 2200 0
+ 1653 1736
+ 1673 1738
= 2205 1708
refl 2204
law 2207
subst 2206 1736 1658 1768 2208
+ 1671 1708
+ 1673 1749
= 2210 2211
spec 1756 1653 1757
spec 2212 1727 2213
subst 2203 2204 1659 2209 2214
refl 2199
law 2216
subst 2202 2198 1659 2215 2217
+ 1671 1686
+ 1672 1749
= 2219 2220
spec 1756 1652 1757
spec 2221 2183 2222
subst 2197 2199 1660 2218 2223
refl 2193
law 2225
subst 2196 2192 1660 2224 2226
spec 1774 2184 1775
subst 2191 2193 1661 2227 2228
+ 204 2176
+ 1651 2230
+ 256 2180
+ 1671 2232
= 2233 1749
= 2232 0
+ 204 2175
+ 54 2236
+ 256 2179
+ 54 2238
= 2239 194
= 2238 0
+ 204 2174
+ 1652 2242
+ 256 2178
+ 1672 2244
= 2245 1686
= 2244 0
+ 1653 1784
+ 1673 1786
= 2249 1708
refl 2248
law 2251
subst 2250 1784 1727 1827 2252
spec 2027 1668 2028
subst 2247 2248 2183 2253 2254
refl 2243
law 2256
subst 2246 2242 2183 2255 2257
spec 2036 2174 2037
subst 2241 2243 2184 2258 2259
refl 2237
law 2261
subst 2240 2236 2184 2260 2262
spec 1833 2175 1834
subst 2235 2237 2185 2263 2264
refl 2231
law 2266
subst 2234 2230 2185 2265 2267
spec 1842 2176 1848
subst 2182 2231 2186 2268 2269
subst 2182 2186 1661 2229 2270
+ 1664 246
+ 1674 1637
= 2273 1840
= 1637 0
+ 1653 205
+ 54 2276
* 2277 520
+ 1673 204
+ 54 2279
* 2280 522
= 2281 0
+ 1653 1667
+ 1652 2283
+ 520 2284
+ 1673 1678
+ 1672 2286
+ 522 2287
= 2288 0
+ 105 2284
+ 54 2290
+ 120 2287
+ 54 2292
= 2293 194
= 2292 0
+ 105 2283
+ 1652 2296
+ 120 2286
+ 1672 2298
= 2299 1686
+ 120 1708
+ 1673 121
= 2301 2302
spec 653 1653 654
spec 2303 1667 2304
refl 2297
law 2306
subst 2300 2296 2174 2305 2307
+ 120 1686
+ 1672 121
= 2309 2310
spec 653 1652 654
spec 2311 2283 2312
subst 2295 2297 2175 2308 2313
refl 2291
law 2315
subst 2294 2290 2175 2314 2316
spec 1553 2284 1554
subst 2289 2291 2176 2317 2318
* 2276 520
+ 1556 2320
* 2279 522
+ 1559 2322
= 2323 0
+ 520 2320
+ 522 2322
= 2326 1551
= 2322 0
+ 1652 1653
+ 2329 1667
+ 1672 1673
+ 2331 0
= 2332 2052
spec 1876 1653 1877
spec 2333 1667 2334
* 1653 520
+ 2336 1893
* 1673 522
+ 2338 1895
= 2339 0
+ 2329 1893
+ 2331 1895
= 2342 2332
refl 2341
law 2344
subst 2343 1893 1667 1942 2345
= 2339 1946
= 2338 0
+ 1653 1652
+ 0 1673
= 1708 2350
spec 18 1653 264
spec 2351 1652 2352
* 1653 54
+ 2354 2091
* 1673 54
* 1673 120
+ 2356 2357
= 2358 0
+ 1653 2091
+ 1673 2357
= 2361 1708
= 2357 0
subst 2363 2085 1652 2090 2096
refl 2360
law 2365
subst 2362 2091 1652 2364 2366
+ 0 2357
= 2358 2368
spec 56 1653 264
refl 2355
law 2371
subst 2369 2354 1653 2370 2372
subst 2359 2360 2349 2367 2373
* 1673 194
+ 2356 2092
= 2375 2376
* 1711 11
* 1711 8
* 1711 0
+ 2379 2380
= 2378 2381
all 2382
spec 77 1653 264
spec 2383 54 2384
spec 2377 105 2385
subst 2348 2355 2349 2374 2386
subst 2348 2349 2329 2353 2387
refl 2337
law 2389
subst 2347 2336 2329 2388 2390
subst 2340 2341 2330 2346 2391
* 2279 0
+ 2092 210
= 2393 2394
* 1858 0
+ 2380 62
= 2396 2397
all 2398
spec 83 1653 264
spec 2399 205 2400
spec 2395 520 2401
subst 2328 2337 2330 2392 2402
subst 2328 2330 2284 2335 2403
refl 2325
law 2405
subst 2327 2320 2284 2404 2406
+ 0 2322
= 2323 2408
refl 2321
law 2410
subst 2409 1556 520 1605 2411
subst 2324 2325 2285 2407 2412
* 2280 0
+ 58 2393
= 2414 2415
spec 972 2276 973
spec 2416 520 2417
subst 2282 2321 2285 2413 2418
subst 2282 2285 2176 2319 2419
* 2277 239
* 2280 241
= 2422 2414
refl 2421
law 2424
subst 2423 239 520 595 2425
= 1637 1494
= 1636 0
+ 1653 1886
spec 1710 205 1718
+ 1653 244
+ 1673 1635
= 2432 1708
refl 2431
law 2434
subst 2433 244 1886 1988 2435
+ 0 1635
= 1636 2437
refl 245
law 2439
subst 2438 210 1653 2100 2440
subst 2428 2431 2429 2436 2441
subst 2428 2429 2277 2430 2442
refl 246
law 2444
subst 2427 245 2277 2443 2445
subst 2275 2421 2278 2426 2446
subst 2275 2278 2176 2420 2447
refl 2272
law 2449
subst 2274 246 2176 2448 2450
+ 0 1637
= 1638 2452
= 1633 0
* 204 520
* 256 522
= 2456 0
+ 1911 2066
+ 531 2069
= 2459 0
+ 204 2066
+ 256 2069
= 2462 1800
refl 2461
law 2464
subst 2463 2066 1651 2078 2465
= 2459 2082
refl 2458
law 2468
subst 2467 1911 204 2153 2469
subst 2460 2461 2016 2466 2470
spec 2160 105 2161
subst 2457 2458 2016 2471 2472
subst 2457 2016 1664 2021 2473
= 1633 1645
refl 243
law 2476
subst 2475 239 520 595 2477
subst 2454 2455 1664 2474 2478
refl 247
law 2480
subst 2453 243 1664 2479 2481
subst 1639 2272 2177 2451 2482
subst 1639 2177 1661 2271 2483
subst 1639 1661 1641 2173 2484
subst 1639 1641 250 1650 2485
mp 251 1632 2486
intro 2487
intro 2488
* 239 20
= 240 2490
= 8 1
+ 2490 8
= 2493 241
* 241 105
= 0 2495
+ 2495 20
= 2497 244
= 20 1
= 0 244
imp 2499 2500
imp 2498 2501
imp 2496 2502
= 0 8
+ 8 105
= 2505 1635
= 105 1
= 0 1635
imp 2507 2508
imp 2506 2509
imp 2504 2510
all 2511
+ 8 20
s 256
= 2513 2514
= 0 2514
imp 2499 2516
imp 2515 2517
imp 2504 2518
all 2519
all 2520
= 2513 239
= 0 239
imp 2499 2523
imp 2522 2524
imp 2504 2525
all 2526
all 2527
all 2528
+ 241 0
= 2530 8
imp 2531 92
all 2532
imp 2533 92
= 11 241
imp 2535 92
all 2536
imp 2537 92
spec 182 0 264
spec 181 239 2539
s 241
+ 2541 0
= 2542 8
imp 2543 92
all 2544
imp 2545 92
imp 2546 92
s 244
+ 2548 0
= 2549 8
imp 2550 92
all 2551
imp 2552 92
imp 2553 92
= 11 244
imp 2555 92
all 2556
imp 2557 92
imp 2554 2558
spec 235 239 264
spec 2559 0 2560
+ 20 241
+ 2562 8
s 2563
+ 2564 0
= 2565 2563
imp 2566 92
all 2567
imp 2568 92
+ 8 239
+ 2570 0
spec 152 2571 264
+ 20 105
+ 8 2573
+ 2574 2541
+ 2575 0
= 2576 2563
imp 2577 92
all 2578
imp 2579 92
= 2565 2575
imp 2581 92
all 2582
imp 2583 92
+ 105 244
+ 2585 20
s 2586
+ 2587 0
+ 105 120
+ 20 2589
+ 2590 2548
= 2588 2591
imp 2592 92
all 2593
imp 2594 92
+ 2591 0
= 2596 8
imp 2597 92
all 2598
imp 2599 92
= 2588 8
imp 2601 92
all 2602
imp 2603 92
imp 2600 2604
imp 2595 2605
+ 120 1635
+ 2607 105
s 2608
+ 2609 0
= 2610 20
imp 2611 92
all 2612
imp 2613 92
= 2610 8
imp 2615 92
all 2616
imp 2617 92
imp 101 2618
imp 2614 2619
all 2620
+ 0 2513
s 239
+ 2622 2623
s 2571
spec 118 2625 264
spec 2621 2624 2626
spec 2606 2571 2627
+ 2625 20
= 2629 2624
spec 2582 20 264
+ 2564 105
= 2632 0
* 54 20
s 54
+ 902 2635
+ 2634 2636
+ 893 2637
+ 58 2638
= 0 2575
= 2575 0
* 1 105
+ 2642 1
+ 2634 2643
+ 893 2644
+ 58 2645
* 1 8
+ 197 2636
+ 2647 2648
+ 51 2649
+ 2646 2650
+ 2645 2649
= 2652 2638
+ 54 1
= 2654 54
* 1 120
+ 2656 1
+ 902 2657
+ 2634 2658
+ 905 2635
+ 2642 2660
+ 197 2661
+ 2659 2662
+ 902 2660
+ 2634 2664
= 2663 2665
+ 58 2659
+ 51 2662
+ 2667 2668
+ 58 2665
= 2669 2670
imp 2666 2671
imp 2655 2672
* 1 205
+ 2674 1
+ 905 2675
+ 902 2676
* 54 205
+ 2678 2635
+ 2656 2679
+ 2642 2680
+ 2677 2681
= 2682 8
+ 58 2677
+ 51 2681
+ 2684 2685
+ 58 8
= 2686 2687
imp 2683 2688
imp 2655 2689
all 2690
= 2654 20
* 1 204
+ 2693 1
+ 2678 2694
+ 905 2695
* 54 204
+ 2697 2635
+ 2674 2698
+ 2656 2699
+ 2696 2700
= 2701 8
+ 58 2696
+ 51 2700
+ 2703 2704
= 2705 215
imp 2702 2706
imp 2692 2707
all 2708
all 2709
* 1 256
+ 2711 1
+ 2697 2712
+ 2678 2713
+ 2714 105
= 2715 8
+ 58 2714
+ 51 105
+ 2717 2718
= 2719 215
imp 2716 2720
imp 2692 2721
all 2722
all 2723
all 2724
+ 58 120
+ 2726 2718
= 2727 215
imp 209 2728
imp 2692 2729
all 2730
all 2731
all 2732
all 2733
= 1886 20
+ 2726 213
= 2736 215
imp 209 2737
imp 2735 2738
all 2739
all 2740
all 2741
all 2742
all 2743
spec 224 54 264
spec 2744 1 2745
spec 2734 2645 2746
spec 2725 2649 2747
spec 2710 54 2748
spec 2691 2638 2749
spec 2673 0 2750
spec 3 54 264
mp 2655 2751 2752
+ 2644 2648
= 2754 2637
+ 2658 2661
= 2756 2664
+ 58 2658
+ 51 2661
+ 2758 2759
+ 58 2664
= 2760 2761
imp 2757 2762
imp 2655 2763
+ 2676 2680
= 2765 8
+ 58 2676
+ 51 2680
+ 2767 2768
= 2769 2687
imp 2766 2770
imp 2655 2771
all 2772
+ 2695 2699
= 2774 8
+ 58 2695
+ 51 2699
+ 2776 2777
= 2778 215
imp 2775 2779
imp 2692 2780
all 2781
all 2782
+ 2713 105
= 2784 8
+ 58 2713
+ 2786 2718
= 2787 215
imp 2785 2788
imp 2692 2789
all 2790
all 2791
all 2792
spec 2734 2644 2746
spec 2793 2648 2794
spec 2783 54 2795
spec 2773 2637 2796
spec 2764 8 2797
mp 2655 2798 2752
+ 2643 2636
= 2800 2636
+ 2657 2660
= 2802 2660
+ 58 2657
+ 51 2660
+ 2804 2805
+ 58 2660
= 2806 2807
imp 2803 2808
imp 2655 2809
+ 2675 2679
= 2811 8
+ 58 2675
+ 51 2679
+ 2813 2814
= 2815 2687
imp 2812 2816
imp 2655 2817
all 2818
+ 2694 2698
= 2820 8
+ 58 2694
+ 51 2698
+ 2822 2823
= 2824 215
imp 2821 2825
imp 2692 2826
all 2827
all 2828
+ 2712 105
= 2830 8
+ 58 2712
+ 2832 2718
= 2833 215
imp 2831 2834
imp 2692 2835
all 2836
all 2837
all 2838
spec 2734 2643 2746
spec 2839 2636 2840
spec 2829 54 2841
spec 2819 2636 2842
spec 2810 20 2843
mp 2655 2844 2752
+ 1 2635
= 2846 2635
+ 1 54
= 2848 54
+ 51 1
+ 58 2635
+ 2850 2851
= 2852 2851
imp 2847 2853
imp 2849 2854
= 2846 8
= 2852 2687
imp 2856 2857
imp 2849 2858
all 2859
= 2848 20
= 2852 215
imp 2856 2862
imp 2861 2863
all 2864
all 2865
+ 1 105
= 2867 8
+ 58 105
+ 2850 2869
= 2870 215
imp 2868 2871
imp 2861 2872
all 2873
all 2874
all 2875
+ 51 120
+ 2877 2869
= 2878 215
imp 209 2879
imp 2861 2880
all 2881
all 2882
all 2883
all 2884
+ 1 205
= 2886 20
+ 2877 213
= 2888 215
imp 209 2889
imp 2887 2890
all 2891
all 2892
all 2893
all 2894
all 2895
spec 224 1 264
spec 2896 54 2897
spec 2885 1 2898
spec 2876 2635 2899
spec 2866 54 2900
spec 2860 2635 2901
spec 2855 105 2902
spec 6 54 264
mp 2849 2903 2904
spec 6 2635 264
mp 2847 2905 2906
mp 2801 2845 2907
mp 2755 2799 2908
mp 2653 2753 2909
= 2623 2650
= 2622 2646
+ 893 2659
= 2574 2913
= 2541 0
+ 2913 0
= 2575 2916
imp 2915 2917
imp 2914 2918
= 2590 8
= 2548 0
= 2591 11
imp 2921 2922
imp 2920 2923
all 2924
+ 120 205
+ 105 2926
= 2927 8
+ 2927 20
= 2929 11
imp 185 2930
imp 2928 2931
all 2932
all 2933
spec 192 2622 264
spec 2934 2623 2935
spec 2925 2646 2936
spec 2919 2650 2937
= 2574 0
+ 197 2643
+ 2647 2940
+ 58 2941
+ 51 2645
+ 2942 2943
+ 2941 2645
= 2945 2645
+ 2642 2657
+ 197 2947
+ 2948 2659
= 2949 2659
+ 58 2948
+ 51 2659
+ 2951 2952
= 2953 2667
imp 2950 2954
imp 2655 2955
+ 2656 2675
+ 2642 2957
+ 2958 2677
= 2959 8
+ 58 2958
+ 51 2677
+ 2961 2962
= 2963 2687
imp 2960 2964
imp 2655 2965
all 2966
+ 2674 2694
+ 2656 2968
+ 2969 2696
= 2970 8
+ 58 2969
+ 51 2696
+ 2972 2973
= 2974 215
imp 2971 2975
imp 2692 2976
all 2977
all 2978
+ 2693 2712
+ 2674 2980
+ 2981 105
= 2982 8
+ 58 2981
+ 2984 2718
= 2985 215
imp 2983 2986
imp 2692 2987
all 2988
all 2989
all 2990
spec 2734 2941 2746
spec 2991 2645 2992
spec 2979 54 2993
spec 2967 2645 2994
spec 2956 0 2995
mp 2655 2996 2752
+ 2940 2644
= 2998 2644
+ 2947 2658
= 3000 2658
+ 51 2947
+ 3002 2758
= 3003 2758
imp 3001 3004
imp 2849 3005
+ 2957 2676
= 3007 8
+ 51 2957
+ 3009 2767
= 3010 2687
imp 3008 3011
imp 2849 3012
all 3013
+ 2968 2695
= 3015 8
+ 51 2968
+ 3017 2776
= 3018 215
imp 3016 3019
imp 2861 3020
all 3021
all 3022
+ 2980 105
= 3024 8
+ 51 2980
+ 3026 2869
= 3027 215
imp 3025 3028
imp 2861 3029
all 3030
all 3031
all 3032
spec 2885 2940 2898
spec 3033 2644 3034
spec 3023 54 3035
spec 3014 2644 3036
spec 3006 8 3037
mp 2849 3038 2904
+ 2643 2643
= 3040 2643
+ 2657 2657
= 3042 2657
+ 51 2657
+ 3044 2804
= 3045 2804
imp 3043 3046
imp 2849 3047
+ 2675 2675
= 3049 8
+ 51 2675
+ 3051 2813
= 3052 2687
imp 3050 3053
imp 2849 3054
all 3055
+ 2694 2694
= 3057 8
+ 51 2694
+ 3059 2822
= 3060 215
imp 3058 3061
imp 2861 3062
all 3063
all 3064
+ 51 2712
+ 3066 2869
= 3067 215
imp 2831 3068
imp 2861 3069
all 3070
all 3071
all 3072
spec 2885 2643 2898
spec 3073 2643 3074
spec 3065 54 3075
spec 3056 2643 3076
spec 3048 20 3077
mp 2849 3078 2904
+ 1 1
= 3080 1
+ 2850 2850
= 3082 2850
imp 3081 3083
imp 3081 3084
= 3080 8
+ 51 8
= 3082 3087
imp 3086 3088
imp 3081 3089
all 3090
= 3080 20
= 3082 215
imp 3086 3093
imp 3092 3094
all 3095
all 3096
+ 2850 2718
= 3098 215
imp 2868 3099
imp 3092 3100
all 3101
all 3102
all 3103
+ 2877 2718
= 3105 215
imp 209 3106
imp 3092 3107
all 3108
all 3109
all 3110
all 3111
spec 2896 1 2897
spec 3112 1 3113
spec 3104 1 3114
spec 3097 1 3115
spec 3091 1 3116
spec 3085 105 3117
spec 3 1 264
mp 3081 3118 3119
mp 3081 3120 3119
mp 3041 3079 3121
mp 2999 3039 3122
mp 2946 2997 3123
= 2513 2943
= 0 2942
+ 893 2948
= 8 3127
= 2573 0
+ 3127 0
= 2574 3130
imp 3129 3131
imp 3128 3132
= 2589 0
= 2590 11
imp 3134 3135
imp 40 3136
all 3137
spec 192 0 264
spec 191 2513 3139
spec 3138 2942 3140
spec 3133 2943 3141
= 0 3127
= 3127 0
add0 0
law 3145
+ 0 2941
+ 8 2948
= 3148 11
= 2948 0
add0 1
law 3151
+ 1 2940
+ 1 2947
= 3154 5
= 2947 0
+ 1 2643
+ 1 2657
= 3158 5
= 2657 0
= 2657 2
spec 52 105 264
refl 2643
law 3163
subst 3161 2642 1 3162 3164
subst 3160 3080 1 3152 3165
refl 3157
law 3167
subst 3159 2643 1 3166 3168
+ 0 2657
= 2947 3170
spec 52 20 264
refl 2940
law 3173
subst 3171 197 1 3172 3174
subst 3156 3157 3080 3169 3175
subst 3156 3080 1 3152 3176
refl 3153
law 3178
subst 3155 2940 1 3177 3179
+ 0 2947
= 2948 3181
spec 52 8 264
refl 2941
law 3184
subst 3182 2647 1 3183 3185
subst 3150 3153 3080 3180 3186
subst 3150 3080 1 3152 3187
refl 3147
law 3189
subst 3149 2941 1 3188 3190
+ 0 2948
= 3127 3192
refl 2942
law 3194
subst 3193 58 0 938 3195
subst 3144 3147 2 3191 3196
subst 3144 2 0 3146 3197
subst 3143 2942 0 3198 3195
mp 3126 3142 3199
+ 893 2940
+ 51 3201
+ 2647 2644
+ 51 3203
+ 3202 3204
+ 3201 3203
= 3206 2645
+ 2634 2947
+ 197 2658
+ 3208 3209
= 3210 2659
+ 51 3208
+ 51 3209
+ 3212 3213
= 3214 2952
imp 3211 3215
imp 3081 3216
+ 902 2957
+ 2642 2676
+ 3218 3219
= 3220 8
+ 51 3218
+ 51 3219
+ 3222 3223
= 3224 3087
imp 3221 3225
imp 3081 3226
all 3227
+ 905 2968
+ 2656 2695
+ 3229 3230
= 3231 8
+ 51 3229
+ 51 3230
+ 3233 3234
= 3235 215
imp 3232 3236
imp 3092 3237
all 3238
all 3239
+ 2678 2980
+ 3241 105
= 3242 8
+ 51 3241
+ 3244 2718
= 3245 215
imp 3243 3246
imp 3092 3247
all 3248
all 3249
all 3250
spec 3112 3201 3113
spec 3251 3203 3252
spec 3240 1 3253
spec 3228 2645 3254
spec 3217 0 3255
mp 3081 3256 3119
+ 58 2947
+ 51 2658
+ 3258 3259
= 3260 2758
imp 3001 3261
imp 2655 3262
+ 58 2957
+ 51 2676
+ 3264 3265
= 3266 2687
imp 3008 3267
imp 2655 3268
all 3269
+ 58 2968
+ 51 2695
+ 3271 3272
= 3273 215
imp 3016 3274
imp 2692 3275
all 3276
all 3277
+ 58 2980
+ 3279 2718
= 3280 215
imp 3025 3281
imp 2692 3282
all 3283
all 3284
all 3285
spec 2734 2940 2746
spec 3286 2644 3287
spec 3278 54 3288
spec 3270 2644 3289
spec 3263 8 3290
mp 2655 3291 2752
mp 2999 3292 3122
mp 3207 3257 3293
= 20 3204
= 8 3202
+ 2647 3208
= 20 3297
= 105 0
+ 3297 0
= 2573 3300
imp 3299 3301
imp 3298 3302
= 120 0
= 2589 11
imp 3304 3305
imp 184 3306
all 3307
= 120 8
= 126 11
imp 185 3310
imp 3309 3311
all 3312
all 3313
spec 192 8 264
spec 3314 20 3315
spec 3308 3202 3316
spec 3303 3204 3317
= 0 3297
= 3297 0
+ 1 8
spec 6 8 264
+ 1 3201
+ 1 3208
= 3324 5
= 3208 0
+ 8 1
add0 8
law 3328
+ 8 2940
+ 20 2947
= 3331 28
refl 3330
law 3333
subst 3332 2940 1 3177 3334
= 3208 3181
spec 59 8 264
refl 3201
law 3338
subst 3336 893 8 3337 3339
subst 3326 3330 3327 3335 3340
subst 3326 3327 8 3329 3341
refl 3323
law 3343
subst 3325 3201 8 3342 3344
+ 0 3208
= 3297 3346
spec 52 0 264
refl 3202
law 3349
subst 3347 51 1 3348 3350
subst 3320 3323 3321 3345 3351
subst 3320 3321 8 3322 3352
subst 3319 3202 8 3353 3350
mp 3296 3318 3354
+ 2647 3209
= 0 3356
= 3356 0
+ 1 20
spec 6 20 264
+ 1 3203
+ 1 3209
= 3362 5
= 3209 0
+ 1 2644
+ 1 2658
= 3366 5
= 2658 0
+ 20 1
add0 20
law 3370
+ 20 2643
+ 105 2657
= 3373 106
refl 3372
law 3375
subst 3374 2643 1 3166 3376
= 2658 3170
spec 59 20 264
refl 2644
law 3380
subst 3378 2634 20 3379 3381
subst 3368 3372 3369 3377 3382
subst 3368 3369 20 3371 3383
refl 3365
law 3385
subst 3367 2644 20 3384 3386
+ 0 2658
= 3209 3388
refl 3203
law 3390
subst 3389 2647 1 3183 3391
subst 3364 3365 3359 3387 3392
subst 3364 3359 20 3360 3393
refl 3361
law 3395
subst 3363 3203 20 3394 3396
+ 0 3209
= 3356 3398
refl 3204
law 3400
subst 3399 51 1 3348 3401
subst 3358 3361 3359 3397 3402
subst 3358 3359 20 3360 3403
subst 3357 3204 20 3404 3401
mp 3295 3355 3405
subst 3129 3205 2943 3294 3406
mp 3125 3200 3407
subst 2939 2944 2646 3124 3408
mp 2912 2938 3409
+ 54 239
+ 54 241
= 3412 0
+ 2642 54
+ 197 3414
+ 2647 3415
+ 51 3416
+ 902 54
+ 197 3418
+ 2647 3419
+ 51 3420
+ 3417 3421
+ 3416 3420
= 3423 2649
+ 2656 54
+ 2642 3425
+ 197 3426
+ 905 54
+ 2642 3428
+ 197 3429
+ 3427 3430
= 3431 2662
+ 51 3427
+ 51 3430
+ 3433 3434
= 3435 2668
imp 3432 3436
imp 3081 3437
+ 2674 54
+ 2656 3439
+ 2642 3440
+ 2678 54
+ 2656 3442
+ 2642 3443
+ 3441 3444
= 3445 8
+ 51 3441
+ 51 3444
+ 3447 3448
= 3449 3087
imp 3446 3450
imp 3081 3451
all 3452
+ 2693 54
+ 2674 3454
+ 2656 3455
+ 2697 54
+ 2674 3457
+ 2656 3458
+ 3456 3459
= 3460 8
+ 51 3456
+ 51 3459
+ 3462 3463
= 3464 215
imp 3461 3465
imp 3092 3466
all 3467
all 3468
+ 2711 54
+ 2693 3470
+ 2674 3471
+ 3472 105
= 3473 8
+ 51 3472
+ 3475 2718
= 3476 215
imp 3474 3477
imp 3092 3478
all 3479
all 3480
all 3481
spec 3112 3416 3113
spec 3482 3420 3483
spec 3469 1 3484
spec 3453 2649 3485
spec 3438 0 3486
mp 3081 3487 3119
+ 3415 3419
= 3489 2648
+ 3426 3429
= 3491 2661
+ 51 3426
+ 51 3429
+ 3493 3494
= 3495 2759
imp 3492 3496
imp 3081 3497
+ 3440 3443
= 3499 8
+ 51 3440
+ 51 3443
+ 3501 3502
= 3503 3087
imp 3500 3504
imp 3081 3505
all 3506
+ 3455 3458
= 3508 8
+ 51 3455
+ 51 3458
+ 3510 3511
= 3512 215
imp 3509 3513
imp 3092 3514
all 3515
all 3516
+ 3471 105
= 3518 8
+ 51 3471
+ 3520 2718
= 3521 215
imp 3519 3522
imp 3092 3523
all 3524
all 3525
all 3526
spec 3112 3415 3113
spec 3527 3419 3528
spec 3517 1 3529
spec 3507 2648 3530
spec 3498 8 3531
mp 3081 3532 3119
+ 3414 3418
= 3534 2636
+ 3425 3428
= 3536 2660
+ 51 3425
+ 51 3428
+ 3538 3539
= 3540 2805
imp 3537 3541
imp 3081 3542
+ 3439 3442
= 3544 8
+ 51 3439
+ 51 3442
+ 3546 3547
= 3548 3087
imp 3545 3549
imp 3081 3550
all 3551
+ 3454 3457
= 3553 8
+ 51 3454
+ 51 3457
+ 3555 3556
= 3557 215
imp 3554 3558
imp 3092 3559
all 3560
all 3561
+ 3470 105
= 3563 8
+ 51 3470
+ 3565 2718
= 3566 215
imp 3564 3567
imp 3092 3568
all 3569
all 3570
all 3571
spec 3112 3414 3113
spec 3572 3418 3573
spec 3562 1 3574
spec 3552 2636 3575
spec 3543 20 3576
mp 3081 3577 3119
+ 54 54
= 3579 2635
+ 51 54
+ 58 54
+ 3581 3582
= 3583 2851
imp 3580 3584
imp 2849 3585
= 3579 8
= 3583 2687
imp 3587 3588
imp 2849 3589
all 3590
= 3583 215
imp 3587 3592
imp 2861 3593
all 3594
all 3595
= 520 8
+ 3581 2869
= 3598 215
imp 3597 3599
imp 2861 3600
all 3601
all 3602
all 3603
spec 2885 54 2898
spec 3604 54 3605
spec 3596 54 3606
spec 3591 2635 3607
spec 3586 105 3608
mp 2849 3609 2904
= 3579 0
s 2654
= 3612 156
refl 3612
law 3614
subst 3613 2654 54 2752 3615
addS 54 1
law 3617
subst 3611 3612 2635 3616 3618
mp 3580 3610 3619
mp 3535 3578 3620
mp 3490 3533 3621
mp 3424 3488 3622
= 239 3421
= 54 3417
+ 2647 3427
= 54 3626
+ 3626 0
= 3412 3628
imp 570 3629
imp 3627 3630
= 54 8
= 244 0
+ 54 244
= 3634 11
imp 3633 3635
imp 3632 3636
all 3637
+ 54 20
= 3639 11
imp 185 3640
imp 3632 3641
all 3642
all 3643
spec 192 54 264
spec 3644 239 3645
spec 3638 3417 3646
spec 3631 3421 3647
= 54 3416
= 54 0
+ 2647 0
= 54 3651
imp 3650 3652
spec 202 0 264
spec 201 54 3654
spec 3653 3416 3655
= 54 3415
= 54 198
imp 3650 3658
+ 2642 0
= 8 3660
imp 97 3661
all 3662
spec 202 8 264
spec 3663 54 3664
spec 3659 3415 3665
= 54 3414
= 54 3660
imp 3650 3668
+ 2656 0
= 8 3670
imp 97 3671
all 3672
spec 202 20 264
spec 3673 54 3674
spec 3669 3414 3675
= 54 54
= 54 3670
imp 3650 3678
+ 2674 0
= 8 3680
imp 97 3681
all 3682
spec 202 105 264
spec 3683 54 3684
spec 3679 54 3685
refl 54
law 3687
mp 3677 3686 3688
mp 3667 3676 3689
mp 3657 3666 3690
mp 3649 3656 3691
mp 3625 3648 3692
= 522 0
+ 902 1
+ 197 3695
+ 2647 3696
+ 51 3697
+ 3417 3698
+ 3416 3697
= 3700 3420
+ 905 1
+ 2642 3702
+ 197 3703
+ 3427 3704
= 3705 3430
+ 51 3704
+ 3433 3707
= 3708 3434
imp 3706 3709
imp 3081 3710
+ 2678 1
+ 2656 3712
+ 2642 3713
+ 3441 3714
= 3715 8
+ 51 3714
+ 3447 3717
= 3718 3087
imp 3716 3719
imp 3081 3720
all 3721
+ 2697 1
+ 2674 3723
+ 2656 3724
+ 3456 3725
= 3726 8
+ 51 3725
+ 3462 3728
= 3729 215
imp 3727 3730
imp 3092 3731
all 3732
all 3733
spec 3482 3697 3483
spec 3734 1 3735
spec 3722 3420 3736
spec 3711 0 3737
mp 3081 3738 3119
+ 3415 3696
= 3740 3419
+ 3426 3703
= 3742 3429
+ 51 3703
+ 3493 3744
= 3745 3494
imp 3743 3746
imp 3081 3747
+ 3440 3713
= 3749 8
+ 51 3713
+ 3501 3751
= 3752 3087
imp 3750 3753
imp 3081 3754
all 3755
+ 3455 3724
= 3757 8
+ 51 3724
+ 3510 3759
= 3760 215
imp 3758 3761
imp 3092 3762
all 3763
all 3764
spec 3527 3696 3528
spec 3765 1 3766
spec 3756 3419 3767
spec 3748 8 3768
mp 3081 3769 3119
+ 3414 3695
= 3771 3418
+ 3425 3702
= 3773 3428
+ 51 3702
+ 3538 3775
= 3776 3539
imp 3774 3777
imp 3081 3778
+ 3439 3712
= 3780 8
+ 51 3712
+ 3546 3782
= 3783 3087
imp 3781 3784
imp 3081 3785
all 3786
+ 3454 3723
= 3788 8
+ 51 3723
+ 3555 3790
= 3791 215
imp 3789 3792
imp 3092 3793
all 3794
all 3795
spec 3572 3695 3573
spec 3796 1 3797
spec 3787 3418 3798
spec 3779 20 3799
mp 3081 3800 3119
+ 58 1
+ 3581 3802
= 3803 3582
imp 2655 3804
imp 2849 3805
= 2654 8
= 3803 2687
imp 3807 3808
imp 2849 3809
all 3810
= 3803 215
imp 3807 3812
imp 2861 3813
all 3814
all 3815
spec 3604 1 3605
spec 3816 54 3817
spec 3811 54 3818
spec 3806 105 3819
mp 2849 3820 2904
mp 2655 3821 2752
mp 3772 3801 3822
mp 3741 3770 3823
mp 3701 3739 3824
= 105 3698
= 522 3628
imp 3304 3827
imp 3627 3828
= 205 0
= 1886 11
imp 3830 3831
imp 3632 3832
all 3833
spec 3644 105 3645
spec 3834 3417 3835
spec 3829 3698 3836
mp 3625 3837 3692
+ 2647 3704
= 0 3839
= 3839 0
spec 6 105 264
+ 1 3697
+ 1 3704
= 3844 5
= 3704 0
+ 1 3696
+ 1 3703
= 3848 5
= 3703 0
+ 1 3695
+ 1 3702
= 3852 5
= 3702 0
= 3702 2
refl 3695
law 3856
subst 3855 902 105 911 3857
subst 3854 579 105 585 3858
refl 3851
law 3860
subst 3853 3695 105 3859 3861
+ 0 3702
= 3703 3863
refl 3696
law 3865
subst 3864 197 1 3172 3866
subst 3850 3851 2867 3862 3867
subst 3850 2867 105 3842 3868
refl 3847
law 3870
subst 3849 3696 105 3869 3871
+ 0 3703
= 3704 3873
refl 3697
law 3875
subst 3874 2647 1 3183 3876
subst 3846 3847 2867 3872 3877
subst 3846 2867 105 3842 3878
refl 3843
law 3880
subst 3845 3697 105 3879 3881
+ 0 3704
= 3839 3883
refl 3698
law 3885
subst 3884 51 1 3348 3886
subst 3841 3843 2867 3882 3887
subst 3841 2867 105 3842 3888
subst 3840 3698 105 3889 3886
mp 3826 3838 3890
subst 3694 3699 3421 3825 3891
spec 195 105 264
subst 570 520 3421 3892 3893
mp 3624 3693 3894
subst 3413 3422 2650 3623 3895
spec 195 239 264
subst 2915 3411 2650 3896 3897
mp 2911 3410 3898
subst 2641 2651 2639 2910 3899
refl 2624
law 3901
subst 2640 2624 2639 3900 3902
+ 893 2648
+ 58 3904
+ 3905 3204
+ 3904 3203
= 3907 2638
+ 2634 2661
+ 3909 3209
= 3910 2665
+ 58 3909
+ 3912 3213
= 3913 2670
imp 3911 3914
imp 2655 3915
+ 902 2680
+ 3917 3219
= 3918 8
+ 58 3917
+ 3920 3223
= 3921 2687
imp 3919 3922
imp 2655 3923
all 3924
+ 905 2699
+ 3926 3230
= 3927 8
+ 58 3926
+ 3929 3234
= 3930 215
imp 3928 3931
imp 2692 3932
all 3933
all 3934
* 54 256
+ 3936 2635
+ 2693 3937
+ 2678 3938
+ 3939 105
= 3940 8
+ 58 3939
+ 3942 2718
= 3943 215
imp 3941 3944
imp 2692 3945
all 3946
all 3947
all 3948
spec 2734 3904 2746
spec 3949 3203 3950
spec 3935 54 3951
spec 3925 2638 3952
spec 3916 0 3953
mp 2655 3954 2752
+ 2648 2644
= 3956 2637
+ 2661 2658
= 3958 2664
+ 58 2661
+ 3960 3259
= 3961 2761
imp 3959 3962
imp 2655 3963
+ 2680 2676
= 3965 8
+ 58 2680
+ 3967 3265
= 3968 2687
imp 3966 3969
imp 2655 3970
all 3971
+ 2699 2695
= 3973 8
+ 58 2699
+ 3975 3272
= 3976 215
imp 3974 3977
imp 2692 3978
all 3979
all 3980
+ 3938 105
= 3982 8
+ 58 3938
+ 3984 2718
= 3985 215
imp 3983 3986
imp 2692 3987
all 3988
all 3989
all 3990
spec 2734 2648 2746
spec 3991 2644 3992
spec 3981 54 3993
spec 3972 2637 3994
spec 3964 8 3995
mp 2655 3996 2752
+ 2636 2643
= 3998 2636
+ 2660 2657
= 4000 2660
+ 2805 2804
= 4002 2807
imp 4001 4003
imp 2849 4004
+ 2679 2675
= 4006 8
+ 2814 2813
= 4008 2687
imp 4007 4009
imp 2849 4010
all 4011
+ 2698 2694
= 4013 8
+ 2823 2822
= 4015 215
imp 4014 4016
imp 2861 4017
all 4018
all 4019
+ 3937 105
= 4021 8
+ 51 3937
+ 4023 2869
= 4024 215
imp 4022 4025
imp 2861 4026
all 4027
all 4028
all 4029
spec 2885 2636 2898
spec 4030 2643 4031
spec 4020 54 4032
spec 4012 2636 4033
spec 4005 20 4034
mp 2849 4035 2904
+ 2635 1
= 4037 2635
+ 2851 2850
= 4039 2851
imp 4038 4040
imp 2655 4041
= 4037 8
= 4039 2687
imp 4043 4044
imp 2655 4045
all 4046
= 4039 215
imp 4043 4048
imp 2692 4049
all 4050
all 4051
+ 2635 105
= 4053 8
+ 2851 2718
= 4055 215
imp 4054 4056
imp 2692 4057
all 4058
all 4059
all 4060
spec 2734 2635 2746
spec 4061 1 4062
spec 4052 54 4063
spec 4047 2635 4064
spec 4042 105 4065
mp 2655 4066 2752
spec 3 2635 264
mp 4038 4067 4068
mp 3999 4036 4069
mp 3957 3997 4070
mp 3908 3955 4071
= 2625 3905
+ 893 3909
= 2564 4074
+ 4074 0
= 2632 4076
imp 3299 4077
imp 4075 4078
= 2587 8
+ 2587 120
= 4081 11
imp 3304 4082
imp 4080 4083
all 4084
= 2609 8
+ 2609 20
= 4087 11
imp 185 4088
imp 4086 4089
all 4090
all 4091
spec 192 2625 264
spec 4092 20 4093
spec 4085 3905 4094
spec 4079 3204 4095
= 2564 0
+ 54 2571
+ 54 2563
= 4099 0
+ 893 3419
+ 58 4101
+ 3417 4102
+ 3416 4101
= 4104 3904
+ 2634 3429
+ 3427 4106
= 4107 3909
+ 58 4106
+ 3433 4109
= 4110 3912
imp 4108 4111
imp 2849 4112
+ 902 3443
+ 3441 4114
= 4115 8
+ 58 4114
+ 3447 4117
= 4118 2687
imp 4116 4119
imp 2849 4120
all 4121
+ 905 3458
+ 3456 4123
= 4124 8
+ 58 4123
+ 3462 4126
= 4127 215
imp 4125 4128
imp 2861 4129
all 4130
all 4131
+ 3475 2869
= 4133 215
imp 3474 4134
imp 2861 4135
all 4136
all 4137
all 4138
spec 2885 3416 2898
spec 4139 4101 4140
spec 4132 54 4141
spec 4122 3904 4142
spec 4113 0 4143
mp 2849 4144 2904
+ 58 3429
+ 3493 4146
= 4147 3960
imp 3492 4148
imp 2849 4149
+ 58 3443
+ 3501 4151
= 4152 2687
imp 3500 4153
imp 2849 4154
all 4155
+ 58 3458
+ 3510 4157
= 4158 215
imp 3509 4159
imp 2861 4160
all 4161
all 4162
+ 3520 2869
= 4164 215
imp 3519 4165
imp 2861 4166
all 4167
all 4168
all 4169
spec 2885 3415 2898
spec 4170 3419 4171
spec 4163 54 4172
spec 4156 2648 4173
spec 4150 8 4174
mp 2849 4175 2904
mp 3490 4176 3621
mp 4105 4145 4177
= 2571 4102
= 2563 0
= 4099 3628
imp 4180 4181
imp 3627 4182
= 2586 0
+ 54 2586
= 4185 11
imp 4184 4186
imp 3632 4187
all 4188
spec 3644 2571 3645
spec 4189 3417 4190
spec 4183 4102 4191
mp 3625 4192 3692
+ 51 4101
+ 4194 2942
+ 4101 2941
= 4196 4101
+ 4106 2948
= 4198 4106
+ 51 4106
+ 4200 2951
= 4201 4109
imp 4199 4202
imp 2849 4203
+ 4114 2958
= 4205 8
+ 51 4114
+ 4207 2961
= 4208 2687
imp 4206 4209
imp 2849 4210
all 4211
+ 4123 2969
= 4213 8
+ 51 4123
+ 4215 2972
= 4216 215
imp 4214 4217
imp 2861 4218
all 4219
all 4220
+ 3936 54
+ 2693 4222
+ 2678 4223
+ 4224 105
= 4225 8
+ 51 4224
+ 4227 2869
= 4228 215
imp 4226 4229
imp 2861 4230
all 4231
all 4232
all 4233
spec 2885 4101 2898
spec 4234 2941 4235
spec 4221 54 4236
spec 4212 4101 4237
spec 4204 0 4238
mp 2849 4239 2904
+ 3419 2940
= 4241 3419
+ 3429 2947
= 4243 3429
+ 4146 3002
= 4245 4146
imp 4244 4246
imp 2655 4247
+ 3443 2957
= 4249 8
+ 4151 3009
= 4251 2687
imp 4250 4252
imp 2655 4253
all 4254
+ 3458 2968
= 4256 8
+ 4157 3017
= 4258 215
imp 4257 4259
imp 2692 4260
all 4261
all 4262
+ 4223 105
= 4264 8
+ 58 4223
+ 4266 2718
= 4267 215
imp 4265 4268
imp 2692 4269
all 4270
all 4271
all 4272
spec 2734 3419 2746
spec 4273 2940 4274
spec 4263 54 4275
spec 4255 3419 4276
spec 4248 8 4277
mp 2655 4278 2752
+ 3418 2643
= 4280 3418
+ 3428 2657
= 4282 3428
+ 3539 3044
= 4284 3539
imp 4283 4285
imp 3081 4286
+ 3442 2675
= 4288 8
+ 3547 3051
= 4290 3087
imp 4289 4291
imp 3081 4292
all 4293
+ 3457 2694
= 4295 8
+ 3556 3059
= 4297 215
imp 4296 4298
imp 3092 4299
all 4300
all 4301
+ 4222 105
= 4303 8
+ 51 4222
+ 4305 2718
= 4306 215
imp 4304 4307
imp 3092 4308
all 4309
all 4310
all 4311
spec 3112 3418 3113
spec 4312 2643 4313
spec 4302 1 4314
spec 4294 3418 4315
spec 4287 20 4316
mp 3081 4317 3119
+ 3582 2850
= 4319 3582
imp 2655 4320
imp 2655 4321
= 4319 2687
imp 3807 4323
imp 2655 4324
all 4325
= 4319 215
imp 3807 4327
imp 2692 4328
all 4329
all 4330
+ 3582 2718
= 4332 215
imp 3597 4333
imp 2692 4334
all 4335
all 4336
all 4337
spec 2734 54 2746
spec 4338 1 4339
spec 4331 54 4340
spec 4326 54 4341
spec 4322 105 4342
mp 2655 4343 2752
mp 2655 4344 2752
mp 4281 4318 4345
mp 4242 4279 4346
mp 4197 4240 4347
= 2570 4194
+ 2647 4106
= 2562 4350
+ 4350 0
= 2563 4352
imp 97 4353
imp 4351 4354
= 2585 8
= 2586 11
imp 185 4357
imp 4356 4358
all 4359
= 2607 8
+ 2607 20
= 4362 11
imp 185 4363
imp 4361 4364
all 4365
all 4366
spec 192 2570 264
spec 4367 0 4368
spec 4360 4194 4369
spec 4355 2942 4370
= 2562 0
+ 3202 3421
+ 3201 3420
= 4374 4101
+ 3208 3430
= 4376 4106
+ 3212 3434
= 4378 4200
imp 4377 4379
imp 3081 4380
+ 3218 3444
= 4382 8
+ 3222 3448
= 4384 3087
imp 4383 4385
imp 3081 4386
all 4387
+ 3229 3459
= 4389 8
+ 3233 3463
= 4391 215
imp 4390 4392
imp 3092 4393
all 4394
all 4395
spec 3251 3420 3252
spec 4396 1 4397
spec 4388 4101 4398
spec 4381 0 4399
mp 3081 4400 3119
+ 2940 3419
= 4402 3419
+ 2947 3429
= 4404 3429
+ 3258 3494
= 4406 4146
imp 4405 4407
imp 2655 4408
+ 2957 3443
= 4410 8
+ 3264 3502
= 4412 2687
imp 4411 4413
imp 2655 4414
all 4415
+ 2968 3458
= 4417 8
+ 3271 3511
= 4419 215
imp 4418 4420
imp 2692 4421
all 4422
all 4423
spec 3286 3419 3287
spec 4424 54 4425
spec 4416 3419 4426
spec 4409 8 4427
mp 2655 4428 2752
+ 2643 3418
= 4430 3418
+ 2657 3428
= 4432 3428
+ 3044 3539
= 4434 3539
imp 4433 4435
imp 3081 4436
+ 2675 3442
= 4438 8
+ 3051 3547
= 4440 3087
imp 4439 4441
imp 3081 4442
all 4443
+ 2694 3457
= 4445 8
+ 3059 3556
= 4447 215
imp 4446 4448
imp 3092 4449
all 4450
all 4451
+ 3066 2718
= 4453 215
imp 2831 4454
imp 3092 4455
all 4456
all 4457
all 4458
spec 3112 2643 3113
spec 4459 3418 4460
spec 4452 1 4461
spec 4444 3418 4462
spec 4437 20 4463
mp 3081 4464 3119
+ 2850 3582
= 4466 3582
imp 2849 4467
imp 2849 4468
= 2848 8
= 4466 2687
imp 4470 4471
imp 2849 4472
all 4473
= 4466 215
imp 4470 4475
imp 2861 4476
all 4477
all 4478
spec 2876 54 2899
spec 4479 54 4480
spec 4474 54 4481
spec 4469 105 4482
mp 2849 4483 2904
mp 2849 4484 2904
mp 4431 4465 4485
mp 4403 4429 4486
mp 4375 4401 4487
= 2562 3300
imp 570 4489
imp 3298 4490
= 2585 11
imp 3633 4492
imp 184 4493
all 4494
spec 3314 239 3315
spec 4495 3202 4496
spec 4491 3421 4497
mp 3296 4498 3354
mp 3624 4499 3894
subst 4372 4373 4194 4488 4500
mp 4349 4371 4501
mp 3126 4502 3199
subst 4180 4195 4102 4348 4503
mp 4179 4193 4504
subst 4100 4103 3905 4178 4505
spec 195 2571 264
subst 4097 4098 3905 4506 4507
mp 4073 4096 4508
mp 3295 4509 3405
subst 2633 3906 2639 4072 4510
subst 2633 2639 2624 3903 4511
mp 2630 2631 4512
intro 4513
mp 2584 2628 4514
+ 2574 0
= 4516 2562
imp 4517 92
all 4518
imp 4519 92
+ 2590 0
= 4521 2585
imp 4522 92
all 4523
imp 4524 92
+ 2585 8
= 2596 4526
imp 4527 92
all 4528
imp 4529 92
imp 2553 4530
imp 4525 4531
+ 2927 0
= 4533 2607
imp 4534 92
all 4535
imp 4536 92
+ 2929 0
+ 2607 8
= 4538 4539
imp 4540 92
all 4541
imp 4542 92
imp 101 4543
imp 4537 4544
all 4545
+ 120 1655
+ 4547 0
= 4548 105
imp 4549 92
all 4550
imp 4551 92
+ 4547 20
+ 4553 0
= 4554 128
imp 4555 92
all 4556
imp 4557 92
imp 101 4558
imp 4552 4559
all 4560
all 4561
spec 137 2622 264
spec 4562 2570 4563
spec 4546 2623 4564
spec 4532 0 4565
+ 2573 0
= 4567 241
imp 4568 92
all 4569
imp 4570 92
= 28 105
imp 4572 92
all 4573
imp 4574 92
+ 2589 0
= 4576 8
imp 4577 92
all 4578
imp 4579 92
= 4521 128
imp 4581 92
all 4582
imp 4583 92
imp 4580 4584
imp 4575 4585
= 106 120
imp 4587 92
all 4588
imp 4589 92
+ 186 0
+ 120 8
= 4591 4592
imp 4593 92
all 4594
imp 4595 92
imp 101 4596
imp 4590 4597
all 4598
spec 137 0 264
spec 136 8 4600
spec 4599 2513 4601
spec 4586 239 4602
spec 103 0 264
spec 102 8 4604
mp 2504 4605 264
mp 167 4603 4606
imp 3129 4580
spec 103 2513 264
spec 4608 239 4609
mp 2522 4610 264
mp 4571 4607 4611
mp 4520 4566 4612
mp 2546 4613 264
mp 2580 4515 4614
mp 2569 2572 4615
intro 4616
mp 2547 2561 4617
mp 2538 2540 4618
= 10 241
imp 4620 92
all 4621
imp 4622 92
imp 4623 92
spec 235 0 264
spec 234 239 4625
+ 2574 1
+ 4627 241
s 4628
+ 4629 0
= 4630 4628
imp 4631 92
all 4632
imp 4633 92
+ 2622 1
+ 4635 239
spec 152 4636 264
+ 2562 105
+ 4638 9
+ 4639 0
= 4640 4628
imp 4641 92
all 4642
imp 4643 92
= 4630 4639
imp 4645 92
all 4646
imp 4647 92
+ 2590 1
+ 4649 244
s 4650
+ 4651 0
+ 2585 120
+ 4653 139
= 4652 4654
imp 4655 92
all 4656
imp 4657 92
+ 4654 0
= 4659 8
imp 4660 92
all 4661
imp 4662 92
= 4652 8
imp 4664 92
all 4665
imp 4666 92
imp 4663 4667
imp 4658 4668
+ 2927 1
+ 4670 1635
s 4671
+ 4672 0
= 4673 20
imp 4674 92
all 4675
imp 4676 92
= 4673 8
imp 4678 92
all 4679
imp 4680 92
imp 101 4681
imp 4677 4682
all 4683
+ 2570 20
+ 4685 156
s 4636
spec 118 4687 264
spec 4684 4686 4688
spec 4669 4636 4689
+ 4687 1
= 4691 4686
spec 4646 1 264
+ 4629 1
= 4694 0
= 0 4639
= 4639 0
+ 2634 3418
+ 893 4698
+ 51 4699
+ 58 3416
+ 4700 4701
+ 4699 3416
= 4703 2638
+ 902 3428
+ 2634 4705
+ 4706 3427
= 4707 2665
+ 51 4706
+ 58 3427
+ 4709 4710
= 4711 2670
imp 4708 4712
imp 2849 4713
+ 905 3442
+ 902 4715
+ 4716 3441
= 4717 8
+ 51 4716
+ 58 3441
+ 4719 4720
= 4721 2687
imp 4718 4722
imp 2849 4723
all 4724
+ 2678 3457
+ 905 4726
+ 4727 3456
= 4728 8
+ 51 4727
+ 58 3456
+ 4730 4731
= 4732 215
imp 4729 4733
imp 2861 4734
all 4735
all 4736
+ 2697 4222
+ 2678 4738
+ 4739 105
= 4740 8
+ 51 4739
+ 4742 2869
= 4743 215
imp 4741 4744
imp 2861 4745
all 4746
all 4747
all 4748
spec 2885 4699 2898
spec 4749 3416 4750
spec 4737 54 4751
spec 4725 2638 4752
spec 4714 0 4753
mp 2849 4754 2904
+ 4698 3415
= 4756 2637
+ 4705 3426
= 4758 2664
+ 58 4705
+ 4760 3493
= 4761 2761
imp 4759 4762
imp 2655 4763
+ 4715 3440
= 4765 8
+ 58 4715
+ 4767 3501
= 4768 2687
imp 4766 4769
imp 2655 4770
all 4771
+ 4726 3455
= 4773 8
+ 58 4726
+ 4775 3510
= 4776 215
imp 4774 4777
imp 2692 4778
all 4779
all 4780
+ 4738 105
= 4782 8
+ 58 4738
+ 4784 2718
= 4785 215
imp 4783 4786
imp 2692 4787
all 4788
all 4789
all 4790
spec 2734 4698 2746
spec 4791 3415 4792
spec 4781 54 4793
spec 4772 2637 4794
spec 4764 8 4795
mp 2655 4796 2752
+ 3418 3414
= 4798 2636
+ 3428 3425
= 4800 2660
+ 58 3428
+ 4802 3538
= 4803 2807
imp 4801 4804
imp 2655 4805
+ 3442 3439
= 4807 8
+ 58 3442
+ 4809 3546
= 4810 2687
imp 4808 4811
imp 2655 4812
all 4813
+ 3457 3454
= 4815 8
+ 58 3457
+ 4817 3555
= 4818 215
imp 4816 4819
imp 2692 4820
all 4821
all 4822
+ 58 4222
+ 4824 2718
= 4825 215
imp 4304 4826
imp 2692 4827
all 4828
all 4829
all 4830
spec 2734 3418 2746
spec 4831 3414 4832
spec 4823 54 4833
spec 4814 2636 4834
spec 4806 20 4835
mp 2655 4836 2752
+ 3582 3581
= 4838 2851
imp 3580 4839
imp 2655 4840
= 4838 2687
imp 3587 4842
imp 2655 4843
all 4844
= 4838 215
imp 3587 4846
imp 2692 4847
all 4848
all 4849
spec 4338 54 4339
spec 4850 54 4851
spec 4845 2635 4852
spec 4841 105 4853
mp 2655 4854 2752
mp 3580 4855 3619
mp 4799 4837 4856
mp 4757 4797 4857
mp 4704 4755 4858
= 156 4701
= 4685 4700
+ 2647 4706
= 4638 4862
= 9 0
+ 4862 0
= 4639 4865
imp 4864 4866
imp 4863 4867
= 4653 8
= 139 0
= 4654 11
imp 4870 4871
imp 4869 4872
all 4873
+ 2607 205
= 4875 8
+ 4875 20
= 4877 11
imp 185 4878
imp 4876 4879
all 4880
all 4881
spec 192 4685 264
spec 4882 156 4883
spec 4874 4700 4884
spec 4868 4701 4885
= 4638 0
+ 4194 3204
+ 4101 3203
= 4889 4699
+ 4106 3209
= 4891 4706
+ 4200 3213
= 4893 4709
imp 4892 4894
imp 3081 4895
+ 4114 3219
= 4897 8
+ 4207 3223
= 4899 3087
imp 4898 4900
imp 3081 4901
all 4902
+ 4123 3230
= 4904 8
+ 4215 3234
= 4906 215
imp 4905 4907
imp 3092 4908
all 4909
all 4910
+ 4227 2718
= 4912 215
imp 4226 4913
imp 3092 4914
all 4915
all 4916
all 4917
spec 3112 4101 3113
spec 4918 3203 4919
spec 4911 1 4920
spec 4903 4699 4921
spec 4896 0 4922
mp 3081 4923 3119
+ 3419 2644
= 4925 4698
+ 3429 2658
= 4927 4705
+ 4146 3259
= 4929 4760
imp 4928 4930
imp 2655 4931
+ 3443 2676
= 4933 8
+ 4151 3265
= 4935 2687
imp 4934 4936
imp 2655 4937
all 4938
+ 3458 2695
= 4940 8
+ 4157 3272
= 4942 215
imp 4941 4943
imp 2692 4944
all 4945
all 4946
spec 4273 2644 4274
spec 4947 54 4948
spec 4939 4698 4949
spec 4932 8 4950
mp 2655 4951 2752
+ 3539 2804
= 4953 4802
imp 4283 4954
imp 2849 4955
+ 3547 2813
= 4957 2687
imp 4289 4958
imp 2849 4959
all 4960
+ 3556 2822
= 4962 215
imp 4296 4963
imp 2861 4964
all 4965
all 4966
+ 4305 2869
= 4968 215
imp 4304 4969
imp 2861 4970
all 4971
all 4972
all 4973
spec 2885 3418 2898
spec 4974 2643 4975
spec 4967 54 4976
spec 4961 3418 4977
spec 4956 20 4978
mp 2849 4979 2904
mp 4281 4980 4345
mp 4926 4952 4981
mp 4890 4924 4982
= 4638 4352
imp 3299 4984
imp 4351 4985
= 4653 11
imp 3304 4987
imp 4356 4988
all 4989
spec 4367 20 4368
spec 4990 4194 4991
spec 4986 3204 4992
mp 4349 4993 4501
mp 3295 4994 3405
subst 4887 4888 4700 4983 4995
mp 4861 4886 4996
= 507 0
+ 3417 2942
+ 3416 2941
= 5000 3416
+ 3427 2948
= 5002 3427
+ 3433 2951
= 5004 4710
imp 5003 5005
imp 2849 5006
+ 3441 2958
= 5008 8
+ 3447 2961
= 5010 2687
imp 5009 5011
imp 2849 5012
all 5013
+ 3456 2969
= 5015 8
+ 3462 2972
= 5017 215
imp 5016 5018
imp 2861 5019
all 5020
all 5021
spec 4139 2941 4140
spec 5022 54 5023
spec 5014 3416 5024
spec 5007 0 5025
mp 2849 5026 2904
+ 3415 2940
= 5028 3415
+ 3426 2947
= 5030 3426
+ 3493 3002
= 5032 3493
imp 5031 5033
imp 3081 5034
+ 3440 2957
= 5036 8
+ 3501 3009
= 5038 3087
imp 5037 5039
imp 3081 5040
all 5041
+ 3455 2968
= 5043 8
+ 3510 3017
= 5045 215
imp 5044 5046
imp 3092 5047
all 5048
all 5049
spec 3527 2940 3528
spec 5050 1 5051
spec 5042 3415 5052
spec 5035 8 5053
mp 3081 5054 3119
+ 3414 2643
= 5056 3414
+ 3425 2657
= 5058 3425
+ 3538 3044
= 5060 3538
imp 5059 5061
imp 3081 5062
+ 3439 2675
= 5064 8
+ 3546 3051
= 5066 3087
imp 5065 5067
imp 3081 5068
all 5069
+ 3454 2694
= 5071 8
+ 3555 3059
= 5073 215
imp 5072 5074
imp 3092 5075
all 5076
all 5077
spec 3572 2643 3573
spec 5078 1 5079
spec 5070 3414 5080
spec 5063 20 5081
mp 3081 5082 3119
+ 3581 2850
= 5084 3581
imp 2655 5085
imp 3081 5086
= 5084 3087
imp 3807 5088
imp 3081 5089
all 5090
= 5084 215
imp 3807 5092
imp 3092 5093
all 5094
all 5095
+ 3581 2718
= 5097 215
imp 3597 5098
imp 3092 5099
all 5100
all 5101
all 5102
spec 3112 54 3113
spec 5103 1 5104
spec 5096 1 5105
spec 5091 54 5106
spec 5087 105 5107
mp 3081 5108 3119
mp 2655 5109 2752
mp 5057 5083 5110
mp 5029 5055 5111
mp 5001 5027 5112
= 507 3628
imp 97 5114
imp 3627 5115
spec 3644 0 3645
spec 3643 3417 5117
spec 5116 2942 5118
mp 3625 5119 3692
mp 3126 5120 3199
subst 4998 4999 4701 5113 5121
spec 195 0 264
subst 4864 194 4701 5122 5123
mp 4860 4997 5124
subst 4697 4702 2639 4859 5125
refl 4686
law 5127
subst 4696 4686 2639 5126 5128
+ 51 2941
+ 2639 5130
+ 2638 2941
= 5132 2638
+ 2665 2948
= 5134 2665
+ 51 2948
+ 2670 5136
= 5137 2670
imp 5135 5138
imp 2655 5139
+ 905 2679
+ 902 5141
+ 5142 2958
= 5143 8
+ 58 5142
+ 51 2958
+ 5145 5146
= 5147 2687
imp 5144 5148
imp 2655 5149
all 5150
+ 2678 2698
+ 905 5152
+ 5153 2969
= 5154 8
+ 58 5153
+ 51 2969
+ 5156 5157
= 5158 215
imp 5155 5159
imp 2692 5160
all 5161
all 5162
+ 2697 3937
+ 2678 5164
+ 5165 105
= 5166 8
+ 58 5165
+ 5168 2718
= 5169 215
imp 5167 5170
imp 2692 5171
all 5172
all 5173
all 5174
spec 2734 2638 2746
spec 5175 2941 5176
spec 5163 54 5177
spec 5151 2638 5178
spec 5140 0 5179
mp 2655 5180 2752
+ 2637 2940
= 5182 2637
+ 2664 2947
= 5184 2664
+ 2761 3002
= 5186 2761
imp 5185 5187
imp 2655 5188
+ 5141 2957
= 5190 8
+ 58 5141
+ 5192 3009
= 5193 2687
imp 5191 5194
imp 2655 5195
all 5196
+ 5152 2968
= 5198 8
+ 58 5152
+ 5200 3017
= 5201 215
imp 5199 5202
imp 2692 5203
all 5204
all 5205
+ 5164 105
= 5207 8
+ 58 5164
+ 5209 2718
= 5210 215
imp 5208 5211
imp 2692 5212
all 5213
all 5214
all 5215
spec 2734 2637 2746
spec 5216 2940 5217
spec 5206 54 5218
spec 5197 2637 5219
spec 5189 8 5220
mp 2655 5221 2752
+ 2807 3044
= 5223 2807
imp 4001 5224
imp 2655 5225
+ 58 2679
+ 5227 3051
= 5228 2687
imp 4007 5229
imp 2655 5230
all 5231
+ 58 2698
+ 5233 3059
= 5234 215
imp 4014 5235
imp 2692 5236
all 5237
all 5238
+ 58 3937
+ 5240 2718
= 5241 215
imp 4022 5242
imp 2692 5243
all 5244
all 5245
all 5246
spec 2734 2636 2746
spec 5247 2643 5248
spec 5239 54 5249
spec 5232 2636 5250
spec 5226 20 5251
mp 2655 5252 2752
mp 3999 5253 4069
mp 5183 5222 5254
mp 5133 5181 5255
= 1 5130
= 4687 2639
+ 893 2665
= 4629 5259
= 1 0
+ 5259 0
= 4694 5262
imp 5261 5263
imp 5260 5264
= 4651 8
+ 4651 1
= 5267 11
imp 5261 5268
imp 5266 5269
all 5270
= 4672 8
+ 4672 20
= 5273 11
imp 185 5274
imp 5272 5275
all 5276
all 5277
spec 192 4687 264
spec 5278 1 5279
spec 5271 2639 5280
spec 5265 5130 5281
= 4629 0
+ 54 4636
+ 54 4628
= 5285 0
+ 58 4699
+ 3417 5287
+ 3416 4699
= 5289 2638
+ 3427 4706
= 5291 2665
+ 58 4706
+ 3433 5293
= 5294 2670
imp 5292 5295
imp 2849 5296
+ 3441 4716
= 5298 8
+ 58 4716
+ 3447 5300
= 5301 2687
imp 5299 5302
imp 2849 5303
all 5304
+ 3456 4727
= 5306 8
+ 58 4727
+ 3462 5308
= 5309 215
imp 5307 5310
imp 2861 5311
all 5312
all 5313
spec 4139 4699 4140
spec 5314 54 5315
spec 5305 2638 5316
spec 5297 0 5317
mp 2849 5318 2904
+ 3415 4698
= 5320 2637
+ 3426 4705
= 5322 2664
+ 3493 4760
= 5324 2761
imp 5323 5325
imp 2849 5326
+ 3440 4715
= 5328 8
+ 3501 4767
= 5330 2687
imp 5329 5331
imp 2849 5332
all 5333
+ 3455 4726
= 5335 8
+ 3510 4775
= 5337 215
imp 5336 5338
imp 2861 5339
all 5340
all 5341
spec 4170 4698 4171
spec 5342 54 5343
spec 5334 2637 5344
spec 5327 8 5345
mp 2849 5346 2904
+ 3538 4802
= 5348 2807
imp 3537 5349
imp 2849 5350
+ 3546 4809
= 5352 2687
imp 3545 5353
imp 2849 5354
all 5355
+ 3555 4817
= 5357 215
imp 3554 5358
imp 2861 5359
all 5360
all 5361
+ 3565 2869
= 5363 215
imp 3564 5364
imp 2861 5365
all 5366
all 5367
all 5368
spec 2885 3414 2898
spec 5369 3418 5370
spec 5362 54 5371
spec 5356 2636 5372
spec 5351 20 5373
mp 2849 5374 2904
mp 3535 5375 3620
mp 5321 5347 5376
mp 5290 5319 5377
= 4636 5287
= 4628 0
= 5285 3628
imp 5380 5381
imp 3627 5382
= 4650 0
+ 54 4650
= 5385 11
imp 5384 5386
imp 3632 5387
all 5388
spec 3644 4636 3645
spec 5389 3417 5390
spec 5383 5287 5391
mp 3625 5392 3692
+ 2646 3421
+ 2645 3420
= 5395 4699
+ 2659 3430
= 5397 4706
+ 2667 3434
= 5399 5293
imp 5398 5400
imp 2655 5401
+ 2677 3444
= 5403 8
+ 2684 3448
= 5405 2687
imp 5404 5406
imp 2655 5407
all 5408
+ 2696 3459
= 5410 8
+ 2703 3463
= 5412 215
imp 5411 5413
imp 2692 5414
all 5415
all 5416
spec 2725 3420 2747
spec 5417 54 5418
spec 5409 4699 5419
spec 5402 0 5420
mp 2655 5421 2752
+ 2644 3419
= 5423 4698
+ 2658 3429
= 5425 4705
+ 2758 3494
= 5427 4760
imp 5426 5428
imp 2655 5429
+ 2676 3443
= 5431 8
+ 2767 3502
= 5433 2687
imp 5432 5434
imp 2655 5435
all 5436
+ 2695 3458
= 5438 8
+ 2776 3511
= 5440 215
imp 5439 5441
imp 2692 5442
all 5443
all 5444
spec 2793 3419 2794
spec 5445 54 5446
spec 5437 4698 5447
spec 5430 8 5448
mp 2655 5449 2752
+ 2804 3539
= 5451 4802
imp 4433 5452
imp 2655 5453
+ 2813 3547
= 5455 2687
imp 4439 5456
imp 2655 5457
all 5458
+ 2822 3556
= 5460 215
imp 4446 5461
imp 2692 5462
all 5463
all 5464
spec 2839 3418 2840
spec 5465 54 5466
spec 5459 3418 5467
spec 5454 20 5468
mp 2655 5469 2752
mp 4431 5470 4485
mp 5424 5450 5471
mp 5396 5422 5472
= 4635 2646
= 4627 2913
= 4628 2916
imp 570 5476
imp 5475 5477
= 4649 8
= 4650 11
imp 3633 5480
imp 5479 5481
all 5482
= 4670 8
+ 4670 20
= 5485 11
imp 185 5486
imp 5484 5487
all 5488
all 5489
spec 192 4635 264
spec 5490 239 5491
spec 5483 2646 5492
spec 5478 3421 5493
= 4627 0
+ 2646 5130
+ 2645 2941
= 5497 2645
+ 2659 2948
= 5499 2659
+ 2667 5136
= 5501 2667
imp 5500 5502
imp 2655 5503
+ 2677 2958
= 5505 8
+ 2684 5146
= 5507 2687
imp 5506 5508
imp 2655 5509
all 5510
+ 2696 2969
= 5512 8
+ 2703 5157
= 5514 215
imp 5513 5515
imp 2692 5516
all 5517
all 5518
spec 2725 2941 2747
spec 5519 54 5520
spec 5511 2645 5521
spec 5504 0 5522
mp 2655 5523 2752
+ 2644 2940
= 5525 2644
+ 2658 2947
= 5527 2658
+ 2758 3002
= 5529 2758
imp 5528 5530
imp 2655 5531
+ 2676 2957
= 5533 8
+ 2767 3009
= 5535 2687
imp 5534 5536
imp 2655 5537
all 5538
+ 2695 2968
= 5540 8
+ 2776 3017
= 5542 215
imp 5541 5543
imp 2692 5544
all 5545
all 5546
spec 2793 2940 2794
spec 5547 54 5548
spec 5539 2644 5549
spec 5532 8 5550
mp 2655 5551 2752
+ 2804 3044
= 5553 2804
imp 3043 5554
imp 2655 5555
+ 2813 3051
= 5557 2687
imp 3050 5558
imp 2655 5559
all 5560
+ 2822 3059
= 5562 215
imp 3058 5563
imp 2692 5564
all 5565
all 5566
spec 2839 2643 2840
spec 5567 54 5568
spec 5561 2643 5569
spec 5556 20 5570
mp 2655 5571 2752
mp 3041 5572 3121
mp 5526 5552 5573
mp 5498 5524 5574
= 4627 2916
imp 5261 5576
imp 2914 5577
= 4649 11
imp 5261 5579
imp 2920 5580
all 5581
spec 2934 1 2935
spec 5582 2646 5583
spec 5578 5130 5584
mp 2912 5585 3409
= 1 2941
= 1 3651
imp 5261 5588
spec 201 1 3654
spec 5589 2941 5590
= 1 2940
= 1 198
imp 5261 5593
spec 3663 1 3664
spec 5594 2940 5595
= 1 2643
= 1 3660
imp 5261 5598
spec 3673 1 3674
spec 5599 2643 5600
= 1 1
= 1 3670
imp 5261 5603
spec 3683 1 3684
spec 5604 1 5605
refl 1
law 5607
mp 5602 5606 5608
mp 5597 5601 5609
mp 5592 5596 5610
mp 5587 5591 5611
mp 5257 5586 5612
subst 5495 5496 2646 5575 5613
mp 5474 5494 5614
mp 3624 5615 3894
subst 5380 5394 5287 5473 5616
mp 5379 5393 5617
subst 5286 5288 2639 5378 5618
spec 195 4636 264
subst 5283 5284 2639 5619 5620
mp 5258 5282 5621
mp 5257 5622 5612
subst 4695 5131 2639 5256 5623
subst 4695 2639 4686 5129 5624
mp 4692 4693 5625
intro 5626
mp 4648 4690 5627
+ 4638 0
= 5629 4627
imp 5630 92
all 5631
imp 5632 92
+ 4653 0
= 5634 4649
imp 5635 92
all 5636
imp 5637 92
+ 4649 8
= 4659 5639
imp 5640 92
all 5641
imp 5642 92
imp 175 5643
imp 5638 5644
+ 4875 0
= 5646 4670
imp 5647 92
all 5648
imp 5649 92
+ 4877 0
+ 4670 8
= 5651 5652
imp 5653 92
all 5654
imp 5655 92
imp 101 5656
imp 5650 5657
all 5658
+ 205 2514
+ 5660 204
+ 5661 0
= 5662 105
imp 5663 92
all 5664
imp 5665 92
+ 5661 20
+ 5667 0
= 5668 128
imp 5669 92
all 5670
imp 5671 92
imp 101 5672
imp 5666 5673
all 5674
all 5675
spec 137 4685 264
spec 5676 4635 5677
spec 5659 156 5678
spec 5645 239 5679
= 106 1
imp 5681 92
all 5682
imp 5683 92
+ 2562 0
= 5685 2574
imp 5686 92
all 5687
imp 5688 92
+ 2585 0
= 5690 2590
imp 5691 92
all 5692
imp 5693 92
= 121 8
imp 5695 92
all 5696
imp 5697 92
+ 2590 8
= 5634 5699
imp 5700 92
all 5701
imp 5702 92
imp 5698 5703
imp 5694 5704
+ 2607 0
= 5706 2927
imp 5707 92
all 5708
imp 5709 92
+ 4362 0
+ 2927 8
= 5711 5712
imp 5713 92
all 5714
imp 5715 92
imp 101 5716
imp 5710 5717
all 5718
+ 5660 0
= 5720 105
imp 5721 92
all 5722
imp 5723 92
+ 5660 20
+ 5725 0
= 5726 128
imp 5727 92
all 5728
imp 5729 92
imp 101 5730
imp 5724 5731
all 5732
all 5733
spec 137 2570 264
spec 5734 2622 5735
spec 5719 20 5736
spec 5705 1 5737
= 2530 2573
imp 5739 92
all 5740
imp 5741 92
+ 244 0
= 5743 8
imp 5744 92
all 5745
imp 5746 92
= 5690 21
imp 5748 92
all 5749
imp 5750 92
imp 5747 5751
imp 110 5752
= 650 105
imp 5754 92
all 5755
imp 5756 92
+ 205 20
+ 5758 0
= 5759 128
imp 5760 92
all 5761
imp 5762 92
imp 101 5763
imp 5757 5764
all 5765
all 5766
spec 137 8 264
spec 5767 0 5768
spec 135 239 5769
spec 5753 2513 5770
imp 185 114
spec 103 8 264
spec 5772 0 5773
refl 0
law 5775
subst 2504 0 8 264 5776
mp 97 5774 5777
mp 101 5771 5778
= 239 2513
imp 570 5747
spec 103 239 264
spec 5781 2513 5782
= 0 2573
refl 2513
law 5785
subst 5784 2513 239 264 5786
mp 5780 5783 5787
mp 5742 5779 5788
mp 5689 5738 5789
imp 3299 5698
spec 103 20 264
spec 5791 1 5792
mp 2499 5793 264
mp 5684 5790 5794
mp 5633 5680 5795
mp 4623 5796 264
mp 4644 5628 5797
mp 4634 4637 5798
intro 5799
mp 4624 4626 5800
mp 2534 4619 5801
intro 5802
intro 5803
intro 5804
gen 5805
gen 5806
gen 5807
gen 5808
spec 2529 120 5809
spec 2521 8 5810
spec 2512 2490 5811
spec 2503 240 5812
mp 2491 5813 264
mp 2494 5814 264
mp 2492 5815 264
intro 5816
* 241 0
= 276 5818
= 0 105
refl 20
law 5821
subst 5820 20 237 264 5822
subst 5819 237 20 5823 1081
mp 2491 5817 5824
mp 242 2489 5825
intro 5826
= 194 20
= 0 275
refl 237
law 5830
subst 5829 237 194 1074 5831
= 0 507
refl 194
law 5834
subst 5833 194 20 264 5835
subst 3299 194 237 5832 5836
intro 5837
imp 2499 92
= 194 105
imp 5840 92
all 5841
imp 5842 92
imp 5843 5828
= 106 54
imp 5845 92
all 5846
imp 5847 92
imp 5848 154
imp 5849 92
imp 5844 5850
mp 5844 264 264
intro 5852
intro 5853
mp 5851 264 5854
intro 5855
dne 5856
mp 5843 5857 264
intro 5858
= 194 8
imp 5860 92
all 5861
imp 5862 92
imp 5863 5863
= 10 54
imp 5865 92
all 5866
imp 5867 92
imp 5868 92
spec 234 54 4625
s 275
+ 5871 0
= 5872 275
imp 5873 92
all 5874
imp 5875 92
spec 152 237 264
+ 54 9
+ 5878 0
= 5879 275
imp 5880 92
all 5881
imp 5882 92
= 5872 5878
imp 5884 92
all 5885
imp 5886 92
+ 20 54
s 5888
+ 5889 0
+ 54 139
= 5890 5891
imp 5892 92
all 5893
imp 5894 92
+ 5891 0
= 5896 8
imp 5897 92
all 5898
imp 5899 92
= 5890 8
imp 5901 92
all 5902
imp 5903 92
imp 5900 5904
imp 5895 5905
s 571
+ 5907 0
= 5908 20
imp 5909 92
all 5910
imp 5911 92
= 5908 8
imp 5913 92
all 5914
imp 5915 92
imp 101 5916
imp 5912 5917
all 5918
+ 54 156
s 237
spec 118 5921 264
spec 5919 5920 5922
spec 5906 237 5923
+ 5921 1
= 5925 5920
spec 5885 1 264
+ 5871 1
= 5928 0
= 0 5878
= 5878 0
spec 3586 0 3608
mp 2849 5932 2904
mp 3580 5933 3619
= 156 3582
= 54 3581
+ 2647 54
= 54 5937
+ 5937 0
= 5878 5939
imp 4864 5940
imp 5938 5941
= 5891 11
imp 4870 5943
imp 3632 5944
all 5945
spec 3644 156 3645
spec 5946 3581 5947
spec 5942 3582 5948
= 2654 0
spec 5087 0 5107
mp 3081 5951 3119
mp 2655 5952 2752
= 1 2850
= 2654 5939
imp 5261 5955
imp 5938 5956
= 2654 11
imp 5261 5958
imp 3632 5959
all 5960
spec 3644 1 3645
spec 5961 3581 5962
spec 5957 2850 5963
spec 3653 54 3655
mp 3677 5965 3688
mp 5936 5964 5966
spec 5589 1 5590
mp 5602 5968 5608
mp 5954 5967 5969
subst 5950 5084 3581 5953 5970
spec 195 1 264
subst 3650 2654 3581 5971 5972
mp 5936 5949 5973
spec 3806 0 3819
mp 2849 5975 2904
mp 2655 5976 2752
= 0 3802
= 507 5939
imp 97 5979
imp 5938 5980
spec 3643 3581 5117
spec 5981 3802 5982
mp 5936 5983 5966
+ 893 1
= 0 5985
= 5985 0
= 5985 2
refl 3802
law 5989
subst 5988 58 0 938 5990
subst 5987 2 0 3146 5991
subst 5986 3802 0 5992 5990
mp 5978 5984 5993
subst 4998 3803 3582 5977 5994
subst 4864 194 3582 5995 5123
mp 5935 5974 5996
subst 5931 3583 2851 5934 5997
refl 5920
law 5999
subst 5930 5920 2851 5998 6000
spec 4042 0 4065
mp 2655 6002 2752
mp 4038 6003 4068
= 5921 2851
+ 893 2635
= 5871 6006
+ 6006 0
= 5928 6008
imp 5261 6009
imp 6007 6010
= 5889 8
+ 5889 1
= 6013 11
imp 5261 6014
imp 6012 6015
all 6016
= 5907 8
+ 5907 20
= 6019 11
imp 185 6020
imp 6018 6021
all 6022
all 6023
spec 192 5921 264
spec 6024 1 6025
spec 6017 2851 6026
spec 6011 2850 6027
= 5871 0
+ 54 237
+ 54 275
= 6031 0
= 237 3582
= 275 0
= 6031 5939
imp 6034 6035
imp 5938 6036
= 5888 0
+ 54 5888
= 6039 11
imp 6038 6040
imp 3632 6041
all 6042
spec 3644 237 3645
spec 6043 3581 6044
spec 6037 3582 6045
mp 5936 6046 5966
+ 3802 3581
= 6048 3582
imp 2849 6049
imp 2655 6050
= 6048 2687
imp 4470 6052
imp 2655 6053
all 6054
= 6048 215
imp 4470 6056
imp 2692 6057
all 6058
all 6059
+ 3802 2718
= 6061 215
imp 2868 6062
imp 2692 6063
all 6064
all 6065
all 6066
spec 2734 1 2746
spec 6067 54 6068
spec 6060 54 6069
spec 6055 54 6070
spec 6051 0 6071
mp 2655 6072 2752
mp 2849 6073 2904
= 8 5985
+ 5985 0
= 275 6076
imp 3650 6077
imp 6075 6078
= 5888 11
imp 3650 6080
imp 40 6081
all 6082
spec 191 54 3139
spec 6083 3802 6084
spec 6079 3581 6085
mp 5978 6086 5993
mp 5936 6087 5966
subst 6034 6048 3582 6074 6088
mp 6033 6047 6089
subst 6032 3583 2851 5934 6090
spec 195 237 264
subst 6029 6030 2851 6091 6092
mp 6005 6028 6093
mp 5954 6094 5969
subst 5929 4039 2851 6004 6095
subst 5929 2851 5920 6001 6096
mp 5926 5927 6097
intro 6098
mp 5887 5924 6099
imp 5828 92
all 6101
imp 6102 92
= 5896 21
imp 6104 92
all 6105
imp 6106 92
imp 175 6107
imp 6103 6108
+ 3639 0
= 6110 128
imp 6111 92
all 6112
imp 6113 92
imp 101 6114
imp 5843 6115
all 6116
all 6117
spec 137 54 264
spec 6118 0 6119
spec 6117 156 6120
spec 6109 54 6121
mp 5863 6122 264
mp 5868 6123 264
mp 5883 6100 6124
mp 5876 5877 6125
intro 6126
mp 5869 5870 6127
intro 6128
gen 6129
spec 5864 20 6130
mp 5843 6131 264
mp 5843 5859 6132
intro 6133
imp 5684 92
imp 5698 92
= 10 120
imp 6137 92
all 6138
imp 6139 92
imp 6136 6140
spec 231 20 264
spec 6141 1 6142
= 11 1
imp 6144 92
all 6145
imp 6146 92
imp 6147 154
spec 181 1 2539
imp 5863 92
imp 6150 6147
spec 235 1 264
spec 6151 0 6152
s 3321
+ 6154 0
= 6155 3321
imp 6156 92
all 6157
imp 6158 92
spec 152 5 264
+ 275 0
= 6161 3321
imp 6162 92
all 6163
imp 6164 92
= 6155 275
imp 6166 92
all 6167
imp 6168 92
s 3359
+ 6170 0
= 6171 5888
imp 6172 92
all 6173
imp 6174 92
+ 5888 0
= 6176 8
imp 6177 92
all 6178
imp 6179 92
= 6171 8
imp 6181 92
all 6182
imp 6183 92
imp 6180 6184
imp 6175 6185
s 2867
+ 6187 0
= 6188 20
imp 6189 92
all 6190
imp 6191 92
= 6188 8
imp 6193 92
all 6194
imp 6195 92
imp 101 6196
imp 6192 6197
all 6198
s 5
spec 118 6200 264
spec 6199 237 6201
spec 6186 5 6202
+ 6200 1
= 6204 237
spec 6167 1 264
+ 6154 1
= 6207 0
mp 5936 6087 5973
subst 6034 6048 3582 6074 6209
subst 5829 237 3582 6210 5831
spec 4322 0 4342
mp 2655 6212 2752
mp 2655 6213 2752
= 6200 3582
+ 893 54
= 6154 6216
+ 6216 0
= 6207 6218
imp 5261 6219
imp 6217 6220
= 6170 8
+ 6170 1
= 6223 11
imp 5261 6224
imp 6222 6225
all 6226
= 6187 8
+ 6187 20
= 6229 11
imp 185 6230
imp 6228 6231
all 6232
all 6233
spec 192 6200 264
spec 6234 1 6235
spec 6227 3582 6236
spec 6221 2850 6237
= 6154 0
+ 54 5
+ 54 3321
= 6241 0
= 5 3802
= 3321 0
= 6241 5939
imp 6244 6245
imp 5938 6246
= 3359 0
+ 54 3359
= 6249 11
imp 6248 6250
imp 3632 6251
all 6252
spec 3644 5 3645
spec 6253 3581 6254
spec 6247 3802 6255
mp 5936 6256 5966
+ 2850 3802
= 6258 3802
imp 3081 6259
imp 2849 6260
= 6258 2687
imp 3086 6262
imp 2849 6263
all 6264
= 6258 215
imp 3086 6266
imp 2861 6267
all 6268
all 6269
spec 2876 1 2899
spec 6270 54 6271
spec 6265 1 6272
spec 6261 0 6273
mp 2849 6274 2904
mp 3081 6275 3119
+ 2647 1
= 1 6277
+ 6277 0
= 3321 6279
imp 97 6280
imp 6278 6281
= 1 8
= 3359 11
imp 185 6284
imp 6283 6285
all 6286
all 6287
spec 192 1 264
spec 6288 0 6289
spec 6287 2850 6290
spec 6282 3802 6291
mp 5954 6292 5969
mp 5978 6293 5993
subst 6244 6258 3802 6276 6294
mp 6243 6257 6295
subst 6242 3803 3582 5977 6296
spec 195 5 264
subst 6239 6240 3582 6297 6298
mp 6215 6238 6299
mp 5954 6300 5969
subst 6208 4319 3582 6214 6301
subst 6208 3582 237 6211 6302
mp 6205 6206 6303
intro 6304
mp 6169 6203 6305
= 28 1
imp 6307 92
all 6308
imp 6309 92
= 6176 3321
imp 6311 92
all 6312
imp 6313 92
imp 5863 6314
imp 6310 6315
= 4591 3321
imp 6317 92
all 6318
imp 6319 92
imp 101 6320
imp 5684 6321
all 6322
spec 136 1 4600
spec 6323 54 6324
spec 6316 0 6325
mp 6147 6326 264
mp 5863 6327 264
mp 6165 6306 6328
mp 6159 6160 6329
intro 6330
mp 6150 6153 6331
mp 6147 6149 6332
= 10 1
imp 6334 92
all 6335
imp 6336 92
imp 6337 92
spec 234 1 4625
= 194 1
imp 6340 92
all 6341
imp 6342 92
spec 152 1 264
= 194 9
imp 6345 92
all 6346
imp 6347 92
= 194 139
imp 6349 92
all 6350
imp 6351 92
imp 175 5863
imp 6352 6353
imp 101 5863
imp 6103 6355
all 6356
spec 118 54 264
spec 6357 156 6358
spec 6354 1 6359
= 194 156
spec 6346 0 264
= 0 9
refl 156
law 6364
subst 6363 156 3582 5996 6365
mp 5936 5983 5973
mp 5978 6367 5993
subst 4998 3803 3582 5977 6368
subst 4998 3582 156 6366 6369
mp 6361 6362 6370
intro 6371
mp 6348 6360 6372
mp 6337 6373 264
mp 6343 6344 6374
intro 6375
mp 6338 6339 6376
mp 95 6333 6377
intro 6378
gen 6379
spec 6148 20 6380
mp 5684 6381 264
mp 2499 264 6382
intro 6383
mp 6135 6143 6384
mp 5843 6134 6385
intro 6386
* 239 1
= 2490 6388
= 6388 1
= 45 244
* 241 1
= 0 6392
= 6392 1
imp 6394 92
imp 6393 6395
imp 2499 6396
imp 6391 6397
= 16 1635
* 244 1
= 0 6400
= 6400 1
imp 6402 92
imp 6401 6403
imp 2492 6404
imp 6399 6405
all 6406
= 16 139
* 1635 1
= 0 6409
= 6409 1
imp 6411 92
imp 6410 6412
imp 2492 6413
imp 6408 6414
all 6415
all 6416
imp 2507 92
imp 5820 6418
imp 2492 6419
imp 6408 6420
all 6421
all 6422
all 6423
+ 2513 1
+ 6425 120
+ 6426 1
s 6427
+ 6428 0
= 6429 6427
imp 6430 92
all 6431
imp 6432 92
+ 16 1
+ 6434 105
+ 6435 1
spec 152 6436 264
+ 239 20
+ 6438 8
+ 6439 120
+ 6440 0
= 6441 6427
imp 6442 92
all 6443
imp 6444 92
= 6429 6440
imp 6446 92
all 6447
imp 6448 92
+ 2573 1
+ 6450 205
+ 6451 1
s 6452
+ 6453 0
+ 241 105
+ 6455 20
+ 6456 205
= 6454 6457
imp 6458 92
all 6459
imp 6460 92
+ 6457 0
= 6462 8
imp 6463 92
all 6464
imp 6465 92
= 6454 8
imp 6467 92
all 6468
imp 6469 92
imp 6466 6470
imp 6461 6471
+ 2589 1
+ 6473 204
+ 6474 1
s 6475
+ 6476 0
= 6477 20
imp 6478 92
all 6479
imp 6480 92
= 6477 8
imp 6482 92
all 6483
imp 6484 92
imp 101 6485
imp 6481 6486
all 6487
+ 139 8
+ 6489 0
+ 6490 105
s 6436
spec 118 6492 264
spec 6488 6491 6493
spec 6472 6436 6494
+ 6492 20
= 6496 6491
spec 6447 20 264
+ 6428 105
= 6499 0
= 0 6440
= 6440 0
+ 2634 3414
+ 893 6503
+ 58 6504
+ 6505 3698
+ 6504 3697
= 6507 4699
+ 902 3425
+ 2634 6509
+ 6510 3704
= 6511 4706
+ 58 6510
+ 6513 3707
= 6514 5293
imp 6512 6515
imp 2655 6516
+ 905 3439
+ 902 6518
+ 6519 3714
= 6520 8
+ 58 6519
+ 6522 3717
= 6523 2687
imp 6521 6524
imp 2655 6525
all 6526
+ 2678 3454
+ 905 6528
+ 6529 3725
= 6530 8
+ 58 6529
+ 6532 3728
= 6533 215
imp 6531 6534
imp 2692 6535
all 6536
all 6537
+ 2697 3470
+ 2678 6539
+ 6540 105
= 6541 8
+ 58 6540
+ 6543 2718
= 6544 215
imp 6542 6545
imp 2692 6546
all 6547
all 6548
all 6549
spec 2734 6504 2746
spec 6550 3697 6551
spec 6538 54 6552
spec 6527 4699 6553
spec 6517 0 6554
mp 2655 6555 2752
+ 6503 3696
= 6557 4698
+ 6509 3703
= 6559 4705
+ 58 6509
+ 6561 3744
= 6562 4760
imp 6560 6563
imp 2655 6564
+ 6518 3713
= 6566 8
+ 58 6518
+ 6568 3751
= 6569 2687
imp 6567 6570
imp 2655 6571
all 6572
+ 6528 3724
= 6574 8
+ 58 6528
+ 6576 3759
= 6577 215
imp 6575 6578
imp 2692 6579
all 6580
all 6581
+ 6539 105
= 6583 8
+ 58 6539
+ 6585 2718
= 6586 215
imp 6584 6587
imp 2692 6588
all 6589
all 6590
all 6591
spec 2734 6503 2746
spec 6592 3696 6593
spec 6582 54 6594
spec 6573 4698 6595
spec 6565 8 6596
mp 2655 6597 2752
+ 58 3425
+ 6599 3775
= 6600 4802
imp 3774 6601
imp 2655 6602
+ 58 3439
+ 6604 3782
= 6605 2687
imp 3781 6606
imp 2655 6607
all 6608
+ 58 3454
+ 6610 3790
= 6611 215
imp 3789 6612
imp 2692 6613
all 6614
all 6615
+ 58 3470
+ 6617 2718
= 6618 215
imp 3564 6619
imp 2692 6620
all 6621
all 6622
all 6623
spec 2734 3414 2746
spec 6624 3695 6625
spec 6616 54 6626
spec 6609 3418 6627
spec 6603 20 6628
mp 2655 6629 2752
mp 3772 6630 3822
mp 6558 6598 6631
mp 6508 6556 6632
= 6490 6505
+ 893 6510
= 6439 6635
+ 6635 0
= 6440 6637
imp 3304 6638
imp 6636 6639
= 6456 8
= 6457 11
imp 3830 6642
imp 6641 6643
all 6644
+ 244 120
+ 6646 105
= 6647 8
+ 6647 20
= 6649 11
imp 185 6650
imp 6648 6651
all 6652
all 6653
spec 192 6490 264
spec 6654 105 6655
spec 6645 6505 6656
spec 6640 3698 6657
= 6439 0
+ 51 6504
+ 6660 2942
+ 6504 2941
= 6662 6504
+ 6510 2948
= 6664 6510
+ 51 6510
+ 6666 2951
= 6667 6513
imp 6665 6668
imp 2849 6669
+ 6519 2958
= 6671 8
+ 51 6519
+ 6673 2961
= 6674 2687
imp 6672 6675
imp 2849 6676
all 6677
+ 6529 2969
= 6679 8
+ 51 6529
+ 6681 2972
= 6682 215
imp 6680 6683
imp 2861 6684
all 6685
all 6686
+ 51 6540
+ 6688 2869
= 6689 215
imp 6542 6690
imp 2861 6691
all 6692
all 6693
all 6694
spec 2885 6504 2898
spec 6695 2941 6696
spec 6687 54 6697
spec 6678 6504 6698
spec 6670 0 6699
mp 2849 6700 2904
+ 6503 2940
= 6702 6503
+ 6509 2947
= 6704 6509
+ 6561 3002
= 6706 6561
imp 6705 6707
imp 2655 6708
+ 6518 2957
= 6710 8
+ 6568 3009
= 6712 2687
imp 6711 6713
imp 2655 6714
all 6715
+ 6528 2968
= 6717 8
+ 6576 3017
= 6719 215
imp 6718 6720
imp 2692 6721
all 6722
all 6723
spec 6592 2940 6593
spec 6724 54 6725
spec 6716 6503 6726
spec 6709 8 6727
mp 2655 6728 2752
+ 6599 3044
= 6730 6599
imp 5059 6731
imp 2655 6732
+ 6604 3051
= 6734 2687
imp 5065 6735
imp 2655 6736
all 6737
+ 6610 3059
= 6739 215
imp 5072 6740
imp 2692 6741
all 6742
all 6743
spec 6624 2643 6625
spec 6744 54 6745
spec 6738 3414 6746
spec 6733 20 6747
mp 2655 6748 2752
mp 5057 6749 5110
mp 6703 6729 6750
mp 6663 6701 6751
= 6489 6660
+ 2647 6510
= 6438 6754
+ 6754 0
= 6439 6756
imp 97 6757
imp 6755 6758
= 6455 8
= 6456 11
imp 185 6761
imp 6760 6762
all 6763
= 6646 8
+ 6646 20
= 6766 11
imp 185 6767
imp 6765 6768
all 6769
all 6770
spec 192 6489 264
spec 6771 0 6772
spec 6764 6660 6773
spec 6759 2942 6774
= 6438 0
+ 2647 6503
+ 51 6777
+ 6778 3202
+ 6777 3201
= 6780 6504
+ 197 6509
+ 6782 3208
= 6783 6510
+ 51 6782
+ 6785 3212
= 6786 6666
imp 6784 6787
imp 3081 6788
+ 2642 6518
+ 6790 3218
= 6791 8
+ 51 6790
+ 6793 3222
= 6794 3087
imp 6792 6795
imp 3081 6796
all 6797
+ 2656 6528
+ 6799 3229
= 6800 8
+ 51 6799
+ 6802 3233
= 6803 215
imp 6801 6804
imp 3092 6805
all 6806
all 6807
+ 2674 6539
+ 6809 105
= 6810 8
+ 51 6809
+ 6812 2718
= 6813 215
imp 6811 6814
imp 3092 6815
all 6816
all 6817
all 6818
spec 3112 6777 3113
spec 6819 3201 6820
spec 6808 1 6821
spec 6798 6504 6822
spec 6789 0 6823
mp 3081 6824 3119
+ 51 6509
+ 6826 3258
= 6827 6561
imp 6705 6828
imp 2849 6829
+ 51 6518
+ 6831 3264
= 6832 2687
imp 6711 6833
imp 2849 6834
all 6835
+ 51 6528
+ 6837 3271
= 6838 215
imp 6718 6839
imp 2861 6840
all 6841
all 6842
+ 51 6539
+ 6844 2869
= 6845 215
imp 6584 6846
imp 2861 6847
all 6848
all 6849
all 6850
spec 2885 6503 2898
spec 6851 2940 6852
spec 6843 54 6853
spec 6836 6503 6854
spec 6830 8 6855
mp 2849 6856 2904
mp 6703 6857 6750
mp 6781 6825 6858
= 139 6778
+ 2647 6782
= 239 6861
+ 6861 0
= 6438 6863
imp 185 6864
imp 6862 6865
= 241 8
= 6455 11
imp 3299 6868
imp 6867 6869
all 6870
= 244 8
+ 244 20
= 6873 11
imp 185 6874
imp 6872 6875
all 6876
all 6877
spec 192 139 264
spec 6878 8 6879
spec 6871 6778 6880
spec 6866 3202 6881
= 239 0
= 520 0
+ 3417 3204
+ 3416 3203
= 6886 6777
+ 3427 3209
= 6888 6782
+ 3433 3213
= 6890 6785
imp 6889 6891
imp 3081 6892
+ 3441 3219
= 6894 8
+ 3447 3223
= 6896 3087
imp 6895 6897
imp 3081 6898
all 6899
+ 3456 3230
= 6901 8
+ 3462 3234
= 6903 215
imp 6902 6904
imp 3092 6905
all 6906
all 6907
spec 3482 3203 3483
spec 6908 1 6909
spec 6900 6777 6910
spec 6893 0 6911
mp 3081 6912 3119
+ 3415 2644
= 6914 6503
+ 3426 2658
= 6916 6509
+ 3493 3259
= 6918 6826
imp 6917 6919
imp 3081 6920
+ 3440 2676
= 6922 8
+ 3501 3265
= 6924 3087
imp 6923 6925
imp 3081 6926
all 6927
+ 3455 2695
= 6929 8
+ 3510 3272
= 6931 215
imp 6930 6932
imp 3092 6933
all 6934
all 6935
spec 3527 2644 3528
spec 6936 1 6937
spec 6928 6503 6938
spec 6921 8 6939
mp 3081 6940 3119
+ 3538 2804
= 6942 6599
imp 5059 6943
imp 2849 6944
+ 3546 2813
= 6946 2687
imp 5065 6947
imp 2849 6948
all 6949
+ 3555 2822
= 6951 215
imp 5072 6952
imp 2861 6953
all 6954
all 6955
spec 5369 2643 5370
spec 6956 54 6957
spec 6950 3414 6958
spec 6945 20 6959
mp 2849 6960 2904
mp 5057 6961 5110
mp 6915 6941 6962
mp 6887 6913 6963
= 520 3628
imp 3299 6965
imp 3627 6966
= 522 11
imp 3304 6968
imp 3632 6969
all 6970
spec 3644 20 3645
spec 6971 3417 6972
spec 6967 3204 6973
mp 3625 6974 3692
mp 3295 6975 3405
subst 6884 6885 6778 6964 6976
spec 195 20 264
subst 6883 3639 6778 6977 6978
mp 6860 6882 6979
mp 3296 6980 3354
subst 6776 6779 6660 6859 6981
mp 6753 6775 6982
mp 3126 6983 3199
subst 6659 6661 6505 6752 6984
mp 6634 6658 6985
mp 3826 6986 3890
subst 6502 6506 5287 6633 6987
refl 6491
law 6989
subst 6501 6491 5287 6988 6990
+ 4102 3204
+ 4109 3213
= 6993 5293
imp 4892 6994
imp 2655 6995
+ 4117 3223
= 6997 2687
imp 4898 6998
imp 2655 6999
all 7000
+ 4126 3234
= 7002 215
imp 4905 7003
imp 2692 7004
all 7005
all 7006
+ 58 4224
+ 7008 2718
= 7009 215
imp 4226 7010
imp 2692 7011
all 7012
all 7013
all 7014
spec 2734 4101 2746
spec 7015 3203 7016
spec 7007 54 7017
spec 7001 4699 7018
spec 6996 0 7019
mp 2655 7020 2752
mp 4890 7021 4982
= 6492 4102
+ 893 4106
= 6428 7024
+ 7024 0
= 6499 7026
imp 3299 7027
imp 7025 7028
= 6453 8
+ 6453 120
= 7031 11
imp 3304 7032
imp 7030 7033
all 7034
= 6476 8
+ 6476 20
= 7037 11
imp 185 7038
imp 7036 7039
all 7040
all 7041
spec 192 6492 264
spec 7042 20 7043
spec 7035 4102 7044
spec 7029 3204 7045
= 6428 0
+ 54 6436
+ 54 6427
= 7049 0
+ 893 3696
+ 58 7051
+ 3417 7052
+ 3416 7051
= 7054 4101
+ 2634 3703
+ 3427 7056
= 7057 4106
+ 58 7056
+ 3433 7059
= 7060 4109
imp 7058 7061
imp 2849 7062
+ 902 3713
+ 3441 7064
= 7065 8
+ 58 7064
+ 3447 7067
= 7068 2687
imp 7066 7069
imp 2849 7070
all 7071
+ 905 3724
+ 3456 7073
= 7074 8
+ 58 7073
+ 3462 7076
= 7077 215
imp 7075 7078
imp 2861 7079
all 7080
all 7081
spec 4139 7051 4140
spec 7082 54 7083
spec 7072 4101 7084
spec 7063 0 7085
mp 2849 7086 2904
+ 58 3703
+ 3493 7088
= 7089 4146
imp 3743 7090
imp 2849 7091
+ 58 3713
+ 3501 7093
= 7094 2687
imp 3750 7095
imp 2849 7096
all 7097
+ 58 3724
+ 3510 7099
= 7100 215
imp 3758 7101
imp 2861 7102
all 7103
all 7104
spec 4170 3696 4171
spec 7105 54 7106
spec 7098 3419 7107
spec 7092 8 7108
mp 2849 7109 2904
mp 3741 7110 3823
mp 7055 7087 7111
= 6436 7052
= 6427 0
= 7049 3628
imp 7114 7115
imp 3627 7116
= 6452 0
+ 54 6452
= 7119 11
imp 7118 7120
imp 3632 7121
all 7122
spec 3644 6436 3645
spec 7123 3417 7124
spec 7117 7052 7125
mp 3625 7126 3692
+ 7052 5130
+ 7051 2941
= 7129 7051
+ 7056 2948
= 7131 7056
+ 7059 5136
= 7133 7059
imp 7132 7134
imp 2655 7135
+ 7064 2958
= 7137 8
+ 7067 5146
= 7139 2687
imp 7138 7140
imp 2655 7141
all 7142
+ 7073 2969
= 7144 8
+ 7076 5157
= 7146 215
imp 7145 7147
imp 2692 7148
all 7149
all 7150
+ 3936 1
+ 2693 7152
+ 2678 7153
+ 7154 105
= 7155 8
+ 58 7154
+ 7157 2718
= 7158 215
imp 7156 7159
imp 2692 7160
all 7161
all 7162
all 7163
spec 2734 7051 2746
spec 7164 2941 7165
spec 7151 54 7166
spec 7143 7051 7167
spec 7136 0 7168
mp 2655 7169 2752
+ 3696 2940
= 7171 3696
+ 3703 2947
= 7173 3703
+ 7088 3002
= 7175 7088
imp 7174 7176
imp 2655 7177
+ 3713 2957
= 7179 8
+ 7093 3009
= 7181 2687
imp 7180 7182
imp 2655 7183
all 7184
+ 3724 2968
= 7186 8
+ 7099 3017
= 7188 215
imp 7187 7189
imp 2692 7190
all 7191
all 7192
+ 7153 105
= 7194 8
+ 58 7153
+ 7196 2718
= 7197 215
imp 7195 7198
imp 2692 7199
all 7200
all 7201
all 7202
spec 2734 3696 2746
spec 7203 2940 7204
spec 7193 54 7205
spec 7185 3696 7206
spec 7178 8 7207
mp 2655 7208 2752
+ 3695 2643
= 7210 3695
+ 3702 2657
= 7212 3702
+ 3775 3044
= 7214 3775
imp 7213 7215
imp 3081 7216
+ 3712 2675
= 7218 8
+ 3782 3051
= 7220 3087
imp 7219 7221
imp 3081 7222
all 7223
+ 3723 2694
= 7225 8
+ 3790 3059
= 7227 215
imp 7226 7228
imp 3092 7229
all 7230
all 7231
+ 7152 105
= 7233 8
+ 51 7152
+ 7235 2718
= 7236 215
imp 7234 7237
imp 3092 7238
all 7239
all 7240
all 7241
spec 3112 3695 3113
spec 7242 2643 7243
spec 7232 1 7244
spec 7224 3695 7245
spec 7217 20 7246
mp 3081 7247 3119
+ 3802 2850
= 7249 3802
imp 3081 7250
imp 2655 7251
= 7249 2687
imp 3086 7253
imp 2655 7254
all 7255
= 7249 215
imp 3086 7257
imp 2692 7258
all 7259
all 7260
spec 6067 1 6068
spec 7261 54 7262
spec 7256 1 7263
spec 7252 105 7264
mp 2655 7265 2752
mp 3081 7266 3119
mp 7211 7248 7267
mp 7172 7209 7268
mp 7130 7170 7269
= 6435 7052
+ 893 7056
= 6426 7272
+ 7272 0
= 6427 7274
imp 5261 7275
imp 7273 7276
= 6451 8
= 6452 11
imp 5261 7279
imp 7278 7280
all 7281
= 6474 8
+ 6474 20
= 7284 11
imp 185 7285
imp 7283 7286
all 7287
all 7288
spec 192 6435 264
spec 7289 1 7290
spec 7282 7052 7291
spec 7277 5130 7292
= 6426 0
+ 58 3201
+ 7295 3698
+ 3201 3697
= 7297 7051
+ 3208 3704
= 7299 7056
+ 58 3208
+ 7301 3707
= 7302 7059
imp 7300 7303
imp 2655 7304
+ 3218 3714
= 7306 8
+ 58 3218
+ 7308 3717
= 7309 2687
imp 7307 7310
imp 2655 7311
all 7312
+ 3229 3725
= 7314 8
+ 58 3229
+ 7316 3728
= 7317 215
imp 7315 7318
imp 2692 7319
all 7320
all 7321
+ 58 3241
+ 7323 2718
= 7324 215
imp 3243 7325
imp 2692 7326
all 7327
all 7328
all 7329
spec 2734 3201 2746
spec 7330 3697 7331
spec 7322 54 7332
spec 7313 7051 7333
spec 7305 0 7334
mp 2655 7335 2752
+ 2940 3696
= 7337 3696
+ 2947 3703
= 7339 3703
+ 3258 3744
= 7341 7088
imp 7340 7342
imp 2655 7343
+ 2957 3713
= 7345 8
+ 3264 3751
= 7347 2687
imp 7346 7348
imp 2655 7349
all 7350
+ 2968 3724
= 7352 8
+ 3271 3759
= 7354 215
imp 7353 7355
imp 2692 7356
all 7357
all 7358
spec 3286 3696 3287
spec 7359 54 7360
spec 7351 3696 7361
spec 7344 8 7362
mp 2655 7363 2752
+ 2643 3695
= 7365 3695
+ 2657 3702
= 7367 3702
+ 3044 3775
= 7369 3775
imp 7368 7370
imp 3081 7371
+ 2675 3712
= 7373 8
+ 3051 3782
= 7375 3087
imp 7374 7376
imp 3081 7377
all 7378
+ 2694 3723
= 7380 8
+ 3059 3790
= 7382 215
imp 7381 7383
imp 3092 7384
all 7385
all 7386
spec 4459 3695 4460
spec 7387 1 7388
spec 7379 3695 7389
spec 7372 20 7390
mp 3081 7391 3119
spec 6261 105 6273
mp 2849 7393 2904
mp 3081 7394 3119
mp 7366 7392 7395
mp 7338 7364 7396
mp 7298 7336 7397
= 6434 7295
+ 893 3208
= 6425 7400
+ 7400 0
= 6426 7402
imp 3304 7403
imp 7401 7404
= 6450 8
= 6451 11
imp 3830 7407
imp 7406 7408
all 7409
= 6473 8
+ 6473 20
= 7412 11
imp 185 7413
imp 7411 7414
all 7415
all 7416
spec 192 6434 264
spec 7417 105 7418
spec 7410 7295 7419
spec 7405 3698 7420
= 6425 0
+ 7295 5130
+ 3201 2941
= 7424 3201
+ 3208 2948
= 7426 3208
+ 7301 5136
= 7428 7301
imp 7427 7429
imp 2655 7430
+ 3218 2958
= 7432 8
+ 7308 5146
= 7434 2687
imp 7433 7435
imp 2655 7436
all 7437
+ 3229 2969
= 7439 8
+ 7316 5157
= 7441 215
imp 7440 7442
imp 2692 7443
all 7444
all 7445
spec 7330 2941 7331
spec 7446 54 7447
spec 7438 3201 7448
spec 7431 0 7449
mp 2655 7450 2752
+ 2940 2940
= 7452 2940
+ 2947 2947
= 7454 2947
+ 3258 3002
= 7456 3258
imp 7455 7457
imp 2655 7458
+ 2957 2957
= 7460 8
+ 3264 3009
= 7462 2687
imp 7461 7463
imp 2655 7464
all 7465
+ 2968 2968
= 7467 8
+ 3271 3017
= 7469 215
imp 7468 7470
imp 2692 7471
all 7472
all 7473
spec 3286 2940 3287
spec 7474 54 7475
spec 7466 2940 7476
spec 7459 8 7477
mp 2655 7478 2752
+ 3044 3044
= 7480 3044
imp 3043 7481
imp 3081 7482
+ 3051 3051
= 7484 3087
imp 3050 7485
imp 3081 7486
all 7487
+ 3059 3059
= 7489 215
imp 3058 7490
imp 3092 7491
all 7492
all 7493
spec 4459 2643 4460
spec 7494 1 7495
spec 7488 2643 7496
spec 7483 20 7497
mp 3081 7498 3119
mp 3041 7499 3121
mp 7453 7479 7500
mp 7425 7451 7501
= 16 7295
= 2513 7400
= 6425 7402
imp 5261 7505
imp 7504 7506
= 2573 8
= 6450 11
imp 5261 7509
imp 7508 7510
all 7511
= 2589 8
+ 2589 20
= 7514 11
imp 185 7515
imp 7513 7516
all 7517
all 7518
spec 192 16 264
spec 7519 1 7520
spec 7512 7295 7521
spec 7507 5130 7522
= 2513 0
+ 2942 3202
+ 2941 3201
= 7526 3201
+ 2948 3208
= 7528 3208
+ 2951 3212
= 7530 7301
imp 7529 7531
imp 2655 7532
+ 2958 3218
= 7534 8
+ 2961 3222
= 7536 2687
imp 7535 7537
imp 2655 7538
all 7539
+ 2969 3229
= 7541 8
+ 2972 3233
= 7543 215
imp 7542 7544
imp 2692 7545
all 7546
all 7547
spec 2991 3201 2992
spec 7548 54 7549
spec 7540 3201 7550
spec 7533 0 7551
mp 2655 7552 2752
+ 3002 3258
= 7554 3258
imp 7455 7555
imp 2849 7556
+ 3009 3264
= 7558 2687
imp 7461 7559
imp 2849 7560
all 7561
+ 3017 3271
= 7563 215
imp 7468 7564
imp 2861 7565
all 7566
all 7567
spec 3033 2940 3034
spec 7568 54 7569
spec 7562 2940 7570
spec 7557 8 7571
mp 2849 7572 2904
mp 7453 7573 7500
mp 7527 7553 7574
= 2513 3130
imp 185 7576
imp 3128 7577
= 2573 11
imp 3299 7579
imp 40 7580
all 7581
spec 191 8 3139
spec 7582 2942 7583
spec 7578 3202 7584
mp 3126 7585 3199
mp 3296 7586 3354
subst 7524 7525 7295 7575 7587
mp 7503 7523 7588
mp 5257 7589 5612
subst 7422 7423 7295 7502 7590
mp 7399 7421 7591
mp 3826 7592 3890
subst 7294 7296 7052 7398 7593
mp 7271 7293 7594
mp 5257 7595 5612
subst 7114 7128 7052 7270 7596
mp 7113 7127 7597
subst 7050 7053 4102 7112 7598
spec 195 6436 264
subst 7047 7048 4102 7599 7600
mp 7023 7046 7601
mp 3295 7602 3405
subst 6500 6992 5287 7022 7603
subst 6500 5287 6491 6991 7604
mp 6497 6498 7605
intro 7606
mp 6449 6495 7607
= 121 1
imp 7609 92
all 7610
imp 7611 92
+ 6439 0
= 7613 6426
imp 7614 92
all 7615
imp 7616 92
+ 6456 0
= 7618 6451
imp 7619 92
all 7620
imp 7621 92
= 650 8
imp 7623 92
all 7624
imp 7625 92
+ 6451 8
= 6462 7627
imp 7628 92
all 7629
imp 7630 92
imp 7626 7631
imp 7622 7632
+ 6647 0
= 7634 6474
imp 7635 92
all 7636
imp 7637 92
+ 6649 0
+ 6474 8
= 7639 7640
imp 7641 92
all 7642
imp 7643 92
imp 101 7644
imp 7638 7645
all 7646
+ 1635 205
+ 7648 120
+ 7649 0
= 7650 105
imp 7651 92
all 7652
imp 7653 92
+ 7649 20
+ 7655 0
= 7656 128
imp 7657 92
all 7658
imp 7659 92
imp 101 7660
imp 7654 7661
all 7662
all 7663
spec 137 6490 264
spec 7664 6435 7665
spec 7647 105 7666
spec 7633 1 7667
= 11 120
imp 7669 92
all 7670
imp 7671 92
+ 6438 0
= 7673 6425
imp 7674 92
all 7675
imp 7676 92
+ 6455 0
= 7678 6450
imp 7679 92
all 7680
imp 7681 92
+ 6450 8
= 7618 7683
imp 7684 92
all 7685
imp 7686 92
imp 101 7687
imp 7682 7688
+ 6646 0
= 7690 6473
imp 7691 92
all 7692
imp 7693 92
+ 6766 0
+ 6473 8
= 7695 7696
imp 7697 92
all 7698
imp 7699 92
imp 101 7700
imp 7694 7701
all 7702
+ 7648 0
= 7704 105
imp 7705 92
all 7706
imp 7707 92
+ 7648 20
+ 7709 0
= 7710 128
imp 7711 92
all 7712
imp 7713 92
imp 101 7714
imp 7708 7715
all 7716
all 7717
spec 137 6489 264
spec 7718 6434 7719
spec 7703 0 7720
spec 7689 105 7721
+ 239 0
= 7723 2513
imp 7724 92
all 7725
imp 7726 92
+ 2573 8
= 7678 7728
imp 7729 92
all 7730
imp 7731 92
imp 114 7732
imp 5742 7733
= 5743 2589
imp 7735 92
all 7736
imp 7737 92
+ 6873 0
+ 2589 8
= 7739 7740
imp 7741 92
all 7742
imp 7743 92
imp 101 7744
imp 7738 7745
all 7746
+ 1635 0
= 7748 105
imp 7749 92
all 7750
imp 7751 92
+ 1635 20
+ 7753 0
= 7754 128
imp 7755 92
all 7756
imp 7757 92
imp 101 7758
imp 7752 7759
all 7760
all 7761
spec 137 139 264
spec 7762 16 7763
spec 7747 8 7764
spec 7734 1 7765
= 139 16
imp 6883 2534
spec 103 139 264
spec 7768 16 7769
= 0 2513
refl 16
law 7772
subst 7771 16 139 264 7773
mp 7767 7770 7774
mp 7727 7766 7775
spec 5772 1 5773
mp 2492 7777 264
mp 6310 7776 7778
mp 7677 7722 7779
spec 102 105 4604
mp 5820 7781 264
mp 7672 7780 7782
mp 7617 7668 7783
imp 3304 7626
spec 103 105 264
spec 7785 1 7786
mp 2507 7787 264
mp 7612 7784 7788
mp 6445 7608 7789
mp 6433 6437 7790
intro 7791
intro 7792
intro 7793
intro 7794
gen 7795
gen 7796
gen 7797
gen 7798
spec 6424 6388 7799
spec 6417 120 7800
spec 6407 8 7801
spec 6398 2490 7802
mp 2494 7803 264
mp 2492 7804 264
mp 6389 7805 264
mp 6390 7806 264
intro 7807
= 6392 0
* 520 1
mul0 520
law 7811
* 0 1
= 6392 7813
refl 6388
law 7815
subst 7814 239 520 595 7816
subst 7809 7810 1 7812 7817
mp 6390 7808 7818
intro 7819
= 2495 5818
refl 2490
law 7822
subst 7821 20 1 264 7823
mp 6389 7820 7824
intro 7825
mp 5839 6387 7826
mp 5828 5838 7827
mp 238 5827 7828
intro 7829
intro 7830
intro 7831
gen 7832
gen 7833
gen 7834
gen 7835
gen 7836
gen 7837
gen 7838
gen 7839
gen 7840
intro 7841
imp 167 92
spec 231 0 264
spec 230 8 7844
mp 7843 7845 264
mp 175 264 7846
intro 7847
dne 7848
intro 7849
gen 7850
gen 7851
mp 236 7842 7852
intro 7853
imp 2504 92
spec 178 0 264
spec 177 8 7856
imp 114 92
= 11 105
imp 7859 92
all 7860
imp 7861 92
imp 7858 7862
spec 169 8 264
spec 7863 0 7864
mp 163 7865 264
mp 167 7857 7866
mp 101 264 5778
intro 7868
mp 7855 7867 7869
intro 7870
gen 7871
gen 7872
mp 232 7854 7873
intro 7874
+ 1634 205
* 204 8
+ 7877 120
+ 7876 7878
= 7879 0
* 206 0
+ 7881 208
* 1797 8
+ 205 120
+ 7883 7884
= 7885 0
+ 73 208
* 105 8
+ 7888 7884
+ 7888 0
= 7889 7890
refl 7887
law 7892
subst 7891 208 8 264 7893
+ 67 7884
= 7885 7895
refl 7882
law 7897
subst 7896 206 20 264 7898
subst 7886 7887 215 7894 7899
* 0 205
+ 1653 2589
+ 7901 7902
= 0 7885
+ 7901 1653
+ 7905 2589
* 8 204
+ 7907 1673
+ 7908 0
+ 7907 1708
= 7909 7910
* 20 256
+ 7912 8
+ 7913 0
+ 7912 11
= 7914 7915
all 7916
spec 26 7901 264
spec 7917 1653 7918
spec 7911 2589 7919
+ 7905 208
+ 7908 7884
= 7922 7909
+ 0 205
= 650 7924
spec 18 120 264
spec 7925 105 7926
refl 7921
law 7928
subst 7923 208 2589 7927 7929
+ 0 7884
= 7885 7931
= 7883 0
* 1655 0
* 1730 8
= 7935 0
+ 212 210
+ 7877 1634
= 7938 0
+ 7901 210
+ 7907 1634
+ 7907 0
= 7941 7942
refl 7940
law 7944
subst 7943 210 1653 2100 7945
+ 0 1634
= 7938 7947
spec 1918 0 1919
refl 7937
law 7950
subst 7948 212 7901 7949 7951
subst 7939 7940 7905 7946 7952
* 1730 0
+ 210 1645
= 7954 7955
+ 256 8
* 7957 0
+ 1645 62
= 7958 7959
all 7960
spec 83 205 264
spec 7961 204 7962
spec 7956 0 7963
subst 7936 7937 7905 7953 7964
= 7883 67
refl 7881
law 7967
subst 7966 206 1655 1804 7968
subst 7933 7934 7905 7965 7969
subst 7932 7881 7905 7970 7898
subst 7886 7921 7906 7930 7971
subst 7886 7906 7903 7920 7972
subst 7904 7882 7903 7973 7898
+ 1653 120
+ 7901 105
+ 7975 7976
+ 1673 205
+ 7907 120
+ 7978 7979
= 7980 0
+ 7901 2589
+ 1653 7982
+ 1673 7942
= 7984 7910
spec 1716 7901 1717
spec 7985 2589 7986
+ 120 7976
+ 1653 7988
+ 205 7979
+ 1673 7990
= 7991 1708
= 7990 0
+ 7901 208
+ 7907 7884
= 7995 7942
refl 7994
law 7997
subst 7996 208 2589 7927 7998
+ 205 7942
+ 7907 650
= 8000 8001
+ 204 11
+ 8 1903
= 8003 8004
all 8005
spec 37 120 264
spec 8006 7901 8007
spec 8002 105 8008
subst 7993 7994 7982 7999 8009
refl 7989
law 8011
subst 7992 7988 7982 8010 8012
+ 7978 0
+ 1673 650
= 8014 8015
spec 1861 120 1862
spec 8016 7976 8017
subst 7981 7989 7983 8013 8018
subst 7981 7983 7903 7987 8019
+ 7975 213
+ 7978 7878
= 8022 8014
= 7878 572
refl 213
law 8025
subst 8024 212 7901 7949 8026
refl 8021
law 8028
subst 8023 213 7976 8027 8029
+ 0 7878
= 7879 8031
= 7876 7924
refl 211
law 8034
subst 8033 210 1653 2100 8035
refl 214
law 8037
subst 8032 211 7975 8036 8038
subst 7880 8021 7977 8030 8039
subst 7880 7977 7903 8020 8040
subst 7880 7903 7882 7974 8041
subst 7880 7882 215 7900 8042
intro 8043
intro 8044
gen 8045
gen 8046
gen 8047
gen 8048
gen 8049
gen 8050
gen 8051
mp 225 7875 8052
intro 8053
+ 2642 8
= 0 8055
= 8055 0
spec 6 0 264
= 8055 16
refl 198
law 8060
subst 8059 197 1 3172 8061
subst 8057 5 0 8058 8062
subst 8056 198 0 8063 8061
subst 185 0 198 8064 264
intro 8065
gen 8066
gen 8067
gen 8068
mp 203 8054 8069
intro 8070
s 2
s 3327
= 8073 156
refl 8072
law 8075
subst 8074 2 0 3146 8076
addS 0 1
law 8078
subst 6034 8072 156 8077 8079
subst 5829 237 156 8080 5831
subst 4864 237 194 1074 8081
gen 8082
mp 196 8071 8083
intro 8084
= 208 0
= 2573 28
subst 8087 20 0 264 5786
+ 0 105
= 208 8089
refl 186
law 8091
subst 8090 105 8 264 8092
subst 8086 2513 11 8088 8093
intro 8094
intro 8095
gen 8096
gen 8097
gen 8098
gen 8099
mp 193 8085 8100
intro 8101
= 140 20
imp 8103 92
all 8104
imp 8105 92
spec 152 8 264
= 7723 20
imp 8108 92
all 8109
imp 8110 92
= 7723 8
imp 8112 92
all 8113
imp 8114 92
imp 101 8115
imp 8111 8116
= 2530 20
imp 8118 92
all 8119
imp 8120 92
imp 101 2534
imp 8121 8122
all 8123
spec 118 9 264
spec 8124 0 8125
spec 8117 8 8126
imp 185 92
imp 8128 8115
imp 114 8129
spec 178 8 264
spec 8130 0 8131
mp 101 8132 264
mp 171 8133 264
mp 175 8127 8134
mp 167 8135 264
mp 8106 8107 8136
intro 8137
dne 8138
intro 8139
intro 8140
gen 8141
gen 8142
mp 183 8102 8143
intro 8144
spec 161 0 264
mp 155 8146 264
= 2530 105
imp 8148 92
all 8149
imp 8150 92
spec 8149 0 264
+ 241 8
= 8153 0
= 0 126
refl 128
law 8156
subst 8155 128 20 264 8157
subst 5820 20 128 8158 5822
= 8153 121
= 0 20
refl 8
law 8162
subst 8161 8 156 264 8163
+ 54 8089
+ 105 156
+ 120 9
= 0 8167
= 8167 0
+ 105 194
+ 120 507
= 8171 0
+ 54 106
+ 54 4592
= 8174 194
spec 573 0 574
refl 8173
law 8177
subst 8175 106 8089 8176 8178
+ 120 194
= 8180 1552
spec 653 54 654
spec 8181 0 8182
subst 8172 8173 8165 8179 8183
= 8167 121
refl 8166
law 8186
subst 8185 156 194 8082 8187
subst 8169 8170 8165 8184 8188
subst 8168 8166 8165 8189 8187
+ 520 0
+ 522 8
= 8192 0
spec 1553 0 1554
subst 8193 8173 8165 8179 8194
= 8153 16
refl 7723
law 8197
subst 8196 239 520 595 8198
subst 8154 8191 8165 8195 8199
subst 8154 8165 8166 8190 8200
subst 8160 156 8 8164 8201
subst 8154 128 20 8159 8202
mp 8108 8152 8203
intro 8204
mp 8151 264 8205
intro 8206
gen 8207
mp 159 8147 8208
intro 8209
dne 8210
mp 8111 264 8211
intro 8212
= 105 106
subst 2504 0 1 264 5776
= 0 579
refl 3369
law 8217
subst 8216 3369 20 3371 8218
subst 8214 1 0 8215 8219
subst 3299 28 8 264 8220
mp 40 264 8221
intro 8222
dne 8223
mp 8111 264 8224
intro 8225
mp 155 8213 8226
intro 8227
dne 8228
mp 8111 264 8229
intro 8230
gen 8231
mp 100 264 8232
intro 8233
dne 8234
intro 8235
intro 8236
gen 8237
gen 8238
mp 179 8145 8239
intro 8240
= 11 139
imp 8242 92
all 8243
imp 8244 92
imp 233 8245
all 8246
imp 169 8247
all 8248
imp 95 92
imp 8250 6147
all 8251
ind 169
spec 95 0 264
mp 95 264 8254
intro 8255
dne 8256
intro 8257
gen 8258
mp 8252 8253 8259
= 28 239
imp 8261 92
all 8262
imp 8263 92
spec 146 0 264
spec 145 20 8265
imp 6136 7672
spec 8267 0 264
= 2530 9
imp 8269 92
all 8270
imp 8271 92
imp 5698 8272
spec 146 20 264
spec 8273 0 8274
mp 114 8275 264
subst 2534 156 8 8164 8276
mp 8111 264 8277
intro 8278
mp 7858 8268 8279
mp 7862 8266 8280
subst 2538 156 8 8164 8281
mp 8264 264 8282
intro 8283
gen 8284
mp 159 8147 8285
intro 8286
dne 8287
mp 8245 264 8288
intro 8289
= 11 239
imp 8291 92
all 8292
imp 8293 92
spec 95 9 264
subst 8294 1 0 8215 8295
mp 8245 264 8296
intro 8297
mp 155 8290 8298
intro 8299
dne 8300
intro 8301
gen 8302
intro 8303
gen 8304
mp 8249 8260 8305
mp 170 8241 8306
intro 8307
= 156 1
imp 8309 92
= 9 156
imp 8311 92
all 8312
imp 8313 92
imp 8310 8314
imp 161 8315
all 8316
imp 5602 92
= 1 156
imp 8319 92
all 8320
imp 8321 92
imp 8318 8322
ind 161
mp 5602 264 5608
intro 8325
dne 8326
intro 8327
mp 8323 8324 8328
= 156 156
spec 8312 0 264
mp 8330 8331 6365
intro 8332
intro 8333
intro 8334
gen 8335
mp 8317 8329 8336
mp 162 8308 8337
intro 8338
nz 0
law 8340
+ 8 156
= 8342 3327
+ 0 9
= 8344 2
= 9 1
imp 8345 8346
+ 0 139
= 8348 16
= 139 8
imp 8349 8350
all 8351
spec 49 156 264
spec 8352 1 8353
spec 8347 8 8354
+ 20 9
= 8356 0
= 6489 0
= 0 3369
refl 3327
law 8360
subst 8359 3327 8 3329 8361
subst 8358 8 3327 8362 264
+ 54 16
= 0 6489
+ 3639 8
= 8366 0
+ 54 21
= 8368 194
= 28 45
spec 18 8 264
spec 8370 0 8371
refl 509
law 8373
subst 8369 11 16 8372 8374
+ 54 28
= 6110 8376
spec 511 8 512
spec 8377 0 8378
subst 8367 509 8364 8375 8379
= 6489 16
spec 8370 54 8371
= 0 5888
s 3369
= 8384 156
refl 8073
law 8386
subst 8385 3327 8 3329 8387
addS 8 1
law 8389
subst 6038 8073 9 8388 8390
refl 275
law 8392
subst 8383 275 9 8391 8393
subst 4870 275 507 8382 8394
refl 10
law 8396
subst 8381 9 507 8395 8397
subst 8358 508 8364 8380 8398
subst 8365 10 8364 8399 8397
+ 8 194
+ 20 507
= 8402 0
+ 20 194
= 8404 8376
+ 105 11
+ 8 106
= 8406 8407
all 8408
spec 37 8 264
spec 8409 54 8410
spec 8405 0 8411
subst 8403 509 8364 8375 8412
= 8356 28
refl 8342
law 8415
subst 8414 156 194 8082 8416
subst 8357 8401 8364 8413 8417
subst 8357 8364 10 8400 8418
subst 8357 10 3327 8363 8419
mp 8343 8355 8420
mp 8309 8341 8421
mp 92 264 8422
intro 8423
gen 8424
mp 150 264 8425
intro 8426
dne 8427
intro 8428
gen 8429
mp 153 8339 8430
intro 8431
= 7723 139
imp 8433 92
all 8434
imp 8435 92
spec 8434 0 264
+ 239 8
= 8438 156
= 0 128
refl 28
law 8441
subst 8440 28 8 264 8442
subst 8161 8 28 8443 8163
= 8438 0
+ 54 45
s 28
s 128
= 0 8448
= 8448 0
+ 45 54
+ 2505 54
= 8452 0
+ 0 3639
= 8401 509
spec 37 0 264
spec 36 54 8456
spec 8455 20 8457
+ 0 5888
+ 8 571
= 8460 11
= 106 8089
spec 18 20 264
spec 8462 54 8463
refl 8459
law 8465
subst 8461 5888 3639 8464 8466
+ 2505 0
= 8468 8407
spec 25 20 497
spec 8469 54 8470
subst 8453 8459 8454 8467 8471
subst 8453 8454 8446 8458 8472
s 45
= 0 8452
+ 45 1
s 8476
+ 2505 1
s 8478
= 8479 156
add0 45
law 8481
refl 8477
law 8483
subst 8480 8476 45 8482 8484
addS 45 1
law 8486
subst 8453 8477 8474 8485 8487
refl 8451
law 8489
subst 8475 8451 8474 8488 8490
= 8448 156
spec 8462 0 8463
refl 8447
law 8494
subst 8492 28 45 8493 8495
subst 8450 8474 8451 8491 8496
subst 8450 8451 8446 8473 8497
subst 8449 8447 8446 8498 8495
+ 520 8
= 8500 0
+ 54 128
= 8502 194
refl 8376
law 8504
subst 8503 28 45 8493 8505
= 8191 8173
spec 511 20 512
spec 8507 0 8508
subst 8501 8376 8446 8506 8509
= 8438 16
= 0 571
= 571 0
= 580 156
refl 8384
law 8515
subst 8514 3369 20 3371 8516
addS 20 1
law 8518
subst 8513 8384 139 8517 8519
refl 5888
law 8521
subst 8512 5888 139 8520 8522
subst 6883 5888 3639 8464 8523
refl 140
law 8525
subst 8511 139 3639 8524 8526
subst 8445 6110 8446 8510 8527
subst 8445 8446 8447 8499 8528
subst 8439 28 8 8444 8529
mp 141 8437 8530
intro 8531
mp 8436 264 8532
intro 8533
gen 8534
mp 100 264 8535
intro 8536
dne 8537
intro 8538
gen 8539
gen 8540
mp 147 8432 8541
intro 8542
+ 205 105
+ 8544 0
= 8545 126
imp 8546 92
all 8547
imp 8548 92
+ 204 120
+ 8550 0
= 8551 8544
imp 8552 92
all 8553
imp 8554 92
+ 8544 11
= 8556 126
spec 8553 11 264
+ 8550 21
= 8559 8089
= 0 205
+ 204 20
= 0 8562
refl 434
law 8564
subst 8563 434 120 264 8565
refl 120
law 8567
subst 8561 120 434 8566 8568
+ 8562 0
= 8559 8570
= 0 4592
refl 106
law 8573
subst 8572 106 20 264 8574
subst 5820 20 106 8575 5822
= 8559 0
+ 105 205
+ 8 8578
+ 0 8579
+ 434 106
+ 8562 4592
= 0 8582
= 8582 0
+ 8 205
+ 8585 8089
+ 20 204
+ 8 120
+ 8587 8588
= 8589 0
+ 0 8578
+ 8 8591
spec 8409 0 8410
spec 35 8578 8593
+ 205 8089
+ 8 8595
+ 204 8588
+ 20 8597
= 8598 28
= 8597 0
+ 0 8544
+ 8 8550
= 8602 11
spec 1905 105 1906
refl 8601
law 8605
subst 8603 8544 8578 8604 8606
+ 256 11
+ 8 1800
= 8608 8609
all 8610
spec 37 205 264
spec 8611 0 8612
spec 8005 105 8613
subst 8600 8601 8591 8607 8614
refl 8596
law 8616
subst 8599 8595 8591 8615 8617
+ 8587 0
+ 20 1903
= 8619 8620
+ 128 0
= 8622 8406
all 8623
spec 26 8 264
spec 8624 205 8625
spec 8621 8089 8626
subst 8590 8596 8592 8618 8627
subst 8590 8592 8580 8594 8628
+ 8585 106
+ 8587 4592
= 8631 8619
refl 8630
law 8633
subst 8632 106 8089 8176 8634
+ 0 4592
= 8582 8636
spec 1905 8 1906
refl 8581
law 8639
subst 8637 434 8585 8638 8640
subst 8584 8630 8586 8635 8641
subst 8584 8586 8580 8629 8642
subst 8583 8581 8580 8643 8640
+ 8578 16
+ 120 204
+ 8646 2513
= 8647 0
+ 0 8585
+ 105 8649
+ 8 8587
+ 120 8651
= 8652 0
+ 105 8585
+ 0 8654
+ 120 8587
+ 8 8656
= 8657 11
+ 120 28
+ 20 121
= 8659 8660
spec 653 8 654
spec 8661 205 8662
refl 8655
law 8664
subst 8658 8654 8579 8663 8665
spec 1191 8585 1192
subst 8653 8655 8580 8666 8667
+ 205 16
+ 105 8669
+ 204 2513
+ 120 8671
= 8672 121
= 8671 0
+ 0 434
+ 8 8562
= 8676 11
refl 8675
law 8678
subst 8677 434 8585 8638 8679
spec 8005 8 8613
subst 8674 8675 8649 8680 8681
refl 8670
law 8683
subst 8673 8669 8649 8682 8684
+ 8646 0
+ 120 1903
= 8686 8687
spec 438 205 439
spec 8688 16 8689
subst 8648 8670 8650 8685 8690
subst 8648 8650 8580 8668 8691
+ 8578 11
+ 8646 21
= 8694 8686
refl 8693
law 8696
subst 8695 11 16 8372 8697
+ 0 21
= 8559 8699
refl 8556
law 8701
subst 8700 8544 8578 8604 8702
subst 8577 8693 8645 8698 8703
subst 8577 8645 8580 8692 8704
subst 8577 8580 8581 8644 8705
subst 8571 106 20 8576 8706
subst 8560 434 120 8569 8707
mp 8557 8558 8708
intro 8709
mp 8555 264 8710
intro 8711
gen 8712
mp 109 264 8713
intro 8714
dne 8715
mp 8549 264 8716
intro 8717
gen 8718
mp 124 264 8719
intro 8720
dne 8721
intro 8722
intro 8723
gen 8724
gen 8725
gen 8726
gen 8727
mp 138 8543 8728
intro 8729
= 121 20
imp 8731 92
all 8732
imp 8733 92
= 1189 20
spec 5755 11 264
+ 205 21
= 8737 0
= 8737 16
= 0 120
= 0 5758
refl 4592
law 8742
subst 8741 4592 105 264 8743
refl 105
law 8745
subst 8740 105 4592 8744 8746
+ 0 8588
+ 4592 0
+ 5758 8
= 0 8750
= 8750 0
+ 8588 0
+ 20 205
+ 8754 8
= 8755 0
+ 8 572
spec 35 120 8593
+ 20 434
= 8759 28
spec 7925 0 7926
refl 1190
law 8762
subst 8760 121 572 8761 8763
+ 8754 0
+ 20 650
= 8765 8766
spec 8624 120 8625
spec 8767 0 8768
subst 8756 1190 8757 8764 8769
subst 8756 8757 8748 8758 8770
= 8750 16
spec 7925 8 7926
refl 8749
law 8774
subst 8772 4592 8588 8773 8775
subst 8752 8753 8748 8771 8776
subst 8751 8749 8748 8777 8775
+ 120 16
+ 205 2513
= 8780 0
+ 8 5758
= 8782 11
refl 8636
law 8784
subst 8783 4592 8588 8773 8785
spec 8006 0 8007
spec 652 8 8787
subst 8781 8636 8748 8786 8788
= 8737 650
refl 1189
law 8791
subst 8790 11 16 8372 8792
subst 8738 8779 8748 8789 8793
subst 8738 8748 8749 8778 8794
subst 8739 4592 105 8747 8795
subst 8738 106 20 8576 8796
mp 8735 8736 8797
intro 8798
mp 5757 264 8799
intro 8800
gen 8801
mp 109 264 8802
intro 8803
dne 8804
mp 8734 264 8805
intro 8806
gen 8807
mp 109 264 8808
intro 8809
dne 8810
intro 8811
intro 8812
gen 8813
gen 8814
gen 8815
mp 119 8730 8816
intro 8817
= 3327 0
spec 99 1 264
= 3369 0
subst 8821 8 0 264 3329
mp 8819 8820 8822
intro 8823
intro 8824
gen 8825
gen 8826
mp 104 8818 8827
intro 8828
spec 93 0 264
mp 6 8830 8058
intro 8831
gen 8832
mp 96 8829 8833
intro 8834
* 72 156
* 8 156
* 20 8837
= 8836 8838
imp 87 8839
all 8840
* 62 1
* 8 7813
= 8842 8843
ind 87
* 72 1
= 8846 0
* 8 1
* 20 1
= 8849 73
= 0 8848
mul0 0
law 8852
refl 7813
law 8854
subst 8851 7813 1 8853 8855
refl 8848
law 8857
subst 8850 1 7813 8856 8858
= 0 8849
mul0 8
law 8861
subst 8860 8848 1 8862 8858
subst 5261 8848 8843 8859 8863
mul0 62
law 8865
subst 8847 1 8843 8864 8866
mp 8844 8845 8867
* 105 20
* 8869 9
= 8870 0
+ 85 72
* 8869 8
+ 8873 8869
= 8874 0
+ 86 72
* 105 72
+ 8877 8869
= 8878 0
+ 62 8
* 20 8880
+ 72 20
* 105 8882
= 8883 1001
* 20 9
= 0 8885
mulS 8 0
law 8887
refl 8837
law 8889
subst 8886 8837 8880 8888 8890
refl 8881
law 8892
subst 8884 8880 8837 8891 8893
= 0 8883
+ 72 0
* 105 8896
+ 8877 1001
= 8897 8898
* 120 11
+ 1004 1010
= 8900 8901
all 8902
spec 77 20 264
spec 8903 62 8904
spec 8899 8 8905
subst 8895 8881 8876 8906 8893
subst 8879 8881 8838 8894 8907
+ 0 8869
= 8874 8909
refl 8872
law 8911
subst 8910 85 86 264 8912
subst 8875 8876 8838 8908 8913
mulS 72 0
law 8915
subst 8871 8872 8838 8914 8916
intro 8917
gen 8918
mp 8841 8868 8919
gen 8920
gen 8921
mp 90 8835 8922
intro 8923
* 186 8
= 8925 0
* 0 21
* 8 186
= 8928 0
* 0 20
+ 8930 67
* 8 105
* 8 20
+ 8932 8933
= 8934 0
+ 73 67
+ 7888 8933
= 8937 7890
spec 69 0 264
spec 68 8 8939
refl 8936
law 8941
subst 8938 67 62 8940 8942
+ 0 8933
= 8934 8944
spec 68 20 8939
refl 8931
law 8947
subst 8945 8930 73 8946 8948
subst 8935 8936 80 8943 8949
* 8 106
+ 8932 62
= 8951 8952
spec 76 20 1472
spec 8953 8 8954
subst 8929 8931 80 8950 8955
* 186 0
* 0 186
= 8957 8958
spec 69 21 264
spec 8959 0 8960
subst 8926 8927 80 8956 8961
gen 8962
gen 8963
gen 8964
mp 84 8924 8965
intro 8966
* 20 8342
* 20 156
+ 72 8969
= 8968 8970
imp 75 8971
all 8972
* 8 2
+ 62 8848
= 8974 8975
ind 75
* 20 3327
= 8978 0
= 72 0
+ 62 1
+ 72 1
= 8982 8896
refl 8981
law 8984
subst 8983 1 8848 8863 8985
= 0 8982
add0 62
law 8988
subst 8987 8981 62 8989 8985
subst 8980 8981 8975 8986 8990
= 8978 73
refl 8974
law 8993
subst 8992 2 0 3146 8994
subst 8979 62 8975 8991 8995
mp 8976 8977 8996
* 105 8356
= 8998 0
* 20 12
s 21
* 105 9001
= 9002 0
+ 71 20
* 105 21
+ 9005 105
= 9006 0
+ 74 20
+ 8869 7888
+ 9009 105
= 9010 0
+ 73 20
+ 72 9012
+ 7888 105
+ 8869 9014
+ 8869 0
= 9015 9016
* 105 9
= 0 9018
mulS 20 0
law 9020
refl 8969
law 9022
subst 9019 8969 9012 9021 9023
refl 9013
law 9025
subst 9017 9012 8969 9024 9026
+ 9009 0
+ 8869 7890
= 9028 9029
* 120 105
+ 9031 8
+ 9032 0
+ 9031 11
= 9033 9034
all 9035
spec 26 72 264
spec 9036 73 9037
spec 9030 20 9038
subst 9011 9013 8970 9027 9039
= 9006 8089
refl 9004
law 9042
subst 9041 71 74 264 9043
subst 9007 9008 8970 9040 9044
mulS 20 11
law 9046
subst 9003 9004 8970 9045 9047
= 8998 1001
addS 8 0
law 9050
refl 8968
law 9052
subst 9049 8342 12 9051 9053
subst 8999 9000 8970 9048 9054
intro 9055
gen 9056
mp 8973 8997 9057
gen 9058
gen 9059
mp 78 8967 9060
intro 9061
* 156 8
= 8837 9063
imp 68 9064
all 9065
= 7813 51
ind 68
= 8848 0
= 0 2647
refl 51
law 9071
subst 9070 51 1 3348 9072
subst 9069 1 51 9073 8853
mp 9067 9068 9074
= 8885 0
= 8882 0
+ 67 8
* 9 20
= 0 9079
spec 65 0 264
spec 64 8 9081
refl 9063
law 9083
subst 9080 9063 9078 9082 9084
= 8882 45
refl 8880
law 9087
subst 9086 62 67 264 9088
subst 9077 9078 9063 9085 9089
subst 9076 8880 9063 9090 8888
intro 9091
gen 9092
mp 9066 9075 9093
gen 9094
mp 70 9062 9095
intro 9096
* 9 156
+ 8837 156
= 9098 9099
imp 64 9100
all 9101
* 156 1
+ 7813 1
= 9103 9104
ind 64
* 9 1
= 9107 0
+ 8848 1
= 0 9109
add0 7813
law 9111
refl 9104
law 9113
subst 9110 9104 7813 9112 9114
subst 5261 7813 9104 9115 8856
mul0 156
law 9117
subst 9108 1 9104 9116 9118
mp 9105 9106 9119
* 139 9
= 9121 0
+ 61 9
* 139 8
+ 9124 139
= 9125 0
+ 63 9
+ 72 8
+ 9128 139
= 9129 0
+ 63 8
s 9131
+ 9128 20
s 9133
= 9134 0
+ 8880 0
s 9136
+ 8882 8
s 9138
= 9139 0
+ 8880 156
+ 8882 9
= 9142 8344
refl 9141
law 9144
subst 9143 8880 8837 8891 9145
= 0 9142
addS 8880 0
law 9148
subst 9147 9141 9137 9149 9145
subst 9140 9141 9099 9146 9150
= 9134 156
+ 9128 0
+ 8896 8
= 9153 9154
+ 8869 8
+ 9156 0
+ 9016 8
= 9157 9158
all 9159
spec 32 62 264
spec 9160 0 9161
spec 9155 8 9162
refl 9132
law 9164
subst 9152 9131 9136 9163 9165
subst 9135 9137 9099 9151 9166
addS 63 8
law 9168
subst 9130 9132 9099 9167 9169
= 9125 8348
refl 9123
law 9172
subst 9171 61 63 264 9173
subst 9126 9127 9099 9170 9174
mulS 9 0
law 9176
subst 9122 9123 9099 9175 9177
intro 9178
gen 9179
mp 9102 9120 9180
gen 9181
mp 66 9097 9182
intro 9183
* 54 156
= 9185 156
imp 59 9186
all 9187
* 54 1
= 9189 1
ind 59
mul0 54
law 9192
mp 9190 9191 9193
* 54 9
= 9195 0
= 6216 0
s 3802
s 5985
= 9199 0
s 58
s 893
= 9202 156
refl 9201
law 9204
subst 9203 58 0 264 9205
= 9199 156
add0 58
law 9208
refl 9198
law 9210
subst 9207 3802 58 9209 9211
subst 9200 9201 156 9206 9212
addS 58 1
law 9214
subst 9197 9198 156 9213 9215
mulS 54 0
law 9217
subst 9196 3582 156 9216 9218
intro 9219
gen 9220
mp 9188 9194 9221
mp 60 9184 9222
intro 9223
= 1461 0
+ 7813 0
+ 8848 8
= 9227 0
= 9227 16
refl 9226
law 9230
subst 9229 7813 1 8853 9231
subst 9228 5 0 8058 9232
mulS 0 1
law 9234
subst 9225 9226 0 9233 9235
gen 9236
mp 57 9224 9237
intro 9238
* 1 156
= 9240 1
imp 52 9241
all 9242
* 1 1
= 9244 1
ind 52
mul0 1
law 9247
mp 9245 9246 9248
* 1 9
= 9250 0
= 6277 0
add0 51
law 9253
subst 9252 51 1 264 9254
mulS 1 0
law 9256
subst 9251 2850 1 9255 9257
intro 9258
gen 9259
mp 9243 9249 9260
mp 53 9239 9261
intro 9262
= 106 28
= 105 20
imp 9264 9265
= 121 11
imp 9267 3309
all 9268
spec 43 20 264
spec 9269 8 9270
spec 9266 0 9271
= 128 0
= 2505 0
spec 17 8 1073
subst 9274 16 11 9275 264
subst 9273 45 11 9276 8493
mp 39 9272 9277
intro 9278
gen 9279
gen 9280
gen 9281
mp 50 9263 9282
intro 9283
+ 20 156
= 9285 8342
imp 9286 40
imp 41 9287
all 9288
= 3327 2
imp 9290 97
ind 41
subst 8821 2 0 3146 264
subst 185 3327 0 9293 8362
intro 9294
mp 9291 9292 9295
= 8447 12
inj 28 11
law 9298
+ 105 9
= 9300 0
subst 9301 8342 12 9051 264
= 0 9300
addS 20 0
law 9304
refl 9285
law 9306
subst 9303 9285 8447 9305 9307
subst 8450 9285 12 9302 9308
mp 9297 9299 9309
mp 39 264 9310
intro 9311
intro 9312
gen 9313
mp 9289 9296 9314
gen 9315
gen 9316
mp 44 9284 9317
intro 9318
+ 105 21
= 9320 0
+ 186 8
= 9322 0
+ 2513 0
+ 20 106
= 4567 9325
spec 8624 20 8625
spec 9326 0 9327
= 9322 16
spec 8462 8 8463
refl 22
law 9331
subst 9329 21 2513 9330 9332
subst 9323 9324 34 9328 9333
= 0 9322
+ 105 28
= 4591 9336
= 8749 1189
all 9338
spec 26 20 264
spec 9339 8 9340
spec 9337 0 9341
subst 9335 22 23 9342 9332
subst 9321 22 34 9334 9343
gen 9344
gen 9345
gen 9346
mp 38 9319 9347
intro 9348
+ 20 16
+ 128 20
= 0 9351
spec 9339 0 9340
spec 8623 8 9353
refl 29
law 9355
subst 9352 29 9350 9354 9356
= 9320 106
refl 23
law 9359
subst 9358 11 16 8372 9360
subst 9321 9350 29 9357 9361
subst 9323 23 29 9362 9342
gen 9363
gen 9364
gen 9365
mp 33 9349 9366
intro 9367
+ 21 156
+ 20 8342
= 9369 9370
imp 24 9371
all 9372
+ 11 1
+ 8 2
= 9374 9375
ind 24
+ 21 1
= 9378 0
= 21 28
= 0 3327
refl 2
law 9382
subst 9381 2 0 3146 9383
refl 11
law 9385
subst 9380 0 2 9384 9386
add0 11
law 9388
subst 9379 11 9375 9387 9389
mp 9376 9377 9390
+ 186 9
= 9392 0
s 22
s 9322
= 9395 0
s 23
s 9320
= 9398 0
+ 20 12
+ 105 9001
= 9401 106
= 0 8356
subst 9403 8342 12 9051 8416
refl 9400
law 9405
subst 9402 12 8342 9404 9406
= 0 9401
addS 20 11
law 9409
subst 9408 9400 9397 9410 9406
subst 9399 9400 9370 9407 9411
= 9395 156
refl 9394
law 9414
subst 9413 22 23 264 9415
subst 9396 9397 9370 9412 9416
addS 21 0
law 9418
subst 9393 9394 9370 9417 9419
intro 9420
gen 9421
mp 9373 9391 9422
gen 9423
gen 9424
mp 27 9368 9425
intro 9426
+ 156 8
= 8342 9428
imp 17 9429
all 9430
= 2 5
ind 17
= 0 3321
refl 5
law 9435
subst 9434 5 0 8058 9436
subst 8819 0 5 9437 3146
mp 9432 9433 9438
= 9001 0
s 16
+ 9 20
= 0 9442
spec 14 0 264
spec 13 8 9444
refl 9428
law 9446
subst 9443 9428 9441 9445 9447
= 9001 156
refl 12
law 9450
subst 9449 11 16 264 9451
subst 9440 9441 9428 9448 9452
subst 8357 12 9428 9453 9051
intro 9454
gen 9455
mp 9431 9439 9456
gen 9457
mp 19 9427 9458
intro 9459
+ 9 156
s 8342
= 9461 9462
imp 13 9463
all 9464
+ 156 1
= 9466 8072
ind 13
+ 9 1
= 9469 0
subst 8311 0 2 9384 6365
add0 156
law 9472
subst 9470 156 8072 9471 9473
mp 9467 9468 9474
+ 139 9
= 9476 0
s 10
s 6489
= 9479 0
s 12
s 9001
= 9482 156
refl 9481
law 9484
subst 9483 12 8342 9404 9485
= 9479 156
refl 9478
law 9488
subst 9487 10 12 264 9489
subst 9480 9481 9462 9486 9490
addS 9 0
law 9492
subst 9477 9478 9462 9491 9493
intro 9494
gen 9495
mp 9465 9475 9496
gen 9497
mp 15 9460 9498
intro 9499
+ 1 156
= 9501 156
imp 6 9502
all 9503
ind 6
mp 3081 9505 3152
+ 1 9
= 9507 0
= 6154 156
refl 6200
law 9510
subst 9509 5 0 264 9511
addS 1 0
law 9513
subst 9508 6200 156 9512 9514
intro 9515
gen 9516
mp 9504 9506 9517
mp 7 9500 9518
intro 9519
gen 3146
mp 4 9520 9521"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((Nat.succ n5) * n6) + n7) = (Nat.succ n4)) → ((n7 = 0) → ((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n6) → False)) → False) → (((Nat.succ 0) + n8) = n6)) → ((((∀ n9 : Nat, (((n6 + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((Nat.succ n0) * (Nat.succ n5)) + ((((Nat.succ n0) * n8) + n1) * (Nat.succ n5))) = (((Nat.succ n0) * (Nat.succ n4)) + (n1 * (Nat.succ n5)))) → ((((n2 * (Nat.succ n5)) + (((n2 * n8) + (Nat.succ n3)) * (Nat.succ n5))) = ((n2 * (Nat.succ n4)) + ((Nat.succ n3) * (Nat.succ n5)))) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((Nat.succ n5) * n6) + n7) = (Nat.succ n4)) → ((n7 = 0) → ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = n6)) → (((Nat.succ 0) + n8) = n6)) ∧ ((∃ n9 : Nat, ((n6 + n9) = (Nat.succ 0))) → (n8 = 0))) → (((((Nat.succ n0) * (Nat.succ n5)) + ((((Nat.succ n0) * n8) + n1) * (Nat.succ n5))) = (((Nat.succ n0) * (Nat.succ n4)) + (n1 * (Nat.succ n5)))) ∧ (((n2 * (Nat.succ n5)) + (((n2 * n8) + (Nat.succ n3)) * (Nat.succ n5))) = ((n2 * (Nat.succ n4)) + ((Nat.succ n3) * (Nat.succ n5))))))))))))))))) :=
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
