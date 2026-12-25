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
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n5
* 20 1
= 21 9
imp 22 5
all 23
imp 24 5
* 3 1
v n2
= 26 27
imp 28 5
all 29
imp 30 5
* 20 3
= 2 32
imp 33 5
all 34
imp 35 5
v n6
* 37 20
= 2 38
imp 39 5
all 40
imp 41 5
= 2 27
imp 43 5
all 44
imp 45 5
imp 42 46
imp 8 47
all 48
imp 49 5
imp 36 50
imp 51 5
imp 52 5
imp 13 53
imp 54 5
= 3 1
imp 55 56
imp 31 57
imp 25 58
imp 19 59
all 60
all 61
all 62
all 63
all 64"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
= 25 69
imp 246 89
all 247
imp 248 89
imp 245 249
all 250
all 251
= 70 5
imp 253 89
all 254
imp 255 89
imp 202 118
imp 256 257
all 258
all 259
= 48 5
imp 261 89
all 262
imp 263 89
imp 264 201
all 265
= 59 17
imp 267 89
all 268
imp 269 89
imp 270 114
imp 256 271
all 272
all 273
= 70 137
imp 275 89
all 276
imp 277 89
= 70 122
imp 279 89
all 280
imp 281 89
v n5
= 59 283
imp 284 89
all 285
imp 286 89
= 59 137
imp 288 89
all 289
imp 290 89
= 59 122
imp 292 89
all 293
imp 294 89
imp 291 295
imp 287 296
all 297
imp 298 89
imp 282 299
imp 300 89
imp 301 89
imp 278 302
imp 303 89
imp 291 270
imp 287 305
all 306
imp 307 89
imp 295 308
imp 309 89
imp 310 89
imp 291 311
imp 312 89
imp 313 114
imp 304 314
all 315
all 316
all 317
all 318
* 122 1
= 320 17
imp 321 89
all 322
imp 323 89
= 320 69
imp 325 89
all 326
imp 327 89
imp 324 328
all 329
all 330
all 331
imp 226 89
all 333
imp 334 89
imp 335 201
all 336
imp 270 270
imp 102 338
all 339
imp 340 89
imp 92 341
imp 342 89
imp 343 89
imp 102 344
imp 345 89
all 346
imp 245 207
all 348
= 241 6
imp 350 89
all 351
imp 352 89
all 353
s 122
= 7 355
imp 356 89
all 357
imp 358 89
* 355 1
+ 360 5
= 361 17
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
imp 368 89
all 369
imp 370 89
all 371
all 372
= 7 122
imp 374 89
all 375
imp 376 89
+ 69 1
= 378 122
imp 379 89
imp 377 380
imp 381 89
imp 382 89
all 383
imp 384 89
imp 385 89
all 386
imp 387 89
imp 245 388
all 389
all 390
= 17 0
= 1 122
imp 392 393
= 241 122
imp 395 89
all 396
imp 397 89
+ 320 5
= 399 137
imp 400 89
all 401
imp 402 89
imp 403 89
imp 377 404
imp 405 89
imp 398 406
imp 407 89
imp 394 408
imp 409 89
imp 382 410
all 411
all 412
all 413
all 414
= 5 0
= 1 17
imp 416 417
= 241 17
imp 419 89
all 420
imp 421 89
= 7 17
imp 423 89
all 424
imp 425 89
+ 70 5
= 427 122
imp 428 89
all 429
imp 430 89
imp 431 89
imp 426 432
imp 433 89
imp 422 434
imp 435 89
imp 418 436
imp 437 89
imp 438 89
all 439
imp 440 89
all 441
all 442
imp 183 118
all 444
all 445
imp 295 270
imp 291 447
all 448
imp 449 89
imp 270 450
imp 451 89
imp 452 89
imp 295 453
imp 454 89
imp 295 305
all 456
imp 457 89
imp 295 458
imp 459 89
imp 460 89
imp 270 461
imp 462 89
imp 455 463
all 464
all 465
all 466
= 320 18
imp 468 89
all 469
imp 470 89
= 320 5
imp 472 89
all 473
imp 474 89
imp 471 475
imp 324 476
all 477
all 478
all 479
imp 471 324
imp 475 481
all 482
all 483
all 484
+ 17 158
+ 0 320
= 486 487
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 494 256
all 495
all 496
* 283 5
+ 137 498
* 283 1
+ 122 500
= 499 501
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
+ 122 498
+ 17 500
= 509 510
imp 511 89
all 512
imp 513 89
imp 514 89
all 515
imp 516 89
= 499 510
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 517 524
imp 508 525
all 526
all 527
all 528
all 529
* 137 5
+ 122 531
* 137 1
+ 17 533
= 532 534
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
+ 17 531
+ 122 533
= 542 543
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 541 550
all 551
all 552
all 553
= 533 122
imp 555 89
all 556
imp 557 89
imp 541 517
imp 558 559
all 560
all 561
all 562
all 563
imp 256 494
all 565
all 566
imp 287 270
imp 291 568
all 569
imp 570 89
imp 291 571
imp 572 89
imp 573 89
imp 295 574
imp 575 89
imp 295 568
all 577
imp 578 89
imp 291 579
imp 580 89
imp 581 89
imp 270 582
imp 583 89
imp 576 584
imp 508 585
all 586
all 587
all 588
all 589
imp 392 416
= 7 137
imp 592 89
all 593
imp 594 89
* 122 17
+ 596 1
= 597 137
imp 598 89
imp 595 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 398 604
imp 605 89
imp 591 606
imp 607 89
imp 382 608
all 609
all 610
all 611
all 612
imp 416 201
imp 422 385
imp 615 89
imp 614 616
imp 617 89
imp 618 89
all 619
imp 620 89
all 621
all 622
imp 210 426
all 624
all 625
s 137
+ 627 1
s 283
= 628 629
imp 630 89
all 631
imp 632 89
* 627 5
+ 634 122
= 635 283
* 627 1
+ 637 17
= 638 283
imp 639 214
imp 636 640
imp 633 641
all 642
all 643
all 644
all 645
all 646
all 647
+ 355 1
= 649 283
imp 650 89
all 651
imp 652 89
* 137 122
+ 654 17
= 655 283
imp 656 89
imp 653 657
imp 658 89
= 7 283
imp 660 89
all 661
imp 662 89
+ 531 1
= 664 283
imp 665 89
imp 663 666
imp 667 89
= 122 5
= 17 1
imp 670 89
imp 669 671
imp 672 89
imp 668 673
imp 659 674
all 675
all 676
all 677
all 678
all 679
all 680
imp 410 382
imp 608 682
imp 398 683
all 684
all 685
all 686
all 687
imp 410 379
imp 608 689
all 690
all 691
all 692
all 693
+ 137 320
= 486 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 438 702
all 703
all 704
all 705
= 122 0
= 5 17
imp 707 708
= 241 137
imp 710 89
all 711
imp 712 89
= 179 137
imp 714 89
all 715
imp 716 89
+ 533 17
= 718 122
imp 719 89
all 720
imp 721 89
imp 722 89
imp 717 723
imp 724 89
imp 713 725
imp 726 89
imp 709 727
imp 728 89
imp 584 313
imp 729 730
all 731
all 732
all 733
all 734
= 25 122
imp 736 89
all 737
imp 738 89
imp 455 89
all 740
imp 741 89
imp 739 742
all 743
all 744
all 745
all 742
all 747
imp 256 475
imp 324 749
all 750
all 751
all 752
* 596 1
= 754 158
imp 755 89
all 756
imp 757 89
imp 256 758
all 759
all 760
all 761
imp 392 89
imp 758 256
imp 763 764
all 765
all 766
all 767
= 320 283
imp 769 89
all 770
imp 771 89
= 320 137
imp 773 89
all 774
imp 775 89
v n6
= 59 777
imp 778 89
all 779
imp 780 89
imp 287 291
imp 781 782
all 783
imp 784 89
imp 776 785
imp 786 89
imp 787 89
imp 772 788
imp 789 89
* 17 283
= 59 791
imp 792 89
all 793
imp 794 89
* 17 137
= 59 796
imp 797 89
all 798
imp 799 89
* 17 122
= 59 801
imp 802 89
all 803
imp 804 89
imp 800 805
imp 795 806
imp 790 807
all 808
all 809
all 810
all 811
all 812
imp 114 256
all 814
all 815
= 1 51
imp 270 817
imp 295 818
all 819
= 55 17
imp 821 89
all 822
imp 823 89
= 59 51
imp 825 89
all 826
imp 827 89
imp 270 828
imp 295 829
all 830
imp 831 89
imp 97 832
imp 833 89
imp 834 89
imp 824 835
imp 836 89
imp 820 837
all 838
all 839
imp 295 817
imp 270 841
all 842
= 59 596
imp 844 89
all 845
imp 846 89
imp 847 295
imp 295 847
imp 849 89
imp 848 850
imp 851 89
imp 843 852
all 853
all 854
all 855
imp 291 818
all 857
imp 820 858
imp 324 859
all 860
all 861
all 862
imp 287 841
all 864
= 59 654
imp 866 89
all 867
imp 868 89
imp 869 270
imp 287 870
all 871
imp 872 89
imp 847 873
imp 874 89
imp 875 89
imp 291 876
imp 877 89
imp 313 878
imp 865 879
all 880
all 881
all 882
all 883
imp 291 841
all 885
imp 858 886
imp 256 887
all 888
all 889
all 890
= 70 17
imp 892 89
all 893
imp 894 89
imp 270 295
imp 295 896
all 897
imp 898 89
imp 256 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
imp 256 904
all 905
all 906
* 283 137
= 59 908
imp 909 89
all 910
imp 911 89
* 777 283
= 59 913
imp 914 89
all 915
imp 916 89
imp 917 270
imp 291 918
all 919
imp 920 89
imp 912 921
imp 922 89
imp 923 89
imp 295 924
imp 925 89
= 500 122
imp 927 89
all 928
imp 929 89
= 500 908
imp 931 89
all 932
imp 933 89
imp 917 781
imp 291 935
all 936
imp 937 89
imp 934 938
imp 939 89
imp 940 89
imp 930 941
imp 942 89
* 777 1
= 944 137
imp 945 89
all 946
imp 947 89
= 944 913
imp 949 89
all 950
imp 951 89
v n7
* 953 777
= 59 954
imp 955 89
all 956
imp 957 89
= 59 953
imp 959 89
all 960
imp 961 89
imp 958 962
imp 287 963
all 964
imp 965 89
imp 952 966
imp 967 89
imp 968 89
imp 948 969
imp 970 89
imp 958 270
imp 287 972
all 973
imp 974 89
imp 917 975
imp 976 89
imp 977 89
imp 291 978
imp 979 89
= 283 1
imp 980 981
imp 971 982
= 70 283
imp 984 89
all 985
imp 986 89
= 70 954
imp 988 89
all 989
imp 990 89
v n8
* 992 953
= 59 993
imp 994 89
all 995
imp 996 89
imp 997 295
imp 781 998
all 999
imp 1000 89
imp 991 1001
imp 1002 89
imp 1003 89
imp 987 1004
imp 1005 89
imp 997 270
imp 781 1007
all 1008
imp 1009 89
imp 958 1010
imp 1011 89
imp 1012 89
imp 287 1013
imp 1014 89
imp 1015 114
imp 1006 1016
all 1017
= 70 777
imp 1019 89
all 1020
imp 1021 89
imp 962 296
all 1023
imp 1024 89
imp 282 1025
imp 1026 89
imp 1027 89
imp 1022 1028
imp 1029 89
imp 962 305
all 1031
imp 1032 89
imp 295 1033
imp 1034 89
imp 1035 89
imp 781 1036
imp 1037 89
imp 1038 114
imp 1030 1039
all 1040
all 1041
hyp
spec 318 17 1043
spec 1042 654 1044
spec 1018 137 1045
spec 983 1 1046
= 500 283
imp 1048 89
all 1049
imp 1050 89
imp 781 781
imp 291 1052
all 1053
imp 1054 89
imp 1051 1055
imp 1056 89
imp 1057 89
imp 930 1058
imp 1059 89
imp 287 817
imp 291 1061
all 1062
imp 781 817
imp 287 1064
all 1065
imp 962 270
imp 287 1067
all 1068
imp 1069 89
imp 781 1070
imp 1071 89
imp 1072 89
imp 291 1073
imp 1074 89
imp 1075 980
imp 1066 1076
imp 781 841
all 1078
= 59 992
imp 1080 89
all 1081
imp 1082 89
imp 1083 270
imp 781 1084
all 1085
imp 1086 89
imp 962 1087
imp 1088 89
imp 1089 89
imp 287 1090
imp 1091 89
* 953 17
= 59 1093
imp 1094 89
all 1095
imp 1096 89
* 992 122
= 59 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 270
imp 781 1103
all 1104
imp 1105 89
imp 1097 1106
imp 1107 89
imp 1108 89
imp 287 1109
imp 1110 89
imp 1092 1111
imp 1079 1112
all 1113
imp 962 841
all 1115
imp 962 870
all 1117
imp 1118 89
imp 847 1119
imp 1120 89
imp 1121 89
imp 781 1122
imp 1123 89
imp 1038 1124
imp 1116 1125
all 1126
all 1127
spec 883 17 1043
spec 1128 137 1129
spec 1114 122 1130
spec 1077 137 1131
= 533 17
imp 1133 89
all 1134
imp 1135 89
= 500 5
imp 1137 89
all 1138
imp 1139 89
imp 287 818
all 1141
imp 1142 1066
imp 1140 1143
imp 781 818
all 1145
imp 1146 1079
imp 256 1147
all 1148
spec 890 17 1043
spec 1149 122 1150
spec 1144 5 1151
mp 1136 1152 1043
mp 886 1153 1043
mp 1063 1132 1154
imp 291 781
imp 781 1156
all 1157
imp 1158 89
imp 930 1159
imp 1160 89
imp 1161 89
imp 1051 1162
imp 1163 89
imp 962 568
all 1165
imp 1166 89
imp 291 1167
imp 1168 89
imp 1169 89
imp 781 1170
imp 1171 89
imp 1172 1075
imp 1083 447
all 1174
imp 1175 89
imp 270 1176
imp 1177 89
imp 1178 89
imp 962 1179
imp 1180 89
imp 295 1084
all 1182
imp 1183 89
imp 962 1184
imp 1185 89
imp 1186 89
imp 270 1187
imp 1188 89
imp 1181 1189
all 1190
spec 466 137 1043
spec 1191 17 1192
spec 1173 137 1193
= 944 5
imp 1195 89
all 1196
imp 1197 89
= 944 777
imp 1199 89
all 1200
imp 1201 89
imp 270 962
imp 962 1203
all 1204
imp 1205 89
imp 1198 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1198 1211
spec 906 137 1043
spec 1212 17 1213
mp 930 1214 1043
mp 1164 1194 1215
mp 1060 1155 1216
mp 943 1047 1217
mp 926 1218 1043
intro 1219
intro 1220
intro 1221
intro 1222
gen 1223
gen 1224
gen 1225
gen 1226
gen 1227
intro 1228
spec 92 5 1043
mp 895 1043 1230
mp 256 1043 1043
intro 1043
intro 1233
gen 1234
mp 898 1232 1235
intro 1236
mp 901 1231 1237
intro 1238
intro 1239
gen 1240
gen 1241
mp 907 1229 1242
intro 1243
spec 864 1 1043
mp 291 1245 1043
= 533 5
imp 1247 89
all 1248
imp 1249 89
imp 1250 256
imp 278 1251
spec 752 1 1043
spec 751 17 1253
spec 1252 5 1254
mp 295 1255 1043
mp 324 1256 1043
mp 270 1246 1257
intro 1258
intro 1259
gen 1260
intro 1261
intro 1262
gen 1263
gen 1264
gen 1265
mp 891 1244 1266
intro 1267
mp 291 1043 1043
intro 1269
intro 1270
mp 312 1043 1271
intro 1272
dne 1273
mp 291 1043 1274
= 70 531
imp 1276 89
all 1277
imp 1278 89
imp 278 1279
spec 331 1 1043
spec 330 17 1281
spec 1280 5 1282
mp 310 1043 1043
intro 1284
intro 1285
mp 312 1043 1286
intro 1287
dne 1288
mp 295 1043 1043
intro 1290
intro 1291
mp 309 1289 1292
intro 1293
dne 1294
mp 295 1283 1295
mp 847 1043 1296
imp 287 295
imp 781 1298
all 1299
imp 1300 89
imp 278 1301
imp 1302 89
imp 1303 89
imp 987 1304
mp 1303 1043 1043
intro 1306
intro 1307
mp 1305 1043 1308
intro 1309
dne 1310
mp 1300 1043 1043
intro 1312
intro 1313
mp 1302 1311 1314
intro 1315
dne 1316
spec 1299 1 1317
mp 287 1318 1043
imp 869 291
imp 291 869
imp 1321 89
imp 1320 1322
imp 291 817
imp 270 1324
all 1325
imp 270 1061
all 1327
imp 912 287
imp 287 912
imp 1330 89
imp 1329 1331
imp 1332 89
imp 1328 1333
* 777 17
= 59 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 781
imp 781 1339
imp 1341 89
imp 1340 1342
imp 1343 89
imp 843 1344
all 1345
spec 855 122 1043
spec 1346 17 1347
spec 1334 1 1348
imp 781 1324
all 1350
imp 962 818
all 1352
imp 1353 820
imp 1022 1354
spec 862 1 1043
spec 861 137 1356
spec 1355 17 1357
mp 287 1358 1043
mp 1351 1359 1043
mp 1326 1349 1360
mp 1320 1043 1043
intro 1362
intro 1363
mp 1323 1361 1364
intro 1365
dne 1366
mp 869 1367 1043
mp 291 1319 1368
intro 1369
intro 1370
gen 1371
mp 872 1297 1372
intro 1373
mp 875 1275 1374
intro 1375
intro 1376
intro 1377
gen 1378
gen 1379
gen 1380
gen 1381
mp 884 1268 1382
intro 1383
spec 885 1 1043
imp 1140 256
imp 987 1386
spec 751 122 1253
spec 1387 17 1388
mp 291 1389 1043
mp 558 1390 1043
mp 295 1385 1391
mp 270 1392 1043
intro 1393
intro 1394
gen 1395
intro 1396
intro 1397
gen 1398
gen 1399
gen 1400
mp 863 1384 1401
intro 1402
* 17 51
spec 53 17 1043
= 59 158
imp 1406 89
all 1407
imp 1408 89
imp 295 828
imp 270 1410
all 1411
imp 1412 89
imp 824 1413
imp 1414 89
imp 1415 89
imp 97 1416
imp 1417 89
= 55 122
imp 1419 89
all 1420
imp 1421 89
imp 291 828
imp 295 1423
all 1424
imp 1425 89
imp 1422 1426
imp 1427 89
imp 1428 89
imp 824 1429
imp 1430 89
= 59 156
imp 1432 89
all 1433
imp 1434 89
* 137 51
= 59 1436
imp 1437 89
all 1438
imp 1439 89
imp 869 1440
imp 1435 1441
imp 1431 1442
= 55 137
imp 1444 89
all 1445
imp 1446 89
imp 287 828
imp 291 1448
all 1449
imp 1450 89
imp 1447 1451
imp 1452 89
imp 1453 89
imp 1422 1454
imp 1455 89
= 59 1404
imp 1457 89
all 1458
imp 1459 89
imp 800 1460
imp 805 1461
imp 1456 1462
all 1463
imp 781 291
imp 287 1465
all 1466
imp 1467 89
imp 772 1468
imp 1469 89
imp 1470 89
imp 776 1471
imp 1472 89
imp 795 805
imp 800 1474
imp 1473 1475
all 1476
all 1477
spec 812 1 1043
spec 811 5 1479
spec 1478 51 1480
spec 1464 17 1481
spec 1443 1 1482
spec 839 1 1043
spec 838 5 1484
mp 843 1485 1043
mp 1418 1483 1486
* 1 17
= 1488 70
spec 1407 17 1043
= 1 158
* 1 122
= 320 1492
spec 66 17 1043
spec 1493 1 1494
refl 70
law 1496
subst 1491 70 1488 1495 1497
mp 1489 1490 1498
intro 1499
mp 1409 1487 1500
mp 847 1501 1043
subst 256 1404 17 1405 1502
intro 1503
mp 848 1043 1504
mp 295 1283 1043
intro 1506
mp 849 1505 1507
intro 1508
intro 1509
gen 1510
gen 1511
gen 1512
mp 856 1403 1513
intro 1514
spec 97 5 1043
mp 824 1043 1516
spec 97 1 1043
mp 97 1043 1518
spec 815 1 1043
spec 814 51 1520
mp 295 1385 1043
mp 270 1522 1043
mp 817 1521 1523
intro 1524
intro 1525
gen 1526
mp 831 1519 1527
intro 1528
mp 834 1517 1529
intro 1530
intro 1531
gen 1532
gen 1533
mp 840 1515 1534
intro 1535
subst 475 5 1 1043 1230
intro 1537
gen 1538
gen 1539
mp 816 1536 1540
intro 1541
imp 416 89
* 122 777
= 59 1544
imp 1545 89
all 1546
imp 1547 89
* 122 283
= 59 1549
imp 1550 89
all 1551
imp 1552 89
* 137 953
= 59 1554
imp 1555 89
all 1556
imp 1557 89
* 137 777
= 59 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 270
imp 1558 1564
all 1565
imp 1566 89
imp 1553 1567
imp 1568 89
imp 1569 89
imp 1548 1570
imp 1571 89
imp 1572 89
all 1573
* 283 992
= 59 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 447
all 1580
imp 1581 89
imp 270 1582
imp 1583 89
imp 1584 89
imp 1558 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
* 5 122
* 5 137
spec 747 1592 1043
spec 1590 1591 1593
* 122 137
= 70 1595
imp 1596 89
all 1597
imp 1598 89
= 320 1549
imp 1600 89
all 1601
imp 1602 89
= 320 1544
imp 1604 89
all 1605
imp 1606 89
mp 1569 1043 1043
intro 1608
intro 1609
mp 1571 1043 1610
intro 1611
dne 1612
mp 1566 1043 1043
intro 1614
intro 1615
mp 1568 1613 1616
intro 1617
dne 1618
spec 1565 17 1619
= 791 791
spec 1605 283 1043
refl 791
law 1623
mp 1621 1622 1624
intro 1625
mp 1607 1620 1626
= 796 796
spec 1601 137 1043
refl 796
law 1630
mp 1628 1629 1631
intro 1632
mp 1603 1627 1633
* 137 283
= 320 1635
imp 1636 89
all 1637
imp 1638 89
= 70 1635
imp 1640 89
all 1641
imp 1642 89
imp 475 1250
imp 558 1644
= 500 17
imp 1646 89
all 1647
imp 1648 89
imp 256 1140
imp 1649 1650
all 1651
spec 752 17 1043
spec 1652 5 1653
spec 1645 1595 1654
= 320 1559
imp 1656 89
all 1657
imp 1658 89
= 320 1554
imp 1660 89
all 1661
imp 1662 89
* 283 953
= 59 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 295
imp 1579 1669
= 70 1559
imp 1671 89
all 1672
imp 1673 89
all 1670
imp 1675 89
imp 1674 1676
= 70 1554
imp 1678 89
all 1679
imp 1680 89
imp 1677 89
imp 1682 89
imp 1681 1683
mp 1682 1043 1043
intro 1685
intro 1686
mp 1684 1043 1687
intro 1688
dne 1689
mp 1675 1043 1043
intro 1691
intro 1692
mp 1677 1690 1693
intro 1694
dne 1695
spec 1670 17 1696
mp 1663 1697 1043
mp 1659 1698 1043
mp 324 1655 1699
* 283 777
= 59 1701
imp 1702 89
all 1703
imp 1704 89
* 283 17
* 1706 1
= 1707 498
imp 1708 89
all 1709
imp 1710 89
imp 256 1711
* 1335 1
* 777 5
= 1713 1714
imp 1715 89
all 1716
imp 1717 89
imp 256 1718
all 1719
spec 761 122 1043
spec 1720 1 1721
spec 1712 137 1722
imp 962 781
imp 1083 1724
= 500 777
imp 1726 89
all 1727
imp 1728 89
all 1725
imp 1730 89
imp 1729 1731
= 500 953
imp 1733 89
all 1734
imp 1735 89
imp 1732 89
imp 1737 89
imp 1736 1738
mp 1737 1043 1043
intro 1740
intro 1741
mp 1739 1043 1742
intro 1743
dne 1744
mp 1730 1043 1043
intro 1746
intro 1747
mp 1732 1745 1748
intro 1749
dne 1750
spec 1725 1 1751
* 531 1
= 1753 1554
imp 1754 89
all 1755
imp 1756 89
imp 707 89
= 137 0
imp 1759 89
imp 1711 256
imp 1760 1761
= 283 0
imp 1763 89
imp 1718 256
imp 1764 1765
all 1766
spec 767 122 1043
spec 1767 1 1768
spec 1762 777 1769
mp 1758 1770 1043
= 1 531
refl 320
law 1773
subst 1772 320 5 1043 1774
mp 1681 1043 1043
intro 1776
intro 1777
mp 1684 1043 1778
intro 1779
dne 1780
subst 1579 5 320 1775 1781
mp 1757 1771 1782
mp 962 1752 1783
= 1753 1559
imp 1785 89
all 1786
imp 1787 89
spec 1762 283 1769
mp 1758 1789 1043
mp 1674 1043 1043
intro 1791
intro 1792
mp 1677 1690 1793
intro 1794
dne 1795
subst 1668 5 320 1775 1796
mp 1788 1790 1797
mp 781 1784 1798
mp 287 1723 1799
subst 1705 320 5 1043 1800
mp 1643 1700 1801
mp 1639 1043 1802
intro 1803
gen 1804
mp 474 1634 1805
intro 1806
dne 1807
mp 1599 1043 1808
intro 1809
gen 1810
mp 1574 1594 1811
intro 1812
dne 1813
mp 805 1043 1814
intro 1815
* 5 17
= 1 801
= 1492 0
refl 5
law 1820
subst 417 5 0 1043 1821
spec 49 17 1043
subst 1819 0 5 1822 1823
refl 1817
law 1825
subst 1818 1817 0 1824 1826
spec 102 1 1043
subst 256 0 1817 1827 1828
mp 805 1043 1829
intro 1830
mp 1543 1816 1831
intro 1832
dne 1833
intro 1834
intro 1835
intro 1836
gen 1837
gen 1838
gen 1839
gen 1840
gen 1841
mp 813 1542 1842
intro 1843
spec 322 1 1043
= 137 203
imp 1846 89
all 1847
spec 208 122 1043
mp 1758 1849 1043
= 158 17
* 158 203
= 1852 230
* 156 203
* 122 203
= 1854 1855
= 156 122
imp 1856 1857
* 283 122
* 1859 203
= 1860 231
= 1859 5
imp 1861 1862
all 1863
spec 239 158 1043
spec 1864 17 1865
spec 1858 1 1866
* 156 1
= 1868 320
* 156 283
= 1870 1
* 654 5
* 908 17
= 1873 1
* 1 283
= 500 1875
spec 66 137 1043
spec 1876 17 1877
subst 1874 156 796 1878 1043
* 5 1595
= 1 1873
* 1595 5
* 1635 17
= 1883 1
* 122 1592
* 137 791
= 1886 1
* 1591 137
* 796 1
* 17 533
= 1889 1890
* 158 1
* 122 59
= 1892 1893
all 1894
spec 86 5 1043
spec 1895 122 1896
spec 1891 137 1897
* 158 137
= 1870 1875
* 1 137
= 533 1901
spec 66 122 1043
spec 1902 5 1903
refl 1899
law 1905
subst 1900 158 1591 1904 1906
= 1 1870
* 137 70
= 1868 1909
* 498 1
* 283 59
= 1911 1912
all 1913
spec 86 122 1043
spec 1914 5 1915
spec 1910 137 1916
subst 1908 1899 1885 1917 1906
subst 1887 1899 1888 1907 1918
subst 1887 1888 1880 1898 1919
* 122 531
* 137 1706
= 1922 533
spec 1876 5 1877
refl 1921
law 1925
subst 1923 531 1592 1924 1926
* 1635 1
* 137 500
= 1928 1929
spec 1914 137 1915
spec 1930 5 1931
subst 1884 1921 1885 1927 1932
subst 1884 1885 1880 1920 1933
= 1873 1488
spec 1876 122 1877
refl 1872
law 1937
subst 1935 654 1595 1936 1938
subst 1874 1882 1880 1934 1939
subst 1881 1872 1880 1940 1938
subst 1871 1888 1880 1898 1907
subst 1871 1880 1872 1941 1942
subst 1871 1872 796 1879 1943
subst 1869 137 203 1043 1944
mp 1853 1867 1945
mp 1851 1043 1946
intro 1947
gen 1948
mp 1848 1850 1949
intro 1950
dne 1951
mp 253 1845 1952
intro 1953
mp 324 1043 1954
intro 1955
gen 1956
mp 757 1043 1957
intro 1958
dne 1959
intro 1960
intro 1961
gen 1962
gen 1963
gen 1964
mp 768 1844 1965
intro 1966
* 654 1
= 1968 156
imp 1969 89
all 1970
imp 1971 89
spec 1970 1 1043
= 1872 1
* 122 70
* 137 158
= 1976 533
refl 1975
law 1978
subst 1977 70 5 1043 1979
* 1 801
= 1 1976
= 1976 1
* 122 1488
* 137 1591
= 1985 1
* 1 596
* 5 654
= 1988 59
spec 1902 17 1903
refl 1987
law 1991
subst 1989 596 801 1990 1992
* 1492 17
* 1592 1
* 5 533
= 1995 1996
spec 86 1 1043
spec 85 122 1998
spec 1997 17 1999
* 320 17
* 531 122
= 2002 1492
spec 1902 1 1903
refl 2001
law 2005
subst 2003 320 1492 2004 2006
= 1 2002
* 137 59
= 1753 2009
spec 1914 1 1915
spec 2010 17 2011
subst 2008 2001 1984 2012 2006
subst 1986 2001 1994 2007 2013
subst 1986 1994 1987 2000 2014
subst 1986 1987 1981 1993 2015
subst 1977 70 1488 1495 1979
subst 1983 1984 1981 2016 2017
subst 1982 1975 1981 2018 1979
* 801 1
= 1882 1
* 17 1492
= 1885 1
* 1488 122
* 1591 1
* 5 320
= 2025 2026
spec 85 17 1998
spec 2027 122 2028
* 70 122
= 1899 1901
refl 2030
law 2032
subst 2031 70 1488 1495 2033
= 1 1899
all 2010
spec 86 17 1043
spec 2036 1 2037
spec 1894 122 2038
subst 2035 2030 2022 2039 2033
subst 2023 2030 2024 2034 2040
subst 2023 2024 1981 2029 2041
* 17 320
= 1921 320
refl 2043
law 2045
subst 2044 320 1492 2004 2046
* 1595 1
* 122 533
= 2048 2049
spec 2036 122 2037
spec 2050 1 2051
subst 2021 2043 2022 2047 2052
subst 2021 2022 1981 2042 2053
= 1872 64
refl 754
law 2056
subst 2055 596 801 1990 2057
subst 1974 2020 1981 2054 2058
subst 1974 1981 1975 2019 2059
subst 1974 1975 158 1980 2060
mp 755 1973 2061
intro 2062
mp 1972 1043 2063
intro 2064
gen 2065
mp 255 1043 2066
intro 2067
dne 2068
intro 2069
gen 2070
gen 2071
gen 2072
mp 762 1967 2073
intro 2074
= 2009 17
spec 928 59 1043
* 283 69
= 2078 1
* 1706 5
= 2080 1
= 2080 64
refl 1753
law 2083
subst 2082 531 122 1043 2084
subst 2081 320 17 1043 2085
= 1 2080
* 283 70
= 1707 2088
* 1714 1
* 777 59
= 2090 2091
all 2092
spec 86 137 1043
spec 2093 5 2094
spec 2089 1 2095
subst 2087 1753 2009 2096 2084
subst 2079 1753 17 2086 2097
mp 2076 2077 2098
intro 2099
mp 930 1043 2100
intro 2101
gen 2102
mp 323 1043 2103
intro 2104
dne 2105
mp 1136 1043 2106
intro 2107
gen 2108
mp 323 1043 2109
intro 2110
dne 2111
intro 2112
intro 2113
gen 2114
gen 2115
gen 2116
mp 753 2075 2117
intro 2118
= 25 17
imp 2120 89
all 2121
imp 2122 89
= 123 122
imp 2124 89
all 2125
imp 2126 89
imp 287 447
all 2128
imp 2129 89
imp 270 2130
imp 2131 89
imp 2132 89
imp 291 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2127 2138
= 25 137
imp 2140 89
all 2141
imp 2142 89
imp 2143 742
all 2144
spec 745 5 1043
spec 2145 5 2146
spec 2139 1 2147
spec 107 5 1043
mp 2123 2148 2149
gen 2150
gen 2151
mp 748 2119 2152
intro 2153
= 25 355
imp 2155 89
all 2156
imp 2157 89
imp 2158 742
all 2159
all 2160
imp 745 2161
all 2162
= 25 0
imp 2164 89
all 2165
imp 2166 89
imp 2167 742
all 2168
all 2169
ind 745
imp 295 338
all 2172
imp 2173 89
imp 92 2174
imp 2175 89
imp 2176 89
imp 270 2177
imp 2178 89
spec 740 1 1043
imp 295 295
imp 270 2181
all 2182
imp 2183 89
imp 895 2184
imp 2185 89
imp 2186 89
imp 256 2187
imp 2188 89
spec 336 5 1043
mp 2167 2190 1043
subst 417 5 0 2191 1821
spec 346 1 1043
subst 2189 0 5 2192 2193
mp 2179 2180 2194
intro 2195
intro 2196
gen 2197
gen 2198
mp 2170 2171 2199
= 1 5
imp 392 2201
= 399 17
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 377 2207
imp 2208 89
imp 398 2209
imp 2210 89
imp 2202 2211
imp 2212 89
imp 2213 89
all 2214
spec 442 1 1043
spec 441 5 2216
imp 313 89
all 2218
imp 2219 89
imp 584 89
all 2221
= 8 137
imp 2223 89
all 2224
imp 2225 89
= 25 283
imp 2227 89
all 2228
imp 2229 89
imp 2230 742
= 25 777
imp 2232 89
all 2233
imp 2234 89
imp 2235 742
all 2236
spec 2237 1 1043
spec 2231 17 2238
= 7 627
imp 2240 89
all 2241
imp 2242 89
spec 445 1 1043
spec 444 122 2244
= 123 627
imp 2246 89
all 2247
imp 2248 89
= 138 5
imp 2250 89
all 2251
imp 2252 89
imp 2253 196
imp 717 2254
= 649 17
imp 2256 89
all 2257
imp 2258 89
= 649 5
imp 2260 89
all 2261
imp 2262 89
imp 118 2263
imp 2259 2264
all 2265
spec 135 203 1043
spec 2266 17 2267
spec 2255 355 2268
mp 2210 1043 1043
intro 2270
intro 2271
mp 2212 1043 2272
intro 2273
dne 2274
= 0 17
imp 2276 89
= 2 122
imp 2278 89
all 2279
imp 2280 89
= 0 1
imp 2282 89
imp 2283 245
imp 112 2284
spec 220 0 1043
spec 2285 17 2286
spec 112 17 1043
mp 2281 2287 2288
refl 0
law 2290
subst 201 0 17 1043 2291
mp 392 1043 2292
intro 2293
mp 2277 2289 2294
mp 398 2275 2295
mp 377 1043 1043
intro 2297
intro 2298
mp 2208 2296 2299
intro 2300
dne 2301
mp 377 2269 2302
mp 2249 2303 1043
mp 2243 2245 2304
mp 2226 2239 2305
imp 781 568
all 2307
imp 2308 89
imp 291 2309
imp 2310 89
imp 2311 89
imp 287 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
spec 2315 1 1043
= 17 122
imp 1759 2319
= 241 283
imp 2321 89
all 2322
imp 2323 89
+ 500 122
= 2325 137
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 653 2330
imp 2331 89
imp 2324 2332
imp 2333 89
imp 2320 2334
imp 2335 89
imp 781 270
imp 291 2337
all 2338
imp 2339 89
imp 287 2340
imp 2341 89
imp 2342 89
imp 295 2343
imp 2344 89
imp 2345 2314
imp 2336 2346
= 5 137
imp 1763 2348
= 241 777
imp 2350 89
all 2351
imp 2352 89
= 179 777
imp 2354 89
all 2355
imp 2356 89
+ 944 17
= 2358 283
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2357 2363
imp 2364 89
imp 2353 2365
imp 2366 89
imp 2349 2367
imp 2368 89
imp 295 1067
all 2370
imp 2371 89
imp 781 2372
imp 2373 89
imp 2374 89
imp 270 2375
imp 2376 89
imp 962 2337
all 2378
imp 2379 89
imp 287 2380
imp 2381 89
imp 2382 89
imp 781 2383
imp 2384 89
imp 2377 2385
imp 2369 2386
all 2387
= 777 0
imp 2389 708
= 241 953
imp 2391 89
all 2392
imp 2393 89
= 179 953
imp 2395 89
all 2396
imp 2397 89
* 953 1
+ 2399 17
= 2400 122
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2398 2405
imp 2406 89
imp 2394 2407
imp 2408 89
imp 2390 2409
imp 2410 89
imp 1083 305
all 2412
imp 2413 89
imp 295 2414
imp 2415 89
imp 2416 89
imp 962 2417
imp 2418 89
imp 1189 2419
imp 2411 2420
all 2421
all 2422
spec 734 122 1043
spec 2423 17 2424
spec 2388 5 2425
spec 2347 1 2426
mp 729 2427 1043
mp 584 2428 1043
mp 313 2318 2429
intro 2430
mp 2317 1043 2431
intro 2432
gen 2433
mp 2222 2306 2434
intro 2435
dne 2436
mp 2220 1043 2437
intro 2438
gen 2439
mp 2215 2217 2440
intro 2441
dne 2442
mp 742 1043 2443
intro 2444
subst 2189 0 5 1822 2193
mp 2179 2180 2446
intro 2447
mp 742 1043 2448
intro 2449
mp 1543 2445 2450
intro 2451
dne 2452
intro 2453
gen 2454
gen 2455
intro 2456
gen 2457
mp 2163 2200 2458
mp 746 2154 2459
intro 2460
imp 287 2337
all 2462
imp 2463 89
imp 287 2464
imp 2465 89
imp 2466 89
imp 291 2467
imp 2468 89
imp 2469 2314
imp 781 447
all 2471
imp 2472 89
imp 270 2473
imp 2474 89
imp 2475 89
imp 287 2476
imp 2477 89
imp 295 2337
all 2479
imp 2480 89
imp 287 2481
imp 2482 89
imp 2483 89
imp 270 2484
imp 2485 89
imp 2478 2486
all 2487
spec 466 17 1043
spec 2488 122 2489
spec 2470 1 2490
+ 137 500
= 509 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
+ 137 1714
+ 283 944
= 2500 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2345 2469
imp 2508 2509
* 953 5
+ 283 2511
+ 122 2399
= 2512 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 1075 2377
imp 2520 2521
all 2522
* 992 5
+ 137 2524
* 992 1
+ 122 2526
= 2525 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 291 1084
all 2535
imp 2536 89
imp 962 2537
imp 2538 89
imp 2539 89
imp 295 2540
imp 2541 89
imp 2542 1189
imp 2534 2543
all 2544
all 2545
spec 589 122 1043
spec 2546 5 2547
spec 2523 17 2548
spec 2510 1 2549
imp 1759 393
+ 500 5
= 2552 137
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 663 2557
imp 2558 89
imp 2324 2559
imp 2560 89
imp 2551 2561
imp 2562 89
+ 17 1714
= 2564 2501
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2563 2571
= 1 137
imp 416 2573
= 427 283
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 426 2579
imp 2580 89
imp 422 2581
imp 2582 89
imp 2574 2583
imp 2584 89
+ 777 320
= 486 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2585 2593
all 2594
spec 705 17 1043
spec 2595 122 2596
spec 2572 5 2597
mp 729 2598 1043
mp 2499 2550 2599
mp 584 2600 1043
mp 576 2491 2601
intro 2602
intro 2603
gen 2604
gen 2605
gen 2606
gen 2607
mp 735 2461 2608
intro 2609
imp 392 201
+ 158 1
= 2612 137
imp 2613 89
imp 595 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 398 2619
imp 2620 89
imp 2611 2621
imp 2622 89
imp 2623 89
all 2624
= 378 283
imp 2626 89
imp 377 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 422 2632
imp 2633 89
imp 614 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
spec 622 17 1043
spec 2639 5 2640
+ 283 533
= 532 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
spec 2647 1 1043
+ 5 70
* 17 0
+ 122 2652
= 2651 2653
spec 697 0 1043
= 486 1
+ 158 17
= 2657 1
* 122 0
+ 137 2659
= 1 2660
= 2660 1
+ 122 0
add0 122
law 2664
= 2660 138
mul0 17
law 2667
refl 2653
law 2669
subst 2666 2652 0 2668 2670
subst 2662 2663 122 2665 2671
subst 2661 2653 122 2672 2670
= 5 122
imp 392 2674
= 179 122
imp 2676 89
all 2677
imp 2678 89
+ 320 17
= 2680 137
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2679 2685
imp 2686 89
imp 398 2687
imp 2688 89
imp 2675 2689
imp 2690 89
imp 707 416
= 157 283
imp 2693 89
imp 663 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 713 2699
imp 2700 89
imp 2692 2701
imp 2702 89
imp 707 2573
+ 533 5
= 2705 283
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 595 2710
imp 2711 89
imp 713 2712
imp 2713 89
imp 2704 2714
imp 2715 89
imp 2716 2613
imp 2703 2717
imp 1759 416
= 7 777
imp 2720 89
all 2721
imp 2722 89
+ 1706 1
= 2724 777
imp 2725 89
imp 2723 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2324 2731
imp 2732 89
imp 2719 2733
imp 2734 89
= 1 283
imp 1759 2736
= 2552 777
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 663 2742
imp 2743 89
imp 2324 2744
imp 2745 89
imp 2737 2746
imp 2747 89
imp 2748 665
imp 2735 2749
all 2750
= 597 953
imp 2752 89
imp 595 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 398 2758
imp 2759 89
imp 591 2760
imp 2761 89
= 1 777
imp 392 2763
= 399 953
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 377 2769
imp 2770 89
imp 398 2771
imp 2772 89
imp 2764 2773
imp 2774 89
= 378 777
imp 2775 2776
imp 2762 2777
all 2778
all 2779
spec 693 122 1043
spec 2780 17 2781
spec 2751 1 2782
spec 2718 5 2783
mp 2623 2784 1043
mp 2691 2785 1043
subst 2658 122 2653 2673 2786
+ 1488 5
= 1 2657
= 2657 42
refl 427
law 2791
subst 2790 70 1488 1495 2792
subst 2789 427 2788 2793 2792
+ 5 1488
= 25 42
spec 15 5 1043
spec 2796 1488 2797
= 486 25
refl 2651
law 2800
subst 2799 70 1488 1495 2801
subst 2656 2795 2788 2798 2802
subst 2656 2788 427 2794 2803
subst 2656 427 2653 2787 2804
mp 2654 2655 2805
intro 2806
mp 699 2650 2807
intro 2808
mp 2649 1043 2809
intro 2810
gen 2811
mp 2625 2641 2812
intro 2813
dne 2814
intro 2815
gen 2816
gen 2817
gen 2818
mp 706 2610 2819
intro 2820
imp 707 392
+ 654 1
= 2823 283
imp 2824 89
imp 663 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 713 2830
imp 2831 89
imp 2822 2832
imp 2833 89
imp 2716 601
imp 2834 2835
imp 713 2836
imp 2748 668
imp 2735 2838
imp 2324 2839
all 2840
imp 2776 89
imp 377 2842
imp 2843 89
imp 2775 2844
imp 2762 2845
imp 398 2846
all 2847
all 2848
spec 687 122 1043
spec 2849 17 2850
spec 2841 5 2851
spec 2837 1 2852
mp 398 2853 2295
mp 608 2854 1043
mp 410 2855 1043
mp 379 1043 1043
intro 2857
intro 2858
mp 381 2856 2859
intro 2860
dne 2861
mp 379 1043 2862
intro 2863
+ 596 5
= 2865 1
mp 394 1043 1043
intro 2867
intro 2868
mp 409 1043 2869
intro 2870
dne 2871
mp 392 2872 1043
spec 3 1 1043
= 2865 13
= 596 1
* 0 5
spec 49 5 1043
= 596 1488
refl 69
law 2880
subst 2879 17 0 1043 2881
subst 2876 2877 0 2878 2882
refl 378
law 2884
subst 2875 69 0 2883 2885
subst 2866 2 1 2874 2886
subst 2866 1 122 2873 2887
mp 379 1043 2888
intro 2889
mp 763 2864 2890
intro 2891
dne 2892
intro 2893
intro 2894
gen 2895
gen 2896
gen 2897
gen 2898
mp 694 2821 2899
intro 2900
mp 605 1043 1043
intro 2902
intro 2903
mp 607 1043 2904
intro 2905
dne 2906
mp 398 2907 1043
= 2865 137
imp 2909 89
imp 717 2910
imp 2911 89
= 718 283
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 717 2917
imp 2918 89
imp 653 2914
imp 2920 89
+ 908 1
= 2922 777
imp 2923 89
imp 2723 2924
imp 2925 89
= 122 1
imp 708 89
imp 2927 2928
= 179 283
imp 2930 89
all 2931
imp 2932 89
+ 654 5
= 2934 283
imp 2935 89
imp 2933 2936
imp 2937 89
= 649 777
imp 2939 89
all 2940
imp 2941 89
+ 908 17
= 2943 777
imp 2944 89
imp 2942 2945
imp 2946 89
+ 498 1
= 2948 777
imp 2949 89
imp 2723 2950
imp 2951 89
= 137 5
imp 2953 671
imp 2954 89
imp 2952 2955
imp 2947 2956
= 628 953
imp 2958 89
all 2959
imp 2960 89
+ 913 122
= 2962 953
imp 2963 89
imp 2961 2964
imp 2965 89
= 7 953
imp 2967 89
all 2968
imp 2969 89
+ 1714 1
= 2971 953
imp 2972 89
imp 2970 2973
imp 2974 89
= 283 5
imp 2927 89
imp 2976 2977
imp 2978 89
imp 2975 2979
imp 2966 2980
all 2981
= 649 992
imp 2983 89
all 2984
imp 2985 89
+ 954 17
= 2987 992
imp 2988 89
imp 2986 2989
imp 2990 89
= 7 992
imp 2992 89
all 2993
imp 2994 89
+ 2511 1
= 2996 992
imp 2997 89
imp 2995 2998
imp 2999 89
= 777 5
imp 3001 671
imp 3002 89
imp 3000 3003
imp 2991 3004
all 3005
all 3006
v n9
= 649 3008
imp 3009 89
all 3010
imp 3011 89
+ 1098 17
= 3013 3008
imp 3014 89
imp 3012 3015
imp 3016 89
= 7 3008
imp 3018 89
all 3019
imp 3020 89
+ 2524 1
= 3022 3008
imp 3023 89
imp 3021 3024
imp 3025 89
imp 3026 673
imp 3017 3027
all 3028
all 3029
all 3030
v n10
= 655 3032
imp 3033 89
imp 653 3034
imp 3035 89
= 664 3032
imp 3037 89
imp 663 3038
imp 3039 89
imp 3040 673
imp 3036 3041
all 3042
all 3043
all 3044
all 3045
spec 680 283 1043
spec 3046 137 3047
spec 3031 122 3048
spec 3007 5 3049
spec 2982 1 3050
spec 2957 17 3051
mp 2938 3052 1043
mp 2921 3053 1043
mp 708 1043 1043
intro 3055
intro 3056
mp 2929 3054 3057
intro 3058
dne 3059
subst 2926 5 17 3060 1043
intro 3061
mp 653 1043 1043
mp 2913 3063 1043
intro 3064
mp 2921 3062 3065
mp 659 1043 3066
intro 3067
gen 3068
mp 2915 1043 3069
intro 3070
dne 3071
intro 3072
mp 2916 1043 1043
intro 3074
intro 3075
mp 2918 1043 3076
intro 3077
dne 3078
mp 2916 3073 3079
intro 3080
mp 717 1043 1043
intro 3082
intro 3083
mp 2918 1043 3084
intro 3085
dne 3086
mp 717 3081 3087
intro 3088
imp 707 2348
imp 713 2919
imp 3091 89
imp 3090 3092
mp 3091 1043 1043
intro 3094
intro 3095
mp 3093 1043 3096
intro 3097
dne 3098
mp 713 3099 1043
mp 2919 3089 3100
intro 3101
mp 598 1043 1043
intro 3103
intro 3104
mp 600 1043 3105
intro 3106
dne 3107
mp 598 3102 3108
intro 3109
mp 595 1043 1043
intro 3111
intro 3112
mp 600 1043 3113
intro 3114
dne 3115
mp 595 3110 3116
intro 3117
mp 601 3118 1043
mp 2912 1043 3119
intro 3120
gen 3121
mp 603 2908 3122
intro 3123
dne 3124
intro 3125
intro 3126
intro 3127
gen 3128
gen 3129
gen 3130
gen 3131
mp 688 2901 3132
intro 3133
= 283 203
imp 3135 89
all 3136
spec 348 137 1043
= 241 355
imp 3139 89
all 3140
imp 3141 89
= 241 627
imp 3143 89
all 3144
imp 3145 89
= 628 5
imp 3147 89
all 3148
imp 3149 89
imp 3150 245
imp 3146 3151
imp 118 245
imp 422 3153
all 3154
spec 135 51 1043
spec 3155 178 3156
spec 3152 137 3157
imp 112 353
spec 185 0 1043
spec 3159 17 3160
mp 2281 3161 2288
mp 3142 3158 3162
intro 3063
intro 3164
mp 658 1043 3165
intro 3166
dne 3167
mp 653 3163 3168
mp 2324 3138 3169
= 137 17
imp 669 89
imp 3171 3172
imp 3173 89
= 628 6
imp 3175 89
all 3176
imp 3177 89
* 203 137
+ 3179 122
= 3180 777
imp 3181 89
imp 3178 3182
imp 3183 89
* 203 17
+ 3185 5
= 3186 777
imp 3187 89
imp 183 3188
imp 3189 89
= 123 283
imp 3191 89
all 3192
imp 3193 89
+ 283 1
= 3195 122
imp 3196 89
all 3197
imp 3198 89
+ 777 1
= 3200 5
imp 3201 89
all 3202
imp 3203 89
= 8 777
imp 3205 89
all 3206
imp 3207 89
imp 3208 981
imp 3204 3209
spec 224 137 1043
spec 3210 17 3211
= 649 178
imp 3213 89
all 3214
imp 3215 89
* 6 122
+ 3217 17
= 3218 953
+ 58 137
= 3220 953
imp 3221 2226
imp 3219 3222
imp 3216 3223
= 628 355
imp 3225 89
all 3226
imp 3227 89
* 178 5
+ 3229 122
= 3230 992
* 178 1
+ 3232 283
= 3233 992
imp 3234 214
imp 3231 3235
imp 3228 3236
all 3237
+ 629 1
= 3239 627
imp 3240 89
all 3241
imp 3242 89
* 355 5
+ 3244 137
= 3245 3008
+ 360 17
= 3247 3008
imp 3248 214
imp 3246 3249
imp 3243 3250
all 3251
all 3252
= 635 3032
= 638 3032
imp 3255 214
imp 3254 3256
imp 633 3257
all 3258
all 3259
all 3260
v n11
= 635 3262
= 638 3262
imp 3264 214
imp 3263 3265
imp 633 3266
all 3267
all 3268
all 3269
all 3270
spec 647 777 1043
spec 3271 1 3272
spec 3261 5 3273
spec 3253 122 3274
spec 3238 17 3275
spec 3224 137 3276
mp 183 3277 1043
mp 3187 3278 1043
mp 3181 3279 1043
mp 3199 3212 3280
= 3239 178
imp 3282 89
all 3283
imp 3284 89
* 6 283
+ 3286 137
= 3287 953
+ 58 17
= 3289 953
imp 3290 3208
imp 3288 3291
imp 3285 3292
s 777
+ 3294 1
= 3295 355
imp 3296 89
all 3297
imp 3298 89
+ 3229 283
= 3300 992
+ 3232 122
= 3302 992
imp 3303 214
imp 3301 3304
imp 3299 3305
all 3306
s 953
+ 3308 1
= 3309 627
imp 3310 89
all 3311
imp 3312 89
+ 3244 777
= 3314 3008
imp 3315 3249
imp 3313 3316
all 3317
all 3318
spec 3261 122 3273
spec 3319 5 3320
spec 3307 137 3321
spec 3293 17 3322
mp 3178 3323 1043
mp 3181 3324 1043
mp 3187 3325 1043
mp 3194 3281 3326
mp 3171 1043 3327
+ 3179 5
= 3180 3329
+ 1 137
= 3331 42
imp 3332 3171
+ 1 283
= 3334 13
imp 3335 2976
all 3336
spec 46 122 1043
spec 3337 5 3338
spec 3333 3179 3339
= 3287 1
= 953 1
= 3218 3289
refl 137
law 3344
subst 2736 137 17 3327 3345
refl 3186
law 3347
subst 3343 17 137 3346 3348
= 1 3218
subst 3350 3186 777 1043 3348
subst 3342 3186 3329 3349 3351
subst 3341 777 3329 3352 1043
mp 3330 3340 3353
mp 669 3328 3354
intro 3355
intro 3356
mp 3187 1043 1043
intro 3358
intro 3359
mp 3189 1043 3360
intro 3361
dne 3362
mp 3187 3357 3363
intro 3364
mp 183 1043 1043
intro 3366
intro 3367
mp 3189 1043 3368
intro 3369
dne 3370
mp 183 3365 3371
intro 3372
+ 1492 17
= 3374 953
imp 3375 89
imp 2263 3376
imp 3377 89
subst 3378 283 203 1043 1043
mp 3190 3373 3379
intro 3380
mp 3181 1043 1043
intro 3382
intro 3383
mp 3183 1043 3384
intro 3385
dne 3386
mp 3181 3381 3387
intro 3388
mp 3178 1043 1043
intro 3390
intro 3391
mp 3183 1043 3392
intro 3393
dne 3394
mp 3178 3389 3395
intro 3396
= 3239 5
imp 3398 89
all 3399
imp 3400 89
+ 1875 137
= 3402 953
imp 3403 89
imp 3401 3404
imp 3405 89
subst 3406 283 203 1043 1043
mp 3184 3397 3407
mp 3174 1043 3408
intro 3409
gen 3410
mp 3137 3170 3411
intro 3412
dne 3413
intro 3414
intro 3415
gen 3416
gen 3417
gen 3418
gen 3419
gen 3420
gen 3421
mp 681 3134 3422
intro 3423
* 629 17
+ 3425 137
s 3426
+ 3427 1
= 3428 3426
imp 3429 89
all 3430
imp 3431 89
spec 191 635 1043
* 629 5
+ 3434 122
+ 3435 1
= 3436 3426
imp 3437 89
all 3438
imp 3439 89
= 3428 3435
imp 3441 89
all 3442
imp 3443 89
* 3294 122
+ 3445 283
s 3446
+ 3447 1
* 3294 17
+ 3449 137
= 3448 3450
imp 3451 89
all 3452
imp 3453 89
+ 3450 1
= 3455 5
imp 3456 89
all 3457
imp 3458 89
= 3448 5
imp 3460 89
all 3461
imp 3462 89
imp 3459 3463
imp 3454 3464
* 3308 137
+ 3466 777
s 3467
+ 3468 1
= 3469 17
imp 3470 89
all 3471
imp 3472 89
= 3469 5
imp 3474 89
all 3475
imp 3476 89
imp 118 3477
imp 3473 3478
all 3479
s 635
spec 135 3481 1043
spec 3480 638 3482
spec 3465 635 3483
+ 3425 629
+ 3485 1
= 3486 3435
imp 3487 89
all 3488
imp 3489 89
= 3428 3485
imp 3491 89
all 3492
imp 3493 89
+ 3445 3294
= 3448 3495
imp 3496 89
all 3497
imp 3498 89
+ 3495 1
= 3500 5
imp 3501 89
all 3502
imp 3503 89
imp 3504 3463
imp 3499 3505
+ 634 627
spec 3480 3507 3482
spec 3506 638 3508
+ 3425 627
+ 3510 1
= 3511 3485
imp 3512 89
all 3513
imp 3514 89
= 3428 3510
imp 3516 89
all 3517
imp 3518 89
+ 3445 629
= 3448 3520
imp 3521 89
all 3522
imp 3523 89
+ 3520 1
= 3525 5
imp 3526 89
all 3527
imp 3528 89
imp 3529 3463
imp 3524 3530
+ 634 355
spec 3480 3532 3482
spec 3531 3507 3533
= 3481 3532
= 3427 1
imp 3536 3463
spec 120 3481 1043
spec 3537 3532 3538
= 1 3510
addS 634 122
law 3541
refl 3532
law 3543
subst 3540 3532 3481 3542 3544
mp 3535 3539 3545
mp 3519 3534 3546
+ 3425 1
= 3548 3425
imp 3549 89
all 3550
imp 3551 89
+ 3445 1
= 3553 3445
imp 3554 89
all 3555
imp 3556 89
+ 3445 5
= 3525 3558
imp 3559 89
all 3560
imp 3561 89
imp 3401 3562
imp 3557 3563
+ 3466 1
= 3565 3466
imp 3566 89
all 3567
imp 3568 89
+ 3466 17
+ 3570 1
+ 3466 5
= 3571 3572
imp 3573 89
all 3574
imp 3575 89
imp 118 3576
imp 3569 3577
all 3578
s 992
* 3580 283
+ 3581 1
= 3582 122
imp 3583 89
all 3584
imp 3585 89
+ 3581 17
+ 3587 1
= 3588 145
imp 3589 89
all 3590
imp 3591 89
imp 118 3592
imp 3586 3593
all 3594
all 3595
spec 154 634 1043
spec 3596 634 3597
spec 3579 355 3598
spec 3564 627 3599
spec 107 634 1043
mp 3552 3600 3601
mp 633 3602 1043
mp 3515 3547 3603
mp 3494 3509 3604
+ 3434 1
= 3606 3435
imp 3607 89
all 3608
imp 3609 89
= 3486 3434
imp 3611 89
all 3612
imp 3613 89
= 3500 3449
imp 3615 89
all 3616
imp 3617 89
+ 3449 1
= 3619 5
imp 3620 89
all 3621
imp 3622 89
imp 3623 3504
imp 3618 3624
+ 3466 3308
+ 3626 1
= 3627 17
imp 3628 89
all 3629
imp 3630 89
= 3627 5
imp 3632 89
all 3633
imp 3634 89
imp 118 3635
imp 3631 3636
all 3637
spec 135 3507 1043
spec 3638 637 3639
spec 3625 638 3640
* 629 178
+ 3642 1
= 3643 3434
imp 3644 89
all 3645
imp 3646 89
= 3486 3642
imp 3648 89
all 3649
imp 3650 89
* 3294 355
= 3500 3652
imp 3653 89
all 3654
imp 3655 89
+ 3652 1
= 3657 5
imp 3658 89
all 3659
imp 3660 89
imp 3661 3504
imp 3656 3662
* 627 6
spec 3638 3664 3639
spec 3663 637 3665
= 3507 3664
= 3485 1
imp 3668 3504
spec 120 3507 1043
spec 3669 3664 3670
= 1 3642
mulS 627 5
law 3673
refl 3664
law 3675
subst 3672 3664 3507 3674 3676
mp 3667 3671 3677
mp 3651 3666 3678
= 3239 629
imp 3680 89
all 3681
imp 3682 89
= 3295 3294
imp 3684 89
all 3685
imp 3686 89
* 3294 5
= 3657 3688
imp 3689 89
all 3690
imp 3691 89
imp 2263 3692
imp 3687 3693
= 3309 3308
imp 3695 89
all 3696
imp 3697 89
* 3308 17
+ 3699 1
* 3308 5
= 3700 3701
imp 3702 89
all 3703
imp 3704 89
imp 118 3705
imp 3698 3706
all 3707
+ 3580 1
= 3709 122
imp 3710 89
all 3711
imp 3712 89
* 3580 17
+ 3714 1
= 3715 158
imp 3716 89
all 3717
imp 3718 89
imp 118 3719
imp 3713 3720
all 3721
all 3722
spec 167 627 1043
spec 3723 627 3724
spec 3708 6 3725
spec 3694 1 3726
spec 107 627 1043
mp 3683 3727 3728
mp 196 3729 1043
mp 3647 3679 3730
mp 3614 3641 3731
= 638 638
spec 3608 17 1043
refl 638
law 3735
mp 3733 3734 3736
intro 3737
mp 3610 3732 3738
mp 3490 3605 3739
mp 3444 3484 3740
= 638 635
= 3435 1
imp 3743 3459
spec 120 638 1043
spec 3744 635 3745
= 1 3426
refl 635
law 3748
subst 3747 635 283 1043 3749
subst 3743 283 635 3750 1043
mp 3742 3746 3751
mp 3440 3741 3752
mp 3432 3433 3753
intro 3754
imp 214 89
spec 625 1 1043
spec 624 5 3757
mp 3756 3758 1043
mp 196 3755 3759
intro 3760
dne 3761
intro 3762
intro 3763
intro 3764
gen 3765
gen 3766
gen 3767
gen 3768
gen 3769
gen 3770
mp 648 3424 3771
intro 3772
imp 2201 89
spec 220 1 1043
spec 219 5 3775
imp 131 89
= 8 122
imp 3778 89
all 3779
imp 3780 89
imp 3777 3781
spec 216 5 1043
spec 3782 1 3783
mp 210 3784 1043
mp 214 3776 3785
imp 670 131
spec 120 5 1043
spec 3787 1 3788
refl 1
law 3790
subst 2201 1 5 1043 3791
mp 114 3789 3792
mp 118 1043 3793
intro 3794
mp 3774 3786 3795
intro 3796
gen 3797
gen 3798
mp 626 3773 3799
intro 3800
= 378 137
imp 3802 89
imp 377 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 245 3811
spec 390 5 1043
spec 3812 1 3813
spec 2285 1 2286
spec 112 1 1043
mp 112 3815 3816
subst 201 0 1 1043 2291
mp 201 1043 3818
intro 3819
mp 2283 3817 3820
mp 245 3814 3821
imp 2625 89
imp 707 201
imp 668 89
all 3825
imp 3826 89
imp 713 3827
imp 3828 89
imp 3824 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
spec 3832 5 1043
imp 601 2834
imp 668 2735
all 3837
imp 2844 2762
all 3839
all 3840
spec 612 122 1043
spec 3841 17 3842
spec 3838 5 3843
spec 3836 1 3844
mp 382 3845 1043
mp 608 3835 3846
intro 3847
mp 3834 1043 3848
intro 3849
gen 3850
mp 384 1043 3851
intro 3852
dne 3853
mp 3823 1043 3854
intro 3855
gen 3856
mp 387 3822 3857
intro 3858
dne 3859
mp 621 1043 3860
intro 3861
= 0 0
imp 201 3863
* 5 0
+ 3865 1
= 3866 17
imp 3867 89
imp 426 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 245 3873
imp 3874 89
imp 3864 3875
imp 3876 89
spec 619 0 1043
intro 2291
mp 3864 1043 3879
imp 245 2283
spec 199 0 1043
spec 3881 1 3882
mp 245 3883 1043
subst 2201 1 0 1043 3791
mp 2282 3884 3885
intro 3886
dne 3887
intro 3888
mp 3874 3880 3889
intro 3890
mp 3877 3878 3891
intro 3892
mp 621 1043 3893
intro 3894
mp 202 3862 3895
intro 3896
dne 3897
gen 3898
gen 3899
mp 623 3801 3900
intro 3901
spec 3881 17 3882
= 241 178
imp 3904 89
all 3905
imp 3906 89
imp 196 245
imp 3907 3908
spec 3155 203 3156
spec 3909 17 3910
spec 3159 1 3160
mp 112 3912 3816
mp 353 3911 3913
mp 381 1043 2299
intro 3915
dne 3916
mp 377 3914 3917
mp 398 3903 3918
refl 17
law 3920
subst 393 17 0 1043 3921
mp 2276 3919 3922
intro 3923
dne 3924
intro 3925
mp 591 1043 3926
spec 602 1 1043
mp 382 3928 1043
intro 3929
intro 3930
mp 605 3927 3931
intro 3932
intro 3933
gen 3934
gen 3935
gen 3936
gen 3937
mp 613 3902 3938
intro 3939
+ 122 69
+ 0 70
= 3941 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
spec 496 1 1043
spec 495 5 3950
+ 137 69
= 3952 3942
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
+ 137 70
= 3941 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
+ 137 158
+ 283 320
= 3968 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
+ 283 158
+ 17 320
= 3977 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
= 3968 3978
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3985 3992
imp 3976 3993
+ 283 531
= 3995 543
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
= 3995 534
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 541 4009
imp 4002 4010
all 4011
spec 529 1 1043
spec 528 5 4013
spec 4012 17 4014
spec 3994 0 4015
+ 122 70
= 3952 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
= 486 3969
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 3985 4031
spec 553 1 1043
spec 552 17 4033
spec 4032 5 4034
+ 283 1714
+ 17 944
= 4036 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 3985
imp 987 4045
= 320 777
imp 4047 89
all 4048
imp 4049 89
+ 122 2511
+ 17 2399
= 4051 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 541
imp 4050 4060
all 4061
spec 563 1 1043
spec 562 122 4063
spec 4062 17 4064
spec 4046 5 4065
mp 573 1043 1043
intro 4067
intro 4068
mp 575 1043 4069
intro 4070
dne 4071
mp 572 4072 1271
intro 4073
dne 4074
mp 291 4066 4075
mp 508 4076 1043
mp 4024 4035 4077
mp 3967 4016 4078
spec 566 1 1043
spec 565 17 4080
mp 575 1043 1292
intro 4082
dne 4083
mp 295 4081 4084
mp 3959 4079 4085
mp 3949 3951 4086
mp 270 1043 4087
mp 291 1043 4075
imp 781 295
imp 287 4090
all 4091
imp 4092 89
imp 987 4093
imp 4094 89
imp 4095 89
imp 278 4096
mp 4095 1043 1043
intro 4098
intro 4099
mp 4097 1043 4100
intro 4101
dne 4102
mp 4092 1043 1043
intro 4104
intro 4105
mp 4094 4103 4106
intro 4107
dne 4108
spec 4091 1 4109
+ 283 69
= 4111 3942
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
spec 495 122 3950
= 4111 3960
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
+ 777 158
= 4127 3969
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
= 4127 3978
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 3985 4141
imp 4134 4142
+ 953 531
= 4144 543
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
= 4144 534
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 541 4158
imp 4151 4159
all 4160
spec 528 122 4013
spec 4161 17 4162
spec 4143 0 4163
+ 283 70
= 3952 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
spec 4032 122 4034
= 2512 4052
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 3985
imp 1022 4181
= 320 953
imp 4183 89
all 4184
imp 4185 89
+ 122 2524
+ 17 2526
= 4187 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 541
imp 4186 4196
all 4197
spec 562 137 4063
spec 4198 17 4199
spec 4182 122 4200
mp 287 4201 1043
+ 137 944
= 4036 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
+ 777 2511
= 4211 4052
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
+ 17 2511
+ 777 2399
= 4219 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4218 4227
+ 17 2524
= 4229 2527
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4195 4236
all 4237
spec 553 137 1043
spec 4238 122 4239
spec 4228 17 4240
mp 4210 4241 1043
mp 2508 4202 4242
mp 4172 4173 4243
mp 4126 4164 4244
mp 295 4081 1043
mp 3959 4245 4246
mp 4118 4119 4247
mp 291 4110 4248
mp 287 4249 1043
intro 4250
intro 4251
gen 4252
mp 578 4089 4253
intro 4254
mp 581 4088 4255
intro 4256
intro 4257
intro 4258
gen 4259
gen 4260
gen 4261
gen 4262
mp 590 3940 4263
intro 4264
+ 0 533
= 532 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
+ 17 2659
= 4274 487
imp 4275 89
all 4276
imp 4277 89
spec 4271 0 1043
+ 5 2652
= 4280 3942
spec 4276 1 1043
= 4274 1
= 158 1
+ 0 158
= 1 4285
= 4285 1
+ 0 1488
spec 3 1488 1043
= 4285 2
refl 3942
law 4291
subst 4290 70 1488 1495 4292
subst 4287 4288 1488 4289 4293
subst 4286 3942 1488 4294 4292
subst 4284 1488 3942 4295 1495
subst 1491 70 5 1043 1497
subst 670 70 3942 4296 4297
+ 5 0
add0 5
law 4300
= 4274 25
refl 4280
law 4303
subst 4302 2652 0 2668 4304
subst 4283 4299 5 4301 4305
subst 4283 5 3942 4298 4306
mp 4281 4282 4307
intro 4308
mp 4278 4279 4309
intro 4310
mp 4273 1043 4311
intro 4312
gen 4313
mp 255 1043 4314
intro 4315
dne 4316
intro 4317
gen 4318
gen 4319
mp 567 4265 4320
intro 4321
+ 122 944
= 2500 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
+ 137 2399
= 2512 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
+ 777 2524
+ 283 2526
= 4339 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
* 953 596
+ 283 4348
= 4349 4331
imp 4350 89
all 4351
imp 4352 89
spec 4345 69 1043
* 777 69
+ 137 4355
* 777 70
+ 122 4357
= 4356 4358
spec 4351 70 1043
= 4349 1
* 1335 5
+ 137 4362
* 953 122
* 4364 17
+ 283 4365
= 4366 1
+ 283 1335
= 4368 1
= 2500 1
+ 122 1713
* 4364 5
+ 137 4372
= 4373 1
* 17 777
* 1 4375
+ 4376 122
* 953 158
+ 137 4378
= 1 4379
= 4379 1
+ 122 4376
= 138 3331
spec 15 122 1043
spec 4383 4376 4384
= 4379 138
= 4378 1
* 777 1488
* 953 1591
= 4389 1
* 1 1335
* 5 4364
= 4392 59
* 1 953
= 2399 4394
spec 66 777 1043
spec 4395 17 4396
refl 4391
law 4398
subst 4393 1335 4375 4397 4399
* 1 777
* 4401 17
* 5 953
* 4403 1
* 5 2399
= 4404 4405
spec 85 777 1998
spec 4406 17 4407
* 944 17
* 2511 122
= 4410 1492
spec 4395 1 4396
refl 4409
law 4413
subst 4411 944 4401 4412 4414
= 1 4410
* 2511 1
* 953 59
= 4417 4418
* 2524 1
* 992 59
= 4420 4421
all 4422
spec 86 777 1043
spec 4423 1 4424
spec 4419 17 4425
subst 4416 4409 4388 4426 4414
subst 4390 4409 4402 4415 4427
subst 4390 4402 4391 4408 4428
subst 4390 4391 4376 4400 4429
= 4378 2399
refl 4357
law 4432
subst 4431 70 1488 1495 4433
subst 4387 4388 4376 4430 4434
refl 4358
law 4436
subst 4386 4357 4376 4435 4437
subst 4381 4382 4377 4385 4438
subst 4380 4358 4377 4439 4437
= 4373 138
= 4372 1
* 4375 1
* 122 953
* 4444 5
= 4445 1
* 17 4401
* 122 4403
= 4448 1
* 1488 777
spec 2027 777 2028
* 70 777
* 158 953
= 4453 4394
refl 4452
law 4455
subst 4454 70 1488 1495 4456
= 1 4453
spec 1894 777 2038
subst 4458 4452 4447 4459 4456
subst 4449 4452 4450 4457 4460
subst 4449 4450 4376 4451 4461
* 17 944
* 122 2511
= 4464 320
refl 4463
law 4466
subst 4465 944 4401 4412 4467
* 4444 1
* 122 2399
= 4469 4470
spec 2036 777 2037
spec 4471 1 4472
subst 4446 4463 4447 4468 4473
subst 4446 4447 4376 4462 4474
= 4372 64
refl 1713
law 4477
subst 4476 1335 4375 4397 4478
subst 4442 4443 4376 4475 4479
refl 4371
law 4481
subst 4441 1713 4376 4480 4482
subst 4374 4382 4377 4385 4483
subst 4374 4377 4358 4440 4484
+ 137 64
= 2500 4486
= 1 4364
refl 1335
law 4489
subst 4488 1335 283 1043 4490
refl 501
law 4492
subst 4487 283 1335 4491 4493
subst 4370 4371 4358 4485 4494
subst 4369 501 4358 4495 1043
+ 283 1488
= 4366 4497
refl 4363
law 4499
subst 4498 1335 283 1043 4500
subst 4367 499 4358 4496 4501
* 5 4375
+ 4503 137
= 1 4366
+ 137 4503
= 3195 3334
spec 15 137 1043
spec 4507 4503 4508
= 4366 3195
= 4365 1
* 4375 5
* 4444 17
= 4513 1
* 5 777
* 17 4515
* 17 953
* 122 4517
= 4518 1
* 1817 777
= 2020 2043
spec 1895 17 1896
spec 4521 777 4522
* 69 777
* 596 953
= 4525 4394
spec 1493 5 1494
refl 4524
law 4528
subst 4526 69 1817 4527 4529
= 1 4525
= 754 1975
spec 2036 5 2037
spec 4532 777 4533
subst 4531 4524 4516 4534 4529
subst 4519 4524 4520 4530 4535
subst 4519 4520 4503 4523 4536
* 17 1714
* 122 1093
= 4539 320
spec 4395 5 4396
refl 4538
law 4542
subst 4540 1714 4515 4541 4543
spec 4471 5 4472
subst 4514 4538 4516 4544 4545
subst 4514 4516 4503 4537 4546
= 4365 1488
refl 4362
law 4549
subst 4548 1335 4375 4397 4550
subst 4511 4512 4503 4547 4551
subst 4510 4362 4503 4552 4500
subst 4367 4506 4504 4509 4553
subst 4505 4363 4504 4554 4500
= 4349 3195
= 4348 1
* 777 1817
* 953 801
= 4559 1
* 5 1335
* 17 4364
= 4562 70
refl 4561
law 4564
subst 4563 1335 4375 4397 4565
* 4515 17
* 4517 1
* 17 2399
= 4568 4569
spec 1895 777 1896
spec 4570 17 4571
* 1714 17
* 1093 122
= 4574 1492
refl 4573
law 4576
subst 4575 1714 4515 4541 4577
= 1 4574
* 1093 1
* 953 70
= 4580 4581
spec 4423 5 4424
spec 4582 17 4583
subst 4579 4573 4558 4584 4577
subst 4560 4573 4567 4578 4585
subst 4560 4567 4561 4572 4586
subst 4560 4561 4503 4566 4587
= 4348 2399
refl 4355
law 4590
subst 4589 69 1817 4527 4591
subst 4557 4558 4503 4588 4592
refl 4356
law 4594
subst 4556 4355 4503 4593 4595
subst 4361 4506 4504 4509 4596
subst 4361 4504 4363 4555 4597
subst 4361 4363 4358 4502 4598
mp 4359 4360 4599
intro 4600
mp 4353 4354 4601
intro 4602
mp 4347 1043 4603
intro 4604
gen 4605
mp 504 1043 4606
intro 4607
dne 4608
mp 4338 1043 4609
intro 4610
gen 4611
mp 507 1043 4612
intro 4613
dne 4614
mp 4330 1043 4615
intro 4616
gen 4617
mp 557 1043 4618
intro 4619
dne 4620
intro 4621
intro 4622
gen 4623
gen 4624
gen 4625
gen 4626
mp 564 4322 4627
intro 4628
spec 2506 1 1043
= 534 532
spec 2494 5 1043
+ 137 1706
= 1 4633
refl 532
law 4635
subst 4634 532 534 1043 4636
mp 4631 4632 4637
intro 4638
mp 2496 4630 4639
intro 4640
mp 2508 1043 4641
intro 4642
gen 4643
mp 537 1043 4644
intro 4645
dne 4646
mp 2499 1043 4647
intro 4648
gen 4649
mp 540 1043 4650
intro 4651
dne 4652
intro 4653
gen 4654
gen 4655
gen 4656
mp 554 4629 4657
intro 4658
= 4036 4323
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
= 4211 4331
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
+ 953 2524
= 4674 4340
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
* 3008 5
+ 992 4682
* 3008 1
+ 777 4684
= 4683 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
* 992 143
+ 953 4693
= 4694 4340
imp 4695 89
all 4696
imp 4697 89
spec 4690 145 1043
* 953 145
+ 777 4700
* 953 25
+ 137 4702
= 4701 4703
spec 4696 25 1043
= 4694 1
+ 777 4364
+ 4707 2511
* 992 137
+ 953 4709
* 992 17
+ 4710 4711
= 4712 1
+ 283 1093
+ 4714 2511
+ 777 1098
+ 4716 4711
= 4717 1
+ 2512 1093
+ 777 4711
+ 4720 1098
= 4721 1
+ 4331 1093
+ 283 2524
+ 4724 1098
= 4725 1
+ 4517 137
+ 4394 4727
* 992 145
+ 283 4729
= 1 4730
= 4730 1
+ 4394 4517
+ 137 4733
* 5 992
* 122 992
+ 4735 4736
+ 283 4737
= 4738 1
+ 137 4517
+ 4394 4740
+ 283 4736
+ 4735 4742
+ 4735 1
= 4743 4744
spec 4507 4517 4508
refl 4741
law 4747
subst 4745 4740 4727 4746 4748
+ 283 4744
+ 4735 3195
= 4750 4751
+ 777 8
+ 5 3200
= 4753 4754
all 4755
spec 34 137 1043
spec 4756 4394 4757
spec 4752 4517 4758
subst 4739 4741 4728 4749 4759
= 4730 3195
= 4729 1
* 953 42
+ 5 122
* 992 4764
= 4765 1
+ 2399 1093
+ 2524 1098
= 4768 1
+ 4394 1093
+ 4735 1098
= 4771 4744
* 1 992
= 2526 4773
spec 66 953 1043
spec 4774 17 4775
refl 4770
law 4777
subst 4772 1093 4517 4776 4778
+ 1 1098
= 4768 4780
spec 4774 1 4775
refl 4767
law 4783
subst 4781 2399 4394 4782 4784
subst 4769 4770 4733 4779 4785
* 992 8
+ 2524 2526
= 4787 4788
* 3008 8
+ 4682 4684
= 4790 4791
all 4792
spec 74 953 1043
spec 4793 1 4794
spec 4789 17 4795
subst 4766 4767 4733 4786 4796
= 4729 2526
+ 1 122
= 123 4799
spec 15 17 1043
spec 4800 1 4801
refl 4702
law 4803
subst 4798 25 42 4802 4804
subst 4762 4763 4733 4797 4805
refl 4703
law 4807
subst 4761 4702 4733 4806 4808
subst 4732 4734 4728 4760 4809
subst 4731 4703 4728 4810 4808
+ 4394 137
+ 4812 4517
+ 4735 283
+ 4814 4736
= 4815 1
+ 4814 1
= 4817 4751
* 17 3008
+ 4819 5
+ 4820 1
+ 4819 8
= 4821 4822
all 4823
spec 23 4394 1043
spec 4824 137 4825
spec 4818 4517 4826
subst 4816 4741 4728 4749 4827
+ 4812 1093
+ 4814 1098
= 4830 4817
refl 4829
law 4832
subst 4831 1093 4517 4776 4833
= 4725 4780
= 4724 1
+ 137 4394
spec 4507 4394 4508
= 4724 3195
refl 4331
law 4840
subst 4839 2399 4394 4782 4841
subst 4836 4837 4812 4838 4842
refl 4723
law 4844
subst 4835 4331 4812 4843 4845
subst 4726 4829 4813 4834 4846
subst 4726 4813 4728 4828 4847
subst 4726 4728 4703 4811 4848
= 4721 4780
refl 4719
law 4851
subst 4850 2512 4331 1043 4852
subst 4722 4723 4703 4849 4853
+ 4517 283
+ 4403 4855
= 1 4721
+ 4403 283
+ 4858 4517
* 17 992
+ 4860 777
+ 4861 4736
= 4862 1
+ 283 4517
+ 4403 4864
+ 777 4736
+ 4860 4866
+ 4860 1
= 4867 4868
+ 1 777
= 3200 4870
spec 15 283 1043
spec 4871 4517 4872
refl 4865
law 4874
subst 4869 4864 4855 4873 4875
+ 4861 1
+ 4860 3200
= 4877 4878
* 122 3008
+ 4880 5
+ 4881 1
+ 4880 8
= 4882 4883
all 4884
spec 23 4403 1043
spec 4885 283 4886
spec 4879 4517 4887
subst 4863 4865 4856 4876 4888
+ 4858 1093
+ 4861 1098
= 4891 4877
refl 4890
law 4893
subst 4892 1093 4517 4776 4894
= 4720 1
+ 283 4403
spec 4871 4403 4872
= 4720 3200
spec 4774 5 4775
refl 2512
law 4901
subst 4899 2511 4403 4900 4902
subst 4896 4897 4858 4898 4903
subst 4850 2512 4858 4904 4852
subst 4722 4890 4859 4895 4905
subst 4722 4859 4856 4889 4906
subst 4857 4719 4856 4907 4852
+ 4855 4403
+ 4736 777
+ 4910 4860
= 4911 1
+ 4517 4858
+ 4736 4868
+ 4736 1
+ 4860 4915
= 4914 4916
* 137 3008
+ 4918 8
+ 4918 1
+ 5 4920
= 4919 4921
all 4922
spec 34 4517 1043
spec 4923 4403 4924
spec 4917 283 4925
+ 4517 4897
+ 777 4860
+ 4736 4928
= 4929 4915
refl 4927
law 4931
subst 4930 4897 4858 4898 4932
+ 4910 1
+ 4736 3200
= 4934 4935
+ 4918 5
+ 4937 1
= 4938 4919
all 4939
spec 23 4517 1043
spec 4940 283 4941
spec 4936 4403 4942
subst 4912 4927 4913 4933 4943
subst 4912 4913 4856 4926 4944
+ 4855 2511
+ 4910 4711
= 4947 4934
refl 4946
law 4949
subst 4948 2511 4403 4900 4950
+ 1 4711
= 4717 4952
= 4716 1
= 4716 3200
refl 4714
law 4956
subst 4955 1093 4517 4776 4957
subst 4954 4864 4855 4873 4958
refl 4715
law 4960
subst 4953 4714 4855 4959 4961
subst 4718 4946 4909 4951 4962
subst 4718 4909 4856 4945 4963
subst 4718 4856 4719 4908 4964
subst 4718 4719 4703 4854 4965
= 4712 4952
refl 4708
law 4968
subst 4967 4707 4714 1043 4969
subst 4713 4715 4703 4966 4970
+ 4444 777
+ 4403 4972
= 1 4712
+ 4972 4403
* 137 992
+ 4976 953
+ 4977 4860
= 4978 1
+ 4403 777
+ 4444 4980
+ 4976 4868
+ 4976 1
+ 4860 4983
= 4982 4984
* 283 3008
+ 4986 8
+ 4986 1
+ 5 4988
= 4987 4989
all 4990
spec 34 4444 1043
spec 4991 4403 4992
spec 4985 777 4993
+ 777 4403
+ 4444 4995
+ 953 4860
+ 4976 4997
= 4998 4983
+ 953 1
+ 1 953
= 5000 5001
spec 15 777 1043
spec 5002 4403 5003
refl 4996
law 5005
subst 4999 4995 4980 5004 5006
+ 4977 1
+ 4976 5000
= 5008 5009
+ 4986 5
+ 5011 1
= 5012 4987
all 5013
spec 23 4444 1043
spec 5014 777 5015
spec 5010 4403 5016
subst 4979 4996 4981 5007 5017
subst 4979 4981 4973 4994 5018
+ 4972 2511
+ 4977 4711
= 5021 5008
refl 5020
law 5023
subst 5022 2511 4403 4900 5024
= 4710 1
+ 777 4444
spec 5002 4444 5003
= 4710 5000
spec 4774 122 4775
refl 4707
law 5031
subst 5029 4364 4444 5030 5032
subst 5026 5027 4972 5028 5033
subst 4967 4707 4972 5034 4969
subst 4713 5020 4975 5025 5035
subst 4713 4975 4973 5019 5036
subst 4974 4708 4973 5037 4969
+ 4403 4444
+ 777 5039
+ 4860 4976
+ 953 5041
= 5042 1
+ 4403 5027
+ 953 4976
+ 4860 5045
= 5046 4868
refl 5044
law 5048
subst 5047 5027 4972 5028 5049
+ 953 4868
+ 4860 5000
= 5051 5052
+ 992 8
+ 992 1
+ 5 5055
= 5054 5056
all 5057
spec 34 777 1043
spec 5058 4403 5059
spec 5053 4444 5060
subst 5043 5044 4973 5050 5061
= 4694 5000
= 4693 1
* 953 4764
+ 17 137
* 992 5066
= 5067 1
+ 2511 4364
+ 4711 4709
= 5070 1
+ 4403 4364
+ 4860 4709
= 5073 4868
refl 5072
law 5075
subst 5074 4364 4444 5030 5076
+ 1 4709
= 5070 5078
refl 5069
law 5080
subst 5079 2511 4403 4900 5081
subst 5071 5072 5039 5077 5082
* 992 25
+ 4711 2526
= 5084 5085
spec 4793 5 4794
spec 5086 122 5087
subst 5068 5069 5039 5083 5088
= 4693 2526
spec 4383 5 4384
refl 4700
law 5092
subst 5090 145 4764 5091 5093
subst 5064 5065 5039 5089 5094
refl 4701
law 5096
subst 5063 4700 5039 5095 5097
subst 4706 5040 4973 5062 5098
subst 4706 4973 4708 5038 5099
subst 4706 4708 4703 4971 5100
mp 4704 4705 5101
intro 5102
mp 4698 4699 5103
intro 5104
mp 4692 1043 5105
intro 5106
gen 5107
mp 4334 1043 5108
intro 5109
dne 5110
mp 4681 1043 5111
intro 5112
gen 5113
mp 4337 1043 5114
intro 5115
dne 5116
mp 4673 1043 5117
intro 5118
gen 5119
mp 504 1043 5120
intro 5121
dne 5122
mp 4666 1043 5123
intro 5124
gen 5125
mp 507 1043 5126
intro 5127
dne 5128
intro 5129
intro 5130
gen 5131
gen 5132
gen 5133
gen 5134
mp 530 4659 5135
intro 5136
+ 122 156
= 533 5138
imp 5139 89
all 5140
imp 5141 89
= 533 156
imp 5143 89
all 5144
imp 5145 89
+ 137 5
= 500 5147
imp 5148 89
all 5149
imp 5150 89
= 500 137
imp 5152 89
all 5153
imp 5154 89
imp 5151 5155
imp 1140 5156
= 944 18
imp 5158 89
all 5159
imp 5160 89
= 944 17
imp 5162 89
all 5163
imp 5164 89
imp 5161 5165
imp 1198 5166
all 5167
spec 484 122 1043
spec 5168 17 5169
spec 5157 158 5170
= 158 158
spec 5144 5 1043
refl 158
law 5174
mp 5172 5173 5175
intro 5176
mp 5146 5171 5177
= 320 486
spec 5140 1 1043
= 531 1
= 1 5138
refl 486
law 5183
subst 5182 486 487 1043 5184
+ 0 531
= 1 5186
= 5186 1
+ 0 1492
spec 3 1492 1043
= 5186 2
refl 487
law 5192
subst 5191 320 1492 2004 5193
subst 5188 5189 1492 5190 5194
subst 5187 487 1492 5195 5193
subst 5181 1492 487 5196 2004
subst 5181 487 486 5185 5197
mp 5179 5180 5198
intro 5199
mp 5142 5178 5200
mp 558 1043 5201
intro 5202
gen 5203
mp 490 1043 5204
intro 5205
dne 5206
mp 324 1043 5207
intro 5208
gen 5209
mp 493 1043 5210
intro 5211
dne 5212
intro 5213
gen 5214
gen 5215
mp 497 5137 5216
intro 5217
+ 5 17
= 320 5219
imp 5220 89
all 5221
imp 5222 89
= 533 18
imp 5224 89
all 5225
imp 5226 89
imp 5227 1250
imp 1136 5228
= 500 18
imp 5230 89
all 5231
imp 5232 89
imp 5233 1140
imp 1649 5234
all 5235
spec 479 17 1043
spec 5236 1 5237
spec 5229 5 5238
mp 475 5239 1043
spec 2796 1 2797
subst 1250 8 13 5241 1043
mp 5223 5240 5242
intro 5243
intro 5244
gen 5245
gen 5246
gen 5247
mp 485 5218 5248
intro 5249
+ 122 17
= 533 5251
imp 5252 89
all 5253
+ 137 122
+ 5255 1
= 5256 137
imp 5257 89
all 5258
imp 5259 89
spec 102 137 1043
subst 1198 0 17 3922 5261
intro 5262
= 123 0
imp 5264 89
all 5265
imp 5266 89
spec 336 17 1043
+ 122 137
+ 5269 1
+ 0 137
= 5270 5271
imp 5272 89
all 5273
imp 5274 89
+ 5147 1
+ 0 5
= 5276 5277
imp 5278 89
all 5279
imp 5280 89
= 138 0
imp 5282 89
all 5283
imp 5284 89
imp 5281 5285
+ 283 5
+ 5287 1
= 5288 18
imp 5289 89
all 5290
imp 5291 89
= 3195 17
imp 5293 89
all 5294
imp 5295 89
imp 5292 5296
all 5297
spec 176 17 1043
spec 5298 0 5299
spec 5286 122 5300
= 5256 5271
imp 5302 89
all 5303
imp 5304 89
= 5270 5255
imp 5306 89
all 5307
imp 5308 89
+ 137 283
+ 5310 1
+ 283 137
= 5311 5312
imp 5313 89
all 5314
imp 5315 89
+ 5312 1
= 5317 5
imp 5318 89
all 5319
imp 5320 89
= 5311 5
imp 5322 89
all 5323
imp 5324 89
imp 5321 5325
imp 5316 5326
+ 0 122
+ 283 777
+ 5329 1
= 5330 17
imp 5331 89
all 5332
imp 5333 89
= 5330 5
imp 5335 89
all 5336
imp 5337 89
imp 118 5338
imp 5334 5339
all 5340
+ 17 122
spec 135 5342 1043
spec 5341 5251 5343
spec 5327 5328 5344
= 5342 5251
= 5269 1
imp 5347 5325
spec 120 5342 1043
spec 5348 5251 5349
= 1 5255
spec 4383 17 4384
refl 5251
law 5353
subst 5351 5251 5342 5352 5354
mp 5346 5350 5355
mp 5309 5345 5356
= 138 5271
imp 5358 89
all 5359
imp 5360 89
= 5317 283
imp 5362 89
all 5363
imp 5364 89
= 3195 5
imp 5366 89
all 5367
imp 5368 89
imp 5369 5321
imp 5365 5370
+ 777 283
+ 5372 1
= 5373 17
imp 5374 89
all 5375
imp 5376 89
= 5373 5
imp 5378 89
all 5379
imp 5380 89
imp 118 5381
imp 5377 5382
all 5383
spec 135 5251 1043
spec 5384 122 5385
spec 5371 5328 5386
mp 5260 5387 1043
= 122 5328
= 137 1
imp 5390 5369
spec 120 122 1043
spec 5391 5328 5392
= 1 5271
spec 3 122 1043
refl 5328
law 5396
subst 5394 5328 122 5395 5397
mp 5389 5393 5398
mp 5361 5388 5399
mp 5305 5357 5400
mp 5275 5301 5401
mp 5267 5268 5402
mp 392 5263 5403
intro 5404
= 2948 137
imp 5406 89
all 5407
imp 5408 89
= 5256 498
imp 5410 89
all 5411
imp 5412 89
= 5317 1335
imp 5414 89
all 5415
imp 5416 89
+ 1335 1
= 5418 5
imp 5419 89
all 5420
imp 5421 89
imp 5422 5321
imp 5417 5423
spec 5384 533 5385
spec 5424 122 5425
= 5251 533
= 5255 1
imp 5428 5321
spec 120 5251 1043
spec 5429 533 5430
= 1 498
refl 533
law 5433
subst 5432 533 5251 1043 5434
mp 5427 5431 5435
mp 5413 5426 5436
= 2724 137
imp 5438 89
all 5439
imp 5440 89
= 2948 1706
imp 5442 89
all 5443
imp 5444 89
* 777 122
= 5418 5446
imp 5447 89
all 5448
imp 5449 89
+ 5446 1
= 5451 5
imp 5452 89
all 5453
imp 5454 89
imp 5455 5422
imp 5450 5456
+ 4364 1
= 5458 17
imp 5459 89
all 5460
imp 5461 89
= 5458 5
imp 5463 89
all 5464
imp 5465 89
imp 118 5466
imp 5462 5467
all 5468
spec 135 533 1043
spec 5469 531 5470
spec 5457 122 5471
= 3195 283
imp 5473 89
all 5474
imp 5475 89
= 3200 777
imp 5477 89
all 5478
imp 5479 89
= 5418 1714
imp 5481 89
all 5482
imp 5483 89
imp 118 5484
imp 5480 5485
= 5000 953
imp 5487 89
all 5488
imp 5489 89
+ 1093 1
= 5491 2511
imp 5492 89
all 5493
imp 5494 89
imp 118 5495
imp 5490 5496
all 5497
= 5055 122
imp 5499 89
all 5500
imp 5501 89
+ 4711 1
= 5503 158
imp 5504 89
all 5505
imp 5506 89
imp 118 5507
imp 5502 5508
all 5509
all 5510
spec 167 137 1043
spec 5511 137 5512
spec 5498 1 5513
spec 5486 5 5514
spec 107 137 1043
mp 5476 5515 5516
mp 214 5517 3785
mp 5445 5472 5518
= 531 122
= 1706 1
imp 5521 5455
spec 120 531 1043
spec 5522 122 5523
mp 5520 5524 1043
mp 5441 5519 5525
mp 5409 5437 5526
mp 5260 5405 5527
mp 930 1043 5528
intro 5529
spec 946 1 1043
= 2492 5255
+ 1 1714
= 5533 3331
= 1714 137
imp 5534 5535
+ 1 1093
= 5537 13
= 1093 5
imp 5538 5539
all 5540
spec 46 500 1043
spec 5541 122 5542
spec 5536 137 5543
= 4036 1
+ 1706 500
+ 5446 1714
= 5547 1
* 283 25
* 777 145
= 5550 1
= 5550 944
refl 5549
law 5553
subst 5552 25 5 1043 5554
subst 5551 498 5255 1043 5555
= 1 5550
* 777 123
+ 5446 944
= 5558 5559
* 953 8
+ 2511 2399
= 5561 5562
all 5563
spec 74 283 1043
spec 5564 17 5565
spec 5560 1 5566
subst 5557 5549 5546 5567 5554
subst 5548 5549 5255 5556 5568
= 4036 5533
= 1 5446
refl 1706
law 5572
subst 5571 1706 137 1043 5573
refl 2492
law 5575
subst 5570 137 1706 5574 5576
subst 5545 5546 5255 5569 5577
mp 5532 5544 5578
mp 927 5531 5579
intro 5580
mp 948 1043 5581
intro 5582
gen 5583
mp 117 1043 5584
intro 5585
dne 5586
mp 930 1043 5587
intro 5588
mp 210 5530 5589
intro 5590
dne 5591
mp 930 1043 5592
intro 5593
gen 5594
mp 5254 1043 5595
intro 5596
dne 5597
mp 1136 1043 5598
intro 5599
gen 5600
mp 323 1043 5601
intro 5602
dne 5603
intro 5604
intro 5605
gen 5606
gen 5607
gen 5608
mp 480 5250 5609
intro 5610
mp 452 1043 1043
intro 5612
intro 5613
mp 454 1043 5614
intro 5615
dne 5616
mp 270 1043 1043
intro 5618
intro 5619
mp 451 5617 5620
intro 5621
dne 5622
mp 270 1043 5623
mp 454 1043 1292
intro 5625
dne 5626
mp 295 1043 5627
mp 301 1043 1043
intro 5629
intro 5630
mp 303 1043 5631
intro 5632
dne 5633
mp 298 1043 1043
intro 5635
intro 5636
mp 300 5634 5637
intro 5638
dne 5639
spec 297 1 5640
mp 291 5641 1043
mp 295 5642 1043
intro 5643
intro 5644
gen 5645
mp 457 5628 5646
intro 5647
mp 460 5624 5648
intro 5649
intro 5650
gen 5651
gen 5652
gen 5653
mp 467 5611 5654
intro 5655
+ 17 51
+ 5657 1
+ 5 51
= 5658 5659
imp 5660 89
all 5661
imp 5662 89
= 5276 18
imp 5664 89
all 5665
imp 5666 89
= 138 17
imp 5668 89
all 5669
imp 5670 89
imp 5667 5671
all 5672
spec 176 5 1043
spec 5673 1 5674
spec 174 51 5675
= 179 5659
imp 5677 89
all 5678
imp 5679 89
= 5658 178
imp 5681 89
all 5682
imp 5683 89
+ 122 51
+ 5685 1
= 5686 355
imp 5687 89
all 5688
imp 5689 89
= 5686 5
imp 5691 89
all 5692
imp 5693 89
imp 2263 5694
imp 5690 5695
+ 1 51
+ 137 51
+ 5698 1
= 5699 17
imp 5700 89
all 5701
imp 5702 89
= 5699 5
imp 5704 89
all 5705
imp 5706 89
imp 118 5707
imp 5703 5708
all 5709
spec 135 5659 1043
spec 5710 6 5711
spec 5696 5697 5712
= 5659 6
= 5657 1
imp 5715 5694
spec 120 5659 1043
spec 5716 6 5717
+ 51 5
= 1 178
= 178 1
spec 2796 51 2797
= 1 5657
s 4299
+ 17 0
s 5725
= 5726 203
refl 5724
law 5728
subst 5727 4299 5 4301 5729
addS 5 0
law 5731
subst 5715 5724 6 5730 5732
refl 5659
law 5734
subst 5723 5659 6 5733 5735
subst 5721 5659 5719 5722 5736
refl 6
law 5738
subst 5720 6 5719 5737 5739
subst 5715 5719 6 5740 5722
mp 5714 5718 5741
mp 5684 5713 5742
= 7 5659
imp 5744 89
all 5745
imp 5746 89
imp 196 2263
imp 3216 5748
= 628 17
imp 5750 89
all 5751
imp 5752 89
imp 118 3150
imp 5753 5754
all 5755
spec 135 6 1043
spec 5756 203 5757
spec 5749 5697 5758
mp 183 5759 1043
= 203 5697
= 6 1
imp 5762 196
spec 120 203 1043
spec 5763 5697 5764
= 1 5659
spec 15 1 1043
spec 14 51 5767
refl 5697
law 5769
subst 5766 5697 241 5768 5770
= 5659 1
+ 1 0
s 5773
= 5724 203
add0 1
law 5776
refl 5774
law 5778
subst 5775 5773 1 5777 5779
addS 1 0
law 5781
subst 5772 5774 203 5780 5782
subst 5766 5697 203 5783 5770
subst 5762 5697 241 5768 5784
subst 5762 241 5697 5771 5785
mp 5761 5765 5786
mp 5747 5760 5787
mp 5680 5743 5788
mp 5663 5676 5789
intro 5790
gen 5791
gen 5792
mp 446 5656 5793
intro 5794
imp 410 89
all 5796
imp 5797 89
imp 2716 89
all 5799
imp 5800 89
spec 5799 1 1043
imp 601 2716
imp 668 2748
all 5804
imp 2844 2775
all 5806
all 5807
spec 414 122 1043
spec 5808 17 5809
spec 5805 5 5810
spec 5803 1 5811
mp 382 5812 1043
mp 410 5802 5813
intro 5814
mp 5801 1043 5815
intro 5816
gen 5817
mp 384 1043 5818
intro 5819
dne 5820
mp 5798 1043 5821
intro 5822
gen 5823
mp 387 3822 5824
intro 5825
dne 5826
mp 441 1043 5827
intro 5828
= 5 5
imp 201 5830
+ 59 17
= 5832 17
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 196 5837
imp 5838 89
imp 245 5839
imp 5840 89
imp 5831 5841
imp 5842 89
spec 439 5 1043
intro 1821
mp 5831 1043 5845
mp 5840 5846 3889
intro 5847
mp 5843 5844 5848
intro 5849
mp 441 1043 5850
intro 5851
mp 202 5829 5852
intro 5853
dne 5854
gen 5855
gen 5856
mp 443 5795 5857
intro 5858
mp 394 1043 3926
mp 377 1043 3917
spec 401 5 1043
mp 381 1043 2859
intro 5863
dne 5864
mp 379 5862 5865
intro 5866
mp 403 5861 5867
intro 5868
intro 5869
mp 407 5860 5870
intro 5871
intro 5872
gen 5873
gen 5874
gen 5875
gen 5876
mp 415 5859 5877
intro 5878
spec 348 1 1043
mp 245 5880 1043
imp 2619 89
all 5882
imp 5883 89
imp 2632 89
all 5885
imp 5886 89
subst 417 5 203 1043 1821
= 7 178
imp 5889 89
all 5890
imp 5891 89
+ 3232 5
= 5893 137
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5892 5898
imp 5899 89
imp 5900 89
all 5901
spec 372 1 1043
spec 371 17 5903
+ 3244 1
= 5905 283
imp 5906 89
imp 2243 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
= 7 629
imp 5916 89
all 5917
imp 5918 89
+ 634 1
= 5920 777
imp 5921 89
imp 5919 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
spec 5928 1 1043
= 179 355
imp 5932 89
all 5933
imp 5934 89
imp 5935 5895
imp 5936 89
spec 5910 5 1043
mp 5935 1043 1043
mp 5894 5939 1043
intro 5940
mp 5937 5938 5941
intro 5942
mp 5912 5931 5943
intro 5944
mp 5930 1043 5945
intro 5946
gen 5947
mp 5896 1043 5948
intro 5949
dne 5950
intro 5951
mp 5897 1043 1043
intro 5953
intro 5954
mp 5899 1043 5955
intro 5956
dne 5957
mp 5897 5952 5958
intro 5959
mp 5892 1043 1043
intro 5961
intro 5962
mp 5899 1043 5963
intro 5964
dne 5965
mp 5892 5960 5966
intro 5967
mp 5900 5968 1043
mp 5915 1043 5969
intro 5970
gen 5971
mp 5902 5904 5972
intro 5973
dne 5974
subst 5887 203 5 5888 5975
mp 5884 1043 5976
intro 5977
gen 5978
mp 206 5881 5979
intro 5980
dne 5981
intro 5982
gen 5983
gen 5984
mp 391 5879 5985
intro 5986
= 361 178
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 359 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 371 5997
all 5998
= 5893 0
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5892 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
ind 371
+ 58 0
= 6011 0
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 353 6016
imp 6017 89
spec 6007 0 1043
spec 353 1 1043
mp 353 1043 6020
* 203 0
+ 6022 0
= 6023 0
spec 6013 0 1043
* 6 0
+ 6026 0
= 6027 1
mul0 203
law 6029
add0 6022
law 6031
subst 6028 6022 0 6030 6032
mp 6024 6025 6033
intro 6034
mp 6015 6021 6035
intro 6036
mp 6018 6019 6037
intro 6038
mp 6009 6010 6039
+ 637 5
= 6041 355
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 2243 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
mp 365 1043 1043
intro 6052
intro 6053
mp 367 1043 6054
intro 6055
dne 6056
* 629 1
+ 6058 5
= 6059 627
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 5919 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 6 355
imp 6070 89
s 178
+ 6072 1
= 6073 627
imp 6074 89
all 6075
imp 6076 89
+ 637 178
= 6078 355
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
spec 6067 6 1043
= 179 627
imp 6087 89
all 6088
imp 6089 89
imp 5721 89
s 355
+ 6092 1
= 6093 5
imp 6094 89
all 6095
imp 6096 89
imp 6091 6097
imp 2263 6098
spec 220 6 1043
spec 6099 355 6100
mp 6090 6101 1043
mp 6071 6102 1043
mp 6077 1043 6103
+ 360 6
= 6105 178
spec 6080 1 1043
+ 634 178
= 6108 1
s 361
+ 634 17
s 6111
= 6112 203
refl 6110
law 6114
subst 6113 361 17 1043 6115
addS 360 5
law 6117
subst 6109 6110 178 6116 6118
mp 6106 6107 6119
intro 6120
mp 6082 6104 6121
intro 6122
mp 6085 6086 6123
intro 6124
mp 6069 1043 6125
intro 6126
+ 637 0
= 6128 355
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 3146 6133
imp 6134 89
spec 6067 0 1043
spec 353 122 1043
mp 3146 1043 6137
* 355 203
+ 6139 0
= 6140 178
spec 6130 203 1043
+ 3664 0
= 6143 1
+ 360 355
= 3507 1
+ 64 1
+ 64 178
= 6147 6148
= 1 627
subst 5720 6 355 1043 5739
refl 355
law 6152
subst 6150 355 6 6151 6153
+ 58 6
refl 6155
law 6156
subst 6149 6 355 6154 6157
subst 6146 6105 178 6119 6158
mulS 355 1
law 6160
add0 6139
law 6162
subst 6144 6139 6145 6161 6163
subst 6144 6145 178 6159 6164
mp 6141 6142 6165
intro 6166
mp 6132 6138 6167
intro 6168
mp 6135 6136 6169
intro 6170
mp 6069 1043 6171
intro 6172
mp 6071 6127 6173
intro 6174
dne 6175
mp 6069 1043 6176
intro 6177
gen 6178
mp 364 6057 6179
intro 6180
dne 6181
intro 6182
mp 359 1043 1043
intro 6184
intro 6185
mp 367 1043 6186
intro 6187
dne 6188
mp 359 6183 6189
mp 6051 1043 6190
intro 6191
gen 6192
mp 370 1043 6193
intro 6194
dne 6195
intro 6196
gen 6197
mp 5999 6040 6198
gen 6199
mp 373 5987 6200
intro 6201
gen 3913
mp 354 6202 6203
intro 6204
spec 208 1 1043
mp 202 6206 3887
intro 6207
gen 6208
mp 349 6205 6209
intro 6210
mp 102 1043 1828
spec 92 1 1043
mp 92 1043 6213
mp 340 6214 1235
intro 6215
mp 343 6212 6216
intro 6217
gen 6218
mp 347 6211 6219
intro 6220
spec 224 1 1043
spec 223 0 6222
mp 335 6223 1043
mp 112 6224 3816
intro 6225
gen 6226
mp 337 6221 6227
intro 6228
= 533 596
imp 6230 89
all 6231
imp 6232 89
* 122 64
= 6234 69
spec 6231 64 1043
* 137 1817
= 6237 1
* 320 5
* 531 17
= 6240 1488
refl 6239
law 6242
subst 6241 320 17 1043 6243
= 1 6240
spec 2010 5 2011
subst 6245 6239 6234 6246 6243
subst 6238 6239 69 6244 6247
mp 6235 6236 6248
intro 6249
mp 6233 1043 6250
intro 6251
gen 6252
mp 323 1043 6253
intro 6254
dne 6255
intro 6256
gen 6257
gen 6258
gen 6259
mp 332 6229 6260
intro 6261
imp 295 670
imp 475 6263
spec 273 5 1043
spec 6264 1 6265
mp 307 1043 1043
intro 6267
intro 6268
mp 309 1289 6269
intro 6270
dne 6271
spec 306 5 6272
mp 278 1043 1043
intro 6274
intro 6275
mp 303 1043 6276
intro 6277
dne 6278
mp 278 6273 6279
mp 282 1043 1043
intro 6281
intro 6282
mp 300 5634 6283
intro 6284
dne 6285
mp 282 6280 6286
mp 256 6266 6287
mp 291 5641 1274
mp 295 6289 1295
mp 270 6288 6290
intro 6291
intro 6292
gen 6293
gen 6294
gen 6295
gen 6296
mp 319 6262 6297
intro 6298
imp 3781 670
imp 131 6300
spec 224 5 1043
spec 6301 1 6302
imp 202 131
imp 475 6304
spec 259 5 1043
spec 6305 1 6306
mp 256 6307 1043
mp 202 6308 1043
mp 118 6303 6309
spec 259 1 1043
spec 258 5 6311
mp 270 6312 1043
mp 1543 6313 1043
mp 214 6310 6314
mp 114 1043 6315
intro 6316
subst 114 0 5 1822 1043
intro 6318
= 48 17
imp 6320 89
all 6321
imp 6322 89
spec 265 5 1043
subst 295 1 0 1043 1043
mp 6323 6324 6325
mp 416 6319 6326
subst 2201 1 5 6327 3791
mp 114 1043 6328
intro 6329
mp 202 6317 6330
intro 6331
dne 6332
mp 114 1043 6333
intro 6334
subst 670 0 1 3885 1043
intro 6336
spec 265 1 1043
subst 270 5 0 1043 1043
mp 264 6338 6339
mp 201 6337 6340
mp 114 1043 6341
intro 6342
mp 1543 6335 6343
intro 6344
dne 6345
intro 6346
intro 6347
gen 6348
gen 6349
mp 274 6299 6350
intro 6351
spec 49 1 1043
= 1 2877
refl 48
law 6355
subst 6354 48 5 1043 6356
subst 670 48 0 6353 6357
mp 416 1043 6358
intro 6359
gen 6360
mp 263 1043 6361
intro 6362
dne 6363
intro 6364
gen 6365
mp 266 6352 6366
intro 6367
= 2612 17
imp 6369 89
all 6370
imp 6371 89
= 123 158
imp 6373 89
all 6374
imp 6375 89
= 138 156
imp 6377 89
all 6378
imp 6379 89
= 157 5
imp 6381 89
all 6382
imp 6383 89
imp 6384 2253
imp 6380 6385
imp 118 5369
imp 5296 6387
all 6388
spec 135 17 1043
spec 6389 70 6390
spec 6386 5 6391
= 138 531
imp 6393 89
all 6394
imp 6395 89
imp 245 6396
spec 251 17 1043
spec 6397 1 6398
mp 245 6399 3821
mp 6376 6392 6400
imp 4284 6384
spec 120 70 1043
spec 6402 5 6403
mp 253 6404 1043
mp 6372 6401 6405
intro 6406
= 158 320
subst 6408 1 0 1043 1497
subst 4284 2652 0 2668 6409
subst 670 70 0 6410 4297
mp 416 1043 6411
intro 6412
mp 202 6407 6413
mp 127 1043 6414
intro 6415
gen 6416
mp 255 1043 6417
intro 6418
dne 6419
intro 6420
intro 6421
gen 6422
gen 6423
mp 260 6368 6424
intro 6425
+ 1404 1
= 6427 69
imp 6428 89
all 6429
imp 6430 89
= 25 1404
imp 6432 89
all 6433
imp 6434 89
* 122 51
= 123 6436
imp 6437 89
all 6438
imp 6439 89
+ 6436 1
= 6441 5
imp 6442 89
all 6443
imp 6444 89
imp 6445 131
imp 6440 6446
imp 118 2253
imp 5671 6448
all 6449
* 5 51
spec 135 5 1043
spec 6450 6451 6452
spec 6447 59 6453
= 5 6451
spec 3787 6451 3788
= 1 1404
spec 53 5 1043
refl 6451
law 6459
subst 6457 6451 5 6458 6460
mp 6455 6456 6461
mp 6435 6454 6462
= 6441 158
imp 6464 89
all 6465
imp 6466 89
imp 245 6467
imp 2127 6468
= 138 137
imp 6470 89
all 6471
imp 6472 89
= 157 531
imp 6474 89
all 6475
imp 6476 89
imp 118 6477
imp 6473 6478
all 6479
= 2724 158
imp 6481 89
all 6482
imp 6483 89
imp 118 6484
imp 3199 6485
all 6486
all 6487
spec 167 5 1043
spec 6488 5 6489
spec 6480 51 6490
spec 6469 1 6491
mp 2123 6492 2149
mp 245 6493 1043
mp 6431 6463 6494
intro 6495
gen 6496
gen 6497
mp 252 6426 6498
intro 6499
imp 127 89
= 231 230
= 123 137
imp 6503 89
all 6504
imp 6505 89
= 230 1855
imp 6507 2319
imp 6506 6508
= 1855 231
imp 6510 669
imp 5671 6511
all 6512
spec 236 5 1043
spec 6513 17 6514
spec 6509 1 6515
imp 2253 89
imp 6517 2226
spec 216 17 1043
spec 6518 5 6519
mp 6501 6520 1043
mp 739 6516 6521
* 122 6
= 1 6523
refl 230
law 6525
subst 6524 230 231 1043 6526
mp 6502 6522 6527
subst 417 5 17 6528 1821
mp 37 1043 6529
intro 6530
= 1855 230
= 122 17
imp 6532 6533
imp 142 6534
* 137 203
= 6536 231
imp 6537 2953
imp 5296 6538
all 6539
spec 236 17 1043
spec 6540 5 6541
spec 6535 1 6542
mp 127 6543 1043
mp 232 6544 1043
mp 37 1043 6545
intro 6546
mp 6501 6531 6547
intro 6548
dne 6549
intro 6550
gen 6551
gen 6552
gen 6553
mp 240 6500 6554
intro 6555
* 1 6
= 6557 0
= 137 138
+ 137 0
= 1 6560
refl 2663
law 6562
subst 6561 2663 122 2665 6563
subst 6559 0 1 3885 6564
subst 5390 123 17 1043 6565
intro 6566
= 6147 0
+ 1817 1
= 6569 0
imp 6570 201
spec 228 64 1043
spec 6571 1 6572
+ 1817 5
= 6574 1
* 5 178
= 1 6576
mulS 1 5
law 6578
refl 6557
law 6580
subst 6577 6557 6147 6579 6581
subst 6575 6557 0 1043 6582
mp 6568 6573 6583
mp 201 6567 6584
intro 6585
+ 6523 6557
+ 6523 0
= 6587 6588
+ 1 6576
= 6590 5773
= 6576 0
imp 6591 6592
* 17 355
+ 1 6594
= 6595 13
= 6594 5
imp 6596 6597
all 6598
spec 46 6557 1043
spec 6599 0 6600
spec 6593 6523 6601
* 137 178
+ 6603 6576
= 6604 1
* 123 6
* 5147 178
= 6607 1
* 17 6
* 122 178
= 6610 1
+ 6603 0
= 1 6612
add0 6523
law 6614
refl 6588
law 6616
subst 6613 6588 6523 6615 6617
= 1 6603
refl 6523
law 6620
subst 6619 6523 6609 1043 6621
subst 6611 6523 6588 6618 6622
* 1 178
= 6607 6624
refl 6606
law 6626
subst 6625 123 17 1043 6627
subst 6608 6609 6588 6623 6628
+ 1591 122
+ 64 6630
+ 1 6631
= 1 6607
* 4799 5719
+ 5 137
+ 51 17
* 6635 6636
= 6637 1
+ 1 64
+ 6639 6630
+ 5 1817
+ 6641 1
+ 5 6569
= 6642 6643
spec 23 1 1043
spec 22 64 6645
spec 6644 6630 6646
* 1 5719
* 122 5719
+ 6648 6649
* 5 6636
* 137 6636
+ 6651 6652
= 6653 1
+ 6639 6649
+ 6641 6652
= 6656 6642
= 6652 1
+ 122 1591
spec 4383 1591 4384
+ 6436 158
+ 1436 156
= 6662 1
+ 122 158
+ 137 156
= 6665 138
refl 6664
law 6667
subst 6666 158 1591 1904 6668
+ 1 156
= 6662 6670
spec 53 122 1043
refl 6661
law 6673
subst 6671 6436 122 6672 6674
subst 6663 6664 6659 6669 6675
* 137 241
+ 1436 533
= 6677 6678
* 283 8
+ 498 500
= 6680 6681
all 6682
spec 74 122 1043
spec 6683 51 6684
spec 6679 5 6685
subst 6658 6661 6659 6676 6686
subst 6658 6659 6630 6660 6687
refl 6655
law 6689
subst 6657 6649 6630 6688 6690
+ 1 6652
= 6653 6692
= 6651 1
+ 52 64
+ 6451 1817
+ 1 1817
= 6696 6697
spec 53 1 1043
refl 6695
law 6700
subst 6698 52 1 6699 6701
* 5 241
+ 6451 59
= 6703 6704
spec 74 1 1043
spec 73 51 6706
spec 6705 5 6707
subst 6694 6695 6639 6702 6708
refl 6650
law 6710
subst 6693 6648 6639 6709 6711
subst 6654 6655 6640 6691 6712
* 6635 1
+ 59 533
= 6714 6715
spec 80 1 1043
spec 79 122 6717
spec 6716 5719 6718
subst 6638 6650 6640 6713 6719
subst 6638 6640 6632 6647 6720
* 4799 6
* 6635 178
= 6723 6714
refl 6722
law 6725
subst 6724 6 5719 5737 6726
spec 4383 1 4384
subst 6625 123 4799 6728 6627
subst 6608 6722 6634 6727 6729
subst 6608 6634 6632 6721 6730
subst 6633 6606 6632 6731 6627
+ 6630 6639
+ 796 137
+ 6734 6641
= 6735 1
+ 64 122
+ 1 6737
+ 1591 6738
+ 1817 137
+ 5 6740
+ 796 6741
= 6742 1
+ 1591 6737
+ 1 6744
+ 796 6740
+ 5 6746
= 6747 8
+ 796 6569
+ 796 1
+ 1817 6750
= 6749 6751
+ 1549 8
+ 1549 1
+ 5 6754
= 6753 6755
all 6756
spec 34 1591 1043
spec 6757 64 6758
spec 6752 122 6759
refl 6745
law 6761
subst 6748 6744 6631 6760 6762
+ 796 8
+ 5 6750
= 6764 6765
spec 6757 1 6758
spec 6766 6737 6767
subst 6743 6745 6632 6763 6768
+ 122 6639
+ 1591 6770
+ 137 6641
+ 796 6772
= 6773 6750
= 6772 1
+ 122 64
+ 1 6776
+ 137 1817
+ 5 6778
= 6779 8
spec 4383 64 4384
refl 6777
law 6782
subst 6780 6776 6737 6781 6783
+ 137 8
+ 5 138
= 6785 6786
+ 283 8
+ 5 3195
= 6788 6789
all 6790
spec 34 122 1043
spec 6791 1 6792
spec 6787 64 6793
subst 6775 6777 6738 6784 6794
refl 6771
law 6796
subst 6774 6770 6738 6795 6797
+ 6734 1
+ 796 138
= 6799 6800
+ 1549 5
+ 6802 1
= 6803 6753
all 6804
spec 23 1591 1043
spec 6805 122 6806
spec 6801 6639 6807
subst 6736 6771 6739 6798 6808
subst 6736 6739 6632 6769 6809
+ 6630 6557
+ 6734 6576
= 6812 6799
= 6576 1
= 6576 59
subst 6815 6 5719 5737 6581
subst 6814 6648 6639 6709 6816
refl 6811
law 6818
subst 6813 6557 6639 6817 6819
= 6604 6590
= 6603 1
= 6603 533
subst 6823 6 5719 5737 6621
subst 6822 6649 6630 6688 6824
refl 6587
law 6826
subst 6821 6523 6630 6825 6827
subst 6605 6811 6733 6820 6828
subst 6605 6733 6632 6810 6829
subst 6605 6632 6606 6732 6830
subst 6605 6606 6588 6629 6831
mp 6589 6602 6832
mp 6558 6586 6833
mp 6533 1043 6834
intro 6835
gen 6836
mp 126 1043 6837
intro 6838
dne 6839
intro 6840
intro 6841
gen 6842
gen 6843
gen 6844
mp 237 6556 6845
intro 6846
+ 5 203
= 6848 0
= 203 0
imp 6849 6850
imp 227 6851
all 6852
= 5773 0
imp 6854 3863
ind 227
mp 6855 6856 3879
= 9 0
nz 8
law 6859
s 18
= 6861 1
+ 17 6
= 1 6863
addS 5 1
law 6865
refl 6848
law 6867
subst 6864 6848 9 6866 6868
subst 6862 6848 0 1043 6869
mp 6858 6860 6870
intro 6871
dne 6872
intro 6873
intro 6874
gen 6875
mp 6853 6857 6876
gen 6877
mp 229 6847 6878
intro 6879
= 179 17
imp 6881 89
all 6882
imp 6883 89
spec 191 5 1043
spec 5756 1 5757
spec 2265 5 6886
imp 671 2263
imp 131 6888
spec 220 5 1043
spec 6889 1 6890
mp 118 6891 1043
mp 197 6892 1043
mp 196 6887 6893
mp 214 6894 1043
mp 6884 6885 6895
intro 6896
dne 6897
intro 6898
intro 6899
gen 6900
gen 6901
mp 225 6880 6902
intro 6903
mp 202 6206 1043
= 628 122
imp 6906 89
all 6907
imp 6908 89
spec 6907 1 1043
+ 627 5
= 6911 1
= 1 143
refl 145
law 6914
subst 6913 145 17 1043 6915
subst 393 17 145 6916 3921
= 6911 138
+ 51 4799
+ 122 203
+ 137 6
= 1 6921
= 6921 1
+ 122 241
+ 137 5719
= 6925 1
+ 51 123
+ 51 5147
= 6928 241
refl 6927
law 6930
subst 6929 123 4799 6728 6931
+ 137 241
+ 51 138
= 6933 6934
spec 6791 51 6792
spec 6935 1 6936
subst 6926 6927 6919 6932 6937
= 6921 138
refl 6920
law 6940
subst 6939 203 241 5785 6941
subst 6923 6924 6919 6938 6942
subst 6922 6920 6919 6943 6941
+ 51 122
+ 6945 1
+ 51 137
+ 6947 5
= 6948 1
+ 6947 1
= 6950 6934
+ 5719 1
+ 51 8
= 6952 6953
all 6954
spec 23 51 1043
spec 6955 122 6956
spec 6951 1 6957
subst 6949 6927 6919 6932 6958
= 6911 13
= 627 1
spec 4383 51 4384
= 1 5698
= 5698 1
s 2663
s 6560
= 6966 203
refl 6965
law 6968
subst 6967 2663 122 2665 6969
addS 122 0
law 6971
subst 6964 6965 355 6970 6972
refl 5685
law 6974
subst 6963 5685 355 6973 6975
subst 6961 5685 6945 6962 6976
refl 649
law 6978
subst 6960 355 6945 6977 6979
subst 6912 6946 6919 6959 6980
subst 6912 6919 6920 6944 6981
subst 6918 203 5 5888 6982
subst 6912 145 17 6917 6983
mp 2256 6910 6984
intro 6985
mp 6909 1043 6986
intro 6987
gen 6988
mp 206 6905 6989
intro 6990
dne 6991
mp 2259 1043 6992
intro 6993
= 122 123
= 1 2663
add0 17
law 6997
refl 5725
law 6999
subst 6996 5725 17 6998 7000
subst 6995 0 1 3885 7001
subst 2927 25 5 1043 7002
mp 37 1043 7003
intro 7004
dne 7005
mp 2259 1043 7006
intro 7007
mp 202 6994 7008
intro 7009
dne 7010
mp 2259 1043 7011
intro 7012
gen 7013
mp 117 1043 7014
intro 7015
dne 7016
intro 7017
intro 7018
gen 7019
gen 7020
mp 221 6904 7021
intro 7022
imp 196 89
= 8 178
imp 7025 89
all 7026
imp 7027 89
imp 7024 7028
all 7029
imp 216 7030
all 7031
imp 112 89
imp 7033 335
all 7034
ind 216
mp 112 1043 3816
intro 7037
dne 7038
intro 7039
gen 7040
mp 7035 7036 7041
= 8 627
imp 7043 89
all 7044
imp 7045 89
spec 185 1 1043
spec 184 17 7047
spec 6518 1 1043
imp 2253 3178
spec 185 17 1043
spec 7050 1 7051
mp 131 7052 1043
subst 3150 203 5 5888 7053
mp 2259 1043 7054
intro 7055
mp 3777 7049 7056
mp 3781 7048 7057
subst 7046 203 5 5888 7058
mp 2158 1043 7059
intro 7060
gen 7061
mp 206 6905 7062
intro 7063
dne 7064
mp 7028 1043 7065
intro 7066
= 8 355
imp 7068 89
all 7069
imp 7070 89
spec 112 6 1043
subst 7071 0 1 3885 7072
mp 7028 1043 7073
intro 7074
mp 202 7067 7075
intro 7076
dne 7077
intro 7078
gen 7079
intro 7080
gen 7081
mp 7032 7042 7082
mp 217 7023 7083
intro 7084
imp 6850 89
= 6 203
imp 7087 89
all 7088
imp 7089 89
imp 7086 7090
imp 208 7091
all 7092
imp 3863 89
= 0 203
imp 7095 89
all 7096
imp 7097 89
imp 7094 7098
ind 208
mp 3863 1043 2291
intro 7101
dne 7102
intro 7103
mp 7099 7100 7104
= 203 203
spec 7088 1 1043
refl 203
law 7108
mp 7106 7107 7109
intro 7110
intro 7111
intro 7112
gen 7113
mp 7093 7105 7114
mp 209 7085 7115
intro 7116
mp 196 6887 1043
spec 120 1 1043
spec 119 5 7119
subst 417 5 1 1043 1821
mp 2201 7120 7121
mp 214 7118 7122
mp 6884 6885 7123
intro 7124
intro 7125
gen 7126
gen 7127
mp 200 7117 7128
intro 7129
nz 1
law 7131
= 6848 4299
+ 1 6
= 7134 5773
= 6 0
imp 7135 7136
+ 1 178
= 7138 13
= 178 5
imp 7139 7140
all 7141
spec 46 203 1043
spec 7142 0 7143
spec 7137 5 7144
= 6863 1
+ 178 5
= 7147 1
= 1 5725
refl 4299
law 7150
subst 7149 4299 5 4301 7151
subst 7148 5 4299 7152 1043
+ 51 13
= 1 7147
+ 6636 5
= 7156 1
+ 51 18
= 7158 241
refl 6953
law 7160
subst 7159 8 13 5241 7161
+ 6636 1
+ 51 25
= 7163 7164
spec 6955 5 6956
spec 7165 1 7166
subst 7157 6953 7154 7162 7167
= 7147 13
refl 7
law 7170
subst 7169 6 5719 5737 7171
subst 7148 6952 7154 7168 7172
subst 7155 7 7154 7173 7171
+ 5 241
+ 17 5719
= 7176 1
+ 17 241
= 7178 7164
+ 122 8
+ 5 123
= 7180 7181
all 7182
spec 34 5 1043
spec 7183 51 7184
spec 7179 1 7185
subst 7177 6953 7154 7162 7186
= 6863 25
subst 7188 203 241 5785 6868
subst 7146 7175 7154 7187 7189
subst 7146 7154 7 7174 7190
subst 7146 7 4299 7153 7191
mp 7133 7145 7192
mp 6850 7132 7193
mp 89 1043 7194
intro 7195
gen 7196
mp 189 1043 7197
intro 7198
dne 7199
intro 7200
gen 7201
mp 192 7130 7202
intro 7203
spec 3214 1 1043
+ 355 5
= 7206 203
= 1 145
refl 25
law 7209
subst 7208 25 5 1043 7210
subst 417 5 25 7211 1821
= 7206 1
+ 51 42
s 25
s 145
= 1 7216
= 7216 1
+ 42 51
+ 4764 51
= 7220 1
+ 1 6636
= 7175 6953
spec 34 1 1043
spec 33 51 7224
spec 7223 17 7225
+ 1 5657
+ 5 5685
= 7228 8
spec 4800 51 4801
refl 7227
law 7231
subst 7229 5657 6636 7230 7232
+ 4764 1
= 7234 7181
spec 22 17 6645
spec 7235 51 7236
subst 7221 7227 7222 7233 7237
subst 7221 7222 7214 7226 7238
s 42
= 1 7220
+ 42 0
s 7242
+ 4764 0
s 7244
= 7245 203
add0 42
law 7247
refl 7243
law 7249
subst 7246 7242 42 7248 7250
addS 42 0
law 7252
subst 7221 7243 7240 7251 7253
refl 7219
law 7255
subst 7241 7219 7240 7254 7256
= 7216 203
refl 7215
law 7259
subst 7258 25 42 4802 7260
subst 7218 7240 7219 7257 7261
subst 7218 7219 7214 7239 7262
subst 7217 7215 7214 7263 7260
+ 6945 5
= 7265 1
+ 51 145
= 7267 241
refl 7164
law 7269
subst 7268 25 42 4802 7270
= 6946 6927
spec 6955 17 6956
spec 7272 1 7273
subst 7266 7164 7214 7271 7274
= 7206 13
= 355 1
= 1 5685
= 5685 1
= 6965 203
refl 5726
law 7281
subst 7280 5725 17 6998 7282
addS 17 0
law 7284
subst 7279 5726 178 7283 7285
refl 5657
law 7287
subst 7278 5657 178 7286 7288
subst 7277 5657 6636 7230 7289
refl 179
law 7291
subst 7276 178 6636 7290 7292
subst 7213 7163 7214 7275 7293
subst 7213 7214 7215 7264 7294
subst 7207 25 5 7212 7295
mp 180 7205 7296
intro 7297
mp 3216 1043 7298
intro 7299
gen 7300
mp 117 1043 7301
intro 7302
dne 7303
intro 7304
gen 7305
gen 7306
mp 186 7204 7307
intro 7308
spec 140 1 1043
+ 123 5
= 7311 18
= 5276 123
= 5147 122
imp 7313 7314
+ 283 17
+ 7316 1
= 7317 8
= 7316 5
imp 7318 7319
all 7320
spec 40 123 1043
spec 7321 17 7322
spec 7315 5 7323
+ 5147 17
= 7325 1
+ 1 4764
+ 143 5
= 1 7328
= 7328 1
+ 5066 5
= 7331 1
+ 5 4799
spec 7183 1 7184
spec 32 122 7334
+ 17 5147
= 7336 25
refl 7181
law 7338
subst 7337 123 4799 6728 7339
+ 5066 1
+ 17 138
= 7341 7342
= 169 7180
all 7344
spec 23 5 1043
spec 7345 122 7346
spec 7343 1 7347
subst 7332 7181 7333 7340 7348
subst 7332 7333 7327 7335 7349
= 7328 13
refl 169
law 7352
subst 7351 145 4764 5091 7353
subst 7330 7234 7327 7350 7354
subst 7329 169 7327 7355 7353
+ 4799 5
+ 6635 17
= 7358 1
+ 1 145
+ 5 143
= 7361 8
refl 7360
law 7363
subst 7362 145 4764 5091 7364
+ 6635 1
= 7366 6786
spec 22 122 6645
spec 7367 5 7368
subst 7359 7360 7327 7365 7369
= 7325 42
refl 7311
law 7372
subst 7371 123 4799 6728 7373
subst 7326 7357 7327 7370 7374
subst 7326 7327 169 7356 7375
subst 7326 169 18 1043 7376
mp 7312 7324 7377
mp 124 7310 7378
intro 7379
mp 142 1043 7380
intro 7381
gen 7382
mp 172 1043 7383
intro 7384
dne 7385
intro 7386
gen 7387
gen 7388
gen 7389
mp 177 7309 7390
intro 7391
+ 1859 1
= 7393 156
imp 7394 89
all 7395
imp 7396 89
* 777 137
+ 7398 1
= 7399 1859
imp 7400 89
all 7401
imp 7402 89
+ 1591 533
+ 1859 7404
= 7405 156
spec 7401 7404 1043
+ 796 64
+ 7398 7408
= 7409 1492
+ 777 17
= 1 7411
refl 5287
law 7413
subst 7412 5287 137 1043 7414
subst 2736 137 5287 7415 3345
* 7411 5
+ 796 7417
+ 7398 7418
* 7411 1
= 7419 7420
= 1 5147
refl 123
law 7423
subst 7422 123 17 1043 7424
subst 393 17 123 7425 3921
= 7419 1
+ 1591 1549
+ 1875 7428
+ 64 7429
* 5287 123
* 7411 5147
= 1 7432
= 7432 1
+ 5 283
* 7435 4799
+ 17 777
* 7437 6635
= 7438 1
+ 64 1591
+ 1875 1549
+ 7440 7441
+ 1817 796
+ 4515 1559
+ 7443 7444
= 7445 1
+ 1591 7441
+ 64 7447
+ 796 7444
+ 1817 7449
= 7450 6569
+ 4515 1
+ 796 7452
+ 4515 6750
= 7453 7454
spec 6757 1875 6758
spec 7455 1549 7456
refl 7448
law 7458
subst 7451 7447 7429 7457 7459
+ 7443 1
= 7461 6751
+ 801 5
+ 7463 1
+ 801 8
= 7464 7465
all 7466
spec 23 64 1043
spec 7467 1591 7468
spec 7462 7441 7469
subst 7446 7448 7430 7460 7470
* 5 4799
* 283 4799
+ 7472 7473
* 17 6635
* 777 6635
+ 7475 7476
= 7477 1
+ 7440 7473
+ 7443 7476
= 7480 7461
= 7476 1
+ 500 1859
+ 1714 7398
= 7484 1
+ 1875 1859
+ 4515 7398
= 7487 7452
= 944 4401
spec 66 283 1043
spec 7489 122 7490
refl 7486
law 7492
subst 7488 1859 1549 7491 7493
+ 1 7398
= 7484 7495
spec 7489 1 7490
refl 7483
law 7498
subst 7496 500 1875 7497 7499
subst 7485 7486 7441 7494 7500
* 777 8
+ 1714 944
= 7502 7503
spec 5564 1 5565
spec 7504 122 7505
subst 7482 7483 7441 7501 7506
refl 7479
law 7508
subst 7481 7473 7441 7507 7509
+ 1 7476
= 7477 7511
= 7475 1
+ 59 1591
+ 69 796
+ 1 796
= 7515 7516
= 70 1488
spec 66 5 1043
spec 7518 1 7519
refl 7514
law 7521
subst 7517 59 64 7520 7522
* 122 8
+ 158 320
= 7524 7525
all 7526
spec 74 5 1043
spec 7527 1 7528
spec 72 122 7529
subst 7513 7514 7440 7523 7530
refl 7474
law 7532
subst 7512 7472 7440 7531 7533
subst 7478 7479 7442 7510 7534
* 7437 1
+ 70 944
= 7536 7537
* 145 1
+ 320 59
= 7539 7540
all 7541
spec 80 5 1043
spec 7542 283 7543
spec 7538 4799 7544
subst 7439 7474 7442 7535 7545
subst 7439 7442 7430 7471 7546
* 7435 123
* 7437 5147
= 7549 7536
refl 7548
law 7551
subst 7550 123 4799 6728 7552
* 1 5147
= 7432 7554
spec 4871 5 4872
refl 7431
law 7557
subst 7555 5287 7435 7556 7558
subst 7434 7548 7436 7553 7559
subst 7434 7436 7430 7547 7560
subst 7433 7431 7430 7561 7558
+ 1875 1591
+ 64 7563
+ 1549 7564
+ 4515 796
+ 1817 7566
+ 1559 7567
= 7568 1
+ 1549 7563
+ 64 7570
+ 1559 7566
+ 1817 7572
= 7573 6569
= 7572 1
+ 1549 1591
+ 1875 7576
+ 1559 796
+ 4515 7578
= 7579 7452
+ 1559 1
+ 1 1559
= 7581 7582
spec 15 1549 1043
spec 7583 1591 7584
refl 7577
law 7586
subst 7580 7576 7428 7585 7587
+ 1559 7452
+ 4515 7581
= 7589 7590
+ 1664 8
+ 1664 1
+ 5 7593
= 7592 7594
all 7595
spec 34 1549 1043
spec 7596 1875 7597
spec 7591 1591 7598
subst 7575 7577 7429 7588 7599
refl 7571
law 7601
subst 7574 7570 7429 7600 7602
+ 1559 6569
+ 1817 7581
= 7604 7605
spec 7596 64 7597
spec 7606 7563 7607
subst 7569 7571 7430 7603 7608
* 5287 1
+ 1591 7610
+ 1549 7611
+ 1559 7418
= 7613 7581
= 7418 1
+ 64 1875
+ 1591 7616
+ 1817 4515
+ 796 7618
= 7619 1
+ 1591 1875
+ 64 7621
+ 796 4515
+ 1817 7623
= 7624 6569
= 6750 7516
spec 15 1591 1043
spec 7626 1875 7627
refl 7622
law 7629
subst 7625 7621 7563 7628 7630
spec 6752 1875 6759
subst 7620 7622 7564 7631 7632
= 7418 6750
= 7417 1
* 7435 1
* 7437 5
= 7637 1
+ 59 500
+ 69 1714
= 7640 1
+ 64 500
+ 1817 1714
= 7643 6569
refl 7642
law 7645
subst 7644 500 1875 7497 7646
= 7640 5533
refl 7639
law 7649
subst 7648 59 64 7520 7650
subst 7641 7642 7616 7647 7651
spec 7538 1 7544
subst 7638 7639 7616 7652 7653
= 7417 64
refl 7610
law 7656
subst 7655 5287 7435 7556 7657
subst 7635 7636 7616 7654 7658
refl 7611
law 7660
subst 7634 7610 7616 7659 7661
subst 7615 7617 7564 7633 7662
refl 7612
law 7664
subst 7614 7611 7564 7663 7665
+ 1 7418
= 7419 7667
+ 1859 7611
refl 7669
law 7670
subst 7668 1859 1549 7491 7671
subst 7427 7612 7565 7666 7672
subst 7427 7565 7430 7609 7673
subst 7427 7430 7431 7562 7674
subst 7421 123 17 7426 7675
subst 7410 5287 137 7416 7676
mp 7406 7407 7677
intro 7678
mp 7403 1043 7679
intro 7680
gen 7681
mp 126 1043 7682
intro 7683
dne 7684
mp 7397 1043 7685
intro 7686
gen 7687
mp 141 1043 7688
intro 7689
dne 7690
intro 7691
intro 7692
gen 7693
gen 7694
gen 7695
gen 7696
mp 168 7392 7697
intro 7698
+ 283 122
+ 7700 1
= 7701 143
imp 7702 89
all 7703
imp 7704 89
+ 777 137
+ 7706 1
= 7707 7700
imp 7708 89
all 7709
imp 7710 89
+ 7700 8
= 7712 143
spec 7709 8 1043
+ 7706 18
= 7715 4799
+ 7411 1
= 7715 7717
= 7715 1
+ 122 283
+ 5 7720
+ 1 7721
+ 5287 123
+ 7411 5147
= 1 7724
= 7724 1
+ 7435 4799
+ 7437 6635
= 7728 1
+ 1 7720
+ 5 7730
spec 32 7720 7334
+ 283 4799
+ 5 7733
+ 777 6635
+ 17 7735
= 7736 25
= 7735 1
+ 1 7700
+ 5 7706
= 7740 8
spec 4871 122 4872
refl 7739
law 7743
subst 7741 7700 7720 7742 7744
+ 953 8
+ 5 5000
= 7746 7747
all 7748
spec 34 283 1043
spec 7749 1 7750
spec 4755 122 7751
subst 7738 7739 7730 7745 7752
refl 7734
law 7754
subst 7737 7733 7730 7753 7755
+ 7437 1
+ 17 3200
= 7757 7758
spec 7345 283 7346
spec 7759 4799 7760
subst 7729 7734 7731 7756 7761
subst 7729 7731 7722 7732 7762
+ 7435 123
+ 7437 5147
= 7765 7757
refl 7764
law 7767
subst 7766 123 4799 6728 7768
+ 1 5147
= 7724 7770
refl 7723
law 7772
subst 7771 5287 7435 7556 7773
subst 7726 7764 7727 7769 7774
subst 7726 7727 7722 7763 7775
subst 7725 7723 7722 7776 7773
+ 7720 13
+ 137 777
+ 7779 5219
= 7780 1
+ 1 7435
+ 122 7782
+ 5 7437
+ 137 7784
= 7785 1
+ 122 7435
+ 1 7787
+ 137 7437
+ 5 7789
= 7790 8
+ 137 25
= 7792 7342
spec 6791 5 6792
spec 7793 283 7794
refl 7788
law 7796
subst 7791 7787 7721 7795 7797
spec 6787 7435 6793
subst 7786 7788 7722 7798 7799
+ 283 13
+ 122 7801
+ 777 5219
+ 137 7803
= 7804 138
= 7803 1
+ 1 5287
+ 5 7411
= 7808 8
refl 7807
law 7810
subst 7809 5287 7435 7556 7811
spec 4755 5 7751
subst 7806 7807 7782 7812 7813
refl 7802
law 7815
subst 7805 7801 7782 7814 7816
+ 7779 1
+ 137 3200
= 7818 7819
= 5288 6788
all 7821
spec 23 122 1043
spec 7822 283 7823
spec 7820 13 7824
subst 7781 7802 7783 7817 7825
subst 7781 7783 7722 7800 7826
+ 7720 8
+ 7779 18
= 7829 7818
refl 7828
law 7831
subst 7830 8 13 5241 7832
+ 1 18
= 7715 7834
refl 7712
law 7836
subst 7835 7700 7720 7742 7837
subst 7719 7828 7778 7833 7838
subst 7719 7778 7722 7827 7839
subst 7719 7722 7723 7777 7840
subst 7718 123 17 7426 7841
subst 7716 5287 137 7416 7842
mp 7713 7714 7843
intro 7844
mp 7711 1043 7845
intro 7846
gen 7847
mp 126 1043 7848
intro 7849
dne 7850
mp 7705 1043 7851
intro 7852
gen 7853
mp 141 1043 7854
intro 7855
dne 7856
intro 7857
intro 7858
gen 7859
gen 7860
gen 7861
gen 7862
mp 155 7699 7863
intro 7864
= 6785 17
spec 3197 8 1043
+ 283 18
= 7868 1
= 7868 13
= 1 7316
refl 5147
law 7872
subst 7871 5147 122 1043 7873
refl 122
law 7875
subst 2573 122 5147 7874 7876
+ 1 6635
+ 7316 5
= 1 7879
= 7879 1
+ 17 283
+ 7882 5
= 7883 1
+ 5 3331
spec 32 137 7334
+ 17 5287
= 7887 25
spec 4507 1 4508
refl 6786
law 7890
subst 7888 138 3331 7889 7891
+ 7882 1
+ 17 3195
= 7893 7894
spec 7345 137 7346
spec 7895 1 7896
subst 7884 6786 7885 7892 7897
subst 7884 7885 7878 7886 7898
= 7879 13
spec 4507 5 4508
refl 5276
law 7902
subst 7900 5147 6635 7901 7903
subst 7881 7366 7878 7899 7904
subst 7880 5276 7878 7905 7903
+ 137 13
+ 283 5219
= 7908 1
+ 5 7316
= 7910 8
refl 7770
law 7912
subst 7911 5147 6635 7901 7913
spec 4756 1 4757
spec 6790 5 7915
subst 7909 7770 7878 7914 7916
= 7868 3195
refl 6785
law 7919
subst 7918 8 13 5241 7920
subst 7869 7907 7878 7917 7921
subst 7869 7878 5276 7906 7922
subst 7870 5147 122 7877 7923
subst 7869 123 17 7426 7924
mp 7866 7867 7925
intro 7926
mp 3199 1043 7927
intro 7928
gen 7929
mp 126 1043 7930
intro 7931
dne 7932
mp 5671 1043 7933
intro 7934
gen 7935
mp 126 1043 7936
intro 7937
dne 7938
intro 7939
intro 7940
gen 7941
gen 7942
gen 7943
mp 136 7865 7944
intro 7945
= 4299 1
spec 116 0 1043
= 5725 1
subst 7949 5 1 1043 4301
mp 7947 7948 7950
intro 7951
intro 7952
gen 7953
gen 7954
mp 121 7946 7955
intro 7956
spec 110 1 1043
mp 3 7958 2874
intro 7959
gen 7960
mp 113 7957 7961
intro 7962
= 5773 1
spec 105 0 1043
mp 7964 7965 5777
intro 7966
gen 7967
mp 108 7963 7968
intro 7969
* 1 0
= 7971 0
spec 100 0 1043
mul0 1
law 7974
mp 7972 7973 7975
intro 7976
gen 7977
mp 103 7970 7978
intro 7979
spec 95 1 1043
spec 56 1 1043
mp 56 7981 7982
intro 7983
gen 7984
mp 98 7980 7985
intro 7986
spec 90 51 1043
mp 53 7988 6699
intro 7989
gen 7990
mp 93 7987 7991
intro 7992
* 69 203
* 17 231
= 7994 7995
imp 84 7996
all 7997
* 59 0
* 5 7971
= 7999 8000
ind 84
* 69 0
= 8003 1
= 2652 70
= 1 3865
refl 7971
law 8007
subst 8006 7971 0 7975 8008
refl 3865
law 8010
subst 8005 0 7971 8009 8011
= 1 2652
mul0 5
law 8014
subst 8013 3865 0 8015 8011
subst 2282 3865 8000 8012 8016
mul0 59
law 8018
subst 8004 0 8000 8017 8019
mp 8001 8002 8020
* 596 6
= 8022 1
+ 82 69
* 596 5
+ 8025 596
= 8026 1
+ 83 69
* 122 69
+ 8029 596
= 8030 1
+ 59 5
* 17 8032
+ 69 17
* 122 8034
= 8035 320
= 1 6609
mulS 5 1
law 8038
refl 231
law 8040
subst 8037 231 8032 8039 8041
refl 8033
law 8043
subst 8036 8032 231 8042 8044
= 1 8035
* 122 378
+ 8029 320
= 8047 8048
* 137 8
+ 531 533
= 8050 8051
all 8052
spec 74 17 1043
spec 8053 59 8054
spec 8049 5 8055
subst 8046 8033 8028 8056 8044
subst 8031 8033 7995 8045 8057
+ 1 596
= 8026 8059
refl 8024
law 8061
subst 8060 82 83 1043 8062
subst 8027 8028 7995 8058 8063
mulS 69 1
law 8065
subst 8023 8024 7995 8064 8066
intro 8067
gen 8068
mp 7998 8021 8069
gen 8070
gen 8071
mp 87 7993 8072
intro 8073
* 5251 5
= 8075 1
* 1 18
* 5 5251
= 8078 1
+ 1488 64
+ 1591 1817
= 8081 1
+ 70 64
+ 158 1817
= 8084 2612
spec 66 1 1043
spec 65 5 8086
refl 8083
law 8088
subst 8085 64 59 8087 8089
= 8081 6697
spec 65 17 8086
refl 8080
law 8093
subst 8091 1488 70 8092 8094
subst 8082 8083 77 8090 8095
* 5 123
+ 1591 59
= 8097 8098
spec 73 17 6706
spec 8099 5 8100
subst 8079 8080 77 8096 8101
* 5251 1
* 1 5251
= 8103 8104
spec 66 18 1043
spec 8105 1 8106
subst 8076 8077 77 8102 8107
gen 8108
gen 8109
gen 8110
mp 81 8074 8111
intro 8112
* 17 6848
+ 69 230
= 8114 8115
imp 72 8116
all 8117
* 5 5773
+ 59 3865
= 8119 8120
ind 72
* 17 4299
= 8123 1
= 69 1
+ 59 0
+ 69 0
= 8127 378
refl 8126
law 8129
subst 8128 0 3865 8016 8130
= 1 8127
add0 59
law 8133
subst 8132 8126 59 8134 8130
subst 8125 8126 8120 8131 8135
= 8123 70
refl 8119
law 8138
subst 8137 5773 1 5777 8139
subst 8124 59 8120 8136 8140
mp 8121 8122 8141
* 122 6863
= 8143 1
* 17 9
* 122 6861
= 8146 1
+ 68 17
* 122 18
+ 8149 122
= 8150 1
+ 71 17
+ 596 158
+ 8153 122
= 8154 1
+ 70 17
+ 69 8156
+ 158 122
+ 596 8158
= 8159 597
mulS 17 1
law 8161
subst 6524 230 8156 8162 6526
refl 8157
law 8164
subst 8160 8156 230 8163 8165
+ 8153 1
+ 596 2612
= 8167 8168
+ 2934 1
+ 654 8
= 8170 8171
all 8172
spec 23 69 1043
spec 8173 70 8174
spec 8169 17 8175
subst 8155 8157 8115 8166 8176
= 8150 4799
refl 8148
law 8179
subst 8178 68 71 1043 8180
subst 8151 8152 8115 8177 8181
mulS 17 8
law 8183
subst 8147 8148 8115 8182 8184
= 8143 320
refl 8114
law 8187
subst 8186 6848 9 6866 8188
subst 8144 8145 8115 8185 8189
intro 8190
gen 8191
mp 8118 8142 8192
gen 8193
gen 8194
mp 75 8113 8195
intro 8196
* 203 5
= 231 8198
imp 65 8199
all 8200
= 7971 48
ind 65
= 3865 1
subst 6354 48 0 6353 6356
subst 8204 0 48 8205 7975
mp 8202 8203 8206
= 6609 1
= 8034 1
+ 64 5
* 6 17
= 1 8211
spec 62 1 1043
spec 61 5 8213
refl 8198
law 8215
subst 8212 8198 8210 8214 8216
= 8034 42
refl 8032
law 8219
subst 8218 59 64 1043 8220
subst 8209 8210 8198 8217 8221
subst 8208 8032 8198 8222 8039
intro 8223
gen 8224
mp 8201 8207 8225
gen 8226
mp 67 8197 8227
intro 8228
* 6 203
+ 231 203
= 8230 8231
imp 61 8232
all 8233
+ 7971 0
= 6022 8235
ind 61
= 6026 1
+ 3865 0
= 1 8239
add0 7971
law 8241
refl 8235
law 8243
subst 8240 8235 7971 8242 8244
subst 2282 7971 8235 8245 8009
subst 8238 0 8235 8246 6030
mp 8236 8237 8247
* 178 6
= 8249 1
+ 3229 178
= 8251 1
+ 60 6
+ 69 5
+ 8254 178
= 8255 1
+ 60 5
s 8257
+ 8254 17
s 8259
= 8260 1
+ 8032 1
s 8262
+ 8034 5
s 8264
= 8265 1
+ 8032 203
+ 8034 6
= 8268 7134
refl 8267
law 8270
subst 8269 8032 231 8042 8271
= 1 8268
addS 8032 1
law 8274
subst 8273 8267 8263 8275 8271
subst 8266 8267 8231 8272 8276
= 8260 203
+ 8254 1
+ 378 5
= 8279 8280
+ 2865 1
+ 597 5
= 8282 8283
all 8284
spec 29 59 1043
spec 8285 1 8286
spec 8281 5 8287
refl 8258
law 8289
subst 8278 8257 8262 8288 8290
subst 8261 8263 8231 8277 8291
addS 60 5
law 8293
subst 8256 8258 8231 8292 8294
= 8251 7138
subst 8296 58 60 1043 6157
subst 8252 8253 8231 8295 8297
mulS 6 1
law 8299
subst 8250 6155 8231 8298 8300
intro 8301
gen 8302
mp 8234 8248 8303
gen 8304
mp 63 8229 8305
intro 8306
* 51 203
= 8308 203
imp 56 8309
all 8310
* 51 0
= 8312 0
ind 56
mul0 51
law 8315
mp 8313 8314 8316
* 51 6
= 8318 1
+ 55 51
* 51 5
+ 8321 51
= 8322 1
+ 55 0
s 8324
+ 8321 0
s 8326
= 8327 1
s 55
s 8321
= 8330 203
refl 8329
law 8332
subst 8331 55 1 1043 8333
= 8327 203
add0 55
law 8336
refl 8325
law 8338
subst 8335 8324 55 8337 8339
subst 8328 8329 203 8334 8340
addS 55 0
law 8342
subst 8323 8325 203 8341 8343
mulS 51 1
law 8345
subst 8319 8320 203 8344 8346
intro 8347
gen 8348
mp 8311 8317 8349
mp 57 8307 8350
intro 8351
= 6451 1
+ 7971 1
+ 3865 5
= 8355 1
= 8355 13
refl 8354
law 8358
subst 8357 7971 0 7975 8359
subst 8356 2 1 2874 8360
mulS 1 0
law 8362
subst 8353 8354 1 8361 8363
gen 8364
mp 54 8352 8365
intro 8366
* 0 203
= 8368 0
imp 49 8369
all 8370
* 0 0
= 8372 0
ind 49
mul0 0
law 8375
mp 8373 8374 8376
* 0 6
= 8378 1
+ 48 0
+ 2877 0
= 8381 1
add0 48
law 8383
subst 8382 48 0 1043 8384
mulS 0 1
law 8386
subst 8379 8380 0 8385 8387
intro 8388
gen 8389
mp 8371 8377 8390
mp 50 8367 8391
intro 8392
= 123 25
imp 8394 6533
= 138 8
imp 8396 2953
all 8397
spec 40 17 1043
spec 8398 5 8399
spec 8395 1 8400
= 145 1
= 4764 1
spec 14 5 5767
subst 8403 13 8 8404 1043
subst 8402 42 8 8405 4802
mp 36 8401 8406
intro 8407
gen 8408
gen 8409
gen 8410
mp 47 8393 8411
intro 8412
+ 17 203
= 8414 6848
imp 8415 37
imp 38 8416
all 8417
= 4299 5773
imp 8419 114
ind 38
subst 7949 5773 1 5777 1043
subst 670 4299 1 8422 7152
intro 8423
mp 8420 8421 8424
= 7215 9
inj 25 8
law 8427
+ 122 6
= 8429 1
subst 8430 6848 9 6866 1043
= 1 8429
addS 17 1
law 8433
refl 8414
law 8435
subst 8432 8414 7215 8434 8436
subst 7218 8414 9 8431 8437
mp 8426 8428 8438
mp 36 1043 8439
intro 8440
intro 8441
gen 8442
mp 8418 8425 8443
gen 8444
gen 8445
mp 41 8413 8446
intro 8447
+ 122 18
= 8449 1
+ 5251 5
= 8451 1
+ 5219 1
+ 5342 1
+ 17 123
= 8454 8455
spec 7345 17 7346
spec 8456 1 8457
= 8451 13
spec 4800 5 4801
refl 19
law 8461
subst 8459 18 5219 8460 8462
subst 8452 8453 31 8458 8463
= 1 8451
+ 5251 1
+ 122 25
= 8466 8467
= 5276 6785
all 8469
spec 23 17 1043
spec 8470 5 8471
spec 8468 1 8472
subst 8465 19 20 8473 8462
subst 8450 19 31 8464 8474
gen 8475
gen 8476
gen 8477
mp 35 8448 8478
intro 8479
+ 17 13
+ 145 17
= 1 8482
spec 8470 1 8471
spec 7344 5 8484
refl 26
law 8486
subst 8483 26 8481 8485 8487
= 8449 123
refl 20
law 8490
subst 8489 8 13 5241 8491
subst 8450 8481 26 8488 8492
subst 8452 20 26 8493 8473
gen 8494
gen 8495
gen 8496
mp 30 8480 8497
intro 8498
+ 18 203
+ 17 6848
= 8500 8501
imp 21 8502
all 8503
+ 8 0
+ 5 5773
= 8505 8506
ind 21
+ 18 0
= 8509 1
= 18 25
= 1 4299
refl 5773
law 8513
subst 8512 5773 1 5777 8514
refl 8
law 8516
subst 8511 1 5773 8515 8517
add0 8
law 8519
subst 8510 8 8506 8518 8520
mp 8507 8508 8521
+ 5251 6
= 8523 1
s 19
s 8451
= 8526 1
s 20
s 8449
= 8529 1
+ 17 9
+ 122 6861
= 8532 123
refl 8531
law 8534
subst 8533 9 6848 6869 8535
= 1 8532
addS 17 8
law 8538
subst 8537 8531 8528 8539 8535
subst 8530 8531 8501 8536 8540
= 8526 203
refl 8525
law 8543
subst 8542 19 20 1043 8544
subst 8527 8528 8501 8541 8545
addS 18 1
law 8547
subst 8524 8525 8501 8546 8548
intro 8549
gen 8550
mp 8504 8522 8551
gen 8552
gen 8553
mp 24 8499 8554
intro 8555
+ 203 5
= 6848 8557
imp 14 8558
all 8559
= 5773 2
ind 14
= 1 5277
refl 2
law 8564
subst 8563 2 1 2874 8565
subst 7947 1 2 8566 5777
mp 8561 8562 8567
s 13
+ 6 17
= 1 8570
spec 11 1 1043
spec 10 5 8572
refl 8557
law 8574
subst 8571 8557 8569 8573 8575
= 6861 203
refl 9
law 8578
subst 8577 8 13 1043 8579
subst 6862 8569 8557 8576 8580
subst 7146 9 8557 8581 6866
intro 8582
gen 8583
mp 8560 8568 8584
gen 8585
mp 16 8556 8586
intro 8587
+ 6 203
s 6848
= 8589 8590
imp 10 8591
all 8592
+ 203 0
= 8594 5774
ind 10
+ 6 0
= 8597 1
subst 7087 1 5773 8515 7109
add0 203
law 8600
subst 8598 203 5774 8599 8601
mp 8595 8596 8602
+ 178 6
= 8604 1
s 7
s 7147
= 8607 1
s 9
s 6861
= 8610 203
refl 8609
law 8612
subst 8611 9 6848 6869 8613
= 8607 203
refl 8606
law 8616
subst 8615 7 9 1043 8617
subst 8608 8609 8590 8614 8618
addS 6 1
law 8620
subst 8605 8606 8590 8619 8621
intro 8622
gen 8623
mp 8593 8603 8624
gen 8625
mp 12 8588 8626
intro 8627
+ 0 203
= 8629 203
imp 3 8630
all 8631
+ 0 0
= 8633 0
ind 3
add0 0
law 8636
mp 8634 8635 8637
+ 0 6
= 8639 1
s 2
s 5277
= 8642 203
refl 8641
law 8644
subst 8643 2 1 1043 8645
addS 0 1
law 8647
subst 8640 8641 203 8646 8648
intro 8649
gen 8650
mp 8632 8638 8651
mp 4 8628 8652"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 8
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 8 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n3) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = (n0 * n1)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = (n0 * n1)) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (n0 = n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, ((n0 * n5) = n2)) → ((∃ n5 : Nat, ((n1 * n5) = n3)) → (((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ ((∃ n5 : Nat, ((n4 * n5) = (n0 * n1))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = (n0 * n1))) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (n0 = n4)))))))))) :=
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
