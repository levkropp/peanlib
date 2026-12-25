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
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 2 10
imp 11 6
all 12
imp 13 6
v n3
= 2 15
imp 16 6
all 17
imp 18 6
imp 19 14
imp 9 20
all 21
imp 22 6
imp 14 23
imp 24 6
imp 25 6
imp 9 26
imp 27 6
= 1 4
imp 28 29
all 30
all 31"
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
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
* 132 17
+ 138 1
* 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
= 7 5
imp 151 89
all 152
imp 153 89
imp 154 89
all 155
= 1 0
imp 157 89
s 1
= 5 159
imp 160 89
all 161
imp 162 89
imp 158 163
all 164
imp 109 89
s 17
+ 167 1
= 168 5
imp 169 89
all 170
imp 171 89
imp 166 172
imp 113 173
all 174
all 175
= 8 17
imp 177 89
all 178
imp 179 89
imp 180 109
imp 113 181
all 182
all 183
+ 51 1
= 185 5
imp 186 89
all 187
imp 188 89
= 25 69
imp 190 89
all 191
imp 192 89
imp 189 193
all 194
all 195
= 70 5
imp 197 89
all 198
imp 199 89
imp 158 113
imp 200 201
all 202
all 203
= 48 5
imp 205 89
all 206
imp 207 89
imp 208 157
all 209
= 59 17
imp 211 89
all 212
imp 213 89
imp 214 109
imp 200 215
all 216
all 217
= 70 132
imp 219 89
all 220
imp 221 89
= 70 117
imp 223 89
all 224
imp 225 89
v n5
= 59 227
imp 228 89
all 229
imp 230 89
= 59 132
imp 232 89
all 233
imp 234 89
= 59 117
imp 236 89
all 237
imp 238 89
imp 235 239
imp 231 240
all 241
imp 242 89
imp 226 243
imp 244 89
imp 245 89
imp 222 246
imp 247 89
imp 235 214
imp 231 249
all 250
imp 251 89
imp 239 252
imp 253 89
imp 254 89
imp 235 255
imp 256 89
imp 257 109
imp 248 258
all 259
all 260
all 261
all 262
= 70 17
imp 264 89
all 265
imp 266 89
imp 214 239
imp 239 268
all 269
imp 270 89
imp 200 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 200 276
all 277
all 278
= 55 51
imp 280 89
all 281
imp 282 89
= 55 17
imp 284 89
all 285
imp 286 89
= 59 51
imp 288 89
all 289
imp 290 89
imp 239 291
imp 291 292
all 293
imp 294 89
imp 287 295
imp 296 89
imp 297 89
imp 283 298
imp 299 89
imp 239 214
imp 291 301
all 302
imp 303 89
imp 214 304
imp 305 89
imp 306 89
imp 291 307
imp 308 89
= 70 51
imp 310 89
all 311
imp 312 89
imp 291 240
all 314
imp 315 89
imp 226 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 291 249
all 322
imp 323 89
imp 239 324
imp 325 89
imp 326 89
imp 291 327
imp 328 89
imp 329 109
imp 321 330
imp 231 239
imp 291 332
all 333
imp 334 89
imp 222 335
imp 336 89
imp 337 89
imp 313 338
imp 339 89
imp 231 214
imp 291 341
all 342
imp 343 89
imp 235 344
imp 345 89
imp 346 89
imp 291 347
imp 348 89
imp 349 109
imp 340 350
all 351
all 331
all 353
hyp
spec 262 51 355
spec 354 5 356
spec 352 1 357
spec 331 51 358
mp 309 359 355
imp 214 291
imp 291 361
all 362
imp 363 89
imp 97 364
imp 365 89
imp 366 89
imp 283 367
imp 368 89
imp 97 369
spec 278 51 355
spec 370 5 371
spec 97 5 355
mp 287 372 373
mp 300 360 374
intro 375
gen 376
gen 377
intro 378
spec 92 5 355
mp 267 355 380
mp 200 355 355
intro 355
intro 383
gen 384
mp 270 382 385
intro 386
mp 273 381 387
intro 388
intro 389
gen 390
gen 391
mp 279 379 392
intro 393
* 117 1
= 395 5
imp 396 89
all 397
imp 398 89
= 17 1
imp 239 400
imp 399 401
spec 217 5 355
spec 402 1 403
mp 254 355 355
intro 405
intro 406
mp 256 355 407
intro 408
dne 409
mp 251 355 355
intro 411
intro 412
mp 253 410 413
intro 414
dne 415
spec 250 5 416
mp 222 355 355
intro 418
intro 419
mp 247 355 420
intro 421
dne 422
mp 222 417 423
mp 245 355 355
intro 425
intro 426
mp 247 355 427
intro 428
dne 429
mp 226 355 355
intro 431
intro 432
mp 244 430 433
intro 434
dne 435
mp 226 424 436
mp 200 404 437
mp 242 355 355
intro 439
intro 440
mp 244 430 441
intro 442
dne 443
spec 241 1 444
mp 235 355 355
intro 446
intro 447
mp 256 355 448
intro 449
dne 450
mp 235 445 451
mp 239 355 355
intro 453
intro 454
mp 253 410 455
intro 456
dne 457
mp 239 452 458
mp 214 438 459
intro 460
intro 461
gen 462
gen 463
gen 464
gen 465
mp 263 394 466
intro 467
= 5 0
imp 469 89
= 8 117
imp 471 89
all 472
imp 473 89
imp 474 400
imp 126 475
spec 183 5 355
spec 476 1 477
imp 158 126
imp 399 479
spec 203 5 355
spec 480 1 481
mp 200 482 355
mp 158 483 355
mp 113 478 484
spec 203 1 355
spec 202 5 486
mp 214 487 355
mp 470 488 355
mp 180 485 489
mp 109 355 490
intro 491
= 1 5
= 1 17
refl 5
law 495
subst 494 5 0 355 496
subst 109 0 5 497 355
intro 498
= 48 17
imp 500 89
all 501
imp 502 89
spec 209 5 355
subst 239 1 0 355 355
mp 503 504 505
mp 469 499 506
refl 1
law 508
subst 493 1 5 507 509
mp 109 355 510
intro 511
mp 158 492 512
intro 513
dne 514
mp 109 355 515
intro 516
subst 493 1 0 355 509
subst 400 0 1 518 355
intro 519
spec 209 1 355
subst 214 5 0 355 355
mp 208 521 522
mp 157 520 523
mp 109 355 524
intro 525
mp 470 517 526
intro 527
dne 528
intro 529
intro 530
gen 531
gen 532
mp 218 468 533
intro 534
spec 49 1 355
* 0 5
= 1 537
refl 48
law 539
subst 538 48 5 355 540
subst 400 48 0 536 541
mp 469 355 542
intro 543
gen 544
mp 207 355 545
intro 546
dne 547
intro 548
gen 549
mp 210 535 550
intro 551
+ 140 1
= 553 17
imp 554 89
all 555
imp 556 89
= 118 140
imp 558 89
all 559
imp 560 89
= 133 138
imp 562 89
all 563
imp 564 89
= 139 5
imp 566 89
all 567
imp 568 89
= 133 5
imp 570 89
all 571
imp 572 89
imp 569 573
imp 565 574
+ 227 1
= 576 17
imp 577 89
all 578
imp 579 89
= 576 5
imp 581 89
all 582
imp 583 89
imp 113 584
imp 580 585
all 586
spec 130 17 355
spec 587 70 588
spec 575 5 589
* 132 5
= 133 591
imp 592 89
all 593
imp 594 89
imp 189 595
spec 195 17 355
spec 596 1 597
= 0 1
imp 599 89
imp 600 189
imp 107 601
spec 175 0 355
spec 602 1 603
spec 107 1 355
mp 107 604 605
refl 0
law 607
subst 157 0 1 355 608
mp 157 355 609
intro 610
mp 600 606 611
mp 189 598 612
mp 561 590 613
= 140 1
imp 615 569
spec 115 70 355
spec 616 5 617
mp 197 618 355
mp 557 614 619
intro 620
* 17 0
mul0 17
law 623
= 140 395
refl 70
law 626
subst 625 1 0 355 627
subst 615 622 0 624 628
= 1 140
subst 630 70 5 355 627
subst 400 70 0 629 631
mp 469 355 632
intro 633
mp 158 621 634
mp 122 355 635
intro 636
gen 637
mp 199 355 638
intro 639
dne 640
intro 641
intro 642
gen 643
gen 644
mp 204 552 645
intro 646
* 17 51
+ 648 1
= 649 69
imp 650 89
all 651
imp 652 89
= 25 648
imp 654 89
all 655
imp 656 89
* 117 51
= 118 658
imp 659 89
all 660
imp 661 89
+ 658 1
= 663 5
imp 664 89
all 665
imp 666 89
imp 667 126
imp 662 668
= 133 17
imp 670 89
all 671
imp 672 89
imp 113 573
imp 673 674
all 675
* 5 51
spec 130 5 355
spec 676 677 678
spec 669 59 679
= 5 677
imp 400 126
spec 115 5 355
spec 682 677 683
= 1 648
spec 53 5 355
refl 677
law 687
subst 685 677 5 686 688
mp 681 684 689
mp 657 680 690
= 25 17
imp 692 89
all 693
imp 694 89
= 118 117
imp 696 89
all 697
imp 698 89
= 663 140
imp 700 89
all 701
imp 702 89
imp 189 703
imp 699 704
= 133 132
imp 706 89
all 707
imp 708 89
= 139 591
imp 710 89
all 711
imp 712 89
imp 113 713
imp 709 714
all 715
= 576 117
imp 717 89
all 718
imp 719 89
* 227 17
+ 721 1
= 722 140
imp 723 89
all 724
imp 725 89
imp 113 726
imp 720 727
all 728
all 729
spec 149 5 355
spec 730 5 731
spec 716 51 732
spec 705 1 733
spec 102 5 355
mp 695 734 735
mp 189 736 355
mp 653 691 737
intro 738
gen 739
gen 740
mp 196 647 741
intro 742
= 168 17
imp 744 89
all 745
imp 746 89
spec 155 5 355
s 117
+ 749 1
= 750 17
imp 751 89
all 752
imp 753 89
= 750 5
imp 755 89
all 756
imp 757 89
imp 113 758
imp 754 759
s 132
+ 761 1
= 762 17
imp 763 89
all 764
imp 765 89
= 762 5
imp 767 89
all 768
imp 769 89
imp 113 770
imp 766 771
all 772
spec 130 6 355
spec 773 1 774
spec 760 5 775
imp 400 89
imp 777 758
imp 126 778
spec 175 5 355
spec 779 1 780
mp 113 781 355
mp 166 782 355
mp 172 776 783
mp 180 784 355
mp 747 748 785
intro 786
dne 787
intro 788
intro 789
gen 790
gen 791
mp 184 743 792
intro 793
spec 164 1 355
mp 158 795 355
= 762 117
imp 797 89
all 798
imp 799 89
spec 798 1 355
+ 761 5
= 802 1
+ 117 5
= 1 117
+ 132 17
= 1 806
refl 804
law 808
subst 807 804 17 355 809
refl 17
law 811
subst 805 17 804 810 812
= 802 133
subst 494 5 159 355 496
+ 1 117
+ 51 816
+ 117 159
+ 132 6
= 1 819
= 819 1
+ 117 185
+ 51 5
+ 132 823
= 824 1
+ 51 118
+ 132 5
+ 51 827
= 828 185
+ 1 132
= 133 830
spec 15 117 355
spec 831 1 832
refl 826
law 834
subst 829 118 816 833 835
+ 132 185
+ 51 133
= 837 838
+ 227 8
+ 5 576
= 840 841
all 842
spec 34 117 355
spec 843 51 844
spec 839 1 845
subst 825 826 817 836 846
= 819 133
= 6 1
+ 1 51
spec 15 1 355
spec 14 51 851
+ 5 51
= 1 853
= 853 1
+ 1 0
s 856
+ 5 0
s 858
= 859 159
add0 1
law 861
refl 857
law 863
subst 860 856 1 862 864
addS 1 0
law 866
subst 855 857 159 865 867
refl 850
law 869
subst 854 850 159 868 870
subst 849 850 185 852 871
refl 818
law 873
subst 848 159 185 872 874
subst 821 822 817 847 875
subst 820 818 817 876 874
+ 51 117
+ 878 1
+ 51 132
+ 880 5
= 881 1
+ 880 1
= 883 838
+ 823 1
+ 51 8
= 885 886
all 887
spec 23 51 355
spec 888 117 889
spec 884 1 890
subst 882 826 817 836 891
= 802 13
= 761 1
+ 117 51
spec 831 51 832
+ 132 51
= 1 897
= 897 1
+ 117 0
s 900
+ 132 0
s 902
= 903 159
add0 117
law 905
refl 901
law 907
subst 904 900 117 906 908
addS 117 0
law 910
subst 899 901 749 909 911
refl 895
law 913
subst 898 895 749 912 914
subst 894 895 878 896 915
refl 750
law 917
subst 893 749 878 916 918
subst 803 879 817 892 919
subst 803 817 818 877 920
subst 814 159 5 815 921
subst 803 804 17 813 922
mp 751 801 923
intro 924
mp 800 355 925
intro 926
gen 927
mp 162 796 928
intro 929
dne 930
mp 754 355 931
intro 932
= 117 1
= 117 118
= 1 900
+ 17 0
add0 17
law 938
refl 937
law 940
subst 936 937 17 939 941
subst 935 0 1 518 942
subst 934 25 5 355 943
mp 37 355 944
intro 945
dne 946
mp 754 355 947
intro 948
mp 158 933 949
intro 950
dne 951
mp 754 355 952
intro 953
gen 954
mp 112 355 955
intro 956
dne 957
intro 958
intro 959
gen 960
gen 961
mp 176 794 962
intro 963
= 159 0
imp 965 89
= 6 159
imp 967 89
all 968
imp 969 89
imp 966 970
imp 164 971
all 972
= 0 0
imp 974 89
= 0 159
imp 976 89
all 977
imp 978 89
imp 975 979
ind 164
mp 974 355 608
intro 982
dne 983
intro 984
mp 980 981 985
= 159 159
spec 968 1 355
refl 159
law 989
mp 987 988 990
intro 991
intro 992
intro 993
gen 994
mp 973 986 995
mp 165 964 996
intro 997
nz 1
law 999
+ 5 159
= 1001 858
+ 1 6
= 1003 856
= 6 0
imp 1004 1005
+ 1 167
= 1007 13
= 167 5
imp 1008 1009
all 1010
spec 46 159 355
spec 1011 0 1012
spec 1006 5 1013
+ 17 6
= 1015 1
+ 167 5
= 1017 1
= 1 937
add0 5
law 1020
refl 858
law 1022
subst 1019 858 5 1021 1023
subst 1018 5 858 1024 355
+ 51 13
= 1 1017
+ 51 17
+ 1028 5
= 1029 1
+ 51 18
= 1031 185
= 25 42
spec 15 5 355
spec 1033 1 1034
refl 886
law 1036
subst 1032 8 13 1035 1037
+ 1028 1
+ 51 25
= 1039 1040
spec 888 5 889
spec 1041 1 1042
subst 1030 886 1026 1038 1043
= 1017 13
= 167 1
spec 1033 51 1034
+ 17 51
= 1 1048
= 1048 1
s 937
= 1051 159
refl 859
law 1053
subst 1052 858 5 1021 1054
addS 5 0
law 1056
subst 1050 859 6 1055 1057
refl 853
law 1059
subst 1049 853 6 1058 1060
subst 1046 853 823 1047 1061
refl 7
law 1063
subst 1045 6 823 1062 1064
subst 1018 885 1026 1044 1065
subst 1027 7 1026 1066 1064
+ 5 185
+ 17 823
= 1069 1
+ 17 185
= 1071 1040
+ 117 8
+ 5 118
= 1073 1074
all 1075
spec 34 5 355
spec 1076 51 1077
spec 1072 1 1078
subst 1070 886 1026 1038 1079
= 1015 25
refl 1001
law 1082
subst 1081 159 185 872 1083
subst 1016 1068 1026 1080 1084
subst 1016 1026 7 1067 1085
subst 1016 7 858 1025 1086
mp 1002 1014 1087
mp 965 1000 1088
mp 89 355 1089
intro 1090
gen 1091
mp 153 355 1092
intro 1093
dne 1094
intro 1095
gen 1096
mp 156 998 1097
intro 1098
* 227 117
+ 1100 1
= 1101 138
imp 1102 89
all 1103
imp 1104 89
v n6
* 1106 132
+ 1107 1
= 1108 1100
imp 1109 89
all 1110
imp 1111 89
* 5 117
* 132 1
+ 1113 1114
+ 1100 1115
= 1116 138
spec 1110 1115 355
* 17 132
+ 1119 64
+ 1107 1120
* 1 117
= 1121 1122
+ 227 5
= 1 227
+ 1106 17
= 1 1126
refl 1124
law 1128
subst 1127 1124 132 355 1129
refl 132
law 1131
subst 1125 132 1124 1130 1132
* 1126 5
+ 1119 1134
+ 1107 1135
* 1126 1
= 1136 1137
= 1 827
refl 118
law 1140
subst 1139 118 17 355 1141
subst 805 17 118 1142 812
= 1136 1
* 1 227
* 117 227
+ 1113 1146
+ 1145 1147
+ 64 1148
* 1124 118
* 1126 827
= 1 1151
= 1151 1
+ 5 227
* 1154 816
+ 17 1106
+ 5 132
* 1156 1157
= 1158 1
+ 64 1113
+ 1145 1146
+ 1160 1161
* 5 17
+ 1163 1119
* 5 1106
* 132 1106
+ 1165 1166
+ 1164 1167
= 1168 1
+ 1113 1161
+ 64 1170
+ 1119 1167
+ 1163 1172
+ 1163 1
= 1173 1174
+ 1165 1
+ 1119 1176
+ 1119 1
+ 1165 1178
= 1177 1179
+ 1146 8
+ 1146 1
+ 5 1182
= 1181 1183
all 1184
spec 34 1113 355
spec 1185 1145 1186
spec 1180 1146 1187
refl 1171
law 1189
subst 1175 1170 1148 1188 1190
+ 1164 1
+ 1163 1178
= 1192 1193
* 17 117
+ 1195 5
+ 1196 1
+ 1195 8
= 1197 1198
all 1199
spec 23 64 355
spec 1200 1113 1201
spec 1194 1161 1202
subst 1169 1171 1149 1191 1203
* 5 816
* 227 816
+ 1205 1206
* 17 1157
* 1106 1157
+ 1208 1209
= 1210 1
+ 1160 1206
+ 1164 1209
= 1213 1192
= 1209 1
* 227 1
+ 1216 1100
* 1106 5
+ 1218 1107
= 1219 1
+ 1145 1100
+ 1165 1107
= 1222 1176
* 1106 1
* 1 1106
= 1224 1225
spec 66 227 355
spec 1226 117 1227
refl 1221
law 1229
subst 1223 1100 1146 1228 1230
+ 1 1107
= 1219 1232
spec 1226 1 1227
refl 1217
law 1235
subst 1233 1216 1145 1234 1236
subst 1220 1221 1161 1231 1237
* 1106 8
+ 1218 1224
= 1239 1240
v n7
* 1242 8
* 1242 5
* 1242 1
+ 1244 1245
= 1243 1246
all 1247
spec 74 227 355
spec 1248 1 1249
spec 1241 117 1250
subst 1215 1217 1161 1238 1251
refl 1212
law 1253
subst 1214 1206 1161 1252 1254
+ 1 1209
= 1210 1256
= 1208 1
+ 59 1113
+ 69 1119
+ 1 1119
= 1260 1261
* 1 17
= 70 1263
spec 66 5 355
spec 1264 1 1265
refl 1259
law 1267
subst 1262 59 64 1266 1268
* 117 8
+ 140 395
= 1270 1271
all 1272
spec 74 5 355
spec 1273 1 1274
spec 72 117 1275
subst 1258 1259 1160 1269 1276
refl 1207
law 1278
subst 1257 1205 1160 1277 1279
subst 1211 1212 1162 1255 1280
* 1156 1
+ 70 1224
= 1282 1283
* 804 1
+ 395 59
= 1285 1286
all 1287
spec 80 5 355
spec 1288 227 1289
spec 1284 816 1290
subst 1159 1207 1162 1281 1291
subst 1159 1162 1149 1204 1292
* 1154 118
* 1156 827
= 1295 1282
refl 1294
law 1297
subst 1296 118 816 833 1298
* 1 827
= 1151 1300
+ 1106 1
+ 1 1106
= 1302 1303
spec 15 227 355
spec 1304 5 1305
refl 1150
law 1307
subst 1301 1124 1154 1306 1308
subst 1153 1294 1155 1299 1309
subst 1153 1155 1149 1293 1310
subst 1152 1150 1149 1311 1308
+ 1145 1113
+ 64 1313
+ 1146 1314
+ 1165 1119
+ 1163 1316
+ 1166 1317
= 1318 1
+ 1146 1313
+ 64 1320
+ 1166 1316
+ 1163 1322
= 1323 1174
= 1322 1
+ 1146 1113
+ 1145 1326
+ 1166 1119
+ 1165 1328
= 1329 1176
+ 1166 1
+ 1 1166
= 1331 1332
spec 15 1146 355
spec 1333 1113 1334
refl 1327
law 1336
subst 1330 1326 1147 1335 1337
+ 1166 1176
+ 1165 1331
= 1339 1340
* 227 1242
+ 1342 8
+ 1342 1
+ 5 1344
= 1343 1345
all 1346
spec 34 1146 355
spec 1347 1145 1348
spec 1341 1113 1349
subst 1325 1327 1148 1338 1350
refl 1321
law 1352
subst 1324 1320 1148 1351 1353
+ 1166 1174
+ 1163 1331
= 1355 1356
spec 1347 64 1348
spec 1357 1313 1358
subst 1319 1321 1149 1354 1359
* 1124 1
+ 1113 1361
+ 1146 1362
+ 1166 1135
= 1364 1331
= 1135 1
+ 64 1145
+ 1113 1367
+ 1163 1165
+ 1119 1369
= 1370 1
+ 1113 1145
+ 64 1372
+ 1119 1165
+ 1163 1374
= 1375 1174
= 1178 1261
spec 15 1113 355
spec 1377 1145 1378
refl 1373
law 1380
subst 1376 1372 1313 1379 1381
+ 1119 1174
= 1383 1193
spec 1185 64 1186
spec 1384 1145 1385
subst 1371 1373 1314 1382 1386
= 1135 1178
= 1134 1
* 1154 1
* 1156 5
= 1391 1
+ 59 1216
+ 69 1218
= 1394 1
+ 64 1216
+ 1163 1218
= 1397 1174
refl 1396
law 1399
subst 1398 1216 1145 1234 1400
+ 1 1218
= 1394 1402
refl 1393
law 1404
subst 1403 59 64 1266 1405
subst 1395 1396 1367 1401 1406
spec 1284 1 1290
subst 1392 1393 1367 1407 1408
= 1134 64
refl 1361
law 1411
subst 1410 1124 1154 1306 1412
subst 1389 1390 1367 1409 1413
refl 1362
law 1415
subst 1388 1361 1367 1414 1416
subst 1366 1368 1314 1387 1417
refl 1363
law 1419
subst 1365 1362 1314 1418 1420
+ 1 1135
= 1136 1422
+ 1100 1362
refl 1424
law 1425
subst 1423 1100 1146 1228 1426
subst 1144 1363 1315 1421 1427
subst 1144 1315 1149 1360 1428
subst 1144 1149 1150 1312 1429
subst 1138 118 17 1143 1430
subst 1123 1124 132 1133 1431
mp 1117 1118 1432
intro 1433
mp 1112 355 1434
intro 1435
gen 1436
mp 121 355 1437
intro 1438
dne 1439
mp 1105 355 1440
intro 1441
gen 1442
mp 136 355 1443
intro 1444
dne 1445
intro 1446
intro 1447
gen 1448
gen 1449
gen 1450
gen 1451
mp 150 1099 1452
intro 1453
+ 132 8
= 1455 17
spec 718 8 355
+ 227 18
= 1458 1
= 1458 13
= 1 132
+ 227 17
= 1 1462
refl 827
law 1464
subst 1463 827 117 355 1465
refl 117
law 1467
subst 1461 117 827 1466 1468
+ 1 1157
+ 827 1
+ 1462 5
= 1 1472
= 1472 1
+ 1157 1
+ 17 227
+ 1476 5
= 1477 1
+ 5 830
spec 1076 1 1077
spec 32 132 1480
+ 5 133
+ 17 1124
= 1483 25
+ 1 227
= 576 1485
spec 15 132 355
spec 1486 1 1487
refl 1482
law 1489
subst 1484 133 830 1488 1490
+ 1476 1
+ 17 576
= 1492 1493
+ 804 1
= 1495 1073
all 1496
spec 23 5 355
spec 1497 132 1498
spec 1494 1 1499
subst 1478 1482 1479 1491 1500
subst 1478 1479 1470 1481 1501
= 1472 13
spec 1486 5 1487
refl 1471
law 1505
subst 1503 827 1157 1504 1506
subst 1474 1475 1470 1502 1507
subst 1473 1471 1470 1508 1506
+ 132 13
+ 5 17
+ 227 1511
= 1512 1
+ 1 827
+ 5 1462
= 1515 8
refl 1514
law 1517
subst 1516 827 1157 1504 1518
+ 1106 8
+ 5 1302
= 1520 1521
all 1522
spec 34 132 355
spec 1523 1 1524
spec 842 5 1525
subst 1513 1514 1470 1519 1526
= 1458 576
refl 1455
law 1529
subst 1528 8 13 1035 1530
subst 1459 1510 1470 1527 1531
subst 1459 1470 1471 1509 1532
subst 1460 827 117 1469 1533
subst 1459 118 17 1143 1534
mp 1456 1457 1535
intro 1536
mp 720 355 1537
intro 1538
gen 1539
mp 121 355 1540
intro 1541
dne 1542
mp 673 355 1543
intro 1544
gen 1545
mp 121 355 1546
intro 1547
dne 1548
intro 1549
intro 1550
gen 1551
gen 1552
gen 1553
mp 131 1454 1554
intro 1555
= 858 1
spec 111 0 355
= 937 1
subst 1559 5 1 355 1021
mp 1557 1558 1560
intro 1561
intro 1562
gen 1563
gen 1564
mp 116 1556 1565
intro 1566
spec 105 1 355
spec 3 1 355
mp 3 1568 1569
intro 1570
gen 1571
mp 108 1567 1572
intro 1573
= 856 1
spec 100 0 355
mp 1575 1576 862
intro 1577
gen 1578
mp 103 1574 1579
intro 1580
spec 95 1 355
spec 56 1 355
mp 56 1582 1583
intro 1584
gen 1585
mp 98 1581 1586
intro 1587
spec 90 51 355
spec 53 1 355
mp 53 1589 1590
intro 1591
gen 1592
mp 93 1588 1593
intro 1594
* 69 159
* 5 159
* 17 1597
= 1596 1598
imp 84 1599
all 1600
* 59 0
* 1 0
* 5 1603
= 1602 1604
ind 84
* 69 0
= 1607 1
* 5 0
= 622 70
= 1 1609
mul0 1
law 1612
refl 1603
law 1614
subst 1611 1603 0 1613 1615
refl 1609
law 1617
subst 1610 0 1603 1616 1618
= 1 622
mul0 5
law 1621
subst 1620 1609 0 1622 1618
subst 599 1609 1604 1619 1623
mul0 59
law 1625
subst 1608 0 1604 1624 1626
mp 1605 1606 1627
* 117 17
* 1629 6
= 1630 1
+ 82 69
* 1629 5
+ 1633 1629
= 1634 1
+ 83 69
* 117 69
+ 1637 1629
= 1638 1
+ 59 5
* 17 1640
+ 69 17
* 117 1642
= 1643 395
* 17 6
= 1 1645
mulS 5 1
law 1647
refl 1597
law 1649
subst 1646 1597 1640 1648 1650
refl 1641
law 1652
subst 1644 1640 1597 1651 1653
= 1 1643
+ 69 1
* 117 1656
+ 1637 395
= 1657 1658
* 132 8
+ 591 1114
= 1660 1661
all 1662
spec 74 17 355
spec 1663 59 1664
spec 1659 5 1665
subst 1655 1641 1636 1666 1653
subst 1639 1641 1598 1654 1667
+ 1 1629
= 1634 1669
refl 1632
law 1671
subst 1670 82 83 355 1672
subst 1635 1636 1598 1668 1673
mulS 69 1
law 1675
subst 1631 1632 1598 1674 1676
intro 1677
gen 1678
mp 1601 1628 1679
gen 1680
gen 1681
mp 87 1595 1682
intro 1683
+ 117 17
* 1685 5
= 1686 1
* 1 18
* 5 1685
= 1689 1
+ 1263 64
+ 1113 1163
= 1692 1
+ 70 64
+ 140 1163
= 1695 553
spec 66 1 355
spec 65 5 1697
refl 1694
law 1699
subst 1696 64 59 1698 1700
+ 1 1163
= 1692 1702
spec 65 17 1697
refl 1691
law 1705
subst 1703 1263 70 1704 1706
subst 1693 1694 77 1701 1707
* 5 118
+ 1113 59
= 1709 1710
spec 74 1 355
spec 73 17 1712
spec 1711 5 1713
subst 1690 1691 77 1708 1714
* 1685 1
* 1 1685
= 1716 1717
spec 66 18 355
spec 1718 1 1719
subst 1687 1688 77 1715 1720
gen 1721
gen 1722
gen 1723
mp 81 1684 1724
intro 1725
* 17 1001
* 17 159
+ 69 1728
= 1727 1729
imp 72 1730
all 1731
* 5 856
+ 59 1609
= 1733 1734
ind 72
* 17 858
= 1737 1
= 69 1
+ 59 0
+ 69 0
= 1741 1656
refl 1740
law 1743
subst 1742 0 1609 1623 1744
= 1 1741
add0 59
law 1747
subst 1746 1740 59 1748 1744
subst 1739 1740 1734 1745 1749
= 1737 70
refl 1733
law 1752
subst 1751 856 1 862 1753
subst 1738 59 1734 1750 1754
mp 1735 1736 1755
* 117 1015
= 1757 1
* 17 9
s 18
* 117 1760
= 1761 1
+ 68 17
* 117 18
+ 1764 117
= 1765 1
+ 71 17
+ 1629 140
+ 1768 117
= 1769 1
+ 70 17
+ 69 1771
+ 140 117
+ 1629 1773
+ 1629 1
= 1774 1775
* 117 6
= 1 1777
mulS 17 1
law 1779
refl 1728
law 1781
subst 1778 1728 1771 1780 1782
refl 1772
law 1784
subst 1776 1771 1728 1783 1785
+ 1768 1
+ 1629 553
= 1787 1788
* 132 117
+ 1790 5
+ 1791 1
+ 1790 8
= 1792 1793
all 1794
spec 23 69 355
spec 1795 70 1796
spec 1789 17 1797
subst 1770 1772 1729 1786 1798
= 1765 816
refl 1763
law 1801
subst 1800 68 71 355 1802
subst 1766 1767 1729 1799 1803
mulS 17 8
law 1805
subst 1762 1763 1729 1804 1806
= 1757 395
addS 5 1
law 1809
refl 1727
law 1811
subst 1808 1001 9 1810 1812
subst 1758 1759 1729 1807 1813
intro 1814
gen 1815
mp 1732 1756 1816
gen 1817
gen 1818
mp 75 1726 1819
intro 1820
* 159 5
= 1597 1822
imp 65 1823
all 1824
= 1603 48
ind 65
= 1609 1
subst 538 48 0 536 540
subst 1828 0 48 1829 1613
mp 1826 1827 1830
= 1645 1
= 1642 1
+ 64 5
* 6 17
= 1 1835
spec 62 1 355
spec 61 5 1837
refl 1822
law 1839
subst 1836 1822 1834 1838 1840
= 1642 42
refl 1640
law 1843
subst 1842 59 64 355 1844
subst 1833 1834 1822 1841 1845
subst 1832 1640 1822 1846 1648
intro 1847
gen 1848
mp 1825 1831 1849
gen 1850
mp 67 1821 1851
intro 1852
* 6 159
+ 1597 159
= 1854 1855
imp 61 1856
all 1857
* 159 0
+ 1603 0
= 1859 1860
ind 61
* 6 0
= 1863 1
+ 1609 0
= 1 1865
add0 1603
law 1867
refl 1860
law 1869
subst 1866 1860 1603 1868 1870
subst 599 1603 1860 1871 1616
mul0 159
law 1873
subst 1864 0 1860 1872 1874
mp 1861 1862 1875
* 167 6
= 1877 1
+ 58 6
* 167 5
+ 1880 167
= 1881 1
+ 60 6
+ 69 5
+ 1884 167
= 1885 1
+ 60 5
s 1887
+ 1884 17
s 1889
= 1890 1
+ 1640 1
s 1892
+ 1642 5
s 1894
= 1895 1
+ 1640 159
+ 1642 6
= 1898 1003
refl 1897
law 1900
subst 1899 1640 1597 1651 1901
= 1 1898
addS 1640 1
law 1904
subst 1903 1897 1893 1905 1901
subst 1896 1897 1855 1902 1906
= 1890 159
+ 1884 1
+ 1656 5
= 1909 1910
+ 1629 5
+ 1912 1
+ 1775 5
= 1913 1914
all 1915
spec 29 59 355
spec 1916 1 1917
spec 1911 5 1918
refl 1888
law 1920
subst 1908 1887 1892 1919 1921
subst 1891 1893 1855 1907 1922
addS 60 5
law 1924
subst 1886 1888 1855 1923 1925
= 1881 1007
refl 1879
law 1928
subst 1927 58 60 355 1929
subst 1882 1883 1855 1926 1930
mulS 6 1
law 1932
subst 1878 1879 1855 1931 1933
intro 1934
gen 1935
mp 1858 1876 1936
gen 1937
mp 63 1853 1938
intro 1939
* 51 159
= 1941 159
imp 56 1942
all 1943
* 51 0
= 1945 0
ind 56
mul0 51
law 1948
mp 1946 1947 1949
* 51 6
= 1951 1
+ 55 51
* 51 5
+ 1954 51
= 1955 1
+ 55 0
s 1957
+ 1954 0
s 1959
= 1960 1
s 55
s 1954
= 1963 159
refl 1962
law 1965
subst 1964 55 1 355 1966
= 1960 159
add0 55
law 1969
refl 1958
law 1971
subst 1968 1957 55 1970 1972
subst 1961 1962 159 1967 1973
addS 55 0
law 1975
subst 1956 1958 159 1974 1976
mulS 51 1
law 1978
subst 1952 1953 159 1977 1979
intro 1980
gen 1981
mp 1944 1950 1982
mp 57 1940 1983
intro 1984
= 677 1
+ 1603 1
+ 1609 5
= 1988 1
= 1988 13
refl 1987
law 1991
subst 1990 1603 0 1613 1992
subst 1989 2 1 1569 1993
mulS 1 0
law 1995
subst 1986 1987 1 1994 1996
gen 1997
mp 54 1985 1998
intro 1999
* 0 159
= 2001 0
imp 49 2002
all 2003
* 0 0
= 2005 0
ind 49
mul0 0
law 2008
mp 2006 2007 2009
* 0 6
= 2011 1
+ 48 0
+ 537 0
= 2014 1
add0 48
law 2016
subst 2015 48 0 355 2017
mulS 0 1
law 2019
subst 2012 2013 0 2018 2020
intro 2021
gen 2022
mp 2004 2010 2023
mp 50 2000 2024
intro 2025
= 118 25
= 117 17
imp 2027 2028
= 133 8
= 132 5
imp 2030 2031
all 2032
spec 40 17 355
spec 2033 5 2034
spec 2029 1 2035
= 804 1
+ 5 117
= 2038 1
spec 14 5 851
subst 2039 13 8 2040 355
= 118 816
spec 15 17 355
spec 2042 1 2043
subst 2037 42 8 2041 2044
mp 36 2036 2045
intro 2046
gen 2047
gen 2048
gen 2049
mp 47 2026 2050
intro 2051
+ 17 159
= 2053 1001
imp 2054 37
imp 38 2055
all 2056
= 858 856
imp 2058 109
ind 38
subst 1559 856 1 862 355
subst 400 858 1 2061 1024
intro 2062
mp 2059 2060 2063
s 25
= 2065 9
inj 25 8
law 2067
s 804
= 2069 1
+ 117 6
= 2071 1
subst 2072 1001 9 1810 355
= 1 2071
addS 17 1
law 2075
refl 2053
law 2077
subst 2074 2053 2065 2076 2078
subst 2070 2053 9 2073 2079
mp 2066 2068 2080
mp 36 355 2081
intro 2082
intro 2083
gen 2084
mp 2057 2064 2085
gen 2086
gen 2087
mp 41 2052 2088
intro 2089
+ 117 18
= 2091 1
+ 1685 5
= 2093 1
+ 1511 1
+ 17 117
+ 2096 1
+ 17 118
= 2097 2098
spec 1497 17 1498
spec 2099 1 2100
= 2093 13
spec 2042 5 2043
refl 19
law 2104
subst 2102 18 1511 2103 2105
subst 2094 2095 31 2101 2106
= 1 2093
+ 1685 1
+ 117 25
= 2109 2110
= 1471 1455
all 2112
spec 23 17 355
spec 2113 5 2114
spec 2111 1 2115
subst 2108 19 20 2116 2105
subst 2092 19 31 2107 2117
gen 2118
gen 2119
gen 2120
mp 35 2090 2121
intro 2122
+ 17 13
+ 804 17
= 1 2125
spec 2113 1 2114
spec 1496 5 2127
refl 26
law 2129
subst 2126 26 2124 2128 2130
= 2091 118
refl 20
law 2133
subst 2132 8 13 1035 2134
subst 2092 2124 26 2131 2135
subst 2094 20 26 2136 2116
gen 2137
gen 2138
gen 2139
mp 30 2123 2140
intro 2141
+ 18 159
+ 17 1001
= 2143 2144
imp 21 2145
all 2146
+ 8 0
+ 5 856
= 2148 2149
ind 21
+ 18 0
= 2152 1
= 18 25
= 1 858
refl 856
law 2156
subst 2155 856 1 862 2157
refl 8
law 2159
subst 2154 1 856 2158 2160
add0 8
law 2162
subst 2153 8 2149 2161 2163
mp 2150 2151 2164
+ 1685 6
= 2166 1
s 19
s 2093
= 2169 1
s 20
s 2091
= 2172 1
+ 17 9
+ 117 1760
= 2175 118
= 1 1015
subst 2177 1001 9 1810 1083
refl 2174
law 2179
subst 2176 9 1001 2178 2180
= 1 2175
addS 17 8
law 2183
subst 2182 2174 2171 2184 2180
subst 2173 2174 2144 2181 2185
= 2169 159
refl 2168
law 2188
subst 2187 19 20 355 2189
subst 2170 2171 2144 2186 2190
addS 18 1
law 2192
subst 2167 2168 2144 2191 2193
intro 2194
gen 2195
mp 2147 2165 2196
gen 2197
gen 2198
mp 24 2142 2199
intro 2200
+ 159 5
= 1001 2202
imp 14 2203
all 2204
= 856 2
ind 14
+ 0 5
= 1 2208
refl 2
law 2210
subst 2209 2 1 1569 2211
subst 1557 1 2 2212 862
mp 2206 2207 2213
= 1760 1
s 13
+ 6 17
= 1 2217
spec 11 1 355
spec 10 5 2219
refl 2202
law 2221
subst 2218 2202 2216 2220 2222
= 1760 159
refl 9
law 2225
subst 2224 8 13 355 2226
subst 2215 2216 2202 2223 2227
subst 1016 9 2202 2228 1810
intro 2229
gen 2230
mp 2205 2214 2231
gen 2232
mp 16 2201 2233
intro 2234
+ 6 159
s 1001
= 2236 2237
imp 10 2238
all 2239
+ 159 0
= 2241 857
ind 10
+ 6 0
= 2244 1
subst 967 1 856 2158 990
add0 159
law 2247
subst 2245 159 857 2246 2248
mp 2242 2243 2249
+ 167 6
= 2251 1
s 7
s 1017
= 2254 1
s 9
s 1760
= 2257 159
refl 2256
law 2259
subst 2258 9 1001 2178 2260
= 2254 159
refl 2253
law 2263
subst 2262 7 9 355 2264
subst 2255 2256 2237 2261 2265
addS 6 1
law 2267
subst 2252 2253 2237 2266 2268
intro 2269
gen 2270
mp 2240 2250 2271
gen 2272
mp 12 2235 2273
intro 2274
+ 0 159
= 2276 159
imp 3 2277
all 2278
+ 0 0
= 2280 0
ind 3
add0 0
law 2283
mp 2281 2282 2284
+ 0 6
= 2286 1
s 2
s 2208
= 2289 159
refl 2288
law 2291
subst 2290 2 1 355 2292
addS 0 1
law 2294
subst 2287 2288 159 2293 2295
intro 2296
gen 2297
mp 2279 2285 2298
mp 4 2275 2299"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 * n2) = (Nat.succ 0)) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)))) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n1 * n2) = (Nat.succ 0))) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (Nat.succ 0))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = n1))))))) → (n1 = (Nat.succ 0))))) :=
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
