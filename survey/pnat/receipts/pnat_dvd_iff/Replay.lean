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
  peanis_table% "v n2
s 0
v n0
s 2
* 1 3
v n1
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
* 1 2
= 12 6
imp 13 8
all 14
imp 15 8
imp 11 16
imp 16 11
imp 18 8
imp 17 19
imp 20 8
all 21
all 22"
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
* 1 0
= 48 0
all 49
* 0 1
= 51 0
all 52
s 0
* 1 54
= 55 1
all 56
* 54 1
= 58 1
all 59
* 6 1
* 5 1
+ 62 1
= 61 63
all 64
all 65
* 1 5
= 62 67
all 68
all 69
* 17 8
* 17 5
* 17 1
+ 72 73
= 71 74
all 75
all 76
all 77
* 18 1
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 1
* 17 62
= 85 86
all 87
all 88
all 89
= 2 5
bot
imp 91 92
all 93
imp 94 92
all 95
= 5 1
= 25 5
imp 98 92
all 99
imp 100 92
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 92
all 108
imp 109 92
= 106 5
imp 111 92
all 112
imp 113 92
imp 101 114
imp 110 115
all 116
all 117
all 118
s 17
+ 120 1
= 121 6
imp 122 92
all 123
imp 124 92
imp 101 125
all 126
all 127
= 7 5
imp 129 92
all 130
imp 131 92
imp 132 92
all 133
= 121 5
imp 135 92
all 136
imp 137 92
imp 97 92
imp 138 139
all 140
all 141
= 1 0
imp 143 92
s 1
= 5 145
imp 146 92
all 147
imp 148 92
imp 144 149
all 150
+ 54 1
= 152 6
imp 153 92
all 154
imp 155 92
all 156
* 120 1
= 158 6
imp 159 92
all 160
imp 161 92
* 120 145
= 163 6
imp 164 92
all 165
imp 166 92
imp 162 167
imp 167 162
hyp
s 105
* 171 1
= 172 120
imp 173 92
all 174
imp 175 92
spec 174 145 170
mp 164 177 170
intro 178
mp 176 170 179
intro 180
gen 181
mp 166 170 182
intro 183
dne 184
intro 185
mp 169 170 186
* 171 145
= 188 120
imp 189 92
all 190
imp 191 92
spec 150 1 170
mp 144 193 170
v n4
s 195
* 196 145
= 197 171
imp 198 92
all 199
imp 200 92
spec 199 1 170
* 196 6
= 203 1
* 171 5
* 196 1
= 203 206
= 1 17
refl 5
law 209
subst 208 5 145 170 210
refl 188
law 212
subst 207 145 5 211 213
subst 204 205 120 170 214
mp 189 202 215
intro 216
mp 201 170 217
intro 218
gen 219
mp 148 194 220
intro 221
dne 222
intro 223
= 0 6
= 152 120
imp 226 92
all 227
imp 228 92
= 152 5
imp 230 92
all 231
imp 232 92
= 0 1
imp 234 92
imp 233 235
spec 141 0 170
spec 236 6 237
spec 156 5 170
mp 229 238 239
* 120 0
* 171 0
= 242 1
= 242 172
= 1 5
refl 1
law 246
subst 245 1 0 170 247
refl 241
law 249
subst 244 0 1 248 250
subst 243 158 6 170 251
= 1 242
spec 49 120 170
subst 253 241 0 254 250
subst 234 241 6 252 255
mp 225 240 256
intro 257
mp 144 224 258
mp 192 170 259
intro 260
gen 261
mp 161 170 262
intro 263
dne 264
intro 265
mp 168 187 266
intro 267
gen 268
gen 269
intro 270
imp 95 156
spec 127 0 170
spec 272 1 273
spec 95 1 170
mp 95 274 275
gen 276
mp 157 271 277
intro 278
= 145 0
imp 280 92
= 6 145
imp 282 92
all 283
imp 284 92
imp 281 285
imp 150 286
all 287
= 0 0
imp 289 92
= 0 145
imp 291 92
all 292
imp 293 92
imp 290 294
ind 150
refl 0
law 297
mp 289 170 298
intro 299
dne 300
intro 301
mp 295 296 302
= 145 145
spec 283 1 170
refl 145
law 306
mp 304 305 307
intro 308
intro 309
intro 310
gen 311
mp 288 303 312
mp 151 279 313
intro 314
= 121 17
imp 316 92
all 317
imp 318 92
spec 133 5 170
= 8 17
imp 321 92
all 322
imp 323 92
+ 171 1
= 325 17
imp 326 92
all 327
imp 328 92
= 325 5
imp 330 92
all 331
imp 332 92
imp 101 333
imp 329 334
+ 196 1
= 336 17
imp 337 92
all 338
imp 339 92
= 336 5
imp 341 92
all 342
imp 343 92
imp 101 344
imp 340 345
all 346
spec 118 6 170
spec 347 1 348
spec 335 5 349
mp 138 350 170
spec 103 1 170
spec 102 5 352
subst 208 5 1 170 210
mp 245 353 354
mp 324 351 355
mp 319 320 356
intro 357
intro 358
gen 359
gen 360
mp 142 315 361
intro 362
nz 1
law 364
+ 5 145
+ 5 0
= 366 367
+ 1 6
+ 1 0
= 369 370
= 6 0
imp 371 372
+ 1 120
= 374 13
= 120 5
imp 375 376
all 377
spec 46 145 170
spec 378 0 379
spec 373 5 380
+ 17 6
= 382 1
+ 120 5
= 384 1
+ 17 0
= 1 386
add0 5
law 388
refl 367
law 390
subst 387 367 5 389 391
subst 385 5 367 392 170
+ 54 13
= 1 384
+ 54 5
+ 396 1
+ 54 17
+ 398 5
= 399 1
+ 54 8
+ 54 18
= 402 152
= 25 42
spec 15 5 170
spec 404 1 405
refl 401
law 407
subst 403 8 13 406 408
+ 398 1
+ 54 25
= 410 411
= 397 401
all 413
spec 23 54 170
spec 414 5 415
spec 412 1 416
subst 400 401 394 409 417
= 384 13
= 120 1
+ 5 54
spec 404 54 405
+ 17 54
= 1 423
= 423 1
s 367
s 386
= 427 145
refl 426
law 429
subst 428 367 5 389 430
addS 5 0
law 432
subst 425 426 6 431 433
refl 421
law 435
subst 424 421 6 434 436
subst 420 421 396 422 437
refl 7
law 439
subst 419 6 396 438 440
subst 385 397 394 418 441
subst 395 7 394 442 440
+ 5 152
+ 17 396
= 445 1
+ 17 152
= 447 411
+ 105 8
+ 5 106
= 449 450
all 451
spec 34 5 170
spec 452 54 453
spec 448 1 454
subst 446 401 394 409 455
= 382 25
= 6 1
+ 1 54
spec 15 1 170
spec 14 54 460
= 1 421
= 421 1
s 370
= 426 145
add0 1
law 466
refl 464
law 468
subst 465 370 1 467 469
addS 1 0
law 471
subst 463 464 145 470 472
refl 459
law 474
subst 462 459 145 473 475
subst 458 459 152 461 476
refl 366
law 478
subst 457 145 152 477 479
subst 383 444 394 456 480
subst 383 394 7 443 481
subst 383 7 367 393 482
mp 368 381 483
mp 280 365 484
mp 92 170 485
intro 486
gen 487
mp 131 170 488
intro 489
dne 490
intro 491
gen 492
mp 134 363 493
intro 494
= 325 120
imp 496 92
all 497
imp 498 92
spec 497 1 170
+ 171 5
= 501 145
+ 105 5
= 1 503
refl 25
law 505
subst 504 25 5 170 506
subst 208 5 25 507 210
= 501 1
+ 54 42
s 25
s 503
= 1 512
= 512 1
+ 42 54
+ 5 105
+ 516 54
= 517 1
+ 1 398
= 444 401
spec 34 1 170
spec 33 54 521
spec 520 17 522
+ 1 423
+ 105 54
+ 5 525
= 526 8
+ 1 105
= 106 528
spec 15 17 170
spec 529 54 530
refl 524
law 532
subst 527 423 398 531 533
+ 516 1
= 535 450
spec 23 1 170
spec 22 17 537
spec 536 54 538
subst 518 524 519 534 539
subst 518 519 510 523 540
s 42
= 1 517
+ 42 0
s 544
+ 516 0
s 546
= 547 145
add0 42
law 549
refl 545
law 551
subst 548 544 42 550 552
addS 42 0
law 554
subst 518 545 542 553 555
refl 515
law 557
subst 543 515 542 556 558
= 512 145
spec 529 1 530
refl 511
law 562
subst 560 25 42 561 563
subst 514 542 515 559 564
subst 514 515 510 541 565
subst 513 511 510 566 563
+ 54 105
+ 568 5
= 569 1
+ 54 503
= 571 152
refl 411
law 573
subst 572 25 42 561 574
+ 568 1
+ 54 106
= 576 577
spec 414 17 415
spec 578 1 579
subst 570 411 510 575 580
= 501 13
= 171 1
= 1 525
= 525 1
+ 105 0
s 586
= 587 145
add0 17
law 589
refl 427
law 591
subst 588 386 17 590 592
addS 17 0
law 594
subst 585 427 120 593 595
refl 423
law 597
subst 584 423 120 596 598
subst 583 423 398 531 599
refl 121
law 601
subst 582 120 398 600 602
subst 509 410 510 581 603
subst 509 510 511 567 604
subst 502 25 5 508 605
mp 122 500 606
intro 607
mp 499 170 608
intro 609
gen 610
mp 100 170 611
intro 612
dne 613
intro 614
gen 615
gen 616
mp 128 495 617
intro 618
+ 195 1
= 620 17
imp 621 92
all 622
imp 623 92
v n5
+ 625 1
= 626 105
imp 627 92
all 628
imp 629 92
+ 195 8
= 631 17
spec 628 8 170
+ 625 18
= 634 1
= 1 105
+ 195 5
= 1 637
refl 106
law 639
subst 638 106 17 170 640
refl 17
law 642
subst 636 17 106 641 643
= 634 13
= 1 195
+ 625 17
= 1 647
refl 637
law 649
subst 648 637 105 170 650
refl 105
law 652
subst 646 105 637 651 653
+ 5 195
+ 1 655
+ 637 1
+ 647 5
= 1 658
= 658 1
+ 655 1
+ 17 625
+ 662 5
= 663 1
+ 1 195
+ 5 665
spec 452 1 453
spec 32 195 667
+ 5 620
+ 625 5
+ 17 670
= 671 25
+ 1 625
= 626 673
spec 15 195 170
spec 674 1 675
refl 669
law 677
subst 672 620 665 676 678
+ 662 1
+ 17 626
= 680 681
+ 503 1
= 683 449
all 684
spec 23 5 170
spec 685 195 686
spec 682 1 687
subst 664 669 666 679 688
subst 664 666 656 668 689
= 658 13
spec 674 5 675
refl 657
law 693
subst 691 637 655 692 694
subst 660 661 656 690 695
subst 659 657 656 696 694
+ 195 13
+ 5 17
+ 625 699
= 700 1
+ 1 637
+ 5 647
= 703 8
refl 702
law 705
subst 704 637 655 692 706
+ 625 8
+ 5 626
= 708 709
v n6
+ 711 8
+ 711 1
+ 5 713
= 712 714
all 715
spec 34 195 170
spec 716 1 717
spec 710 5 718
subst 701 702 656 707 719
= 634 626
refl 631
law 722
subst 721 8 13 406 723
subst 635 698 656 720 724
subst 635 656 657 697 725
subst 645 637 105 654 726
subst 635 106 17 644 727
mp 632 633 728
intro 729
mp 630 170 730
intro 731
gen 732
mp 109 170 733
intro 734
dne 735
mp 624 170 736
intro 737
gen 738
mp 109 170 739
intro 740
dne 741
intro 742
intro 743
gen 744
gen 745
gen 746
mp 119 619 747
intro 748
= 367 1
spec 99 0 170
= 386 1
subst 752 5 1 170 389
mp 750 751 753
intro 754
intro 755
gen 756
gen 757
mp 104 749 758
intro 759
spec 93 1 170
spec 3 1 170
mp 3 761 762
intro 763
gen 764
mp 96 760 765
intro 766
* 72 145
* 5 145
* 17 769
= 768 770
imp 87 771
all 772
* 62 0
* 5 48
= 774 775
ind 87
* 72 0
= 778 1
* 5 0
* 17 0
= 781 73
= 1 780
mul0 1
law 784
refl 48
law 786
subst 783 48 0 785 787
refl 780
law 789
subst 782 0 48 788 790
= 1 781
mul0 5
law 793
subst 792 780 0 794 790
subst 234 780 775 791 795
mul0 62
law 797
subst 779 0 775 796 798
mp 776 777 799
* 105 17
* 801 6
= 802 1
+ 85 72
* 801 5
+ 805 801
= 806 1
+ 86 72
* 105 72
+ 809 801
= 810 1
+ 62 5
* 17 812
+ 72 17
* 105 814
* 105 1
= 815 816
* 17 6
= 1 818
mulS 5 1
law 820
refl 769
law 822
subst 819 769 812 821 823
refl 813
law 825
subst 817 812 769 824 826
= 1 815
+ 72 1
* 105 829
+ 809 816
= 830 831
* 195 8
* 195 5
* 195 1
+ 834 835
= 833 836
all 837
spec 77 17 170
spec 838 62 839
spec 832 5 840
subst 828 813 808 841 826
subst 811 813 770 827 842
+ 1 801
= 806 844
refl 804
law 846
subst 845 85 86 170 847
subst 807 808 770 843 848
mulS 72 1
law 850
subst 803 804 770 849 851
intro 852
gen 853
mp 773 800 854
gen 855
gen 856
mp 90 767 857
intro 858
+ 105 17
* 860 5
= 861 1
* 1 18
* 5 860
= 864 1
* 1 17
+ 866 67
* 5 105
* 5 17
+ 868 869
= 870 1
+ 73 67
* 105 5
+ 873 869
+ 873 1
= 874 875
spec 69 1 170
spec 68 5 877
refl 872
law 879
subst 876 67 62 878 880
+ 1 869
= 870 882
spec 68 17 877
refl 867
law 885
subst 883 866 73 884 886
subst 871 872 80 881 887
* 5 106
+ 868 62
= 889 890
spec 77 1 170
spec 76 17 892
spec 891 5 893
subst 865 867 80 888 894
* 860 1
* 1 860
= 896 897
spec 69 18 170
spec 898 1 899
subst 862 863 80 895 900
gen 901
gen 902
gen 903
mp 84 859 904
intro 905
* 17 366
* 17 145
+ 72 908
= 907 909
imp 75 910
all 911
* 5 370
+ 62 780
= 913 914
ind 75
* 17 367
= 917 1
= 72 1
+ 62 0
+ 72 0
= 921 829
refl 920
law 923
subst 922 0 780 795 924
= 1 921
add0 62
law 927
subst 926 920 62 928 924
subst 919 920 914 925 929
= 917 73
refl 913
law 932
subst 931 370 1 467 933
subst 918 62 914 930 934
mp 915 916 935
* 105 382
= 937 1
* 17 9
s 18
* 105 940
= 941 1
+ 71 17
* 105 18
+ 944 105
= 945 1
+ 74 17
+ 801 873
+ 948 105
= 949 1
+ 73 17
+ 72 951
+ 873 105
+ 801 953
+ 801 1
= 954 955
* 105 6
= 1 957
mulS 17 1
law 959
refl 908
law 961
subst 958 908 951 960 962
refl 952
law 964
subst 956 951 908 963 965
+ 948 1
+ 801 875
= 967 968
* 195 105
+ 970 5
+ 971 1
+ 970 8
= 972 973
all 974
spec 23 72 170
spec 975 73 976
spec 969 17 977
subst 950 952 909 966 978
= 945 528
refl 943
law 981
subst 980 71 74 170 982
subst 946 947 909 979 983
mulS 17 8
law 985
subst 942 943 909 984 986
= 937 816
addS 5 1
law 989
refl 907
law 991
subst 988 366 9 990 992
subst 938 939 909 987 993
intro 994
gen 995
mp 912 936 996
gen 997
gen 998
mp 78 906 999
intro 1000
* 145 5
= 769 1002
imp 68 1003
all 1004
= 48 51
ind 68
= 780 1
* 0 5
= 1 1009
spec 52 1 170
refl 51
law 1012
subst 1010 51 0 1011 1013
subst 1008 0 51 1014 785
mp 1006 1007 1015
= 818 1
= 814 1
+ 67 5
* 6 17
= 1 1020
spec 65 1 170
spec 64 5 1022
refl 1002
law 1024
subst 1021 1002 1019 1023 1025
= 814 42
refl 812
law 1028
subst 1027 62 67 170 1029
subst 1018 1019 1002 1026 1030
subst 1017 812 1002 1031 821
intro 1032
gen 1033
mp 1005 1016 1034
gen 1035
mp 70 1001 1036
intro 1037
* 6 145
+ 769 145
= 1039 1040
imp 64 1041
all 1042
* 145 0
+ 48 0
= 1044 1045
ind 64
* 6 0
= 1048 1
+ 780 0
= 1 1050
add0 48
law 1052
refl 1045
law 1054
subst 1051 1045 48 1053 1055
subst 234 48 1045 1056 788
mul0 145
law 1058
subst 1049 0 1045 1057 1059
mp 1046 1047 1060
* 120 6
= 1062 1
+ 61 6
* 120 5
+ 1065 120
= 1066 1
+ 63 6
+ 72 5
+ 1069 120
= 1070 1
+ 63 5
s 1072
+ 1069 17
s 1074
= 1075 1
+ 812 1
s 1077
+ 814 5
s 1079
= 1080 1
+ 812 145
+ 814 6
= 1083 369
refl 1082
law 1085
subst 1084 812 769 824 1086
= 1 1083
addS 812 1
law 1089
subst 1088 1082 1078 1090 1086
subst 1081 1082 1040 1087 1091
= 1075 145
+ 1069 1
+ 829 5
= 1094 1095
+ 801 5
+ 1097 1
+ 955 5
= 1098 1099
all 1100
spec 29 62 170
spec 1101 1 1102
spec 1096 5 1103
refl 1073
law 1105
subst 1093 1072 1077 1104 1106
subst 1076 1078 1040 1092 1107
addS 63 5
law 1109
subst 1071 1073 1040 1108 1110
= 1066 374
refl 1064
law 1113
subst 1112 61 63 170 1114
subst 1067 1068 1040 1111 1115
mulS 6 1
law 1117
subst 1063 1064 1040 1116 1118
intro 1119
gen 1120
mp 1043 1061 1121
gen 1122
mp 66 1038 1123
intro 1124
* 54 145
= 1126 145
imp 59 1127
all 1128
* 54 0
= 1130 0
ind 59
mul0 54
law 1133
mp 1131 1132 1134
* 54 6
= 1136 1
+ 58 54
* 54 5
+ 1139 54
= 1140 1
+ 58 0
s 1142
+ 1139 0
s 1144
= 1145 1
s 58
s 1139
= 1148 145
refl 1147
law 1150
subst 1149 58 1 170 1151
= 1145 145
add0 58
law 1154
refl 1143
law 1156
subst 1153 1142 58 1155 1157
subst 1146 1147 145 1152 1158
addS 58 0
law 1160
subst 1141 1143 145 1159 1161
mulS 54 1
law 1163
subst 1137 1138 145 1162 1164
intro 1165
gen 1166
mp 1129 1135 1167
mp 60 1125 1168
intro 1169
* 5 54
= 1171 1
+ 48 1
+ 780 5
= 1174 1
= 1174 13
refl 1173
law 1177
subst 1176 48 0 785 1178
subst 1175 2 1 762 1179
mulS 1 0
law 1181
subst 1172 1173 1 1180 1182
gen 1183
mp 57 1170 1184
intro 1185
* 0 145
= 1187 0
imp 52 1188
all 1189
* 0 0
= 1191 0
ind 52
mul0 0
law 1194
mp 1192 1193 1195
* 0 6
= 1197 1
+ 51 0
+ 1009 0
= 1200 1
add0 51
law 1202
subst 1201 51 0 170 1203
mulS 0 1
law 1205
subst 1198 1199 0 1204 1206
intro 1207
gen 1208
mp 1190 1196 1209
mp 53 1186 1210
intro 1211
gen 785
mp 50 1212 1213
intro 1214
= 106 25
= 105 17
imp 1216 1217
= 620 8
= 195 5
imp 1219 1220
all 1221
spec 40 17 170
spec 1222 5 1223
spec 1218 1 1224
= 503 1
= 516 1
spec 14 5 460
subst 1227 13 8 1228 170
subst 1226 42 8 1229 561
mp 36 1225 1230
intro 1231
gen 1232
gen 1233
gen 1234
mp 47 1215 1235
intro 1236
+ 17 145
= 1238 366
imp 1239 37
imp 38 1240
all 1241
= 367 370
imp 1243 97
ind 38
= 17 1
subst 752 370 1 467 170
subst 1246 367 1 1247 392
intro 1248
mp 1244 1245 1249
= 511 9
inj 25 8
law 1252
+ 105 6
= 1254 1
subst 1255 366 9 990 170
= 1 1254
addS 17 1
law 1258
refl 1238
law 1260
subst 1257 1238 511 1259 1261
subst 514 1238 9 1256 1262
mp 1251 1253 1263
mp 36 170 1264
intro 1265
intro 1266
gen 1267
mp 1242 1250 1268
gen 1269
gen 1270
mp 41 1237 1271
intro 1272
+ 105 18
= 1274 1
+ 860 5
= 1276 1
+ 699 1
+ 17 105
+ 1279 1
+ 17 106
= 1280 1281
spec 685 17 686
spec 1282 1 1283
= 1276 13
spec 529 5 530
refl 19
law 1287
subst 1285 18 699 1286 1288
subst 1277 1278 31 1284 1289
= 1 1276
+ 860 1
+ 105 25
= 1292 1293
= 657 631
all 1295
spec 23 17 170
spec 1296 5 1297
spec 1294 1 1298
subst 1291 19 20 1299 1288
subst 1275 19 31 1290 1300
gen 1301
gen 1302
gen 1303
mp 35 1273 1304
intro 1305
+ 17 13
+ 503 17
= 1 1308
spec 1296 1 1297
spec 684 5 1310
refl 26
law 1312
subst 1309 26 1307 1311 1313
= 1274 106
refl 20
law 1316
subst 1315 8 13 406 1317
subst 1275 1307 26 1314 1318
subst 1277 20 26 1319 1299
gen 1320
gen 1321
gen 1322
mp 30 1306 1323
intro 1324
+ 18 145
+ 17 366
= 1326 1327
imp 21 1328
all 1329
+ 8 0
+ 5 370
= 1331 1332
ind 21
+ 18 0
= 1335 1
= 18 25
= 1 367
refl 370
law 1339
subst 1338 370 1 467 1340
refl 8
law 1342
subst 1337 1 370 1341 1343
add0 8
law 1345
subst 1336 8 1332 1344 1346
mp 1333 1334 1347
+ 860 6
= 1349 1
s 19
s 1276
= 1352 1
s 20
s 1274
= 1355 1
+ 17 9
+ 105 940
= 1358 106
= 1 382
subst 1360 366 9 990 479
refl 1357
law 1362
subst 1359 9 366 1361 1363
= 1 1358
addS 17 8
law 1366
subst 1365 1357 1354 1367 1363
subst 1356 1357 1327 1364 1368
= 1352 145
refl 1351
law 1371
subst 1370 19 20 170 1372
subst 1353 1354 1327 1369 1373
addS 18 1
law 1375
subst 1350 1351 1327 1374 1376
intro 1377
gen 1378
mp 1330 1348 1379
gen 1380
gen 1381
mp 24 1325 1382
intro 1383
+ 145 5
= 366 1385
imp 14 1386
all 1387
= 370 2
ind 14
+ 0 5
= 1 1391
refl 2
law 1393
subst 1392 2 1 762 1394
subst 750 1 2 1395 467
mp 1389 1390 1396
= 940 1
s 13
+ 6 17
= 1 1400
spec 11 1 170
spec 10 5 1402
refl 1385
law 1404
subst 1401 1385 1399 1403 1405
= 940 145
refl 9
law 1408
subst 1407 8 13 170 1409
subst 1398 1399 1385 1406 1410
subst 383 9 1385 1411 990
intro 1412
gen 1413
mp 1388 1397 1414
gen 1415
mp 16 1384 1416
intro 1417
+ 6 145
s 366
= 1419 1420
imp 10 1421
all 1422
+ 145 0
= 1424 464
ind 10
+ 6 0
= 1427 1
subst 282 1 370 1341 307
add0 145
law 1430
subst 1428 145 464 1429 1431
mp 1425 1426 1432
+ 120 6
= 1434 1
s 7
s 384
= 1437 1
s 9
s 940
= 1440 145
refl 1439
law 1442
subst 1441 9 366 1361 1443
= 1437 145
refl 1436
law 1446
subst 1445 7 9 170 1447
subst 1438 1439 1420 1444 1448
addS 6 1
law 1450
subst 1435 1436 1420 1449 1451
intro 1452
gen 1453
mp 1423 1433 1454
gen 1455
mp 12 1418 1456
intro 1457
+ 0 145
= 1459 145
imp 3 1460
all 1461
+ 0 0
= 1463 0
ind 3
add0 0
law 1466
mp 1464 1465 1467
+ 0 6
= 1469 1
s 2
s 1391
= 1472 145
refl 1471
law 1474
subst 1473 2 1 170 1475
addS 0 1
law 1477
subst 1470 1471 145 1476 1478
intro 1479
gen 1480
mp 1462 1468 1481
mp 4 1458 1482"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) * (Nat.succ n2)) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) * n2) = (Nat.succ n1)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) * n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) * (Nat.succ n2)) = (Nat.succ n1)) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) * (Nat.succ n2)) = (Nat.succ n1))) → (∃ n2 : Nat, (((Nat.succ n0) * n2) = (Nat.succ n1)))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) * n2) = (Nat.succ n1))) → (∃ n2 : Nat, (((Nat.succ n0) * (Nat.succ n2)) = (Nat.succ n1))))))) :=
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
