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
z
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
s 2
= 11 5
imp 10 12
imp 12 10
imp 14 7
imp 13 15
imp 16 7
all 17"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 1 0
imp 132 89
s 1
= 5 134
imp 135 89
all 136
imp 137 89
imp 133 138
all 139
imp 94 89
= 118 5
imp 142 89
all 143
imp 144 89
imp 141 145
imp 98 146
all 147
all 148
= 8 17
imp 150 89
all 151
imp 152 89
imp 153 94
imp 98 154
all 155
all 156
+ 51 1
= 158 6
imp 159 89
all 160
imp 161 89
all 162
= 134 51
= 7 51
imp 165 89
all 166
imp 167 89
imp 164 168
imp 168 164
hyp
= 8 117
imp 172 89
all 173
imp 174 89
= 6 1
imp 175 176
imp 145 177
spec 156 134 171
spec 178 51 179
mp 168 180 171
spec 162 1 171
mp 162 181 182
intro 183
mp 170 171 184
imp 176 145
spec 100 134 171
spec 186 51 187
mp 164 188 171
intro 189
mp 169 185 190
intro 191
gen 192
intro 193
imp 92 162
spec 124 0 171
spec 195 1 196
spec 92 1 171
mp 92 197 198
gen 199
mp 163 194 200
intro 201
= 118 17
imp 203 89
all 204
imp 205 89
spec 130 5 171
s 102
+ 208 1
= 209 17
imp 210 89
all 211
imp 212 89
= 209 5
imp 214 89
all 215
imp 216 89
imp 98 217
imp 213 218
v n4
s 220
+ 221 1
= 222 17
imp 223 89
all 224
imp 225 89
= 222 5
imp 227 89
all 228
imp 229 89
imp 98 230
imp 226 231
all 232
spec 115 6 171
spec 233 1 234
spec 219 5 235
= 17 1
imp 237 89
imp 238 217
imp 111 239
spec 148 5 171
spec 240 1 241
mp 98 242 171
mp 141 243 171
mp 145 236 244
mp 153 245 171
mp 206 207 246
intro 247
dne 248
intro 249
intro 250
gen 251
gen 252
mp 157 202 253
intro 254
spec 139 1 171
mp 133 256 171
= 222 102
imp 258 89
all 259
imp 260 89
spec 259 1 171
+ 221 5
= 263 1
+ 102 5
= 1 102
+ 220 17
= 1 267
refl 265
law 269
subst 268 265 17 171 270
refl 17
law 272
subst 266 17 265 271 273
+ 220 1
= 263 275
= 1 17
refl 5
law 278
subst 277 5 134 171 279
+ 1 102
+ 51 281
+ 102 134
+ 220 6
= 1 284
= 284 1
+ 102 158
+ 51 5
+ 220 288
= 289 1
+ 51 103
+ 220 5
+ 51 292
= 293 158
+ 1 220
= 275 295
spec 15 102 171
spec 296 1 297
refl 291
law 299
subst 294 103 281 298 300
+ 220 158
+ 51 275
= 302 303
v n5
+ 305 8
+ 305 1
+ 5 307
= 306 308
all 309
spec 34 102 171
spec 310 51 311
spec 304 1 312
subst 290 291 282 301 313
= 284 275
+ 1 51
spec 15 1 171
spec 14 51 317
+ 5 51
= 1 319
= 319 1
+ 1 0
s 322
+ 5 0
s 324
= 325 134
add0 1
law 327
refl 323
law 329
subst 326 322 1 328 330
addS 1 0
law 332
subst 321 323 134 331 333
refl 316
law 335
subst 320 316 134 334 336
subst 176 316 158 318 337
refl 283
law 339
subst 315 134 158 338 340
subst 286 287 282 314 341
subst 285 283 282 342 340
+ 51 102
+ 344 1
+ 51 220
+ 346 5
= 347 1
+ 346 1
= 349 303
+ 288 1
+ 51 8
= 351 352
all 353
spec 23 51 171
spec 354 102 355
spec 350 1 356
subst 348 291 282 301 357
= 263 13
= 221 1
+ 102 51
spec 296 51 297
+ 220 51
= 1 363
= 363 1
+ 102 0
s 366
+ 220 0
s 368
= 369 134
add0 102
law 371
refl 367
law 373
subst 370 366 102 372 374
addS 102 0
law 376
subst 365 367 208 375 377
refl 361
law 379
subst 364 361 208 378 380
subst 360 361 344 362 381
refl 209
law 383
subst 359 208 344 382 384
subst 264 345 282 358 385
subst 264 282 283 343 386
subst 276 134 5 280 387
subst 264 265 17 274 388
mp 210 262 389
intro 390
mp 261 171 391
intro 392
gen 393
mp 137 257 394
intro 395
dne 396
mp 213 171 397
intro 398
= 102 1
= 102 103
= 1 5
refl 1
law 403
subst 402 1 0 171 404
= 1 366
+ 17 0
add0 17
law 408
refl 407
law 410
subst 406 407 17 409 411
subst 401 0 1 405 412
subst 400 25 5 171 413
mp 37 171 414
intro 415
dne 416
mp 213 171 417
intro 418
mp 133 399 419
intro 420
dne 421
mp 213 171 422
intro 423
gen 424
mp 97 171 425
intro 426
dne 427
intro 428
intro 429
gen 430
gen 431
mp 149 255 432
intro 433
= 134 0
imp 435 89
= 6 134
imp 437 89
all 438
imp 439 89
imp 436 440
imp 139 441
all 442
= 0 0
imp 444 89
= 0 134
imp 446 89
all 447
imp 448 89
imp 445 449
ind 139
refl 0
law 452
mp 444 171 453
intro 454
dne 455
intro 456
mp 450 451 457
= 134 134
spec 438 1 171
refl 134
law 461
mp 459 460 462
intro 463
intro 464
intro 465
gen 466
mp 443 458 467
mp 140 434 468
intro 469
nz 1
law 471
+ 5 134
= 473 324
+ 1 6
= 475 322
= 6 0
imp 476 477
+ 1 117
= 479 13
= 117 5
imp 480 481
all 482
spec 46 134 171
spec 483 0 484
spec 478 5 485
+ 17 6
= 487 1
+ 117 5
= 489 1
= 1 407
add0 5
law 492
refl 324
law 494
subst 491 324 5 493 495
subst 490 5 324 496 171
+ 51 13
= 1 489
+ 51 17
+ 500 5
= 501 1
+ 51 18
= 503 158
= 25 42
spec 15 5 171
spec 505 1 506
refl 352
law 508
subst 504 8 13 507 509
+ 500 1
+ 51 25
= 511 512
spec 354 5 355
spec 513 1 514
subst 502 352 498 510 515
= 489 13
= 117 1
spec 505 51 506
+ 17 51
= 1 520
= 520 1
s 407
= 523 134
refl 325
law 525
subst 524 324 5 493 526
addS 5 0
law 528
subst 522 325 6 527 529
refl 319
law 531
subst 521 319 6 530 532
subst 518 319 288 519 533
refl 7
law 535
subst 517 6 288 534 536
subst 490 351 498 516 537
subst 499 7 498 538 536
+ 5 158
+ 17 288
= 541 1
+ 17 158
= 543 512
+ 102 8
+ 5 103
= 545 546
all 547
spec 34 5 171
spec 548 51 549
spec 544 1 550
subst 542 352 498 510 551
= 487 25
refl 473
law 554
subst 553 134 158 338 555
subst 488 540 498 552 556
subst 488 498 7 539 557
subst 488 7 324 497 558
mp 474 486 559
mp 435 472 560
mp 89 171 561
intro 562
gen 563
mp 128 171 564
intro 565
dne 566
intro 567
gen 568
mp 131 470 569
intro 570
= 209 117
imp 572 89
all 573
imp 574 89
spec 573 1 171
+ 208 5
= 577 134
= 1 265
refl 25
law 580
subst 579 25 5 171 581
subst 277 5 25 582 279
= 577 1
+ 51 42
s 25
s 265
= 1 587
= 587 1
+ 42 51
+ 5 102
+ 591 51
= 592 1
+ 1 500
= 540 352
spec 34 1 171
spec 33 51 596
spec 595 17 597
+ 1 520
+ 5 361
= 600 8
= 103 281
spec 15 17 171
spec 602 51 603
refl 599
law 605
subst 601 520 500 604 606
+ 591 1
= 608 546
spec 23 1 171
spec 22 17 610
spec 609 51 611
subst 593 599 594 607 612
subst 593 594 585 598 613
s 42
= 1 592
+ 42 0
s 617
+ 591 0
s 619
= 620 134
add0 42
law 622
refl 618
law 624
subst 621 617 42 623 625
addS 42 0
law 627
subst 593 618 615 626 628
refl 590
law 630
subst 616 590 615 629 631
= 587 134
spec 602 1 603
refl 586
law 635
subst 633 25 42 634 636
subst 589 615 590 632 637
subst 589 590 585 614 638
subst 588 586 585 639 636
+ 344 5
= 641 1
+ 51 265
= 643 158
refl 512
law 645
subst 644 25 42 634 646
= 345 291
spec 354 17 355
spec 648 1 649
subst 642 512 585 647 650
= 577 13
= 208 1
= 1 361
= 361 1
= 367 134
refl 523
law 657
subst 656 407 17 409 658
addS 17 0
law 660
subst 655 523 117 659 661
refl 520
law 663
subst 654 520 117 662 664
subst 653 520 500 604 665
refl 118
law 667
subst 652 117 500 666 668
subst 584 511 585 651 669
subst 584 585 586 640 670
subst 578 25 5 583 671
mp 119 576 672
intro 673
mp 575 171 674
intro 675
gen 676
mp 97 171 677
intro 678
dne 679
intro 680
gen 681
gen 682
mp 125 571 683
intro 684
= 275 17
imp 686 89
all 687
imp 688 89
= 307 102
imp 690 89
all 691
imp 692 89
+ 220 8
= 694 17
spec 691 8 171
+ 305 18
= 697 1
= 1 292
refl 103
law 700
subst 699 103 17 171 701
subst 266 17 103 702 273
= 697 13
= 1 220
+ 305 17
= 1 706
refl 292
law 708
subst 707 292 102 171 709
refl 102
law 711
subst 705 102 292 710 712
+ 5 220
+ 1 714
+ 292 1
+ 706 5
= 1 717
= 717 1
+ 714 1
+ 17 305
+ 721 5
= 722 1
+ 5 295
spec 548 1 549
spec 32 220 725
+ 5 275
+ 305 5
+ 17 728
= 729 25
+ 1 305
= 307 731
spec 15 220 171
spec 732 1 733
refl 727
law 735
subst 730 275 295 734 736
+ 721 1
+ 17 307
= 738 739
+ 265 1
= 741 545
all 742
spec 23 5 171
spec 743 220 744
spec 740 1 745
subst 723 727 724 737 746
subst 723 724 715 726 747
= 717 13
spec 732 5 733
refl 716
law 751
subst 749 292 714 750 752
subst 719 720 715 748 753
subst 718 716 715 754 752
+ 220 13
+ 5 17
+ 305 757
= 758 1
+ 1 292
+ 5 706
= 761 8
refl 760
law 763
subst 762 292 714 750 764
v n6
+ 766 8
+ 766 1
+ 5 768
= 767 769
all 770
spec 34 220 171
spec 771 1 772
spec 309 5 773
subst 759 760 715 765 774
= 697 307
refl 694
law 777
subst 776 8 13 507 778
subst 698 756 715 775 779
subst 698 715 716 755 780
subst 704 292 102 713 781
subst 698 103 17 703 782
mp 695 696 783
intro 784
mp 693 171 785
intro 786
gen 787
mp 106 171 788
intro 789
dne 790
mp 689 171 791
intro 792
gen 793
mp 106 171 794
intro 795
dne 796
intro 797
intro 798
gen 799
gen 800
gen 801
mp 116 685 802
intro 803
= 324 1
spec 96 0 171
= 407 1
subst 807 5 1 171 493
mp 805 806 808
intro 809
intro 810
gen 811
gen 812
mp 101 804 813
intro 814
spec 90 1 171
spec 3 1 171
mp 3 816 817
intro 818
gen 819
mp 93 815 820
intro 821
* 69 134
* 5 134
* 17 824
= 823 825
imp 84 826
all 827
* 59 0
* 1 0
* 5 830
= 829 831
ind 84
* 69 0
= 834 1
= 0 1
* 5 0
* 17 0
= 838 70
= 1 837
mul0 1
law 841
refl 830
law 843
subst 840 830 0 842 844
refl 837
law 846
subst 839 0 830 845 847
= 1 838
mul0 5
law 850
subst 849 837 0 851 847
subst 836 837 831 848 852
mul0 59
law 854
subst 835 0 831 853 855
mp 832 833 856
* 102 17
* 858 6
= 859 1
+ 82 69
* 858 5
+ 862 858
= 863 1
+ 83 69
* 102 69
+ 866 858
= 867 1
+ 59 5
* 17 869
+ 69 17
* 102 871
* 102 1
= 872 873
* 17 6
= 1 875
mulS 5 1
law 877
refl 824
law 879
subst 876 824 869 878 880
refl 870
law 882
subst 874 869 824 881 883
= 1 872
+ 69 1
* 102 886
+ 866 873
= 887 888
* 220 8
* 220 5
* 220 1
+ 891 892
= 890 893
all 894
spec 74 17 171
spec 895 59 896
spec 889 5 897
subst 885 870 865 898 883
subst 868 870 825 884 899
+ 1 858
= 863 901
refl 861
law 903
subst 902 82 83 171 904
subst 864 865 825 900 905
mulS 69 1
law 907
subst 860 861 825 906 908
intro 909
gen 910
mp 828 857 911
gen 912
gen 913
mp 87 822 914
intro 915
+ 102 17
* 917 5
= 918 1
* 1 18
* 5 917
= 921 1
* 1 17
+ 923 64
* 5 102
* 5 17
+ 925 926
= 927 1
+ 70 64
* 102 5
+ 930 926
+ 930 1
= 931 932
spec 66 1 171
spec 65 5 934
refl 929
law 936
subst 933 64 59 935 937
+ 1 926
= 927 939
spec 65 17 934
refl 924
law 942
subst 940 923 70 941 943
subst 928 929 77 938 944
* 5 103
+ 925 59
= 946 947
spec 74 1 171
spec 73 17 949
spec 948 5 950
subst 922 924 77 945 951
* 917 1
* 1 917
= 953 954
spec 66 18 171
spec 955 1 956
subst 919 920 77 952 957
gen 958
gen 959
gen 960
mp 81 916 961
intro 962
* 17 473
* 17 134
+ 69 965
= 964 966
imp 72 967
all 968
* 5 322
+ 59 837
= 970 971
ind 72
* 17 324
= 974 1
= 69 1
+ 59 0
+ 69 0
= 978 886
refl 977
law 980
subst 979 0 837 852 981
= 1 978
add0 59
law 984
subst 983 977 59 985 981
subst 976 977 971 982 986
= 974 70
refl 970
law 989
subst 988 322 1 328 990
subst 975 59 971 987 991
mp 972 973 992
* 102 487
= 994 1
* 17 9
s 18
* 102 997
= 998 1
+ 68 17
* 102 18
+ 1001 102
= 1002 1
+ 71 17
+ 858 930
+ 1005 102
= 1006 1
+ 70 17
+ 69 1008
+ 930 102
+ 858 1010
+ 858 1
= 1011 1012
* 102 6
= 1 1014
mulS 17 1
law 1016
refl 965
law 1018
subst 1015 965 1008 1017 1019
refl 1009
law 1021
subst 1013 1008 965 1020 1022
+ 1005 1
+ 858 932
= 1024 1025
* 220 102
+ 1027 5
+ 1028 1
+ 1027 8
= 1029 1030
all 1031
spec 23 69 171
spec 1032 70 1033
spec 1026 17 1034
subst 1007 1009 966 1023 1035
= 1002 281
refl 1000
law 1038
subst 1037 68 71 171 1039
subst 1003 1004 966 1036 1040
mulS 17 8
law 1042
subst 999 1000 966 1041 1043
= 994 873
addS 5 1
law 1046
refl 964
law 1048
subst 1045 473 9 1047 1049
subst 995 996 966 1044 1050
intro 1051
gen 1052
mp 969 993 1053
gen 1054
gen 1055
mp 75 963 1056
intro 1057
* 134 5
= 824 1059
imp 65 1060
all 1061
= 830 48
ind 65
= 837 1
* 0 5
= 1 1066
spec 49 1 171
refl 48
law 1069
subst 1067 48 0 1068 1070
subst 1065 0 48 1071 842
mp 1063 1064 1072
= 875 1
= 871 1
+ 64 5
* 6 17
= 1 1077
spec 62 1 171
spec 61 5 1079
refl 1059
law 1081
subst 1078 1059 1076 1080 1082
= 871 42
refl 869
law 1085
subst 1084 59 64 171 1086
subst 1075 1076 1059 1083 1087
subst 1074 869 1059 1088 878
intro 1089
gen 1090
mp 1062 1073 1091
gen 1092
mp 67 1058 1093
intro 1094
* 6 134
+ 824 134
= 1096 1097
imp 61 1098
all 1099
* 134 0
+ 830 0
= 1101 1102
ind 61
* 6 0
= 1105 1
+ 837 0
= 1 1107
add0 830
law 1109
refl 1102
law 1111
subst 1108 1102 830 1110 1112
subst 836 830 1102 1113 845
mul0 134
law 1115
subst 1106 0 1102 1114 1116
mp 1103 1104 1117
* 117 6
= 1119 1
+ 58 6
* 117 5
+ 1122 117
= 1123 1
+ 60 6
+ 69 5
+ 1126 117
= 1127 1
+ 60 5
s 1129
+ 1126 17
s 1131
= 1132 1
+ 869 1
s 1134
+ 871 5
s 1136
= 1137 1
+ 869 134
+ 871 6
= 1140 475
refl 1139
law 1142
subst 1141 869 824 881 1143
= 1 1140
addS 869 1
law 1146
subst 1145 1139 1135 1147 1143
subst 1138 1139 1097 1144 1148
= 1132 134
+ 1126 1
+ 886 5
= 1151 1152
+ 858 5
+ 1154 1
+ 1012 5
= 1155 1156
all 1157
spec 29 59 171
spec 1158 1 1159
spec 1153 5 1160
refl 1130
law 1162
subst 1150 1129 1134 1161 1163
subst 1133 1135 1097 1149 1164
addS 60 5
law 1166
subst 1128 1130 1097 1165 1167
= 1123 479
refl 1121
law 1170
subst 1169 58 60 171 1171
subst 1124 1125 1097 1168 1172
mulS 6 1
law 1174
subst 1120 1121 1097 1173 1175
intro 1176
gen 1177
mp 1100 1118 1178
gen 1179
mp 63 1095 1180
intro 1181
* 51 134
= 1183 134
imp 56 1184
all 1185
* 51 0
= 1187 0
ind 56
mul0 51
law 1190
mp 1188 1189 1191
* 51 6
= 1193 1
+ 55 51
* 51 5
+ 1196 51
= 1197 1
+ 55 0
s 1199
+ 1196 0
s 1201
= 1202 1
s 55
s 1196
= 1205 134
refl 1204
law 1207
subst 1206 55 1 171 1208
= 1202 134
add0 55
law 1211
refl 1200
law 1213
subst 1210 1199 55 1212 1214
subst 1203 1204 134 1209 1215
addS 55 0
law 1217
subst 1198 1200 134 1216 1218
mulS 51 1
law 1220
subst 1194 1195 134 1219 1221
intro 1222
gen 1223
mp 1186 1192 1224
mp 57 1182 1225
intro 1226
* 5 51
= 1228 1
+ 830 1
+ 837 5
= 1231 1
= 1231 13
refl 1230
law 1234
subst 1233 830 0 842 1235
subst 1232 2 1 817 1236
mulS 1 0
law 1238
subst 1229 1230 1 1237 1239
gen 1240
mp 54 1227 1241
intro 1242
* 0 134
= 1244 0
imp 49 1245
all 1246
* 0 0
= 1248 0
ind 49
mul0 0
law 1251
mp 1249 1250 1252
* 0 6
= 1254 1
+ 48 0
+ 1066 0
= 1257 1
add0 48
law 1259
subst 1258 48 0 171 1260
mulS 0 1
law 1262
subst 1255 1256 0 1261 1263
intro 1264
gen 1265
mp 1247 1253 1266
mp 50 1243 1267
intro 1268
= 103 25
= 102 17
imp 1270 1271
= 275 8
= 220 5
imp 1273 1274
all 1275
spec 40 17 171
spec 1276 5 1277
spec 1272 1 1278
= 265 1
= 591 1
spec 14 5 317
subst 1281 13 8 1282 171
subst 1280 42 8 1283 634
mp 36 1279 1284
intro 1285
gen 1286
gen 1287
gen 1288
mp 47 1269 1289
intro 1290
+ 17 134
= 1292 473
imp 1293 37
imp 38 1294
all 1295
= 324 322
imp 1297 94
ind 38
subst 807 322 1 328 171
subst 237 324 1 1300 496
intro 1301
mp 1298 1299 1302
= 586 9
inj 25 8
law 1305
+ 102 6
= 1307 1
subst 1308 473 9 1047 171
= 1 1307
addS 17 1
law 1311
refl 1292
law 1313
subst 1310 1292 586 1312 1314
subst 589 1292 9 1309 1315
mp 1304 1306 1316
mp 36 171 1317
intro 1318
intro 1319
gen 1320
mp 1296 1303 1321
gen 1322
gen 1323
mp 41 1291 1324
intro 1325
+ 102 18
= 1327 1
+ 917 5
= 1329 1
+ 757 1
+ 17 102
+ 1332 1
+ 17 103
= 1333 1334
spec 743 17 744
spec 1335 1 1336
= 1329 13
spec 602 5 603
refl 19
law 1340
subst 1338 18 757 1339 1341
subst 1330 1331 31 1337 1342
= 1 1329
+ 917 1
+ 102 25
= 1345 1346
= 716 694
all 1348
spec 23 17 171
spec 1349 5 1350
spec 1347 1 1351
subst 1344 19 20 1352 1341
subst 1328 19 31 1343 1353
gen 1354
gen 1355
gen 1356
mp 35 1326 1357
intro 1358
+ 17 13
+ 265 17
= 1 1361
spec 1349 1 1350
spec 742 5 1363
refl 26
law 1365
subst 1362 26 1360 1364 1366
= 1327 103
refl 20
law 1369
subst 1368 8 13 507 1370
subst 1328 1360 26 1367 1371
subst 1330 20 26 1372 1352
gen 1373
gen 1374
gen 1375
mp 30 1359 1376
intro 1377
+ 18 134
+ 17 473
= 1379 1380
imp 21 1381
all 1382
+ 8 0
+ 5 322
= 1384 1385
ind 21
+ 18 0
= 1388 1
= 18 25
= 1 324
refl 322
law 1392
subst 1391 322 1 328 1393
refl 8
law 1395
subst 1390 1 322 1394 1396
add0 8
law 1398
subst 1389 8 1385 1397 1399
mp 1386 1387 1400
+ 917 6
= 1402 1
s 19
s 1329
= 1405 1
s 20
s 1327
= 1408 1
+ 17 9
+ 102 997
= 1411 103
= 1 487
subst 1413 473 9 1047 555
refl 1410
law 1415
subst 1412 9 473 1414 1416
= 1 1411
addS 17 8
law 1419
subst 1418 1410 1407 1420 1416
subst 1409 1410 1380 1417 1421
= 1405 134
refl 1404
law 1424
subst 1423 19 20 171 1425
subst 1406 1407 1380 1422 1426
addS 18 1
law 1428
subst 1403 1404 1380 1427 1429
intro 1430
gen 1431
mp 1383 1401 1432
gen 1433
gen 1434
mp 24 1378 1435
intro 1436
+ 134 5
= 473 1438
imp 14 1439
all 1440
= 322 2
ind 14
+ 0 5
= 1 1444
refl 2
law 1446
subst 1445 2 1 817 1447
subst 805 1 2 1448 328
mp 1442 1443 1449
= 997 1
s 13
+ 6 17
= 1 1453
spec 11 1 171
spec 10 5 1455
refl 1438
law 1457
subst 1454 1438 1452 1456 1458
= 997 134
refl 9
law 1461
subst 1460 8 13 171 1462
subst 1451 1452 1438 1459 1463
subst 488 9 1438 1464 1047
intro 1465
gen 1466
mp 1441 1450 1467
gen 1468
mp 16 1437 1469
intro 1470
+ 6 134
s 473
= 1472 1473
imp 10 1474
all 1475
+ 134 0
= 1477 323
ind 10
+ 6 0
= 1480 1
subst 437 1 322 1394 462
add0 134
law 1483
subst 1481 134 323 1482 1484
mp 1478 1479 1485
+ 117 6
= 1487 1
s 7
s 489
= 1490 1
s 9
s 997
= 1493 134
refl 1492
law 1495
subst 1494 9 473 1414 1496
= 1490 134
refl 1489
law 1499
subst 1498 7 9 171 1500
subst 1491 1492 1473 1497 1501
addS 6 1
law 1503
subst 1488 1489 1473 1502 1504
intro 1505
gen 1506
mp 1476 1486 1507
gen 1508
mp 12 1471 1509
intro 1510
+ 0 134
= 1512 134
imp 3 1513
all 1514
+ 0 0
= 1516 0
ind 3
add0 0
law 1519
mp 1517 1518 1520
+ 0 6
= 1522 1
s 2
s 1444
= 1525 134
refl 1524
law 1527
subst 1526 2 1 171 1528
addS 0 1
law 1530
subst 1523 1524 134 1529 1531
intro 1532
gen 1533
mp 1515 1521 1534
mp 4 1511 1535"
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
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → ((Nat.succ n0) = (Nat.succ 0))) → ((((Nat.succ n0) = (Nat.succ 0)) → ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) → ((Nat.succ n0) = (Nat.succ 0))) ∧ (((Nat.succ n0) = (Nat.succ 0)) → (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0)))))) :=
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
