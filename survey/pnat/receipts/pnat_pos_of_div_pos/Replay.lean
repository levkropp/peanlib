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
v n0
* 0 1
v n1
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 11 1
= 12 0
imp 13 6
all 14
imp 15 6
imp 9 16
all 17
all 18"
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
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 136 135
imp 98 149
all 150
all 151
+ 51 1
= 153 6
imp 154 89
all 155
imp 156 89
all 157
= 48 5
imp 159 89
all 160
imp 161 89
imp 162 140
all 163
= 0 5
imp 165 89
= 2 17
imp 167 89
all 168
imp 169 89
= 0 1
imp 171 89
= 153 5
imp 173 89
all 174
imp 175 89
imp 172 176
imp 92 177
hyp
spec 151 0 179
spec 178 5 180
spec 92 5 179
mp 170 181 182
= 5 0
= 0 142
imp 176 172
spec 138 0 179
spec 186 142 187
spec 157 1 179
mp 157 188 189
= 1 6
= 48 6
imp 192 89
all 193
imp 194 89
spec 163 142 179
= 59 117
imp 197 89
all 198
imp 199 89
subst 200 5 0 179 179
mp 195 196 201
refl 142
law 203
subst 191 142 0 202 204
mp 185 190 205
intro 206
refl 0
law 208
subst 140 0 5 179 209
mp 184 207 210
intro 211
mp 166 183 212
intro 213
gen 214
gen 215
intro 216
= 17 1
spec 49 1 179
* 0 5
= 1 220
refl 48
law 222
subst 221 48 5 179 223
subst 218 48 0 219 224
mp 184 179 225
intro 226
gen 227
mp 161 179 228
intro 229
dne 230
intro 231
gen 232
mp 164 217 233
intro 234
imp 92 157
spec 124 0 179
spec 236 1 237
spec 92 1 179
mp 92 238 239
gen 240
mp 158 235 241
intro 242
s 102
+ 244 1
= 245 17
imp 246 89
all 247
imp 248 89
spec 147 1 179
mp 141 250 179
v n4
s 252
+ 253 1
= 254 102
imp 255 89
all 256
imp 257 89
spec 256 1 179
+ 253 5
= 260 1
+ 102 5
= 1 102
+ 252 17
= 1 264
refl 262
law 266
subst 265 262 17 179 267
refl 17
law 269
subst 263 17 262 268 270
+ 252 1
= 260 272
= 1 17
refl 5
law 275
subst 274 5 142 179 276
+ 1 102
+ 51 278
+ 102 142
+ 252 6
= 1 281
= 281 1
+ 102 153
+ 51 5
+ 252 285
= 286 1
+ 51 103
+ 252 5
+ 51 289
= 290 153
+ 1 252
= 272 292
spec 15 102 179
spec 293 1 294
refl 288
law 296
subst 291 103 278 295 297
+ 252 153
+ 51 272
= 299 300
v n5
+ 302 8
+ 302 1
+ 5 304
= 303 305
all 306
spec 34 102 179
spec 307 51 308
spec 301 1 309
subst 287 288 279 298 310
= 281 272
= 6 1
+ 1 51
spec 15 1 179
spec 14 51 315
+ 5 51
= 1 317
= 317 1
+ 1 0
s 320
+ 5 0
s 322
= 323 142
add0 1
law 325
refl 321
law 327
subst 324 320 1 326 328
addS 1 0
law 330
subst 319 321 142 329 331
refl 314
law 333
subst 318 314 142 332 334
subst 313 314 153 316 335
refl 280
law 337
subst 312 142 153 336 338
subst 283 284 279 311 339
subst 282 280 279 340 338
+ 51 102
+ 342 1
+ 51 252
+ 344 5
= 345 1
+ 344 1
= 347 300
+ 285 1
+ 51 8
= 349 350
all 351
spec 23 51 179
spec 352 102 353
spec 348 1 354
subst 346 288 279 298 355
= 260 13
= 253 1
+ 102 51
spec 293 51 294
+ 252 51
= 1 361
= 361 1
+ 102 0
s 364
+ 252 0
s 366
= 367 142
add0 102
law 369
refl 365
law 371
subst 368 364 102 370 372
addS 102 0
law 374
subst 363 365 244 373 375
refl 359
law 377
subst 362 359 244 376 378
subst 358 359 342 360 379
refl 245
law 381
subst 357 244 342 380 382
subst 261 343 279 356 383
subst 261 279 280 341 384
subst 273 142 5 277 385
subst 261 262 17 271 386
mp 246 259 387
intro 388
mp 258 179 389
intro 390
gen 391
mp 145 251 392
intro 393
dne 394
mp 249 179 395
intro 396
= 102 1
= 102 103
= 1 5
refl 1
law 401
subst 400 1 0 179 402
= 1 364
+ 17 0
add0 17
law 406
refl 405
law 408
subst 404 405 17 407 409
subst 399 0 1 403 410
subst 398 25 5 179 411
mp 37 179 412
intro 413
dne 414
mp 249 179 415
intro 416
mp 141 397 417
intro 418
dne 419
mp 249 179 420
intro 421
gen 422
mp 97 179 423
intro 424
dne 425
intro 426
intro 427
gen 428
gen 429
mp 152 243 430
intro 431
= 142 0
imp 433 89
= 6 142
imp 435 89
all 436
imp 437 89
imp 434 438
imp 147 439
all 440
= 0 0
imp 442 89
imp 185 89
all 444
imp 445 89
imp 443 446
ind 147
mp 442 179 209
intro 449
dne 450
intro 451
mp 447 448 452
= 142 142
spec 436 1 179
mp 454 455 204
intro 456
intro 457
intro 458
gen 459
mp 441 453 460
mp 148 432 461
intro 462
= 118 17
imp 464 89
all 465
imp 466 89
spec 130 5 179
= 8 17
imp 469 89
all 470
imp 471 89
= 245 5
imp 473 89
all 474
imp 475 89
imp 98 476
imp 249 477
= 254 17
imp 479 89
all 480
imp 481 89
= 254 5
imp 483 89
all 484
imp 485 89
imp 98 486
imp 482 487
all 488
spec 115 6 179
spec 489 1 490
spec 478 5 491
mp 135 492 179
spec 100 1 179
spec 99 5 494
subst 274 5 1 179 276
mp 400 495 496
mp 472 493 497
mp 467 468 498
intro 499
intro 500
gen 501
gen 502
mp 139 463 503
intro 504
nz 1
law 506
+ 5 142
= 508 322
+ 1 6
= 510 320
= 6 0
imp 511 512
+ 1 117
= 514 13
= 117 5
imp 515 516
all 517
spec 46 142 179
spec 518 0 519
spec 513 5 520
+ 17 6
= 522 1
+ 117 5
= 524 1
= 1 405
add0 5
law 527
refl 322
law 529
subst 526 322 5 528 530
subst 525 5 322 531 179
+ 51 13
= 1 524
+ 51 17
+ 535 5
= 536 1
+ 51 18
= 538 153
= 25 42
spec 15 5 179
spec 540 1 541
refl 350
law 543
subst 539 8 13 542 544
+ 535 1
+ 51 25
= 546 547
spec 352 5 353
spec 548 1 549
subst 537 350 533 545 550
= 524 13
= 117 1
spec 540 51 541
+ 17 51
= 1 555
= 555 1
s 405
= 558 142
refl 323
law 560
subst 559 322 5 528 561
addS 5 0
law 563
subst 557 323 6 562 564
refl 317
law 566
subst 556 317 6 565 567
subst 553 317 285 554 568
refl 7
law 570
subst 552 6 285 569 571
subst 525 349 533 551 572
subst 534 7 533 573 571
+ 5 153
+ 17 285
= 576 1
+ 17 153
= 578 547
+ 102 8
+ 5 103
= 580 581
all 582
spec 34 5 179
spec 583 51 584
spec 579 1 585
subst 577 350 533 545 586
= 522 25
refl 508
law 589
subst 588 142 153 336 590
subst 523 575 533 587 591
subst 523 533 7 574 592
subst 523 7 322 532 593
mp 509 521 594
mp 433 507 595
mp 89 179 596
intro 597
gen 598
mp 128 179 599
intro 600
dne 601
intro 602
gen 603
mp 131 505 604
intro 605
= 245 117
imp 607 89
all 608
imp 609 89
spec 608 1 179
+ 244 5
= 612 142
= 1 262
refl 25
law 615
subst 614 25 5 179 616
subst 274 5 25 617 276
= 612 1
+ 51 42
s 25
s 262
= 1 622
= 622 1
+ 42 51
+ 5 102
+ 626 51
= 627 1
+ 1 535
= 575 350
spec 34 1 179
spec 33 51 631
spec 630 17 632
+ 1 555
+ 5 359
= 635 8
= 103 278
spec 15 17 179
spec 637 51 638
refl 634
law 640
subst 636 555 535 639 641
+ 626 1
= 643 581
spec 23 1 179
spec 22 17 645
spec 644 51 646
subst 628 634 629 642 647
subst 628 629 620 633 648
s 42
= 1 627
+ 42 0
s 652
+ 626 0
s 654
= 655 142
add0 42
law 657
refl 653
law 659
subst 656 652 42 658 660
addS 42 0
law 662
subst 628 653 650 661 663
refl 625
law 665
subst 651 625 650 664 666
= 622 142
spec 637 1 638
refl 621
law 670
subst 668 25 42 669 671
subst 624 650 625 667 672
subst 624 625 620 649 673
subst 623 621 620 674 671
+ 342 5
= 676 1
+ 51 262
= 678 153
refl 547
law 680
subst 679 25 42 669 681
= 343 288
spec 352 17 353
spec 683 1 684
subst 677 547 620 682 685
= 612 13
= 244 1
= 1 359
= 359 1
= 365 142
refl 558
law 692
subst 691 405 17 407 693
addS 17 0
law 695
subst 690 558 117 694 696
refl 555
law 698
subst 689 555 117 697 699
subst 688 555 535 639 700
refl 118
law 702
subst 687 117 535 701 703
subst 619 546 620 686 704
subst 619 620 621 675 705
subst 613 25 5 618 706
mp 119 611 707
intro 708
mp 610 179 709
intro 710
gen 711
mp 97 179 712
intro 713
dne 714
intro 715
gen 716
gen 717
mp 125 606 718
intro 719
= 272 17
imp 721 89
all 722
imp 723 89
= 304 102
imp 725 89
all 726
imp 727 89
+ 252 8
= 729 17
spec 726 8 179
+ 302 18
= 732 1
= 1 289
refl 103
law 735
subst 734 103 17 179 736
subst 263 17 103 737 270
= 732 13
= 1 252
+ 302 17
= 1 741
refl 289
law 743
subst 742 289 102 179 744
refl 102
law 746
subst 740 102 289 745 747
+ 5 252
+ 1 749
+ 289 1
+ 741 5
= 1 752
= 752 1
+ 749 1
+ 17 302
+ 756 5
= 757 1
+ 5 292
spec 583 1 584
spec 32 252 760
+ 5 272
+ 302 5
+ 17 763
= 764 25
+ 1 302
= 304 766
spec 15 252 179
spec 767 1 768
refl 762
law 770
subst 765 272 292 769 771
+ 756 1
+ 17 304
= 773 774
+ 262 1
= 776 580
all 777
spec 23 5 179
spec 778 252 779
spec 775 1 780
subst 758 762 759 772 781
subst 758 759 750 761 782
= 752 13
spec 767 5 768
refl 751
law 786
subst 784 289 749 785 787
subst 754 755 750 783 788
subst 753 751 750 789 787
+ 252 13
+ 5 17
+ 302 792
= 793 1
+ 1 289
+ 5 741
= 796 8
refl 795
law 798
subst 797 289 749 785 799
v n6
+ 801 8
+ 801 1
+ 5 803
= 802 804
all 805
spec 34 252 179
spec 806 1 807
spec 306 5 808
subst 794 795 750 800 809
= 732 304
refl 729
law 812
subst 811 8 13 542 813
subst 733 791 750 810 814
subst 733 750 751 790 815
subst 739 289 102 748 816
subst 733 103 17 738 817
mp 730 731 818
intro 819
mp 728 179 820
intro 821
gen 822
mp 106 179 823
intro 824
dne 825
mp 724 179 826
intro 827
gen 828
mp 106 179 829
intro 830
dne 831
intro 832
intro 833
gen 834
gen 835
gen 836
mp 116 720 837
intro 838
= 322 1
spec 96 0 179
= 405 1
subst 842 5 1 179 528
mp 840 841 843
intro 844
intro 845
gen 846
gen 847
mp 101 839 848
intro 849
spec 90 1 179
spec 3 1 179
mp 3 851 852
intro 853
gen 854
mp 93 850 855
intro 856
* 69 142
* 5 142
* 17 859
= 858 860
imp 84 861
all 862
* 59 0
* 1 0
* 5 865
= 864 866
ind 84
* 69 0
= 869 1
* 5 0
* 17 0
= 872 70
= 1 871
mul0 1
law 875
refl 865
law 877
subst 874 865 0 876 878
refl 871
law 880
subst 873 0 865 879 881
= 1 872
mul0 5
law 884
subst 883 871 0 885 881
subst 171 871 866 882 886
mul0 59
law 888
subst 870 0 866 887 889
mp 867 868 890
* 102 17
* 892 6
= 893 1
+ 82 69
* 892 5
+ 896 892
= 897 1
+ 83 69
* 102 69
+ 900 892
= 901 1
+ 59 5
* 17 903
+ 69 17
* 102 905
* 102 1
= 906 907
* 17 6
= 1 909
mulS 5 1
law 911
refl 859
law 913
subst 910 859 903 912 914
refl 904
law 916
subst 908 903 859 915 917
= 1 906
+ 69 1
* 102 920
+ 900 907
= 921 922
* 252 8
* 252 5
* 252 1
+ 925 926
= 924 927
all 928
spec 74 17 179
spec 929 59 930
spec 923 5 931
subst 919 904 899 932 917
subst 902 904 860 918 933
+ 1 892
= 897 935
refl 895
law 937
subst 936 82 83 179 938
subst 898 899 860 934 939
mulS 69 1
law 941
subst 894 895 860 940 942
intro 943
gen 944
mp 863 891 945
gen 946
gen 947
mp 87 857 948
intro 949
+ 102 17
* 951 5
= 952 1
* 1 18
* 5 951
= 955 1
* 1 17
+ 957 64
* 5 102
* 5 17
+ 959 960
= 961 1
+ 70 64
* 102 5
+ 964 960
+ 964 1
= 965 966
spec 66 1 179
spec 65 5 968
refl 963
law 970
subst 967 64 59 969 971
+ 1 960
= 961 973
spec 65 17 968
refl 958
law 976
subst 974 957 70 975 977
subst 962 963 77 972 978
* 5 103
+ 959 59
= 980 981
spec 74 1 179
spec 73 17 983
spec 982 5 984
subst 956 958 77 979 985
* 951 1
* 1 951
= 987 988
spec 66 18 179
spec 989 1 990
subst 953 954 77 986 991
gen 992
gen 993
gen 994
mp 81 950 995
intro 996
* 17 508
* 17 142
+ 69 999
= 998 1000
imp 72 1001
all 1002
* 5 320
+ 59 871
= 1004 1005
ind 72
* 17 322
= 1008 1
= 69 1
+ 59 0
+ 69 0
= 1012 920
refl 1011
law 1014
subst 1013 0 871 886 1015
= 1 1012
add0 59
law 1018
subst 1017 1011 59 1019 1015
subst 1010 1011 1005 1016 1020
= 1008 70
refl 1004
law 1023
subst 1022 320 1 326 1024
subst 1009 59 1005 1021 1025
mp 1006 1007 1026
* 102 522
= 1028 1
* 17 9
s 18
* 102 1031
= 1032 1
+ 68 17
* 102 18
+ 1035 102
= 1036 1
+ 71 17
+ 892 964
+ 1039 102
= 1040 1
+ 70 17
+ 69 1042
+ 964 102
+ 892 1044
+ 892 1
= 1045 1046
* 102 6
= 1 1048
mulS 17 1
law 1050
refl 999
law 1052
subst 1049 999 1042 1051 1053
refl 1043
law 1055
subst 1047 1042 999 1054 1056
+ 1039 1
+ 892 966
= 1058 1059
* 252 102
+ 1061 5
+ 1062 1
+ 1061 8
= 1063 1064
all 1065
spec 23 69 179
spec 1066 70 1067
spec 1060 17 1068
subst 1041 1043 1000 1057 1069
= 1036 278
refl 1034
law 1072
subst 1071 68 71 179 1073
subst 1037 1038 1000 1070 1074
mulS 17 8
law 1076
subst 1033 1034 1000 1075 1077
= 1028 907
addS 5 1
law 1080
refl 998
law 1082
subst 1079 508 9 1081 1083
subst 1029 1030 1000 1078 1084
intro 1085
gen 1086
mp 1003 1027 1087
gen 1088
gen 1089
mp 75 997 1090
intro 1091
* 142 5
= 859 1093
imp 65 1094
all 1095
= 865 48
ind 65
= 871 1
subst 221 48 0 219 223
subst 1099 0 48 1100 876
mp 1097 1098 1101
= 909 1
= 905 1
+ 64 5
* 6 17
= 1 1106
spec 62 1 179
spec 61 5 1108
refl 1093
law 1110
subst 1107 1093 1105 1109 1111
= 905 42
refl 903
law 1114
subst 1113 59 64 179 1115
subst 1104 1105 1093 1112 1116
subst 1103 903 1093 1117 912
intro 1118
gen 1119
mp 1096 1102 1120
gen 1121
mp 67 1092 1122
intro 1123
* 6 142
+ 859 142
= 1125 1126
imp 61 1127
all 1128
* 142 0
+ 865 0
= 1130 1131
ind 61
* 6 0
= 1134 1
+ 871 0
= 1 1136
add0 865
law 1138
refl 1131
law 1140
subst 1137 1131 865 1139 1141
subst 171 865 1131 1142 879
mul0 142
law 1144
subst 1135 0 1131 1143 1145
mp 1132 1133 1146
* 117 6
= 1148 1
+ 58 6
* 117 5
+ 1151 117
= 1152 1
+ 60 6
+ 69 5
+ 1155 117
= 1156 1
+ 60 5
s 1158
+ 1155 17
s 1160
= 1161 1
+ 903 1
s 1163
+ 905 5
s 1165
= 1166 1
+ 903 142
+ 905 6
= 1169 510
refl 1168
law 1171
subst 1170 903 859 915 1172
= 1 1169
addS 903 1
law 1175
subst 1174 1168 1164 1176 1172
subst 1167 1168 1126 1173 1177
= 1161 142
+ 1155 1
+ 920 5
= 1180 1181
+ 892 5
+ 1183 1
+ 1046 5
= 1184 1185
all 1186
spec 29 59 179
spec 1187 1 1188
spec 1182 5 1189
refl 1159
law 1191
subst 1179 1158 1163 1190 1192
subst 1162 1164 1126 1178 1193
addS 60 5
law 1195
subst 1157 1159 1126 1194 1196
= 1152 514
refl 1150
law 1199
subst 1198 58 60 179 1200
subst 1153 1154 1126 1197 1201
mulS 6 1
law 1203
subst 1149 1150 1126 1202 1204
intro 1205
gen 1206
mp 1129 1147 1207
gen 1208
mp 63 1124 1209
intro 1210
* 51 142
= 1212 142
imp 56 1213
all 1214
* 51 0
= 1216 0
ind 56
mul0 51
law 1219
mp 1217 1218 1220
* 51 6
= 1222 1
+ 55 51
* 51 5
+ 1225 51
= 1226 1
+ 55 0
s 1228
+ 1225 0
s 1230
= 1231 1
s 55
s 1225
= 1234 142
refl 1233
law 1236
subst 1235 55 1 179 1237
= 1231 142
add0 55
law 1240
refl 1229
law 1242
subst 1239 1228 55 1241 1243
subst 1232 1233 142 1238 1244
addS 55 0
law 1246
subst 1227 1229 142 1245 1247
mulS 51 1
law 1249
subst 1223 1224 142 1248 1250
intro 1251
gen 1252
mp 1215 1221 1253
mp 57 1211 1254
intro 1255
* 5 51
= 1257 1
+ 865 1
+ 871 5
= 1260 1
= 1260 13
refl 1259
law 1263
subst 1262 865 0 876 1264
subst 1261 2 1 852 1265
mulS 1 0
law 1267
subst 1258 1259 1 1266 1268
gen 1269
mp 54 1256 1270
intro 1271
* 0 142
= 1273 0
imp 49 1274
all 1275
* 0 0
= 1277 0
ind 49
mul0 0
law 1280
mp 1278 1279 1281
* 0 6
= 1283 1
+ 48 0
+ 220 0
= 1286 1
add0 48
law 1288
subst 1287 48 0 179 1289
mulS 0 1
law 1291
subst 1284 1285 0 1290 1292
intro 1293
gen 1294
mp 1276 1282 1295
mp 50 1272 1296
intro 1297
= 103 25
= 102 17
imp 1299 1300
= 272 8
= 252 5
imp 1302 1303
all 1304
spec 40 17 179
spec 1305 5 1306
spec 1301 1 1307
= 262 1
= 626 1
spec 14 5 315
subst 1310 13 8 1311 179
subst 1309 42 8 1312 669
mp 36 1308 1313
intro 1314
gen 1315
gen 1316
gen 1317
mp 47 1298 1318
intro 1319
+ 17 142
= 1321 508
imp 1322 37
imp 38 1323
all 1324
= 322 320
imp 1326 94
ind 38
subst 842 320 1 326 179
subst 218 322 1 1329 531
intro 1330
mp 1327 1328 1331
= 621 9
inj 25 8
law 1334
+ 102 6
= 1336 1
subst 1337 508 9 1081 179
= 1 1336
addS 17 1
law 1340
refl 1321
law 1342
subst 1339 1321 621 1341 1343
subst 624 1321 9 1338 1344
mp 1333 1335 1345
mp 36 179 1346
intro 1347
intro 1348
gen 1349
mp 1325 1332 1350
gen 1351
gen 1352
mp 41 1320 1353
intro 1354
+ 102 18
= 1356 1
+ 951 5
= 1358 1
+ 792 1
+ 17 102
+ 1361 1
+ 17 103
= 1362 1363
spec 778 17 779
spec 1364 1 1365
= 1358 13
spec 637 5 638
refl 19
law 1369
subst 1367 18 792 1368 1370
subst 1359 1360 31 1366 1371
= 1 1358
+ 951 1
+ 102 25
= 1374 1375
= 751 729
all 1377
spec 23 17 179
spec 1378 5 1379
spec 1376 1 1380
subst 1373 19 20 1381 1370
subst 1357 19 31 1372 1382
gen 1383
gen 1384
gen 1385
mp 35 1355 1386
intro 1387
+ 17 13
+ 262 17
= 1 1390
spec 1378 1 1379
spec 777 5 1392
refl 26
law 1394
subst 1391 26 1389 1393 1395
= 1356 103
refl 20
law 1398
subst 1397 8 13 542 1399
subst 1357 1389 26 1396 1400
subst 1359 20 26 1401 1381
gen 1402
gen 1403
gen 1404
mp 30 1388 1405
intro 1406
+ 18 142
+ 17 508
= 1408 1409
imp 21 1410
all 1411
+ 8 0
+ 5 320
= 1413 1414
ind 21
+ 18 0
= 1417 1
= 18 25
= 1 322
refl 320
law 1421
subst 1420 320 1 326 1422
refl 8
law 1424
subst 1419 1 320 1423 1425
add0 8
law 1427
subst 1418 8 1414 1426 1428
mp 1415 1416 1429
+ 951 6
= 1431 1
s 19
s 1358
= 1434 1
s 20
s 1356
= 1437 1
+ 17 9
+ 102 1031
= 1440 103
= 1 522
subst 1442 508 9 1081 590
refl 1439
law 1444
subst 1441 9 508 1443 1445
= 1 1440
addS 17 8
law 1448
subst 1447 1439 1436 1449 1445
subst 1438 1439 1409 1446 1450
= 1434 142
refl 1433
law 1453
subst 1452 19 20 179 1454
subst 1435 1436 1409 1451 1455
addS 18 1
law 1457
subst 1432 1433 1409 1456 1458
intro 1459
gen 1460
mp 1412 1430 1461
gen 1462
gen 1463
mp 24 1407 1464
intro 1465
+ 142 5
= 508 1467
imp 14 1468
all 1469
= 320 2
ind 14
+ 0 5
= 1 1473
refl 2
law 1475
subst 1474 2 1 852 1476
subst 840 1 2 1477 326
mp 1471 1472 1478
= 1031 1
s 13
+ 6 17
= 1 1482
spec 11 1 179
spec 10 5 1484
refl 1467
law 1486
subst 1483 1467 1481 1485 1487
= 1031 142
refl 9
law 1490
subst 1489 8 13 179 1491
subst 1480 1481 1467 1488 1492
subst 523 9 1467 1493 1081
intro 1494
gen 1495
mp 1470 1479 1496
gen 1497
mp 16 1466 1498
intro 1499
+ 6 142
s 508
= 1501 1502
imp 10 1503
all 1504
+ 142 0
= 1506 321
ind 10
+ 6 0
= 1509 1
subst 435 1 320 1423 204
add0 142
law 1512
subst 1510 142 321 1511 1513
mp 1507 1508 1514
+ 117 6
= 1516 1
s 7
s 524
= 1519 1
s 9
s 1031
= 1522 142
refl 1521
law 1524
subst 1523 9 508 1443 1525
= 1519 142
refl 1518
law 1528
subst 1527 7 9 179 1529
subst 1520 1521 1502 1526 1530
addS 6 1
law 1532
subst 1517 1518 1502 1531 1533
intro 1534
gen 1535
mp 1505 1515 1536
gen 1537
mp 12 1500 1538
intro 1539
+ 0 142
= 1541 142
imp 3 1542
all 1543
+ 0 0
= 1545 0
ind 3
add0 0
law 1548
mp 1546 1547 1549
+ 0 6
= 1551 1
s 2
s 1473
= 1554 142
refl 1553
law 1556
subst 1555 2 1 179 1557
addS 0 1
law 1559
subst 1552 1553 142 1558 1560
intro 1561
gen 1562
mp 1544 1550 1563
mp 4 1540 1564"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = (Nat.succ n1))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))))) :=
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
