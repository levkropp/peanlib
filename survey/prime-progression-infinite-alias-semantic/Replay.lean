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
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 2 14
+ 20 1
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 2
v n9
= 30 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 2
v n3
* 29 38
s 39
= 37 40
imp 41 6
all 42
imp 43 6
v n4
* 2 40
+ 46 12
= 45 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 44 52
imp 53 6
* 29 12
s 55
+ 56 2
s 29
* 58 38
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 45 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 54 73
imp 35 74
all 75
all 76
s 45
+ 78 2
v n7
s 80
* 81 12
s 82
= 79 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 45
= 19 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 96 6
imp 77 97
imp 98 6
imp 99 6
imp 28 100
imp 101 6
imp 102 6
all 103
imp 104 6
imp 105 6
all 106
imp 107 6
v n10
= 30 109
imp 110 6
all 111
imp 112 6
* 12 10
s 114
+ 115 2
= 116 60
imp 117 6
all 118
imp 119 6
+ 65 114
= 45 121
imp 122 6
all 123
imp 124 6
imp 125 6
imp 120 126
imp 127 6
imp 54 128
imp 113 129
all 130
all 131
s 4
+ 133 2
v n8
s 135
* 136 12
s 137
= 134 138
imp 139 6
all 140
imp 141 6
* 2 138
+ 143 4
= 19 144
imp 145 6
all 146
imp 147 6
imp 148 6
imp 142 149
imp 150 6
imp 151 6
imp 132 152
imp 153 6
imp 154 6
imp 28 155
imp 156 6
imp 157 6
all 158
imp 159 6
imp 160 6
all 161
imp 162 6
= 30 135
imp 164 6
all 165
imp 166 6
imp 167 129
all 168
all 169
v n5
s 171
+ 172 2
* 133 12
s 174
= 173 175
imp 176 6
all 177
imp 178 6
* 2 175
+ 180 171
= 19 181
imp 182 6
all 183
imp 184 6
imp 185 6
imp 179 186
imp 187 6
imp 188 6
imp 170 189
imp 190 6
imp 191 6
imp 28 192
imp 193 6
imp 194 6
all 195
imp 196 6
imp 197 6
all 198
imp 199 6
* 109 4
+ 80 1
* 201 202
* 12 203
s 204
+ 205 2
= 206 60
imp 207 6
all 208
imp 209 6
+ 65 204
= 45 211
imp 212 6
all 213
imp 214 6
imp 215 6
imp 210 216
imp 217 6
imp 54 218
imp 113 219
all 220
all 221
+ 38 1
s 223
+ 224 2
= 225 138
imp 226 6
all 227
imp 228 6
+ 143 223
= 19 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 229 235
imp 236 6
imp 237 6
imp 222 238
imp 239 6
imp 240 6
imp 28 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
= 11 12
imp 250 6
all 251
imp 252 6
* 12 2
= 254 19
imp 255 6
all 256
imp 257 6
= 2 1
imp 259 6
= 2 12
imp 260 261
imp 258 262
all 263
imp 264 6
imp 253 265
imp 266 6
= 134 12
imp 268 6
all 269
imp 270 6
* 135 12
+ 19 272
* 135 2
+ 1 274
= 273 275
imp 276 6
all 277
imp 278 6
imp 279 6
all 280
imp 281 6
+ 12 2
= 283 19
imp 284 6
all 285
imp 286 6
imp 287 6
imp 282 288
imp 289 6
imp 290 6
imp 271 291
imp 292 6
imp 293 6
imp 267 294
imp 295 6
imp 296 6
all 297
imp 298 6
imp 249 299
imp 200 300
imp 163 301
imp 108 302
imp 9 303
all 304
all 305
all 306
all 307
all 308
all 309
= 30 4
imp 311 6
all 312
imp 313 6
* 12 80
s 315
+ 316 2
= 317 60
imp 318 6
all 319
imp 320 6
+ 65 315
= 45 322
imp 323 6
all 324
imp 325 6
imp 326 6
imp 321 327
imp 328 6
imp 54 329
imp 314 330
all 331
all 332
s 38
+ 334 2
* 78 12
s 336
= 335 337
imp 338 6
all 339
imp 340 6
* 2 337
+ 342 38
= 19 343
imp 344 6
all 345
imp 346 6
imp 347 6
imp 341 348
imp 349 6
imp 350 6
imp 333 351
imp 352 6
imp 353 6
imp 28 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
imp 362 6
all 363
imp 364 6
all 365
all 366
imp 314 74
all 368
all 369
imp 370 351
imp 371 6
imp 372 6
imp 28 373
imp 374 6
imp 375 6
all 376
imp 377 6
imp 378 6
all 379
imp 380 6
imp 381 6
all 382
imp 383 6
all 384
imp 310 6
imp 385 386
imp 387 6
imp 388 6
imp 367 389
imp 390 6
imp 310 391"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 168 5
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
imp 912 276
imp 913 89
imp 914 89
imp 232 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 740 909
all 924
all 925
imp 926 834
imp 927 89
imp 928 89
imp 232 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 850 909
all 938
all 939
* 618 112
s 941
+ 942 1
= 943 859
imp 944 89
all 945
imp 946 89
+ 864 941
= 17 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 947 953
imp 954 89
imp 955 89
imp 940 956
imp 957 89
imp 958 89
imp 232 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 937 967
all 968
all 969
imp 937 89
all 971
imp 972 89
all 973
= 289 569
imp 975 89
all 976
imp 977 89
= 169 780
imp 979 89
all 980
imp 981 89
imp 982 909
all 983
all 984
s 576
* 986 5
s 987
= 619 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 127
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
imp 1001 89
imp 985 1002
imp 1003 89
imp 1004 89
imp 232 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
v n10
= 169 1014
imp 1015 89
all 1016
imp 1017 89
* 5 216
s 1019
+ 1020 1
= 1021 258
imp 1022 89
all 1023
imp 1024 89
+ 263 1019
= 127 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 251 1033
imp 1018 1034
all 1035
all 1036
+ 846 1
s 747
* 1039 5
s 1040
= 1038 1041
imp 1042 89
all 1043
imp 1044 89
* 1 1041
+ 1046 569
= 17 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
imp 1054 89
imp 1037 1055
imp 1056 89
imp 1057 89
imp 232 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
= 169 747
imp 1067 89
all 1068
imp 1069 89
imp 1070 1034
all 1071
all 1072
+ 620 1
* 846 5
s 1075
= 1074 1076
imp 1077 89
all 1078
imp 1079 89
* 1 1076
+ 1081 252
= 17 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1080 1087
imp 1088 89
imp 1089 89
imp 1073 1090
imp 1091 89
imp 1092 89
imp 232 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
* 1014 569
+ 576 51
* 1102 1103
* 5 1104
s 1105
+ 1106 1
= 1107 258
imp 1108 89
all 1109
imp 1110 89
+ 263 1105
= 127 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1111 1117
imp 1118 89
imp 251 1119
imp 1018 1120
all 1121
all 1122
+ 112 51
s 1124
+ 1125 1
= 1126 1041
imp 1127 89
all 1128
imp 1129 89
+ 1046 1124
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
imp 1138 89
imp 1123 1139
imp 1140 89
imp 1141 89
imp 232 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 217 5
imp 1151 89
all 1152
imp 1153 89
= 1 51
imp 1155 89
= 1 5
imp 1156 1157
imp 341 1158
all 1159
imp 1160 89
imp 1154 1161
imp 1162 89
= 1038 5
imp 1164 89
all 1165
imp 1166 89
* 747 5
+ 17 1168
* 747 1
+ 51 1170
= 1169 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 204 89
imp 1178 1179
imp 1180 89
imp 1181 89
imp 1167 1182
imp 1183 89
imp 1184 89
imp 1163 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1150 1190
imp 1101 1191
imp 1066 1192
imp 1013 1193
imp 978 1194
all 1195
all 1196
all 1197
all 1198
all 1199
all 1200
imp 1201 1195
all 1202
all 1203
all 1204
all 1205
all 1206
all 1207
imp 1201 89
imp 974 1209
imp 1210 89
imp 1211 89
imp 893 1212
imp 1213 89
imp 1201 1214
hyp
mp 1201 1216 1216
intro 1217
intro 1218
mp 893 1216 1216
mp 974 1216 1216
= 289 576
imp 1222 89
all 1223
imp 1224 89
imp 1018 909
all 1226
all 1227
= 1074 1041
imp 1229 89
all 1230
imp 1231 89
+ 1046 252
= 17 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
imp 1240 89
imp 1228 1241
imp 1242 89
imp 1243 89
imp 232 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
v n11
= 169 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 1034
all 1258
all 1259
+ 986 1
s 780
* 1262 5
s 1263
= 1261 1264
imp 1265 89
all 1266
imp 1267 89
* 1 1264
+ 1269 576
= 17 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1268 1275
imp 1276 89
imp 1277 89
imp 1260 1278
imp 1279 89
imp 1280 89
imp 232 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 982 1034
all 1290
all 1291
= 1038 988
imp 1293 89
all 1294
imp 1295 89
+ 993 569
= 17 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1296 1302
imp 1303 89
imp 1304 89
imp 1292 1305
imp 1306 89
imp 1307 89
imp 232 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
* 1253 576
+ 747 51
* 1317 1318
* 5 1319
s 1320
+ 1321 1
= 1322 258
imp 1323 89
all 1324
imp 1325 89
+ 263 1320
= 127 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 251 1334
imp 1257 1335
all 1336
all 1337
= 1126 1264
imp 1339 89
all 1340
imp 1341 89
+ 1269 1124
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1342 1348
imp 1349 89
imp 1350 89
imp 1338 1351
imp 1352 89
imp 1353 89
imp 232 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
= 1261 5
imp 1363 89
all 1364
imp 1365 89
* 780 5
+ 17 1367
* 780 1
+ 51 1369
= 1368 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 1179
imp 1378 89
imp 1379 89
imp 1366 1380
imp 1381 89
imp 1382 89
imp 1163 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1362 1388
imp 1316 1389
imp 1289 1390
imp 1252 1391
imp 1225 1392
imp 1201 1393
= 289 747
imp 1395 89
all 1396
imp 1397 89
imp 1257 909
all 1399
all 1400
= 619 1264
imp 1402 89
all 1403
imp 1404 89
+ 1269 127
= 17 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 1413 89
imp 1401 1414
imp 1415 89
imp 1416 89
imp 232 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
v n12
= 169 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 1034
all 1431
all 1432
+ 1039 1
s 1014
* 1435 5
s 1436
= 1434 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 747
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
imp 1450 89
imp 1433 1451
imp 1452 89
imp 1453 89
imp 232 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
= 1261 1041
imp 1463 89
all 1464
imp 1465 89
+ 1046 576
= 17 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1466 1472
imp 1473 89
imp 1474 89
imp 1037 1475
imp 1476 89
imp 1477 89
imp 232 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
* 1426 569
+ 780 51
* 1487 1488
* 5 1489
s 1490
+ 1491 1
= 1492 258
imp 1493 89
all 1494
imp 1495 89
+ 263 1490
= 127 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1496 1502
imp 1503 89
imp 251 1504
imp 1430 1505
all 1506
all 1507
= 1126 1437
imp 1509 89
all 1510
imp 1511 89
+ 1442 1124
= 17 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1512 1518
imp 1519 89
imp 1520 89
imp 1508 1521
imp 1522 89
imp 1523 89
imp 232 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
= 1434 5
imp 1533 89
all 1534
imp 1535 89
* 1014 5
+ 17 1537
* 1014 1
+ 51 1539
= 1538 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 1179
imp 1548 89
imp 1549 89
imp 1536 1550
imp 1551 89
imp 1552 89
imp 1163 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1532 1558
imp 1486 1559
imp 1462 1560
imp 1425 1561
imp 1398 1562
imp 1201 1563
all 1564
= 289 780
imp 1566 89
all 1567
imp 1568 89
imp 1430 909
all 1570
all 1571
= 619 1437
imp 1573 89
all 1574
imp 1575 89
+ 1442 127
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 89
imp 1572 1585
imp 1586 89
imp 1587 89
imp 232 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
v n13
= 169 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 1034
all 1602
all 1603
+ 1262 1
s 1253
* 1606 5
s 1607
= 1605 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 780
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 89
imp 1604 1622
imp 1623 89
imp 1624 89
imp 232 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 1074 1264
imp 1634 89
all 1635
imp 1636 89
+ 1269 252
= 17 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1637 1643
imp 1644 89
imp 1645 89
imp 1260 1646
imp 1647 89
imp 1648 89
imp 232 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
* 1597 569
* 1658 1103
* 5 1659
s 1660
+ 1661 1
= 1662 258
imp 1663 89
all 1664
imp 1665 89
+ 263 1660
= 127 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 251 1674
imp 1601 1675
all 1676
all 1677
= 1126 1608
imp 1679 89
all 1680
imp 1681 89
+ 1613 1124
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1682 1688
imp 1689 89
imp 1690 89
imp 1678 1691
imp 1692 89
imp 1693 89
imp 232 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
= 1605 5
imp 1703 89
all 1704
imp 1705 89
* 1253 5
+ 17 1707
* 1253 1
+ 51 1709
= 1708 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 1179
imp 1718 89
imp 1719 89
imp 1706 1720
imp 1721 89
imp 1722 89
imp 1163 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1702 1728
imp 1657 1729
imp 1633 1730
imp 1596 1731
imp 1569 1732
imp 1201 1733
all 1734
all 1735
= 289 1014
imp 1737 89
all 1738
imp 1739 89
imp 1601 909
all 1741
all 1742
= 619 1608
imp 1744 89
all 1745
imp 1746 89
+ 1613 127
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1747 1753
imp 1754 89
imp 1755 89
imp 1743 1756
imp 1757 89
imp 1758 89
imp 232 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
v n14
= 169 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 1034
all 1773
all 1774
s 1426
* 1776 5
s 1777
= 1038 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 569
= 17 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
imp 1791 89
imp 1775 1792
imp 1793 89
imp 1794 89
imp 232 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
* 1768 569
* 1804 1103
* 5 1805
s 1806
+ 1807 1
= 1808 258
imp 1809 89
all 1810
imp 1811 89
+ 263 1806
= 127 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1819 89
imp 251 1820
imp 1772 1821
all 1822
all 1823
= 1126 1778
imp 1825 89
all 1826
imp 1827 89
+ 1783 1124
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1828 1834
imp 1835 89
imp 1836 89
imp 1824 1837
imp 1838 89
imp 1839 89
imp 232 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
+ 1435 1
= 1849 5
imp 1850 89
all 1851
imp 1852 89
* 1426 5
+ 17 1854
* 1426 1
+ 51 1856
= 1855 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 1179
imp 1865 89
imp 1866 89
imp 1853 1867
imp 1868 89
imp 1869 89
imp 1163 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1848 1875
imp 1101 1876
imp 1803 1877
imp 1767 1878
imp 1740 1879
imp 1201 1880
all 1881
all 1882
all 1883
= 289 1253
imp 1885 89
all 1886
imp 1887 89
v n15
= 169 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 1034
all 1894
all 1895
s 1597
* 1897 5
s 1898
= 1038 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 569
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
imp 1912 89
imp 1896 1913
imp 1914 89
imp 1915 89
imp 232 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
* 1889 569
* 1925 1103
* 5 1926
s 1927
+ 1928 1
= 1929 258
imp 1930 89
all 1931
imp 1932 89
+ 263 1927
= 127 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
imp 251 1941
imp 1893 1942
all 1943
all 1944
= 1126 1899
imp 1946 89
all 1947
imp 1948 89
+ 1904 1124
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1949 1955
imp 1956 89
imp 1957 89
imp 1945 1958
imp 1959 89
imp 1960 89
imp 232 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
* 1597 5
+ 17 1970
* 1597 1
+ 51 1972
= 1971 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 1179
imp 1981 89
imp 1982 89
imp 1167 1983
imp 1984 89
imp 1985 89
imp 1163 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1969 1991
imp 1101 1992
imp 1924 1993
imp 1013 1994
imp 1888 1995
imp 1201 1996
all 1997
all 1998
all 1999
all 2000
spec 1207 252 1216
spec 2001 127 2002
spec 1884 112 2003
spec 1736 17 2004
spec 1565 5 2005
spec 1394 1 2006
mp 1201 2007 1216
gen 2008
gen 2009
gen 2010
gen 2011
gen 2012
gen 2013
mp 1201 1221 2014
intro 2015
mp 1211 1220 2016
intro 2017
intro 2018
mp 1215 1219 2019
intro 2020
all 1563
all 1733
all 2023
all 1880
all 2025
all 2026
all 1996
all 2028
all 2029
all 2030
spec 1200 252 1216
spec 2031 127 2032
spec 2027 112 2033
spec 2024 17 2034
spec 2022 5 2035
spec 1393 1 2036
intro 2037
gen 2038
gen 2039
gen 2040
gen 2041
gen 2042
gen 2043
mp 1208 2021 2044
intro 2045
= 722 859
imp 2047 89
all 2048
imp 2049 89
+ 864 112
= 17 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 2058 89
imp 940 2059
imp 2060 89
imp 2061 89
imp 232 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 973 2073
all 2074
= 722 219
imp 2076 89
all 2077
imp 2078 89
+ 224 112
= 17 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2079 2085
imp 2086 89
imp 2087 89
imp 912 2088
imp 2089 89
imp 2090 89
imp 232 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
ind 973
spec 2100 51 1216
mp 923 2104 1216
intro 2105
mp 2102 2103 2106
= 169 986
imp 2108 89
all 2109
imp 2110 89
imp 2111 909
all 2112
all 2113
s 620
* 2115 5
s 2116
= 722 2117
imp 2118 89
all 2119
imp 2120 89
* 1 2117
+ 2122 112
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2121 2128
imp 2129 89
imp 2130 89
imp 2114 2131
imp 2132 89
imp 2133 89
imp 232 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
spec 2143 58 1216
= 169 576
imp 2147 89
all 2148
imp 2149 89
imp 2150 909
all 2151
all 2152
* 620 5
s 2154
= 722 2155
imp 2156 89
all 2157
imp 2158 89
* 1 2155
+ 2160 112
= 17 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2159 2166
imp 2167 89
imp 2168 89
imp 2153 2169
imp 2170 89
imp 2171 89
imp 232 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
* 620 112
s 2181
+ 2182 1
= 2183 2117
imp 2184 89
all 2185
imp 2186 89
+ 2122 2181
= 17 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2187 2193
imp 2194 89
imp 2195 89
imp 2114 2196
imp 2197 89
imp 2198 89
imp 232 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2180 2207
spec 969 5 1216
spec 2208 1 2209
mp 937 2210 1216
mp 967 2146 2211
intro 2212
mp 2145 1216 2213
intro 2214
gen 2215
mp 972 1216 2216
intro 2217
dne 2218
intro 2219
gen 2220
mp 2075 2107 2221
mp 974 2046 2222
intro 2223
* 620 127
s 2225
+ 2226 1
= 2227 2117
imp 2228 89
all 2229
imp 2230 89
+ 2122 2225
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2231 2237
imp 2238 89
imp 2239 89
imp 2114 2240
imp 2241 89
imp 2242 89
imp 232 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
= 169 1039
imp 2252 89
all 2253
imp 2254 89
imp 2255 909
all 2256
all 2257
* 846 252
s 2259
+ 2260 1
s 846
* 2262 5
s 2263
= 2261 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 2259
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
imp 2277 89
imp 2258 2278
imp 2279 89
imp 2280 89
imp 232 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
= 7 438
imp 2290 89
all 2291
imp 2292 89
* 1 438
+ 2294 5
= 569 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
imp 2302 251
imp 2255 2303
all 2304
all 2305
imp 2306 89
imp 2277 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
s 986
* 2315 5
s 2316
= 722 2317
imp 2318 89
all 2319
imp 2320 89
* 1 2317
+ 2322 112
= 17 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2321 2328
imp 2329 89
= 169 1262
imp 2331 89
all 2332
imp 2333 89
imp 585 251
imp 2334 2335
all 2336
all 2337
imp 2338 89
imp 2330 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
* 356 17
= 780 749
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 746 2353
imp 2354 89
imp 2355 251
imp 740 2356
all 2357
all 2358
imp 2359 89
imp 736 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
all 2368
all 2369
spec 772 5 1216
spec 2370 1 2371
spec 770 356 2372
spec 2347 2348 2373
imp 2334 909
all 2375
all 2376
* 986 569
s 2378
+ 2379 1
= 2380 2317
imp 2381 89
all 2382
imp 2383 89
+ 2322 2378
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2391 89
imp 2392 89
imp 2377 2393
imp 2394 89
imp 2395 89
imp 232 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
= 169 1435
imp 2405 89
all 2406
imp 2407 89
imp 2408 909
all 2409
all 2410
* 1039 576
s 2412
+ 2413 1
s 1039
* 2415 5
s 2416
= 2414 2417
imp 2418 89
all 2419
imp 2420 89
* 1 2417
+ 2422 2412
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
imp 2430 89
imp 2411 2431
imp 2432 89
imp 2433 89
imp 232 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
= 112 225
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 223 2447
imp 2448 89
= 252 244
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 242 2454
imp 2455 89
= 252 901
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 900 2461
imp 2462 89
imp 2456 2463
imp 2334 2464
all 2465
all 2466
= 112 2385
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2384 2472
imp 2473 89
imp 2474 89
imp 2467 2475
imp 2476 89
imp 2477 89
imp 2449 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
spec 2440 5 1216
spec 2481 1 1216
* 51 112
s 2486
= 217 2487
imp 2488 89
all 2489
imp 2490 89
* 1 2487
+ 2492 51
= 127 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2491 2498
imp 2499 89
= 289 846
imp 2501 89
all 2502
imp 2503 89
= 289 986
imp 2505 89
all 2506
imp 2507 89
* 51 127
s 2509
= 7 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 5
= 252 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
* 51 17
s 2524
= 7 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 5
= 112 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
imp 2523 2538
imp 2508 2539
spec 2305 0 1216
spec 2540 51 2541
spec 293 252 1216
mp 2504 2542 2543
mp 2500 2544 1216
mp 232 1216 2545
= 5 576
imp 2547 89
* 256 252
s 2549
= 896 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 894
= 569 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
+ 256 1
= 2564 1039
imp 2565 89
all 2566
imp 2567 89
s 356
+ 2569 1
= 2570 1262
imp 2571 89
all 2572
imp 2573 89
* 2569 569
s 2575
= 7 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 5
= 576 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
* 2569 127
s 2590
= 7 2591
imp 2592 89
all 2593
imp 2594 89
* 1 2591
+ 2596 5
= 252 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
imp 2589 2604
imp 2574 2605
imp 756 2302
imp 2408 2607
all 2608
spec 2609 6 1216
spec 2606 58 2610
= 722 5
imp 2612 89
all 2613
imp 2614 89
= 2570 6
imp 2616 89
all 2617
imp 2618 89
imp 2615 2619
spec 175 6 1216
spec 2620 576 2621
mp 1070 2622 1216
mp 2568 2611 2623
= 722 780
imp 2625 89
all 2626
imp 2627 89
* 356 569
s 2629
= 7 2630
imp 2631 89
all 2632
imp 2633 89
* 1 2630
+ 2635 5
= 576 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2634 2641
imp 2642 89
* 356 5
s 2644
+ 2645 1
= 2646 2576
imp 2647 89
all 2648
imp 2649 89
+ 2581 2644
= 576 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2650 2656
imp 2657 89
imp 2643 2658
imp 2628 2659
* 256 576
s 2661
= 896 2662
imp 2663 89
all 2664
imp 2665 89
* 1 2662
+ 2667 894
= 747 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2666 2673
imp 2674 89
imp 756 2675
imp 1018 2676
all 2677
spec 2678 5 1216
spec 2660 1 2679
mp 1070 2680 1216
all 2609
= 169 1606
imp 2683 89
all 2684
imp 2685 89
imp 2686 790
all 2687
all 2688
= 722 1262
imp 2690 89
all 2691
imp 2692 89
imp 681 2643
imp 2693 2694
imp 2689 2695
= 169 1776
imp 2697 89
all 2698
imp 2699 89
* 168 780
s 2701
= 7 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 5
= 1014 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2715 756
imp 2700 2716
all 2717
all 2718
imp 2302 756
imp 2408 2720
imp 2719 2721
all 2722
* 168 1014
s 2724
= 7 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 5
= 1253 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
imp 2738 789
imp 568 2739
all 2740
all 2741
imp 585 789
imp 797 2743
imp 2742 2744
all 2745
all 2746
* 168 1253
s 2748
= 7 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 5
= 1426 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
= 1014 578
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 575 2767
imp 2768 89
imp 2762 2769
imp 568 2770
all 2771
all 2772
= 747 700
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 698 2778
imp 2779 89
imp 2780 2715
imp 797 2781
imp 2773 2782
all 2783
all 2784
all 2785
* 168 1426
s 2787
= 7 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 5
= 1597 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
imp 2801 585
imp 568 2802
all 2803
all 2804
imp 804 2738
imp 797 2806
imp 2805 2807
all 2808
all 2809
all 2810
all 2811
= 1768 782
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 779 2817
imp 2818 89
imp 2819 585
imp 568 2820
all 2821
all 2822
= 1426 578
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 575 2828
imp 2829 89
imp 804 2830
imp 797 2831
imp 2823 2832
all 2833
all 2834
all 2835
all 2836
all 2837
spec 813 252 1216
spec 2838 127 2839
spec 2812 112 2840
spec 2786 17 2841
spec 2747 986 2842
spec 2723 5 2843
spec 2696 1 2844
mp 2682 2845 1216
mp 2255 2846 1216
mp 251 2847 1216
mp 2302 2681 2848
mp 2563 2624 2849
intro 2850
= 25 747
imp 2852 89
all 2853
imp 2854 89
= 17 1
imp 2856 89
imp 2857 2615
imp 121 2858
spec 210 5 1216
spec 2859 576 2860
= 722 6
imp 2862 89
all 2863
imp 2864 89
imp 2865 121
spec 325 5 1216
spec 2866 576 2867
mp 2255 2868 1216
mp 2855 2861 2869
mp 2548 2870 1216
mp 1070 2851 2871
mp 908 1216 2872
intro 2873
* 6 17
s 2875
+ 2876 1
s 6
* 2878 127
s 2879
= 2877 2880
imp 2881 89
all 2882
imp 2883 89
* 1 2880
+ 2885 2875
= 252 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2884 2891
imp 2892 89
= 1 17
refl 5
law 2895
subst 2894 5 576 1216 2896
+ 1264 1
s 1262
* 2899 127
s 2900
= 2898 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 1263
= 252 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
* 1039 112
s 2915
= 7 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 5
= 127 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
= 1261 2916
imp 2930 89
all 2931
imp 2932 89
+ 2921 576
= 127 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
* 1262 127
s 2942
= 1434 2943
imp 2944 89
all 2945
imp 2946 89
* 1 2943
+ 2948 747
= 252 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2947 2954
imp 2955 89
= 7 2943
imp 2957 89
all 2958
imp 2959 89
+ 2948 5
= 252 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2960 2966
imp 2967 89
= 576 1
imp 2968 2969
imp 2956 2970
* 1435 252
s 2972
= 169 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 17
= 569 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
= 7 2973
imp 2987 89
all 2988
imp 2989 89
+ 2978 5
= 569 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
imp 2998 104
imp 2986 2999
all 3000
= 169 2630
imp 3002 89
all 3003
imp 3004 89
+ 2635 17
= 576 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3005 3011
imp 3012 89
imp 2643 104
imp 3013 3014
all 3015
all 3016
= 747 519
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 517 3022
imp 3023 89
= 747 674
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 673 3029
imp 3030 89
imp 3031 104
imp 3024 3032
all 3033
all 3034
all 3035
spec 687 112 1216
spec 3036 17 3037
spec 3017 576 3038
spec 3001 569 3039
spec 2971 1 3040
* 1039 252
s 3042
= 1261 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 576
= 569 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
= 1434 1039
imp 3057 89
all 3058
imp 3059 89
= 1605 1262
imp 3061 89
all 3062
imp 3063 89
* 1262 569
s 3065
= 7 3066
imp 3067 89
all 3068
imp 3069 89
* 1 3066
+ 3071 5
= 576 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3070 3077
imp 3078 89
imp 3079 2968
imp 3064 3080
spec 2609 576 1216
spec 3081 569 3082
spec 92 986 1216
mp 3060 3083 3084
mp 3056 3085 1216
mp 2941 3041 3086
= 169 482
imp 3088 89
all 3089
imp 3090 89
* 1 482
+ 3092 17
= 252 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
subst 3100 5 576 1216 1216
mp 2929 3087 3101
subst 2914 569 1 3102 1216
subst 2893 576 5 2897 3103
mp 908 1216 3104
intro 3105
mp 2548 2874 3106
intro 3107
dne 3108
intro 3109
intro 3110
gen 3111
gen 3112
mp 2258 1216 3113
mp 2277 3114 1216
intro 3115
mp 2280 2546 3116
intro 3117
mp 2283 2485 3118
intro 3119
mp 2483 2484 3120
intro 3121
intro 3122
mp 2306 1216 1216
intro 3124
intro 3125
mp 2308 1216 3126
intro 3127
dne 3128
mp 2306 3123 3129
intro 3130
mp 2277 1216 1216
intro 3132
intro 3133
mp 2308 1216 3134
intro 3135
dne 3136
mp 2277 3131 3137
intro 3138
mp 2309 3139 1216
mp 2442 1216 3140
intro 3141
gen 3142
mp 2311 1216 3143
intro 3144
dne 3145
mp 2404 1216 3146
intro 3147
gen 3148
mp 2314 2374 3149
intro 3150
dne 3151
intro 3152
mp 736 1216 1216
intro 3154
intro 3155
mp 927 1216 3156
intro 3157
dne 3158
mp 736 3153 3159
intro 3160
mp 926 1216 1216
intro 3162
intro 3163
mp 927 1216 3164
intro 3165
dne 3166
mp 926 3161 3167
intro 3168
mp 928 1216 1216
intro 3170
intro 3171
mp 930 1216 3172
intro 3173
dne 3174
mp 928 3169 3175
intro 3176
mp 232 1216 1216
intro 3178
intro 3179
mp 930 1216 3180
intro 3181
dne 3182
mp 232 3177 3183
intro 3184
mp 931 3185 1216
mp 2289 1216 3186
intro 3187
gen 3188
mp 933 1216 3189
intro 3190
dne 3191
mp 2251 1216 3192
intro 3193
gen 3194
mp 936 1216 3195
intro 3196
dne 3197
intro 3198
gen 3199
gen 3200
mp 970 2224 3201
intro 3202
= 51 225
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 223 3208
imp 3209 89
= 51 244
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 242 3215
imp 3216 89
= 51 901
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 900 3222
imp 3223 89
imp 3217 3224
imp 236 3225
all 3226
all 3227
imp 3210 89
imp 3228 3229
imp 3230 89
imp 3231 89
imp 3210 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
spec 921 51 1216
* 51 51
s 3239
= 217 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 51
= 51 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
* 168 51
s 3254
= 7 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 5
= 51 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
* 256 51
s 3269
= 896 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 894
= 51 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
imp 3268 3283
imp 236 3284
all 3285
all 3286
imp 3253 89
imp 3287 3288
imp 3289 89
imp 3290 89
imp 3253 3291
imp 3292 89
spec 3235 51 1216
+ 216 0
= 3295 3240
spec 3242 0 1216
= 3295 1
+ 51 51
= 1 3240
= 3240 1
= 1 3299
= 3299 1
+ 51 0
s 3304
= 3305 193
add0 51
law 3307
refl 3305
law 3309
subst 3306 3304 51 3308 3310
addS 51 0
law 3312
subst 3303 3305 216 3311 3313
refl 3299
law 3315
subst 3302 3299 216 3314 3316
= 3240 193
spec 56 51 1216
refl 3240
law 3320
subst 3318 3239 51 3319 3321
subst 3301 216 3299 3317 3322
subst 3300 3240 3299 3323 3321
+ 3299 0
add0 3299
law 3326
+ 1 0
= 3295 3328
refl 3295
law 3330
subst 3329 216 3299 3317 3331
subst 3298 3325 3299 3327 3332
subst 3298 3299 3240 3324 3333
mp 3296 3297 3334
intro 3335
mp 3244 1216 3336
* 0 3240
+ 3338 51
= 51 3339
spec 3248 0 1216
= 1 3339
= 3339 1
+ 0 51
spec 3 51 1216
+ 1 51
= 3339 3346
= 3338 1
* 0 3299
spec 49 3299 1216
= 3338 48
refl 3338
law 3352
subst 3351 3240 3299 3323 3353
subst 3348 3349 0 3350 3354
refl 3339
law 3356
subst 3347 3338 0 3355 3357
subst 3343 3344 51 3345 3358
subst 3342 3339 51 3359 3357
mp 3340 3341 3360
intro 3361
mp 3250 3337 3362
intro 3363
mp 3253 1216 3364
= 169 17
imp 3366 89
all 3367
imp 3368 89
spec 181 5 1216
= 2 17
imp 3371 89
all 3372
imp 3373 89
= 722 0
imp 3375 89
all 3376
imp 3377 89
imp 97 2615
imp 3378 3379
= 619 17
imp 3381 89
all 3382
imp 3383 89
= 619 5
imp 3385 89
all 3386
imp 3387 89
imp 108 3388
imp 3384 3389
all 3390
spec 125 6 1216
spec 3391 0 3392
spec 3380 5 3393
mp 236 3394 1216
spec 97 5 1216
mp 3374 3395 3396
mp 3369 3370 3397
intro 3398
dne 3399
intro 3400
intro 3401
gen 3402
gen 3403
mp 3287 1216 3404
mp 3253 3405 3364
intro 3406
mp 3290 3365 3407
intro 3408
mp 3293 3294 3409
intro 3410
mp 3237 3238 3411
intro 3412
mp 923 3203 3413
intro 3414
imp 853 2059
imp 3416 89
imp 3417 89
imp 232 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 891 3429
all 3430
* 5 569
s 3432
+ 3433 1
= 3434 258
imp 3435 89
all 3436
imp 3437 89
+ 263 3432
= 127 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 251 3446
imp 236 3447
all 3448
all 3449
imp 3450 2088
imp 3451 89
imp 3452 89
imp 232 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
ind 891
spec 3462 51 1216
spec 287 1 1216
mp 287 3466 3467
intro 3468
mp 3464 3465 3469
* 5 747
s 3471
+ 3472 1
= 3473 258
imp 3474 89
all 3475
imp 3476 89
+ 263 3471
= 127 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3477 3483
imp 3484 89
imp 251 3485
imp 2111 3486
all 3487
all 3488
imp 3489 2131
imp 3490 89
imp 3491 89
imp 232 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
* 1 17
spec 3501 3504 1216
imp 2150 3486
all 3506
all 3507
imp 3508 2169
imp 3509 89
imp 3510 89
imp 232 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
* 112 569
s 3520
+ 3521 1
= 3522 2117
imp 3523 89
all 3524
imp 3525 89
+ 2122 3520
= 17 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3526 3532
imp 3533 89
imp 3534 89
imp 3489 3535
imp 3536 89
imp 3537 89
imp 232 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3519 3546
* 5 780
s 3548
+ 3549 1
= 3550 258
imp 3551 89
all 3552
imp 3553 89
+ 263 3548
= 127 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 251 3562
imp 740 3563
all 3564
all 3565
imp 3566 834
imp 3567 89
imp 3568 89
imp 232 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 850 3563
all 3578
all 3579
* 112 576
s 3581
+ 3582 1
= 3583 859
imp 3584 89
all 3585
imp 3586 89
+ 864 3581
= 17 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3587 3593
imp 3594 89
imp 3595 89
imp 3580 3596
imp 3597 89
imp 3598 89
imp 232 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3577 3607
all 3608
spec 887 17 1216
spec 3609 5 3610
spec 3547 1 3611
mp 845 3612 1216
mp 884 3505 3613
intro 3614
mp 3503 1216 3615
intro 3616
gen 3617
mp 890 1216 3618
intro 3619
dne 3620
intro 3621
gen 3622
mp 3431 3470 3623
gen 3624
mp 893 3415 3625
intro 3626
* 127 569
s 3628
+ 3629 1
= 3630 2117
imp 3631 89
all 3632
imp 3633 89
+ 2122 3628
= 17 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
imp 3642 89
imp 3489 3643
imp 3644 89
imp 3645 89
imp 232 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 2255 3563
all 3655
all 3656
* 252 576
s 3658
+ 3659 1
= 3660 2264
imp 3661 89
all 3662
imp 3663 89
+ 2269 3658
= 17 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3671 89
imp 3672 89
imp 3657 3673
imp 3674 89
imp 3675 89
imp 232 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3672 2307
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
* 17 127
spec 2347 3692 2373
* 5 1014
s 3694
+ 3695 1
= 3696 258
imp 3697 89
all 3698
imp 3699 89
+ 263 3694
= 127 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
imp 251 3708
imp 2334 3709
all 3710
all 3711
* 569 747
s 3713
+ 3714 1
= 3715 2317
imp 3716 89
all 3717
imp 3718 89
+ 2322 3713
= 17 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3719 3725
imp 3726 89
imp 3727 89
imp 3712 3728
imp 3729 89
imp 3730 89
imp 232 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
* 5 1253
s 3740
+ 3741 1
= 3742 258
imp 3743 89
all 3744
imp 3745 89
+ 263 3740
= 127 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3746 3752
imp 3753 89
imp 251 3754
imp 2408 3755
all 3756
all 3757
* 576 780
s 3759
+ 3760 1
= 3761 2417
imp 3762 89
all 3763
imp 3764 89
+ 2422 3759
= 17 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
imp 3773 89
imp 3758 3774
imp 3775 89
imp 3776 89
imp 232 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
= 252 3701
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3700 3790
imp 3791 89
imp 2456 3792
imp 2334 3793
all 3794
all 3795
= 112 3720
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3719 3801
imp 3802 89
imp 3803 89
imp 3796 3804
imp 3805 89
imp 3806 89
imp 2449 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
spec 3783 5 1216
spec 3810 1 1216
= 3550 2550
imp 3815 89
all 3816
imp 3817 89
+ 2555 3548
= 569 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
* 1 747
spec 2606 3827 2610
mp 2568 3828 2623
= 3696 2576
imp 3830 89
all 3831
imp 3832 89
+ 2581 3694
= 576 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3833 3839
imp 3840 89
imp 2643 3841
imp 2628 3842
= 3742 2662
imp 3844 89
all 3845
imp 3846 89
+ 2667 3740
= 747 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3847 3853
imp 3854 89
imp 756 3855
imp 1018 3856
all 3857
spec 3858 5 1216
spec 3843 1 3859
mp 1070 3860 1216
mp 2302 3861 2848
mp 3826 3829 3862
intro 3863
mp 1070 3864 2871
mp 3562 1216 3865
intro 3866
* 17 1014
s 3868
+ 3869 1
= 3870 2880
imp 3871 89
all 3872
imp 3873 89
+ 2885 3868
= 252 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3874 3880
imp 3881 89
= 3696 2901
imp 3883 89
all 3884
imp 3885 89
+ 2906 3694
= 252 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3886 3892
imp 3893 89
subst 3894 569 1 3102 1216
subst 3882 576 5 2897 3895
mp 3562 1216 3896
intro 3897
mp 2548 3867 3898
intro 3899
dne 3900
intro 3901
intro 3902
gen 3903
gen 3904
mp 3657 1216 3905
mp 3672 3906 1216
intro 3907
mp 3675 2546 3908
intro 3909
mp 3678 3814 3910
intro 3911
mp 3812 3813 3912
intro 3913
intro 3914
mp 3685 1216 3126
intro 3916
dne 3917
mp 2306 3915 3918
intro 3919
mp 3672 1216 1216
intro 3921
intro 3922
mp 3685 1216 3923
intro 3924
dne 3925
mp 3672 3920 3926
intro 3927
mp 3686 3928 1216
mp 3785 1216 3929
intro 3930
gen 3931
mp 3688 1216 3932
intro 3933
dne 3934
mp 3739 1216 3935
intro 3936
gen 3937
mp 3691 3693 3938
intro 3939
dne 3940
intro 3941
mp 835 1216 3156
intro 3943
dne 3944
mp 736 3942 3945
intro 3946
mp 833 1216 1216
intro 3948
intro 3949
mp 835 1216 3950
intro 3951
dne 3952
mp 833 3947 3953
intro 3954
mp 836 1216 1216
intro 3956
intro 3957
mp 838 1216 3958
intro 3959
dne 3960
mp 836 3955 3961
intro 3962
mp 838 1216 3180
intro 3964
dne 3965
mp 232 3963 3966
intro 3967
mp 839 3968 1216
mp 3684 1216 3969
intro 3970
gen 3971
mp 841 1216 3972
intro 3973
dne 3974
mp 3654 1216 3975
intro 3976
gen 3977
mp 844 1216 3978
intro 3979
dne 3980
intro 3981
gen 3982
gen 3983
gen 3984
mp 888 3627 3985
intro 3986
* 356 576
s 3988
= 7 3989
imp 3990 89
all 3991
imp 3992 89
* 1 3989
+ 3994 5
= 747 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3993 4000
imp 4001 89
imp 4002 89
all 4003
imp 789 89
all 4005
imp 4006 89
= 1014 244
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 242 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
all 4017
spec 393 569 1216
spec 4018 252 4019
spec 4007 5 4020
= 169 3989
imp 4022 89
all 4023
imp 4024 89
+ 3994 17
= 747 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4025 4031
imp 4032 89
* 618 747
s 4034
= 7 4035
imp 4036 89
all 4037
imp 4038 89
* 1 4035
+ 4040 5
= 780 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4039 4046
imp 4047 89
= 169 441
imp 4049 89
all 4050
imp 4051 89
* 1 441
+ 4053 17
= 569 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4052 4059
imp 4060 89
= 7 441
imp 4062 89
all 4063
imp 4064 89
+ 4053 5
= 569 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
* 618 569
s 4074
= 169 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 17
= 576 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
= 7 4075
imp 4089 89
all 4090
imp 4091 89
+ 4080 5
= 576 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4092 4098
imp 4099 89
imp 4100 104
imp 4088 4101
* 620 576
s 4103
= 169 4104
imp 4105 89
all 4106
imp 4107 89
* 1 4104
+ 4109 17
= 747 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4108 4115
imp 4116 89
= 7 4104
imp 4118 89
all 4119
imp 4120 89
+ 4109 5
= 747 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4121 4127
imp 4128 89
imp 4129 104
imp 4117 4130
all 4131
* 356 747
s 4133
= 169 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 17
= 780 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
= 7 4134
imp 4148 89
all 4149
imp 4150 89
+ 4139 5
= 780 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4151 4157
imp 4158 89
imp 4159 104
imp 4147 4160
all 4161
all 4162
= 1014 519
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 517 4168
imp 4169 89
= 1014 674
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 673 4175
imp 4176 89
imp 4177 104
imp 4170 4178
all 4179
all 4180
all 4181
spec 687 252 1216
spec 4182 127 4183
spec 4163 17 4184
spec 4132 1 4185
spec 4102 5 4186
= 722 127
imp 4188 89
all 4189
imp 4190 89
= 619 252
imp 4192 89
all 4193
imp 4194 89
imp 4048 4100
imp 4195 4196
imp 740 2716
all 4198
spec 4199 17 1216
spec 4197 1 4200
mp 4191 4201 1216
mp 4002 4202 1216
mp 4073 4187 4203
mp 4061 4204 1216
subst 4048 1 5 4205 1216
mp 4033 1216 4206
intro 4207
gen 4208
mp 4004 4021 4209
intro 4210
dne 4211
intro 4212
intro 4213
intro 4214
gen 4215
gen 4216
gen 4217
gen 4218
gen 4219
gen 4220
gen 4221
mp 814 3987 4222
intro 4223
imp 421 341
imp 302 4225
all 4226
+ 252 17
+ 4228 1
= 4229 5
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
imp 4236 89
imp 302 4237
imp 4238 89
imp 4239 89
all 4240
+ 569 112
+ 4242 1
= 4243 5
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 344 4248
imp 4249 89
imp 4250 89
imp 302 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
spec 354 113 1216
spec 4256 5 4257
= 619 2155
imp 4259 89
all 4260
imp 4261 89
+ 2160 127
= 17 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 789 251
imp 2150 4271
all 4272
all 4273
imp 4274 89
imp 4270 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 756 707
imp 740 4284
all 4285
all 4286
imp 4287 89
all 4288
+ 252 1
= 4290 5
imp 4291 89
all 4292
imp 4293 89
= 8 252
imp 4295 89
all 4296
imp 4297 89
imp 4298 341
imp 302 4299
all 4300
+ 569 1
= 4302 5
imp 4303 89
all 4304
imp 4305 89
imp 789 707
imp 2150 4307
all 4308
all 4309
imp 4310 89
all 4311
imp 4312 89
imp 4306 4313
imp 4301 4314
imp 302 4315
+ 576 1
= 4317 5
imp 4318 89
all 4319
imp 4320 89
imp 2715 707
imp 568 4322
all 4323
all 4324
imp 4325 89
all 4326
imp 4327 89
imp 4321 4328
imp 344 4329
imp 302 4330
all 4331
+ 747 1
= 4333 5
imp 4334 89
all 4335
imp 4336 89
= 1253 578
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 575 4342
imp 4343 89
imp 4344 707
imp 568 4345
all 4346
all 4347
imp 4348 89
all 4349
imp 4350 89
imp 4337 4351
imp 344 4352
imp 302 4353
all 4354
all 4355
spec 720 127 1216
spec 4356 112 4357
spec 4332 17 4358
spec 4316 1 4359
mp 302 4360 1216
mp 4227 4361 1216
= 4290 4228
imp 4363 89
all 4364
imp 4365 89
= 4302 4242
imp 4367 89
all 4368
imp 4369 89
imp 4247 4306
imp 4370 4371
= 4317 17
imp 4373 89
all 4374
imp 4375 89
imp 108 4321
imp 4376 4377
all 4378
+ 127 5
spec 125 127 1216
spec 4379 4380 4381
spec 4372 1 4382
= 4380 4380
spec 4364 5 1216
refl 4380
law 4386
mp 4384 4385 4387
intro 4388
mp 4366 4383 4389
mp 4233 4390 1216
mp 4294 4362 4391
imp 2715 251
imp 1070 4393
all 4394
all 4395
imp 4396 89
imp 1089 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
= 619 2182
imp 4406 89
all 4407
imp 4408 89
* 1 2182
+ 4410 127
= 5 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4409 4416
imp 4417 89
= 127 2295
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 2293 4423
imp 4424 89
= 112 2295
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 2293 4430
imp 4431 89
imp 4425 4432
imp 2150 4433
all 4434
all 4435
imp 4436 89
imp 4418 4437
imp 4438 89
imp 4439 89
all 4440
imp 4298 473
imp 302 4442
all 4443
= 8 569
imp 4445 89
all 4446
imp 4447 89
imp 4448 554
imp 302 4449
all 4450
* 846 127
s 4452
= 169 4453
imp 4454 89
all 4455
imp 4456 89
* 1 4453
+ 4458 17
= 5 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4457 4464
imp 4465 89
= 252 578
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 575 4471
imp 4472 89
imp 4473 592
imp 1070 4474
all 4475
all 4476
imp 4477 89
imp 4466 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 337 4483
imp 4451 4484
imp 550 4485
imp 337 425
imp 302 4487
all 4488
= 5 4054
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4052 4494
imp 4495 89
= 569 749
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 746 4501
imp 4502 89
= 112 749
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 746 4508
imp 4509 89
imp 4503 4510
imp 568 4511
all 4512
all 4513
imp 4514 89
imp 4496 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 421 4520
imp 4489 4521
imp 417 4522
all 4523
spec 608 1 1216
spec 607 5 4525
spec 4524 112 4526
spec 4486 17 4527
mp 298 4528 1216
mp 4444 4529 1216
= 4243 17
imp 4531 89
all 4532
imp 4533 89
= 113 4242
imp 4535 89
all 4536
imp 4537 89
+ 576 127
= 128 4539
imp 4540 89
all 4541
imp 4542 89
+ 4539 1
= 4544 5
imp 4545 89
all 4546
imp 4547 89
imp 4548 692
imp 4543 4549
= 4290 17
imp 4551 89
all 4552
imp 4553 89
imp 108 4294
imp 4554 4555
all 4556
spec 125 17 1216
spec 4557 4228 4558
spec 4550 5 4559
+ 17 252
= 4561 4228
spec 4536 252 1216
+ 1 112
= 113 4564
spec 15 17 1216
spec 4565 252 4566
mp 4562 4563 4567
intro 4568
mp 4538 4560 4569
mp 4534 4570 1216
mp 117 4530 4571
imp 2738 251
imp 982 4573
all 4574
all 4575
imp 4576 89
imp 1304 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
spec 4583 1 1216
imp 789 4432
imp 2150 4587
all 4588
all 4589
imp 4590 89
imp 4418 4591
imp 4592 89
spec 4400 17 1216
mp 4418 1216 1216
= 722 747
imp 4596 89
all 4597
imp 4598 89
= 252 2636
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 2634 4604
imp 4605 89
= 127 2636
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 2634 4611
imp 4612 89
imp 4606 4613
imp 4599 4614
= 252 749
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 746 4620
imp 4621 89
imp 4503 4622
imp 982 4623
all 4624
spec 4625 5 1216
spec 4615 1 4626
mp 2150 4627 1216
* 356 780
s 4629
= 7 4630
imp 4631 89
all 4632
imp 4633 89
* 1 4630
+ 4635 5
= 1014 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4634 4641
imp 4642 89
imp 4643 4606
imp 4599 4644
imp 2738 4503
imp 982 4646
all 4647
spec 4648 5 1216
spec 4645 1 4649
mp 2150 4650 1216
mp 789 4651 1216
mp 4425 4628 4652
intro 4653
intro 4654
gen 4655
gen 4656
mp 4590 4595 4657
intro 4658
mp 4593 4594 4659
intro 4660
mp 4402 4586 4661
intro 4662
intro 4663
mp 4436 1216 1216
intro 4665
intro 4666
mp 4438 1216 4667
intro 4668
dne 4669
mp 4436 4664 4670
intro 4671
intro 4595
intro 4673
mp 4438 1216 4674
intro 4675
dne 4676
mp 4418 4672 4677
intro 4678
mp 4439 4679 1216
mp 4585 1216 4680
intro 4681
gen 4682
mp 4441 4572 4683
intro 4684
dne 4685
mp 4405 1216 4686
intro 4687
gen 4688
mp 4289 4392 4689
intro 4690
dne 4691
intro 4692
mp 4233 1216 1216
intro 4694
intro 4695
mp 4235 1216 4696
intro 4697
dne 4698
mp 4233 4693 4699
intro 4700
mp 4227 1216 1216
intro 4702
intro 4703
mp 4235 1216 4704
intro 4705
dne 4706
mp 4227 4701 4707
intro 4708
mp 4236 1216 1216
intro 4710
intro 4711
mp 4238 1216 4712
intro 4713
dne 4714
mp 4236 4709 4715
intro 4716
mp 302 1216 1216
intro 4718
intro 4719
mp 4238 1216 4720
intro 4721
dne 4722
mp 302 4717 4723
intro 4724
mp 4239 4725 1216
mp 4283 1216 4726
intro 4727
gen 4728
mp 4241 4258 4729
intro 4730
dne 4731
gen 4732
gen 4733
gen 4734
gen 4735
mp 773 4224 4736
intro 4737
= 169 127
imp 4739 89
all 4740
imp 4741 89
imp 756 4432
imp 4742 4743
all 4744
all 4745
imp 4746 89
all 4747
imp 4748 89
imp 337 4749
all 4750
= 25 17
imp 4752 89
all 4753
imp 4754 89
spec 4750 5 1216
spec 92 5 1216
mp 4755 4756 4757
intro 4758
= 169 618
imp 4760 89
all 4761
imp 4762 89
imp 4763 4743
all 4764
all 4765
imp 4766 89
all 4767
imp 4768 89
imp 480 4769
imp 4750 4770
all 4771
imp 236 708
all 4773
all 4774
imp 4775 89
all 4776
imp 4777 89
imp 3374 4778
ind 4750
= 0 244
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 242 4785
imp 4786 89
imp 2302 4787
imp 236 4788
all 4789
all 4790
spec 4776 0 1216
mp 4791 4792 3404
intro 4793
intro 4794
mp 4779 4780 4795
mp 337 1216 1216
= 169 620
imp 4798 89
all 4799
imp 4800 89
imp 789 592
imp 4801 4802
all 4803
all 4804
imp 4805 89
all 4806
imp 4807 89
imp 2643 89
all 4809
imp 756 89
all 4811
imp 4812 89
= 780 244
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 242 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
all 4823
spec 393 252 1216
spec 4824 127 4825
spec 4813 5 4826
imp 2715 4510
imp 850 4828
all 4829
all 4830
imp 4831 89
all 4832
imp 4833 89
* 618 252
s 4835
= 169 4836
imp 4837 89
all 4838
imp 4839 89
* 1 4836
+ 4841 17
= 5 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4840 4847
imp 4848 89
imp 4622 4510
imp 740 4850
all 4851
all 4852
imp 4853 89
imp 4849 4854
imp 4855 89
imp 4856 89
all 4857
= 289 252
imp 4859 89
all 4860
imp 4861 89
= 59 569
imp 4863 89
all 4864
imp 4865 89
imp 4298 4866
imp 302 4867
all 4868
* 620 569
s 4870
= 169 4871
imp 4872 89
all 4873
imp 4874 89
* 1 4871
+ 4876 17
= 5 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4875 4882
imp 4883 89
= 569 782
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 779 4889
imp 4890 89
= 112 782
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 779 4896
imp 4897 89
imp 4891 4898
imp 2150 4899
all 4900
all 4901
imp 4902 89
imp 4884 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4298 4908
imp 4869 4909
imp 4862 4910
= 59 576
imp 4912 89
all 4913
imp 4914 89
imp 337 4915
imp 302 4916
all 4917
= 5 4026
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4025 4923
imp 4924 89
= 576 2708
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 2706 4930
imp 4931 89
= 112 2708
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 2706 4937
imp 4938 89
imp 4932 4939
imp 568 4940
all 4941
all 4942
imp 4943 89
imp 4925 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4448 4949
imp 4918 4950
imp 978 4951
all 4952
= 747 578
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 575 4958
imp 4959 89
imp 4960 592
imp 568 4961
all 4962
all 4963
imp 4964 89
imp 564 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 337 4970
imp 557 4971
imp 550 4972
all 4973
all 4974
spec 608 5 1216
spec 4975 112 4976
spec 4953 17 4977
spec 4911 1 4978
mp 417 4979 1216
= 8 576
imp 4981 89
all 4982
imp 4983 89
imp 4984 4866
imp 302 4985
spec 4986 1 1216
mp 302 4987 1216
= 128 569
imp 4989 89
all 4990
imp 4991 89
= 25 252
imp 4993 89
all 4994
imp 4995 89
imp 4294 108
imp 4996 4997
spec 125 1 1216
spec 124 112 4999
spec 4998 252 5000
mp 421 5001 1216
mp 4992 5002 1216
mp 4448 4988 5003
intro 5004
intro 5005
gen 5006
mp 428 4980 5007
= 4317 127
imp 5009 89
all 5010
imp 5011 89
imp 4337 108
imp 2855 5013
spec 124 569 4999
spec 5014 112 5015
* 618 576
s 5017
= 7 5018
imp 5019 89
all 5020
imp 5021 89
* 1 5018
+ 5023 5
= 747 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5022 5029
imp 5030 89
= 8 747
imp 5032 89
all 5033
imp 5034 89
imp 5031 5035
= 8 780
imp 5037 89
all 5038
imp 5039 89
imp 789 5040
all 5041
= 8 1014
imp 5043 89
all 5044
imp 5045 89
imp 4014 5046
all 5047
all 5048
spec 613 569 1216
spec 5049 252 5050
spec 5042 17 5051
spec 5036 1 5052
mp 2643 5053 1216
mp 4984 5016 5054
mp 5012 5055 1216
mp 421 5008 5056
imp 2738 4898
imp 2111 5058
all 5059
all 5060
imp 5061 89
all 5062
imp 5063 89
spec 5062 1 1216
= 5 252
imp 5066 89
= 722 576
imp 5068 89
all 5069
imp 5070 89
= 569 4152
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 4151 5076
imp 5077 89
= 127 4152
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 4151 5083
imp 5084 89
imp 5078 5085
imp 5071 5086
= 252 2708
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 2706 5092
imp 5093 89
imp 4932 5094
imp 1070 5095
all 5096
spec 5097 5 1216
spec 5087 1 5098
mp 740 5099 1216
* 356 1014
s 5101
= 7 5102
imp 5103 89
all 5104
imp 5105 89
* 1 5102
+ 5107 5
= 1253 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5106 5113
imp 5114 89
imp 5115 5078
imp 5071 5116
imp 2762 4932
imp 1070 5118
all 5119
spec 5120 5 1216
spec 5117 1 5121
mp 740 5122 1216
mp 2715 5123 1216
mp 4622 5100 5124
intro 5125
= 25 569
imp 5127 89
all 5128
imp 5129 89
spec 2859 252 2860
spec 2866 252 2867
mp 850 5132 1216
mp 5130 5131 5133
mp 5067 5134 1216
mp 740 5126 5135
mp 4510 1216 5136
intro 5137
* 6 747
s 5139
= 169 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 17
= 127 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
subst 2894 5 252 1216 2896
* 846 780
s 5155
= 7 5156
imp 5157 89
all 5158
imp 5159 89
* 1 5156
+ 5161 5
= 1014 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5160 5167
imp 5168 89
* 986 747
s 5170
= 7 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 5
= 127 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
= 619 5156
imp 5185 89
all 5186
imp 5187 89
+ 5161 127
= 1014 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
* 986 1014
s 5197
= 1074 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 252
= 1253 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
= 7 5198
imp 5212 89
all 5213
imp 5214 89
+ 5203 5
= 1253 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
= 127 1
imp 5223 5224
imp 5211 5225
* 1039 1253
s 5227
= 169 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 17
= 1426 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
= 7 5228
imp 5242 89
all 5243
imp 5244 89
+ 5233 5
= 1426 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5245 5251
imp 5252 89
imp 5253 104
imp 5241 5254
all 5255
* 356 1426
s 5257
= 169 5258
imp 5259 89
all 5260
imp 5261 89
* 1 5258
+ 5263 17
= 1597 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
= 7 5258
imp 5272 89
all 5273
imp 5274 89
+ 5263 5
= 1597 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5275 5281
imp 5282 89
imp 5283 104
imp 5271 5284
all 5285
all 5286
= 1768 519
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 517 5292
imp 5293 89
= 1768 674
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 673 5299
imp 5300 89
imp 5301 104
imp 5294 5302
all 5303
all 5304
all 5305
spec 687 780 1216
spec 5306 747 5307
spec 5287 252 5308
spec 5256 112 5309
spec 5226 1 5310
mp 5196 5311 1216
mp 5169 5312 1216
subst 5184 112 1 5313 1216
intro 5314
* 6 1014
s 5316
= 169 5317
imp 5318 89
all 5319
imp 5320 89
* 1 5317
+ 5322 17
= 1253 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5321 5328
imp 5329 89
= 1 569
refl 252
law 5332
subst 5331 252 5 5154 5333
subst 5330 5 252 5334 1216
mp 5169 5315 5335
subst 5153 252 5 5154 5336
mp 4510 1216 5337
intro 5338
mp 5067 5138 5339
intro 5340
dne 5341
intro 5342
intro 5343
gen 5344
gen 5345
mp 4831 5065 5346
intro 5347
intro 5348
mp 4853 1216 1216
intro 5350
intro 5351
mp 4855 1216 5352
intro 5353
dne 5354
mp 4853 5349 5355
intro 5356
mp 4849 1216 1216
intro 5358
intro 5359
mp 4855 1216 5360
intro 5361
dne 5362
mp 4849 5357 5363
intro 5364
mp 4856 5365 1216
mp 5064 1216 5366
intro 5367
gen 5368
mp 4858 5057 5369
intro 5370
dne 5371
mp 4834 1216 5372
intro 5373
gen 5374
mp 4810 4827 5375
intro 5376
dne 5377
mp 4808 1216 5378
intro 5379
gen 5380
mp 4748 4797 5381
intro 5382
dne 5383
intro 5384
= 25 168
imp 5386 89
all 5387
imp 5388 89
imp 186 108
imp 5389 5390
spec 124 193 4999
spec 5391 17 5392
spec 102 1 1216
mp 102 5393 5394
mp 480 5395 1216
mp 337 5385 5396
intro 5397
intro 5398
gen 5399
mp 4772 4796 5400
mp 4751 4759 5401
intro 5402
intro 5403
intro 5404
gen 5405
gen 5406
gen 5407
gen 5408
mp 721 4738 5409
intro 5410
+ 527 5
= 5412 252
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 673 5417
imp 5418 89
+ 527 17
= 5420 252
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 517 5425
imp 5426 89
= 722 4836
imp 5428 89
all 5429
imp 5430 89
* 4836 1
+ 5432 112
= 5433 569
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5431 5438
imp 5439 89
= 7 4836
imp 5441 89
all 5442
imp 5443 89
+ 5432 5
= 5445 569
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5452 2856
imp 5440 5453
* 4871 1
+ 5455 17
= 5456 576
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 4875 5461
imp 5462 89
= 7 4871
imp 5464 89
all 5465
imp 5466 89
+ 5455 5
= 5468 576
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5467 5473
imp 5474 89
imp 5475 104
imp 5463 5476
all 5477
= 644 747
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 643 5483
imp 5484 89
= 362 747
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 360 5490
imp 5491 89
imp 5492 104
imp 5485 5493
all 5494
all 5495
spec 663 127 1216
spec 5496 237 5497
spec 5478 5 5498
spec 5454 1 5499
+ 4841 5
= 569 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5444 5506
imp 5507 89
imp 5508 5452
* 571 1
+ 5510 5
= 5511 576
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 575 5516
imp 5517 89
imp 585 5518
all 5519
= 747 244
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 242 5525
imp 5526 89
= 376 747
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 242 5532
imp 5533 89
imp 5527 5534
all 5535
all 5536
spec 668 127 1216
spec 5537 112 5538
spec 5520 17 5539
spec 5509 5 5540
mp 526 5541 1216
mp 5427 5500 5542
spec 5509 1 5540
mp 681 5544 1216
mp 5419 5543 5545
intro 5546
intro 5547
gen 5548
gen 5549
gen 5550
gen 5551
gen 5552
mp 688 5411 5553
intro 5554
mp 242 1216 1216
intro 5556
intro 5557
mp 250 1216 5558
intro 5559
dne 5560
mp 242 1216 5561
mp 248 1216 1216
intro 5563
intro 5564
mp 250 1216 5565
intro 5566
dne 5567
spec 5422 1 1216
* 485 5
+ 5570 17
= 5571 1
= 1 252
refl 127
law 5574
subst 5573 127 244 1216 5575
= 5571 42
= 527 518
spec 66 238 1216
spec 5578 1 5579
refl 376
law 5581
subst 5577 375 243 5580 5582
subst 5572 244 127 5576 5583
mp 377 5569 5584
intro 5585
mp 5424 1216 5586
intro 5587
gen 5588
mp 247 5568 5589
intro 5590
dne 5591
mp 380 5562 5592
intro 5593
intro 5594
gen 5595
gen 5596
gen 5597
gen 5598
mp 669 5555 5599
intro 5600
imp 630 89
all 5602
= 112 17
+ 625 17
= 626 5605
+ 1 127
= 5607 4564
= 127 112
imp 5608 5609
+ 1 252
= 5611 13
= 252 5
imp 5612 5613
all 5614
spec 46 112 1216
spec 5615 17 5616
spec 5610 625 5617
* 620 17
+ 5619 127
= 5620 1
= 569 1
* 620 1
+ 5623 112
+ 5619 112
= 5624 5625
imp 337 2856
imp 121 5627
spec 214 5 1216
spec 5628 1 5629
= 722 620
imp 5631 89
all 5632
imp 5633 89
= 619 846
imp 5635 89
all 5636
imp 5637 89
+ 2154 112
= 5639 569
+ 5623 127
= 5641 569
imp 5642 204
imp 5640 5643
imp 5638 5644
= 1074 986
imp 5646 89
all 5647
imp 5648 89
+ 1075 127
= 5650 576
* 846 1
+ 5652 252
= 5653 576
imp 5654 204
imp 5651 5655
imp 5649 5656
all 5657
= 1038 1039
imp 5659 89
all 5660
imp 5661 89
+ 987 252
= 5663 747
* 986 1
+ 5665 17
= 5666 747
imp 5667 204
imp 5664 5668
imp 5662 5669
all 5670
all 5671
= 619 1262
imp 5673 89
all 5674
imp 5675 89
+ 1040 112
= 5677 780
* 1039 1
+ 5679 17
= 5680 780
imp 5681 204
imp 5678 5682
imp 5676 5683
all 5684
all 5685
all 5686
= 626 1014
= 629 1014
imp 5689 204
imp 5688 5690
imp 624 5691
all 5692
all 5693
all 5694
all 5695
spec 638 252 1216
spec 5696 127 5697
spec 5687 17 5698
spec 5672 112 5699
spec 5658 1 5700
spec 5645 5 5701
mp 5634 5702 1216
mp 630 5703 1216
mp 627 5704 1216
mp 108 5630 5705
= 1074 846
imp 5707 89
all 5708
imp 5709 89
= 5620 569
= 5624 569
imp 5712 337
imp 5711 5713
imp 5710 5714
= 1038 986
imp 5716 89
all 5717
imp 5718 89
+ 1075 252
= 5720 576
+ 5652 127
= 5722 576
imp 5723 204
imp 5721 5724
imp 5719 5725
all 5726
= 1261 1039
imp 5728 89
all 5729
imp 5730 89
+ 987 569
= 5732 747
imp 5733 5668
imp 5731 5734
all 5735
all 5736
spec 5687 112 5698
spec 5737 17 5738
spec 5727 5 5739
spec 5715 1 5740
mp 624 5741 1216
mp 627 5742 1216
mp 630 5743 1216
mp 204 5706 5744
subst 2894 5 1 5745 2896
refl 1
law 5747
subst 1157 1 5 5746 5748
refl 5605
law 5750
subst 5626 5 1 5749 5751
= 1 5639
refl 629
law 5754
subst 5753 629 252 1216 5755
subst 5622 629 5605 5752 5756
subst 5621 252 5605 5757 1216
mp 5606 5618 5758
mp 5604 1216 5759
intro 5760
gen 5761
mp 5603 1216 5762
intro 5763
dne 5764
mp 37 1216 5765
intro 5766
gen 5767
mp 647 1216 5768
intro 5769
dne 5770
intro 5771
mp 655 1216 1216
intro 5773
intro 5774
mp 657 1216 5775
intro 5776
dne 5777
mp 655 5772 5778
intro 5779
mp 360 1216 1216
intro 5781
intro 5782
mp 657 1216 5783
intro 5784
dne 5785
mp 360 5780 5786
intro 5787
mp 658 5788 1216
intro 5789
mp 648 1216 1216
intro 5791
intro 5792
mp 650 1216 5793
intro 5794
dne 5795
mp 648 5790 5796
intro 5797
mp 643 1216 1216
intro 5799
intro 5800
mp 650 1216 5801
intro 5802
dne 5803
mp 643 5798 5804
intro 5805
mp 651 5806 1216
intro 5807
intro 5808
gen 5809
gen 5810
gen 5811
gen 5812
mp 664 5601 5813
intro 5814
s 5620
+ 5816 1
= 5817 5620
imp 5818 89
all 5819
imp 5820 89
spec 181 626 1216
+ 5639 1
= 5823 5620
imp 5824 89
all 5825
imp 5826 89
= 5817 5639
imp 5828 89
all 5829
imp 5830 89
* 846 112
+ 5832 252
s 5833
+ 5834 1
* 846 17
+ 5836 127
= 5835 5837
imp 5838 89
all 5839
imp 5840 89
+ 5837 1
= 5842 5
imp 5843 89
all 5844
imp 5845 89
= 5835 5
imp 5847 89
all 5848
imp 5849 89
imp 5846 5850
imp 5841 5851
* 986 127
+ 5853 569
s 5854
+ 5855 1
= 5856 17
imp 5857 89
all 5858
imp 5859 89
= 5856 5
imp 5861 89
all 5862
imp 5863 89
imp 108 5864
imp 5860 5865
all 5866
s 626
spec 125 5868 1216
spec 5867 629 5869
spec 5852 626 5870
+ 5619 620
+ 5872 1
= 5873 5639
imp 5874 89
all 5875
imp 5876 89
= 5817 5872
imp 5878 89
all 5879
imp 5880 89
+ 5832 846
= 5835 5882
imp 5883 89
all 5884
imp 5885 89
+ 5882 1
= 5887 5
imp 5888 89
all 5889
imp 5890 89
imp 5891 5850
imp 5886 5892
+ 625 618
spec 5867 5894 5869
spec 5893 629 5895
+ 5619 618
+ 5897 1
= 5898 5872
imp 5899 89
all 5900
imp 5901 89
= 5817 5897
imp 5903 89
all 5904
imp 5905 89
+ 5832 620
= 5835 5907
imp 5908 89
all 5909
imp 5910 89
+ 5907 1
= 5912 5
imp 5913 89
all 5914
imp 5915 89
imp 5916 5850
imp 5911 5917
+ 625 356
spec 5867 5919 5869
spec 5918 5894 5920
= 5868 5919
= 5816 1
imp 5923 5850
spec 110 5868 1216
spec 5924 5919 5925
= 1 5897
addS 625 112
law 5928
refl 5919
law 5930
subst 5927 5919 5868 5929 5931
mp 5922 5926 5932
mp 5906 5921 5933
+ 5619 1
= 5935 5619
imp 5936 89
all 5937
imp 5938 89
+ 5832 1
= 5940 5832
imp 5941 89
all 5942
imp 5943 89
= 1074 5
imp 5945 89
all 5946
imp 5947 89
+ 5832 5
= 5912 5949
imp 5950 89
all 5951
imp 5952 89
imp 5948 5953
imp 5944 5954
+ 5853 1
= 5956 5853
imp 5957 89
all 5958
imp 5959 89
+ 5853 17
+ 5961 1
+ 5853 5
= 5962 5963
imp 5964 89
all 5965
imp 5966 89
imp 108 5967
imp 5960 5968
all 5969
+ 3042 1
= 5971 112
imp 5972 89
all 5973
imp 5974 89
+ 3042 17
+ 5976 1
= 5977 135
imp 5978 89
all 5979
imp 5980 89
imp 108 5981
imp 5975 5982
all 5983
all 5984
spec 144 625 1216
spec 5985 625 5986
spec 5970 356 5987
spec 5955 618 5988
spec 92 625 1216
mp 5939 5989 5990
mp 624 5991 1216
mp 5902 5934 5992
mp 5881 5896 5993
+ 2154 1
= 5995 5639
imp 5996 89
all 5997
imp 5998 89
= 5873 2154
imp 6000 89
all 6001
imp 6002 89
= 5887 5836
imp 6004 89
all 6005
imp 6006 89
+ 5836 1
= 6008 5
imp 6009 89
all 6010
imp 6011 89
imp 6012 5891
imp 6007 6013
+ 5853 986
+ 6015 1
= 6016 17
imp 6017 89
all 6018
imp 6019 89
= 6016 5
imp 6021 89
all 6022
imp 6023 89
imp 108 6024
imp 6020 6025
all 6026
spec 125 5894 1216
spec 6027 628 6028
spec 6014 629 6029
* 620 168
+ 6031 1
= 6032 2154
imp 6033 89
all 6034
imp 6035 89
= 5873 6031
imp 6037 89
all 6038
imp 6039 89
* 846 356
= 5887 6041
imp 6042 89
all 6043
imp 6044 89
+ 6041 1
= 6046 5
imp 6047 89
all 6048
imp 6049 89
imp 6050 5891
imp 6045 6051
* 618 6
spec 6027 6053 6028
spec 6052 628 6054
= 5894 6053
= 5872 1
imp 6057 5891
spec 110 5894 1216
spec 6058 6053 6059
= 1 6031
mulS 618 5
law 6062
refl 6053
law 6064
subst 6061 6053 5894 6063 6065
mp 6056 6060 6066
mp 6040 6055 6067
= 1074 620
imp 6069 89
all 6070
imp 6071 89
= 1038 846
imp 6073 89
all 6074
imp 6075 89
= 6046 1075
imp 6077 89
all 6078
imp 6079 89
imp 2615 6080
imp 6076 6081
= 1261 986
imp 6083 89
all 6084
imp 6085 89
* 986 17
+ 6087 1
= 6088 987
imp 6089 89
all 6090
imp 6091 89
imp 108 6092
imp 6086 6093
all 6094
= 1434 112
imp 6096 89
all 6097
imp 6098 89
* 1039 17
+ 6100 1
= 6101 148
imp 6102 89
all 6103
imp 6104 89
imp 108 6105
imp 6099 6106
all 6107
all 6108
spec 157 618 1216
spec 6109 618 6110
spec 6095 6 6111
spec 6082 1 6112
spec 92 618 1216
mp 6072 6113 6114
mp 186 6115 1216
mp 6036 6068 6116
mp 6003 6030 6117
= 629 629
spec 5997 17 1216
mp 6119 6120 5755
intro 6121
mp 5999 6118 6122
mp 5877 5994 6123
mp 5831 5871 6124
= 629 626
= 5639 1
imp 6127 5846
spec 110 629 1216
spec 6128 626 6129
= 1 5620
refl 626
law 6132
subst 6131 626 252 1216 6133
subst 6127 252 626 6134 1216
mp 6126 6130 6135
mp 5827 6125 6136
mp 5821 5822 6137
intro 6138
spec 616 1 1216
spec 615 5 6140
mp 1179 6141 1216
mp 186 6139 6142
intro 6143
dne 6144
intro 6145
intro 6146
intro 6147
gen 6148
gen 6149
gen 6150
gen 6151
gen 6152
gen 6153
mp 639 5815 6154
intro 6155
imp 1157 89
spec 210 1 1216
spec 209 5 6158
imp 345 337
spec 206 5 1216
spec 6160 1 6161
mp 200 6162 1216
mp 204 6159 6163
imp 2856 121
spec 110 5 1216
spec 6165 1 6166
subst 1157 1 5 1216 5748
mp 104 6167 6168
mp 108 1216 6169
intro 6170
mp 6157 6164 6171
intro 6172
gen 6173
gen 6174
mp 617 6156 6175
intro 6176
+ 5 243
= 6178 127
spec 4994 243 1216
* 5 485
+ 17 6181
= 6182 1
= 25 42
spec 15 5 1216
spec 6184 243 6185
subst 6183 244 127 5576 6186
mp 6179 6180 6187
intro 6188
mp 4996 1216 6189
intro 6190
gen 6191
mp 247 5568 6192
intro 6193
dne 6194
intro 6195
gen 6196
gen 6197
gen 6198
gen 6199
mp 614 6177 6200
intro 6201
= 7 127
imp 6203 89
all 6204
imp 6205 89
* 6 252
s 6207
* 6208 1
* 4836 17
s 6210
= 6209 6211
imp 6212 89
all 6213
imp 6214 89
imp 6206 6215
all 6216
imp 6217 89
all 6218
imp 204 425
imp 302 6220
all 6221
* 6 569
s 6223
* 6224 1
* 2630 17
s 6226
= 6225 6227
imp 6228 89
all 6229
imp 6230 89
imp 480 6231
all 6232
imp 6233 89
all 6234
imp 6235 89
imp 6222 6236
imp 417 6237
spec 499 17 1216
spec 6238 5 6239
mp 550 6240 1216
mp 557 6241 1216
+ 4841 112
= 5 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 5431 6248
imp 6249 89
imp 756 4510
imp 740 6251
all 6252
all 6253
imp 6254 89
imp 6250 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
s 5570
* 484 252
+ 6262 17
* 6261 6263
+ 252 6264
= 6265 519
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 517 6270
imp 6271 89
* 4871 112
s 6273
* 4870 576
+ 6275 127
* 6274 6276
+ 576 6277
= 6278 578
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 575 6283
imp 6284 89
imp 585 6285
imp 568 6286
all 6287
all 6288
imp 6289 89
imp 6272 6290
imp 6291 89
s 375
* 237 127
+ 6294 5
* 6293 6295
+ 127 6296
spec 6258 6297 1216
= 25 484
imp 6299 89
all 6300
imp 6301 89
imp 121 2865
spec 175 5 1216
spec 6303 237 6304
= 128 484
imp 6306 89
all 6307
imp 6308 89
= 25 127
imp 6310 89
all 6311
imp 6312 89
= 113 252
imp 6314 89
all 6315
imp 6316 89
imp 4294 121
imp 6317 6318
= 128 17
imp 6320 89
all 6321
imp 6322 89
imp 108 692
imp 6323 6324
all 6325
spec 125 5 1216
spec 6326 112 6327
spec 6319 237 6328
mp 6313 6329 1216
+ 2509 1
= 6331 484
imp 6332 89
all 6333
imp 6334 89
= 128 2509
imp 6336 89
all 6337
imp 6338 89
* 51 252
= 4290 6340
imp 6341 89
all 6342
imp 6343 89
+ 6340 1
= 6345 5
imp 6346 89
all 6347
imp 6348 89
imp 6349 4294
imp 6344 6350
= 4302 17
imp 6352 89
all 6353
imp 6354 89
imp 108 4306
imp 6355 6356
all 6357
spec 125 112 1216
spec 6358 2486 6359
spec 6351 237 6360
= 112 2486
imp 5224 4294
spec 110 112 1216
spec 6363 2486 6364
= 1 2509
spec 56 112 1216
refl 2486
law 6368
subst 6366 2486 112 6367 6369
mp 6362 6365 6370
mp 6339 6361 6371
= 128 127
imp 6373 89
all 6374
imp 6375 89
= 289 356
imp 6377 89
all 6378
imp 6379 89
= 289 618
imp 6381 89
all 6382
imp 6383 89
= 6345 625
imp 6385 89
all 6386
imp 6387 89
imp 4294 6388
imp 6384 6389
= 289 620
imp 6391 89
all 6392
imp 6393 89
+ 2524 1
= 6395 2154
imp 6396 89
all 6397
imp 6398 89
imp 108 6399
imp 6394 6400
all 6401
= 6395 148
imp 6403 89
all 6404
imp 6405 89
imp 108 6406
imp 550 6407
all 6408
all 6409
spec 157 51 1216
spec 6410 168 6411
spec 6402 112 6412
spec 6390 112 6413
spec 293 17 1216
mp 6380 6414 6415
spec 92 112 1216
mp 6376 6416 6417
mp 6335 6372 6418
mp 6309 6330 6419
mp 6302 6305 6420
mp 517 1216 6421
* 1 6295
+ 6423 127
* 6424 238
+ 6425 5
= 6297 6426
spec 6267 6424 1216
s 527
* 6429 6263
+ 252 6430
* 1 6263
+ 6432 252
* 6433 485
+ 6434 17
= 6431 6435
s 5432
* 4835 569
+ 6438 5
* 6437 6439
+ 569 6440
* 1 6439
+ 6442 569
* 6443 4836
+ 6444 5
= 6441 6445
all 6446
s 5455
* 4870 17
+ 6449 5
* 6448 6450
+ 17 6451
* 1 6450
+ 6453 17
* 6454 4871
+ 6455 5
= 6452 6456
all 6457
all 6458
spec 512 237 1216
spec 6459 127 6460
spec 6447 5 6461
spec 6436 1 6462
mp 6427 6428 6463
intro 6464
mp 6269 6422 6465
intro 6466
mp 6272 1216 6467
= 5510 6277
imp 6469 89
all 6470
imp 6471 89
* 3989 1
= 6473 5
imp 6474 89
all 6475
imp 6476 89
+ 747 5
= 6478 4026
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 4025 6483
imp 6484 89
imp 6477 6485
imp 4033 6486
+ 6438 112
* 6211 6488
= 169 4035
imp 6490 89
all 6491
imp 6492 89
+ 4040 17
= 780 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6493 6499
imp 6500 89
* 4035 1
= 6502 5
imp 6503 89
all 6504
imp 6505 89
+ 780 5
= 6507 6494
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6493 6512
imp 6513 89
imp 6506 6514
imp 6501 6515
all 6516
= 169 4630
imp 6518 89
all 6519
imp 6520 89
+ 4635 17
= 1014 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6521 6527
imp 6528 89
* 4630 1
= 6530 5
imp 6531 89
all 6532
imp 6533 89
+ 1014 5
= 6535 6522
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6521 6540
imp 6541 89
imp 6534 6542
imp 6529 6543
all 6544
all 6545
= 1253 519
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 517 6551
imp 6552 89
+ 1253 5
= 6554 519
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 517 6559
imp 6560 89
imp 531 6561
imp 6553 6562
all 6563
all 6564
all 6565
spec 545 569 1216
spec 6566 252 6567
spec 6546 5 6568
spec 6517 1 6569
spec 6487 6489 6570
mp 585 6571 1216
= 5510 6274
imp 6573 89
all 6574
imp 6575 89
* 846 576
s 6577
* 6578 127
s 6579
= 6473 6580
imp 6581 89
all 6582
imp 6583 89
* 6580 5
= 6473 6585
imp 6586 89
all 6587
imp 6588 89
imp 6584 6589
= 6502 17
imp 6591 89
all 6592
imp 6593 89
= 6502 69
imp 6595 89
all 6596
imp 6597 89
imp 6594 6598
all 6599
spec 322 6208 1216
spec 6600 6211 6601
spec 6590 6488 6602
= 7 569
imp 6604 89
all 6605
imp 6606 89
* 6 576
s 6608
* 6609 1
= 6610 6580
imp 6611 89
all 6612
imp 6613 89
imp 6607 6614
spec 6615 5 1216
mp 568 6616 1216
mp 6576 6603 6617
mp 6472 6572 6618
intro 6619
intro 6620
gen 6621
gen 6622
mp 6289 6468 6623
intro 6624
mp 6292 6298 6625
intro 6626
mp 6260 1216 6627
intro 6628
gen 6629
mp 6219 6242 6630
intro 6631
dne 6632
intro 6633
intro 6634
intro 6635
gen 6636
gen 6637
gen 6638
gen 6639
mp 609 6202 6640
intro 6641
mp 517 1216 1216
intro 6643
intro 6644
mp 525 1216 6645
intro 6646
dne 6647
mp 517 1216 6648
mp 523 1216 1216
intro 6650
intro 6651
mp 525 1216 6652
intro 6653
dne 6654
+ 569 17
= 6656 6243
imp 6657 89
all 6658
imp 6659 89
= 5432 17
imp 6661 89
all 6662
+ 576 112
+ 4876 127
= 6664 6665
imp 6666 89
all 6667
imp 6668 89
* 8 4836
+ 6670 112
= 6656 6671
spec 6667 8 1216
* 18 4871
+ 6674 127
= 4564 6675
* 5 4836
+ 6677 112
= 1 576
refl 569
law 6680
subst 6679 569 6678 1216 6681
* 17 4871
+ 6683 127
+ 6684 1
= 6685 6675
= 1 112
* 4871 5
= 1 6688
refl 5432
law 6690
subst 6689 5432 17 1216 6691
refl 17
law 6693
subst 6687 17 5432 6692 6694
+ 6684 6688
= 6696 1
* 127 252
* 1 6698
* 1 252
* 5 6698
+ 253 112
+ 6701 6702
+ 5 6703
+ 6700 6704
+ 6699 6705
+ 1 6706
= 1 6675
= 6675 1
+ 6701 253
+ 5 6710
+ 6700 6711
+ 6699 6712
+ 1 6713
+ 6714 112
* 252 569
* 5 6716
* 17 6716
* 17 569
+ 6718 6719
+ 17 6720
+ 3432 6721
+ 6717 6722
+ 5 6723
+ 6724 127
= 6725 1
+ 6713 112
+ 1 6727
+ 6723 127
+ 5 6729
= 6730 8
= 6729 1
+ 6712 112
+ 6699 6733
+ 6722 127
+ 6717 6735
+ 6717 1
= 6736 6737
= 6735 1
+ 6711 112
+ 6700 6740
+ 6721 127
+ 3432 6742
+ 3432 1
= 6743 6744
= 6742 1
+ 6710 112
+ 5 6747
+ 6720 127
+ 17 6749
= 6750 25
+ 6720 1
+ 6719 1
+ 6718 6753
= 6752 6754
* 569 576
* 112 6756
+ 6757 5
+ 6758 1
+ 6757 8
= 6759 6760
all 6761
spec 23 6701 1216
spec 6762 253 6763
spec 6755 112 6764
refl 6748
law 6766
subst 6751 6747 6703 6765 6767
+ 6721 1
+ 17 6752
= 6769 6770
+ 112 8
= 159 6772
all 6773
spec 23 5 1216
spec 6774 6710 6775
spec 6771 112 6776
subst 6746 6748 6704 6768 6777
refl 6741
law 6779
subst 6745 6740 6704 6778 6780
+ 6722 1
+ 3432 6769
= 6782 6783
* 17 576
+ 6785 5
+ 6786 1
+ 6785 8
= 6787 6788
all 6789
spec 23 6700 1216
spec 6790 6711 6791
spec 6784 112 6792
subst 6739 6741 6705 6781 6793
refl 6734
law 6795
subst 6738 6733 6705 6794 6796
+ 6723 1
+ 6717 6782
= 6798 6799
* 17 6756
+ 6801 5
+ 6802 1
+ 6801 8
= 6803 6804
all 6805
spec 23 6699 1216
spec 6806 6712 6807
spec 6800 112 6808
subst 6732 6734 6706 6797 6809
refl 6728
law 6811
subst 6731 6727 6706 6810 6812
+ 6724 1
+ 5 6798
= 6814 6815
spec 23 1 1216
spec 22 6713 6817
spec 6816 112 6818
subst 6726 6728 6707 6813 6819
= 6675 5607
= 6674 1
+ 6698 252
+ 51 6823
* 13 6824
+ 5 17
+ 6716 569
+ 51 6827
* 6826 6828
= 6829 1
+ 6699 6700
+ 1 6831
+ 6832 6711
+ 6717 3432
+ 5 6834
+ 6835 6721
= 6836 1
+ 6831 6711
+ 1 6838
+ 6834 6721
+ 5 6840
= 6841 8
+ 6834 1
+ 6717 6744
= 6843 6844
spec 6806 6700 6807
spec 6845 6711 6846
refl 6839
law 6848
subst 6842 6838 6713 6847 6849
+ 6835 1
+ 5 6843
= 6851 6852
spec 22 6831 6817
spec 6853 6711 6854
subst 6837 6839 6714 6850 6855
* 1 6824
* 5 6824
+ 6857 6858
* 5 6828
* 17 6828
+ 6860 6861
= 6862 1
+ 6832 6858
+ 6835 6861
= 6865 6851
= 6861 1
* 5 51
* 5 6823
+ 6868 6869
* 17 51
* 17 6827
+ 6871 6872
= 6873 1
+ 5 6869
+ 17 6872
= 6876 25
+ 6716 1
* 17 6878
+ 6718 70
= 6879 6880
* 112 8
+ 148 311
= 6882 6883
all 6884
spec 74 5 1216
spec 6885 6698 6886
spec 6881 252 6887
refl 6875
law 6889
subst 6877 6869 6710 6888 6890
+ 1 6872
= 6873 6892
spec 53 5 1216
refl 6870
law 6895
subst 6893 6868 5 6894 6896
subst 6874 6875 6711 6891 6897
* 17 289
+ 6871 70
= 6899 6900
spec 6885 51 6886
spec 6901 6823 6902
subst 6867 6870 6711 6898 6903
refl 6864
law 6905
subst 6866 6858 6711 6904 6906
+ 1 6861
= 6862 6908
= 6860 1
* 1 6823
+ 52 6911
* 5 6827
+ 6868 6913
= 6914 1
+ 1 6911
+ 5 6913
= 6917 8
* 5 6878
+ 6717 59
= 6919 6920
spec 74 1 1216
spec 73 6698 6922
spec 6921 252 6923
refl 6916
law 6925
subst 6918 6911 6831 6924 6926
+ 1 6913
= 6914 6928
spec 53 1 1216
refl 6912
law 6931
subst 6929 52 1 6930 6932
subst 6915 6916 6832 6927 6933
* 5 289
+ 6868 59
= 6935 6936
spec 73 51 6922
spec 6937 6823 6938
subst 6910 6912 6832 6934 6939
refl 6859
law 6941
subst 6909 6857 6832 6940 6942
subst 6863 6864 6833 6907 6943
* 6826 1
+ 59 70
= 6945 6946
spec 80 1 1216
spec 79 5 6948
spec 6947 6824 6949
subst 6830 6859 6833 6944 6950
subst 6830 6833 6714 6856 6951
* 13 4836
* 6826 4871
= 6954 6945
= 4871 1
+ 6823 51
+ 6827 51
= 6958 1
+ 51 252
+ 6698 6960
+ 6716 289
+ 51 6878
= 6962 6963
+ 6756 8
+ 6756 1
+ 5 6966
= 6965 6967
all 6968
spec 34 6698 1216
spec 6969 51 6970
spec 6964 252 6971
+ 252 51
+ 6698 6973
+ 569 51
+ 6716 6975
= 6976 6878
+ 1 569
= 4302 6978
spec 15 252 1216
spec 6979 51 6980
refl 6974
law 6982
subst 6977 6973 6960 6981 6983
+ 6827 1
+ 6716 4302
= 6985 6986
+ 6756 5
+ 6988 1
= 6989 6965
all 6990
spec 23 6698 1216
spec 6991 252 6992
spec 6987 51 6993
subst 6959 6974 6961 6984 6994
subst 6959 6961 6824 6972 6995
s 6823
= 1 6958
+ 6823 0
s 6999
+ 6827 0
s 7001
= 7002 193
add0 6823
law 7004
refl 7000
law 7006
subst 7003 6999 6823 7005 7007
addS 6823 0
law 7009
subst 6959 7000 6997 7008 7010
refl 6957
law 7012
subst 6998 6957 6997 7011 7013
= 4871 193
= 4870 1
+ 51 127
* 7017 252
* 6960 569
= 7019 1
+ 252 6698
spec 6979 6698 6980
+ 6340 6698
* 51 569
+ 7024 6716
+ 1 6716
= 7025 7026
spec 56 252 1216
refl 7023
law 7029
subst 7027 6340 252 7028 7030
* 6960 1
* 252 1
+ 55 7033
= 7032 7034
+ 51 5
* 7036 1
+ 55 59
= 7037 7038
all 7039
spec 80 51 1216
spec 7040 127 7041
spec 7035 252 7042
subst 7020 7023 7021 7031 7043
subst 7020 7021 6823 7022 7044
* 1 569
= 4870 7046
= 620 1
+ 127 51
= 4290 5611
spec 15 127 1216
spec 7050 51 7051
= 1 6973
= 6973 1
+ 127 0
s 7055
+ 252 0
s 7057
= 7058 193
add0 127
law 7060
refl 7056
law 7062
subst 7059 7055 127 7061 7063
addS 127 0
law 7065
subst 7054 7056 618 7064 7066
refl 7049
law 7068
subst 7053 7049 618 7067 7069
subst 7048 7049 7017 7052 7070
refl 4835
law 7072
subst 7047 618 7017 7071 7073
subst 7016 7018 6823 7045 7074
refl 4836
law 7076
subst 7015 4835 6823 7075 7077
subst 6956 6997 6957 7014 7078
subst 6956 6957 6824 6996 7079
refl 6953
law 7081
subst 6955 4836 6824 7080 7082
= 6674 4876
spec 6184 1 6185
refl 6670
law 7086
subst 7084 8 13 7085 7087
subst 6822 6953 6825 7083 7088
subst 6822 6825 6714 6952 7089
refl 6671
law 7091
subst 6821 6670 6714 7090 7092
subst 6709 6715 6707 6820 7093
subst 6708 6671 6707 7094 7092
+ 6704 6832
+ 6719 127
+ 6718 7097
+ 17 7098
+ 7099 6835
= 7100 1
+ 6700 6703
+ 6699 7102
+ 1 7103
+ 5 7104
+ 3432 7098
+ 6717 7106
+ 5 7107
+ 17 7108
= 7109 1
+ 5 7103
+ 1 7111
+ 17 7107
+ 5 7113
= 7114 8
= 7113 1
+ 5 7102
+ 6699 7117
+ 17 7106
+ 6717 7119
= 7120 6737
+ 17 6744
+ 3432 25
= 7122 7123
+ 5 113
= 6772 7125
all 7126
spec 34 5 1216
spec 7127 6700 7128
spec 7124 6703 7129
refl 7118
law 7131
subst 7121 7117 6705 7130 7132
+ 17 6737
+ 6717 25
= 7134 7135
spec 7127 6699 7128
spec 7136 7102 7137
subst 7116 7118 6706 7133 7138
refl 7112
law 7140
subst 7115 7111 6706 7139 7141
spec 7127 1 7128
spec 32 7103 7143
subst 7110 7112 6707 7142 7144
+ 6703 6832
+ 5 7146
+ 7098 6835
+ 17 7148
= 7149 25
= 7148 1
+ 6700 6702
+ 6699 7152
+ 1 7153
+ 6701 7154
+ 3432 7097
+ 6717 7156
+ 5 7157
+ 6718 7158
= 7159 1
+ 6701 7153
+ 1 7161
+ 6718 7157
+ 5 7163
= 7164 8
= 7163 1
+ 6701 7152
+ 6699 7167
+ 6718 7156
+ 6717 7169
= 7170 6737
+ 6718 6744
+ 6718 1
+ 3432 7173
= 7172 7174
+ 6757 1
+ 5 7176
= 6760 7177
all 7178
spec 34 6701 1216
spec 7179 6700 7180
spec 7175 6702 7181
refl 7168
law 7183
subst 7171 7167 7102 7182 7184
+ 6718 6737
+ 6717 7173
= 7186 7187
spec 7179 6699 7180
spec 7188 7152 7189
subst 7166 7168 7103 7185 7190
refl 7162
law 7192
subst 7165 7161 7103 7191 7193
+ 6718 8
+ 5 7173
= 7195 7196
spec 7179 1 7180
spec 7197 7153 7198
subst 7160 7162 7104 7194 7199
+ 6702 6832
+ 6701 7201
+ 7097 6835
+ 6718 7203
= 7204 7173
= 7203 1
+ 6700 112
+ 6699 7207
+ 1 7208
+ 253 7209
+ 3432 127
+ 6717 7211
+ 5 7212
+ 6719 7213
= 7214 1
+ 253 7208
+ 1 7216
+ 6719 7212
+ 5 7218
= 7219 8
= 7218 1
+ 253 7207
+ 6699 7222
+ 6719 7211
+ 6717 7224
= 7225 6737
+ 6719 6744
+ 3432 6753
= 7227 7228
+ 3581 8
+ 3581 1
+ 5 7231
= 7230 7232
all 7233
spec 34 253 1216
spec 7234 6700 7235
spec 7229 112 7236
refl 7223
law 7238
subst 7226 7222 7152 7237 7239
+ 6719 6737
+ 6717 6753
= 7241 7242
spec 7234 6699 7235
spec 7243 7207 7244
subst 7221 7223 7153 7240 7245
refl 7217
law 7247
subst 7220 7216 7153 7246 7248
+ 6719 8
+ 5 6753
= 7250 7251
spec 7234 1 7235
spec 7252 7208 7253
subst 7215 7217 7154 7249 7254
+ 112 6832
+ 253 7256
+ 127 6835
+ 6719 7258
= 7259 6753
= 7258 1
+ 112 6831
+ 1 7262
+ 127 6834
+ 5 7264
= 7265 8
= 7264 1
+ 112 6700
+ 6699 7268
+ 127 3432
+ 6717 7270
= 7271 6737
= 128 5607
spec 15 112 1216
spec 7273 6700 7274
refl 7269
law 7276
subst 7272 7268 7207 7275 7277
+ 127 6737
+ 6717 128
= 7279 7280
+ 252 8
+ 5 4290
= 7282 7283
all 7284
spec 34 112 1216
spec 7285 6699 7286
spec 7281 6700 7287
subst 7267 7269 7208 7278 7288
refl 7263
law 7290
subst 7266 7262 7208 7289 7291
+ 127 8
+ 5 128
= 7293 7294
spec 7285 1 7286
spec 7295 6831 7296
subst 7261 7263 7209 7292 7297
refl 7257
law 7299
subst 7260 7256 7209 7298 7300
+ 7097 1
+ 6719 128
= 7302 7303
+ 3581 5
+ 7305 1
= 7306 7230
all 7307
spec 23 253 1216
spec 7308 112 7309
spec 7304 6832 7310
subst 7206 7257 7210 7301 7311
subst 7206 7210 7154 7255 7312
refl 7202
law 7314
subst 7205 7201 7154 7313 7315
+ 7098 1
+ 6718 7302
= 7317 7318
spec 6762 6702 6763
spec 7319 6832 7320
subst 7151 7202 7155 7316 7321
subst 7151 7155 7104 7200 7322
refl 7147
law 7324
subst 7150 7146 7104 7323 7325
+ 7099 1
+ 17 7317
= 7327 7328
spec 6774 6703 6775
spec 7329 6832 7330
subst 7101 7147 7105 7326 7331
subst 7101 7105 6707 7145 7332
+ 6704 5432
+ 7099 6688
= 7335 7327
= 6688 1
* 6824 1
* 6828 5
= 7339 1
* 6823 1
+ 55 7341
* 6827 5
+ 218 7343
= 7344 1
+ 1 7341
+ 5 7343
= 7347 8
= 7343 1
* 6698 1
+ 7350 7033
* 6716 5
* 569 5
+ 7352 7353
= 7354 1
+ 6699 7033
+ 6717 7353
= 7357 6737
* 569 1
= 7359 7046
spec 66 252 1216
spec 7360 1 7361
refl 7356
law 7363
subst 7358 7033 6700 7362 7364
+ 1 7353
= 7354 7366
= 7352 1
* 127 6700
* 252 3432
= 7370 1
* 1 127
* 7372 252
* 253 1
* 5 7033
= 7374 7375
spec 86 1 1216
spec 85 127 7377
spec 7376 252 7378
* 127 1
* 7380 252
* 252 5
* 7382 569
= 7383 7046
= 7033 6700
spec 66 127 1216
spec 7385 1 7386
refl 7381
law 7388
subst 7384 7380 7372 7387 7389
= 1 7383
* 7382 1
* 252 59
= 7392 7393
* 7353 1
* 569 59
= 7395 7396
all 7397
spec 86 127 1216
spec 7398 1 7399
spec 7394 252 7400
subst 7391 7381 7369 7401 7389
subst 7371 7381 7373 7390 7402
subst 7371 7373 6699 7379 7403
* 127 7033
* 252 7353
= 7406 7033
refl 7405
law 7408
subst 7407 7033 6700 7362 7409
* 6716 1
* 252 7359
= 7411 7412
spec 7398 252 7399
spec 7413 1 7414
subst 7368 7405 7369 7410 7415
subst 7368 7369 6699 7404 7416
refl 7351
law 7418
subst 7367 7350 6699 7417 7419
subst 7355 7356 6831 7365 7420
* 6827 1
+ 7411 7359
= 7422 7423
* 6988 1
* 6756 1
+ 7426 59
= 7425 7427
all 7428
spec 80 6698 1216
spec 7429 252 7430
spec 7424 1 7431
subst 7349 7351 6831 7421 7432
refl 7346
law 7434
subst 7348 7341 6831 7433 7435
+ 1 7343
= 7344 7437
spec 56 1 1216
refl 7342
law 7440
subst 7438 55 1 7439 7441
subst 7345 7346 6832 7436 7442
* 6828 1
+ 55 7422
= 7444 7445
spec 7040 6823 7041
spec 7446 1 7447
subst 7340 7342 6832 7443 7448
= 6688 64
subst 7450 4836 6824 7080 6691
subst 7337 7338 6832 7449 7451
refl 7334
law 7453
subst 7336 5432 6832 7452 7454
+ 1 6688
= 6696 7456
= 6684 1
= 6684 5607
= 6683 1
= 6683 70
refl 6677
law 7462
subst 7461 4836 6824 7080 7463
subst 7460 6858 6711 6904 7464
refl 6678
law 7466
subst 7459 6677 6711 7465 7467
subst 7458 6740 6704 6778 7468
+ 6678 5432
refl 7470
law 7471
subst 7457 6678 6704 7469 7472
subst 6697 7334 7096 7455 7473
subst 6697 7096 6707 7333 7474
subst 6697 6707 6671 7095 7475
subst 6686 5432 17 6695 7476
subst 6676 6678 569 6682 7477
mp 6672 6673 7478
intro 7479
mp 6669 1216 7480
intro 7481
gen 7482
mp 6663 1216 7483
intro 7484
dne 7485
mp 6660 1216 7486
intro 7487
gen 7488
mp 522 6655 7489
intro 7490
dne 7491
mp 536 6649 7492
intro 7493
intro 7494
intro 7495
gen 7496
gen 7497
gen 7498
gen 7499
gen 7500
mp 546 6642 7501
intro 7502
* 127 112
+ 7504 17
* 723 7505
+ 112 7506
= 7507 1
* 5 112
* 1 7509
* 17 112
* 1 7511
* 112 112
* 17 7513
* 1 7514
+ 17 7511
+ 5 7516
+ 7515 7517
+ 7512 7518
+ 7510 7519
+ 64 7520
* 5 7505
+ 7522 112
* 7523 618
+ 7524 17
= 1 7525
= 7525 1
+ 7515 7516
+ 7512 7528
+ 7510 7529
+ 64 7530
+ 7531 5
* 5 17
* 5 3692
* 112 127
* 5 7535
* 127 127
* 112 7537
* 5 7538
+ 112 7535
+ 7539 7540
+ 7536 7541
+ 7534 7542
+ 7533 7543
+ 7544 17
= 7545 1
+ 7530 5
+ 64 7547
+ 7543 17
+ 7533 7549
+ 7533 1
= 7550 7551
= 7549 1
+ 7529 5
+ 7510 7554
+ 7542 17
+ 7534 7556
+ 7534 1
= 7557 7558
= 7556 1
+ 7528 5
+ 7512 7561
+ 7541 17
+ 7536 7563
+ 7536 1
= 7564 7565
= 7563 1
+ 7516 5
+ 7515 7568
+ 7540 17
+ 7539 7570
+ 7539 1
= 7571 7572
= 7570 1
+ 5 7511
+ 17 7575
+ 112 25
+ 17 113
= 7577 7578
all 7295
spec 34 17 1216
spec 7580 5 7581
spec 7579 7511 7582
+ 7511 5
+ 17 7584
+ 7535 17
+ 112 7586
= 7587 113
+ 7535 1
+ 1 7535
= 7589 7590
spec 15 7511 1216
spec 7591 5 7592
refl 7585
law 7594
subst 7588 7584 7575 7593 7595
+ 7540 1
+ 112 7589
= 7597 7598
+ 4380 1
= 7600 7293
all 7601
spec 23 17 1216
spec 7602 7511 7603
spec 7599 5 7604
subst 7574 7585 7576 7596 7605
subst 7574 7576 7517 7583 7606
refl 7569
law 7608
subst 7573 7568 7517 7607 7609
+ 7541 1
+ 7539 7597
= 7611 7612
* 252 252
* 127 7614
* 17 7615
+ 7616 5
+ 7617 1
+ 7616 8
= 7618 7619
all 7620
spec 23 7515 1216
spec 7621 7516 7622
spec 7613 5 7623
subst 7567 7569 7518 7610 7624
refl 7562
law 7626
subst 7566 7561 7518 7625 7627
+ 7542 1
+ 7536 7611
= 7629 7630
* 17 6698
+ 7632 5
+ 7633 1
+ 7632 8
= 7634 7635
all 7636
spec 23 7512 1216
spec 7637 7528 7638
spec 7631 5 7639
subst 7560 7562 7519 7628 7640
refl 7555
law 7642
subst 7559 7554 7519 7641 7643
+ 7543 1
+ 7534 7629
= 7645 7646
* 17 854
+ 7648 5
+ 7649 1
+ 7648 8
= 7650 7651
all 7652
spec 23 7510 1216
spec 7653 7529 7654
spec 7647 5 7655
subst 7553 7555 7520 7644 7656
refl 7548
law 7658
subst 7552 7547 7520 7657 7659
+ 7544 1
+ 7533 7645
= 7661 7662
+ 7584 1
+ 7511 8
= 7664 7665
all 7666
spec 23 64 1216
spec 7667 7530 7668
spec 7663 5 7669
subst 7546 7548 7521 7660 7670
= 7525 42
= 7524 1
+ 7512 17
+ 64 7674
+ 51 112
* 7675 7676
+ 7536 112
+ 7533 7678
* 7679 7017
= 7680 1
+ 64 7510
+ 7682 7529
+ 7533 7534
+ 7684 1
+ 7533 7558
= 7685 7686
spec 7667 7510 7668
spec 7687 7529 7688
* 64 7676
* 7674 7676
+ 7690 7691
* 7533 7017
* 7678 7017
+ 7693 7694
= 7695 1
+ 7682 7691
+ 7684 7694
= 7698 7685
= 7694 1
+ 7512 7515
+ 7701 7516
+ 7536 7539
+ 7703 1
+ 7536 7572
= 7704 7705
spec 7637 7515 7638
spec 7706 7516 7707
* 7512 7676
* 17 7676
+ 7709 7710
* 7536 7017
* 112 7017
+ 7712 7713
= 7714 1
+ 7701 7710
+ 7703 7713
= 7717 7704
= 7713 1
+ 6871 7511
* 112 51
+ 7721 7535
= 7722 7590
spec 53 17 1216
refl 7720
law 7725
subst 7723 6871 17 7724 7726
* 112 289
+ 7721 311
= 7728 7729
* 127 8
* 127 5
+ 7732 7380
= 7731 7733
all 7734
spec 74 17 1216
spec 7735 51 7736
spec 7730 112 7737
subst 7719 7720 7516 7727 7738
refl 7716
law 7740
subst 7718 7710 7516 7739 7741
+ 1 7713
= 7714 7743
= 7712 1
* 7512 51
* 7512 112
+ 7746 7747
* 7536 51
* 7536 127
+ 7749 7750
= 7751 1
+ 7512 7747
+ 7536 7750
= 7754 7565
= 7750 1
* 7511 112
* 1 7757
* 7535 127
* 5 7759
= 7760 59
* 7535 1
* 112 7380
= 7762 7763
* 7732 1
* 127 59
= 7765 7766
all 7767
spec 86 17 1216
spec 7768 112 7769
spec 7764 112 7770
refl 7758
law 7772
subst 7761 7757 7514 7771 7773
* 7536 1
* 5 7762
= 7775 7776
spec 85 7511 7377
spec 7777 112 7778
subst 7756 7758 7515 7774 7779
refl 7753
law 7781
subst 7755 7747 7515 7780 7782
+ 1 7750
= 7751 7784
spec 53 7512 1216
refl 7748
law 7787
subst 7785 7746 7512 7786 7788
subst 7752 7753 7701 7783 7789
* 7536 289
+ 7749 7775
= 7791 7792
* 7632 8
* 7632 5
* 7632 1
+ 7795 7796
= 7794 7797
all 7798
spec 74 7512 1216
spec 7799 51 7800
spec 7793 112 7801
subst 7745 7748 7701 7790 7802
refl 7711
law 7804
subst 7744 7709 7701 7803 7805
subst 7715 7716 7702 7742 7806
* 7678 1
+ 7775 311
= 7808 7809
* 7633 1
+ 7796 59
= 7811 7812
all 7813
spec 80 7512 1216
spec 7814 17 7815
spec 7810 7676 7816
subst 7700 7711 7702 7807 7817
subst 7700 7702 7529 7708 7818
refl 7697
law 7820
subst 7699 7691 7529 7819 7821
+ 1 7694
= 7695 7823
= 7693 1
* 64 51
* 64 112
+ 7826 7827
* 7533 51
* 7533 127
+ 7829 7830
= 7831 1
+ 64 7827
+ 7533 7830
= 7834 7551
* 7533 1
* 5 70
= 7836 7837
spec 85 5 7377
spec 7838 112 7839
refl 7833
law 7841
subst 7835 7827 7510 7840 7842
+ 1 7830
= 7831 7844
spec 53 64 1216
refl 7828
law 7847
subst 7845 7826 64 7846 7848
subst 7832 7833 7682 7843 7849
* 7533 289
+ 7829 7836
= 7851 7852
* 7511 8
* 7511 5
* 7511 1
+ 7855 7856
= 7854 7857
all 7858
spec 74 64 1216
spec 7859 51 7860
spec 7853 112 7861
subst 7825 7828 7682 7850 7862
refl 7692
law 7864
subst 7824 7690 7682 7863 7865
subst 7696 7697 7683 7822 7866
* 7679 1
+ 7836 7808
= 7868 7869
* 7584 1
+ 7856 59
= 7871 7872
all 7873
spec 80 64 1216
spec 7874 7674 7875
spec 7870 7676 7876
subst 7681 7692 7683 7867 7877
subst 7681 7683 7531 7689 7878
* 7675 356
* 7679 618
= 7881 7868
= 618 1
spec 7273 51 7274
= 1 7049
= 7049 1
+ 112 0
s 7887
= 7056 193
add0 112
law 7890
refl 7888
law 7892
subst 7889 7887 112 7891 7893
addS 112 0
law 7895
subst 7886 7888 356 7894 7896
refl 1124
law 7898
subst 7885 1124 356 7897 7899
subst 7883 1124 7676 7884 7900
refl 7880
law 7902
subst 7882 356 7676 7901 7903
* 1 618
= 7524 7905
= 7523 1
+ 64 7512
+ 7908 17
+ 7533 7536
+ 7910 1
+ 7533 7565
= 7911 7912
spec 7667 7512 7668
spec 7913 17 7914
= 7523 4564
= 7522 1
* 1 7575
* 5 25
+ 7533 59
= 7919 7920
spec 73 5 6922
spec 7921 7511 7922
= 7522 59
= 7505 1
= 7505 42
= 7380 7372
spec 66 112 1216
spec 7927 17 7928
refl 502
law 7930
subst 7926 406 7511 7929 7931
subst 7925 7584 7575 7593 7932
refl 505
law 7934
subst 7924 502 7575 7933 7935
subst 7917 7918 7908 7923 7936
refl 506
law 7938
subst 7916 505 7908 7937 7939
subst 7907 7909 7675 7915 7940
refl 507
law 7942
subst 7906 506 7675 7941 7943
subst 7673 7880 7677 7904 7944
subst 7673 7677 7531 7879 7945
refl 508
law 7947
subst 7672 507 7531 7946 7948
subst 7527 7532 7521 7671 7949
subst 7526 508 7521 7950 7948
+ 7515 7575
+ 7512 7952
+ 7510 7953
+ 64 7954
+ 17 7955
+ 17 7535
+ 7539 7957
+ 7536 7958
+ 7534 7959
+ 7533 7960
+ 112 7961
= 7962 1
+ 17 7954
+ 64 7964
+ 112 7960
+ 7533 7966
= 7967 7551
= 7966 1
+ 17 7953
+ 7510 7970
+ 112 7959
+ 7534 7972
= 7973 7558
= 7972 1
+ 17 7952
+ 7512 7976
+ 112 7958
+ 7536 7978
= 7979 7565
= 7978 1
+ 7515 7576
+ 112 7957
+ 7539 7983
= 7984 7572
refl 7982
law 7986
subst 7985 7576 7517 7583 7987
+ 112 7572
+ 7539 113
= 7989 7990
spec 7580 7515 7581
spec 7991 7575 7992
subst 7981 7982 7518 7988 7993
refl 7977
law 7995
subst 7980 7976 7518 7994 7996
+ 112 7565
+ 7536 113
= 7998 7999
spec 7580 7512 7581
spec 8000 7952 8001
subst 7975 7977 7519 7997 8002
refl 7971
law 8004
subst 7974 7970 7519 8003 8005
+ 112 7558
+ 7534 113
= 8007 8008
spec 7580 7510 7581
spec 8009 7953 8010
subst 7969 7971 7520 8006 8011
refl 7965
law 8013
subst 7968 7964 7520 8012 8014
+ 112 7551
+ 7533 113
= 8016 8017
spec 7580 64 7581
spec 8018 7954 8019
subst 7963 7965 7521 8015 8020
= 7507 113
= 7506 1
* 1 112
+ 1 8024
+ 51 8025
* 8026 7575
* 5 127
+ 5 8028
+ 51 8029
* 8030 7957
= 8031 1
+ 7510 7701
+ 64 8033
+ 7575 8034
+ 7534 7703
+ 7533 8036
+ 7957 8037
= 8038 1
+ 7515 7511
+ 7512 8040
+ 7510 8041
+ 64 8042
+ 5 8043
+ 7539 7535
+ 7536 8045
+ 7534 8046
+ 7533 8047
+ 17 8048
= 8049 1
+ 5 8042
+ 64 8051
+ 17 8047
+ 7533 8053
= 8054 7551
= 8053 1
+ 5 8041
+ 7510 8057
+ 17 8046
+ 7534 8059
= 8060 7558
= 8059 1
+ 5 8040
+ 7512 8063
+ 17 8045
+ 7536 8065
= 8066 7565
+ 17 7572
+ 7539 25
= 8068 8069
spec 7127 7515 7128
spec 8070 7511 8071
refl 8064
law 8073
subst 8067 8063 7952 8072 8074
+ 17 7565
+ 7536 25
= 8076 8077
spec 7127 7512 7128
spec 8078 8040 8079
subst 8062 8064 7953 8075 8080
refl 8058
law 8082
subst 8061 8057 7953 8081 8083
+ 17 7558
+ 7534 25
= 8085 8086
spec 7127 7510 7128
spec 8087 8041 8088
subst 8056 8058 7954 8084 8089
refl 8052
law 8091
subst 8055 8051 7954 8090 8092
+ 17 7551
+ 7533 25
= 8094 8095
spec 7127 64 7128
spec 8096 8042 8097
subst 8050 8052 7955 8093 8098
+ 7511 8034
+ 5 8100
+ 7535 8037
+ 17 8102
= 8103 25
= 8102 1
+ 7511 8033
+ 64 8106
+ 7535 8036
+ 7533 8108
= 8109 7551
= 8108 1
+ 7511 7701
+ 7510 8112
+ 7535 7703
+ 7534 8114
= 8115 7558
= 8114 1
+ 7511 7515
+ 7512 8118
+ 7535 7539
+ 7536 8120
= 8121 7565
spec 7591 7515 7592
refl 8119
law 8124
subst 8122 8118 8040 8123 8125
+ 7535 7565
+ 7536 7589
= 8127 8128
+ 6698 8
+ 6698 1
+ 5 8131
= 8130 8132
all 8133
spec 34 7511 1216
spec 8134 7512 8135
spec 8129 7515 8136
subst 8117 8119 8041 8126 8137
refl 8113
law 8139
subst 8116 8112 8041 8138 8140
+ 7535 7558
+ 7534 7589
= 8142 8143
spec 8134 7510 8135
spec 8144 7701 8145
subst 8111 8113 8042 8141 8146
refl 8107
law 8148
subst 8110 8106 8042 8147 8149
+ 7535 7551
+ 7533 7589
= 8151 8152
spec 8134 64 8135
spec 8153 8033 8154
subst 8105 8107 8043 8150 8155
refl 8101
law 8157
subst 8104 8100 8043 8156 8158
+ 7957 1
+ 17 7589
= 8160 8161
spec 6774 7511 6775
spec 8162 8034 8163
subst 8039 8101 8044 8159 8164
subst 8039 8044 7955 8099 8165
* 51 7575
* 8025 7575
+ 8167 8168
* 51 7957
* 8029 7957
+ 8170 8171
= 8172 1
+ 7575 8168
+ 7957 8171
= 8175 8160
= 8171 1
+ 7510 7515
+ 7908 8178
+ 7534 7539
+ 7910 8180
= 8181 1
+ 7512 8178
+ 64 8183
+ 7536 8180
+ 7533 8185
= 8186 7551
+ 7536 7558
+ 7534 7565
= 8188 8189
+ 7632 1
+ 5 8191
= 7635 8192
all 8193
spec 34 7512 1216
spec 8194 7510 8195
spec 8190 7515 8196
refl 8184
law 8198
subst 8187 8183 8033 8197 8199
spec 7913 8178 7914
subst 8182 8184 8034 8200 8201
* 8024 7575
+ 7918 8203
* 5 7957
* 8028 7957
+ 8205 8206
= 8207 1
+ 7908 8203
+ 7910 8206
= 8210 7911
= 8206 1
* 8024 5
* 8024 7511
+ 8213 8214
* 8028 17
* 8028 7535
+ 8216 8217
= 8218 1
+ 7510 8214
+ 7534 8217
= 8221 7558
= 8217 1
* 112 7511
* 1 8224
* 127 7535
* 5 8226
= 8227 59
= 8226 1
* 406 112
* 7504 127
= 8231 7372
refl 8230
law 8233
subst 8232 406 7511 7929 8234
= 1 8231
* 7504 1
* 127 311
= 8237 8238
all 7394
spec 86 112 1216
spec 8240 17 8241
spec 8239 112 8242
subst 8236 8230 8224 8243 8234
subst 8229 8230 7757 8235 8244
subst 8229 7757 7514 7771 8245
refl 8225
law 8247
subst 8228 8224 7514 8246 8248
* 8028 1
* 5 7380
= 8250 8251
spec 85 112 7377
spec 8252 7511 8253
subst 8223 8225 7515 8249 8254
refl 8220
law 8256
subst 8222 8214 7515 8255 8257
+ 1 8217
= 8218 8259
= 8216 1
* 1 148
* 5 146
= 8263 59
spec 7927 5 7928
refl 8262
law 8266
subst 8264 148 7509 8265 8267
spec 8252 5 8253
subst 8261 8262 7510 8268 8269
refl 8215
law 8271
subst 8260 8213 7510 8270 8272
subst 8219 8220 8178 8258 8273
* 8028 25
+ 8216 8250
= 8275 8276
* 17 252
* 8278 8
* 8278 5
* 8278 1
+ 8280 8281
= 8279 8282
all 8283
spec 74 8024 1216
spec 8284 5 8285
spec 8277 7511 8286
subst 8212 8215 8178 8274 8287
refl 8209
law 8289
subst 8211 8203 8178 8288 8290
+ 1 8206
= 8207 8292
refl 8204
law 8294
subst 8293 7918 7908 7923 8295
subst 8208 8209 8179 8291 8296
* 8029 1
+ 59 8250
= 8298 8299
spec 79 8024 6948
spec 8300 7575 8301
subst 8177 8204 8179 8297 8302
subst 8177 8179 8034 8202 8303
refl 8174
law 8305
subst 8176 8168 8034 8304 8306
+ 1 8171
= 8172 8308
= 8170 1
* 51 7511
+ 218 8311
* 51 7535
+ 2524 8313
= 8314 1
+ 5 8311
+ 17 8313
= 8317 25
spec 56 7511 1216
refl 8316
law 8320
subst 8318 8311 7511 8319 8321
+ 1 8313
= 8314 8323
spec 56 5 1216
refl 8312
law 8326
subst 8324 218 5 8325 8327
subst 8315 8316 7575 8322 8328
* 51 25
+ 2524 55
= 8330 8331
* 51 8
+ 218 55
= 8333 8334
all 8335
spec 74 51 1216
spec 8336 5 8337
spec 8332 7511 8338
subst 8310 8312 7575 8329 8339
refl 8169
law 8341
subst 8309 8167 7575 8340 8342
subst 8173 8174 8035 8307 8343
* 8030 1
+ 55 8298
= 8345 8346
spec 7040 8025 7041
spec 8347 7575 8348
subst 8032 8169 8035 8344 8349
subst 8032 8035 7955 8166 8350
* 8026 502
* 8030 7505
= 8353 8345
refl 8352
law 8355
subst 8354 502 7575 7933 8356
* 1 7505
= 7506 8358
= 723 1
+ 8025 51
+ 8029 51
= 8362 1
+ 51 8024
+ 1 8364
+ 5 289
+ 51 8
= 8366 8367
spec 34 1 1216
spec 33 51 8369
spec 8368 8024 8370
+ 8024 51
+ 1 8372
+ 8028 51
+ 5 8374
= 8375 8
+ 8028 1
+ 1 8028
= 8377 8378
spec 15 8024 1216
spec 8379 51 8380
refl 8373
law 8382
subst 8376 8372 8364 8381 8383
+ 8029 1
+ 5 8377
= 8385 8386
spec 22 8024 6817
spec 8387 51 8388
subst 8363 8373 8365 8384 8389
subst 8363 8365 8026 8371 8390
s 8025
= 1 8362
+ 8025 0
s 8394
+ 8029 0
s 8396
= 8397 193
add0 8025
law 8399
refl 8395
law 8401
subst 8398 8394 8025 8400 8402
addS 8025 0
law 8404
subst 8363 8395 8392 8403 8405
refl 8361
law 8407
subst 8393 8361 8392 8406 8408
= 723 193
= 625 1
* 7676 1
* 7017 5
= 8413 1
+ 55 311
+ 218 7732
= 8416 1
+ 1 311
+ 5 7732
= 8419 8
spec 7927 1 7928
refl 8418
law 8422
subst 8420 311 8024 8421 8423
+ 1 7732
= 8416 8425
refl 8415
law 8427
subst 8426 55 1 7439 8428
subst 8417 8418 8025 8424 8429
* 7017 1
+ 55 7380
= 8431 8432
spec 7040 112 7041
spec 8433 1 8434
subst 8414 8415 8025 8430 8435
= 625 64
refl 361
law 8438
subst 8437 356 7676 7901 8439
subst 8411 8412 8025 8436 8440
refl 501
law 8442
subst 8410 361 8025 8441 8443
subst 8360 8392 8361 8409 8444
subst 8360 8361 8026 8391 8445
refl 503
law 8447
subst 8359 501 8026 8446 8448
subst 8023 8352 8027 8357 8449
subst 8023 8027 7955 8351 8450
refl 504
law 8452
subst 8022 503 7955 8451 8453
subst 7508 7956 7521 8021 8454
subst 7508 7521 508 7951 8455
gen 8456
gen 8457
gen 8458
gen 8459
mp 513 7503 8460
intro 8461
imp 480 6215
all 8463
imp 8464 89
all 8465
imp 8466 89
imp 204 8467
all 8468
spec 8468 1 1216
spec 92 1 1216
mp 92 8470 8471
intro 8472
imp 360 6215
all 8474
imp 8475 89
all 8476
imp 8477 89
imp 436 8478
imp 8468 8479
all 8480
= 7 0
imp 8482 89
all 8483
imp 8484 89
imp 8485 491
all 8486
imp 8487 89
all 8488
imp 8489 89
imp 97 8490
ind 8468
* 6 112
s 8493
* 8494 1
* 238 0
s 8496
= 8495 8497
imp 8498 89
all 8499
imp 8500 89
imp 8485 8501
all 8502
spec 8488 0 1216
spec 181 1 1216
imp 97 186
imp 236 8506
= 722 17
imp 8508 89
all 8509
imp 8510 89
imp 108 2615
imp 8511 8512
all 8513
spec 125 193 1216
spec 8514 0 8515
spec 8507 1 8516
mp 8485 8517 1216
spec 97 1 1216
mp 97 8518 8519
mp 180 8505 8520
intro 8521
dne 8522
intro 8523
gen 8524
mp 8503 8504 8525
intro 8526
intro 8527
mp 8491 8492 8528
spec 5391 5 5392
mp 102 8530 5394
mp 436 8531 1216
mp 204 1216 8532
= 7 618
imp 8534 89
all 8535
imp 8536 89
* 4871 17
s 8538
= 6225 8539
imp 8540 89
all 8541
imp 8542 89
imp 8537 8543
all 8544
imp 8545 89
all 8546
imp 8547 89
* 441 5
= 8549 6437
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
= 113 112
imp 8556 89
all 8557
imp 8558 89
* 571 5
= 8560 6448
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 6206 8567
imp 6376 8568
imp 4869 8569
imp 4862 8570
imp 4448 4915
imp 302 8572
all 8573
* 742 5
s 6473
= 8575 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 436 8583
imp 4996 8584
imp 8574 8585
imp 978 8586
all 8587
= 59 747
imp 8589 89
all 8590
imp 8591 89
imp 421 8592
imp 302 8593
all 8594
* 775 5
* 4134 1
s 8597
= 8596 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 436 8605
imp 432 8606
imp 8595 8607
imp 1225 8608
all 8609
all 8610
spec 457 112 1216
spec 8611 17 8612
spec 8588 17 8613
spec 8571 5 8614
mp 417 8615 1216
mp 428 8616 1216
spec 92 17 1216
mp 8559 8617 8618
mp 797 8619 1216
= 7 620
imp 8621 89
all 8622
imp 8623 89
* 6578 17
s 8625
= 6610 8626
imp 8627 89
all 8628
imp 8629 89
imp 8624 8630
all 8631
imp 8632 89
all 8633
imp 8634 89
= 7 846
imp 8636 89
all 8637
imp 8638 89
* 5140 1
* 5171 17
s 8641
= 8640 8642
imp 8643 89
all 8644
imp 8645 89
imp 8639 8646
all 8647
imp 8648 89
all 8649
imp 8650 89
* 127 8626
+ 8652 17
* 6578 8653
s 8654
= 6610 8655
imp 8656 89
all 8657
imp 8658 89
imp 8624 8659
all 8660
* 17 6437
+ 8662 1
spec 8649 8663 1216
* 775 1
= 8665 5
imp 8666 89
all 8667
imp 8668 89
s 6688
* 6274 8670
* 112 8670
+ 8672 5
* 4871 8673
s 8674
= 1 8655
* 6578 1
s 8677
* 127 8678
+ 8679 1
* 6578 8680
s 8681
* 6580 8678
= 8682 8683
* 5171 1
s 8685
* 5 8686
+ 8687 1
* 5171 8688
s 8689
* 5171 5
s 8691
* 8692 8686
= 8690 8693
all 8694
spec 468 4871 1216
spec 8695 112 8696
spec 8684 5 8697
refl 8675
law 8699
subst 8676 8675 8671 8698 8700
= 1 127
imp 8702 89
* 6580 8626
= 6610 8704
imp 8705 89
all 8706
imp 8707 89
* 5171 252
s 8709
= 8665 8710
imp 8711 89
all 8712
imp 8713 89
* 8710 5
= 8665 8715
imp 8716 89
all 8717
imp 8718 89
imp 8714 8719
= 6530 17
imp 8721 89
all 8722
imp 8723 89
= 6530 69
imp 8725 89
all 8726
imp 8727 89
imp 8724 8728
all 8729
* 193 569
s 8731
spec 322 8732 1216
spec 8730 6274 8733
spec 8720 8670 8734
= 7 252
imp 8736 89
all 8737
imp 8738 89
= 8640 8710
imp 8740 89
all 8741
imp 8742 89
imp 6607 8743
spec 8744 1 1216
spec 209 127 6158
spec 325 1 1216
spec 324 127 8747
mp 8624 8748 1216
mp 4298 8746 8749
mp 8703 8750 1216
mp 8739 8745 8751
mp 6614 8735 8752
mp 8708 1216 8753
intro 8754
* 5171 112
s 8756
* 8710 8757
= 8640 8758
imp 8759 89
all 8760
imp 8761 89
subst 1157 1 127 1216 5748
* 846 747
s 8764
* 8765 1
= 8766 5
imp 8767 89
all 8768
imp 8769 89
* 8670 6274
= 1 8704
* 6580 1
* 1 6580
= 8773 8774
spec 66 6274 1216
spec 8775 8670 8776
refl 8671
law 8778
subst 8772 8671 8771 8777 8779
* 4104 1
= 8781 8626
imp 8782 89
all 8783
imp 8784 89
= 8766 8757
imp 8786 89
all 8787
imp 8788 89
* 8757 5
= 8766 8790
imp 8791 89
all 8792
imp 8793 89
imp 8789 8794
* 986 780
s 8796
* 8797 1
= 8798 17
imp 8799 89
all 8800
imp 8801 89
= 8798 69
imp 8803 89
all 8804
imp 8805 89
imp 8802 8806
all 8807
spec 322 4075 1216
spec 8808 8670 8809
spec 8795 6274 8810
* 4075 17
= 8812 8670
spec 8783 17 1216
mp 8813 8814 1216
intro 8815
mp 8785 8811 8816
subst 8770 8771 8671 8780 8817
subst 8762 127 1 8763 8818
mp 8708 1216 8819
intro 8820
mp 8703 8755 8821
intro 8822
dne 8823
subst 8669 8671 8675 8701 8824
intro 8825
gen 8826
mp 8661 8664 8827
intro 8828
mp 8651 1216 8829
intro 8830
gen 8831
mp 8552 1216 8832
intro 8833
dne 8834
mp 8635 1216 8835
intro 8836
gen 8837
mp 8555 8620 8838
intro 8839
dne 8840
mp 8548 1216 8841
intro 8842
gen 8843
mp 8466 8533 8844
intro 8845
dne 8846
intro 8847
intro 8848
gen 8849
mp 8481 8529 8850
mp 8469 8473 8851
intro 8852
intro 8853
gen 8854
gen 8855
mp 500 8462 8856
intro 8857
s 148
* 17 8859
+ 8860 5
* 112 8861
s 8862
= 8863 1
* 17 17
* 5 8865
* 1 8866
+ 3504 7533
+ 8867 8868
+ 51 8869
s 406
* 8871 8859
= 1 8872
= 8872 1
+ 51 7533
+ 51 3504
* 8875 8876
+ 51 7511
+ 51 7509
* 8878 8879
= 8880 1
+ 8867 7533
+ 8876 8882
* 5 7514
+ 8884 7511
+ 8879 8885
= 8886 1
+ 3504 8882
+ 51 8888
+ 7509 8885
+ 51 8890
= 8891 289
+ 8884 1
+ 7509 8893
+ 7509 1
+ 8884 8895
= 8894 8896
+ 3692 8
+ 3692 1
+ 5 8899
= 8898 8900
all 8901
spec 34 3504 1216
spec 8902 8867 8903
spec 8897 7533 8904
refl 8889
law 8906
subst 8892 8888 8869 8905 8907
+ 8879 1
+ 51 8895
= 8909 8910
+ 7036 1
= 8912 8367
all 8913
spec 23 51 1216
spec 8914 3504 8915
spec 8911 8882 8916
subst 8887 8889 8870 8908 8917
* 51 8876
* 7533 8876
+ 8919 8920
* 51 8879
* 7511 8879
+ 8922 8923
= 8924 1
+ 8876 8920
+ 8879 8923
= 8927 8909
= 8923 1
+ 7533 8867
+ 7511 1
+ 1 7511
= 8931 8932
spec 15 7533 1216
spec 8933 8867 8934
* 7533 3504
+ 7829 8936
* 7511 51
* 7511 7509
+ 8938 8939
= 8940 1
+ 7533 8936
+ 7511 8939
= 8943 8931
= 8939 1
* 1 8865
* 5 8946
* 5 7513
* 17 8948
= 8949 1
* 64 8865
spec 7838 8865 7839
* 59 8865
* 69 7513
* 1 7513
= 8954 8955
= 70 3504
spec 66 5 1216
spec 8957 1 8958
refl 8953
law 8960
subst 8956 59 64 8959 8961
= 1 8954
* 148 1
* 112 59
= 8964 8965
all 8966
spec 86 5 1216
spec 8967 1 8968
spec 84 8865 8969
subst 8963 8953 8947 8970 8961
subst 8950 8953 8951 8962 8971
subst 8950 8951 8867 8952 8972
* 17 3504
* 5 8974
* 112 7509
* 17 8976
= 8977 70
= 8976 1
* 3504 17
* 7509 1
* 5 311
= 8981 8982
spec 85 17 7377
spec 8983 17 8984
* 70 17
* 148 112
= 8987 8024
= 311 8024
spec 66 17 1216
spec 8989 1 8990
refl 8986
law 8992
subst 8988 70 3504 8991 8993
= 1 8987
spec 7768 1 7769
spec 8966 17 8996
subst 8995 8986 8974 8997 8993
subst 8979 8986 8980 8994 8998
subst 8979 8980 8946 8985 8999
refl 8975
law 9001
subst 8978 8974 8946 9000 9002
* 17 311
= 7856 9004
spec 8967 17 8968
spec 9005 3504 9006
subst 8945 8975 8947 9003 9007
subst 8945 8947 8867 8973 9008
refl 8942
law 9010
subst 8944 8936 8867 9009 9011
+ 1 8939
= 8940 9013
spec 53 7533 1216
refl 8937
law 9016
subst 9014 7829 7533 9015 9017
subst 8941 8942 8930 9012 9018
* 7511 289
+ 8938 7856
= 9020 9021
* 7535 8
* 7535 5
+ 9024 7762
= 9023 9025
all 9026
spec 74 7533 1216
spec 9027 51 9028
spec 9022 3504 9029
subst 8929 8937 8930 9019 9030
subst 8929 8930 8882 8935 9031
refl 8926
law 9033
subst 8928 8920 8882 9032 9034
+ 1 8923
= 8924 9036
= 8922 1
* 51 3504
+ 3239 9039
* 51 7509
+ 3239 9041
= 9042 1
+ 51 9039
+ 51 9041
= 9045 289
spec 56 3504 1216
refl 9044
law 9048
subst 9046 9039 3504 9047 9049
+ 1 9041
= 9042 9051
refl 9040
law 9053
subst 9052 3239 51 3319 9054
subst 9043 9044 8876 9050 9055
* 51 289
+ 3239 55
= 9057 9058
spec 8336 51 8337
spec 9059 3504 9060
subst 9038 9040 8876 9056 9061
refl 8921
law 9063
subst 9037 8919 8876 9062 9064
subst 8925 8926 8883 9035 9065
* 8878 1
+ 55 7856
= 9067 9068
spec 7040 7533 7041
spec 9069 8876 9070
subst 8881 8921 8883 9066 9071
subst 8881 8883 8870 8918 9072
* 8875 459
* 8878 8859
= 9075 9067
= 8859 1
+ 3504 51
+ 1 7509
= 8895 9079
spec 15 3504 1216
spec 9080 51 9081
s 3504
+ 7509 51
= 1 9084
= 9084 1
+ 3504 0
s 9087
+ 7509 0
s 9089
= 9090 193
add0 3504
law 9092
refl 9088
law 9094
subst 9091 9087 3504 9093 9095
addS 3504 0
law 9097
subst 9086 9088 9083 9096 9098
refl 9078
law 9100
subst 9085 9078 9083 9099 9101
= 8859 193
refl 459
law 9104
subst 9103 70 3504 8991 9105
subst 9077 9083 9078 9102 9106
subst 9077 9078 8876 9082 9107
refl 9074
law 9109
subst 9076 459 8876 9108 9110
* 1 8859
= 8872 9112
= 8871 1
+ 7533 51
spec 8933 51 8934
s 7533
+ 7511 51
= 1 9118
= 9118 1
+ 7533 0
s 9121
+ 7511 0
s 9123
= 9124 193
add0 7533
law 9126
refl 9122
law 9128
subst 9125 9121 7533 9127 9129
addS 7533 0
law 9131
subst 9120 9122 9117 9130 9132
refl 9115
law 9134
subst 9119 9115 9117 9133 9135
= 8871 193
spec 8989 5 8990
refl 464
law 9139
subst 9137 69 7533 9138 9140
subst 9114 9117 9115 9136 9141
subst 9114 9115 8875 9116 9142
refl 465
law 9144
subst 9113 464 8875 9143 9145
subst 8874 9074 8877 9111 9146
subst 8874 8877 8870 9073 9147
subst 8873 465 8870 9148 9145
+ 8869 51
+ 7509 7511
+ 8884 9151
+ 9152 51
= 9153 1
+ 51 8868
+ 8867 9155
+ 8884 289
+ 51 8893
= 9157 9158
* 17 7538
+ 9160 8
+ 9160 1
+ 5 9162
= 9161 9163
all 9164
spec 34 8867 1216
spec 9165 51 9166
spec 9159 8868 9167
+ 8868 51
+ 8867 9169
+ 9151 51
+ 8884 9171
= 9172 8893
= 9171 1
+ 3504 8875
+ 7509 289
= 9176 8910
spec 8902 51 8903
spec 9177 7533 9178
+ 3504 9115
+ 7509 9118
= 9181 8895
refl 9180
law 9183
subst 9182 9115 8875 9116 9184
+ 9151 1
+ 7509 8931
= 9186 9187
+ 3692 5
+ 9189 1
= 9190 8898
all 9191
spec 23 3504 1216
spec 9192 7533 9193
spec 9188 51 9194
subst 9174 9180 9175 9185 9195
subst 9174 9175 9155 9179 9196
refl 9170
law 9198
subst 9173 9169 9155 9197 9199
+ 9152 1
+ 8884 9186
= 9201 9202
+ 9160 5
+ 9204 1
= 9205 9161
all 9206
spec 23 8867 1216
spec 9207 8868 9208
spec 9203 51 9209
subst 9154 9170 9156 9200 9210
subst 9154 9156 8870 9168 9211
s 8869
= 1 9153
+ 8869 0
s 9215
+ 9152 0
s 9217
= 9218 193
add0 8869
law 9220
refl 9216
law 9222
subst 9219 9215 8869 9221 9223
addS 8869 0
law 9225
subst 9154 9216 9213 9224 9226
refl 9150
law 9228
subst 9214 9150 9213 9227 9229
= 8863 193
= 8862 1
* 1 7533
+ 9233 5
+ 1 9234
* 17 9235
* 5 7511
+ 9237 17
+ 5 9238
* 112 9239
= 9240 1
* 17 9234
+ 70 9242
* 112 9238
+ 148 9244
= 9245 1
+ 3504 9242
+ 7509 9244
= 9248 8895
= 9244 1
* 17 9233
+ 9251 69
* 112 9237
+ 9253 406
= 9254 1
+ 8867 69
+ 8884 406
= 9257 8893
refl 9256
law 9259
subst 9258 69 7533 9138 9260
+ 1 406
= 9254 9262
= 9253 1
* 17 7533
* 1 9265
* 5 8224
= 9267 59
= 8224 1
* 7533 17
spec 9005 17 9006
* 69 17
= 8230 8024
refl 9272
law 9274
subst 9273 69 7533 9138 9275
= 1 8230
* 406 1
* 112 70
= 9278 9279
spec 7768 5 7769
spec 9280 17 9281
subst 9277 9272 9265 9282 9275
subst 9269 9272 9270 9276 9283
subst 9269 9270 8866 9271 9284
refl 9266
law 9286
subst 9268 9265 8866 9285 9287
* 3504 7533
spec 8983 7533 8984
* 70 7533
* 148 7511
= 9292 7512
refl 9291
law 9294
subst 9293 70 3504 8991 9295
= 1 9292
spec 8966 7533 8996
subst 9297 9291 9251 9298 9295
subst 9264 9291 9289 9296 9299
subst 9264 9289 9266 9290 9300
subst 9264 9266 8867 9288 9301
refl 9252
law 9303
subst 9263 9251 8867 9302 9304
subst 9255 9256 8882 9261 9305
+ 9237 1
* 112 9307
+ 9253 311
= 9308 9309
spec 7735 9233 7736
spec 9310 5 9311
subst 9250 9252 8882 9306 9312
refl 9247
law 9314
subst 9249 9242 8882 9313 9315
+ 1 9244
= 9245 9317
refl 9243
law 9319
subst 9318 70 3504 8991 9320
subst 9246 9247 8888 9316 9321
spec 7735 1 7736
spec 6884 9234 9323
subst 9241 9243 8888 9322 9324
subst 9241 8888 8869 8905 9325
= 8862 311
= 8861 1
+ 9234 1
+ 9238 5
= 9330 1
+ 9233 13
+ 9237 8
+ 5 9307
= 9333 9334
* 17 7535
+ 9336 8
+ 9336 1
+ 5 9338
= 9337 9339
all 9340
spec 34 9233 1216
spec 9341 1 9342
spec 9335 5 9343
+ 9233 8
+ 9237 18
= 9346 9307
refl 9345
law 9348
subst 9347 8 13 7085 9349
+ 9238 1
+ 9237 25
= 9351 9352
+ 9336 5
+ 9354 1
= 9355 9337
all 9356
spec 23 9233 1216
spec 9357 5 9358
spec 9353 1 9359
subst 9331 9345 9332 9350 9360
subst 9331 9332 9235 9344 9361
= 8861 13
= 8860 1
* 5 8876
* 17 8879
= 9366 1
+ 5 9233
spec 6184 9233 6185
* 5 3504
+ 6868 9370
* 17 7509
+ 6871 9372
= 9373 1
+ 5 9370
+ 17 9372
= 9376 25
= 9372 1
* 64 17
spec 7838 17 7839
* 59 17
* 69 112
= 9382 8024
refl 9381
law 9384
subst 9383 59 64 8959 9385
= 1 9382
spec 84 17 8969
subst 9387 9381 9370 9388 9385
subst 9378 9381 9379 9386 9389
subst 9378 9379 9233 9380 9390
refl 9375
law 9392
subst 9377 9370 9233 9391 9393
+ 1 9372
= 9373 9395
refl 9371
law 9397
subst 9396 6868 5 6894 9398
subst 9374 9375 9368 9394 9399
spec 6901 3504 6902
subst 9367 9371 9368 9400 9401
subst 9367 9368 9234 9369 9402
= 8860 70
refl 460
law 9405
subst 9404 459 8876 9108 9406
subst 9364 9365 9234 9403 9407
refl 461
law 9409
subst 9363 460 9234 9408 9410
subst 9328 9329 9235 9362 9411
refl 462
law 9413
subst 9327 461 9235 9412 9414
subst 9232 9236 8869 9326 9415
refl 463
law 9417
subst 9231 462 8869 9416 9418
subst 8864 9213 9150 9230 9419
subst 8864 9150 8870 9212 9420
subst 8864 8870 465 9149 9421
gen 9422
gen 9423
gen 9424
mp 469 8858 9425
intro 9426
* 2630 5
* 4075 1
s 9429
= 9428 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
= 58 252
imp 9438 89
all 9439
spec 4868 193 1216
spec 293 1 1216
mp 293 9441 9442
= 113 127
imp 9444 89
all 9445
imp 9446 89
imp 692 186
imp 4742 9448
spec 8514 17 8515
spec 9449 112 9450
+ 193 5
= 9452 17
spec 478 5 1216
+ 6 17
= 9455 1
+ 51 13
+ 168 5
= 1 9458
= 9458 1
+ 51 17
+ 9461 5
= 9462 1
+ 51 18
= 9464 289
refl 8367
law 9466
subst 9465 8 13 7085 9467
+ 9461 1
+ 51 25
= 9469 9470
spec 8914 5 8915
spec 9471 1 9472
subst 9463 8367 9457 9468 9473
= 9458 13
= 168 1
+ 5 51
spec 6184 51 6185
+ 17 51
= 1 9479
= 9479 1
+ 5 0
s 9482
+ 17 0
s 9484
= 9485 193
add0 5
law 9487
refl 9483
law 9489
subst 9486 9482 5 9488 9490
addS 5 0
law 9492
subst 9481 9483 6 9491 9493
refl 9477
law 9495
subst 9480 9477 6 9494 9496
subst 9476 9477 7036 9478 9497
refl 7
law 9499
subst 9475 6 7036 9498 9500
subst 9460 8912 9457 9474 9501
subst 9459 7 9457 9502 9500
+ 289 5
spec 8914 1 8915
spec 8913 5 9505
= 9455 42
= 6 1
spec 15 1 1216
spec 14 51 9509
= 1 9477
= 9477 1
s 3328
= 9483 193
add0 1
law 9515
refl 9513
law 9517
subst 9514 3328 1 9516 9518
addS 1 0
law 9520
subst 9512 9513 193 9519 9521
refl 3346
law 9523
subst 9511 3346 193 9522 9524
subst 9508 3346 289 9510 9525
refl 9452
law 9527
subst 9507 193 289 9526 9528
subst 9456 9504 9457 9506 9529
subst 9456 9457 7 9503 9530
subst 9456 7 17 1216 9531
mp 9453 9454 9532
intro 9533
mp 480 9451 9534
mp 9447 9535 1216
mp 6206 9443 9536
* 5018 5
s 8781
= 9538 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
* 2630 1
* 2629 2629
* 2629 9548
s 9549
= 9547 9550
imp 9551 89
all 9552
= 289 2629
imp 9554 89
all 9555
imp 9556 89
spec 404 437 1216
= 289 625
imp 9559 89
all 9560
imp 9561 89
imp 302 9562
imp 6384 9563
spec 309 168 1216
spec 9564 252 9565
mp 6380 9566 6415
mp 978 9567 1216
mp 9557 9558 9568
* 620 747
s 9570
* 9571 5
s 8766
= 9572 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
* 618 17
* 618 5017
* 9581 9582
+ 9583 5
* 5018 9584
= 9585 9539
imp 9586 89
all 9587
imp 9588 89
* 356 2629
* 2644 9590
+ 9591 1
spec 9578 9592 1216
* 2630 9592
* 4075 9591
s 9595
= 9594 9596
spec 9587 9591 1216
= 9585 1
* 2630 9591
+ 9600 9547
* 5018 9583
+ 9602 9538
= 9603 1
+ 9600 9550
* 5017 5017
* 5017 9606
s 9607
+ 9602 9608
= 9609 1
* 570 9591
s 9611
+ 9600 9612
* 3988 9583
s 9614
+ 9602 9615
= 9616 1
+ 2630 570
* 9618 9591
s 9619
+ 5018 3988
* 9621 9583
s 9622
* 1 9583
s 9624
= 9623 9625
= 1 4104
= 4104 1
+ 356 168
* 9629 569
s 9630
+ 618 356
* 9632 576
s 9633
= 9634 1
+ 2629 570
s 9636
= 1 9621
+ 5018 1
+ 5017 1
s 9640
= 9639 9641
spec 11 2629 1216
spec 9642 570 9643
refl 9618
law 9645
subst 9638 9618 9637 9644 9646
= 9634 193
* 9632 1
+ 628 361
= 9649 9650
+ 620 5
* 9652 1
+ 5623 59
= 9653 9654
all 9655
spec 80 356 1216
spec 9656 168 9657
spec 9651 569 9658
refl 9631
law 9660
subst 9648 9630 9636 9659 9661
subst 9635 9637 9618 9647 9662
* 1 576
s 9664
= 4104 9665
+ 356 17
s 9667
= 1 9632
addS 356 17
law 9670
refl 9629
law 9672
subst 9669 9629 9668 9671 9673
= 620 193
+ 618 112
= 1 9676
refl 9667
law 9678
subst 9677 9667 127 1216 9679
refl 618
law 9681
subst 9675 127 9667 9680 9682
subst 7048 9668 9629 9674 9683
refl 4075
law 9685
subst 9666 618 9629 9684 9686
subst 9628 9631 9618 9663 9687
subst 9627 4075 9618 9688 9686
refl 9620
law 9690
subst 9626 9618 4075 9689 9691
+ 9600 9611
s 9693
+ 9602 9614
s 9695
= 9696 193
= 1 9622
* 9621 1
* 5018 1
* 3988 1
+ 9700 9701
= 9699 9702
+ 9571 5
* 9704 1
* 9571 1
+ 9706 59
= 9705 9707
all 9708
spec 80 2630 1216
spec 9709 570 9710
spec 9703 9591 9711
refl 9619
law 9713
subst 9698 9619 9693 9712 9714
refl 9694
law 9716
subst 9697 9693 9619 9715 9717
addS 9600 9611
law 9719
subst 9617 9694 9620 9718 9720
subst 9617 9620 9596 9692 9721
+ 9602 193
= 9609 9723
= 1 9614
= 9614 1
* 168 2644
* 569 9590
* 9727 9728
* 576 9582
* 1 9730
= 9731 9607
* 356 9581
= 1 9733
= 9733 1
* 356 894
* 618 2348
= 9737 628
refl 9736
law 9739
subst 9738 894 569 1216 9740
+ 9237 7509
+ 7533 9742
+ 5 9743
= 1 9737
= 9737 1
+ 5 7533
* 7676 9747
* 7017 7516
= 9749 1
+ 9747 9742
+ 7516 1
+ 17 8931
= 9752 9753
spec 6774 7533 6775
spec 9754 9742 9755
* 51 9747
* 112 9747
+ 9757 9758
* 51 7516
* 127 7516
+ 9760 9761
= 9762 1
+ 9747 9758
+ 7516 9761
= 9765 9752
= 9761 1
+ 7509 9237
+ 1 3692
= 8899 9769
spec 15 7509 1216
spec 9770 9237 9771
* 112 7533
+ 148 9773
* 127 7511
+ 146 9775
= 9776 1
+ 7509 9773
+ 3692 9775
= 9779 8899
= 9775 1
* 5 406
* 17 7504
= 9783 70
refl 9782
law 9785
subst 9784 406 7511 7929 9786
* 7509 17
* 3692 1
* 17 7380
= 9789 9790
spec 8967 112 8968
spec 9791 17 9792
* 148 17
* 146 112
= 9795 8024
refl 9794
law 9797
subst 9796 148 7509 8265 9798
= 1 9795
* 146 1
* 127 70
= 9801 9802
spec 8240 5 8241
spec 9803 17 9804
subst 9800 9794 9773 9805 9798
subst 9781 9794 9788 9799 9806
subst 9781 9788 9782 9793 9807
subst 9781 9782 9237 9787 9808
refl 9778
law 9810
subst 9780 9773 9237 9809 9811
+ 1 9775
= 9776 9813
refl 9774
law 9815
subst 9814 148 7509 8265 9816
subst 9777 9778 9768 9812 9817
* 127 25
+ 146 7380
= 9819 9820
* 252 8
+ 7382 7033
= 9822 9823
all 9824
spec 74 112 1216
spec 9825 5 9826
spec 9821 7533 9827
subst 9767 9774 9768 9818 9828
subst 9767 9768 9742 9772 9829
refl 9764
law 9831
subst 9766 9758 9742 9830 9832
+ 1 9761
= 9762 9834
= 9760 1
* 51 7533
+ 218 9837
+ 2524 8311
= 9839 1
+ 5 9837
+ 17 8311
= 9842 25
spec 56 7533 1216
refl 9841
law 9845
subst 9843 9837 7533 9844 9846
+ 1 8311
= 9839 9848
refl 9838
law 9850
subst 9849 218 5 8325 9851
subst 9840 9841 9747 9847 9852
spec 8332 7533 8338
subst 9836 9838 9747 9853 9854
refl 9759
law 9856
subst 9835 9757 9747 9855 9857
subst 9763 9764 9751 9833 9858
spec 8433 9747 8434
subst 9750 9759 9751 9859 9860
subst 9750 9751 9744 9756 9861
* 7676 894
* 7017 2348
= 9864 8431
= 2348 1
* 9461 5
* 7676 17
= 9868 1
+ 218 69
+ 2524 406
= 9871 1
+ 5 69
+ 17 406
= 9874 25
refl 9873
law 9876
subst 9875 69 7533 9138 9877
= 9871 9262
refl 9870
law 9880
subst 9879 218 5 8325 9881
subst 9872 9873 9747 9878 9882
= 8412 8415
spec 7040 17 7041
spec 9884 5 9885
subst 9869 9870 9747 9883 9886
= 2348 3504
= 356 1
spec 4565 51 4566
= 1 1124
= 1124 1
= 7888 193
add0 17
law 9894
refl 9485
law 9896
subst 9893 9484 17 9895 9897
addS 17 0
law 9899
subst 9892 9485 168 9898 9900
refl 9479
law 9902
subst 9891 9479 168 9901 9903
subst 9889 9479 9461 9890 9904
refl 894
law 9906
subst 9888 168 9461 9905 9907
subst 9866 9867 9747 9887 9908
refl 9863
law 9910
subst 9865 894 9747 9909 9911
* 1 2348
= 9737 9913
subst 9914 356 7676 7901 9740
subst 9746 9863 9748 9912 9915
subst 9746 9748 9744 9862 9916
subst 9745 9736 9744 9917 9740
+ 5 7509
* 9461 9919
+ 17 3692
* 7676 9921
= 9922 1
+ 7533 9237
+ 9919 9924
+ 7511 9336
+ 9921 9926
= 9927 1
+ 7509 9924
+ 5 9929
+ 3692 9926
+ 17 9931
= 9932 25
= 9931 1
+ 7533 9768
+ 3692 9336
+ 7511 9936
= 9937 8931
refl 9935
law 9939
subst 9938 9768 9742 9772 9940
+ 3692 8931
+ 7511 8899
= 9942 9943
+ 854 8
+ 854 1
+ 5 9946
= 9945 9947
all 9948
spec 34 7509 1216
spec 9949 7533 9950
spec 9944 9237 9951
subst 9934 9935 9743 9941 9952
refl 9930
law 9954
subst 9933 9929 9743 9953 9955
+ 9921 1
+ 17 8899
= 9957 9958
spec 6774 7509 6775
spec 9959 9924 9960
subst 9928 9930 9744 9956 9961
* 51 9919
* 17 9919
+ 9963 9964
* 51 9921
* 112 9921
+ 9966 9967
= 9968 1
+ 9919 9964
+ 9921 9967
= 9971 9957
= 9967 1
+ 69 9372
* 112 3692
+ 406 9975
= 9976 1
+ 7533 9372
+ 7511 9975
= 9979 8931
= 9975 1
* 7533 112
spec 9005 112 9006
* 406 127
= 9984 7372
refl 9382
law 9986
subst 9985 69 7533 9138 9987
= 1 9984
spec 9280 112 9281
subst 9989 9382 9372 9990 9987
subst 9981 9382 9982 9988 9991
subst 9981 9982 9237 9983 9992
refl 9978
law 9994
subst 9980 9372 9237 9993 9995
+ 1 9975
= 9976 9997
refl 9974
law 9999
subst 9998 69 7533 9138 10000
subst 9977 9978 9924 9996 10001
* 112 25
+ 406 311
= 10003 10004
spec 7735 5 7736
spec 10005 7509 10006
subst 9973 9974 9924 10002 10007
refl 9970
law 10009
subst 9972 9964 9924 10008 10010
+ 1 9967
= 9968 10012
= 9966 1
+ 218 9041
* 51 3692
+ 2524 10016
= 10017 1
+ 5 9041
+ 17 10016
= 10020 25
spec 56 7509 1216
refl 10019
law 10023
subst 10021 9041 7509 10022 10024
+ 1 10016
= 10017 10026
refl 10015
law 10028
subst 10027 218 5 8325 10029
subst 10018 10019 9919 10025 10030
spec 8332 7509 8338
subst 10014 10015 9919 10031 10032
refl 9965
law 10034
subst 10013 9963 9919 10033 10035
subst 9969 9970 9925 10011 10036
spec 9884 9919 9885
subst 9923 9965 9925 10037 10038
subst 9923 9925 9744 9962 10039
* 9461 2644
* 7676 9581
= 10042 8412
= 9581 1
* 7676 5
* 7017 17
= 10046 1
+ 218 148
+ 2524 146
= 10049 1
+ 5 148
+ 17 146
= 10052 25
refl 10051
law 10054
subst 10053 148 7509 8265 10055
+ 1 146
= 10049 10057
refl 10048
law 10059
subst 10058 218 5 8325 10060
subst 10050 10051 9919 10056 10061
spec 8433 5 8434
subst 10047 10048 9919 10062 10063
= 9581 3504
refl 2644
law 10066
subst 10065 356 7676 7901 10067
subst 10044 10045 9919 10064 10068
refl 10041
law 10070
subst 10043 2644 9919 10069 10071
* 1 9581
= 9733 10073
refl 9727
law 10075
subst 10074 168 9461 9905 10076
subst 9735 10041 9920 10072 10077
subst 9735 9920 9744 10040 10078
subst 9735 9744 9736 9918 10079
subst 9735 9736 2629 9741 10080
subst 9734 9727 2629 10081 10076
* 5017 1
= 10083 9607
= 1 9730
= 9730 1
* 569 356
* 10087 2629
* 576 618
* 10089 5017
* 1 5017
= 10090 10091
* 576 1
= 10093 9664
spec 66 569 1216
spec 10094 356 10095
refl 10088
law 10097
subst 10092 10087 2629 10096 10098
= 1 10090
* 10089 1
* 576 628
= 10101 10102
* 1168 1
* 747 59
= 10104 10105
all 10106
spec 86 569 1216
spec 10107 356 10108
spec 10103 2629 10109
subst 10100 10088 9728 10110 10098
subst 10086 10088 9548 10099 10111
refl 9728
law 10113
subst 10085 9728 9548 10112 10114
refl 9549
law 10116
subst 10084 9548 9728 10115 10117
subst 9732 2629 9727 10082 10118
* 9581 1
* 3988 10120
* 9733 10093
= 10121 10122
* 4034 59
* 625 1170
= 10124 10125
all 10126
* 5619 59
* 2154 70
= 10128 10129
all 10130
all 10131
spec 412 168 1216
spec 10132 569 10133
spec 10127 2644 10134
spec 10123 9590 10135
subst 9726 9729 9549 10119 10136
refl 9611
law 10138
subst 9725 9611 9549 10137 10139
refl 9605
law 10141
subst 9724 9549 9611 10140 10142
subst 9610 9613 9596 9722 10143
+ 9602 1
= 9603 10145
refl 9601
law 10147
subst 10146 9547 9550 1216 10148
subst 9604 9605 9596 10144 10149
+ 9583 1
* 5018 10151
+ 9602 9700
= 10152 10153
* 9571 8
+ 9572 9706
= 10155 10156
all 10157
spec 74 2630 1216
spec 10158 9591 10159
spec 10154 1 10160
subst 9599 9601 9596 10150 10161
mp 9597 9598 10162
intro 10163
mp 9589 9593 10164
intro 10165
mp 9580 1216 10166
intro 10167
gen 10168
mp 9553 9569 10169
intro 10170
dne 10171
mp 9546 1216 10172
intro 10173
gen 10174
mp 9440 9537 10175
intro 10176
dne 10177
mp 9437 1216 10178
intro 10179
gen 10180
mp 435 1216 10181
intro 10182
dne 10183
intro 10184
intro 10185
intro 10186
intro 10187
gen 10188
gen 10189
gen 10190
gen 10191
mp 458 9427 10192
intro 10193
* 7504 69
= 10195 1
* 112 83
* 112 69
* 127 10198
= 10199 1
* 112 7837
* 146 148
= 1 10202
spec 9803 70 9804
refl 408
law 10205
subst 10203 408 10201 10204 10206
= 10199 7380
= 10198 1
* 17 148
= 1 10210
= 10210 1
= 10210 70
refl 7837
law 10214
subst 10213 70 3504 8991 10215
subst 10212 9370 9233 9391 10216
subst 10211 7837 9233 10217 10215
* 17 64
= 9773 1
* 1 69
= 9782 59
refl 10221
law 10223
subst 10222 69 7533 9138 10224
* 3504 5
spec 8983 5 8984
* 70 5
= 9794 3504
refl 10228
law 10230
subst 10229 70 3504 8991 10231
= 1 9794
spec 8966 5 8996
subst 10233 10228 10219 10234 10231
subst 10220 10228 10226 10232 10235
subst 10220 10226 10221 10227 10236
subst 10220 10221 9233 10225 10237
= 10198 311
refl 83
law 10240
subst 10239 59 64 8959 10241
subst 10209 10219 9233 10238 10242
subst 10209 9233 7837 10218 10243
refl 10197
law 10245
subst 10208 83 7837 10244 10246
subst 10200 10201 408 10207 10247
spec 8239 59 8242
subst 10196 10197 408 10248 10249
gen 10250
gen 10251
gen 10252
gen 10253
mp 413 10194 10254
intro 10255
spec 395 1 1216
mp 302 10257 1216
* 168 1
* 17 8865
s 10260
= 10259 10261
imp 10262 89
all 10263
imp 10264 89
s 59
* 6 10266
= 10267 399
spec 10263 10266 1216
s 64
* 193 10270
* 1 1
* 1 10272
s 10273
= 10271 10274
subst 2894 5 193 1216 2896
* 6 5
s 10277
* 2878 10278
= 10279 1
+ 10272 10273
+ 10272 10281
+ 10272 10282
+ 1 10283
+ 1 10284
+ 1 10285
+ 51 10286
+ 51 10287
* 193 193
* 193 10289
s 10290
* 6 6
* 6 10292
s 10293
= 1 10294
= 10294 1
+ 10287 51
+ 397 398
+ 397 10298
+ 397 10299
+ 5 10300
+ 5 10301
+ 5 10302
+ 51 10303
+ 10304 51
= 10305 1
+ 10286 51
+ 51 10307
+ 10303 51
+ 51 10309
= 10310 289
= 10309 1
+ 51 10285
+ 1 10313
spec 8368 10285 8370
+ 10285 51
+ 1 10316
+ 10302 51
+ 5 10318
= 10319 8
= 10318 1
+ 51 10284
+ 1 10322
spec 8368 10284 8370
+ 10284 51
+ 1 10325
+ 10301 51
+ 5 10327
= 10328 8
= 10327 1
+ 51 10283
+ 1 10331
spec 8368 10283 8370
+ 10283 51
+ 1 10334
+ 10300 51
+ 5 10336
= 10337 8
= 10336 1
+ 51 10282
+ 10272 10340
+ 397 289
+ 397 1
+ 51 10343
= 10342 10344
+ 8865 8
+ 8865 1
+ 5 10347
= 10346 10348
all 10349
spec 34 10272 1216
spec 10350 51 10351
spec 10345 10282 10352
+ 10282 51
+ 10272 10354
+ 10299 51
+ 397 10356
= 10357 10343
= 10356 1
+ 51 10281
+ 10272 10360
spec 10345 10281 10352
+ 10281 51
+ 10272 10363
+ 10298 51
+ 397 10365
= 10366 10343
= 10365 1
+ 51 10273
+ 10272 10369
spec 10345 10273 10352
+ 10273 51
+ 10272 10372
+ 398 51
+ 397 10374
= 10375 10343
+ 398 1
+ 1 398
= 10377 10378
spec 15 10273 1216
spec 10379 51 10380
refl 10373
law 10382
subst 10376 10372 10369 10381 10383
+ 10298 1
+ 397 10377
= 10385 10386
+ 8865 5
+ 10388 1
= 10389 10346
all 10390
spec 23 10272 1216
spec 10391 10273 10392
spec 10387 51 10393
subst 10368 10373 10370 10384 10394
subst 10368 10370 10360 10371 10395
refl 10364
law 10397
subst 10367 10363 10360 10396 10398
+ 10299 1
+ 397 10385
= 10400 10401
spec 10391 10281 10392
spec 10402 51 10403
subst 10359 10364 10361 10399 10404
subst 10359 10361 10340 10362 10405
refl 10355
law 10407
subst 10358 10354 10340 10406 10408
+ 10300 1
+ 397 10400
= 10410 10411
spec 10391 10282 10392
spec 10412 51 10413
subst 10339 10355 10341 10409 10414
subst 10339 10341 10331 10353 10415
refl 10335
law 10417
subst 10338 10334 10331 10416 10418
+ 10301 1
+ 5 10410
= 10420 10421
spec 22 10283 6817
spec 10422 51 10423
subst 10330 10335 10332 10419 10424
subst 10330 10332 10322 10333 10425
refl 10326
law 10427
subst 10329 10325 10322 10426 10428
+ 10302 1
+ 5 10420
= 10430 10431
spec 22 10284 6817
spec 10432 51 10433
subst 10321 10326 10323 10429 10434
subst 10321 10323 10313 10324 10435
refl 10317
law 10437
subst 10320 10316 10313 10436 10438
+ 10303 1
+ 5 10430
= 10440 10441
spec 22 10285 6817
spec 10442 51 10443
subst 10312 10317 10314 10439 10444
subst 10312 10314 10287 10315 10445
refl 10308
law 10447
subst 10311 10307 10287 10446 10448
+ 10304 1
+ 51 10440
= 10450 10451
spec 8914 10286 8915
spec 10452 51 10453
subst 10306 10308 10288 10449 10454
s 10287
= 1 10305
+ 10287 0
s 10458
+ 10304 0
s 10460
= 10461 193
add0 10287
law 10463
refl 10459
law 10465
subst 10462 10458 10287 10464 10466
addS 10287 0
law 10468
subst 10306 10459 10456 10467 10469
refl 10297
law 10471
subst 10457 10297 10456 10470 10472
= 10294 193
= 10293 1
+ 1 10272
+ 1 10476
+ 51 10477
* 289 10478
+ 5 397
+ 5 10480
+ 51 10481
* 7036 10482
= 10483 1
+ 1 10282
+ 10478 10485
+ 5 10299
+ 10482 10487
= 10488 1
+ 10477 10485
+ 51 10490
+ 10481 10487
+ 51 10492
= 10493 289
= 10492 1
+ 10476 10485
+ 1 10496
+ 10480 10487
+ 5 10498
= 10499 8
= 10498 1
+ 10272 10485
+ 1 10502
+ 397 10487
+ 5 10504
= 10505 8
+ 397 8
+ 5 10343
= 10507 10508
spec 10350 1 10351
spec 10509 10282 10510
refl 10503
law 10512
subst 10506 10502 10284 10511 10513
+ 10480 1
= 10515 10508
spec 22 10272 6817
spec 10516 10485 10517
subst 10501 10503 10285 10514 10518
refl 10497
law 10520
subst 10500 10496 10285 10519 10521
+ 10481 1
+ 5 10515
= 10523 10524
spec 22 10476 6817
spec 10525 10485 10526
subst 10495 10497 10286 10522 10527
refl 10491
law 10529
subst 10494 10490 10286 10528 10530
+ 10482 1
+ 51 10523
= 10532 10533
spec 8914 10477 8915
spec 10534 10485 10535
subst 10489 10491 10287 10531 10536
* 51 10478
* 1 10478
+ 10538 10539
* 51 10482
* 5 10482
+ 10541 10542
= 10543 1
+ 10478 10539
+ 10482 10542
= 10546 10532
= 10542 1
* 1 10477
+ 52 10549
* 5 10481
+ 6868 10551
= 10552 1
+ 1 10549
+ 5 10551
= 10555 8
= 10551 1
* 1 10476
+ 10272 10558
* 5 10480
+ 397 10560
= 10561 10343
* 5 8
+ 397 59
= 10563 10564
spec 73 1 6922
spec 10565 10272 10566
refl 10559
law 10568
subst 10562 10558 10281 10567 10569
spec 10565 10476 10566
subst 10557 10559 10282 10570 10571
refl 10554
law 10573
subst 10556 10549 10282 10572 10574
+ 1 10551
= 10552 10576
refl 10550
law 10578
subst 10577 52 1 6930 10579
subst 10553 10554 10485 10575 10580
spec 6937 10477 6938
subst 10548 10550 10485 10581 10582
refl 10545
law 10584
subst 10547 10539 10485 10583 10585
+ 1 10542
= 10543 10587
= 10541 1
* 51 10477
+ 3239 10590
* 51 10481
+ 3239 10592
= 10593 1
+ 51 10590
+ 51 10592
= 10596 289
= 10592 1
* 51 10476
+ 55 10599
* 51 10480
+ 218 10601
= 10602 1
+ 1 10599
+ 5 10601
= 10605 8
= 10601 1
* 51 10272
+ 55 10608
* 51 397
+ 218 10610
= 10611 1
+ 1 10608
+ 5 10610
= 10614 8
spec 56 10272 1216
refl 10613
law 10617
subst 10615 10608 10272 10616 10618
+ 1 10610
= 10611 10620
refl 10609
law 10622
subst 10621 55 1 7439 10623
subst 10612 10613 10476 10619 10624
spec 8336 1 8337
spec 8335 10272 10626
subst 10607 10609 10476 10625 10627
refl 10604
law 10629
subst 10606 10599 10476 10628 10630
+ 1 10601
= 10602 10632
refl 10600
law 10634
subst 10633 55 1 7439 10635
subst 10603 10604 10477 10631 10636
spec 8335 10476 10626
subst 10598 10600 10477 10637 10638
refl 10595
law 10640
subst 10597 10590 10477 10639 10641
+ 1 10592
= 10593 10643
refl 10591
law 10645
subst 10644 3239 51 3319 10646
subst 10594 10595 10478 10642 10647
spec 9059 10477 9060
subst 10589 10591 10478 10648 10649
refl 10540
law 10651
subst 10588 10538 10478 10650 10652
subst 10544 10545 10486 10586 10653
spec 7040 1 7041
spec 7039 10478 10655
subst 10484 10540 10486 10654 10656
subst 10484 10486 10287 10537 10657
* 289 10289
* 7036 10292
= 10660 7037
= 10292 1
* 289 289
* 7036 7036
= 10664 1
+ 289 10476
spec 8913 10476 9505
* 1 289
+ 9057 10668
* 51 7036
* 5 7036
+ 10670 10671
= 10672 1
+ 289 10668
+ 7036 10671
= 10675 8912
= 10671 1
+ 52 10272
+ 6868 397
+ 1 397
= 10679 10680
refl 10678
law 10682
subst 10681 52 1 6930 10683
spec 6937 1 6938
subst 10677 10678 10476 10684 10685
refl 10674
law 10687
subst 10676 10668 10476 10686 10688
+ 1 10671
= 10672 10690
= 10670 1
+ 3239 218
= 10693 1
+ 51 55
+ 51 218
= 10696 289
refl 10695
law 10698
subst 10697 55 1 7439 10699
+ 1 218
= 10693 10701
refl 9058
law 10703
subst 10702 3239 51 3319 10704
subst 10694 10695 289 10700 10705
spec 9059 1 9060
subst 10692 9058 289 10706 10707
refl 10669
law 10709
subst 10691 9057 289 10708 10710
subst 10673 10674 10666 10689 10711
spec 7039 289 10655
subst 10665 10669 10666 10712 10713
subst 10665 10666 10478 10667 10714
* 289 193
* 7036 6
= 10717 7037
refl 10716
law 10719
subst 10718 193 289 9526 10720
* 1 6
= 10292 10722
refl 10289
law 10724
subst 10723 193 289 9526 10725
subst 10662 10716 10663 10721 10726
subst 10662 10663 10478 10715 10727
refl 10659
law 10729
subst 10661 10289 10478 10728 10730
* 1 10292
= 10293 10732
refl 10290
law 10734
subst 10733 193 289 9526 10735
subst 10475 10659 10479 10731 10736
subst 10475 10479 10287 10658 10737
refl 10291
law 10739
subst 10474 10290 10287 10738 10740
subst 10296 10456 10297 10473 10741
subst 10296 10297 10288 10455 10742
subst 10295 10291 10288 10743 10740
+ 51 289
+ 51 10476
* 10745 10746
+ 51 7036
+ 51 10480
* 10748 10749
= 10750 1
+ 1 10485
+ 51 10752
+ 10746 10753
+ 5 10487
+ 51 10755
+ 10749 10756
= 10757 1
+ 10476 10753
+ 51 10759
+ 10480 10756
+ 51 10761
= 10762 289
= 10761 1
+ 10272 10753
+ 1 10765
+ 397 10756
+ 5 10767
= 10768 8
= 10767 1
+ 10272 10752
+ 51 10771
+ 397 10755
+ 51 10773
= 10774 289
= 10773 1
spec 10509 10485 10510
subst 10776 10503 10285 10514 10777
refl 10772
law 10779
subst 10775 10771 10285 10778 10780
spec 10345 10752 10352
subst 10770 10772 10313 10781 10782
refl 10766
law 10784
subst 10769 10765 10313 10783 10785
spec 10516 10753 10517
subst 10764 10766 10314 10786 10787
subst 10764 10314 10287 10315 10788
refl 10760
law 10790
subst 10763 10759 10287 10789 10791
+ 10749 1
+ 51 10515
= 10793 10794
spec 8914 10476 8915
spec 10795 10753 10796
subst 10758 10760 10288 10792 10797
* 51 10746
* 289 10746
+ 10799 10800
* 51 10749
* 7036 10749
+ 10802 10803
= 10804 1
+ 10746 10800
+ 10749 10803
= 10807 10793
= 10803 1
+ 1 10281
+ 10746 10810
+ 5 10298
+ 10749 10812
= 10813 1
+ 10476 10810
+ 51 10815
+ 10480 10812
+ 51 10817
= 10818 289
= 10817 1
+ 10272 10810
+ 1 10821
+ 397 10812
+ 5 10823
= 10824 8
spec 10509 10281 10510
refl 10822
law 10827
subst 10825 10821 10485 10826 10828
spec 10516 10810 10517
subst 10820 10822 10752 10829 10830
refl 10816
law 10832
subst 10819 10815 10752 10831 10833
spec 10795 10810 10796
subst 10814 10816 10753 10834 10835
* 1 10746
+ 10799 10837
* 5 10749
+ 10802 10839
= 10840 1
+ 10746 10837
+ 10749 10839
= 10843 10793
= 10839 1
+ 52 10558
+ 6868 10560
= 10847 1
+ 1 10558
+ 5 10560
= 10850 8
refl 10849
law 10852
subst 10851 10558 10281 10567 10853
+ 1 10560
= 10847 10855
refl 10846
law 10857
subst 10856 52 1 6930 10858
subst 10848 10849 10810 10854 10859
spec 6937 10476 6938
subst 10845 10846 10810 10860 10861
refl 10842
law 10863
subst 10844 10837 10810 10862 10864
+ 1 10839
= 10840 10866
= 10802 1
+ 3239 10599
+ 3239 10601
= 10870 1
+ 51 10599
+ 51 10601
= 10873 289
refl 10872
law 10875
subst 10874 10599 10476 10628 10876
= 10870 10632
refl 10869
law 10879
subst 10878 3239 51 3319 10880
subst 10871 10872 10746 10877 10881
spec 9059 10476 9060
subst 10868 10869 10746 10882 10883
refl 10838
law 10885
subst 10867 10799 10746 10884 10886
subst 10841 10842 10811 10865 10887
spec 7039 10746 10655
subst 10809 10838 10811 10888 10889
subst 10809 10811 10753 10836 10890
refl 10806
law 10892
subst 10808 10800 10753 10891 10893
+ 1 10803
= 10804 10895
refl 10801
law 10897
subst 10896 10799 10746 10884 10898
subst 10805 10806 10754 10894 10899
* 10748 1
+ 55 7037
= 10901 10902
spec 7040 289 7041
spec 10903 10746 10904
subst 10751 10801 10754 10900 10905
subst 10751 10754 10288 10798 10906
* 193 1
s 10908
* 10745 10909
* 10748 10278
= 10911 10901
= 10278 1
+ 10476 51
+ 10480 51
= 10915 1
+ 51 10272
+ 1 10917
spec 8368 10272 8370
+ 10272 51
+ 1 10920
+ 397 51
+ 5 10922
= 10923 8
= 10343 10680
spec 15 10272 1216
spec 10925 51 10926
refl 10921
law 10928
subst 10924 10920 10917 10927 10929
spec 10516 51 10517
subst 10916 10921 10918 10930 10931
subst 10916 10918 10746 10919 10932
s 10476
= 1 10915
+ 10476 0
s 10936
+ 10480 0
s 10938
= 10939 193
add0 10476
law 10941
refl 10937
law 10943
subst 10940 10936 10476 10942 10944
addS 10476 0
law 10946
subst 10916 10937 10934 10945 10947
refl 10914
law 10949
subst 10935 10914 10934 10948 10950
= 10278 193
= 10277 1
* 289 1
* 7036 5
= 10955 1
+ 55 10272
+ 218 397
= 10958 10680
refl 10957
law 10960
subst 10959 55 1 7439 10961
spec 7039 1 10655
subst 10956 10957 10476 10962 10963
= 10277 64
refl 10908
law 10966
subst 10965 193 289 9526 10967
subst 10953 10954 10476 10964 10968
refl 10909
law 10970
subst 10952 10908 10476 10969 10971
subst 10913 10934 10914 10951 10972
subst 10913 10914 10746 10933 10973
refl 10910
law 10975
subst 10912 10909 10746 10974 10976
* 1 10278
= 10279 10978
s 193
= 2878 1
+ 289 51
+ 7036 51
= 10983 1
+ 51 3346
+ 51 9477
= 10986 289
refl 10985
law 10988
subst 10987 3346 289 9510 10989
spec 8913 51 9505
subst 10984 10985 10745 10990 10991
s 289
= 1 10983
+ 289 0
s 10995
+ 7036 0
s 10997
= 10998 193
add0 289
law 11000
refl 10996
law 11002
subst 10999 10995 289 11001 11003
addS 289 0
law 11005
subst 10984 10996 10993 11004 11006
refl 10982
law 11008
subst 10994 10982 10993 11007 11009
= 2878 193
refl 10980
law 11012
subst 11011 193 289 9526 11013
subst 10981 10993 10982 11010 11014
subst 10981 10982 10745 10992 11015
* 10980 10909
refl 11017
law 11018
subst 10979 10980 10745 11016 11019
subst 10280 10910 10747 10977 11020
subst 10280 10747 10288 10907 11021
subst 10280 10288 10291 10744 11022
subst 10275 193 5 10276 11023
mp 10268 10269 11024
intro 11025
mp 10265 1216 11026
intro 11027
gen 11028
mp 196 10258 11029
intro 11030
dne 11031
intro 11032
gen 11033
mp 405 10256 11034
intro 11035
spec 198 1 1216
= 0 1
imp 11038 89
imp 302 11039
spec 189 0 1216
spec 11040 1 11041
mp 302 11042 1216
subst 1157 1 0 1216 5748
mp 11038 11043 11044
intro 11045
mp 192 11037 11046
intro 11047
gen 11048
mp 396 11036 11049
intro 11050
imp 383 89
all 11052
= 5412 17
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 673 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
* 193 5
spec 373 11064 1216
spec 11063 17 11065
imp 681 89
all 11067
imp 11068 89
spec 11067 1 1216
imp 5419 681
* 438 1
+ 11072 5
= 11073 569
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 2293 11078
imp 11079 89
imp 11080 2302
all 11081
= 376 576
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 242 11087
imp 11088 89
= 576 244
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 242 11094
imp 11095 89
imp 11089 11096
all 11097
all 11098
spec 387 112 1216
spec 11099 17 11100
spec 11082 5 11101
spec 11071 1 11102
mp 383 11103 1216
mp 251 11070 11104
intro 11105
mp 11069 1216 11106
intro 11107
gen 11108
mp 11053 11066 11109
intro 11110
dne 11111
gen 11112
gen 11113
gen 11114
mp 394 11051 11115
intro 11116
mp 382 1216 5558
intro 11118
dne 11119
mp 242 1216 11120
mp 380 1216 1216
intro 11122
intro 11123
mp 382 1216 11124
intro 11125
dne 11126
spec 521 1 1216
= 252 1
= 1 5571
subst 11130 376 127 1216 5582
subst 11129 376 244 5583 11131
mp 245 11128 11132
intro 11133
mp 523 1216 11134
intro 11135
gen 11136
mp 379 11127 11137
intro 11138
dne 11139
mp 248 11121 11140
intro 11141
intro 11142
gen 11143
gen 11144
gen 11145
gen 11146
mp 388 11117 11147
intro 11148
= 362 168
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 360 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 372 11159
all 11160
= 7 168
imp 11162 89
all 11163
imp 11164 89
+ 10259 5
= 11166 0
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11165 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
ind 372
+ 58 0
= 11178 0
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 293 11183
imp 11184 89
spec 11174 0 1216
mp 293 1216 9442
* 193 0
+ 11188 0
= 11189 0
spec 11180 0 1216
* 6 0
+ 11192 0
= 11193 1
mul0 193
law 11195
add0 11188
law 11197
subst 11194 11188 0 11196 11198
mp 11190 11191 11199
intro 11200
mp 11182 11187 11201
intro 11202
mp 11185 11186 11203
intro 11204
mp 11176 11177 11205
+ 628 5
= 11207 356
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 8537 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
mp 366 1216 1216
intro 11218
intro 11219
mp 368 1216 11220
intro 11221
dne 11222
+ 5623 5
= 11224 618
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 8624 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
= 6 356
imp 11235 89
= 2564 618
imp 11237 89
all 11238
imp 11239 89
+ 628 168
= 11241 356
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 11240 11246
imp 11247 89
spec 11232 6 1216
imp 9476 89
= 2570 5
imp 11251 89
all 11252
imp 11253 89
imp 11250 11254
imp 2615 11255
spec 210 6 1216
spec 11256 356 11257
mp 4763 11258 1216
mp 11236 11259 1216
mp 11240 1216 11260
+ 361 6
= 11262 168
spec 11243 1 1216
+ 625 168
= 11265 1
s 362
s 5605
= 11268 193
refl 11267
law 11270
subst 11269 362 17 1216 11271
addS 361 5
law 11273
subst 11266 11267 168 11272 11274
mp 11263 11264 11275
intro 11276
mp 11245 11261 11277
intro 11278
mp 11248 11249 11279
intro 11280
mp 11234 1216 11281
intro 11282
+ 628 0
= 11284 356
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 6384 11289
imp 11290 89
spec 11232 0 1216
spec 293 112 1216
mp 6384 1216 11293
* 356 193
+ 11295 0
= 11296 168
spec 11286 193 1216
+ 6053 0
= 11299 1
+ 361 356
= 5894 1
+ 64 1
+ 64 168
= 11303 11304
= 1 618
= 1 168
refl 6
law 11308
subst 11307 6 356 1216 11309
refl 356
law 11311
subst 11306 356 6 11310 11312
+ 58 6
refl 11314
law 11315
subst 11305 6 356 11313 11316
subst 11302 11262 168 11275 11317
mulS 356 1
law 11319
add0 11295
law 11321
subst 11300 11295 11301 11320 11322
subst 11300 11301 168 11318 11323
mp 11297 11298 11324
intro 11325
mp 11288 11294 11326
intro 11327
mp 11291 11292 11328
intro 11329
mp 11234 1216 11330
intro 11331
mp 11236 11283 11332
intro 11333
dne 11334
mp 11234 1216 11335
intro 11336
gen 11337
mp 365 11223 11338
intro 11339
dne 11340
intro 11341
mp 368 1216 5783
intro 11343
dne 11344
mp 360 11342 11345
mp 11217 1216 11346
intro 11347
gen 11348
mp 371 1216 11349
intro 11350
dne 11351
intro 11352
gen 11353
mp 11161 11206 11354
gen 11355
mp 374 11149 11356
intro 11357
= 8 356
imp 11359 89
all 11360
imp 11361 89
imp 11362 341
imp 302 11363
all 11364
imp 11365 345
imp 11366 89
imp 11367 89
imp 302 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 353 11373
all 11374
= 8 0
imp 11376 89
all 11377
imp 11378 89
imp 11379 341
imp 302 11380
all 11381
imp 11382 200
imp 11383 89
imp 11384 89
imp 302 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
ind 353
= 59 168
imp 11392 89
all 11393
imp 11394 89
imp 11379 11395
imp 302 11396
all 11397
imp 102 89
imp 11398 11399
imp 11400 89
imp 11401 89
imp 293 11402
imp 11403 89
spec 11388 193 1216
= 289 0
imp 11406 89
all 11407
imp 11408 89
spec 181 0 1216
imp 108 302
imp 298 11411
all 11412
spec 125 51 1216
spec 11413 1 11414
spec 11412 0 11415
mp 302 11416 1216
mp 11379 11417 1216
mp 11409 11410 11418
intro 11419
dne 11420
intro 11421
intro 11422
gen 11423
mp 11398 1216 11424
mp 102 11425 5394
intro 11426
mp 11401 11187 11427
intro 11428
mp 11404 11405 11429
intro 11430
mp 11390 11391 11431
= 8 618
imp 11433 89
all 11434
imp 11435 89
imp 11436 341
imp 302 11437
all 11438
imp 692 89
imp 11439 11440
imp 11441 89
imp 11442 89
imp 302 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
* 5 168
= 289 11449
imp 11450 89
all 11451
imp 11452 89
* 17 356
= 59 11454
imp 11455 89
all 11456
imp 11457 89
imp 11362 11458
imp 302 11459
all 11460
= 113 11449
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11461 11466
imp 11467 89
imp 11468 89
imp 11453 11469
imp 11470 89
spec 11446 10722 1216
= 289 168
imp 11473 89
all 11474
imp 11475 89
spec 309 1 1216
spec 308 6 11477
mp 302 11478 1216
spec 293 5 1216
mp 11476 11479 11480
mp 11453 1216 11481
imp 11307 89
= 70 112
imp 11484 89
all 11485
imp 11486 89
= 70 148
imp 11488 89
all 11489
imp 11490 89
imp 11487 11491
spec 322 1 1216
spec 321 5 11493
spec 11492 168 11494
imp 421 473
imp 302 11496
spec 11497 1 1216
mp 302 11498 1216
spec 324 17 8747
spec 209 168 6158
mp 11362 11501 1216
mp 11483 11502 1216
mp 360 11500 11503
mp 337 11499 11504
mp 341 11495 11505
mp 11458 1216 11506
intro 11507
= 64 11449
spec 11456 5 1216
= 3504 11454
subst 1157 1 168 1216 5748
* 1 356
= 361 11513
spec 66 168 1216
spec 11514 5 11515
subst 11511 168 1 11512 11516
mp 11509 11510 11517
intro 11518
mp 11458 1216 11519
intro 11520
mp 11483 11508 11521
intro 11522
dne 11523
intro 11524
intro 11525
gen 11526
mp 11461 1216 11527
= 8 11449
imp 11529 89
all 11530
imp 11531 89
spec 4557 1 4558
spec 6325 10722 11533
mp 121 11534 1216
spec 332 1 1216
spec 331 6 11536
mp 11476 11537 11480
mp 11532 11535 11538
mp 11465 11528 11539
intro 11540
mp 11468 11482 11541
intro 11542
mp 11471 11472 11543
intro 11544
intro 11545
mp 121 1216 1216
intro 11547
intro 11548
mp 346 1216 11549
intro 11550
dne 11551
mp 121 11546 11552
intro 11553
mp 344 1216 1216
intro 11555
intro 11556
mp 346 1216 11557
intro 11558
dne 11559
mp 344 11554 11560
intro 11561
mp 347 1216 1216
intro 11563
intro 11564
mp 349 1216 11565
intro 11566
dne 11567
mp 347 11562 11568
intro 11569
mp 349 1216 4720
intro 11571
dne 11572
mp 302 11570 11573
intro 11574
mp 350 11575 1216
mp 11448 1216 11576
intro 11577
gen 11578
mp 352 1216 11579
intro 11580
dne 11581
intro 11582
gen 11583
mp 11375 11432 11584
gen 11585
mp 355 11358 11586
intro 11587
+ 6871 1
= 11589 69
imp 11590 89
all 11591
imp 11592 89
= 25 6871
imp 11594 89
all 11595
imp 11596 89
= 113 7721
imp 11598 89
all 11599
imp 11600 89
+ 7721 1
= 11602 5
imp 11603 89
all 11604
imp 11605 89
imp 11606 121
imp 11601 11607
spec 6326 6868 6327
spec 11608 59 11609
= 5 6868
spec 6165 6868 6166
= 1 6871
refl 6868
law 11614
subst 11613 6868 5 6894 11615
mp 11611 11612 11616
mp 11597 11610 11617
= 11602 148
imp 11619 89
all 11620
imp 11621 89
imp 302 11622
imp 8559 11623
= 147 7732
imp 11625 89
all 11626
imp 11627 89
imp 108 11628
imp 6376 11629
all 11630
= 4290 112
imp 11632 89
all 11633
imp 11634 89
* 252 17
+ 11636 1
= 11637 148
imp 11638 89
all 11639
imp 11640 89
imp 108 11641
imp 11635 11642
all 11643
all 11644
spec 157 5 1216
spec 11645 5 11646
spec 11631 51 11647
spec 11624 1 11648
mp 4755 11649 4757
mp 302 11650 1216
mp 11593 11618 11651
intro 11652
gen 11653
gen 11654
mp 333 11588 11655
intro 11656
+ 9479 1
= 11658 9477
imp 11659 89
all 11660
imp 11661 89
= 7600 18
imp 11663 89
all 11664
imp 11665 89
imp 11666 6323
all 11667
spec 166 5 1216
spec 11668 1 11669
spec 164 51 11670
= 169 9477
imp 11672 89
all 11673
imp 11674 89
= 11658 168
imp 11676 89
all 11677
imp 11678 89
+ 1124 1
= 11680 356
imp 11681 89
all 11682
imp 11683 89
= 11680 5
imp 11685 89
all 11686
imp 11687 89
imp 2615 11688
imp 11684 11689
+ 7049 1
= 11691 17
imp 11692 89
all 11693
imp 11694 89
= 11691 5
imp 11696 89
all 11697
imp 11698 89
imp 108 11699
imp 11695 11700
all 11701
spec 125 9477 1216
spec 11702 6 11703
spec 11690 3346 11704
= 9477 6
imp 9481 11688
spec 110 9477 1216
spec 11707 6 11708
subst 11307 6 7036 9498 11309
subst 9481 7036 6 11710 9478
mp 11706 11709 11711
mp 11679 11705 11712
= 7 9477
imp 11714 89
all 11715
imp 11716 89
= 722 168
imp 11718 89
all 11719
imp 11720 89
imp 186 2615
imp 11721 11722
spec 3391 193 3392
spec 11723 3346 11724
mp 173 11725 1216
= 193 3346
imp 9508 186
spec 110 193 1216
spec 11728 3346 11729
subst 9511 3346 289 9510 9524
subst 9508 289 3346 11731 9526
mp 11727 11730 11732
mp 11717 11726 11733
mp 11675 11713 11734
mp 11662 11671 11735
intro 11736
gen 11737
gen 11738
mp 326 11657 11739
intro 11740
= 7380 406
imp 11742 89
all 11743
imp 11744 89
* 112 64
= 11746 69
spec 11743 64 1216
* 127 7533
= 11749 1
* 311 5
* 7732 17
= 11752 3504
refl 11751
law 11754
subst 11753 311 17 1216 11755
= 1 11752
spec 8240 1 8241
spec 7767 5 11758
subst 11757 11751 11746 11759 11755
subst 11750 11751 69 11756 11760
mp 11747 11748 11761
intro 11762
mp 11745 1216 11763
intro 11764
gen 11765
mp 314 1216 11766
intro 11767
dne 11768
intro 11769
gen 11770
gen 11771
gen 11772
mp 323 11741 11773
intro 11774
+ 3239 1
= 11776 69
imp 11777 89
all 11778
imp 11779 89
= 289 3239
imp 11781 89
all 11782
imp 11783 89
= 11776 5
imp 11785 89
all 11786
imp 11787 89
imp 11788 302
imp 11784 11789
spec 11413 3239 11414
spec 11790 59 11791
= 51 3239
= 51 1
imp 11794 302
spec 110 51 1216
spec 11795 3239 11796
= 1 3239
refl 3239
law 11799
subst 11798 3239 51 3319 11800
mp 11793 11797 11801
mp 11784 11792 11802
= 11776 148
imp 11804 89
all 11805
imp 11806 89
imp 302 11807
imp 550 11808
= 6395 7732
imp 11810 89
all 11811
imp 11812 89
imp 108 11813
imp 417 11814
all 11815
spec 6410 5 6411
spec 11816 51 11817
spec 11809 1 11818
mp 298 11819 1216
mp 302 11820 1216
mp 11780 11803 11821
intro 11822
intro 11823
gen 11824
gen 11825
mp 310 11775 11826
intro 11827
imp 97 293
spec 175 0 1216
spec 11829 1 11830
mp 97 11831 8519
gen 11832
mp 294 11828 11833
intro 11834
s 8028
+ 11836 1
= 11837 258
imp 11838 89
all 11839
imp 11840 89
+ 263 8028
= 51 11842
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
imp 11841 11847
imp 11848 89
imp 3217 11849
imp 236 11850
all 11851
all 11852
imp 11853 3229
imp 11854 89
imp 11855 89
imp 3210 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
spec 285 51 1216
s 7509
+ 11863 1
= 11864 3270
imp 11865 89
all 11866
imp 11867 89
+ 3275 7509
= 51 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11868 11874
imp 11875 89
imp 3268 11876
imp 236 11877
all 11878
all 11879
imp 11880 3288
imp 11881 89
imp 11882 89
imp 3253 11883
imp 11884 89
spec 11859 51 1216
mp 11880 1216 3404
mp 3253 11887 3364
intro 11888
mp 11882 3365 11889
intro 11890
mp 11885 11886 11891
intro 11892
mp 11861 11862 11893
intro 11894
gen 11895
mp 288 11835 11896
intro 11897
spec 3391 1 3392
spec 8513 5 11899
spec 2859 1 2860
mp 108 11901 1216
mp 187 11902 1216
mp 186 11900 11903
mp 204 11904 1216
mp 3369 3370 11905
intro 11906
dne 11907
intro 11908
intro 11909
gen 11910
gen 11911
mp 215 11898 11912
intro 11913
mp 192 11037 1216
= 619 112
imp 11916 89
all 11917
imp 11918 89
spec 11917 1 1216
+ 618 5
= 11921 1
= 1 133
refl 135
law 11924
subst 11923 135 17 1216 11925
subst 6687 17 135 11926 6694
= 11921 128
+ 51 4564
+ 112 193
+ 127 6
= 1 11931
= 11931 1
+ 112 289
+ 127 7036
= 11935 1
+ 51 113
+ 51 4380
= 11938 289
spec 7273 1 7274
refl 11937
law 11941
subst 11939 113 4564 11940 11942
+ 127 289
+ 51 128
= 11944 11945
spec 7285 51 7286
spec 11946 1 11947
subst 11936 11937 11929 11943 11948
= 11931 128
refl 11930
law 11951
subst 11950 193 289 9526 11952
subst 11933 11934 11929 11949 11953
subst 11932 11930 11929 11954 11952
+ 7676 1
+ 7017 5
= 11957 1
+ 7017 1
= 11959 11945
spec 8914 112 8915
spec 11960 1 11961
subst 11958 11937 11929 11943 11962
= 11921 13
refl 722
law 11965
subst 11964 356 7676 7901 11966
subst 11922 11956 11929 11963 11967
subst 11922 11929 11930 11955 11968
subst 11928 193 5 10276 11969
subst 11922 135 17 11927 11970
mp 8508 11920 11971
intro 11972
mp 11919 1216 11973
intro 11974
gen 11975
mp 196 11915 11976
intro 11977
dne 11978
mp 8511 1216 11979
intro 11980
= 112 1
= 112 113
= 1 7887
refl 9484
law 11985
subst 11984 9484 17 9895 11986
subst 11983 0 1 11044 11987
subst 11982 25 5 1216 11988
mp 37 1216 11989
intro 11990
dne 11991
mp 8511 1216 11992
intro 11993
mp 192 11981 11994
intro 11995
dne 11996
mp 8511 1216 11997
intro 11998
gen 11999
mp 107 1216 12000
intro 12001
dne 12002
intro 12003
intro 12004
gen 12005
gen 12006
mp 211 11914 12007
intro 12008
imp 186 89
= 8 168
imp 12011 89
all 12012
imp 12013 89
imp 12010 12014
all 12015
imp 206 12016
all 12017
imp 97 89
imp 12019 11379
all 12020
ind 206
mp 97 1216 8519
intro 12023
dne 12024
intro 12025
gen 12026
mp 12021 12022 12027
= 25 356
imp 12029 89
all 12030
imp 12031 89
spec 175 1 1216
spec 174 17 12033
imp 11440 421
spec 12035 1 1216
= 619 6
imp 12037 89
all 12038
imp 12039 89
imp 692 12040
spec 175 17 1216
spec 12041 1 12042
mp 121 12043 1216
subst 3388 193 5 10276 12044
mp 8511 1216 12045
intro 12046
mp 345 12036 12047
mp 337 12034 12048
subst 11436 193 5 10276 12049
mp 12032 1216 12050
intro 12051
gen 12052
mp 196 11915 12053
intro 12054
dne 12055
mp 12014 1216 12056
intro 12057
spec 97 6 1216
subst 11362 0 1 11044 12059
mp 12014 1216 12060
intro 12061
mp 192 12058 12062
intro 12063
dne 12064
intro 12065
gen 12066
intro 12067
gen 12068
mp 12018 12028 12069
mp 207 12009 12070
intro 12071
= 193 0
imp 12073 89
= 6 193
imp 12075 89
all 12076
imp 12077 89
imp 12074 12078
imp 198 12079
all 12080
= 0 0
imp 12082 89
= 0 193
imp 12084 89
all 12085
imp 12086 89
imp 12083 12087
ind 198
refl 0
law 12090
mp 12082 1216 12091
intro 12092
dne 12093
intro 12094
mp 12088 12089 12095
= 193 193
spec 12076 1 1216
refl 193
law 12099
mp 12097 12098 12100
intro 12101
intro 12102
intro 12103
gen 12104
mp 12081 12096 12105
mp 199 12072 12106
intro 12107
mp 186 11900 1216
spec 110 1 1216
spec 109 5 12110
subst 2894 5 1 1216 2896
mp 1157 12111 12112
mp 204 12109 12113
mp 3369 3370 12114
intro 12115
intro 12116
gen 12117
gen 12118
mp 190 12108 12119
intro 12120
nz 1
law 12122
+ 5 193
= 12124 9482
+ 1 6
= 12126 3328
= 6 0
imp 12127 12128
+ 1 168
= 12130 13
= 168 5
imp 12131 12132
all 12133
spec 46 193 1216
spec 12134 0 12135
spec 12129 5 12136
+ 17 6
= 12138 1
= 1 9484
refl 9482
law 12141
subst 12140 9482 5 9488 12142
subst 9460 5 9482 12143 1216
+ 17 7036
= 12145 1
+ 17 289
= 12147 9470
spec 7127 51 7128
spec 12148 1 12149
subst 12146 8367 9457 9468 12150
= 12138 25
refl 12124
law 12153
subst 12152 193 289 9526 12154
subst 12139 8366 9457 12151 12155
subst 12139 9457 7 9503 12156
subst 12139 7 9482 12144 12157
mp 12125 12137 12158
mp 12073 12123 12159
mp 89 1216 12160
intro 12161
gen 12162
mp 179 1216 12163
intro 12164
dne 12165
intro 12166
gen 12167
mp 182 12121 12168
intro 12169
spec 11719 1 1216
+ 356 5
= 12172 193
= 1 135
refl 25
law 12175
subst 12174 25 5 1216 12176
subst 2894 5 25 12177 2896
= 12172 1
+ 51 42
s 25
s 135
= 1 12182
= 12182 1
+ 42 51
+ 5 112
+ 12186 51
= 12187 1
+ 1 9461
spec 8368 17 8370
+ 1 9479
+ 5 1124
= 12192 8
refl 12191
law 12194
subst 12193 9479 9461 9890 12195
+ 12186 1
= 12197 7125
spec 22 17 6817
spec 12198 51 12199
subst 12188 12191 12189 12196 12200
subst 12188 12189 12180 12190 12201
s 42
= 1 12187
+ 42 0
s 12205
+ 12186 0
s 12207
= 12208 193
add0 42
law 12210
refl 12206
law 12212
subst 12209 12205 42 12211 12213
addS 42 0
law 12215
subst 12188 12206 12203 12214 12216
refl 12185
law 12218
subst 12204 12185 12203 12217 12219
= 12182 193
spec 4565 1 4566
refl 12181
law 12223
subst 12221 25 42 12222 12224
subst 12184 12203 12185 12220 12225
subst 12184 12185 12180 12202 12226
subst 12183 12181 12180 12227 12224
+ 7676 5
= 12229 1
+ 51 135
= 12231 289
refl 9470
law 12233
subst 12232 25 42 12222 12234
= 11956 11937
spec 8914 17 8915
spec 12236 1 12237
subst 12230 9470 12180 12235 12238
= 12172 13
refl 169
law 12241
subst 12240 168 9461 9905 12242
subst 12179 9469 12180 12239 12243
subst 12179 12180 12181 12228 12244
subst 12173 25 5 12178 12245
mp 170 12171 12246
intro 12247
mp 11721 1216 12248
intro 12249
gen 12250
mp 107 1216 12251
intro 12252
dne 12253
intro 12254
gen 12255
gen 12256
mp 176 12170 12257
intro 12258
spec 130 1 1216
+ 113 5
= 12261 18
= 7600 113
= 4380 112
imp 12263 12264
= 4229 8
= 4228 5
imp 12266 12267
all 12268
spec 40 113 1216
spec 12269 17 12270
spec 12265 5 12271
+ 4380 17
= 12273 1
+ 1 12186
+ 133 5
= 1 12276
= 12276 1
+ 17 127
+ 12279 5
= 12280 1
+ 5 4564
spec 32 112 7143
+ 17 4380
= 12284 25
refl 7125
law 12286
subst 12285 113 4564 11940 12287
+ 12279 1
+ 17 128
= 12289 12290
spec 6774 112 6775
spec 12291 1 12292
subst 12281 7125 12282 12288 12293
subst 12281 12282 12275 12283 12294
= 12276 13
spec 7273 5 7274
refl 159
law 12298
subst 12296 135 12186 12297 12299
subst 12278 12197 12275 12295 12300
subst 12277 159 12275 12301 12299
+ 4564 5
+ 5 127
+ 12304 17
= 12305 1
+ 1 135
+ 5 133
= 12308 8
refl 12307
law 12310
subst 12309 135 12186 12297 12311
+ 12304 1
= 12313 7294
spec 22 112 6817
spec 12314 5 12315
subst 12306 12307 12275 12312 12316
= 12273 42
refl 12261
law 12319
subst 12318 113 4564 11940 12320
subst 12274 12303 12275 12317 12321
subst 12274 12275 159 12302 12322
subst 12274 159 18 1216 12323
mp 12262 12272 12324
mp 114 12260 12325
intro 12326
mp 132 1216 12327
intro 12328
gen 12329
mp 162 1216 12330
intro 12331
dne 12332
intro 12333
gen 12334
gen 12335
gen 12336
mp 167 12259 12337
intro 12338
* 252 112
+ 12340 1
= 12341 146
imp 12342 89
all 12343
imp 12344 89
* 569 127
+ 12346 1
= 12347 12340
imp 12348 89
all 12349
imp 12350 89
+ 7509 7380
+ 12340 12352
= 12353 146
spec 12349 12352 1216
+ 3692 64
+ 12346 12356
= 12357 8024
= 1 6656
refl 532
law 12360
subst 12359 532 127 1216 12361
subst 5573 127 532 12362 5575
* 6656 5
+ 3692 12364
+ 12346 12365
* 6656 1
= 12366 12367
= 1 4380
refl 113
law 12370
subst 12369 113 17 1216 12371
subst 6687 17 113 12372 6694
= 12366 1
+ 7509 854
+ 6700 12375
+ 64 12376
* 532 113
* 6656 4380
= 1 12379
= 12379 1
+ 5 252
* 12382 4564
+ 17 569
* 12384 12304
= 12385 1
+ 64 7509
+ 6700 854
+ 12387 12388
+ 7533 3692
+ 3432 3628
+ 12390 12391
= 12392 1
+ 7509 12388
+ 64 12394
+ 3692 12391
+ 7533 12396
= 12397 7551
+ 3692 6744
+ 3432 8899
= 12399 12400
spec 9949 6700 9950
spec 12401 854 12402
refl 12395
law 12404
subst 12398 12394 12376 12403 12405
+ 12390 1
+ 7533 8899
= 12407 12408
spec 7667 7509 7668
spec 12409 12388 12410
subst 12393 12395 12377 12406 12411
* 5 4564
* 252 4564
+ 12413 12414
* 17 12304
* 569 12304
+ 12416 12417
= 12418 1
+ 12387 12414
+ 12390 12417
= 12421 12407
= 12417 1
+ 7033 12340
+ 7353 12346
= 12425 1
+ 6700 12340
+ 3432 12346
= 12428 6744
spec 7360 112 7361
refl 12427
law 12431
subst 12429 12340 854 12430 12432
+ 1 12346
= 12425 12434
refl 12424
law 12436
subst 12435 7033 6700 7362 12437
subst 12426 12427 12388 12433 12438
* 569 8
+ 7353 7359
= 12440 12441
* 576 8
* 576 5
+ 12444 10093
= 12443 12445
all 12446
spec 74 252 1216
spec 12447 1 12448
spec 12442 112 12449
subst 12423 12424 12388 12439 12450
refl 12420
law 12452
subst 12422 12414 12388 12451 12453
+ 1 12417
= 12418 12455
= 12416 1
+ 59 7509
+ 69 3692
= 12459 9769
refl 12458
law 12461
subst 12460 59 64 8959 12462
spec 6885 1 6886
spec 72 112 12464
subst 12457 12458 12387 12463 12465
refl 12415
law 12467
subst 12456 12413 12387 12466 12468
subst 12419 12420 12389 12454 12469
* 12384 1
+ 70 7359
= 12471 12472
* 135 1
+ 311 59
= 12474 12475
all 12476
spec 80 5 1216
spec 12477 252 12478
spec 12473 4564 12479
subst 12386 12415 12389 12470 12480
subst 12386 12389 12377 12412 12481
* 12382 113
* 12384 4380
= 12484 12471
refl 12483
law 12486
subst 12485 113 4564 11940 12487
* 1 4380
= 12379 12489
spec 6979 5 6980
refl 12378
law 12492
subst 12490 532 12382 12491 12493
subst 12381 12483 12383 12488 12494
subst 12381 12383 12377 12482 12495
subst 12380 12378 12377 12496 12493
+ 6700 7509
+ 64 12498
+ 854 12499
+ 3432 3692
+ 7533 12501
+ 3628 12502
= 12503 1
+ 854 12498
+ 64 12505
+ 3628 12501
+ 7533 12507
= 12508 7551
= 12507 1
+ 854 7509
+ 6700 12511
+ 3628 3692
+ 3432 12513
= 12514 6744
+ 3628 1
+ 1 3628
= 12516 12517
spec 15 854 1216
spec 12518 7509 12519
refl 12512
law 12521
subst 12515 12511 12375 12520 12522
+ 3628 6744
+ 3432 12516
= 12524 12525
+ 3658 8
+ 3658 1
+ 5 12528
= 12527 12529
all 12530
spec 34 854 1216
spec 12531 6700 12532
spec 12526 7509 12533
subst 12510 12512 12376 12523 12534
refl 12506
law 12536
subst 12509 12505 12376 12535 12537
+ 3628 7551
+ 7533 12516
= 12539 12540
spec 12531 64 12532
spec 12541 12498 12542
subst 12504 12506 12377 12538 12543
* 532 1
+ 7509 12545
+ 854 12546
+ 3628 12365
= 12548 12516
= 12365 1
+ 64 6700
+ 7509 12551
+ 7533 3432
+ 3692 12553
= 12554 1
+ 7509 6700
+ 64 12556
+ 3692 3432
+ 7533 12558
= 12559 7551
spec 9770 6700 9771
refl 12557
law 12562
subst 12560 12556 12498 12561 12563
+ 3692 7551
= 12565 12408
spec 9949 64 9950
spec 12566 6700 12567
subst 12555 12557 12499 12564 12568
= 12365 8899
= 12364 1
* 12382 1
* 12384 5
= 12573 1
+ 59 7033
+ 69 7353
= 12576 1
+ 64 7033
+ 7533 7353
= 12579 7551
refl 12578
law 12581
subst 12580 7033 6700 7362 12582
= 12576 7366
refl 12575
law 12585
subst 12584 59 64 8959 12586
subst 12577 12578 12551 12583 12587
spec 12473 1 12479
subst 12574 12575 12551 12588 12589
= 12364 64
refl 12545
law 12592
subst 12591 532 12382 12491 12593
subst 12571 12572 12551 12590 12594
refl 12546
law 12596
subst 12570 12545 12551 12595 12597
subst 12550 12552 12499 12569 12598
refl 12547
law 12600
subst 12549 12546 12499 12599 12601
+ 1 12365
= 12366 12603
+ 12340 12546
refl 12605
law 12606
subst 12604 12340 854 12430 12607
subst 12374 12547 12500 12602 12608
subst 12374 12500 12377 12544 12609
subst 12374 12377 12378 12497 12610
subst 12368 113 17 12373 12611
subst 12358 532 127 12363 12612
mp 12354 12355 12613
intro 12614
mp 12351 1216 12615
intro 12616
gen 12617
mp 116 1216 12618
intro 12619
dne 12620
mp 12345 1216 12621
intro 12622
gen 12623
mp 131 1216 12624
intro 12625
dne 12626
intro 12627
intro 12628
gen 12629
gen 12630
gen 12631
gen 12632
mp 158 12339 12633
intro 12634
+ 252 112
+ 12636 1
= 12637 133
imp 12638 89
all 12639
imp 12640 89
+ 569 127
+ 12642 1
= 12643 12636
imp 12644 89
all 12645
imp 12646 89
+ 12636 8
= 12648 133
spec 12645 8 1216
+ 12642 18
= 12651 4564
+ 6656 1
= 12651 12653
= 12651 1
+ 112 252
+ 5 12656
+ 1 12657
+ 532 113
+ 6656 4380
= 1 12660
= 12660 1
+ 12382 4564
+ 12384 12304
= 12664 1
+ 1 12656
+ 5 12666
spec 32 12656 7143
+ 252 4564
+ 5 12669
+ 569 12304
+ 17 12671
= 12672 25
= 12671 1
+ 1 12636
+ 5 12642
= 12676 8
spec 6979 112 6980
refl 12675
law 12679
subst 12677 12636 12656 12678 12680
+ 569 8
+ 5 4302
= 12682 12683
+ 576 8
+ 5 4317
= 12685 12686
all 12687
spec 34 252 1216
spec 12688 1 12689
spec 12684 112 12690
subst 12674 12675 12666 12681 12691
refl 12670
law 12693
subst 12673 12669 12666 12692 12694
+ 12384 1
+ 17 4302
= 12696 12697
spec 6774 252 6775
spec 12698 4564 12699
subst 12665 12670 12667 12695 12700
subst 12665 12667 12658 12668 12701
+ 12382 113
+ 12384 4380
= 12704 12696
refl 12703
law 12706
subst 12705 113 4564 11940 12707
+ 1 4380
= 12660 12709
refl 12659
law 12711
subst 12710 532 12382 12491 12712
subst 12662 12703 12663 12708 12713
subst 12662 12663 12658 12702 12714
subst 12661 12659 12658 12715 12712
+ 12656 13
+ 127 569
+ 12718 6826
= 12719 1
+ 1 12382
+ 112 12721
+ 5 12384
+ 127 12723
= 12724 1
+ 112 12382
+ 1 12726
+ 127 12384
+ 5 12728
= 12729 8
+ 127 25
= 12731 12290
spec 7285 5 7286
spec 12732 252 12733
refl 12727
law 12735
subst 12730 12726 12657 12734 12736
spec 7295 12382 7296
subst 12725 12727 12658 12737 12738
+ 252 13
+ 112 12740
+ 569 6826
+ 127 12742
= 12743 128
= 12742 1
+ 1 532
+ 5 6656
= 12747 8
refl 12746
law 12749
subst 12748 532 12382 12491 12750
spec 12684 5 12690
subst 12745 12746 12721 12751 12752
refl 12741
law 12754
subst 12744 12740 12721 12753 12755
+ 12718 1
+ 127 4302
= 12757 12758
+ 532 1
= 12760 7282
all 12761
spec 23 112 1216
spec 12762 252 12763
spec 12759 13 12764
subst 12720 12741 12722 12756 12765
subst 12720 12722 12658 12739 12766
+ 12656 8
+ 12718 18
= 12769 12757
refl 12768
law 12771
subst 12770 8 13 7085 12772
+ 1 18
= 12651 12774
refl 12648
law 12776
subst 12775 12636 12656 12678 12777
subst 12655 12768 12717 12773 12778
subst 12655 12717 12658 12767 12779
subst 12655 12658 12659 12716 12780
subst 12654 113 17 12373 12781
subst 12652 532 127 12363 12782
mp 12649 12650 12783
intro 12784
mp 12647 1216 12785
intro 12786
gen 12787
mp 116 1216 12788
intro 12789
dne 12790
mp 12641 1216 12791
intro 12792
gen 12793
mp 131 1216 12794
intro 12795
dne 12796
intro 12797
intro 12798
gen 12799
gen 12800
gen 12801
gen 12802
mp 145 12635 12803
intro 12804
= 7293 17
spec 11633 8 1216
+ 252 18
= 12808 1
= 12808 13
= 1 4228
subst 12811 4380 112 1216 4387
refl 112
law 12813
subst 8702 112 4380 12812 12814
+ 1 12304
+ 4228 5
= 1 12817
= 12817 1
+ 4561 5
= 12820 1
+ 5 5607
spec 32 127 7143
+ 17 532
= 12824 25
spec 7050 1 7051
refl 7294
law 12827
subst 12825 128 5607 12826 12828
+ 4561 1
+ 17 4290
= 12830 12831
spec 6774 127 6775
spec 12832 1 12833
subst 12821 7294 12822 12829 12834
subst 12821 12822 12816 12823 12835
= 12817 13
spec 7050 5 7051
refl 7600
law 12839
subst 12837 4380 12304 12838 12840
subst 12819 12313 12816 12836 12841
subst 12818 7600 12816 12842 12840
+ 127 13
+ 252 6826
= 12845 1
+ 5 4228
= 12847 8
refl 12709
law 12849
subst 12848 4380 12304 12838 12850
all 12684
spec 34 127 1216
spec 12852 1 12853
spec 7284 5 12854
subst 12846 12709 12816 12851 12855
= 12808 4290
refl 7293
law 12858
subst 12857 8 13 7085 12859
subst 12809 12844 12816 12856 12860
subst 12809 12816 7600 12843 12861
subst 12810 4380 112 12815 12862
subst 12809 113 17 12373 12863
mp 12806 12807 12864
intro 12865
mp 11635 1216 12866
intro 12867
gen 12868
mp 116 1216 12869
intro 12870
dne 12871
mp 6323 1216 12872
intro 12873
gen 12874
mp 116 1216 12875
intro 12876
dne 12877
intro 12878
intro 12879
gen 12880
gen 12881
gen 12882
mp 126 12805 12883
intro 12884
= 9482 1
spec 106 0 1216
= 9484 1
subst 12888 5 1 1216 9488
mp 12886 12887 12889
intro 12890
intro 12891
gen 12892
gen 12893
mp 111 12885 12894
intro 12895
= 3346 193
spec 100 51 1216
= 1 6
subst 12899 193 289 9526 12100
subst 9512 289 193 12900 9510
mp 12897 12898 12901
intro 12902
gen 12903
mp 103 12896 12904
intro 12905
spec 95 1 1216
spec 3 1 1216
mp 3 12907 12908
intro 12909
gen 12910
mp 98 12906 12911
intro 12912
= 3328 1
spec 90 0 1216
mp 12914 12915 9516
intro 12916
gen 12917
mp 93 12913 12918
intro 12919
* 69 193
* 5 193
* 17 12922
= 12921 12923
imp 84 12924
all 12925
* 59 0
* 1 0
* 5 12928
= 12927 12929
ind 84
* 69 0
= 12932 1
* 5 0
* 17 0
= 12935 70
= 1 12934
mul0 1
law 12938
refl 12928
law 12940
subst 12937 12928 0 12939 12941
refl 12934
law 12943
subst 12936 0 12928 12942 12944
= 1 12935
mul0 5
law 12947
subst 12946 12934 0 12948 12944
subst 11038 12934 12929 12945 12949
mul0 59
law 12951
subst 12933 0 12929 12950 12952
mp 12930 12931 12953
* 406 6
= 12955 1
+ 82 69
* 406 5
+ 12958 406
= 12959 1
+ 83 69
+ 10198 406
= 12962 1
+ 59 5
* 17 12964
+ 69 17
* 112 12966
= 12967 311
* 17 6
= 1 12969
mulS 5 1
law 12971
refl 12922
law 12973
subst 12970 12922 12964 12972 12974
refl 12965
law 12976
subst 12968 12964 12922 12975 12977
= 1 12967
+ 69 1
* 112 12980
+ 10198 311
= 12981 12982
spec 7735 59 7736
spec 12983 5 12984
subst 12979 12965 12961 12985 12977
subst 12963 12965 12923 12978 12986
= 12959 9262
refl 12957
law 12989
subst 12988 82 83 1216 12990
subst 12960 12961 12923 12987 12991
mulS 69 1
law 12993
subst 12956 12957 12923 12992 12994
intro 12995
gen 12996
mp 12926 12954 12997
gen 12998
gen 12999
mp 87 12920 13000
intro 13001
+ 112 17
* 13003 5
= 13004 1
* 1 18
* 5 13003
= 13007 1
+ 3504 64
+ 7509 7533
= 13010 1
+ 70 64
+ 148 7533
+ 148 1
= 13013 13014
spec 66 1 1216
spec 65 5 13016
refl 13012
law 13018
subst 13015 64 59 13017 13019
+ 1 7533
= 13010 13021
spec 65 17 13016
refl 13009
law 13024
subst 13022 3504 70 13023 13025
subst 13011 13012 77 13020 13026
* 5 113
+ 7509 59
= 13028 13029
spec 73 17 6922
spec 13030 5 13031
subst 13008 13009 77 13027 13032
* 13003 1
* 1 13003
= 13034 13035
spec 66 18 1216
spec 13036 1 13037
subst 13005 13006 77 13033 13038
gen 13039
gen 13040
gen 13041
mp 81 13002 13042
intro 13043
* 17 12124
* 17 193
+ 69 13046
= 13045 13047
imp 72 13048
all 13049
* 5 3328
+ 59 12934
= 13051 13052
ind 72
* 17 9482
= 13055 1
= 69 1
+ 59 0
+ 69 0
= 13059 12980
refl 13058
law 13061
subst 13060 0 12934 12949 13062
= 1 13059
add0 59
law 13065
subst 13064 13058 59 13066 13062
subst 13057 13058 13052 13063 13067
= 13055 70
refl 13051
law 13070
subst 13069 3328 1 9516 13071
subst 13056 59 13052 13068 13072
mp 13053 13054 13073
* 112 12138
= 13075 1
* 17 9
s 18
* 112 13078
= 13079 1
+ 68 17
* 112 18
+ 13082 112
= 13083 1
+ 71 17
+ 406 148
+ 13086 112
= 13087 1
+ 70 17
+ 69 13089
+ 148 112
+ 406 13091
+ 406 1
= 13092 13093
* 112 6
= 1 13095
mulS 17 1
law 13097
refl 13046
law 13099
subst 13096 13046 13089 13098 13100
refl 13090
law 13102
subst 13094 13089 13046 13101 13103
+ 13086 1
+ 406 13014
= 13105 13106
+ 7504 5
+ 13108 1
+ 7504 8
= 13109 13110
all 13111
spec 23 69 1216
spec 13112 70 13113
spec 13107 17 13114
subst 13088 13090 13047 13104 13115
= 13083 4564
refl 13081
law 13118
subst 13117 68 71 1216 13119
subst 13084 13085 13047 13116 13120
mulS 17 8
law 13122
subst 13080 13081 13047 13121 13123
= 13075 311
addS 5 1
law 13126
refl 13045
law 13128
subst 13125 12124 9 13127 13129
subst 13076 13077 13047 13124 13130
intro 13131
gen 13132
mp 13050 13074 13133
gen 13134
gen 13135
mp 75 13044 13136
intro 13137
= 12922 11064
imp 65 13139
all 13140
= 12928 48
ind 65
= 12934 1
* 0 5
= 1 13145
spec 49 1 1216
refl 48
law 13148
subst 13146 48 0 13147 13149
subst 13144 0 48 13150 12939
mp 13142 13143 13151
= 12969 1
= 12966 1
+ 64 5
= 1 2875
spec 62 1 1216
spec 61 5 13157
refl 11064
law 13159
subst 13156 11064 13155 13158 13160
= 12966 42
refl 12964
law 13163
subst 13162 59 64 1216 13164
subst 13154 13155 11064 13161 13165
subst 13153 12964 11064 13166 12972
intro 13167
gen 13168
mp 13141 13152 13169
gen 13170
mp 67 13138 13171
intro 13172
* 6 193
+ 12922 193
= 13174 13175
imp 61 13176
all 13177
+ 12928 0
= 11188 13179
ind 61
= 11192 1
+ 12934 0
= 1 13183
add0 12928
law 13185
refl 13179
law 13187
subst 13184 13179 12928 13186 13188
subst 11038 12928 13179 13189 12942
subst 13182 0 13179 13190 11196
mp 13180 13181 13191
* 168 6
= 13193 1
+ 894 168
= 13195 1
+ 60 6
+ 69 5
+ 13198 168
= 13199 1
+ 60 5
s 13201
+ 13198 17
s 13203
= 13204 1
+ 12964 1
s 13206
+ 12966 5
s 13208
= 13209 1
+ 12964 193
+ 12966 6
= 13212 12126
refl 13211
law 13214
subst 13213 12964 12922 12975 13215
= 1 13212
addS 12964 1
law 13218
subst 13217 13211 13207 13219 13215
subst 13210 13211 13175 13216 13220
= 13204 193
+ 13198 1
+ 12980 5
= 13223 13224
+ 502 1
+ 13093 5
= 13226 13227
all 13228
spec 29 59 1216
spec 13229 1 13230
spec 13225 5 13231
refl 13202
law 13233
subst 13222 13201 13206 13232 13234
subst 13205 13207 13175 13221 13235
addS 60 5
law 13237
subst 13200 13202 13175 13236 13238
= 13195 12130
subst 13240 58 60 1216 11316
subst 13196 13197 13175 13239 13241
mulS 6 1
law 13243
subst 13194 11314 13175 13242 13244
intro 13245
gen 13246
mp 13178 13192 13247
gen 13248
mp 63 13173 13249
intro 13250
* 51 193
= 13252 193
imp 56 13253
all 13254
* 51 0
= 13256 0
ind 56
mul0 51
law 13259
mp 13257 13258 13260
* 51 6
= 13262 1
+ 55 51
+ 218 51
= 13265 1
+ 55 0
s 13267
+ 218 0
s 13269
= 13270 1
s 55
= 219 193
refl 13272
law 13274
subst 13273 55 1 1216 13275
= 13270 193
add0 55
law 13278
refl 13268
law 13280
subst 13277 13267 55 13279 13281
subst 13271 13272 193 13276 13282
addS 55 0
law 13284
subst 13266 13268 193 13283 13285
mulS 51 1
law 13287
subst 13263 13264 193 13286 13288
intro 13289
gen 13290
mp 13255 13261 13291
mp 57 13251 13292
intro 13293
= 6868 1
+ 12928 1
+ 12934 5
= 13297 1
= 13297 13
refl 13296
law 13300
subst 13299 12928 0 12939 13301
subst 13298 2 1 12908 13302
mulS 1 0
law 13304
subst 13295 13296 1 13303 13305
gen 13306
mp 54 13294 13307
intro 13308
* 0 193
= 13310 0
imp 49 13311
all 13312
* 0 0
= 13314 0
ind 49
mul0 0
law 13317
mp 13315 13316 13318
* 0 6
= 13320 1
+ 48 0
+ 13145 0
= 13323 1
add0 48
law 13325
subst 13324 48 0 1216 13326
mulS 0 1
law 13328
subst 13321 13322 0 13327 13329
intro 13330
gen 13331
mp 13313 13319 13332
mp 50 13309 13333
intro 13334
= 113 25
imp 13336 5604
= 128 8
= 127 5
imp 13338 13339
all 13340
spec 40 17 1216
spec 13341 5 13342
spec 13337 1 13343
= 135 1
= 12186 1
spec 14 5 9509
subst 13346 13 8 13347 1216
subst 13345 42 8 13348 12222
mp 36 13344 13349
intro 13350
gen 13351
gen 13352
gen 13353
mp 47 13335 13354
intro 13355
+ 17 193
= 13357 12124
imp 13358 37
imp 38 13359
all 13360
= 9482 3328
imp 13362 104
ind 38
subst 12888 3328 1 9516 1216
subst 2856 9482 1 13365 12143
intro 13366
mp 13363 13364 13367
= 12181 9
inj 25 8
law 13370
+ 112 6
= 13372 1
subst 13373 12124 9 13127 1216
= 1 13372
addS 17 1
law 13376
refl 13357
law 13378
subst 13375 13357 12181 13377 13379
subst 12184 13357 9 13374 13380
mp 13369 13371 13381
mp 36 1216 13382
intro 13383
intro 13384
gen 13385
mp 13361 13368 13386
gen 13387
gen 13388
mp 41 13356 13389
intro 13390
+ 112 18
= 13392 1
+ 13003 5
= 13394 1
+ 6826 1
+ 17 112
+ 13397 1
= 13398 7578
spec 6774 17 6775
spec 13399 1 13400
= 13394 13
spec 4565 5 4566
refl 19
law 13404
subst 13402 18 6826 13403 13405
subst 13395 13396 31 13401 13406
= 1 13394
+ 13003 1
= 13409 7577
spec 7602 5 7603
spec 13410 1 13411
subst 13408 19 20 13412 13405
subst 13393 19 31 13407 13413
gen 13414
gen 13415
gen 13416
mp 35 13391 13417
intro 13418
+ 17 13
+ 135 17
= 1 13421
spec 7602 1 7603
spec 6773 5 13423
refl 26
law 13425
subst 13422 26 13420 13424 13426
= 13392 113
refl 20
law 13429
subst 13428 8 13 7085 13430
subst 13393 13420 26 13427 13431
subst 13395 20 26 13432 13412
gen 13433
gen 13434
gen 13435
mp 30 13419 13436
intro 13437
+ 18 193
+ 17 12124
= 13439 13440
imp 21 13441
all 13442
+ 8 0
+ 5 3328
= 13444 13445
ind 21
+ 18 0
= 13448 1
= 18 25
= 1 9482
refl 3328
law 13452
subst 13451 3328 1 9516 13453
refl 8
law 13455
subst 13450 1 3328 13454 13456
add0 8
law 13458
subst 13449 8 13445 13457 13459
mp 13446 13447 13460
+ 13003 6
= 13462 1
s 19
s 13394
= 13465 1
s 20
s 13392
= 13468 1
+ 17 9
+ 112 13078
= 13471 113
= 1 12138
subst 13473 12124 9 13127 12154
refl 13470
law 13475
subst 13472 9 12124 13474 13476
= 1 13471
addS 17 8
law 13479
subst 13478 13470 13467 13480 13476
subst 13469 13470 13440 13477 13481
= 13465 193
refl 13464
law 13484
subst 13483 19 20 1216 13485
subst 13466 13467 13440 13482 13486
addS 18 1
law 13488
subst 13463 13464 13440 13487 13489
intro 13490
gen 13491
mp 13443 13461 13492
gen 13493
gen 13494
mp 24 13438 13495
intro 13496
= 12124 9452
imp 14 13498
all 13499
= 3328 2
ind 14
+ 0 5
= 1 13503
refl 2
law 13505
subst 13504 2 1 12908 13506
subst 12886 1 2 13507 9516
mp 13501 13502 13508
= 13078 1
s 13
= 1 9455
spec 11 1 1216
spec 10 5 13513
subst 13512 9452 13511 13514 9528
= 13078 193
refl 9
law 13517
subst 13516 8 13 1216 13518
subst 13510 13511 9452 13515 13519
subst 12139 9 9452 13520 13127
intro 13521
gen 13522
mp 13500 13509 13523
gen 13524
mp 16 13497 13525
intro 13526
+ 6 193
s 12124
= 13528 13529
imp 10 13530
all 13531
+ 193 0
= 13533 9513
ind 10
+ 6 0
= 13536 1
subst 12075 1 3328 13454 12100
add0 193
law 13539
subst 13537 193 9513 13538 13540
mp 13534 13535 13541
+ 168 6
= 13543 1
s 7
s 9458
= 13546 1
s 9
s 13078
= 13549 193
refl 13548
law 13551
subst 13550 9 12124 13474 13552
= 13546 193
refl 13545
law 13555
subst 13554 7 9 1216 13556
subst 13547 13548 13529 13553 13557
addS 6 1
law 13559
subst 13544 13545 13529 13558 13560
intro 13561
gen 13562
mp 13532 13542 13563
gen 13564
mp 12 13527 13565
intro 13566
+ 0 193
= 13568 193
imp 3 13569
all 13570
+ 0 0
= 13572 0
ind 3
add0 0
law 13575
mp 13573 13574 13576
+ 0 6
= 13578 1
s 2
s 13503
= 13581 193
refl 13580
law 13583
subst 13582 2 1 1216 13584
addS 0 1
law 13586
subst 13579 13580 193 13585 13587
intro 13588
gen 13589
mp 13571 13577 13590
mp 4 13567 13591"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8 bodyOk)))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((n0 * n4) * (n3 + (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((n0 * n4) * (n3 + (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ (n5 + (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + (n5 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n6) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((n0 * n4) * (n3 + (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((n0 * n4) * (n3 + (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ (n5 + (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + (n5 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n6) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((n0 * n4) * (n3 + (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((n0 * n4) * (n3 + (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n5 + (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + (n5 + (Nat.succ 0)))))))))) → (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = n6)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))) ∧ (∃ n7 : Nat, ((n6 + n7) = n5))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((n0 * n4) * (n3 + (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((n0 * n4) * (n3 + (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n5 + (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + (n5 + (Nat.succ 0)))))))))) → (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = n6)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))) ∧ (∃ n7 : Nat, ((n6 + n7) = n5)))))))))))))))))))) :=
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
