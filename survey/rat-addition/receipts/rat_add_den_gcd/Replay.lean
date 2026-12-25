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
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
* 9 10
= 11 3
v n1
* 0 13
v n2
* 5 15
+ 14 16
+ 17 10
* 1 13
* 6 15
+ 19 20
+ 21 9
= 18 22
v n0
* 13 24
v n13
v n12
+ 26 27
= 25 28
bot
imp 29 30
all 31
imp 32 30
= 25 9
imp 34 30
all 35
imp 36 30
s 3
= 24 38
imp 37 39
imp 33 40
all 41
+ 0 1
= 25 43
imp 44 30
all 45
imp 46 30
= 25 10
imp 48 30
all 49
imp 50 30
imp 51 39
imp 47 52
all 53
v n4
* 55 24
= 56 10
imp 57 30
all 58
imp 59 30
v n5
= 56 61
imp 62 30
all 63
imp 64 30
= 25 61
imp 66 30
all 67
imp 68 30
imp 51 69
imp 37 70
all 71
imp 72 30
imp 65 73
imp 74 30
imp 75 30
imp 60 76
imp 77 30
+ 38 24
= 79 55
imp 80 30
all 81
imp 82 30
v n3
* 84 15
= 85 61
* 84 13
= 87 55
+ 6 9
= 25 89
imp 90 30
all 91
imp 92 30
= 25 55
imp 94 30
all 95
imp 96 30
+ 5 6
= 25 98
imp 99 30
all 100
imp 101 30
= 25 15
imp 103 30
all 104
imp 105 30
imp 69 106
imp 102 107
all 108
imp 109 30
imp 97 110
imp 111 30
imp 112 30
imp 93 113
imp 114 30
* 84 61
= 25 116
imp 117 30
all 118
imp 119 30
* 55 10
= 25 121
imp 122 30
all 123
imp 124 30
imp 125 106
imp 102 126
all 127
imp 128 30
imp 120 129
imp 130 30
imp 131 30
imp 93 132
imp 133 30
* 55 13
* 135 24
* 55 89
= 136 137
imp 138 30
all 139
imp 140 30
* 55 116
= 136 142
imp 143 30
all 144
imp 145 30
* 61 98
= 25 147
imp 148 30
all 149
imp 150 30
* 61 121
= 25 152
imp 153 30
all 154
imp 155 30
* 61 15
= 25 157
imp 158 30
all 159
imp 160 30
imp 156 161
imp 151 162
all 163
imp 164 30
imp 146 165
imp 166 30
imp 167 30
imp 141 168
imp 169 30
imp 170 30
imp 134 171
imp 172 30
imp 115 173
imp 88 174
imp 86 175
imp 83 176
imp 78 177
imp 54 178
imp 42 179
imp 23 180
imp 12 181
imp 8 182
imp 4 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191
all 192
all 193
all 194
all 195"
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
* 122 1
= 241 17
imp 242 89
all 243
imp 244 89
= 241 69
imp 246 89
all 247
imp 248 89
imp 245 249
all 250
all 251
all 252
imp 226 89
all 254
imp 255 89
imp 256 201
all 257
= 59 17
imp 259 89
all 260
imp 261 89
imp 262 262
imp 102 263
all 264
imp 265 89
imp 92 266
imp 267 89
imp 268 89
imp 102 269
imp 270 89
all 271
+ 51 1
= 273 5
imp 274 89
all 275
imp 276 89
imp 277 207
all 278
= 273 6
imp 280 89
all 281
imp 282 89
all 283
s 122
= 7 285
imp 286 89
all 287
imp 288 89
* 285 1
+ 290 5
= 291 17
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 298 89
all 299
imp 300 89
all 301
all 302
= 7 122
imp 304 89
all 305
imp 306 89
+ 69 1
= 308 122
imp 309 89
imp 307 310
imp 311 89
imp 312 89
all 313
imp 314 89
imp 315 89
all 316
imp 317 89
imp 277 318
all 319
all 320
= 17 0
= 1 122
imp 322 323
= 273 122
imp 325 89
all 326
imp 327 89
+ 241 5
= 329 137
imp 330 89
all 331
imp 332 89
imp 333 89
imp 307 334
imp 335 89
imp 328 336
imp 337 89
imp 324 338
imp 339 89
imp 312 340
all 341
all 342
all 343
all 344
= 5 0
= 1 17
imp 346 347
= 273 17
imp 349 89
all 350
imp 351 89
= 7 17
imp 353 89
all 354
imp 355 89
+ 70 5
= 357 122
imp 358 89
all 359
imp 360 89
imp 361 89
imp 356 362
imp 363 89
imp 352 364
imp 365 89
imp 348 366
imp 367 89
imp 368 89
all 369
imp 370 89
all 371
all 372
imp 183 118
all 374
all 375
= 59 122
imp 377 89
all 378
imp 379 89
= 59 137
imp 381 89
all 382
imp 383 89
imp 380 262
imp 384 385
all 386
imp 387 89
imp 262 388
imp 389 89
imp 390 89
imp 380 391
imp 392 89
imp 384 262
imp 380 394
all 395
imp 396 89
imp 380 397
imp 398 89
imp 399 89
imp 262 400
imp 401 89
imp 393 402
all 403
all 404
all 405
= 241 18
imp 407 89
all 408
imp 409 89
= 241 5
imp 411 89
all 412
imp 413 89
imp 410 414
imp 245 415
all 416
all 417
all 418
imp 410 245
imp 414 420
all 421
all 422
all 423
+ 17 158
+ 0 241
= 425 426
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
= 70 5
imp 434 89
all 435
imp 436 89
imp 433 437
all 438
all 439
v n5
* 441 5
+ 137 442
* 441 1
+ 122 444
= 443 445
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
+ 122 442
+ 17 444
= 453 454
imp 455 89
all 456
imp 457 89
imp 458 89
all 459
imp 460 89
= 443 454
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 461 468
imp 452 469
all 470
all 471
all 472
all 473
* 137 5
+ 122 475
* 137 1
+ 17 477
= 476 478
imp 479 89
all 480
imp 481 89
imp 482 89
all 483
imp 484 89
+ 17 475
+ 122 477
= 486 487
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 485 494
all 495
all 496
all 497
= 477 122
imp 499 89
all 500
imp 501 89
imp 485 461
imp 502 503
all 504
all 505
all 506
all 507
imp 437 433
all 509
all 510
= 59 441
imp 512 89
all 513
imp 514 89
imp 515 262
imp 384 516
all 517
imp 518 89
imp 384 519
imp 520 89
imp 521 89
imp 380 522
imp 523 89
imp 380 516
all 525
imp 526 89
imp 384 527
imp 528 89
imp 529 89
imp 262 530
imp 531 89
imp 524 532
imp 452 533
all 534
all 535
all 536
all 537
imp 322 346
= 7 137
imp 540 89
all 541
imp 542 89
* 122 17
+ 544 1
= 545 137
imp 546 89
imp 543 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 328 552
imp 553 89
imp 539 554
imp 555 89
imp 312 556
all 557
all 558
all 559
all 560
imp 346 201
imp 352 315
imp 563 89
imp 562 564
imp 565 89
imp 566 89
all 567
imp 568 89
all 569
all 570
imp 210 356
all 572
all 573
s 137
+ 575 1
s 441
= 576 577
imp 578 89
all 579
imp 580 89
* 575 5
+ 582 122
= 583 441
* 575 1
+ 585 17
= 586 441
imp 587 214
imp 584 588
imp 581 589
all 590
all 591
all 592
all 593
all 594
all 595
+ 285 1
= 597 441
imp 598 89
all 599
imp 600 89
* 137 122
+ 602 17
= 603 441
imp 604 89
imp 601 605
imp 606 89
= 7 441
imp 608 89
all 609
imp 610 89
+ 475 1
= 612 441
imp 613 89
imp 611 614
imp 615 89
= 122 5
= 17 1
imp 618 89
imp 617 619
imp 620 89
imp 616 621
imp 607 622
all 623
all 624
all 625
all 626
all 627
all 628
imp 340 312
imp 556 630
imp 328 631
all 632
all 633
all 634
all 635
imp 340 309
imp 556 637
all 638
all 639
all 640
all 641
+ 137 241
= 425 643
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 368 650
all 651
all 652
all 653
= 122 0
= 5 17
imp 655 656
= 273 137
imp 658 89
all 659
imp 660 89
= 179 137
imp 662 89
all 663
imp 664 89
+ 477 17
= 666 122
imp 667 89
all 668
imp 669 89
imp 670 89
imp 665 671
imp 672 89
imp 661 673
imp 674 89
imp 657 675
imp 676 89
imp 515 394
all 678
imp 679 89
imp 380 680
imp 681 89
imp 682 89
imp 384 683
imp 684 89
imp 532 685
imp 677 686
all 687
all 688
all 689
all 690
= 25 122
imp 692 89
all 693
imp 694 89
imp 393 89
all 696
imp 697 89
imp 695 698
all 699
all 700
all 701
all 698
all 703
imp 437 414
imp 245 705
all 706
all 707
all 708
* 544 1
= 710 158
imp 711 89
all 712
imp 713 89
imp 437 714
all 715
all 716
all 717
imp 322 89
imp 714 437
imp 719 720
all 721
all 722
all 723
= 241 441
imp 725 89
all 726
imp 727 89
= 241 137
imp 729 89
all 730
imp 731 89
v n6
= 59 733
imp 734 89
all 735
imp 736 89
imp 515 384
imp 737 738
all 739
imp 740 89
imp 732 741
imp 742 89
imp 743 89
imp 728 744
imp 745 89
* 17 441
= 59 747
imp 748 89
all 749
imp 750 89
* 17 137
= 59 752
imp 753 89
all 754
imp 755 89
* 17 122
= 59 757
imp 758 89
all 759
imp 760 89
imp 756 761
imp 751 762
imp 746 763
all 764
all 765
all 766
all 767
all 768
imp 114 437
all 770
all 771
= 1 51
imp 262 773
imp 380 774
all 775
= 55 17
imp 777 89
all 778
imp 779 89
= 59 51
imp 781 89
all 782
imp 783 89
imp 262 784
imp 380 785
all 786
imp 787 89
imp 97 788
imp 789 89
imp 790 89
imp 780 791
imp 792 89
imp 776 793
all 794
all 795
imp 380 773
imp 262 797
all 798
= 59 544
imp 800 89
all 801
imp 802 89
imp 803 380
imp 380 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 384 774
all 813
imp 776 814
imp 245 815
all 816
all 817
all 818
imp 776 799
all 820
all 821
imp 384 773
imp 262 823
all 824
imp 803 262
imp 262 803
imp 827 89
imp 826 828
imp 829 89
imp 825 830
all 831
all 832
all 833
= 59 602
imp 835 89
all 836
imp 837 89
imp 838 774
all 839
imp 776 840
imp 814 841
all 842
all 843
all 844
= 25 69
imp 846 89
all 847
imp 848 89
imp 277 849
all 850
all 851
imp 202 118
imp 437 853
all 854
all 855
= 48 5
imp 857 89
all 858
imp 859 89
imp 860 201
all 861
imp 262 114
imp 437 863
all 864
all 865
imp 784 773
all 867
= 69 137
= 70 122
imp 870 776
imp 869 871
imp 328 872
imp 746 873
all 874
all 875
all 876
all 877
all 878
= 273 69
imp 880 89
all 881
imp 882 89
imp 277 883
imp 352 884
all 885
all 886
imp 346 89
imp 888 201
imp 99 889
all 890
all 891
imp 414 410
imp 245 893
all 894
all 895
all 896
= 69 0
+ 122 17
= 59 899
imp 900 89
all 901
imp 902 89
imp 262 89
imp 380 904
imp 905 89
imp 903 906
imp 898 907
all 908
all 909
all 910
* 733 441
= 912 0
= 602 0
+ 733 137
+ 915 5
+ 441 122
+ 917 17
= 916 918
+ 441 137
= 59 920
imp 921 89
all 922
imp 923 89
v n7
+ 925 733
= 59 926
imp 927 89
all 928
imp 929 89
imp 903 930
imp 924 931
imp 919 932
imp 898 933
imp 914 934
imp 913 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942
v n8
* 944 925
= 945 0
* 944 5
* 733 17
+ 947 948
+ 949 122
* 925 5
* 441 17
+ 951 952
+ 953 137
= 950 954
* 926 122
= 59 956
imp 957 89
all 958
imp 959 89
v n9
+ 961 944
* 962 17
= 59 963
imp 964 89
all 965
imp 966 89
imp 924 967
imp 960 968
imp 955 969
imp 914 970
imp 913 971
imp 946 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
v n10
* 983 961
= 984 0
* 983 1
+ 986 947
+ 987 441
* 961 1
+ 989 951
+ 990 733
= 988 991
v n12
v n11
+ 993 994
= 59 995
imp 996 89
all 997
imp 998 89
imp 737 773
imp 999 1000
all 1001
+ 983 961
= 59 1003
imp 1004 89
all 1005
imp 1006 89
imp 515 773
imp 1007 1008
all 1009
+ 944 925
= 59 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 797
all 1016
imp 870 1017
imp 869 1018
imp 328 1019
imp 746 1020
imp 1010 1021
imp 1002 1022
imp 992 1023
imp 913 1024
imp 946 1025
imp 985 1026
all 1027
all 1028
all 1029
all 1030
all 1031
all 1032
all 1033
all 1034
all 1035
all 1036
all 1037
imp 924 960
imp 967 1039
imp 955 1040
imp 914 1041
imp 913 1042
imp 946 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
imp 1015 774
all 1054
imp 870 1055
imp 869 1056
imp 328 1057
imp 746 1058
imp 1010 1059
imp 1002 1060
imp 992 1061
imp 913 1062
imp 946 1063
imp 985 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
= 70 137
imp 1077 89
all 1078
imp 1079 89
imp 870 89
all 1081
imp 1082 89
imp 384 380
imp 515 1084
all 1085
imp 1086 89
imp 1083 1087
imp 1088 89
imp 1089 89
imp 1080 1090
imp 1091 89
* 5 17
* 1093 1
* 5 137
= 1094 1095
imp 1096 89
all 1097
imp 1098 89
* 5 122
= 1094 1100
imp 1101 89
all 1102
imp 1103 89
all 763
imp 1105 89
imp 1104 1106
imp 1107 89
imp 1108 89
imp 1099 1109
imp 1110 89
imp 1092 1111
all 1112
all 1113
all 1114
all 1115
* 475 1
* 137 1011
= 1117 1118
imp 1119 89
all 1120
imp 1121 89
* 122 441
* 137 1123
= 1117 1124
imp 1125 89
all 1126
imp 1127 89
* 441 962
= 59 1129
imp 1130 89
all 1131
imp 1132 89
* 137 733
* 441 1134
= 59 1135
imp 1136 89
all 1137
imp 1138 89
= 59 952
imp 1140 89
all 1141
imp 1142 89
imp 1139 1143
imp 1133 1144
all 1145
imp 1146 89
imp 1128 1147
imp 1148 89
imp 1149 89
imp 1122 1150
imp 1151 89
= 59 1123
imp 1153 89
all 1154
imp 1155 89
= 59 962
imp 1157 89
all 1158
imp 1159 89
= 59 1134
imp 1161 89
all 1162
imp 1163 89
imp 1164 262
imp 1160 1165
all 1166
imp 1167 89
imp 1156 1168
imp 1169 89
imp 1170 89
imp 1015 1171
imp 1172 89
hyp
imp 1160 516
all 1175
imp 1176 89
imp 384 1177
imp 1178 89
imp 1179 89
imp 1015 1180
mp 1015 1174 1174
intro 1182
intro 1183
mp 1181 1174 1184
intro 1185
dne 1186
mp 1015 1174 1187
* 122 69
* 137 544
= 1190 1
* 17 158
* 122 156
= 1193 241
refl 1192
law 1195
subst 1194 158 137 1174 1196
* 5 757
= 1 1193
= 1193 1
* 17 1100
* 122 752
= 1202 1
* 1093 122
* 757 1
* 17 241
= 1205 1206
* 158 1
* 122 59
= 1208 1209
all 1210
spec 86 5 1174
spec 1211 17 1212
spec 1207 122 1213
* 69 122
* 544 137
* 1 137
= 1216 1217
* 1 122
= 241 1219
spec 66 17 1174
spec 1220 5 1221
refl 1215
law 1223
subst 1218 69 1093 1222 1224
= 1 1216
* 122 70
= 710 1227
* 137 59
= 1117 1229
all 1230
spec 86 17 1174
spec 1231 5 1232
spec 1228 122 1233
subst 1226 1215 1201 1234 1224
subst 1203 1215 1204 1225 1235
subst 1203 1204 1198 1214 1236
= 477 1217
spec 66 122 1174
spec 1238 5 1239
subst 1194 158 1100 1240 1196
subst 1200 1201 1198 1237 1241
subst 1199 1192 1198 1242 1196
* 122 1093
* 137 757
= 1245 1
* 5 544
* 17 602
= 1248 70
spec 1238 17 1239
refl 1247
law 1251
subst 1249 544 757 1250 1252
* 1100 17
* 752 1
* 17 477
= 1255 1256
spec 1211 122 1212
spec 1257 17 1258
* 158 17
* 156 122
= 1261 1219
refl 1260
law 1263
subst 1262 158 1100 1240 1264
= 1 1261
* 156 1
* 137 70
= 1267 1268
* 442 1
* 441 59
= 1270 1271
all 1272
spec 86 122 1174
spec 1273 5 1274
spec 1269 17 1275
subst 1266 1260 1244 1276 1264
subst 1246 1260 1254 1265 1277
subst 1246 1254 1247 1259 1278
subst 1246 1247 1198 1253 1279
= 1190 477
refl 1189
law 1282
subst 1281 69 1093 1222 1283
subst 1191 1244 1198 1280 1284
subst 1191 1198 1192 1243 1285
subst 1191 1192 752 1197 1286
= 70 441
imp 1288 89
all 1289
imp 1290 89
= 70 442
imp 1292 89
all 1293
imp 1294 89
imp 1291 1295
spec 252 1 1174
spec 251 122 1297
spec 1296 69 1298
mp 1179 1174 1174
intro 1300
intro 1301
mp 1181 1174 1302
intro 1303
dne 1304
mp 384 1174 1174
intro 1306
intro 1307
mp 1178 1305 1308
intro 1309
dne 1310
mp 384 1299 1311
subst 437 1189 752 1287 1312
mp 1156 1174 1313
imp 737 380
imp 1007 1315
all 1316
imp 1317 89
imp 1291 1318
= 70 962
imp 1320 89
all 1321
imp 1322 89
imp 1319 89
imp 1324 89
imp 1323 1325
mp 1324 1174 1174
intro 1327
intro 1328
mp 1326 1174 1329
intro 1330
dne 1331
mp 1317 1174 1174
intro 1333
intro 1334
mp 1319 1332 1335
intro 1336
dne 1337
spec 1316 1 1338
mp 1160 1339 1174
* 441 602
= 59 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 515
imp 515 1345
imp 1347 89
imp 1346 1348
* 441 137
= 59 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 773
imp 262 1355
all 1356
= 59 912
imp 1358 89
all 1359
imp 1360 89
imp 1361 773
imp 262 1362
all 1363
* 733 1350
= 59 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 737
imp 737 1369
imp 1371 89
imp 1370 1372
imp 1373 89
imp 1364 1374
* 925 17
= 59 1376
imp 1377 89
all 1378
imp 1379 89
= 59 925
imp 1381 89
all 1382
imp 1383 89
imp 1380 1384
imp 1384 1380
imp 1386 89
imp 1385 1387
imp 1388 89
imp 799 1389
all 1390
spec 811 137 1174
spec 1391 544 1392
spec 1375 1 1393
imp 1007 1355
all 1395
= 70 1003
imp 1397 89
all 1398
imp 1399 89
+ 994 983
= 59 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 774
all 1406
imp 1407 776
imp 1400 1408
spec 818 1 1174
spec 817 1011 1410
spec 1409 544 1411
mp 1160 1412 1174
imp 1007 773
imp 1354 1414
all 1415
imp 1361 774
all 1417
imp 1418 1364
spec 821 544 1174
spec 1419 1011 1420
imp 384 1414
all 1422
imp 515 1414
all 1424
imp 737 774
all 1426
imp 515 774
all 1428
imp 1429 1418
imp 1427 1430
imp 1384 774
all 1432
* 925 122
= 59 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 774
all 1439
imp 776 1440
imp 1433 1441
all 1442
spec 844 122 1174
spec 1443 17 1444
spec 1431 1011 1445
imp 1405 773
imp 262 1447
all 1448
imp 1407 1449
spec 821 1011 1174
spec 1450 122 1451
= 156 441
= 602 733
= 273 441
imp 1455 89
all 1456
imp 1457 89
= 444 925
imp 1459 89
all 1460
imp 1461 89
= 444 733
imp 1463 89
all 1464
imp 1465 89
= 59 944
imp 1467 89
all 1468
imp 1469 89
imp 1384 737
imp 1470 1471
all 1472
imp 1473 89
imp 1466 1474
imp 1475 89
imp 1476 89
imp 1462 1477
imp 1478 89
imp 1384 773
imp 999 1480
all 1481
v n14
v n13
+ 1483 1484
= 59 1485
imp 1486 89
all 1487
imp 1488 89
imp 1470 773
imp 1489 1490
all 1491
* 993 17
* 983 122
+ 1493 1494
+ 1495 925
* 994 17
* 961 122
+ 1497 1498
+ 1499 944
= 1496 1500
* 993 994
= 1502 0
* 1484 993
= 1504 0
* 994 983
= 1506 0
* 961 944
= 1508 0
* 1484 1
* 994 137
+ 1510 1511
+ 1512 944
* 993 1
* 983 137
+ 1514 1515
+ 1516 961
= 1513 1517
v n15
+ 1519 1483
= 59 1520
imp 1521 89
all 1522
imp 1523 89
= 59 961
imp 1525 89
all 1526
imp 1527 89
imp 1528 773
imp 1524 1529
all 1530
+ 1484 993
= 59 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 1490
all 1537
* 733 1
= 1539 944
imp 1540 89
all 1541
imp 1542 89
= 1539 925
imp 1544 89
all 1545
imp 1546 89
imp 1470 1384
imp 1528 1548
all 1549
imp 1550 89
imp 1547 1551
imp 1552 89
imp 1553 89
imp 1543 1554
imp 1555 89
= 273 733
imp 1557 89
all 1558
imp 1559 89
= 1350 925
imp 1405 1000
all 1562
imp 1463 1563
imp 1561 1564
imp 1560 1565
imp 1556 1566
imp 1538 1567
imp 1531 1568
imp 1518 1569
imp 1509 1570
imp 1507 1571
imp 1505 1572
* 1483 1484
= 1574 0
* 1483 1
* 993 5
+ 1576 1577
+ 1578 961
* 994 5
+ 1510 1580
+ 1581 983
= 1579 1582
v n16
+ 1584 1519
= 59 1585
imp 1586 89
all 1587
imp 1588 89
= 59 983
imp 1590 89
all 1591
imp 1592 89
imp 1593 773
imp 1589 1594
all 1595
imp 1489 1529
all 1597
* 925 1
= 1599 961
imp 1600 89
all 1601
imp 1602 89
= 1599 944
imp 1604 89
all 1605
imp 1606 89
imp 1528 1470
imp 1593 1608
all 1609
imp 1610 89
imp 1607 1611
imp 1612 89
imp 1613 89
imp 1603 1614
imp 1615 89
= 273 925
imp 1617 89
all 1618
imp 1619 89
* 733 5
= 1621 944
imp 999 797
all 1623
imp 1544 1624
imp 1622 1625
imp 1620 1626
imp 1616 1627
imp 1598 1628
imp 1596 1629
imp 1583 1630
imp 985 1631
imp 1503 1632
imp 1575 1633
all 1634
* 1519 1483
= 1636 0
* 1519 1
* 1484 5
+ 1638 1639
+ 1640 983
+ 1578 994
= 1641 1642
v n17
+ 1644 1584
= 59 1645
imp 1646 89
all 1647
imp 1648 89
= 59 994
imp 1650 89
all 1651
imp 1652 89
imp 1653 773
imp 1649 1654
all 1655
imp 1524 1594
all 1657
= 241 983
imp 1659 89
all 1660
imp 1661 89
= 241 961
imp 1663 89
all 1664
imp 1665 89
imp 1593 384
imp 1653 1667
all 1668
imp 1669 89
imp 1666 1670
imp 1671 89
imp 1672 89
imp 1662 1673
imp 1674 89
= 69 961
= 70 944
imp 1536 797
all 1678
imp 1677 1679
imp 1676 1680
imp 328 1681
imp 1675 1682
imp 1658 1683
imp 1656 1684
imp 1643 1685
imp 1507 1686
imp 1505 1687
imp 1637 1688
all 1689
all 1690
* 1584 1519
= 1692 0
* 1584 1
* 1483 5
+ 1694 1695
+ 1696 994
+ 1640 993
= 1697 1698
v n18
+ 1700 1644
= 59 1701
imp 1702 89
all 1703
imp 1704 89
= 59 993
imp 1706 89
all 1707
imp 1708 89
imp 1709 773
imp 1705 1710
all 1711
imp 1589 1008
all 1713
= 241 994
imp 1715 89
all 1716
imp 1717 89
imp 1709 738
all 1719
imp 1720 89
imp 732 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
= 69 983
imp 1489 797
all 1728
imp 870 1729
imp 1727 1730
imp 328 1731
imp 1726 1732
imp 1714 1733
imp 1712 1734
imp 1699 1735
imp 1503 1736
imp 1575 1737
imp 1693 1738
all 1739
all 1740
all 1741
* 1644 1584
= 1743 0
* 1644 1
* 1519 5
+ 1745 1746
+ 1747 993
+ 1696 1484
= 1748 1749
v n19
+ 1751 1700
= 59 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 1000
all 1757
imp 1649 1008
all 1759
imp 1524 797
all 1761
imp 870 1762
imp 869 1763
imp 328 1764
imp 746 1765
imp 1760 1766
imp 1758 1767
imp 1750 1768
imp 1505 1769
imp 1637 1770
imp 1744 1771
all 1772
all 1773
all 1774
all 1775
* 1700 1644
= 1777 0
* 1483 441
= 1779 0
* 1700 1
* 1584 5
+ 1781 1782
+ 1783 441
+ 1747 1483
= 1784 1785
v n20
+ 1787 1751
= 59 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 1000
all 1793
imp 1705 1008
all 1795
+ 1584 925
= 59 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 797
all 1802
imp 870 1803
imp 869 1804
imp 328 1805
imp 746 1806
imp 1796 1807
imp 1794 1808
imp 1786 1809
imp 1780 1810
imp 1693 1811
imp 1778 1812
all 1813
all 1814
all 1815
all 1816
all 1817
* 1751 1700
= 1819 0
* 1751 1
* 1644 5
+ 1821 1822
+ 1823 441
+ 1783 733
= 1824 1825
v n21
+ 1827 1787
= 59 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 1000
all 1833
imp 1756 1008
all 1835
imp 1836 1021
imp 1834 1837
imp 1826 1838
imp 913 1839
imp 1744 1840
imp 1820 1841
all 1842
all 1843
all 1844
all 1845
all 1846
all 1847
* 1787 1751
= 1849 0
* 1700 925
= 1851 0
* 1787 1
* 1700 5
+ 1853 1854
+ 1855 441
+ 1821 951
+ 1857 733
= 1856 1858
v n22
+ 1860 1827
= 59 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 1000
all 1866
+ 1787 961
= 59 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 1008
all 1873
imp 1874 1021
imp 1867 1875
imp 1859 1876
imp 913 1877
imp 1852 1878
imp 1850 1879
all 1880
all 1881
all 1882
all 1883
all 1884
all 1885
all 1886
* 1827 1787
= 1888 0
* 1827 1
+ 1890 947
+ 1891 441
+ 1853 951
+ 1893 733
= 1892 1894
v n23
+ 1896 1860
= 59 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 1000
all 1902
imp 1903 1022
imp 1895 1904
imp 913 1905
imp 946 1906
imp 1889 1907
all 1908
all 1909
all 1910
all 1911
all 1912
all 1913
all 1914
all 1915
* 1860 961
= 1917 0
* 1860 1
+ 1919 947
+ 1920 441
= 1921 991
v n24
+ 1923 994
= 59 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 1000
all 1929
imp 1930 1022
imp 1922 1931
imp 913 1932
imp 946 1933
imp 1918 1934
all 1935
all 1936
all 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
spec 1037 993 1174
spec 1944 994 1945
spec 1916 983 1946
spec 1887 961 1947
spec 1848 944 1948
spec 1818 925 1949
spec 1776 733 1950
spec 1742 441 1951
spec 1691 137 1952
spec 1635 122 1953
spec 1573 17 1954
mp 1503 1955 1174
mp 985 1956 1174
mp 946 1957 1174
mp 1501 1958 1174
mp 1492 1959 1174
mp 1482 1960 1174
mp 1479 1961 1174
mp 1458 1962 1174
mp 1454 1963 1174
mp 1453 1964 1174
mp 1010 1452 1965
mp 1425 1446 1966
imp 1007 823
all 1968
spec 1450 17 1451
imp 1463 1407
imp 1561 1971
imp 1560 1972
imp 1556 1973
imp 1538 1974
imp 1531 1975
imp 1518 1976
imp 1509 1977
imp 1507 1978
imp 1505 1979
imp 999 774
all 1981
imp 1544 1982
imp 1622 1983
imp 1620 1984
imp 1616 1985
imp 1598 1986
imp 1596 1987
imp 1583 1988
imp 985 1989
imp 1503 1990
imp 1575 1991
all 1992
imp 1536 774
all 1994
imp 1677 1995
imp 1676 1996
imp 328 1997
imp 1675 1998
imp 1658 1999
imp 1656 2000
imp 1643 2001
imp 1507 2002
imp 1505 2003
imp 1637 2004
all 2005
all 2006
imp 1489 774
all 2008
imp 870 2009
imp 1727 2010
imp 328 2011
imp 1726 2012
imp 1714 2013
imp 1712 2014
imp 1699 2015
imp 1503 2016
imp 1575 2017
imp 1693 2018
all 2019
all 2020
all 2021
imp 1524 774
all 2023
imp 870 2024
imp 869 2025
imp 328 2026
imp 746 2027
imp 1760 2028
imp 1758 2029
imp 1750 2030
imp 1505 2031
imp 1637 2032
imp 1744 2033
all 2034
all 2035
all 2036
all 2037
imp 1801 774
all 2039
imp 870 2040
imp 869 2041
imp 328 2042
imp 746 2043
imp 1796 2044
imp 1794 2045
imp 1786 2046
imp 1780 2047
imp 1693 2048
imp 1778 2049
all 2050
all 2051
all 2052
all 2053
all 2054
imp 1836 1059
imp 1834 2056
imp 1826 2057
imp 913 2058
imp 1744 2059
imp 1820 2060
all 2061
all 2062
all 2063
all 2064
all 2065
all 2066
imp 1874 1059
imp 1867 2068
imp 1859 2069
imp 913 2070
imp 1852 2071
imp 1850 2072
all 2073
all 2074
all 2075
all 2076
all 2077
all 2078
all 2079
imp 1903 1060
imp 1895 2081
imp 913 2082
imp 946 2083
imp 1889 2084
all 2085
all 2086
all 2087
all 2088
all 2089
all 2090
all 2091
all 2092
imp 1930 1060
imp 1922 2094
imp 913 2095
imp 946 2096
imp 1918 2097
all 2098
all 2099
all 2100
all 2101
all 2102
all 2103
all 2104
all 2105
all 2106
spec 1075 993 1174
spec 2107 994 2108
spec 2093 983 2109
spec 2080 961 2110
spec 2067 944 2111
spec 2055 925 2112
spec 2038 733 2113
spec 2022 441 2114
spec 2007 137 2115
spec 1993 122 2116
spec 1980 17 2117
mp 1503 2118 1174
mp 985 2119 1174
mp 946 2120 1174
mp 1501 2121 1174
mp 1492 2122 1174
mp 1482 2123 1174
mp 1479 2124 1174
mp 1458 2125 1174
mp 1454 2126 1174
mp 1453 2127 1174
mp 1969 1970 2128
mp 1423 1967 2129
mp 1416 1421 2130
mp 1396 1413 2131
mp 1357 1394 2132
mp 1346 1174 1174
intro 2134
intro 2135
mp 1349 2133 2136
intro 2137
dne 2138
= 1 1341
= 1341 1
* 441 122
* 137 2142
= 2143 477
refl 1193
law 2145
subst 2144 156 441 1174 2146
* 122 137
* 17 2148
= 1 2143
= 2143 1
= 1124 1
* 757 137
* 2148 1
* 122 477
= 2154 2155
spec 1231 122 1232
spec 2156 137 2157
* 602 441
* 1 441
= 2159 2160
refl 1216
law 2162
subst 2161 544 757 1250 2163
= 1 2159
* 602 1
* 137 241
= 2166 2167
spec 1273 17 1274
spec 2168 137 2169
subst 2165 1216 1202 2170 2163
subst 2152 1216 2153 2164 2171
subst 2152 2153 2149 2158 2172
= 444 2160
spec 66 137 1174
spec 2174 17 2175
subst 2144 156 752 2176 2146
subst 2151 1202 2149 2173 2177
subst 2150 1193 2149 2178 2146
* 441 2148
= 2180 1
* 122 1350
= 2182 241
spec 2174 122 2175
refl 1248
law 2185
subst 2183 602 2148 2184 2186
* 752 122
* 1123 1
* 122 444
= 2189 2190
spec 1231 137 1232
spec 2191 122 2192
* 2142 137
= 2194 1217
refl 1261
law 2196
subst 2195 156 752 2176 2197
= 1 2194
* 2142 1
* 441 241
= 2200 2201
* 1621 1
* 733 59
= 2203 2204
all 2205
spec 86 137 1174
spec 2206 17 2207
spec 2202 122 2208
subst 2199 1261 1245 2209 2197
subst 2181 1261 2188 2198 2210
subst 2181 2188 1248 2193 2211
subst 2181 1248 2149 2187 2212
= 1341 444
refl 1190
law 2215
subst 2214 544 757 1250 2216
subst 2141 1245 2149 2213 2217
subst 2141 2149 1193 2179 2218
subst 2141 1193 1123 2147 2219
subst 2140 1190 1123 2220 2216
subst 437 1123 1190 2221 1174
mp 1345 2139 2222
mp 515 1340 2223
intro 2224
intro 2225
gen 2226
mp 1167 1314 2227
intro 2228
mp 1170 1188 2229
intro 2230
mp 1173 1174 2231
= 70 1134
imp 2233 89
all 2234
imp 2235 89
* 441 925
= 59 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 380
imp 1007 2242
all 2243
imp 2244 89
imp 2236 2245
imp 2246 89
imp 2247 89
imp 1323 2248
imp 2249 89
* 5 962
= 1094 2251
imp 2252 89
all 2253
imp 2254 89
* 5 1134
= 1094 2256
imp 2257 89
all 2258
imp 2259 89
* 17 1003
= 59 2261
imp 2262 89
all 2263
imp 2264 89
* 17 2237
= 59 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 761
imp 2265 2271
all 2272
imp 2273 89
imp 2260 2274
imp 2275 89
imp 2276 89
imp 2255 2277
imp 2278 89
imp 2250 2279
= 70 2237
imp 2281 89
all 2282
imp 2283 89
* 733 944
= 59 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 380
imp 1405 2290
all 2291
imp 2292 89
imp 2284 2293
imp 2294 89
imp 2295 89
imp 1400 2296
imp 2297 89
* 5 1003
= 1094 2299
imp 2300 89
all 2301
imp 2302 89
* 5 2237
= 1094 2304
imp 2305 89
all 2306
imp 2307 89
* 17 1401
= 59 2309
imp 2310 89
all 2311
imp 2312 89
* 17 2285
= 59 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 761
imp 2313 2319
all 2320
imp 2321 89
imp 2308 2322
imp 2323 89
imp 2324 89
imp 2303 2325
imp 2326 89
imp 2298 2327
all 2328
= 70 1401
imp 2330 89
all 2331
imp 2332 89
imp 999 1084
all 2334
imp 2335 89
imp 1083 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
* 5 1401
= 1094 2342
imp 2343 89
all 2344
imp 2345 89
* 17 995
= 59 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 762
all 2352
imp 2353 89
imp 1104 2354
imp 2355 89
imp 2356 89
imp 2346 2357
imp 2358 89
imp 2341 2359
all 2360
all 2361
spec 1115 926 1174
spec 2362 752 2363
spec 2329 1 2364
spec 2280 122 2365
mp 1173 2366 2231
mp 1152 2232 2367
intro 2368
intro 2369
intro 2370
intro 2371
intro 2372
intro 2373
intro 2374
intro 2375
intro 2376
intro 2377
intro 2378
intro 2379
gen 2380
gen 2381
gen 2382
gen 2383
gen 2384
gen 2385
gen 2386
gen 2387
gen 2388
gen 2389
gen 2390
gen 2391
intro 2392
= 1205 69
imp 2394 89
all 2395
imp 2396 89
imp 414 2397
spec 717 1 1174
spec 716 5 2399
spec 2398 122 2400
mp 1080 1174 1174
intro 2402
intro 2403
mp 1091 1174 2404
intro 2405
dne 2406
mp 1080 2401 2407
mp 1099 1174 2408
spec 2398 17 2400
mp 1089 1174 1174
intro 2411
intro 2412
mp 1091 1174 2413
intro 2414
dne 2415
mp 1083 1174 1174
intro 2417
intro 2418
mp 1088 2416 2419
intro 2420
dne 2421
mp 1083 2410 2422
mp 1104 1174 2423
= 477 733
imp 2425 89
all 2426
imp 2427 89
= 477 441
imp 2429 89
all 2430
imp 2431 89
imp 737 515
imp 1384 2433
all 2434
imp 2435 89
imp 2432 2436
imp 2437 89
imp 2438 89
imp 2428 2439
imp 2440 89
* 122 733
= 59 2442
imp 2443 89
all 2444
imp 2445 89
= 59 2148
imp 2447 89
all 2448
imp 2449 89
imp 1156 2450
imp 2446 2451
imp 2441 2452
* 17 925
= 59 2454
imp 2455 89
all 2456
imp 2457 89
* 17 733
= 59 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 751
imp 2458 2464
imp 1479 2465
all 2466
= 241 944
imp 2468 89
all 2469
imp 2470 89
= 241 925
imp 2472 89
all 2473
imp 2474 89
imp 1470 384
imp 1528 2476
all 2477
imp 2478 89
imp 2475 2479
imp 2480 89
imp 2481 89
imp 2471 2482
imp 2483 89
* 17 944
= 59 2485
imp 2486 89
all 2487
imp 2488 89
imp 2458 761
imp 2489 2490
imp 2484 2491
all 2492
all 2493
imp 1593 738
all 2495
imp 2496 89
imp 732 2497
imp 2498 89
imp 2499 89
imp 1666 2500
imp 2501 89
* 17 961
= 59 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 762
imp 2502 2508
all 2509
all 2510
all 2511
spec 768 137 1174
spec 2512 122 2513
spec 2494 17 2514
spec 2467 5 2515
spec 2453 1 2516
mp 746 2517 1174
mp 751 2518 1174
mp 756 2519 1174
intro 2520
intro 2521
gen 2522
mp 1105 2424 2523
intro 2524
mp 1108 2409 2525
intro 2526
intro 2527
gen 2528
gen 2529
gen 2530
gen 2531
mp 1116 2393 2532
intro 2533
spec 1562 1 1174
* 1003 122
= 59 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 1007
imp 1007 2540
imp 2542 89
imp 2541 2543
imp 262 1008
all 2545
* 1401 137
= 59 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 1405
imp 1405 2551
imp 2553 89
imp 2552 2554
imp 2555 89
imp 2546 2556
* 995 17
= 59 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 999
imp 999 2562
imp 2564 89
imp 2563 2565
imp 2566 89
imp 799 2567
all 2568
spec 811 962 1174
spec 2569 17 2570
spec 2557 1 2571
imp 380 823
all 2573
imp 814 776
imp 1083 2575
spec 817 5 1410
spec 2576 17 2577
mp 262 2578 1174
imp 384 797
all 2580
imp 1429 2546
spec 821 17 1174
spec 2582 5 2583
= 158 137
= 544 441
imp 2429 1429
imp 1454 2587
imp 1458 2588
imp 1479 2589
= 442 925
imp 1463 776
imp 2591 2592
imp 1560 2593
imp 1556 2594
all 2595
imp 1528 384
imp 1593 2597
all 2598
imp 2599 89
imp 2471 2600
imp 2601 89
imp 2602 89
imp 1666 2603
imp 2604 89
= 69 944
= 70 925
imp 2607 776
imp 2606 2608
imp 328 2609
imp 2605 2610
all 2611
all 2612
imp 1653 738
all 2614
imp 2615 89
imp 732 2616
imp 2617 89
imp 2618 89
imp 1662 2619
imp 2620 89
imp 1676 871
imp 328 2622
imp 2621 2623
all 2624
all 2625
all 2626
spec 878 441 1174
spec 2627 137 2628
spec 2613 122 2629
spec 2596 17 2630
spec 2590 5 2631
mp 2441 2632 1174
mp 661 2633 1174
mp 2586 2634 1174
mp 2585 2635 1174
mp 2581 2584 2636
mp 2574 2579 2637
mp 825 2572 2638
mp 2541 1174 1174
intro 2640
intro 2641
mp 2544 2639 2642
intro 2643
dne 2644
* 961 17
+ 1580 2646
+ 2647 733
* 983 5
* 944 17
+ 2649 2650
+ 2651 925
= 2648 2652
* 925 733
= 2654 0
* 1532 122
= 59 2656
imp 2657 89
all 2658
imp 2659 89
imp 1160 2551
imp 2660 2661
imp 1501 2662
imp 946 2663
imp 985 2664
imp 1503 2665
+ 1639 1511
+ 2667 944
+ 1577 1515
+ 2669 961
= 2668 2670
* 1485 17
= 59 2672
imp 2673 89
all 2674
imp 2675 89
* 995 441
= 59 2677
imp 2678 89
all 2679
imp 2680 89
imp 1007 2681
imp 2676 2682
imp 2671 2683
imp 1509 2684
imp 1507 2685
imp 1505 2686
all 2687
+ 1695 1493
+ 2689 961
+ 1639 1497
+ 2691 983
= 2690 2692
* 1520 17
= 59 2694
imp 2695 89
all 2696
imp 2697 89
imp 1405 2660
imp 2698 2699
imp 2693 2700
imp 985 2701
imp 1503 2702
imp 1575 2703
all 2704
all 2705
* 994 122
= 2707 0
* 1484 17
+ 1746 2709
+ 2710 122
+ 2689 994
= 2711 2712
* 1585 17
= 59 2714
imp 2715 89
all 2716
imp 2717 89
+ 993 137
= 59 2719
imp 2720 89
all 2721
imp 2722 89
* 1485 122
= 59 2724
imp 2725 89
all 2726
imp 2727 89
imp 2723 2728
imp 2718 2729
imp 2713 2730
imp 2708 2731
imp 1505 2732
imp 1637 2733
all 2734
all 2735
all 2736
* 1483 17
+ 1782 2738
+ 2739 122
+ 2710 137
= 2740 2741
* 1645 17
= 59 2743
imp 2744 89
all 2745
imp 2746 89
* 1520 122
= 59 2748
imp 2749 89
all 2750
imp 2751 89
imp 924 2752
imp 2747 2753
imp 2742 2754
imp 914 2755
imp 1575 2756
imp 1693 2757
all 2758
all 2759
all 2760
all 2761
* 1519 441
= 2763 0
* 1519 17
+ 1822 2765
+ 2766 122
+ 1782 952
+ 2768 137
= 2767 2769
* 1701 17
= 59 2771
imp 2772 89
all 2773
imp 2774 89
+ 1584 733
* 2776 122
= 59 2777
imp 2778 89
all 2779
imp 2780 89
imp 924 2781
imp 2775 2782
imp 2770 2783
imp 914 2784
imp 2764 2785
imp 1744 2786
all 2787
all 2788
all 2789
all 2790
all 2791
+ 1854 948
+ 2793 122
+ 1822 952
+ 2795 137
= 2794 2796
* 1752 17
= 59 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 1039
imp 2797 2803
imp 914 2804
imp 913 2805
imp 1778 2806
all 2807
all 2808
all 2809
all 2810
all 2811
all 2812
* 1751 925
= 2814 0
* 1751 5
+ 2816 948
+ 2817 122
= 2818 954
+ 1787 944
* 2820 17
= 59 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 1039
imp 2819 2826
imp 914 2827
imp 913 2828
imp 2815 2829
all 2830
all 2831
all 2832
all 2833
all 2834
all 2835
all 2836
spec 1052 994 1174
spec 2837 983 2838
spec 2813 961 2839
spec 2792 944 2840
spec 2762 925 2841
spec 2737 733 2842
spec 2706 17 2843
spec 2688 5 2844
spec 2666 1 2845
mp 1507 2846 1174
mp 1509 2847 1174
mp 2655 2848 1174
mp 2653 2849 1174
* 1401 5
= 2347 1
* 5 983
* 5 994
+ 2853 2854
= 1 2558
= 2558 1
+ 983 994
* 2858 5
+ 994 993
* 2860 17
= 2861 1
+ 2649 1580
+ 1497 1493
= 2864 1
+ 2853 1580
* 17 994
+ 2867 1493
+ 2867 1
= 2868 2869
* 1 993
= 1514 2871
spec 66 994 1174
spec 2872 5 2873
refl 2866
law 2875
subst 2870 1580 2854 2874 2876
+ 1 1493
= 2864 2878
* 994 1
* 1 994
= 2880 2881
spec 66 983 1174
spec 2882 5 2883
refl 2863
law 2885
subst 2879 2649 2853 2884 2886
subst 2865 2866 2855 2877 2887
* 2860 1
+ 2880 1514
= 2889 2890
+ 993 5
* 2892 1
+ 1514 59
= 2893 2894
all 2895
spec 80 983 1174
spec 2896 994 2897
spec 2891 5 2898
subst 2862 2863 2855 2888 2899
* 1 17
= 2558 2901
+ 993 1
+ 1 993
= 2903 2904
spec 15 994 1174
spec 2905 983 2906
refl 2851
law 2908
subst 2902 1401 2858 2907 2909
subst 2857 2859 2855 2900 2910
subst 2856 2851 2855 2911 2909
* 5 2858
+ 994 1
* 17 2914
+ 2867 70
= 2915 2916
* 122 8
+ 158 241
= 2918 2919
all 2920
spec 74 5 1174
spec 2921 983 2922
spec 2917 994 2923
= 2347 70
refl 2342
law 2926
subst 2925 1401 2858 2907 2927
subst 2852 2913 2855 2924 2928
subst 2852 2855 2851 2912 2929
= 70 158
imp 2931 89
all 2932
imp 2933 89
imp 1083 2934
spec 251 5 1297
spec 2935 1401 2936
mp 262 2937 1174
subst 437 2342 2851 2930 2938
mp 2562 2850 2939
mp 1015 2940 1174
mp 2540 2645 2941
mp 1007 2535 2942
= 1 156
refl 158
law 2945
subst 2944 158 1100 1240 2946
spec 2935 122 2936
mp 262 2948 1174
subst 437 1100 158 2947 2949
subst 437 158 137 1174 2950
mp 515 2943 2951
intro 2952
intro 2953
gen 2954
intro 2955
intro 2956
intro 2957
intro 2958
intro 2959
intro 2960
intro 2961
intro 2962
intro 2963
intro 2964
gen 2965
gen 2966
gen 2967
gen 2968
gen 2969
gen 2970
gen 2971
gen 2972
gen 2973
gen 2974
gen 2975
mp 1076 2534 2976
intro 2977
+ 948 952
+ 733 441
* 2980 17
* 733 122
+ 1434 2982
= 2983 1
+ 747 2459
= 1 956
= 956 1
+ 441 733
* 2988 17
+ 733 925
* 2990 122
= 2991 1
+ 952 948
+ 2982 1434
= 2994 1
+ 747 948
+ 2442 1434
+ 2442 1
= 2997 2998
* 1 925
= 1599 3000
spec 66 733 1174
spec 3001 17 3002
refl 2996
law 3004
subst 2999 948 2459 3003 3005
+ 1 1434
= 2994 3007
* 1 733
= 1539 3009
spec 66 441 1174
spec 3010 17 3011
refl 2993
law 3013
subst 3008 952 747 3012 3014
subst 2995 2996 2985 3006 3015
* 2990 1
+ 1539 1599
= 3017 3018
+ 925 5
* 3020 1
+ 1599 59
= 3021 3022
all 3023
spec 80 441 1174
spec 3024 733 3025
spec 3019 17 3026
subst 2992 2993 2985 3016 3027
= 956 1219
+ 925 1
+ 1 925
= 3030 3031
spec 15 733 1174
spec 3032 441 3033
refl 2981
law 3035
subst 3029 2980 2988 3034 3036
subst 2987 2989 2985 3028 3037
subst 2986 2981 2985 3038 3036
+ 2459 747
* 122 925
+ 3041 1
+ 1 3041
= 3042 3043
spec 15 2459 1174
spec 3044 747 3045
+ 2459 952
+ 3041 2982
= 3048 3042
refl 3047
law 3050
subst 3049 952 747 3012 3051
+ 1 2982
= 2983 3053
refl 2979
law 3055
subst 3054 948 2459 3003 3056
subst 2984 3047 3040 3052 3057
subst 2984 3040 2985 3046 3058
subst 2984 2985 2981 3039 3059
+ 2646 2650
= 59 3061
imp 3062 89
all 3063
imp 3064 89
+ 948 947
+ 3066 122
+ 952 951
+ 3068 137
= 3067 3069
* 947 951
= 3071 0
* 948 952
= 3073 0
* 1434 2982
= 3075 0
* 2646 2650
= 3077 0
= 1350 0
+ 1434 2646
+ 3080 137
+ 2982 2650
+ 3082 441
= 3081 3083
+ 1494 1498
= 59 3085
imp 3086 89
all 3087
imp 3088 89
= 59 2980
imp 3090 89
all 3091
imp 3092 89
* 944 137
* 925 137
+ 3094 3095
= 59 3096
imp 3097 89
all 3098
imp 3099 89
imp 3093 3100
imp 3089 3101
imp 3084 3102
imp 3079 3103
imp 3078 3104
imp 3076 3105
* 3094 3095
= 3107 0
* 1494 1498
= 3109 0
= 1621 0
+ 3094 1494
+ 3112 5
+ 3095 1498
+ 3114 733
= 3113 3115
+ 1511 1515
= 59 3117
imp 3118 89
all 3119
imp 3120 89
+ 925 17
= 59 3122
imp 3123 89
all 3124
imp 3125 89
* 961 441
* 944 441
+ 3127 3128
= 59 3129
imp 3130 89
all 3131
imp 3132 89
imp 3126 3133
imp 3121 3134
imp 3116 3135
imp 3111 3136
imp 3110 3137
imp 3108 3138
all 3139
* 3127 3128
= 3141 0
* 1511 1515
= 3143 0
+ 3127 1511
+ 3145 5
+ 3128 1515
+ 3147 17
= 3146 3148
* 993 441
* 994 441
+ 3150 3151
= 59 3152
imp 3153 89
all 3154
imp 3155 89
* 983 733
* 961 733
+ 3157 3158
= 59 3159
imp 3160 89
all 3161
imp 3162 89
imp 903 3163
imp 3156 3164
imp 3149 3165
imp 898 3166
imp 3144 3167
imp 3142 3168
all 3169
all 3170
* 3157 3158
= 3172 0
* 3150 122
= 3174 0
+ 3157 3150
+ 3176 5
+ 3158 122
+ 3178 17
= 3177 3179
* 1484 733
+ 3181 137
= 59 3182
imp 3183 89
all 3184
imp 3185 89
* 994 925
* 983 925
+ 3187 3188
= 59 3189
imp 3190 89
all 3191
imp 3192 89
imp 903 3193
imp 3186 3194
imp 3180 3195
imp 898 3196
imp 3175 3197
imp 3173 3198
all 3199
all 3200
all 3201
* 3187 3188
= 3203 0
+ 3187 137
+ 3205 5
+ 3188 122
+ 3207 17
= 3206 3208
* 993 944
* 994 944
+ 3210 3211
= 59 3212
imp 3213 89
all 3214
imp 3215 89
imp 903 3216
imp 924 3217
imp 3209 3218
imp 898 3219
imp 914 3220
imp 3204 3221
all 3222
all 3223
all 3224
all 3225
* 3210 441
= 3227 0
+ 3210 137
+ 3229 5
= 3230 918
* 1484 961
+ 3232 733
= 59 3233
imp 3234 89
all 3235
imp 3236 89
imp 903 3237
imp 924 3238
imp 3231 3239
imp 898 3240
imp 914 3241
imp 3228 3242
all 3243
all 3244
all 3245
all 3246
all 3247
spec 942 948 1174
spec 3248 952 3249
spec 3226 947 3250
spec 3202 951 3251
spec 3171 137 3252
spec 3140 122 3253
spec 3106 1 3254
= 3075 1
* 17 17
* 912 3257
* 122 122
* 2654 3259
= 3260 1
* 0 3257
spec 49 3257 1174
* 1 3259
= 3260 3264
refl 3258
law 3266
subst 3265 912 0 1174 3267
subst 3261 3262 0 3263 3268
* 441 733
* 17 3270
* 17 3271
= 1 3260
* 3270 3257
* 733 925
* 3275 3259
= 3276 1
* 17 2459
* 441 3278
* 122 3041
* 733 3280
= 3281 1
* 441 2459
* 17 3283
* 733 3041
* 122 3285
= 3286 241
= 3285 1
* 747 733
* 2442 1
* 122 1539
= 3290 3291
spec 1231 441 1232
spec 3292 733 3293
* 952 733
* 2982 925
= 3296 3000
refl 3295
law 3298
subst 3297 952 747 3012 3299
= 1 3296
* 2982 1
* 733 241
= 3302 3303
* 951 1
* 925 59
= 3305 3306
all 3307
spec 86 441 1174
spec 3308 17 3309
spec 3304 733 3310
subst 3301 3295 3283 3311 3299
subst 3288 3295 3289 3300 3312
subst 3288 3289 3271 3294 3313
refl 3284
law 3315
subst 3287 3283 3271 3314 3316
* 747 2459
spec 3292 2459 3293
* 952 2459
* 2982 3041
* 1 3041
= 3321 3322
refl 3320
law 3324
subst 3323 952 747 3012 3325
= 1 3321
spec 3304 2459 3310
subst 3327 3320 3279 3328 3325
subst 3282 3320 3318 3326 3329
subst 3282 3318 3284 3319 3330
subst 3282 3284 3272 3317 3331
* 733 3257
* 441 3333
* 925 3259
* 733 3335
= 3336 1539
= 3335 1
* 17 948
* 122 1434
= 3340 241
refl 3339
law 3342
subst 3341 948 2459 3003 3343
* 2459 17
* 3041 1
* 122 1599
= 3346 3347
spec 1231 733 1232
spec 3348 17 3349
* 948 17
* 1434 122
= 3352 1219
refl 3351
law 3354
subst 3353 948 2459 3003 3355
= 1 3352
* 1434 1
* 925 241
= 3358 3359
* 947 1
* 944 59
= 3361 3362
all 3363
spec 86 733 1174
spec 3364 17 3365
spec 3360 17 3366
subst 3357 3351 3333 3367 3355
subst 3338 3351 3345 3356 3368
subst 3338 3345 3339 3350 3369
subst 3338 3339 3278 3344 3370
refl 3334
law 3372
subst 3337 3333 3278 3371 3373
* 3275 1
* 733 1599
= 3375 3376
spec 3308 733 3309
spec 3377 3257 3378
subst 3277 3334 3279 3374 3379
subst 3277 3279 3272 3332 3380
spec 3001 441 3002
subst 3265 912 3270 3382 3267
subst 3261 3274 3272 3381 3383
subst 3273 3258 3272 3384 3267
* 2459 747
* 3041 2442
= 3387 1
* 733 747
* 17 3389
* 925 2442
* 122 3391
= 3392 241
= 3391 1
* 17 912
* 122 2654
= 3396 241
refl 3395
law 3398
subst 3397 912 3270 3382 3399
* 2459 441
spec 3348 441 3349
* 948 441
* 1434 733
= 3404 3009
refl 3403
law 3406
subst 3405 948 2459 3003 3407
= 1 3404
spec 3360 441 3366
subst 3409 3403 3389 3410 3407
subst 3394 3403 3401 3408 3411
subst 3394 3401 3395 3402 3412
subst 3394 3395 3271 3400 3413
refl 3390
law 3415
subst 3393 3389 3271 3414 3416
spec 3348 747 3349
subst 3388 3390 3272 3417 3418
* 2459 952
* 3041 2982
= 3421 3346
refl 3420
law 3423
subst 3422 952 747 3012 3424
* 1 2982
= 3075 3426
refl 3073
law 3428
subst 3427 948 2459 3003 3429
subst 3256 3420 3386 3425 3430
subst 3256 3386 3272 3419 3431
subst 3256 3272 3258 3385 3432
subst 3256 3258 0 3269 3433
mp 3074 3255 3434
= 3077 1
* 5 5
* 945 3437
* 1508 3257
= 3439 1
* 0 3437
spec 49 3437 1174
* 1 3257
= 3439 3443
refl 3438
law 3445
subst 3444 945 0 1174 3446
subst 3440 3441 0 3442 3447
* 925 944
* 5 3449
* 5 3450
= 1 3439
* 3449 3437
* 944 961
* 3454 3257
= 3455 1
* 5 944
* 5 3457
* 925 3458
* 17 2503
* 944 3460
= 3461 1
* 925 3457
* 5 3463
* 944 2503
* 17 3465
= 3466 70
= 3465 1
* 5 925
* 3469 944
* 2485 1
* 944 1
* 17 3472
= 3471 3473
spec 1211 925 1212
spec 3474 944 3475
* 951 944
* 2650 961
* 1 961
= 3478 3479
* 1 944
= 3472 3481
spec 66 925 1174
spec 3482 5 3483
refl 3477
law 3485
subst 3480 951 3469 3484 3486
= 1 3478
* 2650 1
* 944 70
= 3489 3490
* 961 5
* 3492 1
* 961 59
= 3493 3494
all 3495
spec 86 925 1174
spec 3496 5 3497
spec 3491 944 3498
subst 3488 3477 3463 3499 3486
subst 3468 3477 3470 3487 3500
subst 3468 3470 3450 3476 3501
refl 3464
law 3503
subst 3467 3463 3450 3502 3504
* 3469 3457
spec 3474 3457 3475
* 951 3457
* 2650 2503
* 1 2503
= 3509 3510
refl 3508
law 3512
subst 3511 951 3469 3484 3513
= 1 3509
spec 3491 3457 3498
subst 3515 3508 3459 3516 3513
subst 3462 3508 3506 3514 3517
subst 3462 3506 3464 3507 3518
subst 3462 3464 3451 3505 3519
* 944 3437
* 925 3521
* 961 3257
* 944 3523
= 3524 3472
= 3523 1
* 5 947
* 17 2646
= 3528 70
= 989 3479
spec 66 944 1174
spec 3530 5 3531
refl 3527
law 3533
subst 3529 947 3457 3532 3534
* 3457 5
* 2503 1
* 17 989
= 3537 3538
spec 1211 944 1212
spec 3539 5 3540
* 947 5
* 2646 17
= 3543 2901
refl 3542
law 3545
subst 3544 947 3457 3532 3546
= 1 3543
* 2646 1
* 961 70
= 3549 3550
* 2649 1
* 983 59
= 3552 3553
all 3554
spec 86 944 1174
spec 3555 5 3556
spec 3551 5 3557
subst 3548 3542 3521 3558 3546
subst 3526 3542 3536 3547 3559
subst 3526 3536 3527 3541 3560
subst 3526 3527 3458 3535 3561
refl 3522
law 3563
subst 3525 3521 3458 3562 3564
* 3454 1
* 944 989
= 3566 3567
spec 3496 944 3497
spec 3568 3437 3569
subst 3456 3522 3459 3565 3570
subst 3456 3459 3451 3520 3571
spec 3530 925 3531
subst 3444 945 3449 3573 3446
subst 3440 3453 3451 3572 3574
subst 3452 3438 3451 3575 3446
* 3457 3469
* 2503 2485
= 3578 1
* 944 3469
* 5 3580
* 961 2485
* 17 3582
= 3583 70
= 3582 1
* 5 945
* 17 1508
= 3587 70
refl 3586
law 3589
subst 3588 945 3449 3573 3590
* 3457 925
spec 3539 925 3540
* 947 925
* 2646 944
= 3595 3481
refl 3594
law 3597
subst 3596 947 3457 3532 3598
= 1 3595
spec 3551 925 3557
subst 3600 3594 3580 3601 3598
subst 3585 3594 3592 3599 3602
subst 3585 3592 3586 3593 3603
subst 3585 3586 3450 3591 3604
refl 3581
law 3606
subst 3584 3580 3450 3605 3607
spec 3539 3469 3540
subst 3579 3581 3451 3608 3609
* 3457 951
* 2503 2650
= 3612 3537
refl 3611
law 3614
subst 3613 951 3469 3484 3615
* 1 2650
= 3077 3617
refl 3071
law 3619
subst 3618 947 3457 3532 3620
subst 3436 3611 3577 3616 3621
subst 3436 3577 3451 3610 3622
subst 3436 3451 3438 3576 3623
subst 3436 3438 0 3448 3624
mp 3072 3435 3625
mp 914 3626 1174
= 3081 1
+ 2646 1434
+ 3629 137
= 3630 1
+ 2650 2982
+ 3632 441
= 3633 1
+ 747 137
+ 3469 3635
= 1 3083
= 3083 1
+ 3469 747
+ 3639 137
+ 2485 2442
+ 3641 1
+ 2485 2998
= 3642 3643
* 122 961
+ 3645 5
+ 3646 1
+ 3645 8
= 3647 3648
all 3649
spec 23 3469 1174
spec 3650 747 3651
spec 3644 137 3652
+ 1 441
= 3083 3654
= 3082 1
+ 747 3469
+ 1 2442
= 2998 3658
spec 15 747 1174
spec 3659 3469 3660
+ 747 951
+ 2442 2650
= 3663 2998
refl 3662
law 3665
subst 3664 951 3469 3484 3666
+ 1 2650
= 3082 3668
refl 3068
law 3670
subst 3669 952 747 3012 3671
subst 3656 3662 3657 3667 3672
subst 3656 3657 3639 3661 3673
refl 3069
law 3675
subst 3655 3068 3639 3674 3676
subst 3638 3640 3636 3653 3677
subst 3637 3069 3636 3678 3676
= 3633 3654
= 3632 1
+ 3469 952
+ 2485 2982
+ 2485 1
= 3683 3684
refl 3682
law 3686
subst 3685 952 747 3012 3687
= 3632 3053
refl 953
law 3690
subst 3689 951 3469 3484 3691
subst 3681 3682 3639 3688 3692
refl 954
law 3694
subst 3680 953 3639 3693 3695
subst 3634 3640 3636 3653 3696
subst 3634 3636 3069 3679 3697
subst 3631 954 3069 3698 1174
+ 2459 122
+ 3457 3700
= 1 3630
+ 3457 2459
+ 3703 122
+ 2503 3041
+ 3705 1
+ 2503 3042
= 3706 3707
* 122 983
+ 3709 5
+ 3710 1
+ 3709 8
= 3711 3712
all 3713
spec 23 3457 1174
spec 3714 2459 3715
spec 3708 122 3716
+ 1 137
= 3630 3718
= 3629 1
+ 3457 948
+ 2503 1434
+ 2503 1
= 3722 3723
refl 3721
law 3725
subst 3724 948 2459 3003 3726
= 3629 3007
refl 949
law 3729
subst 3728 947 3457 3532 3730
subst 3720 3721 3703 3727 3731
refl 950
law 3733
subst 3719 949 3703 3732 3734
subst 3631 3704 3701 3717 3735
subst 3702 950 3701 3736 3734
= 3081 3718
= 3080 1
+ 2459 3457
spec 3044 3457 3045
+ 2459 947
+ 3041 2646
= 3743 3042
refl 3742
law 3745
subst 3744 947 3457 3532 3746
+ 1 2646
= 3080 3748
refl 3066
law 3750
subst 3749 948 2459 3003 3751
subst 3739 3742 3740 3747 3752
subst 3739 3740 3703 3741 3753
refl 3067
law 3755
subst 3738 3066 3703 3754 3756
subst 3628 3704 3701 3717 3757
subst 3628 3701 950 3737 3758
subst 3628 950 3069 3699 3759
mp 3070 3627 3760
* 1011 5
+ 947 951
= 963 1
+ 3469 3457
= 1 3061
= 3061 1
+ 3457 3469
+ 1 2503
= 3723 3769
spec 15 3457 1174
spec 3770 3469 3771
+ 3457 951
+ 2503 2650
= 3774 3723
refl 3773
law 3776
subst 3775 951 3469 3484 3777
= 3061 3668
refl 3763
law 3780
subst 3779 947 3457 3532 3781
subst 3767 3773 3768 3778 3782
subst 3767 3768 3765 3772 3783
subst 3766 3763 3765 3784 3781
+ 925 944
* 3786 5
+ 944 961
* 3788 17
= 3789 1
+ 951 947
+ 2650 2646
= 3792 1
+ 3469 947
+ 2485 2646
= 3795 3684
refl 3794
law 3797
subst 3796 947 3457 3532 3798
= 3792 3748
refl 3791
law 3801
subst 3800 951 3469 3484 3802
subst 3793 3794 3765 3799 3803
* 3788 1
+ 3472 989
= 3805 3806
+ 961 5
* 3808 1
+ 989 59
= 3809 3810
all 3811
spec 80 925 1174
spec 3812 944 3813
spec 3807 5 3814
subst 3790 3791 3765 3804 3815
= 963 2901
+ 961 1
+ 1 961
= 3818 3819
spec 15 944 1174
spec 3820 925 3821
refl 3762
law 3823
subst 3817 1011 3786 3822 3824
subst 3764 3787 3765 3816 3825
subst 3764 3765 3763 3785 3826
subst 437 3762 3763 3827 1174
mp 3065 3761 3828
mp 924 3829 1174
subst 437 2979 2981 3060 3830
intro 3831
intro 3832
intro 3833
intro 3834
intro 3835
intro 3836
gen 3837
gen 3838
gen 3839
gen 3840
gen 3841
gen 3842
gen 3843
gen 3844
gen 3845
mp 1053 2978 3846
intro 3847
imp 1536 1480
spec 3849 1 1174
imp 2660 1536
imp 1536 2660
imp 3852 89
imp 3851 3853
imp 3854 89
imp 825 3855
imp 2676 1489
imp 1489 2676
imp 3858 89
imp 3857 3859
imp 3860 89
imp 799 3861
all 3862
spec 811 1401 1174
spec 3863 5 3864
spec 3856 1 3865
imp 1429 776
imp 1080 3867
spec 817 17 1410
spec 3868 5 3869
mp 380 3870 1174
mp 2581 3871 2636
mp 799 3866 3872
mp 2563 1174 1174
intro 3874
intro 3875
mp 2566 3873 3876
intro 3877
dne 3878
imp 1160 2660
imp 2551 3880
imp 1501 3881
imp 946 3882
imp 985 3883
imp 1503 3884
imp 1007 2676
imp 2681 3886
imp 2671 3887
imp 1509 3888
imp 1507 3889
imp 1505 3890
all 3891
imp 1405 2698
imp 2660 3893
imp 2693 3894
imp 985 3895
imp 1503 3896
imp 1575 3897
all 3898
all 3899
imp 2723 2718
imp 2728 3901
imp 2713 3902
imp 2708 3903
imp 1505 3904
imp 1637 3905
all 3906
all 3907
all 3908
imp 924 2747
imp 2752 3910
imp 2742 3911
imp 914 3912
imp 1575 3913
imp 1693 3914
all 3915
all 3916
all 3917
all 3918
imp 924 2775
imp 2781 3920
imp 2770 3921
imp 914 3922
imp 2764 3923
imp 1744 3924
all 3925
all 3926
all 3927
all 3928
all 3929
imp 924 2802
imp 960 3931
imp 2797 3932
imp 914 3933
imp 913 3934
imp 1778 3935
all 3936
all 3937
all 3938
all 3939
all 3940
all 3941
imp 924 2825
imp 960 3943
imp 2819 3944
imp 914 3945
imp 913 3946
imp 2815 3947
all 3948
all 3949
all 3950
all 3951
all 3952
all 3953
all 3954
spec 981 994 1174
spec 3955 983 3956
spec 3942 961 3957
spec 3930 944 3958
spec 3919 925 3959
spec 3909 733 3960
spec 3900 17 3961
spec 3892 5 3962
spec 3885 1 3963
mp 1507 3964 1174
mp 1509 3965 1174
mp 2655 3966 1174
mp 2653 3967 1174
* 17 962
* 122 1003
= 3970 1
+ 2485 2503
= 1 2536
= 2536 1
+ 961 983
* 3975 122
= 3976 1
+ 1498 1494
= 3978 1
+ 3645 1494
+ 3645 1
= 3980 3981
* 1 983
= 986 3983
spec 66 961 1174
spec 3984 17 3985
refl 3795
law 3987
subst 3982 2646 2503 3986 3988
+ 1 1494
= 3978 3990
spec 3530 17 3531
refl 3792
law 3993
subst 3991 2650 2485 3992 3994
subst 3979 3795 3972 3989 3995
* 3975 1
+ 989 986
= 3997 3998
+ 983 5
* 4000 1
+ 986 59
= 4001 4002
all 4003
spec 80 944 1174
spec 4004 961 4005
spec 3999 17 4006
subst 3977 3792 3972 3996 4007
= 2536 1219
+ 983 1
+ 1 983
= 4010 4011
spec 15 961 1174
spec 4012 944 4013
refl 963
law 4015
subst 4009 962 3788 4014 4016
subst 3974 3789 3972 4008 4017
subst 3973 963 3972 4018 4016
* 17 3788
* 122 3818
+ 3645 241
= 4021 4022
* 137 8
+ 475 477
= 4024 4025
all 4026
spec 74 17 1174
spec 4027 944 4028
spec 4023 961 4029
= 3970 241
refl 3969
law 4032
subst 4031 962 3788 4014 4033
subst 3971 4020 3972 4030 4034
subst 3971 3972 963 4019 4035
= 70 475
imp 4037 89
all 4038
imp 4039 89
imp 1080 4040
spec 251 17 1297
spec 4041 962 4042
mp 380 4043 1174
subst 437 3969 963 4036 4044
mp 2540 3968 4045
mp 1015 4046 1174
mp 2562 3879 4047
mp 999 3850 4048
= 1 602
refl 544
law 4051
subst 4050 544 757 1250 4052
spec 4041 122 4042
mp 380 4054 1174
subst 437 757 544 4053 4055
subst 437 544 441 1174 4056
mp 737 4049 4057
intro 4058
intro 4059
gen 4060
intro 4061
intro 4062
intro 4063
intro 4064
intro 4065
intro 4066
intro 4067
intro 4068
intro 4069
intro 4070
gen 4071
gen 4072
gen 4073
gen 4074
gen 4075
gen 4076
gen 4077
gen 4078
gen 4079
gen 4080
gen 4081
mp 1038 3848 4082
intro 4083
= 1 963
subst 4085 3762 3765 3826 3824
subst 3767 3765 3762 4086 3784
= 59 2983
imp 4088 89
all 4089
imp 4090 89
= 3630 3633
imp 3093 3089
imp 3100 4093
imp 4092 4094
imp 3079 4095
imp 3076 4096
imp 3078 4097
+ 1494 3094
+ 4099 5
+ 1498 3095
+ 4101 733
= 4100 4102
imp 3126 3121
imp 3133 4104
imp 4103 4105
imp 3111 4106
imp 3108 4107
imp 3110 4108
all 4109
+ 1511 3127
+ 4111 5
+ 1515 3128
+ 4113 17
= 4112 4114
imp 903 3156
imp 3163 4116
imp 4115 4117
imp 898 4118
imp 3142 4119
imp 3144 4120
all 4121
all 4122
* 3150 3151
= 4124 0
* 3157 122
= 4126 0
+ 3150 3157
+ 4128 5
+ 3151 122
+ 4130 17
= 4129 4131
= 59 3205
imp 4133 89
all 4134
imp 4135 89
* 993 733
+ 3181 4137
= 59 4138
imp 4139 89
all 4140
imp 4141 89
imp 903 4142
imp 4136 4143
imp 4132 4144
imp 898 4145
imp 4127 4146
imp 4125 4147
all 4148
all 4149
all 4150
* 3181 4137
= 4152 0
+ 3182 5
+ 4137 122
+ 4155 17
= 4154 4156
* 1483 925
* 1484 925
+ 4158 4159
= 59 4160
imp 4161 89
all 4162
imp 4163 89
imp 903 4164
imp 924 4165
imp 4157 4166
imp 898 4167
imp 914 4168
imp 4153 4169
all 4170
all 4171
all 4172
all 4173
* 4158 441
= 4175 0
+ 4158 137
+ 4177 5
= 4178 918
* 1519 944
+ 4180 733
= 59 4181
imp 4182 89
all 4183
imp 4184 89
imp 903 4185
imp 924 4186
imp 4179 4187
imp 898 4188
imp 914 4189
imp 4176 4190
all 4191
all 4192
all 4193
all 4194
all 4195
spec 942 947 1174
spec 4196 951 4197
spec 4174 948 4198
spec 4151 952 4199
spec 4123 137 4200
spec 4110 122 4201
spec 4098 1 4202
mp 3072 4203 3625
mp 3074 4204 3434
mp 914 4205 1174
mp 955 4206 1174
= 1 2983
subst 4208 2979 2985 3059 3056
subst 2987 2985 2979 4209 3038
subst 437 2981 2979 4210 1174
mp 4091 4207 4211
mp 924 4212 1174
subst 437 3763 3762 4087 4213
intro 4214
intro 4215
intro 4216
intro 4217
intro 4218
intro 4219
gen 4220
gen 4221
gen 4222
gen 4223
gen 4224
gen 4225
gen 4226
gen 4227
gen 4228
mp 982 4084 4229
intro 4230
= 733 0
imp 4232 89
= 441 0
+ 915 122
= 59 4235
imp 4236 89
all 4237
imp 4238 89
+ 925 441
+ 4240 17
= 59 4241
imp 4242 89
all 4243
imp 4244 89
imp 1677 89
all 4246
imp 4247 89
+ 944 5
= 70 4249
imp 4250 89
all 4251
imp 4252 89
imp 437 4253
imp 4248 4254
spec 896 1 1174
spec 895 733 4256
spec 4255 441 4257
= 59 4240
imp 4259 89
all 4260
imp 4261 89
imp 4253 4248
imp 437 4263
spec 423 1 1174
spec 422 733 4265
spec 4264 137 4266
imp 384 89
imp 515 4268
imp 515 89
imp 737 4270
imp 4271 89
imp 3093 4272
imp 3079 4273
imp 1384 904
imp 4275 89
imp 3126 4276
imp 3111 4277
all 4278
spec 910 137 1174
spec 4279 122 4280
spec 4274 1 4281
mp 914 4282 1174
mp 924 4283 1174
mp 515 1174 1174
intro 4285
intro 4286
mp 4269 4284 4287
intro 4288
dne 4289
mp 515 4267 4290
+ 944 733
+ 4292 5
= 70 4293
imp 4294 89
all 4295
imp 4296 89
= 70 4292
imp 4298 89
all 4299
imp 4300 89
imp 4297 4301
imp 437 4302
spec 422 915 4265
spec 4303 5 4304
= 544 0
+ 137 122
= 59 4307
imp 4308 89
all 4309
imp 4310 89
imp 380 89
imp 384 4312
imp 4313 89
imp 4311 4314
imp 4306 4315
= 475 0
+ 441 17
= 59 4318
imp 4319 89
all 4320
imp 4321 89
imp 515 904
imp 4323 89
imp 4322 4324
imp 4317 4325
all 4326
spec 910 17 1174
spec 4327 5 4328
spec 4316 1 4329
mp 898 4330 1174
mp 903 4331 1174
mp 262 1174 1174
intro 4333
intro 4334
mp 905 4332 4335
intro 4336
dne 4337
mp 262 4305 4338
mp 4245 4339 1174
mp 4262 4291 4340
mp 1384 4258 4341
mp 737 4342 1174
intro 4343
= 1 4241
refl 916
law 4346
subst 4345 916 918 1174 4347
subst 437 918 916 4348 1174
mp 4245 4344 4349
intro 4350
= 59 915
imp 4352 89
all 4353
imp 4354 89
= 70 4240
imp 4356 89
all 4357
imp 4358 89
+ 4240 5
= 70 4360
imp 4361 89
all 4362
imp 4363 89
imp 437 4364
imp 4359 4365
spec 895 917 4256
spec 4366 17 4367
imp 2607 89
all 4369
imp 4370 89
= 70 3020
imp 4372 89
all 4373
imp 4374 89
imp 437 4375
imp 4371 4376
spec 895 441 4256
spec 4377 122 4378
mp 737 4379 1174
mp 4269 4284 1308
intro 4381
dne 4382
mp 384 4380 4383
mp 4355 4368 4384
mp 380 1174 1174
intro 4386
intro 4387
mp 905 4332 4388
intro 4389
dne 4390
mp 380 4385 4391
mp 4239 4351 4392
intro 4393
= 1 733
refl 441
law 4396
subst 4395 441 0 1174 4397
spec 102 1 1174
subst 437 0 441 4398 4399
mp 737 4394 4400
intro 4401
= 1599 0
= 925 0
imp 4404 89
imp 4405 201
imp 4403 4406
spec 891 733 1174
spec 4407 441 4408
mp 913 4409 1174
mp 4233 4410 1174
mp 4234 4402 4411
mp 930 1174 4412
intro 4413
mp 1384 4258 1174
imp 4375 4371
imp 437 4416
spec 422 441 4265
spec 4417 122 4418
mp 384 4419 4383
imp 4364 4359
imp 437 4421
spec 422 917 4265
spec 4422 17 4423
mp 380 4424 4391
mp 4239 4425 1174
mp 4355 4420 4426
mp 737 4415 4427
intro 4428
subst 437 916 918 1174 1174
mp 4239 4429 4430
intro 4431
imp 437 4297
imp 4301 4433
spec 895 915 4256
spec 4434 5 4435
spec 4255 137 4257
mp 1384 4437 1174
mp 515 4438 4290
mp 4262 4436 4439
mp 262 4440 4338
mp 4245 4432 4441
intro 4442
= 1 925
refl 733
law 4445
subst 4444 733 0 1174 4446
subst 437 0 733 4447 4399
mp 1384 4443 4448
mp 930 1174 4449
intro 4450
mp 4233 4414 4451
intro 4452
dne 4453
intro 4454
intro 4455
intro 4456
intro 4457
intro 4458
intro 4459
gen 4460
gen 4461
gen 4462
gen 4463
gen 4464
gen 4465
gen 4466
mp 943 4231 4467
intro 4468
= 899 1
+ 17 0
add0 17
law 4472
= 899 123
refl 18
law 4475
subst 4474 5 0 1174 4476
subst 4470 4471 17 4473 4477
subst 437 18 17 4478 1174
mp 380 1174 4479
refl 5
law 4481
subst 347 5 0 1174 4482
subst 437 0 5 4483 4399
mp 262 4480 4484
intro 4485
intro 4486
= 241 0
imp 655 89
imp 4489 201
imp 4488 4490
spec 891 17 1174
spec 4491 5 4492
mp 898 4493 1174
mp 719 4494 1174
mp 346 4487 4495
mp 906 1174 4496
intro 4497
refl 17
law 4499
subst 323 17 0 1174 4500
subst 437 0 17 4501 4399
mp 380 1174 4502
+ 0 5
spec 3 5 1174
= 899 42
subst 4506 17 0 1174 4476
subst 4470 4504 5 4505 4507
subst 437 18 5 4508 1174
mp 262 4503 4509
intro 4510
mp 906 1174 4511
intro 4512
mp 719 4498 4513
intro 4514
dne 4515
intro 4516
intro 4517
gen 4518
gen 4519
gen 4520
mp 911 4469 4521
intro 4522
= 477 899
imp 4524 89
all 4525
imp 4526 89
= 477 17
imp 4528 89
all 4529
= 444 4307
imp 4531 89
all 4532
imp 4533 89
= 4024 899
spec 4532 8 1174
* 441 18
= 4537 1
+ 952 442
= 4539 1
= 443 138
refl 487
law 4542
subst 4541 477 17 1174 4543
+ 1 442
= 4539 4545
refl 4025
law 4547
subst 4546 475 122 1174 4548
subst 4540 487 899 4544 4549
* 441 25
+ 952 444
= 4551 4552
* 733 8
+ 1621 1539
= 4554 4555
all 4556
spec 74 137 1174
spec 4557 5 4558
spec 4553 1 4559
subst 4538 4025 899 4550 4560
mp 4535 4536 4561
intro 4562
mp 4534 1174 4563
intro 4564
gen 4565
mp 4530 1174 4566
intro 4567
dne 4568
mp 4527 1174 4569
intro 4570
gen 4571
mp 244 1174 4572
intro 4573
dne 4574
intro 4575
intro 4576
gen 4577
gen 4578
gen 4579
mp 897 4523 4580
intro 4581
= 0 59
= 0 1
imp 4584 89
imp 277 4585
spec 199 0 1174
spec 4586 59 4587
= 273 158
imp 4589 89
all 4590
imp 4591 89
imp 277 4592
imp 328 4593
spec 886 5 1174
spec 4594 1 4595
= 0 5
imp 4597 89
= 2 17
imp 4599 89
all 4600
imp 4601 89
imp 4585 277
imp 112 4603
spec 220 0 1174
spec 4604 5 4605
spec 112 5 1174
mp 4602 4606 4607
refl 0
law 4609
subst 201 0 5 1174 4610
mp 346 1174 4611
intro 4612
mp 4598 4608 4613
mp 352 4596 4614
spec 4604 1 4605
spec 112 1 1174
mp 112 4616 4617
subst 201 0 1 1174 4610
mp 201 1174 4619
intro 4620
mp 4585 4618 4621
mp 277 4615 4622
mp 883 4588 4623
= 1 69
refl 59
law 4626
subst 4625 59 0 1174 4627
mp 4583 4624 4628
intro 4629
dne 4630
mp 201 1174 4631
intro 4632
mp 201 1174 1174
intro 4634
mp 202 4633 4635
intro 4636
dne 4637
intro 4638
intro 4639
gen 4640
gen 4641
mp 892 4582 4642
intro 4643
* 51 51
+ 4645 1
= 4646 69
imp 4647 89
all 4648
imp 4649 89
= 273 4645
imp 4651 89
all 4652
imp 4653 89
= 4646 5
imp 4655 89
all 4656
imp 4657 89
imp 4658 277
imp 4654 4659
imp 118 277
imp 352 4661
all 4662
spec 135 51 1174
spec 4663 4645 4664
spec 4660 59 4665
= 51 4645
= 51 1
imp 4668 277
spec 120 51 1174
spec 4669 4645 4670
= 1 4645
spec 56 51 1174
refl 4645
law 4674
subst 4672 4645 51 4673 4675
mp 4667 4671 4676
mp 4654 4666 4677
= 4646 158
imp 4679 89
all 4680
imp 4681 89
imp 277 4682
imp 328 4683
* 51 17
+ 4685 1
= 4686 475
imp 4687 89
all 4688
imp 4689 89
imp 118 4690
imp 661 4691
all 4692
= 4686 158
imp 4694 89
all 4695
imp 4696 89
imp 118 4697
imp 328 4698
all 4699
all 4700
spec 167 51 1174
spec 4701 5 4702
spec 4693 51 4703
spec 4684 1 4704
mp 352 4705 1174
mp 277 4706 1174
mp 4650 4678 4707
intro 4708
intro 4709
gen 4710
gen 4711
mp 887 4644 4712
intro 4713
spec 867 1 1174
* 137 51
= 1117 4716
imp 4717 89
all 4718
imp 4719 89
= 137 0
imp 4721 89
* 952 1
= 4723 442
imp 4724 89
all 4725
imp 4726 89
imp 4727 437
imp 4722 4728
imp 4234 89
* 948 1
= 4731 1621
imp 4732 89
all 4733
imp 4734 89
imp 4735 437
imp 4730 4736
all 4737
spec 723 122 1174
spec 4738 1 4739
spec 4729 51 4740
= 0 122
spec 4586 122 4587
mp 661 4743 1174
= 1 137
refl 122
law 4746
subst 4745 122 0 1174 4747
mp 4742 4744 4748
intro 4749
mp 4489 4741 4750
= 4723 5
imp 4752 89
all 4753
imp 4754 89
* 122 51
= 1 4716
spec 53 122 1174
refl 4756
law 4759
subst 4757 4756 122 4758 4760
= 1117 441
imp 4762 89
all 4763
imp 4764 89
= 1117 733
imp 4766 89
all 4767
imp 4768 89
mp 2438 1174 1174
intro 4770
intro 4771
mp 2440 1174 4772
intro 4773
dne 4774
mp 2435 1174 1174
intro 4776
intro 4777
mp 2437 4775 4778
intro 4779
dne 4780
spec 2434 241 4781
imp 437 4727
imp 437 4735
all 4784
spec 717 122 1174
spec 4785 1 4786
spec 4783 17 4787
mp 380 4788 1174
subst 4755 544 441 1174 4789
mp 4769 4782 4790
spec 4783 5 4787
mp 262 4792 1174
subst 4755 158 137 1174 4793
mp 4765 4791 4794
subst 4755 122 4756 4761 4795
mp 4720 4751 4796
mp 784 4715 4797
intro 4798
intro 4799
gen 4800
intro 4801
intro 4802
intro 4803
intro 4804
gen 4805
gen 4806
gen 4807
gen 4808
gen 4809
mp 879 4714 4810
intro 4811
spec 865 1 1174
spec 864 51 4813
mp 784 4814 1174
spec 97 1 1174
mp 97 4815 4816
intro 4817
gen 4818
mp 868 4812 4819
intro 4820
= 8 122
imp 4822 89
all 4823
imp 4824 89
imp 4825 618
imp 131 4826
spec 224 5 1174
spec 4827 1 4828
imp 202 131
imp 414 4830
spec 855 5 1174
spec 4831 1 4832
mp 437 4833 1174
mp 202 4834 1174
mp 118 4829 4835
spec 855 1 1174
spec 854 5 4837
mp 262 4838 1174
mp 888 4839 1174
mp 214 4836 4840
mp 114 1174 4841
intro 4842
= 1 5
subst 114 0 5 4483 1174
intro 4845
= 48 17
imp 4847 89
all 4848
imp 4849 89
spec 861 5 1174
subst 380 1 0 1174 1174
mp 4850 4851 4852
mp 346 4846 4853
refl 1
law 4855
subst 4844 1 5 4854 4856
mp 114 1174 4857
intro 4858
mp 202 4843 4859
intro 4860
dne 4861
mp 114 1174 4862
intro 4863
subst 4844 1 0 1174 4856
subst 618 0 1 4865 1174
intro 4866
spec 861 1 1174
subst 262 5 0 1174 1174
mp 860 4868 4869
mp 201 4867 4870
mp 114 1174 4871
intro 4872
mp 888 4864 4873
intro 4874
dne 4875
intro 4876
intro 4877
gen 4878
gen 4879
mp 866 4821 4880
intro 4881
spec 49 1 1174
* 0 5
= 1 4884
refl 48
law 4886
subst 4885 48 5 1174 4887
subst 618 48 0 4883 4888
mp 346 1174 4889
intro 4890
gen 4891
mp 859 1174 4892
intro 4893
dne 4894
intro 4895
gen 4896
mp 862 4882 4897
intro 4898
+ 158 1
= 4900 17
imp 4901 89
all 4902
imp 4903 89
= 123 158
imp 4905 89
all 4906
imp 4907 89
= 138 156
imp 4909 89
all 4910
imp 4911 89
= 157 5
imp 4913 89
all 4914
imp 4915 89
= 138 5
imp 4917 89
all 4918
imp 4919 89
imp 4916 4920
imp 4912 4921
+ 441 1
= 4923 17
imp 4924 89
all 4925
imp 4926 89
= 4923 5
imp 4928 89
all 4929
imp 4930 89
imp 118 4931
imp 4927 4932
all 4933
spec 135 17 1174
spec 4934 70 4935
spec 4922 5 4936
= 138 475
imp 4938 89
all 4939
imp 4940 89
imp 277 4941
spec 851 17 1174
spec 4942 1 4943
mp 277 4944 4622
mp 4908 4937 4945
= 158 1
imp 4947 4916
spec 120 70 1174
spec 4948 5 4949
mp 434 4950 1174
mp 4904 4946 4951
intro 4952
* 17 0
mul0 17
law 4955
= 158 241
refl 70
law 4958
subst 4957 1 0 1174 4959
subst 4947 4954 0 4956 4960
= 1 158
subst 4962 70 5 1174 4959
subst 618 70 0 4961 4963
mp 346 1174 4964
intro 4965
mp 202 4953 4966
mp 127 1174 4967
intro 4968
gen 4969
mp 436 1174 4970
intro 4971
dne 4972
intro 4973
intro 4974
gen 4975
gen 4976
mp 856 4899 4977
intro 4978
* 17 51
+ 4980 1
= 4981 69
imp 4982 89
all 4983
imp 4984 89
= 25 4980
imp 4986 89
all 4987
imp 4988 89
= 123 4756
imp 4990 89
all 4991
imp 4992 89
+ 4756 1
= 4994 5
imp 4995 89
all 4996
imp 4997 89
imp 4998 131
imp 4993 4999
= 138 17
imp 5001 89
all 5002
imp 5003 89
imp 118 4920
imp 5004 5005
all 5006
* 5 51
spec 135 5 1174
spec 5007 5008 5009
spec 5000 59 5010
= 5 5008
imp 618 131
spec 120 5 1174
spec 5013 5008 5014
= 1 4980
spec 53 5 1174
refl 5008
law 5018
subst 5016 5008 5 5017 5019
mp 5012 5015 5020
mp 4989 5011 5021
= 25 17
imp 5023 89
all 5024
imp 5025 89
= 123 122
imp 5027 89
all 5028
imp 5029 89
= 4994 158
imp 5031 89
all 5032
imp 5033 89
imp 277 5034
imp 5030 5035
= 138 137
imp 5037 89
all 5038
imp 5039 89
= 157 475
imp 5041 89
all 5042
imp 5043 89
imp 118 5044
imp 5040 5045
all 5046
= 4923 122
imp 5048 89
all 5049
imp 5050 89
+ 952 1
= 5052 158
imp 5053 89
all 5054
imp 5055 89
imp 118 5056
imp 5051 5057
all 5058
all 5059
spec 167 5 1174
spec 5060 5 5061
spec 5047 51 5062
spec 5036 1 5063
spec 107 5 1174
mp 5026 5064 5065
mp 277 5066 1174
mp 4985 5022 5067
intro 5068
gen 5069
gen 5070
mp 852 4979 5071
intro 5072
spec 2580 1 1174
imp 838 380
imp 380 838
imp 5076 89
imp 5075 5077
imp 262 1000
all 5079
imp 1354 384
imp 384 1354
imp 5082 89
imp 5081 5083
imp 5084 89
imp 5080 5085
imp 262 1480
all 5087
= 59 948
imp 5089 89
all 5090
imp 5091 89
imp 5092 262
imp 262 5092
imp 5094 89
imp 5093 5095
imp 5096 89
imp 5088 5097
all 5098
spec 833 122 1174
spec 5099 17 5100
spec 5086 1 5101
imp 380 1008
all 5103
spec 2576 122 2577
mp 262 5105 1174
imp 515 797
all 5107
imp 1427 5080
spec 821 122 1174
spec 5109 5 5110
mp 5108 5111 1174
mp 5104 5106 5112
mp 2546 5102 5113
mp 5075 1174 1174
intro 5115
intro 5116
mp 5078 5114 5117
intro 5118
dne 5119
mp 838 5120 1174
mp 380 5074 5121
mp 262 5122 1174
intro 5123
intro 5124
gen 5125
intro 5126
intro 5127
gen 5128
gen 5129
gen 5130
mp 845 5073 5131
intro 5132
imp 761 262
imp 262 761
imp 5135 89
imp 5134 5136
imp 2450 380
imp 380 2450
imp 5139 89
imp 5138 5140
imp 5141 89
imp 2546 5142
= 59 156
imp 5144 89
all 5145
imp 5146 89
imp 5147 384
imp 384 5147
imp 5149 89
imp 5148 5150
imp 5151 89
imp 799 5152
all 5153
spec 811 5 1174
spec 5154 17 5155
spec 5143 1 5156
mp 825 5157 1174
mp 5134 1174 1174
intro 5159
intro 5160
mp 5137 5158 5161
intro 5162
dne 5163
subst 437 69 1093 1222 1174
mp 761 5164 5165
intro 5166
mp 826 1174 5167
= 1 544
refl 69
law 5170
subst 5169 69 1093 1222 5171
spec 2935 17 2936
mp 262 5173 1174
subst 437 1093 69 5172 5174
intro 5175
mp 827 5168 5176
intro 5177
intro 5178
gen 5179
gen 5180
gen 5181
mp 834 5133 5182
intro 5183
mp 380 5074 1174
mp 262 5185 1174
intro 5186
intro 5187
gen 5188
intro 5189
gen 5190
gen 5191
mp 822 5184 5192
intro 5193
= 444 5
imp 5195 89
all 5196
imp 5197 89
imp 5198 437
imp 1291 5199
spec 708 1 1174
spec 707 122 5201
spec 5200 17 5202
mp 384 5203 1174
mp 502 5204 1174
mp 380 5074 5205
mp 262 5206 1174
intro 5207
intro 5208
gen 5209
intro 5210
intro 5211
gen 5212
gen 5213
gen 5214
mp 819 5194 5215
intro 5216
spec 53 17 1174
= 59 158
imp 5219 89
all 5220
imp 5221 89
imp 380 784
imp 262 5223
all 5224
imp 5225 89
imp 780 5226
imp 5227 89
imp 5228 89
imp 97 5229
imp 5230 89
= 55 122
imp 5232 89
all 5233
imp 5234 89
imp 384 784
imp 380 5236
all 5237
imp 5238 89
imp 5235 5239
imp 5240 89
imp 5241 89
imp 780 5242
imp 5243 89
= 59 4716
imp 5245 89
all 5246
imp 5247 89
imp 838 5248
imp 5147 5249
imp 5244 5250
= 55 137
imp 5252 89
all 5253
imp 5254 89
imp 515 784
imp 384 5256
all 5257
imp 5258 89
imp 5255 5259
imp 5260 89
imp 5261 89
imp 5235 5262
imp 5263 89
= 59 4980
imp 5265 89
all 5266
imp 5267 89
imp 756 5268
imp 761 5269
imp 5264 5270
all 5271
imp 737 384
imp 515 5273
all 5274
imp 5275 89
imp 728 5276
imp 5277 89
imp 5278 89
imp 732 5279
imp 5280 89
imp 751 761
imp 756 5282
imp 5281 5283
all 5284
all 5285
spec 768 1 1174
spec 767 5 5287
spec 5286 51 5288
spec 5272 17 5289
spec 5251 1 5290
spec 795 1 1174
spec 794 5 5292
mp 799 5293 1174
mp 5231 5291 5294
= 2901 70
spec 5220 17 1174
spec 1220 1 1221
subst 4962 70 2901 5298 4959
mp 5296 5297 5299
intro 5300
mp 5222 5295 5301
mp 803 5302 1174
subst 437 4980 17 5218 5303
intro 5304
mp 804 1174 5305
spec 4041 5 4042
mp 380 5307 1174
intro 5308
mp 805 5306 5309
intro 5310
intro 5311
gen 5312
gen 5313
gen 5314
mp 812 5217 5315
intro 5316
spec 97 5 1174
mp 780 1174 5318
mp 97 1174 4816
spec 771 1 1174
spec 770 51 5321
mp 773 5322 5186
intro 5323
intro 5324
gen 5325
mp 787 5320 5326
intro 5327
mp 790 5319 5328
intro 5329
intro 5330
gen 5331
gen 5332
mp 796 5317 5333
intro 5334
spec 92 5 1174
subst 414 5 1 1174 5336
intro 5337
gen 5338
gen 5339
mp 772 5335 5340
intro 5341
* 137 925
= 59 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 1165
all 5348
imp 5349 89
imp 1156 5350
imp 5351 89
imp 5352 89
imp 2446 5353
imp 5354 89
imp 5355 89
all 5356
* 441 944
= 59 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 385
all 5363
imp 5364 89
imp 262 5365
imp 5366 89
imp 5367 89
imp 5347 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
spec 703 1095 1174
spec 5373 1100 5374
= 70 2148
imp 5376 89
all 5377
imp 5378 89
= 241 1123
imp 5380 89
all 5381
imp 5382 89
= 241 2442
imp 5384 89
all 5385
imp 5386 89
mp 5352 1174 1174
intro 5388
intro 5389
mp 5354 1174 5390
intro 5391
dne 5392
mp 5349 1174 1174
intro 5394
intro 5395
mp 5351 5393 5396
intro 5397
dne 5398
spec 5348 17 5399
= 747 747
spec 5385 441 1174
refl 747
law 5403
mp 5401 5402 5404
intro 5405
mp 5387 5400 5406
= 752 752
spec 5381 137 1174
refl 752
law 5410
mp 5408 5409 5411
intro 5412
mp 5383 5407 5413
* 137 441
= 241 5415
imp 5416 89
all 5417
imp 5418 89
= 70 5415
imp 5420 89
all 5421
imp 5422 89
= 477 5
imp 5424 89
all 5425
imp 5426 89
imp 414 5427
imp 502 5428
= 444 17
imp 5430 89
all 5431
imp 5432 89
imp 437 5198
imp 5433 5434
all 5435
spec 708 17 1174
spec 5436 5 5437
spec 5429 2148 5438
= 241 1134
imp 5440 89
all 5441
imp 5442 89
= 241 5343
imp 5444 89
all 5445
imp 5446 89
imp 5362 2242
all 5448
imp 5449 89
imp 2236 5450
= 70 5343
imp 5452 89
all 5453
imp 5454 89
imp 5451 89
imp 5456 89
imp 5455 5457
mp 5456 1174 1174
intro 5459
intro 5460
mp 5458 1174 5461
intro 5462
dne 5463
mp 5449 1174 1174
intro 5465
intro 5466
mp 5451 5464 5467
intro 5468
dne 5469
spec 5448 17 5470
mp 5447 5471 1174
mp 5443 5472 1174
mp 245 5439 5473
= 59 3270
imp 5475 89
all 5476
imp 5477 89
spec 4783 137 4787
mp 1476 1174 1174
intro 5480
intro 5481
mp 1478 1174 5482
intro 5483
dne 5484
mp 1473 1174 1174
intro 5486
intro 5487
mp 1475 5485 5488
intro 5489
dne 5490
spec 1472 1 5491
= 1117 5343
imp 5493 89
all 5494
imp 5495 89
spec 4729 733 4740
mp 4489 5497 1174
= 1 475
refl 241
law 5500
subst 5499 241 5 1174 5501
mp 5455 1174 1174
intro 5503
intro 5504
mp 5458 1174 5505
intro 5506
dne 5507
subst 5362 5 241 5502 5508
mp 5496 5498 5509
mp 1384 5492 5510
= 1117 1134
imp 5512 89
all 5513
imp 5514 89
spec 4729 441 4740
mp 4489 5516 1174
mp 2236 1174 1174
intro 5518
intro 5519
mp 5451 5464 5520
intro 5521
dne 5522
subst 2241 5 241 5502 5523
mp 5515 5517 5524
mp 737 5511 5525
mp 515 5479 5526
subst 5478 241 5 1174 5527
mp 5423 5474 5528
mp 5419 1174 5529
intro 5530
gen 5531
mp 413 5414 5532
intro 5533
dne 5534
mp 5379 1174 5535
intro 5536
gen 5537
mp 5357 5375 5538
intro 5539
dne 5540
mp 761 1174 5541
intro 5542
= 1 757
= 1219 0
spec 49 17 1174
subst 5545 0 5 4483 5546
refl 1093
law 5548
subst 5544 1093 0 5547 5549
subst 437 0 1093 5550 4399
mp 761 1174 5551
intro 5552
mp 888 5543 5553
intro 5554
dne 5555
intro 5556
intro 5557
intro 5558
gen 5559
gen 5560
gen 5561
gen 5562
gen 5563
mp 769 5342 5564
intro 5565
spec 243 1 1174
= 137 203
imp 5568 89
all 5569
spec 208 122 1174
mp 4489 5571 1174
= 158 17
* 158 203
= 5574 230
* 156 203
* 122 203
= 5576 5577
= 156 122
imp 5578 5579
* 2142 203
= 5581 231
= 2142 5
imp 5582 5583
all 5584
spec 239 158 1174
spec 5585 17 5586
spec 5580 1 5587
= 1267 241
* 156 441
= 5590 1
* 602 5
* 1350 17
= 5593 1
subst 5594 156 752 2176 1174
* 5 2148
= 1 5593
* 2148 5
* 5415 17
= 5599 1
* 122 1095
* 137 747
= 5602 1
* 1100 137
spec 1257 137 1258
* 158 137
= 5590 2160
refl 5606
law 5608
subst 5607 158 1100 1240 5609
= 1 5590
spec 1269 137 1275
subst 5611 5606 5601 5612 5609
subst 5603 5606 5604 5610 5613
subst 5603 5604 5596 5605 5614
* 122 475
* 137 952
= 5617 477
spec 2174 5 2175
refl 5616
law 5620
subst 5618 475 1095 5619 5621
* 5415 1
* 137 444
= 5623 5624
spec 1273 137 1274
spec 5625 5 5626
subst 5600 5616 5601 5622 5627
subst 5600 5601 5596 5615 5628
= 5593 2901
refl 5592
law 5631
subst 5630 602 2148 2184 5632
subst 5594 5598 5596 5629 5633
subst 5597 5592 5596 5634 5632
subst 5591 5604 5596 5605 5610
subst 5591 5596 5592 5635 5636
subst 5591 5592 752 5595 5637
subst 5589 137 203 1174 5638
mp 5575 5588 5639
mp 5573 1174 5640
intro 5641
gen 5642
mp 5570 5572 5643
intro 5644
dne 5645
mp 434 5567 5646
intro 5647
mp 245 1174 5648
intro 5649
gen 5650
mp 713 1174 5651
intro 5652
dne 5653
intro 5654
intro 5655
gen 5656
gen 5657
gen 5658
mp 724 5566 5659
intro 5660
= 2166 156
imp 5662 89
all 5663
imp 5664 89
spec 5663 1 1174
= 5592 1
* 137 158
= 5668 477
refl 1227
law 5670
subst 5669 70 5 1174 5671
* 1 757
= 1 5668
= 5668 1
* 122 2901
* 137 1100
= 5677 1
* 1 544
* 5 602
= 5680 59
refl 5679
law 5682
subst 5681 544 757 1250 5683
* 1219 17
* 1095 1
* 5 477
= 5686 5687
spec 86 1 1174
spec 85 122 5689
spec 5688 17 5690
* 241 17
* 475 122
= 5693 1219
spec 1238 1 1239
refl 5692
law 5696
subst 5694 241 1219 5695 5697
= 1 5693
spec 1273 1 1274
spec 1230 17 5700
subst 5699 5692 5676 5701 5697
subst 5678 5692 5685 5698 5702
subst 5678 5685 5679 5691 5703
subst 5678 5679 5673 5684 5704
subst 5669 70 2901 5298 5671
subst 5675 5676 5673 5705 5706
subst 5674 1227 5673 5707 5671
= 5598 1
* 17 1219
= 5601 1
* 2901 122
* 1100 1
* 5 241
= 5713 5714
spec 85 17 5689
spec 5715 122 5716
* 70 122
= 5606 1217
refl 5718
law 5720
subst 5719 70 2901 5298 5721
= 1 5606
spec 1231 1 1232
spec 1210 122 5724
subst 5723 5718 5710 5725 5721
subst 5711 5718 5712 5722 5726
subst 5711 5712 5673 5717 5727
= 5616 241
refl 1206
law 5730
subst 5729 241 1219 5695 5731
spec 2156 1 2157
subst 5709 1206 5710 5732 5733
subst 5709 5710 5673 5728 5734
= 5592 64
refl 710
law 5737
subst 5736 544 757 1250 5738
subst 5667 1205 5673 5735 5739
subst 5667 5673 1227 5708 5740
subst 5667 1227 158 5672 5741
mp 711 5666 5742
intro 5743
mp 5665 1174 5744
intro 5745
gen 5746
mp 436 1174 5747
intro 5748
dne 5749
intro 5750
gen 5751
gen 5752
gen 5753
mp 718 5661 5754
intro 5755
imp 4530 89
= 444 122
imp 5758 89
all 5759
imp 5760 89
= 1229 17
spec 5759 59 1174
* 441 69
= 5764 1
* 952 5
= 5766 1
= 5766 64
refl 1117
law 5769
subst 5768 475 122 1174 5770
subst 5767 241 17 1174 5771
= 1 5766
* 441 70
= 4723 5774
spec 2206 5 2207
spec 5775 1 5776
subst 5773 1117 1229 5777 5770
subst 5765 1117 17 5772 5778
mp 5762 5763 5779
intro 5780
mp 5761 1174 5781
intro 5782
gen 5783
mp 244 1174 5784
intro 5785
dne 5786
mp 5757 1174 5787
intro 5788
gen 5789
mp 244 1174 5790
intro 5791
dne 5792
intro 5793
intro 5794
gen 5795
gen 5796
gen 5797
mp 709 5756 5798
intro 5799
imp 515 385
all 5801
imp 5802 89
imp 262 5803
imp 5804 89
imp 5805 89
imp 384 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5030 5811
= 25 137
imp 5813 89
all 5814
imp 5815 89
imp 5816 698
all 5817
spec 701 5 1174
spec 5818 5 5819
spec 5812 1 5820
mp 5026 5821 5065
gen 5822
gen 5823
mp 704 5800 5824
intro 5825
= 25 285
imp 5827 89
all 5828
imp 5829 89
imp 5830 698
all 5831
all 5832
imp 701 5833
all 5834
= 25 0
imp 5836 89
all 5837
imp 5838 89
imp 5839 698
all 5840
all 5841
ind 701
imp 380 263
all 5844
imp 5845 89
imp 92 5846
imp 5847 89
imp 5848 89
imp 262 5849
imp 5850 89
spec 696 1 1174
= 70 17
imp 5853 89
all 5854
imp 5855 89
imp 380 380
imp 262 5857
all 5858
imp 5859 89
imp 5856 5860
imp 5861 89
imp 5862 89
imp 437 5863
imp 5864 89
spec 257 5 1174
mp 5839 5866 1174
subst 347 5 0 5867 4482
spec 271 1 1174
subst 5865 0 5 5868 5869
mp 5851 5852 5870
intro 5871
intro 5872
gen 5873
gen 5874
mp 5842 5843 5875
imp 322 4844
= 329 17
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 307 5882
imp 5883 89
imp 328 5884
imp 5885 89
imp 5877 5886
imp 5887 89
imp 5888 89
all 5889
spec 372 1 1174
spec 371 5 5891
imp 685 89
all 5893
imp 5894 89
imp 532 89
all 5896
= 8 137
imp 5898 89
all 5899
imp 5900 89
= 25 441
imp 5902 89
all 5903
imp 5904 89
imp 5905 698
= 25 733
imp 5907 89
all 5908
imp 5909 89
imp 5910 698
all 5911
spec 5912 1 1174
spec 5906 17 5913
= 7 575
imp 5915 89
all 5916
imp 5917 89
spec 375 1 1174
spec 374 122 5919
= 123 575
imp 5921 89
all 5922
imp 5923 89
imp 4920 196
imp 665 5925
= 597 17
imp 5927 89
all 5928
imp 5929 89
= 597 5
imp 5931 89
all 5932
imp 5933 89
imp 118 5934
imp 5930 5935
all 5936
spec 135 203 1174
spec 5937 17 5938
spec 5926 285 5939
mp 5885 1174 1174
intro 5941
intro 5942
mp 5887 1174 5943
intro 5944
dne 5945
= 0 17
imp 5947 89
= 2 122
imp 5949 89
all 5950
imp 5951 89
spec 4604 17 4605
spec 112 17 1174
mp 5952 5953 5954
subst 201 0 17 1174 4610
mp 322 1174 5956
intro 5957
mp 5948 5955 5958
mp 328 5946 5959
mp 307 1174 1174
intro 5961
intro 5962
mp 5883 5960 5963
intro 5964
dne 5965
mp 307 5940 5966
mp 5924 5967 1174
mp 5918 5920 5968
mp 5901 5914 5969
imp 737 516
all 5971
imp 5972 89
imp 384 5973
imp 5974 89
imp 5975 89
imp 515 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
spec 5979 1 1174
= 17 122
imp 4721 5983
+ 444 122
= 5985 137
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 601 5990
imp 5991 89
imp 1458 5992
imp 5993 89
imp 5984 5994
imp 5995 89
imp 737 262
imp 384 5997
all 5998
imp 5999 89
imp 515 6000
imp 6001 89
imp 6002 89
imp 380 6003
imp 6004 89
imp 6005 5978
imp 5996 6006
= 5 137
imp 4234 6008
= 179 733
imp 6010 89
all 6011
imp 6012 89
+ 1539 17
= 6014 441
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
imp 1560 6021
imp 6022 89
imp 6009 6023
imp 6024 89
imp 1384 262
imp 380 6026
all 6027
imp 6028 89
imp 737 6029
imp 6030 89
imp 6031 89
imp 262 6032
imp 6033 89
imp 1384 5997
all 6035
imp 6036 89
imp 515 6037
imp 6038 89
imp 6039 89
imp 737 6040
imp 6041 89
imp 6034 6042
imp 6025 6043
all 6044
imp 4232 656
= 179 925
imp 6047 89
all 6048
imp 6049 89
+ 1599 17
= 6051 122
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 1620 6058
imp 6059 89
imp 6046 6060
imp 6061 89
imp 1470 262
imp 380 6063
all 6064
imp 6065 89
imp 1384 6066
imp 6067 89
imp 6068 89
imp 262 6069
imp 6070 89
imp 1470 394
all 6072
imp 6073 89
imp 380 6074
imp 6075 89
imp 6076 89
imp 1384 6077
imp 6078 89
imp 6071 6079
imp 6062 6080
all 6081
all 6082
spec 690 122 1174
spec 6083 17 6084
spec 6045 5 6085
spec 6007 1 6086
mp 677 6087 1174
mp 532 6088 1174
mp 685 5982 6089
intro 6090
mp 5981 1174 6091
intro 6092
gen 6093
mp 5897 5970 6094
intro 6095
dne 6096
mp 5895 1174 6097
intro 6098
gen 6099
mp 5890 5892 6100
intro 6101
dne 6102
mp 698 1174 6103
intro 6104
subst 5865 0 5 4483 5869
mp 5851 5852 6106
intro 6107
mp 698 1174 6108
intro 6109
mp 888 6105 6110
intro 6111
dne 6112
intro 6113
gen 6114
gen 6115
intro 6116
gen 6117
mp 5835 5876 6118
mp 702 5826 6119
intro 6120
imp 515 5997
all 6122
imp 6123 89
imp 515 6124
imp 6125 89
imp 6126 89
imp 384 6127
imp 6128 89
imp 6129 5978
imp 737 385
all 6131
imp 6132 89
imp 262 6133
imp 6134 89
imp 6135 89
imp 515 6136
imp 6137 89
imp 380 5997
all 6139
imp 6140 89
imp 515 6141
imp 6142 89
imp 6143 89
imp 262 6144
imp 6145 89
imp 6138 6146
all 6147
spec 405 17 1174
spec 6148 122 6149
spec 6130 1 6150
+ 137 444
= 453 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
+ 137 1621
+ 441 1539
= 6160 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6005 6129
imp 6168 6169
+ 441 951
+ 122 1599
= 6171 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 515 6026
all 6180
imp 6181 89
imp 737 6182
imp 6183 89
imp 6184 89
imp 384 6185
imp 6186 89
imp 6187 6034
imp 6179 6188
all 6189
+ 137 947
+ 122 3472
= 6191 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 384 6063
all 6200
imp 6201 89
imp 1384 6202
imp 6203 89
imp 6204 89
imp 380 6205
imp 6206 89
imp 6207 6071
imp 6199 6208
all 6209
all 6210
spec 537 122 1174
spec 6211 5 6212
spec 6190 17 6213
spec 6170 1 6214
imp 4721 323
+ 444 5
= 6217 137
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 611 6222
imp 6223 89
imp 1458 6224
imp 6225 89
imp 6216 6226
imp 6227 89
+ 17 1621
= 6229 6161
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6228 6236
imp 346 4745
= 357 441
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 356 6243
imp 6244 89
imp 352 6245
imp 6246 89
imp 6238 6247
imp 6248 89
+ 733 241
= 425 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6249 6257
all 6258
spec 653 17 1174
spec 6259 122 6260
spec 6237 5 6261
mp 677 6262 1174
mp 6159 6215 6263
mp 532 6264 1174
mp 524 6151 6265
intro 6266
intro 6267
gen 6268
gen 6269
gen 6270
gen 6271
mp 691 6121 6272
intro 6273
imp 322 201
= 4900 137
imp 6276 89
imp 543 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 328 6282
imp 6283 89
imp 6275 6284
imp 6285 89
imp 6286 89
all 6287
= 308 441
imp 6289 89
imp 307 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 352 6295
imp 6296 89
imp 562 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
spec 570 17 1174
spec 6302 5 6303
+ 441 477
= 476 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
spec 6310 1 1174
+ 5 70
+ 122 4954
= 6314 6315
spec 645 0 1174
= 425 1
+ 158 17
= 6319 1
* 122 0
+ 137 6321
= 1 6322
= 6322 1
+ 122 0
add0 122
law 6326
= 6322 138
refl 6315
law 6329
subst 6328 4954 0 4956 6330
subst 6324 6325 122 6327 6331
subst 6323 6315 122 6332 6330
= 5 122
imp 322 6334
= 179 122
imp 6336 89
all 6337
imp 6338 89
+ 241 17
= 6340 137
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6339 6345
imp 6346 89
imp 328 6347
imp 6348 89
imp 6335 6349
imp 6350 89
imp 655 346
= 157 441
imp 6353 89
imp 611 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 661 6359
imp 6360 89
imp 6352 6361
imp 6362 89
imp 655 4745
+ 477 5
= 6365 441
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 543 6370
imp 6371 89
imp 661 6372
imp 6373 89
imp 6364 6374
imp 6375 89
imp 6376 6276
imp 6363 6377
imp 4721 346
= 7 733
imp 6380 89
all 6381
imp 6382 89
= 5052 733
imp 6384 89
imp 6383 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 1458 6390
imp 6391 89
imp 6379 6392
imp 6393 89
= 1 441
imp 4721 6395
= 6217 733
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 611 6401
imp 6402 89
imp 1458 6403
imp 6404 89
imp 6396 6405
imp 6406 89
imp 6407 613
imp 6394 6408
all 6409
= 545 925
imp 6411 89
imp 543 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 328 6417
imp 6418 89
imp 539 6419
imp 6420 89
imp 322 4395
= 329 925
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 307 6427
imp 6428 89
imp 328 6429
imp 6430 89
imp 6422 6431
imp 6432 89
= 308 733
imp 6433 6434
imp 6421 6435
all 6436
all 6437
spec 641 122 1174
spec 6438 17 6439
spec 6410 1 6440
spec 6378 5 6441
mp 6286 6442 1174
mp 6351 6443 1174
subst 6320 122 6315 6333 6444
+ 2901 5
= 1 6319
= 6319 42
refl 357
law 6449
subst 6448 70 2901 5298 6450
subst 6447 357 6446 6451 6450
+ 5 2901
= 25 42
spec 15 5 1174
spec 6454 2901 6455
= 425 25
refl 6314
law 6458
subst 6457 70 2901 5298 6459
subst 6318 6453 6446 6456 6460
subst 6318 6446 357 6452 6461
subst 6318 357 6315 6445 6462
mp 6316 6317 6463
intro 6464
mp 647 6313 6465
intro 6466
mp 6312 1174 6467
intro 6468
gen 6469
mp 6288 6304 6470
intro 6471
dne 6472
intro 6473
gen 6474
gen 6475
gen 6476
mp 654 6274 6477
intro 6478
imp 655 322
+ 602 1
= 6481 441
imp 6482 89
imp 611 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 661 6488
imp 6489 89
imp 6480 6490
imp 6491 89
imp 6376 549
imp 6492 6493
imp 661 6494
imp 6407 616
imp 6394 6496
imp 1458 6497
all 6498
imp 6434 89
imp 307 6500
imp 6501 89
imp 6433 6502
imp 6421 6503
imp 328 6504
all 6505
all 6506
spec 635 122 1174
spec 6507 17 6508
spec 6499 5 6509
spec 6495 1 6510
mp 328 6511 5959
mp 556 6512 1174
mp 340 6513 1174
mp 309 1174 1174
intro 6515
intro 6516
mp 311 6514 6517
intro 6518
dne 6519
mp 309 1174 6520
intro 6521
+ 544 5
= 6523 1
mp 324 1174 1174
intro 6525
intro 6526
mp 339 1174 6527
intro 6528
dne 6529
mp 322 6530 1174
spec 3 1 1174
= 6523 13
= 544 1
spec 49 5 1174
= 544 2901
subst 6536 17 0 1174 5171
subst 6534 4884 0 6535 6537
refl 308
law 6539
subst 6533 69 0 6538 6540
subst 6524 2 1 6532 6541
subst 6524 1 122 6531 6542
mp 309 1174 6543
intro 6544
mp 719 6522 6545
intro 6546
dne 6547
intro 6548
intro 6549
gen 6550
gen 6551
gen 6552
gen 6553
mp 642 6479 6554
intro 6555
mp 553 1174 1174
intro 6557
intro 6558
mp 555 1174 6559
intro 6560
dne 6561
mp 328 6562 1174
= 6523 137
imp 6564 89
imp 665 6565
imp 6566 89
= 666 441
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 665 6572
imp 6573 89
imp 601 6569
imp 6575 89
+ 1350 1
= 6577 733
imp 6578 89
imp 6383 6579
imp 6580 89
= 122 1
imp 656 89
imp 6582 6583
= 179 441
imp 6585 89
all 6586
imp 6587 89
+ 602 5
= 6589 441
imp 6590 89
imp 6588 6591
imp 6592 89
= 597 733
imp 6594 89
all 6595
imp 6596 89
+ 1350 17
= 6598 733
imp 6599 89
imp 6597 6600
imp 6601 89
+ 442 1
= 6603 733
imp 6604 89
imp 6383 6605
imp 6606 89
= 137 5
imp 6608 619
imp 6609 89
imp 6607 6610
imp 6602 6611
= 576 925
imp 6613 89
all 6614
imp 6615 89
+ 912 122
= 6617 925
imp 6618 89
imp 6616 6619
imp 6620 89
= 7 925
imp 6622 89
all 6623
imp 6624 89
+ 1621 1
= 6626 925
imp 6627 89
imp 6625 6628
imp 6629 89
= 441 5
imp 6582 89
imp 6631 6632
imp 6633 89
imp 6630 6634
imp 6621 6635
all 6636
= 597 944
imp 6638 89
all 6639
imp 6640 89
+ 2654 17
= 6642 944
imp 6643 89
imp 6641 6644
imp 6645 89
= 7 944
imp 6647 89
all 6648
imp 6649 89
+ 951 1
= 6651 944
imp 6652 89
imp 6650 6653
imp 6654 89
= 733 5
imp 6656 619
imp 6657 89
imp 6655 6658
imp 6646 6659
all 6660
all 6661
= 597 961
imp 6663 89
all 6664
imp 6665 89
* 944 122
+ 6667 17
= 6668 961
imp 6669 89
imp 6666 6670
imp 6671 89
= 7 961
imp 6673 89
all 6674
imp 6675 89
+ 947 1
= 6677 961
imp 6678 89
imp 6676 6679
imp 6680 89
imp 6681 621
imp 6672 6682
all 6683
all 6684
all 6685
= 603 983
imp 6687 89
imp 601 6688
imp 6689 89
= 612 983
imp 6691 89
imp 611 6692
imp 6693 89
imp 6694 621
imp 6690 6695
all 6696
all 6697
all 6698
all 6699
spec 628 441 1174
spec 6700 137 6701
spec 6686 122 6702
spec 6662 5 6703
spec 6637 1 6704
spec 6612 17 6705
mp 6593 6706 1174
mp 6576 6707 1174
mp 656 1174 1174
intro 6709
intro 6710
mp 6584 6708 6711
intro 6712
dne 6713
subst 6581 5 17 6714 1174
intro 6715
mp 601 1174 1174
mp 6568 6717 1174
intro 6718
mp 6576 6716 6719
mp 607 1174 6720
intro 6721
gen 6722
mp 6570 1174 6723
intro 6724
dne 6725
intro 6726
mp 6571 1174 1174
intro 6728
intro 6729
mp 6573 1174 6730
intro 6731
dne 6732
mp 6571 6727 6733
intro 6734
mp 665 1174 1174
intro 6736
intro 6737
mp 6573 1174 6738
intro 6739
dne 6740
mp 665 6735 6741
intro 6742
imp 655 6008
imp 661 6574
imp 6745 89
imp 6744 6746
mp 6745 1174 1174
intro 6748
intro 6749
mp 6747 1174 6750
intro 6751
dne 6752
mp 661 6753 1174
mp 6574 6743 6754
intro 6755
mp 546 1174 1174
intro 6757
intro 6758
mp 548 1174 6759
intro 6760
dne 6761
mp 546 6756 6762
intro 6763
mp 543 1174 1174
intro 6765
intro 6766
mp 548 1174 6767
intro 6768
dne 6769
mp 543 6764 6770
intro 6771
mp 549 6772 1174
mp 6567 1174 6773
intro 6774
gen 6775
mp 551 6563 6776
intro 6777
dne 6778
intro 6779
intro 6780
intro 6781
gen 6782
gen 6783
gen 6784
gen 6785
mp 636 6556 6786
intro 6787
= 441 203
imp 6789 89
all 6790
spec 278 137 1174
= 273 285
imp 6793 89
all 6794
imp 6795 89
= 273 575
imp 6797 89
all 6798
imp 6799 89
= 576 5
imp 6801 89
all 6802
imp 6803 89
imp 6804 277
imp 6800 6805
spec 4663 178 4664
spec 6806 137 6807
imp 112 283
spec 185 0 1174
spec 6809 17 6810
mp 5952 6811 5954
mp 6796 6808 6812
intro 6717
intro 6814
mp 606 1174 6815
intro 6816
dne 6817
mp 601 6813 6818
mp 1458 6792 6819
= 137 17
imp 617 89
imp 6821 6822
imp 6823 89
= 576 6
imp 6825 89
all 6826
imp 6827 89
* 203 137
+ 6829 122
= 6830 733
imp 6831 89
imp 6828 6832
imp 6833 89
* 203 17
+ 6835 5
= 6836 733
imp 6837 89
imp 183 6838
imp 6839 89
= 123 441
imp 6841 89
all 6842
imp 6843 89
+ 733 1
= 6845 5
imp 6846 89
all 6847
imp 6848 89
= 8 733
imp 6850 89
all 6851
imp 6852 89
= 441 1
imp 6853 6854
imp 6849 6855
spec 224 137 1174
spec 6856 17 6857
= 597 178
imp 6859 89
all 6860
imp 6861 89
* 6 122
+ 6863 17
= 6864 925
+ 58 137
= 6866 925
imp 6867 5901
imp 6865 6868
imp 6862 6869
= 576 285
imp 6871 89
all 6872
imp 6873 89
* 178 5
+ 6875 122
= 6876 944
* 178 1
+ 6878 441
= 6879 944
imp 6880 214
imp 6877 6881
imp 6874 6882
all 6883
+ 577 1
= 6885 575
imp 6886 89
all 6887
imp 6888 89
* 285 5
+ 6890 137
= 6891 961
+ 290 17
= 6893 961
imp 6894 214
imp 6892 6895
imp 6889 6896
all 6897
all 6898
= 583 983
= 586 983
imp 6901 214
imp 6900 6902
imp 581 6903
all 6904
all 6905
all 6906
= 583 994
= 586 994
imp 6909 214
imp 6908 6910
imp 581 6911
all 6912
all 6913
all 6914
all 6915
spec 595 733 1174
spec 6916 1 6917
spec 6907 5 6918
spec 6899 122 6919
spec 6884 17 6920
spec 6870 137 6921
mp 183 6922 1174
mp 6837 6923 1174
mp 6831 6924 1174
mp 5051 6858 6925
= 6885 178
imp 6927 89
all 6928
imp 6929 89
* 6 441
+ 6931 137
= 6932 925
+ 58 17
= 6934 925
imp 6935 6853
imp 6933 6936
imp 6930 6937
s 733
+ 6939 1
= 6940 285
imp 6941 89
all 6942
imp 6943 89
+ 6875 441
= 6945 944
+ 6878 122
= 6947 944
imp 6948 214
imp 6946 6949
imp 6944 6950
all 6951
s 925
+ 6953 1
= 6954 575
imp 6955 89
all 6956
imp 6957 89
+ 6890 733
= 6959 961
imp 6960 6895
imp 6958 6961
all 6962
all 6963
spec 6907 122 6918
spec 6964 5 6965
spec 6952 137 6966
spec 6938 17 6967
mp 6828 6968 1174
mp 6831 6969 1174
mp 6837 6970 1174
mp 6844 6926 6971
mp 6821 1174 6972
+ 6829 5
= 6830 6974
= 3718 42
imp 6976 6821
= 3654 13
imp 6978 6631
all 6979
spec 46 122 1174
spec 6980 5 6981
spec 6977 6829 6982
= 6932 1
= 925 1
= 6864 6934
refl 137
law 6987
subst 6395 137 17 6972 6988
refl 6836
law 6990
subst 6986 17 137 6989 6991
= 1 6864
subst 6993 6836 733 1174 6991
subst 6985 6836 6974 6992 6994
subst 6984 733 6974 6995 1174
mp 6975 6983 6996
mp 617 6973 6997
intro 6998
intro 6999
mp 6837 1174 1174
intro 7001
intro 7002
mp 6839 1174 7003
intro 7004
dne 7005
mp 6837 7000 7006
intro 7007
mp 183 1174 1174
intro 7009
intro 7010
mp 6839 1174 7011
intro 7012
dne 7013
mp 183 7008 7014
intro 7015
+ 1219 17
= 7017 925
imp 7018 89
imp 5934 7019
imp 7020 89
subst 7021 441 203 1174 1174
mp 6840 7016 7022
intro 7023
mp 6831 1174 1174
intro 7025
intro 7026
mp 6833 1174 7027
intro 7028
dne 7029
mp 6831 7024 7030
intro 7031
mp 6828 1174 1174
intro 7033
intro 7034
mp 6833 1174 7035
intro 7036
dne 7037
mp 6828 7032 7038
intro 7039
= 6885 5
imp 7041 89
all 7042
imp 7043 89
+ 2160 137
= 7045 925
imp 7046 89
imp 7044 7047
imp 7048 89
subst 7049 441 203 1174 1174
mp 6834 7040 7050
mp 6824 1174 7051
intro 7052
gen 7053
mp 6791 6820 7054
intro 7055
dne 7056
intro 7057
intro 7058
gen 7059
gen 7060
gen 7061
gen 7062
gen 7063
gen 7064
mp 629 6788 7065
intro 7066
* 577 17
+ 7068 137
s 7069
+ 7070 1
= 7071 7069
imp 7072 89
all 7073
imp 7074 89
spec 191 583 1174
* 577 5
+ 7077 122
+ 7078 1
= 7079 7069
imp 7080 89
all 7081
imp 7082 89
= 7071 7078
imp 7084 89
all 7085
imp 7086 89
* 6939 122
+ 7088 441
s 7089
+ 7090 1
* 6939 17
+ 7092 137
= 7091 7093
imp 7094 89
all 7095
imp 7096 89
+ 7093 1
= 7098 5
imp 7099 89
all 7100
imp 7101 89
= 7091 5
imp 7103 89
all 7104
imp 7105 89
imp 7102 7106
imp 7097 7107
* 6953 137
+ 7109 733
s 7110
+ 7111 1
= 7112 17
imp 7113 89
all 7114
imp 7115 89
= 7112 5
imp 7117 89
all 7118
imp 7119 89
imp 118 7120
imp 7116 7121
all 7122
s 583
spec 135 7124 1174
spec 7123 586 7125
spec 7108 583 7126
+ 7068 577
+ 7128 1
= 7129 7078
imp 7130 89
all 7131
imp 7132 89
= 7071 7128
imp 7134 89
all 7135
imp 7136 89
+ 7088 6939
= 7091 7138
imp 7139 89
all 7140
imp 7141 89
+ 7138 1
= 7143 5
imp 7144 89
all 7145
imp 7146 89
imp 7147 7106
imp 7142 7148
+ 582 575
spec 7123 7150 7125
spec 7149 586 7151
+ 7068 575
+ 7153 1
= 7154 7128
imp 7155 89
all 7156
imp 7157 89
= 7071 7153
imp 7159 89
all 7160
imp 7161 89
+ 7088 577
= 7091 7163
imp 7164 89
all 7165
imp 7166 89
+ 7163 1
= 7168 5
imp 7169 89
all 7170
imp 7171 89
imp 7172 7106
imp 7167 7173
+ 582 285
spec 7123 7175 7125
spec 7174 7150 7176
= 7124 7175
= 7070 1
imp 7179 7106
spec 120 7124 1174
spec 7180 7175 7181
= 1 7153
addS 582 122
law 7184
refl 7175
law 7186
subst 7183 7175 7124 7185 7187
mp 7178 7182 7188
mp 7162 7177 7189
+ 7068 1
= 7191 7068
imp 7192 89
all 7193
imp 7194 89
+ 7088 1
= 7196 7088
imp 7197 89
all 7198
imp 7199 89
+ 7088 5
= 7168 7201
imp 7202 89
all 7203
imp 7204 89
imp 7044 7205
imp 7200 7206
+ 7109 1
= 7208 7109
imp 7209 89
all 7210
imp 7211 89
+ 7109 17
+ 7213 1
+ 7109 5
= 7214 7215
imp 7216 89
all 7217
imp 7218 89
imp 118 7219
imp 7212 7220
all 7221
s 944
* 7223 441
+ 7224 1
= 7225 122
imp 7226 89
all 7227
imp 7228 89
+ 7224 17
+ 7230 1
= 7231 145
imp 7232 89
all 7233
imp 7234 89
imp 118 7235
imp 7229 7236
all 7237
all 7238
spec 154 582 1174
spec 7239 582 7240
spec 7222 285 7241
spec 7207 575 7242
spec 107 582 1174
mp 7195 7243 7244
mp 581 7245 1174
mp 7158 7190 7246
mp 7137 7152 7247
+ 7077 1
= 7249 7078
imp 7250 89
all 7251
imp 7252 89
= 7129 7077
imp 7254 89
all 7255
imp 7256 89
= 7143 7092
imp 7258 89
all 7259
imp 7260 89
+ 7092 1
= 7262 5
imp 7263 89
all 7264
imp 7265 89
imp 7266 7147
imp 7261 7267
+ 7109 6953
+ 7269 1
= 7270 17
imp 7271 89
all 7272
imp 7273 89
= 7270 5
imp 7275 89
all 7276
imp 7277 89
imp 118 7278
imp 7274 7279
all 7280
spec 135 7150 1174
spec 7281 585 7282
spec 7268 586 7283
* 577 178
+ 7285 1
= 7286 7077
imp 7287 89
all 7288
imp 7289 89
= 7129 7285
imp 7291 89
all 7292
imp 7293 89
* 6939 285
= 7143 7295
imp 7296 89
all 7297
imp 7298 89
+ 7295 1
= 7300 5
imp 7301 89
all 7302
imp 7303 89
imp 7304 7147
imp 7299 7305
* 575 6
spec 7281 7307 7282
spec 7306 585 7308
= 7150 7307
= 7128 1
imp 7311 7147
spec 120 7150 1174
spec 7312 7307 7313
= 1 7285
mulS 575 5
law 7316
refl 7307
law 7318
subst 7315 7307 7150 7317 7319
mp 7310 7314 7320
mp 7294 7309 7321
= 6885 577
imp 7323 89
all 7324
imp 7325 89
= 6940 6939
imp 7327 89
all 7328
imp 7329 89
* 6939 5
= 7300 7331
imp 7332 89
all 7333
imp 7334 89
imp 5934 7335
imp 7330 7336
= 6954 6953
imp 7338 89
all 7339
imp 7340 89
* 6953 17
+ 7342 1
* 6953 5
= 7343 7344
imp 7345 89
all 7346
imp 7347 89
imp 118 7348
imp 7341 7349
all 7350
+ 7223 1
= 7352 122
imp 7353 89
all 7354
imp 7355 89
* 7223 17
+ 7357 1
= 7358 158
imp 7359 89
all 7360
imp 7361 89
imp 118 7362
imp 7356 7363
all 7364
all 7365
spec 167 575 1174
spec 7366 575 7367
spec 7351 6 7368
spec 7337 1 7369
spec 107 575 1174
mp 7326 7370 7371
mp 196 7372 1174
mp 7290 7322 7373
mp 7257 7284 7374
= 586 586
spec 7251 17 1174
refl 586
law 7378
mp 7376 7377 7379
intro 7380
mp 7253 7375 7381
mp 7133 7248 7382
mp 7087 7127 7383
= 586 583
= 7078 1
imp 7386 7102
spec 120 586 1174
spec 7387 583 7388
= 1 7069
refl 583
law 7391
subst 7390 583 441 1174 7392
subst 7386 441 583 7393 1174
mp 7385 7389 7394
mp 7083 7384 7395
mp 7075 7076 7396
intro 7397
imp 214 89
spec 573 1 1174
spec 572 5 7400
mp 7399 7401 1174
mp 196 7398 7402
intro 7403
dne 7404
intro 7405
intro 7406
intro 7407
gen 7408
gen 7409
gen 7410
gen 7411
gen 7412
gen 7413
mp 596 7067 7414
intro 7415
imp 4844 89
spec 220 1 1174
spec 219 5 7418
imp 131 89
imp 7420 4825
spec 216 5 1174
spec 7421 1 7422
mp 210 7423 1174
mp 214 7419 7424
spec 5013 1 5014
subst 4844 1 5 1174 4856
mp 114 7426 7427
mp 118 1174 7428
intro 7429
mp 7417 7425 7430
intro 7431
gen 7432
gen 7433
mp 574 7416 7434
intro 7435
= 308 137
imp 7437 89
imp 307 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 277 7446
spec 320 5 1174
spec 7447 1 7448
mp 277 7449 4622
imp 6288 89
imp 655 201
imp 616 89
all 7453
imp 7454 89
imp 661 7455
imp 7456 89
imp 7452 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
spec 7460 5 1174
imp 549 6492
imp 616 6394
all 7465
imp 6502 6421
all 7467
all 7468
spec 560 122 1174
spec 7469 17 7470
spec 7466 5 7471
spec 7464 1 7472
mp 312 7473 1174
mp 556 7463 7474
intro 7475
mp 7462 1174 7476
intro 7477
gen 7478
mp 314 1174 7479
intro 7480
dne 7481
mp 7451 1174 7482
intro 7483
gen 7484
mp 317 7450 7485
intro 7486
dne 7487
mp 569 1174 7488
intro 7489
= 0 0
imp 201 7491
* 5 0
+ 7493 1
= 7494 17
imp 7495 89
imp 356 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 277 7501
imp 7502 89
imp 7492 7503
imp 7504 89
spec 567 0 1174
intro 4610
mp 7492 1174 7507
spec 4586 1 4587
mp 277 7509 1174
mp 4584 7510 4865
intro 7511
dne 7512
intro 7513
mp 7502 7508 7514
intro 7515
mp 7505 7506 7516
intro 7517
mp 569 1174 7518
intro 7519
mp 202 7490 7520
intro 7521
dne 7522
gen 7523
gen 7524
mp 571 7436 7525
intro 7526
spec 4586 17 4587
= 273 178
imp 7529 89
all 7530
imp 7531 89
imp 196 277
imp 7532 7533
spec 4663 203 4664
spec 7534 17 7535
spec 6809 1 6810
mp 112 7537 4617
mp 283 7536 7538
mp 311 1174 5963
intro 7540
dne 7541
mp 307 7539 7542
mp 328 7528 7543
mp 5947 7544 4501
intro 7545
dne 7546
intro 7547
mp 539 1174 7548
spec 550 1 1174
mp 312 7550 1174
intro 7551
intro 7552
mp 553 7549 7553
intro 7554
intro 7555
gen 7556
gen 7557
gen 7558
gen 7559
mp 561 7527 7560
intro 7561
+ 122 69
+ 0 70
= 7563 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
spec 439 1 1174
spec 438 5 7572
+ 137 69
= 7574 7564
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
+ 137 70
= 7563 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
+ 137 158
+ 441 241
= 7590 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
+ 441 158
+ 17 241
= 7599 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
= 7590 7600
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7607 7614
imp 7598 7615
+ 441 475
= 7617 487
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
= 7617 478
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 485 7631
imp 7624 7632
all 7633
spec 473 1 1174
spec 472 5 7635
spec 7634 17 7636
spec 7616 0 7637
+ 122 70
= 7574 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
= 425 7591
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7607 7653
spec 497 1 1174
spec 496 17 7655
spec 7654 5 7656
+ 441 1621
+ 17 1539
= 7658 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 7607
imp 1291 7667
= 241 733
imp 7669 89
all 7670
imp 7671 89
+ 122 951
+ 17 1599
= 7673 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 485
imp 7672 7682
all 7683
spec 507 1 1174
spec 506 122 7685
spec 7684 17 7686
spec 7668 5 7687
mp 521 1174 1174
intro 7689
intro 7690
mp 523 1174 7691
intro 7692
dne 7693
mp 520 7694 1308
intro 7695
dne 7696
mp 384 7688 7697
mp 452 7698 1174
mp 7646 7657 7699
mp 7589 7638 7700
spec 510 1 1174
spec 509 17 7702
mp 523 1174 4388
intro 7704
dne 7705
mp 380 7703 7706
mp 7581 7701 7707
mp 7571 7573 7708
mp 262 1174 7709
mp 384 1174 7697
imp 515 1315
all 7712
imp 7713 89
imp 1291 7714
imp 7715 89
imp 7716 89
imp 1080 7717
mp 7716 1174 1174
intro 7719
intro 7720
mp 7718 1174 7721
intro 7722
dne 7723
mp 7713 1174 1174
intro 7725
intro 7726
mp 7715 7724 7727
intro 7728
dne 7729
spec 7712 1 7730
+ 441 69
= 7732 7564
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
spec 438 122 7572
= 7732 7582
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
+ 733 158
= 7748 7591
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
= 7748 7600
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7607 7762
imp 7755 7763
+ 925 475
= 7765 487
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
= 7765 478
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 485 7779
imp 7772 7780
all 7781
spec 472 122 7635
spec 7782 17 7783
spec 7764 0 7784
+ 441 70
= 7574 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
spec 7654 122 7656
= 70 733
imp 7795 89
all 7796
imp 7797 89
= 6171 7674
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 7607
imp 7798 7806
+ 122 947
+ 17 3472
= 7808 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 485
imp 2475 7817
all 7818
spec 506 137 7685
spec 7819 17 7820
spec 7807 122 7821
mp 515 7822 1174
+ 137 1539
= 7658 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
+ 733 951
= 7832 7674
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
+ 17 951
+ 733 1599
= 7840 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7839 7848
+ 17 947
= 7850 6192
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7816 7857
all 7858
spec 497 137 1174
spec 7859 122 7860
spec 7849 17 7861
mp 7831 7862 1174
mp 6168 7823 7863
mp 7793 7794 7864
mp 7747 7785 7865
mp 380 7703 1174
mp 7581 7866 7867
mp 7739 7740 7868
mp 384 7731 7869
mp 515 7870 1174
intro 7871
intro 7872
gen 7873
mp 526 7711 7874
intro 7875
mp 529 7710 7876
intro 7877
intro 7878
intro 7879
gen 7880
gen 7881
gen 7882
gen 7883
mp 538 7562 7884
intro 7885
+ 0 477
= 476 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
+ 17 6321
= 7895 426
imp 7896 89
all 7897
imp 7898 89
spec 7892 0 1174
+ 5 4954
= 7901 7564
spec 7897 1 1174
= 7895 1
+ 0 158
= 1 7905
= 7905 1
+ 0 2901
spec 3 2901 1174
= 7905 2
refl 7564
law 7911
subst 7910 70 2901 5298 7912
subst 7907 7908 2901 7909 7913
subst 7906 7564 2901 7914 7912
subst 4947 2901 7564 7915 5298
subst 618 70 7564 7916 4963
+ 5 0
add0 5
law 7919
= 7895 25
refl 7901
law 7922
subst 7921 4954 0 4956 7923
subst 7904 7918 5 7920 7924
subst 7904 5 7564 7917 7925
mp 7902 7903 7926
intro 7927
mp 7899 7900 7928
intro 7929
mp 7894 1174 7930
intro 7931
gen 7932
mp 436 1174 7933
intro 7934
dne 7935
intro 7936
gen 7937
gen 7938
mp 511 7886 7939
intro 7940
+ 122 1539
= 6160 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
+ 137 1599
= 6171 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
+ 733 947
+ 441 3472
= 7958 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
* 925 544
+ 441 7967
= 7968 7950
imp 7969 89
all 7970
imp 7971 89
spec 7964 69 1174
* 733 69
+ 137 7974
* 733 70
+ 122 7976
= 7975 7977
spec 7970 70 1174
= 7968 1
* 948 5
+ 137 7981
* 1434 17
+ 441 7983
= 7984 1
+ 441 948
= 7986 1
= 6160 1
+ 122 4731
* 1434 5
+ 137 7990
= 7991 1
* 1 2459
+ 7993 122
* 925 158
+ 137 7995
= 1 7996
= 7996 1
+ 122 7993
= 138 3718
spec 15 122 1174
spec 8000 7993 8001
= 7996 138
= 7995 1
* 733 2901
* 925 1100
= 8006 1
* 1 948
* 5 1434
= 8009 59
refl 8008
law 8011
subst 8010 948 2459 3003 8012
* 3009 17
* 3469 1
* 5 1599
= 8015 8016
spec 85 733 5689
spec 8017 17 8018
* 1539 17
* 951 122
= 8021 1219
spec 3001 1 3002
refl 8020
law 8024
subst 8022 1539 3009 8023 8025
= 1 8021
spec 3364 1 3365
spec 3307 17 8028
subst 8027 8020 8005 8029 8025
subst 8007 8020 8014 8026 8030
subst 8007 8014 8008 8019 8031
subst 8007 8008 7993 8013 8032
= 7995 1599
refl 7976
law 8035
subst 8034 70 2901 5298 8036
subst 8004 8005 7993 8033 8037
refl 7977
law 8039
subst 8003 7976 7993 8038 8040
subst 7998 7999 7994 8002 8041
subst 7997 7977 7994 8042 8040
= 7991 138
= 7990 1
* 2459 1
* 3041 5
= 8047 1
* 17 3009
* 122 3469
= 8050 1
* 2901 733
spec 5715 733 5716
* 70 733
* 158 925
= 8055 3000
refl 8054
law 8057
subst 8056 70 2901 5298 8058
= 1 8055
spec 1210 733 5724
subst 8060 8054 8049 8061 8058
subst 8051 8054 8052 8059 8062
subst 8051 8052 7993 8053 8063
* 17 1539
* 122 951
= 8066 241
refl 8065
law 8068
subst 8067 1539 3009 8023 8069
spec 3348 1 3349
subst 8048 8065 8049 8070 8071
subst 8048 8049 7993 8064 8072
= 7990 64
refl 4731
law 8075
subst 8074 948 2459 3003 8076
subst 8045 8046 7993 8073 8077
refl 7989
law 8079
subst 8044 4731 7993 8078 8080
subst 7992 7999 7994 8002 8081
subst 7992 7994 7977 8043 8082
+ 137 64
= 6160 8084
= 1 1434
refl 948
law 8087
subst 8086 948 441 1174 8088
refl 445
law 8090
subst 8085 441 948 8089 8091
subst 7988 7989 7977 8083 8092
subst 7987 445 7977 8093 1174
+ 441 2901
= 7984 8095
refl 7982
law 8097
subst 8096 948 441 1174 8098
subst 7985 443 7977 8094 8099
* 5 2459
+ 8101 137
= 1 7984
+ 137 8101
= 4923 3654
spec 15 137 1174
spec 8105 8101 8106
= 7984 4923
= 7983 1
* 2459 5
* 3041 17
= 8111 1
* 5 733
* 17 8113
* 122 2454
= 8115 1
* 1093 733
spec 1207 733 1213
* 69 733
* 544 925
= 8120 3000
refl 8119
law 8122
subst 8121 69 1093 1222 8123
= 1 8120
spec 1228 733 1233
subst 8125 8119 8114 8126 8123
subst 8116 8119 8117 8124 8127
subst 8116 8117 8101 8118 8128
* 17 1621
* 122 1376
= 8131 241
spec 3001 5 3002
refl 8130
law 8134
subst 8132 1621 8113 8133 8135
spec 3348 5 3349
subst 8112 8130 8114 8136 8137
subst 8112 8114 8101 8129 8138
= 7983 2901
refl 7981
law 8141
subst 8140 948 2459 3003 8142
subst 8109 8110 8101 8139 8143
subst 8108 7981 8101 8144 8098
subst 7985 8104 8102 8107 8145
subst 8103 7982 8102 8146 8098
= 7968 4923
= 7967 1
* 733 1093
* 925 757
= 8151 1
* 5 948
* 17 1434
= 8154 70
refl 8153
law 8156
subst 8155 948 2459 3003 8157
* 8113 17
* 2454 1
* 17 1599
= 8160 8161
spec 1211 733 1212
spec 8162 17 8163
* 1621 17
* 1376 122
= 8166 1219
refl 8165
law 8168
subst 8167 1621 8113 8133 8169
= 1 8166
* 1376 1
* 925 70
= 8172 8173
spec 3364 5 3365
spec 8174 17 8175
subst 8171 8165 8150 8176 8169
subst 8152 8165 8159 8170 8177
subst 8152 8159 8153 8164 8178
subst 8152 8153 8101 8158 8179
= 7967 1599
refl 7974
law 8182
subst 8181 69 1093 1222 8183
subst 8149 8150 8101 8180 8184
refl 7975
law 8186
subst 8148 7974 8101 8185 8187
subst 7980 8104 8102 8107 8188
subst 7980 8102 7982 8147 8189
subst 7980 7982 7977 8100 8190
mp 7978 7979 8191
intro 8192
mp 7972 7973 8193
intro 8194
mp 7966 1174 8195
intro 8196
gen 8197
mp 448 1174 8198
intro 8199
dne 8200
mp 7957 1174 8201
intro 8202
gen 8203
mp 451 1174 8204
intro 8205
dne 8206
mp 7949 1174 8207
intro 8208
gen 8209
mp 501 1174 8210
intro 8211
dne 8212
intro 8213
intro 8214
gen 8215
gen 8216
gen 8217
gen 8218
mp 508 7941 8219
intro 8220
spec 6166 1 1174
= 478 476
spec 6154 5 1174
+ 137 952
= 1 8225
refl 476
law 8227
subst 8226 476 478 1174 8228
mp 8223 8224 8229
intro 8230
mp 6156 8222 8231
intro 8232
mp 6168 1174 8233
intro 8234
gen 8235
mp 481 1174 8236
intro 8237
dne 8238
mp 6159 1174 8239
intro 8240
gen 8241
mp 484 1174 8242
intro 8243
dne 8244
intro 8245
gen 8246
gen 8247
gen 8248
mp 498 8221 8249
intro 8250
= 7658 7942
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
= 7832 7950
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
+ 925 947
= 8266 7959
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
+ 944 3492
+ 733 989
= 8274 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
* 944 143
+ 925 8283
= 8284 7959
imp 8285 89
all 8286
imp 8287 89
spec 8280 145 1174
* 925 145
+ 733 8290
* 925 25
+ 137 8292
= 8291 8293
spec 8286 25 1174
= 8284 1
+ 733 1434
+ 8297 951
+ 925 3094
+ 8299 2650
= 8300 1
+ 441 1376
+ 8302 951
+ 733 6667
+ 8304 2650
= 8305 1
+ 6171 1376
+ 733 2650
+ 8308 6667
= 8309 1
+ 7950 1376
+ 441 947
+ 8312 6667
= 8313 1
+ 2454 137
+ 3000 8315
* 944 145
+ 441 8317
= 1 8318
= 8318 1
+ 3000 2454
+ 137 8321
* 122 944
+ 3457 8323
+ 441 8324
= 8325 1
+ 137 2454
+ 3000 8327
+ 441 8323
+ 3457 8329
+ 3457 1
= 8330 8331
spec 8105 2454 8106
refl 8328
law 8334
subst 8332 8327 8315 8333 8335
+ 441 8331
+ 3457 4923
= 8337 8338
+ 733 8
+ 5 6845
= 8340 8341
all 8342
spec 34 137 1174
spec 8343 3000 8344
spec 8339 2454 8345
subst 8326 8328 8316 8336 8346
= 8318 4923
= 8317 1
* 925 42
+ 5 122
* 944 8351
= 8352 1
+ 1599 1376
+ 947 6667
= 8355 1
+ 3000 1376
+ 3457 6667
= 8358 8331
spec 3482 17 3483
refl 8357
law 8361
subst 8359 1376 2454 8360 8362
+ 1 6667
= 8355 8364
spec 3482 1 3483
refl 8354
law 8367
subst 8365 1599 3000 8366 8368
subst 8356 8357 8321 8363 8369
* 944 8
+ 947 3472
= 8371 8372
* 961 8
+ 3492 989
= 8374 8375
all 8376
spec 74 925 1174
spec 8377 1 8378
spec 8373 17 8379
subst 8353 8354 8321 8370 8380
= 8317 3472
+ 1 122
= 123 8383
spec 15 17 1174
spec 8384 1 8385
refl 8292
law 8387
subst 8382 25 42 8386 8388
subst 8349 8350 8321 8381 8389
refl 8293
law 8391
subst 8348 8292 8321 8390 8392
subst 8320 8322 8316 8347 8393
subst 8319 8293 8316 8394 8392
+ 3000 137
+ 8396 2454
+ 3457 441
+ 8398 8323
= 8399 1
+ 8398 1
= 8401 8338
+ 2503 5
+ 8403 1
+ 2503 8
= 8404 8405
all 8406
spec 23 3000 1174
spec 8407 137 8408
spec 8402 2454 8409
subst 8400 8328 8316 8336 8410
+ 8396 1376
+ 8398 6667
= 8413 8401
refl 8412
law 8415
subst 8414 1376 2454 8360 8416
= 8313 8364
= 8312 1
+ 137 3000
spec 8105 3000 8106
= 8312 4923
refl 7950
law 8423
subst 8422 1599 3000 8366 8424
subst 8419 8420 8396 8421 8425
refl 8311
law 8427
subst 8418 7950 8396 8426 8428
subst 8314 8412 8397 8417 8429
subst 8314 8397 8316 8411 8430
subst 8314 8316 8293 8395 8431
= 8309 8364
refl 8307
law 8434
subst 8433 6171 7950 1174 8435
subst 8310 8311 8293 8432 8436
+ 2454 441
+ 3469 8438
= 1 8309
+ 3469 441
+ 8441 2454
+ 2485 733
+ 8443 8323
= 8444 1
+ 441 2454
+ 3469 8446
+ 733 8323
+ 2485 8448
= 8449 3684
+ 1 733
= 6845 8451
spec 15 441 1174
spec 8452 2454 8453
refl 8447
law 8455
subst 8450 8446 8438 8454 8456
+ 8443 1
+ 2485 6845
= 8458 8459
spec 3650 441 3651
spec 8460 2454 8461
subst 8445 8447 8439 8457 8462
+ 8441 1376
+ 8443 6667
= 8465 8458
refl 8464
law 8467
subst 8466 1376 2454 8360 8468
= 8308 1
+ 441 3469
spec 8452 3469 8453
= 8308 6845
refl 6171
law 8474
subst 8473 951 3469 3484 8475
subst 8470 8471 8441 8472 8476
subst 8433 6171 8441 8477 8435
subst 8310 8464 8442 8469 8478
subst 8310 8442 8439 8463 8479
subst 8440 8307 8439 8480 8435
+ 8438 3469
+ 8323 733
+ 8483 2485
= 8484 1
+ 2454 8441
+ 8323 3684
+ 8323 1
+ 2485 8488
= 8487 8489
* 137 961
+ 8491 8
+ 8491 1
+ 5 8493
= 8492 8494
all 8495
spec 34 2454 1174
spec 8496 3469 8497
spec 8490 441 8498
+ 2454 8471
+ 733 2485
+ 8323 8501
= 8502 8488
refl 8500
law 8504
subst 8503 8471 8441 8472 8505
+ 8483 1
+ 8323 6845
= 8507 8508
+ 8491 5
+ 8510 1
= 8511 8492
all 8512
spec 23 2454 1174
spec 8513 441 8514
spec 8509 3469 8515
subst 8485 8500 8486 8506 8516
subst 8485 8486 8439 8499 8517
+ 8438 951
+ 8483 2650
= 8520 8507
refl 8519
law 8522
subst 8521 951 3469 3484 8523
= 8305 3668
= 8304 1
= 8304 6845
refl 8302
law 8528
subst 8527 1376 2454 8360 8529
subst 8526 8446 8438 8454 8530
refl 8303
law 8532
subst 8525 8302 8438 8531 8533
subst 8306 8519 8482 8524 8534
subst 8306 8482 8439 8518 8535
subst 8306 8439 8307 8481 8536
subst 8306 8307 8293 8437 8537
= 8300 3668
refl 8298
law 8540
subst 8539 8297 8302 1174 8541
subst 8301 8303 8293 8538 8542
+ 3041 733
+ 3469 8544
= 1 8300
+ 8544 3469
* 137 944
+ 8548 925
+ 8549 2485
= 8550 1
+ 3469 733
+ 3041 8552
+ 8548 3684
+ 8548 1
+ 2485 8555
= 8554 8556
* 441 961
+ 8558 8
+ 8558 1
+ 5 8560
= 8559 8561
all 8562
spec 34 3041 1174
spec 8563 3469 8564
spec 8557 733 8565
+ 733 3469
+ 3041 8567
+ 925 2485
+ 8548 8569
= 8570 8555
spec 3032 3469 3033
refl 8568
law 8573
subst 8571 8567 8552 8572 8574
+ 8549 1
+ 8548 3030
= 8576 8577
+ 8558 5
+ 8579 1
= 8580 8559
all 8581
spec 23 3041 1174
spec 8582 733 8583
spec 8578 3469 8584
subst 8551 8568 8553 8575 8585
subst 8551 8553 8545 8566 8586
+ 8544 951
+ 8549 2650
= 8589 8576
refl 8588
law 8591
subst 8590 951 3469 3484 8592
= 8299 1
+ 733 3041
spec 3032 3041 3033
= 8299 3030
spec 3482 122 3483
refl 8297
law 8599
subst 8597 1434 3041 8598 8600
subst 8594 8595 8544 8596 8601
subst 8539 8297 8544 8602 8541
subst 8301 8588 8547 8593 8603
subst 8301 8547 8545 8587 8604
subst 8546 8298 8545 8605 8541
+ 3469 3041
+ 733 8607
+ 2485 8548
+ 925 8609
= 8610 1
+ 3469 8595
+ 925 8548
+ 2485 8613
= 8614 3684
refl 8612
law 8616
subst 8615 8595 8544 8596 8617
+ 925 3684
+ 2485 3030
= 8619 8620
+ 944 8
+ 944 1
+ 5 8623
= 8622 8624
all 8625
spec 34 733 1174
spec 8626 3469 8627
spec 8621 3041 8628
subst 8611 8612 8545 8618 8629
= 8284 3030
= 8283 1
* 925 8351
+ 17 137
* 944 8634
= 8635 1
+ 951 1434
+ 2650 3094
= 8638 1
+ 3469 1434
+ 2485 3094
= 8641 3684
refl 8640
law 8643
subst 8642 1434 3041 8598 8644
+ 1 3094
= 8638 8646
refl 8637
law 8648
subst 8647 951 3469 3484 8649
subst 8639 8640 8607 8645 8650
* 944 25
+ 2650 3472
= 8652 8653
spec 8377 5 8378
spec 8654 122 8655
subst 8636 8637 8607 8651 8656
= 8283 3472
spec 8000 5 8001
refl 8290
law 8660
subst 8658 145 8351 8659 8661
subst 8632 8633 8607 8657 8662
refl 8291
law 8664
subst 8631 8290 8607 8663 8665
subst 8296 8608 8545 8630 8666
subst 8296 8545 8298 8606 8667
subst 8296 8298 8293 8543 8668
mp 8294 8295 8669
intro 8670
mp 8288 8289 8671
intro 8672
mp 8282 1174 8673
intro 8674
gen 8675
mp 7953 1174 8676
intro 8677
dne 8678
mp 8273 1174 8679
intro 8680
gen 8681
mp 7956 1174 8682
intro 8683
dne 8684
mp 8265 1174 8685
intro 8686
gen 8687
mp 448 1174 8688
intro 8689
dne 8690
mp 8258 1174 8691
intro 8692
gen 8693
mp 451 1174 8694
intro 8695
dne 8696
intro 8697
intro 8698
gen 8699
gen 8700
gen 8701
gen 8702
mp 474 8251 8703
intro 8704
+ 122 156
= 477 8706
imp 8707 89
all 8708
imp 8709 89
= 477 156
imp 8711 89
all 8712
imp 8713 89
+ 137 5
= 444 8715
imp 8716 89
all 8717
imp 8718 89
= 444 137
imp 8720 89
all 8721
imp 8722 89
imp 8719 8723
imp 5198 8724
= 1539 5
imp 8726 89
all 8727
imp 8728 89
= 1539 18
imp 8730 89
all 8731
imp 8732 89
= 1539 17
imp 8734 89
all 8735
imp 8736 89
imp 8733 8737
imp 8729 8738
all 8739
spec 423 122 1174
spec 8740 17 8741
spec 8725 158 8742
= 158 158
spec 8712 5 1174
mp 8744 8745 2946
intro 8746
mp 8714 8743 8747
= 241 425
spec 8708 1 1174
= 475 1
= 1 8706
refl 425
law 8753
subst 8752 425 426 1174 8754
+ 0 475
= 1 8756
= 8756 1
+ 0 1219
spec 3 1219 1174
= 8756 2
refl 426
law 8762
subst 8761 241 1219 5695 8763
subst 8758 8759 1219 8760 8764
subst 8757 426 1219 8765 8763
subst 8751 1219 426 8766 5695
subst 8751 426 425 8755 8767
mp 8749 8750 8768
intro 8769
mp 8710 8748 8770
mp 502 1174 8771
intro 8772
gen 8773
mp 429 1174 8774
intro 8775
dne 8776
mp 245 1174 8777
intro 8778
gen 8779
mp 432 1174 8780
intro 8781
dne 8782
intro 8783
gen 8784
gen 8785
mp 440 8705 8786
intro 8787
+ 5 17
= 241 8789
imp 8790 89
all 8791
imp 8792 89
= 477 18
imp 8794 89
all 8795
imp 8796 89
imp 8797 5427
imp 5757 8798
= 444 18
imp 8800 89
all 8801
imp 8802 89
imp 8803 5198
imp 5433 8804
all 8805
spec 418 17 1174
spec 8806 1 8807
spec 8799 5 8808
mp 414 8809 1174
spec 6454 1 6455
subst 5427 8 13 8811 1174
mp 8793 8810 8812
intro 8813
intro 8814
gen 8815
gen 8816
gen 8817
mp 424 8788 8818
intro 8819
+ 4307 1
= 8821 137
imp 8822 89
all 8823
imp 8824 89
spec 102 137 1174
subst 8729 0 17 4501 8826
intro 8827
= 123 0
imp 8829 89
all 8830
imp 8831 89
spec 257 17 1174
+ 122 137
+ 8834 1
+ 0 137
= 8835 8836
imp 8837 89
all 8838
imp 8839 89
+ 8715 1
= 8841 4504
imp 8842 89
all 8843
imp 8844 89
= 138 0
imp 8846 89
all 8847
imp 8848 89
imp 8845 8849
+ 441 5
+ 8851 1
= 8852 18
imp 8853 89
all 8854
imp 8855 89
imp 8856 4927
all 8857
spec 176 17 1174
spec 8858 0 8859
spec 8850 122 8860
= 8821 8836
imp 8862 89
all 8863
imp 8864 89
= 8835 4307
imp 8866 89
all 8867
imp 8868 89
+ 137 441
+ 8870 1
= 8871 920
imp 8872 89
all 8873
imp 8874 89
+ 920 1
= 8876 5
imp 8877 89
all 8878
imp 8879 89
= 8871 5
imp 8881 89
all 8882
imp 8883 89
imp 8880 8884
imp 8875 8885
+ 0 122
+ 2988 1
= 8888 17
imp 8889 89
all 8890
imp 8891 89
= 8888 5
imp 8893 89
all 8894
imp 8895 89
imp 118 8896
imp 8892 8897
all 8898
+ 17 122
spec 135 8900 1174
spec 8899 899 8901
spec 8886 8887 8902
= 8900 899
= 8834 1
imp 8905 8884
spec 120 8900 1174
spec 8906 899 8907
= 1 4307
spec 8000 17 8001
refl 899
law 8911
subst 8909 899 8900 8910 8912
mp 8904 8908 8913
mp 8869 8903 8914
= 138 8836
imp 8916 89
all 8917
imp 8918 89
= 8876 441
imp 8920 89
all 8921
imp 8922 89
imp 4931 8880
imp 8923 8924
+ 2980 1
= 8926 17
imp 8927 89
all 8928
imp 8929 89
= 8926 5
imp 8931 89
all 8932
imp 8933 89
imp 118 8934
imp 8930 8935
all 8936
spec 135 899 1174
spec 8937 122 8938
spec 8925 8887 8939
mp 8825 8940 1174
= 122 8887
= 137 1
imp 8943 4931
spec 120 122 1174
spec 8944 8887 8945
= 1 8836
spec 3 122 1174
refl 8887
law 8949
subst 8947 8887 122 8948 8950
mp 8942 8946 8951
mp 8919 8941 8952
mp 8865 8915 8953
mp 8840 8861 8954
mp 8832 8833 8955
mp 322 8828 8956
intro 8957
= 6603 137
imp 8959 89
all 8960
imp 8961 89
= 8821 442
imp 8963 89
all 8964
imp 8965 89
= 8876 948
imp 8967 89
all 8968
imp 8969 89
+ 948 1
= 8971 5
imp 8972 89
all 8973
imp 8974 89
imp 8975 8880
imp 8970 8976
spec 8937 477 8938
spec 8977 122 8978
= 899 477
= 4307 1
imp 8981 8880
spec 120 899 1174
spec 8982 477 8983
= 1 442
refl 477
law 8986
subst 8985 477 899 1174 8987
mp 8980 8984 8988
mp 8966 8979 8989
= 5052 137
imp 8991 89
all 8992
imp 8993 89
= 6603 952
imp 8995 89
all 8996
imp 8997 89
= 8971 2982
imp 8999 89
all 9000
imp 9001 89
+ 2982 1
= 9003 5
imp 9004 89
all 9005
imp 9006 89
imp 9007 8975
imp 9002 9008
+ 1434 1
= 9010 17
imp 9011 89
all 9012
imp 9013 89
= 9010 5
imp 9015 89
all 9016
imp 9017 89
imp 118 9018
imp 9014 9019
all 9020
spec 135 477 1174
spec 9021 475 9022
spec 9009 122 9023
= 4923 441
imp 9025 89
all 9026
imp 9027 89
= 6845 733
imp 9029 89
all 9030
imp 9031 89
= 8971 1621
imp 9033 89
all 9034
imp 9035 89
imp 118 9036
imp 9032 9037
= 3030 925
imp 9039 89
all 9040
imp 9041 89
+ 1376 1
= 9043 951
imp 9044 89
all 9045
imp 9046 89
imp 118 9047
imp 9042 9048
all 9049
= 8623 122
imp 9051 89
all 9052
imp 9053 89
+ 2650 1
= 9055 158
imp 9056 89
all 9057
imp 9058 89
imp 118 9059
imp 9054 9060
all 9061
all 9062
spec 167 137 1174
spec 9063 137 9064
spec 9050 1 9065
spec 9038 5 9066
spec 107 137 1174
mp 9028 9067 9068
mp 214 9069 7424
mp 8998 9024 9070
= 475 122
= 952 1
imp 9073 9007
spec 120 475 1174
spec 9074 122 9075
mp 9072 9076 1174
mp 8994 9071 9077
mp 8962 8990 9078
mp 8825 8958 9079
mp 5761 1174 9080
intro 9081
= 1539 137
imp 9083 89
all 9084
imp 9085 89
spec 9084 1 1174
= 6152 4307
+ 1 1621
= 9089 3718
= 1621 137
imp 9090 9091
+ 1 1376
= 9093 13
= 1376 5
imp 9094 9095
all 9096
spec 46 444 1174
spec 9097 122 9098
spec 9092 137 9099
= 7658 1
+ 2982 1621
= 9102 1
* 733 145
= 9104 1
= 9104 1539
refl 4551
law 9107
subst 9106 25 5 1174 9108
subst 9105 442 4307 1174 9109
= 1 9104
* 733 123
+ 2982 1539
= 9112 9113
* 925 8
+ 951 1599
= 9115 9116
all 9117
spec 74 441 1174
spec 9118 17 9119
spec 9114 1 9120
subst 9111 4551 4552 9121 9108
subst 9103 4551 4307 9110 9122
= 7658 9089
= 1 2982
refl 952
law 9126
subst 9125 952 137 1174 9127
refl 6152
law 9129
subst 9124 137 952 9128 9130
subst 9101 4552 4307 9123 9131
mp 9088 9100 9132
mp 5758 9087 9133
intro 9134
mp 9086 1174 9135
intro 9136
gen 9137
mp 117 1174 9138
intro 9139
dne 9140
mp 5761 1174 9141
intro 9142
mp 210 9082 9143
intro 9144
dne 9145
mp 5761 1174 9146
intro 9147
gen 9148
mp 4526 1174 9149
intro 9150
dne 9151
mp 5757 1174 9152
intro 9153
gen 9154
mp 244 1174 9155
intro 9156
dne 9157
intro 9158
intro 9159
gen 9160
gen 9161
gen 9162
mp 419 8820 9163
intro 9164
mp 390 1174 1174
intro 9166
intro 9167
mp 392 1174 9168
intro 9169
dne 9170
mp 389 9171 4335
intro 9172
dne 9173
mp 262 1174 9174
mp 392 1174 4388
intro 9176
dne 9177
mp 380 1174 9178
mp 1086 1174 1174
intro 9180
intro 9181
mp 1088 2416 9182
intro 9183
dne 9184
spec 1085 1 9185
mp 384 9186 1174
mp 380 9187 1174
intro 9188
intro 9189
gen 9190
mp 396 9179 9191
intro 9192
mp 399 9175 9193
intro 9194
intro 9195
gen 9196
gen 9197
gen 9198
mp 406 9165 9199
intro 9200
+ 17 51
+ 9202 1
+ 5 51
= 9203 9204
imp 9205 89
all 9206
imp 9207 89
= 8841 18
imp 9209 89
all 9210
imp 9211 89
imp 9212 5004
all 9213
spec 176 5 1174
spec 9214 1 9215
spec 174 51 9216
= 179 9204
imp 9218 89
all 9219
imp 9220 89
= 9203 178
imp 9222 89
all 9223
imp 9224 89
+ 122 51
+ 9226 1
= 9227 285
imp 9228 89
all 9229
imp 9230 89
= 9227 5
imp 9232 89
all 9233
imp 9234 89
imp 5934 9235
imp 9231 9236
+ 1 51
+ 137 51
+ 9239 1
= 9240 17
imp 9241 89
all 9242
imp 9243 89
= 9240 5
imp 9245 89
all 9246
imp 9247 89
imp 118 9248
imp 9244 9249
all 9250
spec 135 9204 1174
spec 9251 6 9252
spec 9237 9238 9253
= 9204 6
= 9202 1
imp 9256 9235
spec 120 9204 1174
spec 9257 6 9258
+ 51 5
= 1 178
= 178 1
spec 6454 51 6455
= 1 9202
s 7918
s 4471
= 9266 203
refl 9265
law 9268
subst 9267 7918 5 7920 9269
addS 5 0
law 9271
subst 9256 9265 6 9270 9272
refl 9204
law 9274
subst 9264 9204 6 9273 9275
subst 9262 9204 9260 9263 9276
refl 6
law 9278
subst 9261 6 9260 9277 9279
subst 9256 9260 6 9280 9263
mp 9255 9259 9281
mp 9225 9254 9282
= 7 9204
imp 9284 89
all 9285
imp 9286 89
imp 196 5934
imp 6862 9288
= 576 17
imp 9290 89
all 9291
imp 9292 89
imp 118 6804
imp 9293 9294
all 9295
spec 135 6 1174
spec 9296 203 9297
spec 9289 9238 9298
mp 183 9299 1174
= 203 9238
= 6 1
imp 9302 196
spec 120 203 1174
spec 9303 9238 9304
= 1 9204
spec 15 1 1174
spec 14 51 9307
refl 9238
law 9309
subst 9306 9238 273 9308 9310
= 9204 1
+ 1 0
s 9313
= 9265 203
add0 1
law 9316
refl 9314
law 9318
subst 9315 9313 1 9317 9319
addS 1 0
law 9321
subst 9312 9314 203 9320 9322
subst 9306 9238 203 9323 9310
subst 9302 9238 273 9308 9324
subst 9302 273 9238 9311 9325
mp 9301 9305 9326
mp 9287 9300 9327
mp 9221 9283 9328
mp 9208 9217 9329
intro 9330
gen 9331
gen 9332
mp 376 9201 9333
intro 9334
imp 340 89
all 9336
imp 9337 89
imp 6376 89
all 9339
imp 9340 89
spec 9339 1 1174
imp 549 6376
imp 616 6407
all 9344
imp 6502 6433
all 9346
all 9347
spec 344 122 1174
spec 9348 17 9349
spec 9345 5 9350
spec 9343 1 9351
mp 312 9352 1174
mp 340 9342 9353
intro 9354
mp 9341 1174 9355
intro 9356
gen 9357
mp 314 1174 9358
intro 9359
dne 9360
mp 9338 1174 9361
intro 9362
gen 9363
mp 317 7450 9364
intro 9365
dne 9366
mp 371 1174 9367
intro 9368
= 5 5
imp 201 9370
+ 59 17
= 9372 17
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 196 9377
imp 9378 89
imp 277 9379
imp 9380 89
imp 9371 9381
imp 9382 89
spec 369 5 1174
intro 4482
mp 9371 1174 9385
mp 9380 9386 7514
intro 9387
mp 9383 9384 9388
intro 9389
mp 371 1174 9390
intro 9391
mp 202 9369 9392
intro 9393
dne 9394
gen 9395
gen 9396
mp 373 9335 9397
intro 9398
mp 324 1174 7548
mp 307 1174 7542
spec 331 5 1174
mp 311 1174 6517
intro 9403
dne 9404
mp 309 9402 9405
intro 9406
mp 333 9401 9407
intro 9408
intro 9409
mp 337 9400 9410
intro 9411
intro 9412
gen 9413
gen 9414
gen 9415
gen 9416
mp 345 9399 9417
intro 9418
spec 278 1 1174
mp 277 9420 1174
imp 6282 89
all 9422
imp 9423 89
imp 6295 89
all 9425
imp 9426 89
subst 347 5 203 1174 4482
= 7 178
imp 9429 89
all 9430
imp 9431 89
+ 6878 5
= 9433 137
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9432 9438
imp 9439 89
imp 9440 89
all 9441
spec 302 1 1174
spec 301 17 9443
+ 6890 1
= 9445 441
imp 9446 89
imp 5918 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
= 7 577
imp 9456 89
all 9457
imp 9458 89
+ 582 1
= 9460 733
imp 9461 89
imp 9459 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
spec 9468 1 1174
= 179 285
imp 9472 89
all 9473
imp 9474 89
imp 9475 9435
imp 9476 89
spec 9450 5 1174
mp 9475 1174 1174
mp 9434 9479 1174
intro 9480
mp 9477 9478 9481
intro 9482
mp 9452 9471 9483
intro 9484
mp 9470 1174 9485
intro 9486
gen 9487
mp 9436 1174 9488
intro 9489
dne 9490
intro 9491
mp 9437 1174 1174
intro 9493
intro 9494
mp 9439 1174 9495
intro 9496
dne 9497
mp 9437 9492 9498
intro 9499
mp 9432 1174 1174
intro 9501
intro 9502
mp 9439 1174 9503
intro 9504
dne 9505
mp 9432 9500 9506
intro 9507
mp 9440 9508 1174
mp 9455 1174 9509
intro 9510
gen 9511
mp 9442 9444 9512
intro 9513
dne 9514
subst 9427 203 5 9428 9515
mp 9424 1174 9516
intro 9517
gen 9518
mp 206 9421 9519
intro 9520
dne 9521
intro 9522
gen 9523
gen 9524
mp 321 9419 9525
intro 9526
= 291 178
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 289 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 301 9537
all 9538
= 9433 0
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9432 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
ind 301
+ 58 0
= 9551 0
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 283 9556
imp 9557 89
spec 9547 0 1174
spec 283 1 1174
mp 283 1174 9560
* 203 0
+ 9562 0
= 9563 0
spec 9553 0 1174
* 6 0
+ 9566 0
= 9567 1
mul0 203
law 9569
add0 9562
law 9571
subst 9568 9562 0 9570 9572
mp 9564 9565 9573
intro 9574
mp 9555 9561 9575
intro 9576
mp 9558 9559 9577
intro 9578
mp 9549 9550 9579
+ 585 5
= 9581 285
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 5918 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
mp 295 1174 1174
intro 9592
intro 9593
mp 297 1174 9594
intro 9595
dne 9596
* 577 1
+ 9598 5
= 9599 575
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 9459 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
= 6 285
imp 9610 89
s 178
+ 9612 1
= 9613 575
imp 9614 89
all 9615
imp 9616 89
+ 585 178
= 9618 285
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9617 9623
imp 9624 89
spec 9607 6 1174
= 179 575
imp 9627 89
all 9628
imp 9629 89
imp 9262 89
s 285
+ 9632 1
= 9633 5
imp 9634 89
all 9635
imp 9636 89
imp 9631 9637
imp 5934 9638
spec 220 6 1174
spec 9639 285 9640
mp 9630 9641 1174
mp 9611 9642 1174
mp 9617 1174 9643
+ 290 6
= 9645 178
spec 9620 1 1174
+ 582 178
= 9648 1
s 291
+ 582 17
s 9651
= 9652 203
refl 9650
law 9654
subst 9653 291 17 1174 9655
addS 290 5
law 9657
subst 9649 9650 178 9656 9658
mp 9646 9647 9659
intro 9660
mp 9622 9644 9661
intro 9662
mp 9625 9626 9663
intro 9664
mp 9609 1174 9665
intro 9666
+ 585 0
= 9668 285
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 6800 9673
imp 9674 89
spec 9607 0 1174
spec 283 122 1174
mp 6800 1174 9677
* 285 203
+ 9679 0
= 9680 178
spec 9670 203 1174
+ 7307 0
= 9683 1
+ 290 285
= 7150 1
+ 64 1
+ 64 178
= 9687 9688
= 1 575
subst 9261 6 285 1174 9279
refl 285
law 9692
subst 9690 285 6 9691 9693
+ 58 6
refl 9695
law 9696
subst 9689 6 285 9694 9697
subst 9686 9645 178 9659 9698
mulS 285 1
law 9700
add0 9679
law 9702
subst 9684 9679 9685 9701 9703
subst 9684 9685 178 9699 9704
mp 9681 9682 9705
intro 9706
mp 9672 9678 9707
intro 9708
mp 9675 9676 9709
intro 9710
mp 9609 1174 9711
intro 9712
mp 9611 9667 9713
intro 9714
dne 9715
mp 9609 1174 9716
intro 9717
gen 9718
mp 294 9597 9719
intro 9720
dne 9721
intro 9722
mp 289 1174 1174
intro 9724
intro 9725
mp 297 1174 9726
intro 9727
dne 9728
mp 289 9723 9729
mp 9591 1174 9730
intro 9731
gen 9732
mp 300 1174 9733
intro 9734
dne 9735
intro 9736
gen 9737
mp 9539 9580 9738
gen 9739
mp 303 9527 9740
intro 9741
gen 7538
mp 284 9742 9743
intro 9744
spec 208 1 1174
mp 202 9746 7512
intro 9747
gen 9748
mp 279 9745 9749
intro 9750
mp 102 1174 4399
spec 92 1 1174
mp 92 1174 9753
intro 1174
intro 9755
gen 9756
mp 265 9754 9757
intro 9758
mp 268 9752 9759
intro 9760
gen 9761
mp 272 9751 9762
intro 9763
spec 224 1 1174
spec 223 0 9765
mp 256 9766 1174
mp 112 9767 4617
intro 9768
gen 9769
mp 258 9764 9770
intro 9771
= 477 544
imp 9773 89
all 9774
imp 9775 89
* 122 64
= 9777 69
spec 9774 64 1174
* 137 1093
= 9780 1
* 241 5
* 475 17
= 9783 2901
refl 9782
law 9785
subst 9784 241 17 1174 9786
= 1 9783
spec 1230 5 5700
subst 9788 9782 9777 9789 9786
subst 9781 9782 69 9787 9790
mp 9778 9779 9791
intro 9792
mp 9776 1174 9793
intro 9794
gen 9795
mp 244 1174 9796
intro 9797
dne 9798
intro 9799
gen 9800
gen 9801
gen 9802
mp 253 9772 9803
intro 9804
imp 127 89
= 231 230
= 123 137
imp 9808 89
all 9809
imp 9810 89
= 230 5577
imp 9812 5983
imp 9811 9813
= 5577 231
imp 9815 617
imp 5004 9816
all 9817
spec 236 5 1174
spec 9818 17 9819
spec 9814 1 9820
imp 4920 89
imp 9822 5901
spec 216 17 1174
spec 9823 5 9824
mp 9806 9825 1174
mp 695 9821 9826
* 122 6
= 1 9828
refl 230
law 9830
subst 9829 230 231 1174 9831
mp 9807 9827 9832
subst 347 5 17 9833 4482
mp 37 1174 9834
intro 9835
= 5577 230
= 122 17
imp 9837 9838
imp 142 9839
* 137 203
= 9841 231
imp 9842 6608
imp 4927 9843
all 9844
spec 236 17 1174
spec 9845 5 9846
spec 9840 1 9847
mp 127 9848 1174
mp 232 9849 1174
mp 37 1174 9850
intro 9851
mp 9806 9836 9852
intro 9853
dne 9854
intro 9855
gen 9856
gen 9857
gen 9858
mp 240 9805 9859
intro 9860
* 1 6
= 9862 0
= 137 138
+ 137 0
= 1 9865
refl 6325
law 9867
subst 9866 6325 122 6327 9868
subst 9864 0 1 4865 9869
subst 8943 123 17 1174 9870
intro 9871
= 9687 0
+ 1093 1
= 9874 0
imp 9875 201
spec 228 64 1174
spec 9876 1 9877
+ 1093 5
= 9879 1
* 5 178
= 1 9881
mulS 1 5
law 9883
refl 9862
law 9885
subst 9882 9862 9687 9884 9886
subst 9880 9862 0 1174 9887
mp 9873 9878 9888
mp 201 9872 9889
intro 9890
+ 9828 9862
+ 9828 0
= 9892 9893
+ 1 9881
= 9895 9313
= 9881 0
imp 9896 9897
* 17 285
+ 1 9899
= 9900 13
= 9899 5
imp 9901 9902
all 9903
spec 46 9862 1174
spec 9904 0 9905
spec 9898 9828 9906
* 137 178
+ 9908 9881
= 9909 1
* 123 6
* 8715 178
= 9912 1
* 17 6
* 122 178
= 9915 1
+ 9908 0
= 1 9917
add0 9828
law 9919
refl 9893
law 9921
subst 9918 9893 9828 9920 9922
= 1 9908
refl 9828
law 9925
subst 9924 9828 9914 1174 9926
subst 9916 9828 9893 9923 9927
* 1 178
= 9912 9929
refl 9911
law 9931
subst 9930 123 17 1174 9932
subst 9913 9914 9893 9928 9933
+ 1100 122
+ 64 9935
+ 1 9936
= 1 9912
* 8383 9260
+ 5 137
+ 51 17
* 9940 9941
= 9942 1
+ 1 64
+ 9944 9935
+ 5 1093
+ 9946 1
+ 5 9874
= 9947 9948
spec 23 1 1174
spec 22 64 9950
spec 9949 9935 9951
* 1 9260
* 122 9260
+ 9953 9954
* 5 9941
* 137 9941
+ 9956 9957
= 9958 1
+ 9944 9954
+ 9946 9957
= 9961 9947
= 9957 1
+ 122 1100
spec 8000 1100 8001
+ 4756 158
+ 4716 156
= 9967 1
+ 122 158
+ 137 156
= 9970 138
refl 9969
law 9972
subst 9971 158 1100 1240 9973
+ 1 156
= 9967 9975
refl 9966
law 9977
subst 9976 4756 122 4758 9978
subst 9968 9969 9964 9974 9979
* 137 273
+ 4716 477
= 9981 9982
* 441 8
+ 442 444
= 9984 9985
all 9986
spec 74 122 1174
spec 9987 51 9988
spec 9983 5 9989
subst 9963 9966 9964 9980 9990
subst 9963 9964 9935 9965 9991
refl 9960
law 9993
subst 9962 9954 9935 9992 9994
+ 1 9957
= 9958 9996
= 9956 1
+ 52 64
+ 5008 1093
+ 1 1093
= 10000 10001
spec 53 1 1174
refl 9999
law 10004
subst 10002 52 1 10003 10005
* 5 273
+ 5008 59
= 10007 10008
spec 74 1 1174
spec 73 51 10010
spec 10009 5 10011
subst 9998 9999 9944 10006 10012
refl 9955
law 10014
subst 9997 9953 9944 10013 10015
subst 9959 9960 9945 9995 10016
* 9940 1
+ 59 477
= 10018 10019
spec 80 1 1174
spec 79 122 10021
spec 10020 9260 10022
subst 9943 9955 9945 10017 10023
subst 9943 9945 9937 9952 10024
* 8383 6
* 9940 178
= 10027 10018
refl 10026
law 10029
subst 10028 6 9260 9277 10030
spec 8000 1 8001
subst 9930 123 8383 10032 9932
subst 9913 10026 9939 10031 10033
subst 9913 9939 9937 10025 10034
subst 9938 9911 9937 10035 9932
+ 9935 9944
+ 752 137
+ 10038 9946
= 10039 1
+ 64 122
+ 1 10041
+ 1100 10042
+ 1093 137
+ 5 10044
+ 752 10045
= 10046 1
+ 1100 10041
+ 1 10048
+ 752 10044
+ 5 10050
= 10051 8
+ 752 9874
+ 752 1
+ 1093 10054
= 10053 10055
+ 1123 8
+ 1123 1
+ 5 10058
= 10057 10059
all 10060
spec 34 1100 1174
spec 10061 64 10062
spec 10056 122 10063
refl 10049
law 10065
subst 10052 10048 9936 10064 10066
+ 752 8
+ 5 10054
= 10068 10069
spec 10061 1 10062
spec 10070 10041 10071
subst 10047 10049 9937 10067 10072
+ 122 9944
+ 1100 10074
+ 137 9946
+ 752 10076
= 10077 10054
= 10076 1
+ 122 64
+ 1 10080
+ 137 1093
+ 5 10082
= 10083 8
spec 8000 64 8001
refl 10081
law 10086
subst 10084 10080 10041 10085 10087
+ 137 8
+ 5 138
= 10089 10090
+ 441 8
+ 5 4923
= 10092 10093
all 10094
spec 34 122 1174
spec 10095 1 10096
spec 10091 64 10097
subst 10079 10081 10042 10088 10098
refl 10075
law 10100
subst 10078 10074 10042 10099 10101
+ 10038 1
+ 752 138
= 10103 10104
+ 1123 5
+ 10106 1
= 10107 10057
all 10108
spec 23 1100 1174
spec 10109 122 10110
spec 10105 9944 10111
subst 10040 10075 10043 10102 10112
subst 10040 10043 9937 10073 10113
+ 9935 9862
+ 10038 9881
= 10116 10103
= 9881 1
= 9881 59
subst 10119 6 9260 9277 9886
subst 10118 9953 9944 10013 10120
refl 10115
law 10122
subst 10117 9862 9944 10121 10123
= 9909 9895
= 9908 1
= 9908 477
subst 10127 6 9260 9277 9926
subst 10126 9954 9935 9992 10128
refl 9892
law 10130
subst 10125 9828 9935 10129 10131
subst 9910 10115 10037 10124 10132
subst 9910 10037 9937 10114 10133
subst 9910 9937 9911 10036 10134
subst 9910 9911 9893 9934 10135
mp 9894 9907 10136
mp 9863 9891 10137
mp 9838 1174 10138
intro 10139
gen 10140
mp 126 1174 10141
intro 10142
dne 10143
intro 10144
intro 10145
gen 10146
gen 10147
gen 10148
mp 237 9861 10149
intro 10150
+ 5 203
= 10152 0
= 203 0
imp 10153 10154
imp 227 10155
all 10156
= 9313 0
imp 10158 7491
ind 227
mp 10159 10160 7507
= 9 0
nz 8
law 10163
s 18
= 10165 1
+ 17 6
= 1 10167
addS 5 1
law 10169
refl 10152
law 10171
subst 10168 10152 9 10170 10172
subst 10166 10152 0 1174 10173
mp 10162 10164 10174
intro 10175
dne 10176
intro 10177
intro 10178
gen 10179
mp 10157 10161 10180
gen 10181
mp 229 10151 10182
intro 10183
= 179 17
imp 10185 89
all 10186
imp 10187 89
spec 191 5 1174
spec 9296 1 9297
spec 5936 5 10190
imp 619 5934
imp 131 10192
spec 220 5 1174
spec 10193 1 10194
mp 118 10195 1174
mp 197 10196 1174
mp 196 10191 10197
mp 214 10198 1174
mp 10188 10189 10199
intro 10200
dne 10201
intro 10202
intro 10203
gen 10204
gen 10205
mp 225 10184 10206
intro 10207
mp 202 9746 1174
= 576 122
imp 10210 89
all 10211
imp 10212 89
spec 10211 1 1174
+ 575 5
= 10215 1
= 1 143
refl 145
law 10218
subst 10217 145 17 1174 10219
subst 323 17 145 10220 4500
= 10215 138
+ 51 8383
+ 122 203
+ 137 6
= 1 10225
= 10225 1
+ 122 273
+ 137 9260
= 10229 1
+ 51 123
+ 51 8715
= 10232 273
refl 10231
law 10234
subst 10233 123 8383 10032 10235
+ 137 273
+ 51 138
= 10237 10238
spec 10095 51 10096
spec 10239 1 10240
subst 10230 10231 10223 10236 10241
= 10225 138
refl 10224
law 10244
subst 10243 203 273 9325 10245
subst 10227 10228 10223 10242 10246
subst 10226 10224 10223 10247 10245
+ 51 122
+ 10249 1
+ 51 137
+ 10251 5
= 10252 1
+ 10251 1
= 10254 10238
+ 9260 1
+ 51 8
= 10256 10257
all 10258
spec 23 51 1174
spec 10259 122 10260
spec 10255 1 10261
subst 10253 10231 10223 10236 10262
= 10215 13
= 575 1
spec 8000 51 8001
= 1 9239
= 9239 1
s 6325
s 9865
= 10270 203
refl 10269
law 10272
subst 10271 6325 122 6327 10273
addS 122 0
law 10275
subst 10268 10269 285 10274 10276
refl 9226
law 10278
subst 10267 9226 285 10277 10279
subst 10265 9226 10249 10266 10280
refl 597
law 10282
subst 10264 285 10249 10281 10283
subst 10216 10250 10223 10263 10284
subst 10216 10223 10224 10248 10285
subst 10222 203 5 9428 10286
subst 10216 145 17 10221 10287
mp 5927 10214 10288
intro 10289
mp 10213 1174 10290
intro 10291
gen 10292
mp 206 10209 10293
intro 10294
dne 10295
mp 5930 1174 10296
intro 10297
= 122 123
= 1 6325
refl 4471
law 10301
subst 10300 4471 17 4473 10302
subst 10299 0 1 4865 10303
subst 6582 25 5 1174 10304
mp 37 1174 10305
intro 10306
dne 10307
mp 5930 1174 10308
intro 10309
mp 202 10298 10310
intro 10311
dne 10312
mp 5930 1174 10313
intro 10314
gen 10315
mp 117 1174 10316
intro 10317
dne 10318
intro 10319
intro 10320
gen 10321
gen 10322
mp 221 10208 10323
intro 10324
imp 196 89
= 8 178
imp 10327 89
all 10328
imp 10329 89
imp 10326 10330
all 10331
imp 216 10332
all 10333
imp 112 89
imp 10335 256
all 10336
ind 216
mp 112 1174 4617
intro 10339
dne 10340
intro 10341
gen 10342
mp 10337 10338 10343
= 8 575
imp 10345 89
all 10346
imp 10347 89
spec 185 1 1174
spec 184 17 10349
spec 9823 1 1174
imp 4920 6828
spec 185 17 1174
spec 10352 1 10353
mp 131 10354 1174
subst 6804 203 5 9428 10355
mp 5930 1174 10356
intro 10357
mp 7420 10351 10358
mp 4825 10350 10359
subst 10348 203 5 9428 10360
mp 5830 1174 10361
intro 10362
gen 10363
mp 206 10209 10364
intro 10365
dne 10366
mp 10330 1174 10367
intro 10368
= 8 285
imp 10370 89
all 10371
imp 10372 89
spec 112 6 1174
subst 10373 0 1 4865 10374
mp 10330 1174 10375
intro 10376
mp 202 10369 10377
intro 10378
dne 10379
intro 10380
gen 10381
intro 10382
gen 10383
mp 10334 10344 10384
mp 217 10325 10385
intro 10386
imp 10154 89
= 6 203
imp 10389 89
all 10390
imp 10391 89
imp 10388 10392
imp 208 10393
all 10394
imp 7491 89
= 0 203
imp 10397 89
all 10398
imp 10399 89
imp 10396 10400
ind 208
mp 7491 1174 4610
intro 10403
dne 10404
intro 10405
mp 10401 10402 10406
= 203 203
spec 10390 1 1174
refl 203
law 10410
mp 10408 10409 10411
intro 10412
intro 10413
intro 10414
gen 10415
mp 10395 10407 10416
mp 209 10387 10417
intro 10418
mp 196 10191 1174
spec 120 1 1174
spec 119 5 10421
subst 347 5 1 1174 4482
mp 4844 10422 10423
mp 214 10420 10424
mp 10188 10189 10425
intro 10426
intro 10427
gen 10428
gen 10429
mp 200 10419 10430
intro 10431
nz 1
law 10433
= 10152 7918
+ 1 6
= 10436 9313
= 6 0
imp 10437 10438
+ 1 178
= 10440 13
= 178 5
imp 10441 10442
all 10443
spec 46 203 1174
spec 10444 0 10445
spec 10439 5 10446
= 10167 1
+ 178 5
= 10449 1
= 1 4471
refl 7918
law 10452
subst 10451 7918 5 7920 10453
subst 10450 5 7918 10454 1174
+ 51 13
= 1 10449
+ 9941 5
= 10458 1
+ 51 18
= 10460 273
refl 10257
law 10462
subst 10461 8 13 8811 10463
+ 9941 1
+ 51 25
= 10465 10466
spec 10259 5 10260
spec 10467 1 10468
subst 10459 10257 10456 10464 10469
= 10449 13
refl 7
law 10472
subst 10471 6 9260 9277 10473
subst 10450 10256 10456 10470 10474
subst 10457 7 10456 10475 10473
+ 5 273
+ 17 9260
= 10478 1
+ 17 273
= 10480 10466
+ 122 8
+ 5 123
= 10482 10483
all 10484
spec 34 5 1174
spec 10485 51 10486
spec 10481 1 10487
subst 10479 10257 10456 10464 10488
= 10167 25
subst 10490 203 273 9325 10172
subst 10448 10477 10456 10489 10491
subst 10448 10456 7 10476 10492
subst 10448 7 7918 10455 10493
mp 10435 10447 10494
mp 10154 10434 10495
mp 89 1174 10496
intro 10497
gen 10498
mp 189 1174 10499
intro 10500
dne 10501
intro 10502
gen 10503
mp 192 10432 10504
intro 10505
spec 6860 1 1174
+ 285 5
= 10508 203
= 1 145
refl 25
law 10511
subst 10510 25 5 1174 10512
subst 347 5 25 10513 4482
= 10508 1
+ 51 42
s 25
s 145
= 1 10518
= 10518 1
+ 42 51
+ 8351 51
= 10522 1
+ 1 9941
= 10477 10257
spec 34 1 1174
spec 33 51 10526
spec 10525 17 10527
+ 1 9202
+ 5 9226
= 10530 8
spec 8384 51 8385
refl 10529
law 10533
subst 10531 9202 9941 10532 10534
+ 8351 1
= 10536 10483
spec 22 17 9950
spec 10537 51 10538
subst 10523 10529 10524 10535 10539
subst 10523 10524 10516 10528 10540
s 42
= 1 10522
+ 42 0
s 10544
+ 8351 0
s 10546
= 10547 203
add0 42
law 10549
refl 10545
law 10551
subst 10548 10544 42 10550 10552
addS 42 0
law 10554
subst 10523 10545 10542 10553 10555
refl 10521
law 10557
subst 10543 10521 10542 10556 10558
= 10518 203
refl 10517
law 10561
subst 10560 25 42 8386 10562
subst 10520 10542 10521 10559 10563
subst 10520 10521 10516 10541 10564
subst 10519 10517 10516 10565 10562
+ 10249 5
= 10567 1
+ 51 145
= 10569 273
refl 10466
law 10571
subst 10570 25 42 8386 10572
= 10250 10231
spec 10259 17 10260
spec 10574 1 10575
subst 10568 10466 10516 10573 10576
= 10508 13
= 285 1
= 1 9226
= 9226 1
= 10269 203
refl 9266
law 10583
subst 10582 4471 17 4473 10584
addS 17 0
law 10586
subst 10581 9266 178 10585 10587
refl 9202
law 10589
subst 10580 9202 178 10588 10590
subst 10579 9202 9941 10532 10591
refl 179
law 10593
subst 10578 178 9941 10592 10594
subst 10515 10465 10516 10577 10595
subst 10515 10516 10517 10566 10596
subst 10509 25 5 10514 10597
mp 180 10507 10598
intro 10599
mp 6862 1174 10600
intro 10601
gen 10602
mp 117 1174 10603
intro 10604
dne 10605
intro 10606
gen 10607
gen 10608
mp 186 10506 10609
intro 10610
spec 140 1 1174
+ 123 5
= 10613 18
= 8841 123
= 8715 122
imp 10615 10616
+ 4318 1
= 10618 8
= 4318 5
imp 10619 10620
all 10621
spec 40 123 1174
spec 10622 17 10623
spec 10617 5 10624
+ 8715 17
= 10626 1
+ 1 8351
+ 143 5
= 1 10629
= 10629 1
+ 8634 5
= 10632 1
+ 5 8383
spec 10485 1 10486
spec 32 122 10635
+ 17 8715
= 10637 25
refl 10483
law 10639
subst 10638 123 8383 10032 10640
+ 8634 1
+ 17 138
= 10642 10643
= 169 10482
all 10645
spec 23 5 1174
spec 10646 122 10647
spec 10644 1 10648
subst 10633 10483 10634 10641 10649
subst 10633 10634 10628 10636 10650
= 10629 13
refl 169
law 10653
subst 10652 145 8351 8659 10654
subst 10631 10536 10628 10651 10655
subst 10630 169 10628 10656 10654
+ 8383 5
+ 9940 17
= 10659 1
+ 1 145
+ 5 143
= 10662 8
refl 10661
law 10664
subst 10663 145 8351 8659 10665
+ 9940 1
= 10667 10090
spec 22 122 9950
spec 10668 5 10669
subst 10660 10661 10628 10666 10670
= 10626 42
refl 10613
law 10673
subst 10672 123 8383 10032 10674
subst 10627 10658 10628 10671 10675
subst 10627 10628 169 10657 10676
subst 10627 169 18 1174 10677
mp 10614 10625 10678
mp 124 10612 10679
intro 10680
mp 142 1174 10681
intro 10682
gen 10683
mp 172 1174 10684
intro 10685
dne 10686
intro 10687
gen 10688
gen 10689
gen 10690
mp 177 10611 10691
intro 10692
+ 2142 1
= 10694 156
imp 10695 89
all 10696
imp 10697 89
* 733 137
+ 10699 1
= 10700 2142
imp 10701 89
all 10702
imp 10703 89
+ 1100 477
+ 2142 10705
= 10706 156
spec 10702 10705 1174
+ 752 64
+ 10699 10709
= 10710 1219
+ 733 17
= 1 10712
refl 8851
law 10714
subst 10713 8851 137 1174 10715
subst 6395 137 8851 10716 6988
* 10712 5
+ 752 10718
+ 10699 10719
* 10712 1
= 10720 10721
= 1 8715
refl 123
law 10724
subst 10723 123 17 1174 10725
subst 323 17 123 10726 4500
= 10720 1
+ 1100 1123
+ 2160 10729
+ 64 10730
* 8851 123
* 10712 8715
= 1 10733
= 10733 1
+ 5 441
* 10736 8383
+ 17 733
* 10738 9940
= 10739 1
+ 64 1100
+ 2160 1123
+ 10741 10742
+ 1093 752
+ 8113 1134
+ 10744 10745
= 10746 1
+ 1100 10742
+ 64 10748
+ 752 10745
+ 1093 10750
= 10751 9874
+ 8113 1
+ 752 10753
+ 8113 10054
= 10754 10755
spec 10061 2160 10062
spec 10756 1123 10757
refl 10749
law 10759
subst 10752 10748 10730 10758 10760
+ 10744 1
= 10762 10055
+ 757 5
+ 10764 1
+ 757 8
= 10765 10766
all 10767
spec 23 64 1174
spec 10768 1100 10769
spec 10763 10742 10770
subst 10747 10749 10731 10761 10771
* 5 8383
* 441 8383
+ 10773 10774
* 17 9940
* 733 9940
+ 10776 10777
= 10778 1
+ 10741 10774
+ 10744 10777
= 10781 10762
= 10777 1
+ 444 2142
+ 1621 10699
= 10785 1
+ 2160 2142
+ 8113 10699
= 10788 10753
spec 3010 122 3011
refl 10787
law 10791
subst 10789 2142 1123 10790 10792
+ 1 10699
= 10785 10794
spec 3010 1 3011
refl 10784
law 10797
subst 10795 444 2160 10796 10798
subst 10786 10787 10742 10793 10799
spec 9118 1 9119
spec 4556 122 10801
subst 10783 10784 10742 10800 10802
refl 10780
law 10804
subst 10782 10774 10742 10803 10805
+ 1 10777
= 10778 10807
= 10776 1
+ 59 1100
+ 69 752
+ 1 752
= 10811 10812
= 70 2901
spec 66 5 1174
spec 10814 1 10815
refl 10810
law 10817
subst 10813 59 64 10816 10818
spec 2921 1 2922
spec 72 122 10820
subst 10809 10810 10741 10819 10821
refl 10775
law 10823
subst 10808 10773 10741 10822 10824
subst 10779 10780 10743 10806 10825
* 10738 1
+ 70 1539
= 10827 10828
* 145 1
+ 241 59
= 10830 10831
all 10832
spec 80 5 1174
spec 10833 441 10834
spec 10829 8383 10835
subst 10740 10775 10743 10826 10836
subst 10740 10743 10731 10772 10837
* 10736 123
* 10738 8715
= 10840 10827
refl 10839
law 10842
subst 10841 123 8383 10032 10843
* 1 8715
= 10733 10845
spec 8452 5 8453
refl 10732
law 10848
subst 10846 8851 10736 10847 10849
subst 10735 10839 10737 10844 10850
subst 10735 10737 10731 10838 10851
subst 10734 10732 10731 10852 10849
+ 2160 1100
+ 64 10854
+ 1123 10855
+ 8113 752
+ 1093 10857
+ 1134 10858
= 10859 1
+ 1123 10854
+ 64 10861
+ 1134 10857
+ 1093 10863
= 10864 9874
= 10863 1
+ 1123 1100
+ 2160 10867
+ 1134 752
+ 8113 10869
= 10870 10753
+ 1134 1
+ 1 1134
= 10872 10873
spec 15 1123 1174
spec 10874 1100 10875
refl 10868
law 10877
subst 10871 10867 10729 10876 10878
+ 1134 10753
+ 8113 10872
= 10880 10881
+ 2237 8
+ 2237 1
+ 5 10884
= 10883 10885
all 10886
spec 34 1123 1174
spec 10887 2160 10888
spec 10882 1100 10889
subst 10866 10868 10730 10879 10890
refl 10862
law 10892
subst 10865 10861 10730 10891 10893
+ 1134 9874
+ 1093 10872
= 10895 10896
spec 10887 64 10888
spec 10897 10854 10898
subst 10860 10862 10731 10894 10899
* 8851 1
+ 1100 10901
+ 1123 10902
+ 1134 10719
= 10904 10872
= 10719 1
+ 64 2160
+ 1100 10907
+ 1093 8113
+ 752 10909
= 10910 1
+ 1100 2160
+ 64 10912
+ 752 8113
+ 1093 10914
= 10915 9874
= 10054 10812
spec 15 1100 1174
spec 10917 2160 10918
refl 10913
law 10920
subst 10916 10912 10854 10919 10921
spec 10056 2160 10063
subst 10911 10913 10855 10922 10923
= 10719 10054
= 10718 1
* 10736 1
* 10738 5
= 10928 1
+ 59 444
+ 69 1621
= 10931 1
+ 64 444
+ 1093 1621
= 10934 9874
refl 10933
law 10936
subst 10935 444 2160 10796 10937
= 10931 9089
refl 10930
law 10940
subst 10939 59 64 10816 10941
subst 10932 10933 10907 10938 10942
spec 10829 1 10835
subst 10929 10930 10907 10943 10944
= 10718 64
refl 10901
law 10947
subst 10946 8851 10736 10847 10948
subst 10926 10927 10907 10945 10949
refl 10902
law 10951
subst 10925 10901 10907 10950 10952
subst 10906 10908 10855 10924 10953
refl 10903
law 10955
subst 10905 10902 10855 10954 10956
+ 1 10719
= 10720 10958
+ 2142 10902
refl 10960
law 10961
subst 10959 2142 1123 10790 10962
subst 10728 10903 10856 10957 10963
subst 10728 10856 10731 10900 10964
subst 10728 10731 10732 10853 10965
subst 10722 123 17 10727 10966
subst 10711 8851 137 10717 10967
mp 10707 10708 10968
intro 10969
mp 10704 1174 10970
intro 10971
gen 10972
mp 126 1174 10973
intro 10974
dne 10975
mp 10698 1174 10976
intro 10977
gen 10978
mp 141 1174 10979
intro 10980
dne 10981
intro 10982
intro 10983
gen 10984
gen 10985
gen 10986
gen 10987
mp 168 10693 10988
intro 10989
+ 917 1
= 10991 143
imp 10992 89
all 10993
imp 10994 89
+ 915 1
= 10996 917
imp 10997 89
all 10998
imp 10999 89
+ 917 8
= 11001 143
spec 10998 8 1174
+ 915 18
= 11004 8383
+ 10712 1
= 11004 11006
= 11004 1
+ 122 441
+ 5 11009
+ 1 11010
+ 8851 123
+ 10712 8715
= 1 11013
= 11013 1
+ 10736 8383
+ 10738 9940
= 11017 1
+ 1 11009
+ 5 11019
spec 32 11009 10635
+ 441 8383
+ 5 11022
+ 733 9940
+ 17 11024
= 11025 25
= 11024 1
+ 1 917
+ 5 915
= 11029 8
spec 8452 122 8453
refl 11028
law 11032
subst 11030 917 11009 11031 11033
+ 925 8
+ 5 3030
= 11035 11036
all 11037
spec 34 441 1174
spec 11038 1 11039
spec 8342 122 11040
subst 11027 11028 11019 11034 11041
refl 11023
law 11043
subst 11026 11022 11019 11042 11044
+ 10738 1
+ 17 6845
= 11046 11047
spec 10646 441 10647
spec 11048 8383 11049
subst 11018 11023 11020 11045 11050
subst 11018 11020 11011 11021 11051
+ 10736 123
+ 10738 8715
= 11054 11046
refl 11053
law 11056
subst 11055 123 8383 10032 11057
+ 1 8715
= 11013 11059
refl 11012
law 11061
subst 11060 8851 10736 10847 11062
subst 11015 11053 11016 11058 11063
subst 11015 11016 11011 11052 11064
subst 11014 11012 11011 11065 11062
+ 11009 13
+ 137 733
+ 11068 8789
= 11069 1
+ 1 10736
+ 122 11071
+ 5 10738
+ 137 11073
= 11074 1
+ 122 10736
+ 1 11076
+ 137 10738
+ 5 11078
= 11079 8
+ 137 25
= 11081 10643
spec 10095 5 10096
spec 11082 441 11083
refl 11077
law 11085
subst 11080 11076 11010 11084 11086
spec 10091 10736 10097
subst 11075 11077 11011 11087 11088
+ 441 13
+ 122 11090
+ 733 8789
+ 137 11092
= 11093 138
= 11092 1
+ 1 8851
+ 5 10712
= 11097 8
refl 11096
law 11099
subst 11098 8851 10736 10847 11100
spec 8342 5 11040
subst 11095 11096 11071 11101 11102
refl 11091
law 11104
subst 11094 11090 11071 11103 11105
+ 11068 1
+ 137 6845
= 11107 11108
= 8852 10092
all 11110
spec 23 122 1174
spec 11111 441 11112
spec 11109 13 11113
subst 11070 11091 11072 11106 11114
subst 11070 11072 11011 11089 11115
+ 11009 8
+ 11068 18
= 11118 11107
refl 11117
law 11120
subst 11119 8 13 8811 11121
+ 1 18
= 11004 11123
refl 11001
law 11125
subst 11124 917 11009 11031 11126
subst 11008 11117 11067 11122 11127
subst 11008 11067 11011 11116 11128
subst 11008 11011 11012 11066 11129
subst 11007 123 17 10727 11130
subst 11005 8851 137 10717 11131
mp 11002 11003 11132
intro 11133
mp 11000 1174 11134
intro 11135
gen 11136
mp 126 1174 11137
intro 11138
dne 11139
mp 10995 1174 11140
intro 11141
gen 11142
mp 141 1174 11143
intro 11144
dne 11145
intro 11146
intro 11147
gen 11148
gen 11149
gen 11150
gen 11151
mp 155 10990 11152
intro 11153
= 10089 17
spec 5049 8 1174
+ 441 18
= 11157 1
= 11157 13
= 1 4318
refl 8715
law 11161
subst 11160 8715 122 1174 11162
subst 4745 122 8715 11163 4747
+ 1 9940
+ 4318 5
= 1 11166
= 11166 1
+ 17 441
+ 11169 5
= 11170 1
+ 5 3718
spec 32 137 10635
+ 17 8851
= 11174 25
spec 8105 1 8106
refl 10090
law 11177
subst 11175 138 3718 11176 11178
+ 11169 1
+ 17 4923
= 11180 11181
spec 10646 137 10647
spec 11182 1 11183
subst 11171 10090 11172 11179 11184
subst 11171 11172 11165 11173 11185
= 11166 13
spec 8105 5 8106
refl 8841
law 11189
subst 11187 8715 9940 11188 11190
subst 11168 10667 11165 11186 11191
subst 11167 8841 11165 11192 11190
+ 137 13
+ 441 8789
= 11195 1
+ 5 4318
= 11197 8
refl 11059
law 11199
subst 11198 8715 9940 11188 11200
spec 8343 1 8344
spec 10094 5 11202
subst 11196 11059 11165 11201 11203
= 11157 4923
refl 10089
law 11206
subst 11205 8 13 8811 11207
subst 11158 11194 11165 11204 11208
subst 11158 11165 8841 11193 11209
subst 11159 8715 122 11164 11210
subst 11158 123 17 10727 11211
mp 11155 11156 11212
intro 11213
mp 5051 1174 11214
intro 11215
gen 11216
mp 126 1174 11217
intro 11218
dne 11219
mp 5004 1174 11220
intro 11221
gen 11222
mp 126 1174 11223
intro 11224
dne 11225
intro 11226
intro 11227
gen 11228
gen 11229
gen 11230
mp 136 11154 11231
intro 11232
= 7918 1
spec 116 0 1174
= 4471 1
subst 11236 5 1 1174 7920
mp 11234 11235 11237
intro 11238
intro 11239
gen 11240
gen 11241
mp 121 11233 11242
intro 11243
spec 110 1 1174
mp 3 11245 6532
intro 11246
gen 11247
mp 113 11244 11248
intro 11249
= 9313 1
spec 105 0 1174
mp 11251 11252 9317
intro 11253
gen 11254
mp 108 11250 11255
intro 11256
* 1 0
= 11258 0
spec 100 0 1174
mul0 1
law 11261
mp 11259 11260 11262
intro 11263
gen 11264
mp 103 11257 11265
intro 11266
spec 95 1 1174
spec 56 1 1174
mp 56 11268 11269
intro 11270
gen 11271
mp 98 11267 11272
intro 11273
spec 90 51 1174
mp 53 11275 10003
intro 11276
gen 11277
mp 93 11274 11278
intro 11279
* 69 203
* 17 231
= 11281 11282
imp 84 11283
all 11284
* 59 0
* 5 11258
= 11286 11287
ind 84
* 69 0
= 11290 1
= 4954 70
= 1 7493
refl 11258
law 11294
subst 11293 11258 0 11262 11295
refl 7493
law 11297
subst 11292 0 11258 11296 11298
= 1 4954
mul0 5
law 11301
subst 11300 7493 0 11302 11298
subst 4584 7493 11287 11299 11303
mul0 59
law 11305
subst 11291 0 11287 11304 11306
mp 11288 11289 11307
* 544 6
= 11309 1
+ 82 69
* 544 5
+ 11312 544
= 11313 1
+ 83 69
+ 1189 544
= 11316 1
+ 59 5
* 17 11318
+ 69 17
* 122 11320
= 11321 241
= 1 9914
mulS 5 1
law 11324
refl 231
law 11326
subst 11323 231 11318 11325 11327
refl 11319
law 11329
subst 11322 11318 231 11328 11330
= 1 11321
* 122 308
+ 1189 241
= 11333 11334
spec 4027 59 4028
spec 11335 5 11336
subst 11332 11319 11315 11337 11330
subst 11317 11319 11282 11331 11338
+ 1 544
= 11313 11340
refl 11311
law 11342
subst 11341 82 83 1174 11343
subst 11314 11315 11282 11339 11344
mulS 69 1
law 11346
subst 11310 11311 11282 11345 11347
intro 11348
gen 11349
mp 11285 11308 11350
gen 11351
gen 11352
mp 87 11280 11353
intro 11354
* 899 5
= 11356 1
* 1 18
* 5 899
= 11359 1
+ 2901 64
+ 1100 1093
= 11362 1
+ 70 64
+ 158 1093
= 11365 4900
spec 66 1 1174
spec 65 5 11367
refl 11364
law 11369
subst 11366 64 59 11368 11370
= 11362 10001
spec 65 17 11367
refl 11361
law 11374
subst 11372 2901 70 11373 11375
subst 11363 11364 77 11371 11376
* 5 123
+ 1100 59
= 11378 11379
spec 73 17 10010
spec 11380 5 11381
subst 11360 11361 77 11377 11382
* 899 1
* 1 899
= 11384 11385
spec 66 18 1174
spec 11386 1 11387
subst 11357 11358 77 11383 11388
gen 11389
gen 11390
gen 11391
mp 81 11355 11392
intro 11393
* 17 10152
+ 69 230
= 11395 11396
imp 72 11397
all 11398
* 5 9313
+ 59 7493
= 11400 11401
ind 72
* 17 7918
= 11404 1
= 69 1
+ 59 0
+ 69 0
= 11408 308
refl 11407
law 11410
subst 11409 0 7493 11303 11411
= 1 11408
add0 59
law 11414
subst 11413 11407 59 11415 11411
subst 11406 11407 11401 11412 11416
= 11404 70
refl 11400
law 11419
subst 11418 9313 1 9317 11420
subst 11405 59 11401 11417 11421
mp 11402 11403 11422
* 122 10167
= 11424 1
* 17 9
* 122 10165
= 11427 1
+ 68 17
* 122 18
+ 11430 122
= 11431 1
+ 71 17
+ 544 158
+ 11434 122
= 11435 1
+ 70 17
+ 69 11437
+ 158 122
+ 544 11439
= 11440 545
mulS 17 1
law 11442
subst 9829 230 11437 11443 9831
refl 11438
law 11445
subst 11441 11437 230 11444 11446
+ 11434 1
+ 544 4900
= 11448 11449
+ 6589 1
+ 602 8
= 11451 11452
all 11453
spec 23 69 1174
spec 11454 70 11455
spec 11450 17 11456
subst 11436 11438 11396 11447 11457
= 11431 8383
refl 11429
law 11460
subst 11459 68 71 1174 11461
subst 11432 11433 11396 11458 11462
mulS 17 8
law 11464
subst 11428 11429 11396 11463 11465
= 11424 241
refl 11395
law 11468
subst 11467 10152 9 10170 11469
subst 11425 11426 11396 11466 11470
intro 11471
gen 11472
mp 11399 11423 11473
gen 11474
gen 11475
mp 75 11394 11476
intro 11477
* 203 5
= 231 11479
imp 65 11480
all 11481
= 11258 48
ind 65
= 7493 1
subst 4885 48 0 4883 4887
subst 11485 0 48 11486 11262
mp 11483 11484 11487
= 9914 1
= 11320 1
+ 64 5
* 6 17
= 1 11492
spec 62 1 1174
spec 61 5 11494
refl 11479
law 11496
subst 11493 11479 11491 11495 11497
= 11320 42
refl 11318
law 11500
subst 11499 59 64 1174 11501
subst 11490 11491 11479 11498 11502
subst 11489 11318 11479 11503 11325
intro 11504
gen 11505
mp 11482 11488 11506
gen 11507
mp 67 11478 11508
intro 11509
* 6 203
+ 231 203
= 11511 11512
imp 61 11513
all 11514
+ 11258 0
= 9562 11516
ind 61
= 9566 1
+ 7493 0
= 1 11520
add0 11258
law 11522
refl 11516
law 11524
subst 11521 11516 11258 11523 11525
subst 4584 11258 11516 11526 11296
subst 11519 0 11516 11527 9570
mp 11517 11518 11528
* 178 6
= 11530 1
+ 6875 178
= 11532 1
+ 60 6
+ 69 5
+ 11535 178
= 11536 1
+ 60 5
s 11538
+ 11535 17
s 11540
= 11541 1
+ 11318 1
s 11543
+ 11320 5
s 11545
= 11546 1
+ 11318 203
+ 11320 6
= 11549 10436
refl 11548
law 11551
subst 11550 11318 231 11328 11552
= 1 11549
addS 11318 1
law 11555
subst 11554 11548 11544 11556 11552
subst 11547 11548 11512 11553 11557
= 11541 203
+ 11535 1
+ 308 5
= 11560 11561
+ 6523 1
+ 545 5
= 11563 11564
all 11565
spec 29 59 1174
spec 11566 1 11567
spec 11562 5 11568
refl 11539
law 11570
subst 11559 11538 11543 11569 11571
subst 11542 11544 11512 11558 11572
addS 60 5
law 11574
subst 11537 11539 11512 11573 11575
= 11532 10440
subst 11577 58 60 1174 9697
subst 11533 11534 11512 11576 11578
mulS 6 1
law 11580
subst 11531 9695 11512 11579 11581
intro 11582
gen 11583
mp 11515 11529 11584
gen 11585
mp 63 11510 11586
intro 11587
* 51 203
= 11589 203
imp 56 11590
all 11591
* 51 0
= 11593 0
ind 56
mul0 51
law 11596
mp 11594 11595 11597
* 51 6
= 11599 1
+ 55 51
* 51 5
+ 11602 51
= 11603 1
+ 55 0
s 11605
+ 11602 0
s 11607
= 11608 1
s 55
s 11602
= 11611 203
refl 11610
law 11613
subst 11612 55 1 1174 11614
= 11608 203
add0 55
law 11617
refl 11606
law 11619
subst 11616 11605 55 11618 11620
subst 11609 11610 203 11615 11621
addS 55 0
law 11623
subst 11604 11606 203 11622 11624
mulS 51 1
law 11626
subst 11600 11601 203 11625 11627
intro 11628
gen 11629
mp 11592 11598 11630
mp 57 11588 11631
intro 11632
= 5008 1
+ 11258 1
+ 7493 5
= 11636 1
= 11636 13
refl 11635
law 11639
subst 11638 11258 0 11262 11640
subst 11637 2 1 6532 11641
mulS 1 0
law 11643
subst 11634 11635 1 11642 11644
gen 11645
mp 54 11633 11646
intro 11647
* 0 203
= 11649 0
imp 49 11650
all 11651
* 0 0
= 11653 0
ind 49
mul0 0
law 11656
mp 11654 11655 11657
* 0 6
= 11659 1
+ 48 0
+ 4884 0
= 11662 1
add0 48
law 11664
subst 11663 48 0 1174 11665
mulS 0 1
law 11667
subst 11660 11661 0 11666 11668
intro 11669
gen 11670
mp 11652 11658 11671
mp 50 11648 11672
intro 11673
= 123 25
imp 11675 9838
= 138 8
imp 11677 6608
all 11678
spec 40 17 1174
spec 11679 5 11680
spec 11676 1 11681
= 145 1
= 8351 1
spec 14 5 9307
subst 11684 13 8 11685 1174
subst 11683 42 8 11686 8386
mp 36 11682 11687
intro 11688
gen 11689
gen 11690
gen 11691
mp 47 11674 11692
intro 11693
+ 17 203
= 11695 10152
imp 11696 37
imp 38 11697
all 11698
= 7918 9313
imp 11700 114
ind 38
subst 11236 9313 1 9317 1174
subst 618 7918 1 11703 10454
intro 11704
mp 11701 11702 11705
= 10517 9
inj 25 8
law 11708
+ 122 6
= 11710 1
subst 11711 10152 9 10170 1174
= 1 11710
addS 17 1
law 11714
refl 11695
law 11716
subst 11713 11695 10517 11715 11717
subst 10520 11695 9 11712 11718
mp 11707 11709 11719
mp 36 1174 11720
intro 11721
intro 11722
gen 11723
mp 11699 11706 11724
gen 11725
gen 11726
mp 41 11694 11727
intro 11728
+ 122 18
= 11730 1
+ 899 5
= 11732 1
+ 8789 1
+ 8900 1
+ 17 123
= 11735 11736
spec 10646 17 10647
spec 11737 1 11738
= 11732 13
spec 8384 5 8385
refl 19
law 11742
subst 11740 18 8789 11741 11743
subst 11733 11734 31 11739 11744
= 1 11732
+ 899 1
+ 122 25
= 11747 11748
= 8841 10089
all 11750
spec 23 17 1174
spec 11751 5 11752
spec 11749 1 11753
subst 11746 19 20 11754 11743
subst 11731 19 31 11745 11755
gen 11756
gen 11757
gen 11758
mp 35 11729 11759
intro 11760
+ 17 13
+ 145 17
= 1 11763
spec 11751 1 11752
spec 10645 5 11765
refl 26
law 11767
subst 11764 26 11762 11766 11768
= 11730 123
refl 20
law 11771
subst 11770 8 13 8811 11772
subst 11731 11762 26 11769 11773
subst 11733 20 26 11774 11754
gen 11775
gen 11776
gen 11777
mp 30 11761 11778
intro 11779
+ 18 203
+ 17 10152
= 11781 11782
imp 21 11783
all 11784
+ 8 0
+ 5 9313
= 11786 11787
ind 21
+ 18 0
= 11790 1
= 18 25
= 1 7918
refl 9313
law 11794
subst 11793 9313 1 9317 11795
refl 8
law 11797
subst 11792 1 9313 11796 11798
add0 8
law 11800
subst 11791 8 11787 11799 11801
mp 11788 11789 11802
+ 899 6
= 11804 1
s 19
s 11732
= 11807 1
s 20
s 11730
= 11810 1
+ 17 9
+ 122 10165
= 11813 123
refl 11812
law 11815
subst 11814 9 10152 10173 11816
= 1 11813
addS 17 8
law 11819
subst 11818 11812 11809 11820 11816
subst 11811 11812 11782 11817 11821
= 11807 203
refl 11806
law 11824
subst 11823 19 20 1174 11825
subst 11808 11809 11782 11822 11826
addS 18 1
law 11828
subst 11805 11806 11782 11827 11829
intro 11830
gen 11831
mp 11785 11803 11832
gen 11833
gen 11834
mp 24 11780 11835
intro 11836
+ 203 5
= 10152 11838
imp 14 11839
all 11840
= 9313 2
ind 14
= 1 4504
refl 2
law 11845
subst 11844 2 1 6532 11846
subst 11234 1 2 11847 9317
mp 11842 11843 11848
s 13
+ 6 17
= 1 11851
spec 11 1 1174
spec 10 5 11853
refl 11838
law 11855
subst 11852 11838 11850 11854 11856
= 10165 203
refl 9
law 11859
subst 11858 8 13 1174 11860
subst 10166 11850 11838 11857 11861
subst 10448 9 11838 11862 10170
intro 11863
gen 11864
mp 11841 11849 11865
gen 11866
mp 16 11837 11867
intro 11868
+ 6 203
s 10152
= 11870 11871
imp 10 11872
all 11873
+ 203 0
= 11875 9314
ind 10
+ 6 0
= 11878 1
subst 10389 1 9313 11796 10411
add0 203
law 11881
subst 11879 203 9314 11880 11882
mp 11876 11877 11883
+ 178 6
= 11885 1
s 7
s 10449
= 11888 1
s 9
s 10165
= 11891 203
refl 11890
law 11893
subst 11892 9 10152 10173 11894
= 11888 203
refl 11887
law 11897
subst 11896 7 9 1174 11898
subst 11889 11890 11871 11895 11899
addS 6 1
law 11901
subst 11886 11887 11871 11900 11902
intro 11903
gen 11904
mp 11874 11884 11905
gen 11906
mp 12 11869 11907
intro 11908
+ 0 203
= 11910 203
imp 3 11911
all 11912
+ 0 0
= 11914 0
ind 3
add0 0
law 11917
mp 11915 11916 11918
+ 0 6
= 11920 1
s 2
s 4504
= 11923 203
refl 11922
law 11925
subst 11924 2 1 1174 11926
addS 0 1
law 11928
subst 11921 11922 203 11927 11929
intro 11930
gen 11931
mp 11913 11919 11932
mp 4 11909 11933"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 11
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 11 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n0 + n1)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n2 + n3)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → (n12 = (Nat.succ 0))))) → (((((∀ n12 : Nat, (((n8 * n12) = n6) → False)) → False) → (((((∀ n12 : Nat, (((n8 * n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = (n9 * n7)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n9 * n7)) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n4 + n5))) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n4 + n5))) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = (n8 * n11)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n0 + n1))) → ((∃ n13 : Nat, ((n12 * n13) = n6)) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n2 + n3))) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (n12 = (Nat.succ 0))))) → (((∃ n12 : Nat, ((n8 * n12) = n6)) ∧ ((∃ n12 : Nat, ((n8 * n12) = n7)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n6)) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (∃ n13 : Nat, ((n12 * n13) = n8))))))) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = n8)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = n8)) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = (n9 * n7))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = (n9 * n7))) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n4 + n5)))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n9 * n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n4 + n5)))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n9 * n7)))) → (∃ n13 : Nat, ((n12 * n13) = (n8 * n11)))))))))))))))))))))))))))))))) :=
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
