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
  peanis_table% "v n8
v n7
* 0 1
z
= 2 3
v n6
v n5
* 5 6
= 7 3
v n4
v n3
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
+ 1 5
* 26 10
= 25 27
bot
imp 28 29
all 30
imp 31 29
+ 6 9
= 25 33
imp 34 29
all 35
imp 36 29
v n9
+ 38 0
* 39 15
= 25 40
imp 41 29
all 42
imp 43 29
imp 37 44
imp 32 45
imp 23 46
imp 12 47
imp 8 48
imp 4 49
all 50
all 51
all 52
all 53
all 54
all 55
all 56
all 57
all 58"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
* 124 17
+ 130 1
* 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
+ 109 5
+ 143 1
= 144 18
imp 145 86
all 146
imp 147 86
imp 148 114
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 86
all 156
imp 157 86
imp 105 158
all 159
all 160
= 7 5
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
= 154 5
imp 168 86
all 169
imp 170 86
imp 101 86
imp 171 172
all 173
all 174
= 1 0
imp 176 86
s 1
= 5 178
imp 179 86
all 180
imp 181 86
imp 177 182
all 183
imp 105 86
= 8 17
imp 186 86
all 187
imp 188 86
imp 185 189
all 190
all 191
imp 172 171
imp 105 193
all 194
all 195
imp 189 101
imp 105 197
all 198
all 199
+ 51 1
= 201 17
imp 202 86
all 203
imp 204 86
= 201 5
imp 206 86
all 207
imp 208 86
= 201 66
imp 210 86
all 211
imp 212 86
imp 209 213
imp 205 214
all 215
all 216
= 5 0
imp 218 86
imp 219 176
imp 85 220
all 221
all 222
* 109 1
= 224 17
imp 225 86
all 226
imp 227 86
= 224 5
imp 229 86
all 230
imp 231 86
= 224 18
imp 233 86
all 234
imp 235 86
imp 232 236
imp 228 237
all 238
all 239
all 240
= 66 0
+ 109 17
= 56 243
imp 244 86
all 245
imp 246 86
= 56 109
imp 248 86
all 249
imp 250 86
= 56 17
imp 252 86
all 253
imp 254 86
imp 255 86
imp 251 256
imp 257 86
imp 247 258
imp 242 259
all 260
all 261
all 262
= 8 0
imp 264 86
all 265
imp 266 86
imp 267 176
all 268
imp 236 232
imp 228 270
all 271
all 272
all 273
imp 236 228
imp 232 275
all 276
all 277
all 278
v n6
v n5
* 280 281
= 282 0
* 124 109
= 284 0
+ 280 124
+ 286 5
+ 281 109
+ 288 17
= 287 289
+ 281 124
= 56 291
imp 292 86
all 293
imp 294 86
v n7
+ 296 280
= 56 297
imp 298 86
all 299
imp 300 86
imp 247 301
imp 295 302
imp 290 303
imp 242 304
imp 285 305
imp 283 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
= 67 5
imp 315 86
all 316
imp 317 86
v n8
* 319 5
* 296 5
+ 320 321
+ 319 296
* 323 5
v n9
* 325 17
* 319 17
+ 326 327
= 328 1
* 5 296
* 5 319
+ 330 331
+ 325 319
* 333 17
= 1 334
= 334 1
+ 296 319
* 337 5
+ 319 325
* 339 17
= 340 1
+ 321 320
+ 327 326
= 343 1
+ 330 320
* 17 319
+ 346 326
+ 346 1
= 347 348
* 325 1
* 1 325
= 350 351
hyp
spec 63 319 353
spec 352 5 354
refl 345
law 356
subst 349 320 331 355 357
+ 1 326
= 343 359
* 319 1
* 1 319
= 361 362
spec 63 296 353
spec 363 5 364
refl 342
law 366
subst 360 321 330 365 367
subst 344 345 332 358 368
* 339 1
+ 361 350
= 370 371
+ 325 5
* 373 1
+ 350 56
= 374 375
all 376
spec 77 296 353
spec 377 319 378
spec 372 5 379
subst 341 342 332 369 380
* 1 17
= 334 382
+ 325 1
+ 1 325
= 384 385
spec 15 319 353
spec 386 296 387
refl 324
law 389
subst 383 323 337 388 390
subst 336 338 332 381 391
subst 335 324 332 392 390
+ 331 330
* 17 325
+ 395 1
+ 1 395
= 396 397
spec 15 331 353
spec 398 330 399
+ 331 321
+ 395 327
= 402 396
refl 401
law 404
subst 403 321 330 365 405
+ 1 327
= 328 407
refl 322
law 409
subst 408 320 331 355 410
subst 329 401 394 406 411
subst 329 394 332 400 412
subst 329 332 324 393 413
* 296 109
* 280 109
+ 415 416
= 56 417
imp 418 86
all 419
imp 420 86
* 280 17
+ 320 422
+ 423 109
* 281 17
+ 321 425
+ 426 124
= 424 427
* 422 425
= 429 0
* 320 321
= 431 0
* 326 327
= 433 0
* 415 416
= 435 0
* 281 124
= 437 0
+ 326 415
+ 439 124
+ 327 416
+ 441 281
= 440 442
* 319 124
* 296 124
+ 444 445
= 56 446
imp 447 86
all 448
imp 449 86
+ 280 281
= 56 451
imp 452 86
all 453
imp 454 86
v n10
* 456 109
* 325 109
+ 457 458
= 56 459
imp 460 86
all 461
imp 462 86
imp 455 463
imp 450 464
imp 443 465
imp 438 466
imp 436 467
imp 434 468
* 457 458
= 470 0
* 444 445
= 472 0
* 280 5
= 474 0
+ 457 444
+ 476 5
+ 458 445
+ 478 280
= 477 479
* 325 281
* 319 281
+ 481 482
= 56 483
imp 484 86
all 485
imp 486 86
+ 296 17
= 56 488
imp 489 86
all 490
imp 491 86
v n11
* 493 124
* 456 124
+ 494 495
= 56 496
imp 497 86
all 498
imp 499 86
imp 492 500
imp 487 501
imp 480 502
imp 475 503
imp 473 504
imp 471 505
all 506
* 494 495
= 508 0
* 481 482
= 510 0
+ 494 481
+ 512 5
+ 495 482
+ 514 17
= 513 515
* 456 280
* 325 280
+ 517 518
= 56 519
imp 520 86
all 521
imp 522 86
v n12
* 524 281
* 493 281
+ 525 526
= 56 527
imp 528 86
all 529
imp 530 86
imp 247 531
imp 523 532
imp 516 533
imp 242 534
imp 511 535
imp 509 536
all 537
all 538
* 525 526
= 540 0
* 517 109
= 542 0
+ 525 517
+ 544 5
+ 526 109
+ 546 17
= 545 547
* 493 296
+ 549 124
= 56 550
imp 551 86
all 552
imp 553 86
v n13
* 555 280
* 524 280
+ 556 557
= 56 558
imp 559 86
all 560
imp 561 86
imp 247 562
imp 554 563
imp 548 564
imp 242 565
imp 543 566
imp 541 567
all 568
all 569
all 570
* 556 557
= 572 0
+ 556 124
+ 574 5
+ 557 109
+ 576 17
= 575 577
v n14
* 579 296
* 555 296
+ 580 581
= 56 582
imp 583 86
all 584
imp 585 86
imp 247 586
imp 295 587
imp 578 588
imp 242 589
imp 285 590
imp 573 591
all 592
all 593
all 594
all 595
* 580 281
= 597 0
+ 580 124
+ 599 5
= 600 289
v n15
* 602 319
+ 603 280
= 56 604
imp 605 86
all 606
imp 607 86
imp 247 608
imp 295 609
imp 601 610
imp 242 611
imp 285 612
imp 598 613
all 614
all 615
all 616
all 617
all 618
spec 313 320 353
spec 619 321 620
spec 596 422 621
spec 571 425 622
spec 539 124 623
spec 507 109 624
spec 469 1 625
= 433 1
* 319 296
* 5 5
* 628 629
* 325 319
* 17 17
* 631 632
= 633 1
* 0 629
spec 49 629 353
* 1 632
= 633 637
refl 630
law 639
subst 638 628 0 353 640
subst 634 635 0 636 641
* 296 319
* 5 643
* 5 644
= 1 633
* 643 629
* 319 325
* 648 632
= 649 1
* 5 331
* 296 651
* 17 395
* 319 653
= 654 1
* 296 331
* 5 656
* 319 395
* 17 658
= 659 67
= 658 1
* 330 319
* 346 1
* 17 361
= 663 664
* 132 1
* 109 56
= 666 667
all 668
spec 83 5 353
spec 669 296 670
spec 665 319 671
* 321 319
* 327 325
= 674 351
refl 673
law 676
subst 675 321 330 365 677
= 1 674
* 327 1
* 319 67
= 680 681
* 325 5
* 683 1
* 325 56
= 684 685
all 686
spec 83 296 353
spec 687 5 688
spec 682 319 689
subst 679 673 656 690 677
subst 661 673 662 678 691
subst 661 662 644 672 692
refl 657
law 694
subst 660 656 644 693 695
* 330 331
spec 665 331 671
* 321 331
* 327 395
* 1 395
= 700 701
refl 699
law 703
subst 702 321 330 365 704
= 1 700
spec 682 331 689
subst 706 699 652 707 704
subst 655 699 697 705 708
subst 655 697 657 698 709
subst 655 657 645 696 710
* 319 629
* 296 712
* 325 632
* 319 714
= 715 361
= 714 1
* 5 320
* 17 326
= 719 67
refl 718
law 721
subst 720 320 331 355 722
* 331 5
* 395 1
* 17 350
= 725 726
spec 669 319 670
spec 727 5 728
* 320 5
* 326 17
= 731 382
refl 730
law 733
subst 732 320 331 355 734
= 1 731
* 326 1
* 325 67
= 737 738
* 456 5
* 740 1
* 456 56
= 741 742
all 743
spec 83 319 353
spec 744 5 745
spec 739 5 746
subst 736 730 712 747 734
subst 717 730 724 735 748
subst 717 724 718 729 749
subst 717 718 651 723 750
refl 713
law 752
subst 716 712 651 751 753
* 648 1
* 319 350
= 755 756
spec 687 319 688
spec 757 629 758
subst 650 713 652 754 759
subst 650 652 645 711 760
spec 352 296 354
subst 638 628 643 762 640
subst 634 647 645 761 763
subst 646 630 645 764 640
* 331 330
* 395 346
= 767 1
* 319 330
* 5 769
* 325 346
* 17 771
= 772 67
= 771 1
* 5 628
* 17 631
= 776 67
refl 775
law 778
subst 777 628 643 762 779
* 331 296
spec 727 296 728
* 320 296
* 326 319
= 784 362
refl 783
law 786
subst 785 320 331 355 787
= 1 784
spec 739 296 746
subst 789 783 769 790 787
subst 774 783 781 788 791
subst 774 781 775 782 792
subst 774 775 644 780 793
refl 770
law 795
subst 773 769 644 794 796
spec 727 330 728
subst 768 770 645 797 798
* 331 321
* 395 327
= 801 725
refl 800
law 803
subst 802 321 330 365 804
* 1 327
= 433 806
refl 431
law 808
subst 807 320 331 355 809
subst 627 800 766 805 810
subst 627 766 645 799 811
subst 627 645 630 765 812
subst 627 630 0 642 813
mp 432 626 814
= 435 1
* 282 632
* 296 280
* 109 109
* 818 819
= 820 1
* 0 632
spec 49 632 353
* 1 819
= 820 824
refl 817
law 826
subst 825 282 0 353 827
subst 821 822 0 823 828
* 281 280
* 17 830
* 17 831
= 1 820
* 830 632
* 280 296
* 835 819
= 836 1
* 17 280
* 17 838
* 281 839
* 109 296
* 109 841
* 280 842
= 843 1
* 281 838
* 17 845
* 280 841
* 109 847
= 848 224
= 847 1
* 17 281
* 851 280
* 109 280
* 853 1
* 280 1
* 109 855
= 854 856
* 124 5
* 858 1
* 124 56
= 859 860
all 861
spec 83 17 353
spec 862 281 863
spec 857 280 864
* 425 280
* 416 296
* 1 296
= 867 868
* 1 280
= 855 870
spec 63 281 353
spec 871 17 872
refl 866
law 874
subst 869 425 851 873 875
= 1 867
* 416 1
* 280 224
= 878 879
* 321 1
* 296 56
= 881 882
all 883
spec 83 281 353
spec 884 17 885
spec 880 280 886
subst 877 866 845 887 875
subst 850 866 852 876 888
subst 850 852 831 865 889
refl 846
law 891
subst 849 845 831 890 892
* 851 838
spec 857 838 864
* 425 838
* 416 841
* 1 841
= 897 898
refl 896
law 900
subst 899 425 851 873 901
= 1 897
spec 880 838 886
subst 903 896 840 904 901
subst 844 896 894 902 905
subst 844 894 846 895 906
subst 844 846 832 893 907
* 280 632
* 281 909
* 296 819
* 280 911
= 912 855
= 911 1
* 17 422
* 109 415
= 916 224
* 296 1
= 918 868
spec 63 280 353
spec 919 17 920
refl 915
law 922
subst 917 422 838 921 923
* 838 17
* 841 1
* 109 918
= 926 927
spec 862 280 863
spec 928 17 929
* 422 17
* 415 109
* 1 109
= 932 933
refl 931
law 935
subst 934 422 838 921 936
= 1 932
* 415 1
* 296 224
= 939 940
* 320 1
* 319 56
= 942 943
all 944
spec 83 280 353
spec 945 17 946
spec 941 17 947
subst 938 931 909 948 936
subst 914 931 925 937 949
subst 914 925 915 930 950
subst 914 915 839 924 951
refl 910
law 953
subst 913 909 839 952 954
* 835 1
* 280 918
= 956 957
spec 884 280 885
spec 958 632 959
subst 837 910 840 955 960
subst 837 840 832 908 961
spec 919 281 920
subst 825 282 830 963 827
subst 821 834 832 962 964
subst 833 817 832 965 827
* 838 851
* 841 853
= 968 1
* 280 851
* 17 970
* 296 853
* 109 972
= 973 224
= 972 1
* 17 282
* 109 818
= 977 224
refl 976
law 979
subst 978 282 830 963 980
* 838 281
spec 928 281 929
* 422 281
* 415 280
= 985 870
refl 984
law 987
subst 986 422 838 921 988
= 1 985
spec 941 281 947
subst 990 984 970 991 988
subst 975 984 982 989 992
subst 975 982 976 983 993
subst 975 976 831 981 994
refl 971
law 996
subst 974 970 831 995 997
spec 928 851 929
subst 969 971 832 998 999
* 838 425
* 841 416
= 1002 926
refl 1001
law 1004
subst 1003 425 851 873 1005
* 1 416
= 435 1007
refl 429
law 1009
subst 1008 422 838 921 1010
subst 816 1001 967 1006 1011
subst 816 967 832 1000 1012
subst 816 832 817 966 1013
subst 816 817 0 829 1014
mp 430 815 1015
mp 285 1016 353
mp 428 1017 353
* 451 17
+ 422 425
* 297 109
= 1021 1
+ 851 838
= 1 417
= 417 1
+ 838 851
+ 841 1
+ 1 841
= 1027 1028
spec 15 838 353
spec 1029 851 1030
+ 838 425
+ 841 416
= 1033 1027
refl 1032
law 1035
subst 1034 425 851 873 1036
+ 1 416
= 417 1038
refl 1020
law 1040
subst 1039 422 838 921 1041
subst 1025 1032 1026 1037 1042
subst 1025 1026 1023 1031 1043
subst 1024 1020 1023 1044 1041
+ 281 280
* 1046 17
+ 280 296
* 1048 109
= 1049 1
+ 425 422
+ 416 415
= 1052 1
+ 851 422
+ 853 415
+ 853 1
= 1055 1056
refl 1054
law 1058
subst 1057 422 838 921 1059
+ 1 415
= 1052 1061
refl 1051
law 1063
subst 1062 425 851 873 1064
subst 1053 1054 1023 1060 1065
* 1048 1
+ 855 918
= 1067 1068
+ 296 5
* 1070 1
+ 918 56
= 1071 1072
all 1073
spec 77 281 353
spec 1074 280 1075
spec 1069 17 1076
subst 1050 1051 1023 1066 1077
= 1021 933
+ 296 1
+ 1 296
= 1080 1081
spec 15 280 353
spec 1082 281 1083
refl 1019
law 1085
subst 1079 451 1046 1084 1086
subst 1022 1047 1023 1078 1087
subst 1022 1023 1020 1045 1088
subst 318 1019 1020 1089 353
mp 421 1018 1090
mp 295 1091 353
subst 318 322 324 414 1092
intro 1093
intro 1094
intro 1095
intro 1096
intro 1097
intro 1098
gen 1099
gen 1100
gen 1101
gen 1102
gen 1103
gen 1104
gen 1105
gen 1106
gen 1107
intro 1108
= 280 0
imp 1110 86
= 281 0
= 56 280
imp 1113 86
all 1114
imp 1115 86
+ 286 109
= 56 1117
imp 1118 86
all 1119
imp 1120 86
+ 296 281
+ 1122 17
= 56 1123
imp 1124 86
all 1125
imp 1126 86
= 56 296
imp 1128 86
all 1129
imp 1130 86
= 67 319
imp 1132 86
all 1133
imp 1134 86
+ 319 5
= 67 1136
imp 1137 86
all 1138
imp 1139 86
imp 318 1140
imp 1135 1141
spec 240 1 353
spec 239 280 1143
spec 1142 281 1144
= 56 1122
imp 1146 86
all 1147
imp 1148 86
= 56 281
imp 1150 86
all 1151
imp 1152 86
imp 1140 1135
imp 318 1154
spec 278 1 353
spec 277 280 1156
spec 1155 124 1157
= 56 124
imp 1159 86
all 1160
imp 1161 86
imp 1162 86
imp 1153 1163
imp 1153 86
imp 1116 1165
imp 1166 86
imp 455 1167
imp 438 1168
imp 1131 256
imp 1170 86
imp 492 1171
imp 475 1172
all 1173
spec 262 124 353
spec 1174 109 1175
spec 1169 1 1176
mp 285 1177 353
mp 295 1178 353
mp 1153 353 353
intro 1180
intro 1181
mp 1164 1179 1182
intro 1183
dne 1184
mp 1153 1158 1185
+ 319 280
+ 1187 5
= 67 1188
imp 1189 86
all 1190
imp 1191 86
= 67 1187
imp 1193 86
all 1194
imp 1195 86
imp 1192 1196
imp 318 1197
spec 277 286 1156
spec 1198 5 1199
* 109 17
= 1201 0
+ 124 109
= 56 1203
imp 1204 86
all 1205
imp 1206 86
imp 251 86
imp 1162 1208
imp 1209 86
imp 1207 1210
imp 1202 1211
= 858 0
+ 281 17
= 56 1214
imp 1215 86
all 1216
imp 1217 86
imp 1153 256
imp 1219 86
imp 1218 1220
imp 1213 1221
all 1222
spec 262 17 353
spec 1223 5 1224
spec 1212 1 1225
mp 242 1226 353
mp 247 1227 353
mp 255 353 353
intro 1229
intro 1230
mp 257 1228 1231
intro 1232
dne 1233
mp 255 1200 1234
mp 1127 1235 353
mp 1149 1186 1236
mp 1131 1145 1237
mp 1116 1238 353
intro 1239
= 1 1123
refl 287
law 1242
subst 1241 287 289 353 1243
subst 318 289 287 1244 353
mp 1127 1240 1245
intro 1246
= 56 286
imp 1248 86
all 1249
imp 1250 86
= 67 1122
imp 1252 86
all 1253
imp 1254 86
+ 1122 5
= 67 1256
imp 1257 86
all 1258
imp 1259 86
imp 318 1260
imp 1255 1261
spec 239 288 1143
spec 1262 17 1263
= 67 296
imp 1265 86
all 1266
imp 1267 86
= 67 1070
imp 1269 86
all 1270
imp 1271 86
imp 318 1272
imp 1268 1273
spec 239 281 1143
spec 1274 109 1275
mp 1116 1276 353
mp 1162 353 353
intro 1278
intro 1279
mp 1164 1179 1280
intro 1281
dne 1282
mp 1162 1277 1283
mp 1251 1264 1284
mp 251 353 353
intro 1286
intro 1287
mp 257 1228 1288
intro 1289
dne 1290
mp 251 1285 1291
mp 1121 1247 1292
intro 1293
= 1 280
refl 281
law 1296
subst 1295 281 0 353 1297
spec 89 1 353
subst 318 0 281 1298 1299
mp 1116 1294 1300
intro 1301
= 918 0
= 296 0
imp 1304 86
imp 1305 176
imp 1303 1306
spec 222 280 353
spec 1307 281 1308
mp 283 1309 353
mp 1111 1310 353
mp 1112 1302 1311
mp 301 353 1312
intro 1313
mp 1131 1145 353
imp 1272 1268
imp 318 1316
spec 277 281 1156
spec 1317 109 1318
mp 1162 1319 1283
imp 1260 1255
imp 318 1321
spec 277 288 1156
spec 1322 17 1323
mp 251 1324 1291
mp 1121 1325 353
mp 1251 1320 1326
mp 1116 1315 1327
intro 1328
subst 318 287 289 353 353
mp 1121 1329 1330
intro 1331
imp 318 1192
imp 1196 1333
spec 239 286 1143
spec 1334 5 1335
spec 1142 124 1144
mp 1131 1337 353
mp 1153 1338 1185
mp 1149 1336 1339
mp 255 1340 1234
mp 1127 1332 1341
intro 1342
= 1 296
refl 280
law 1345
subst 1344 280 0 353 1346
subst 318 0 280 1347 1299
mp 1131 1343 1348
mp 301 353 1349
intro 1350
mp 1111 1314 1351
intro 1352
dne 1353
intro 1354
intro 1355
intro 1356
intro 1357
intro 1358
intro 1359
gen 1360
gen 1361
gen 1362
gen 1363
gen 1364
gen 1365
gen 1366
mp 314 1109 1367
intro 1368
+ 5 17
= 224 1370
imp 1371 86
all 1372
imp 1373 86
* 124 1
= 1375 17
imp 1376 86
all 1377
imp 1378 86
= 1375 18
imp 1380 86
all 1381
imp 1382 86
= 1375 5
imp 1384 86
all 1385
imp 1386 86
imp 1383 1387
imp 1379 1388
* 281 1
= 1390 17
imp 1391 86
all 1392
imp 1393 86
= 1390 18
imp 1395 86
all 1396
imp 1397 86
= 1390 5
imp 1399 86
all 1400
imp 1401 86
imp 1398 1402
imp 1394 1403
all 1404
spec 273 17 353
spec 1405 1 1406
spec 1389 5 1407
mp 232 1408 353
= 25 42
spec 15 5 353
spec 1410 1 1411
subst 1387 8 13 1412 353
mp 1374 1409 1413
intro 1414
intro 1415
gen 1416
gen 1417
gen 1418
mp 279 1369 1419
intro 1420
= 1375 243
imp 1422 86
all 1423
= 1390 109
imp 1425 86
all 1426
imp 1427 86
+ 1203 1
= 1429 124
imp 1430 86
all 1431
imp 1432 86
= 17 0
= 855 5
imp 1435 86
all 1436
imp 1437 86
= 1 109
refl 17
law 1440
subst 1439 17 0 353 1441
spec 89 124 353
subst 1438 0 17 1442 1443
intro 1444
= 110 0
imp 1446 86
all 1447
imp 1448 86
spec 268 17 353
+ 109 124
+ 1451 1
+ 0 124
= 1452 1453
imp 1454 86
all 1455
imp 1456 86
+ 124 5
+ 1458 1
+ 0 5
= 1459 1460
imp 1461 86
all 1462
imp 1463 86
= 125 0
imp 1465 86
all 1466
imp 1467 86
imp 1464 1468
+ 281 5
+ 1470 1
= 1471 18
imp 1472 86
all 1473
imp 1474 86
+ 281 1
= 1476 17
imp 1477 86
all 1478
imp 1479 86
imp 1475 1480
all 1481
spec 151 17 353
spec 1482 0 1483
spec 1469 109 1484
= 1429 1453
imp 1486 86
all 1487
imp 1488 86
= 1452 1203
imp 1490 86
all 1491
imp 1492 86
+ 124 281
+ 1494 1
= 1495 291
imp 1496 86
all 1497
imp 1498 86
+ 291 1
= 1500 5
imp 1501 86
all 1502
imp 1503 86
= 1495 5
imp 1505 86
all 1506
imp 1507 86
imp 1504 1508
imp 1499 1509
+ 0 109
+ 1046 1
= 1512 17
imp 1513 86
all 1514
imp 1515 86
= 1512 5
imp 1517 86
all 1518
imp 1519 86
imp 105 1520
imp 1516 1521
all 1522
+ 17 109
spec 122 1524 353
spec 1523 243 1525
spec 1510 1511 1526
= 1524 243
= 1451 1
imp 1529 1508
spec 107 1524 353
spec 1530 243 1531
= 1 1203
+ 1 124
= 125 1534
spec 15 109 353
spec 1535 17 1536
refl 243
law 1538
subst 1533 243 1524 1537 1539
mp 1528 1532 1540
mp 1493 1527 1541
= 125 1453
imp 1543 86
all 1544
imp 1545 86
= 1500 281
imp 1547 86
all 1548
imp 1549 86
= 1476 5
imp 1551 86
all 1552
imp 1553 86
imp 1554 1504
imp 1550 1555
+ 451 1
= 1557 17
imp 1558 86
all 1559
imp 1560 86
= 1557 5
imp 1562 86
all 1563
imp 1564 86
imp 105 1565
imp 1561 1566
all 1567
spec 122 243 353
spec 1568 109 1569
spec 1556 1511 1570
mp 1433 1571 353
= 109 1511
= 124 1
imp 1574 1554
spec 107 109 353
spec 1575 1511 1576
= 1 1453
spec 3 109 353
refl 1511
law 1580
subst 1578 1511 109 1579 1581
mp 1573 1577 1582
mp 1546 1572 1583
mp 1489 1542 1584
mp 1457 1485 1585
mp 1449 1450 1586
mp 1434 1445 1587
intro 1588
* 281 5
+ 1590 1
= 1591 124
imp 1592 86
all 1593
imp 1594 86
= 1429 1590
imp 1596 86
all 1597
imp 1598 86
= 1500 422
imp 1600 86
all 1601
imp 1602 86
+ 422 1
= 1604 5
imp 1605 86
all 1606
imp 1607 86
imp 1608 1504
imp 1603 1609
spec 1568 1375 1569
spec 1610 109 1611
= 243 1375
= 1203 1
imp 1614 1504
spec 107 243 353
spec 1615 1375 1616
= 1 1590
refl 1375
law 1619
subst 1618 1375 243 353 1620
mp 1613 1617 1621
mp 1599 1612 1622
+ 425 1
= 1624 124
imp 1625 86
all 1626
imp 1627 86
= 1591 425
imp 1629 86
all 1630
imp 1631 86
= 1604 416
imp 1633 86
all 1634
imp 1635 86
+ 416 1
= 1637 5
imp 1638 86
all 1639
imp 1640 86
imp 1641 1608
imp 1636 1642
+ 415 1
= 1644 17
imp 1645 86
all 1646
imp 1647 86
= 1644 5
imp 1649 86
all 1650
imp 1651 86
imp 105 1652
imp 1648 1653
all 1654
spec 122 1375 353
spec 1655 858 1656
spec 1643 109 1657
= 1476 281
imp 1659 86
all 1660
imp 1661 86
+ 280 1
= 1663 280
imp 1664 86
all 1665
imp 1666 86
= 1604 474
imp 1668 86
all 1669
imp 1670 86
imp 105 1671
imp 1667 1672
= 1080 296
imp 1674 86
all 1675
imp 1676 86
* 296 17
+ 1678 1
= 1679 321
imp 1680 86
all 1681
imp 1682 86
imp 105 1683
imp 1677 1684
all 1685
+ 319 1
= 1687 109
imp 1688 86
all 1689
imp 1690 86
+ 327 1
= 1692 132
imp 1693 86
all 1694
imp 1695 86
imp 105 1696
imp 1691 1697
all 1698
all 1699
spec 141 124 353
spec 1700 124 1701
spec 1686 1 1702
spec 1673 5 1703
spec 94 124 353
mp 1662 1704 1705
imp 118 86
= 8 109
imp 1708 86
all 1709
imp 1710 86
imp 1707 1711
spec 191 5 353
spec 1712 1 1713
mp 185 1714 353
mp 189 1706 1715
mp 1632 1658 1716
= 858 109
= 425 1
imp 1719 1641
spec 107 858 353
spec 1720 109 1721
mp 1718 1722 353
mp 1628 1717 1723
mp 1595 1623 1724
mp 1433 1589 1725
mp 1428 353 1726
intro 1727
= 855 124
imp 1729 86
all 1730
imp 1731 86
spec 1730 1 353
+ 124 1390
= 1734 1203
+ 1 474
= 1736 1534
= 474 124
imp 1737 1738
+ 1 1678
= 1740 13
= 1678 5
imp 1741 1742
all 1743
spec 46 1390 353
spec 1744 109 1745
spec 1739 124 1746
+ 281 474
= 1748 1
+ 425 1390
+ 416 474
= 1751 1
* 281 25
* 280 143
= 1754 1
= 1754 855
refl 1753
law 1757
subst 1756 25 5 353 1758
subst 1755 1590 1203 353 1759
= 1 1754
* 280 110
+ 416 855
= 1762 1763
* 296 8
+ 321 918
= 1765 1766
all 1767
spec 71 281 353
spec 1768 17 1769
spec 1764 1 1770
subst 1761 1753 1750 1771 1758
subst 1752 1753 1203 1760 1772
= 1748 1736
= 1 416
refl 425
law 1776
subst 1775 425 124 353 1777
refl 1734
law 1779
subst 1774 124 425 1778 1780
subst 1749 1750 1203 1773 1781
mp 1735 1747 1782
mp 1425 1733 1783
intro 1784
mp 1732 353 1785
intro 1786
gen 1787
mp 104 353 1788
intro 1789
dne 1790
mp 1428 353 1791
intro 1792
mp 185 1728 1793
intro 1794
dne 1795
mp 1428 353 1796
intro 1797
gen 1798
mp 1424 353 1799
intro 1800
dne 1801
mp 1379 353 1802
intro 1803
gen 1804
mp 227 353 1805
intro 1806
dne 1807
intro 1808
intro 1809
gen 1810
gen 1811
gen 1812
mp 274 1421 1813
intro 1814
spec 199 1 353
spec 198 0 1816
mp 267 1817 353
spec 99 1 353
mp 99 1818 1819
intro 1820
gen 1821
mp 269 1815 1822
intro 1823
imp 1434 86
= 243 1
+ 17 0
add0 17
law 1828
= 243 110
refl 18
law 1831
subst 1830 5 0 353 1832
subst 1826 1827 17 1829 1833
subst 318 18 17 1834 353
mp 251 353 1835
= 1 17
refl 5
law 1838
subst 1837 5 0 353 1839
subst 318 0 5 1840 1299
mp 255 1836 1841
intro 1842
intro 1843
= 224 0
= 109 0
imp 1846 86
imp 1847 176
imp 1845 1848
spec 222 17 353
spec 1849 5 1850
mp 242 1851 353
mp 1825 1852 353
mp 218 1844 1853
mp 258 353 1854
intro 1855
subst 318 0 17 1442 1299
mp 251 353 1857
spec 3 5 353
= 243 42
subst 1860 17 0 353 1832
subst 1826 1460 5 1859 1861
subst 318 18 5 1862 353
mp 255 1858 1863
intro 1864
mp 258 353 1865
intro 1866
mp 1825 1856 1867
intro 1868
dne 1869
intro 1870
intro 1871
gen 1872
gen 1873
gen 1874
mp 263 1824 1875
intro 1876
imp 1424 86
= 1390 1203
imp 1879 86
all 1880
imp 1881 86
* 124 8
= 1883 243
spec 1880 8 353
* 281 18
= 1886 1
+ 858 1375
+ 425 1590
= 1889 1
+ 109 1375
+ 124 1590
= 1892 125
refl 1891
law 1894
subst 1893 1375 17 353 1895
+ 1 1590
= 1889 1897
refl 1888
law 1899
subst 1898 858 109 353 1900
subst 1890 1891 243 1896 1901
= 1753 1750
* 280 8
+ 474 855
= 1904 1905
all 1906
spec 71 124 353
spec 1907 5 1908
spec 1903 1 1909
subst 1887 1888 243 1902 1910
mp 1884 1885 1911
intro 1912
mp 1882 353 1913
intro 1914
gen 1915
mp 1378 353 1916
intro 1917
dne 1918
mp 1878 353 1919
intro 1920
gen 1921
mp 227 353 1922
intro 1923
dne 1924
intro 1925
intro 1926
gen 1927
gen 1928
gen 1929
mp 241 1877 1930
intro 1931
= 0 56
= 0 1
imp 1934 86
imp 209 1935
spec 174 0 353
spec 1936 56 1937
= 201 109
imp 1939 86
all 1940
imp 1941 86
= 201 132
imp 1943 86
all 1944
imp 1945 86
imp 209 1946
imp 1942 1947
spec 216 5 353
spec 1948 1 1949
= 0 5
imp 1951 86
= 2 17
imp 1953 86
all 1954
imp 1955 86
imp 1935 209
imp 99 1957
spec 195 0 353
spec 1958 5 1959
spec 99 5 353
mp 1956 1960 1961
refl 0
law 1963
subst 176 0 5 353 1964
mp 218 353 1965
intro 1966
mp 1952 1962 1967
mp 205 1950 1968
spec 1958 1 1959
mp 99 1970 1819
subst 176 0 1 353 1964
mp 176 353 1972
intro 1973
mp 1935 1971 1974
mp 209 1969 1975
mp 213 1938 1976
= 1 66
refl 56
law 1979
subst 1978 56 0 353 1980
mp 1933 1977 1981
intro 1982
dne 1983
mp 176 353 1984
intro 1985
mp 176 353 353
intro 1987
mp 177 1986 1988
intro 1989
dne 1990
intro 1991
intro 1992
gen 1993
gen 1994
mp 223 1932 1995
intro 1996
* 51 51
+ 1998 1
= 1999 66
imp 2000 86
all 2001
imp 2002 86
= 201 1998
imp 2004 86
all 2005
imp 2006 86
= 1999 5
imp 2008 86
all 2009
imp 2010 86
imp 2011 209
imp 2007 2012
imp 105 209
imp 205 2014
all 2015
spec 122 51 353
spec 2016 1998 2017
spec 2013 56 2018
= 51 1998
= 51 1
imp 2021 209
spec 107 51 353
spec 2022 1998 2023
= 1 1998
spec 53 51 353
refl 1998
law 2027
subst 2025 1998 51 2026 2028
mp 2020 2024 2029
mp 2007 2019 2030
= 1999 132
imp 2032 86
all 2033
imp 2034 86
imp 209 2035
imp 1942 2036
= 201 124
imp 2038 86
all 2039
imp 2040 86
* 51 17
+ 2042 1
= 2043 858
imp 2044 86
all 2045
imp 2046 86
imp 105 2047
imp 2041 2048
all 2049
= 2043 132
imp 2051 86
all 2052
imp 2053 86
imp 105 2054
imp 1942 2055
all 2056
all 2057
spec 141 51 353
spec 2058 5 2059
spec 2050 51 2060
spec 2037 1 2061
mp 205 2062 353
mp 209 2063 353
mp 2003 2031 2064
intro 2065
intro 2066
gen 2067
gen 2068
mp 217 1997 2069
intro 2070
= 154 17
imp 2072 86
all 2073
imp 2074 86
spec 166 5 353
s 109
+ 2077 1
= 2078 17
imp 2079 86
all 2080
imp 2081 86
= 2078 5
imp 2083 86
all 2084
imp 2085 86
imp 105 2086
imp 2082 2087
s 124
+ 2089 1
= 2090 17
imp 2091 86
all 2092
imp 2093 86
= 2090 5
imp 2095 86
all 2096
imp 2097 86
imp 105 2098
imp 2094 2099
all 2100
spec 122 6 353
spec 2101 1 2102
spec 2088 5 2103
= 17 1
imp 2105 86
imp 2106 2086
imp 118 2107
spec 195 5 353
spec 2108 1 2109
mp 105 2110 353
mp 172 2111 353
mp 171 2104 2112
mp 189 2113 353
mp 2075 2076 2114
intro 2115
dne 2116
intro 2117
intro 2118
gen 2119
gen 2120
mp 200 2071 2121
intro 2122
spec 183 1 353
mp 177 2124 353
= 2090 109
imp 2126 86
all 2127
imp 2128 86
spec 2127 1 353
+ 2089 5
= 2131 1
+ 124 17
= 1 2133
refl 143
law 2135
subst 2134 143 17 353 2136
subst 1439 17 143 2137 1441
= 2131 125
subst 1837 5 178 353 1839
+ 1 109
+ 51 2141
+ 109 178
+ 124 6
= 1 2144
= 2144 1
+ 109 201
+ 51 5
+ 124 2148
= 2149 1
+ 51 110
+ 51 1458
= 2152 201
spec 1535 1 1536
refl 2151
law 2155
subst 2153 110 2141 2154 2156
+ 124 201
+ 51 125
= 2158 2159
+ 281 8
+ 5 1476
= 2161 2162
all 2163
spec 34 109 353
spec 2164 51 2165
spec 2160 1 2166
subst 2150 2151 2142 2157 2167
= 2144 125
= 6 1
+ 1 51
spec 15 1 353
spec 14 51 2172
+ 5 51
= 1 2174
= 2174 1
+ 1 0
s 2177
+ 5 0
s 2179
= 2180 178
add0 1
law 2182
refl 2178
law 2184
subst 2181 2177 1 2183 2185
addS 1 0
law 2187
subst 2176 2178 178 2186 2188
refl 2171
law 2190
subst 2175 2171 178 2189 2191
subst 2170 2171 201 2173 2192
refl 2143
law 2194
subst 2169 178 201 2193 2195
subst 2146 2147 2142 2168 2196
subst 2145 2143 2142 2197 2195
+ 51 109
+ 2199 1
+ 51 124
+ 2201 5
= 2202 1
+ 2201 1
= 2204 2159
+ 2148 1
+ 51 8
= 2206 2207
all 2208
spec 23 51 353
spec 2209 109 2210
spec 2205 1 2211
subst 2203 2151 2142 2157 2212
= 2131 13
= 2089 1
+ 109 51
spec 1535 51 1536
+ 124 51
= 1 2218
= 2218 1
+ 109 0
s 2221
+ 124 0
s 2223
= 2224 178
add0 109
law 2226
refl 2222
law 2228
subst 2225 2221 109 2227 2229
addS 109 0
law 2231
subst 2220 2222 2077 2230 2232
refl 2216
law 2234
subst 2219 2216 2077 2233 2235
subst 2215 2216 2199 2217 2236
refl 2078
law 2238
subst 2214 2077 2199 2237 2239
subst 2132 2200 2142 2213 2240
subst 2132 2142 2143 2198 2241
subst 2139 178 5 2140 2242
subst 2132 143 17 2138 2243
mp 2079 2130 2244
intro 2245
mp 2129 353 2246
intro 2247
gen 2248
mp 181 2125 2249
intro 2250
dne 2251
mp 2082 353 2252
intro 2253
= 109 1
= 109 110
= 1 5
refl 1
law 2258
subst 2257 1 0 353 2259
= 1 2221
refl 1827
law 2262
subst 2261 1827 17 1829 2263
subst 2256 0 1 2260 2264
subst 2255 25 5 353 2265
mp 37 353 2266
intro 2267
dne 2268
mp 2082 353 2269
intro 2270
mp 177 2254 2271
intro 2272
dne 2273
mp 2082 353 2274
intro 2275
gen 2276
mp 104 353 2277
intro 2278
dne 2279
intro 2280
intro 2281
gen 2282
gen 2283
mp 196 2123 2284
intro 2285
imp 171 86
= 8 153
imp 2288 86
all 2289
imp 2290 86
imp 2287 2291
all 2292
imp 191 2293
all 2294
imp 99 86
imp 2296 267
all 2297
ind 191
mp 99 353 1819
intro 2300
dne 2301
intro 2302
gen 2303
mp 2298 2299 2304
= 25 2077
imp 2306 86
all 2307
imp 2308 86
= 8 2089
imp 2310 86
all 2311
imp 2312 86
spec 160 1 353
spec 159 17 2314
= 125 5
imp 2316 86
all 2317
imp 2318 86
imp 2319 86
= 8 124
imp 2321 86
all 2322
imp 2323 86
imp 2320 2324
spec 2325 1 353
= 2090 6
imp 2327 86
all 2328
imp 2329 86
imp 2319 2330
spec 160 17 353
spec 2331 1 2332
mp 118 2333 353
subst 2098 178 5 2140 2334
mp 2082 353 2335
intro 2336
mp 1707 2326 2337
mp 1711 2315 2338
subst 2313 178 5 2140 2339
mp 2309 353 2340
intro 2341
gen 2342
mp 181 2125 2343
intro 2344
dne 2345
mp 2291 353 2346
intro 2347
= 8 2077
imp 2349 86
all 2350
imp 2351 86
spec 99 6 353
subst 2352 0 1 2260 2353
mp 2291 353 2354
intro 2355
mp 177 2348 2356
intro 2357
dne 2358
intro 2359
gen 2360
intro 2361
gen 2362
mp 2295 2305 2363
mp 192 2286 2364
intro 2365
= 178 0
imp 2367 86
= 6 178
imp 2369 86
all 2370
imp 2371 86
imp 2368 2372
imp 183 2373
all 2374
= 0 0
imp 2376 86
= 0 178
imp 2378 86
all 2379
imp 2380 86
imp 2377 2381
ind 183
mp 2376 353 1964
intro 2384
dne 2385
intro 2386
mp 2382 2383 2387
= 178 178
spec 2370 1 353
refl 178
law 2391
mp 2389 2390 2392
intro 2393
intro 2394
intro 2395
gen 2396
mp 2375 2388 2397
mp 184 2366 2398
intro 2399
mp 171 2104 353
spec 107 1 353
spec 106 5 2402
subst 1837 5 1 353 1839
mp 2257 2403 2404
mp 189 2401 2405
mp 2075 2076 2406
intro 2407
intro 2408
gen 2409
gen 2410
mp 175 2400 2411
intro 2412
nz 1
law 2414
+ 5 178
= 2416 2179
+ 1 6
= 2418 2177
= 6 0
imp 2419 2420
+ 1 153
= 2422 13
= 153 5
imp 2423 2424
all 2425
spec 46 178 353
spec 2426 0 2427
spec 2421 5 2428
+ 17 6
= 2430 1
+ 153 5
= 2432 1
= 1 1827
add0 5
law 2435
refl 2179
law 2437
subst 2434 2179 5 2436 2438
subst 2433 5 2179 2439 353
+ 51 13
= 1 2432
+ 51 17
+ 2443 5
= 2444 1
+ 51 18
= 2446 201
refl 2207
law 2448
subst 2447 8 13 1412 2449
+ 2443 1
+ 51 25
= 2451 2452
spec 2209 5 2210
spec 2453 1 2454
subst 2445 2207 2441 2450 2455
= 2432 13
= 153 1
spec 1410 51 1411
+ 17 51
= 1 2460
= 2460 1
s 1827
= 2463 178
refl 2180
law 2465
subst 2464 2179 5 2436 2466
addS 5 0
law 2468
subst 2462 2180 6 2467 2469
refl 2174
law 2471
subst 2461 2174 6 2470 2472
subst 2458 2174 2148 2459 2473
refl 7
law 2475
subst 2457 6 2148 2474 2476
subst 2433 2206 2441 2456 2477
subst 2442 7 2441 2478 2476
+ 5 201
+ 17 2148
= 2481 1
+ 17 201
= 2483 2452
+ 109 8
+ 5 110
= 2485 2486
all 2487
spec 34 5 353
spec 2488 51 2489
spec 2484 1 2490
subst 2482 2207 2441 2450 2491
= 2430 25
refl 2416
law 2494
subst 2493 178 201 2193 2495
subst 2431 2480 2441 2492 2496
subst 2431 2441 7 2479 2497
subst 2431 7 2179 2440 2498
mp 2417 2429 2499
mp 2367 2415 2500
mp 86 353 2501
intro 2502
gen 2503
mp 164 353 2504
intro 2505
dne 2506
intro 2507
gen 2508
mp 167 2413 2509
intro 2510
= 2078 153
imp 2512 86
all 2513
imp 2514 86
spec 2513 1 353
+ 2077 5
= 2517 178
= 1 143
refl 25
law 2520
subst 2519 25 5 353 2521
subst 1837 5 25 2522 1839
= 2517 1
+ 51 42
s 25
s 143
= 1 2527
= 2527 1
+ 42 51
+ 5 109
+ 2531 51
= 2532 1
+ 1 2443
= 2480 2207
spec 34 1 353
spec 33 51 2536
spec 2535 17 2537
+ 1 2460
+ 5 2216
= 2540 8
= 110 2141
spec 15 17 353
spec 2542 51 2543
refl 2539
law 2545
subst 2541 2460 2443 2544 2546
+ 2531 1
= 2548 2486
spec 23 1 353
spec 22 17 2550
spec 2549 51 2551
subst 2533 2539 2534 2547 2552
subst 2533 2534 2525 2538 2553
s 42
= 1 2532
+ 42 0
s 2557
+ 2531 0
s 2559
= 2560 178
add0 42
law 2562
refl 2558
law 2564
subst 2561 2557 42 2563 2565
addS 42 0
law 2567
subst 2533 2558 2555 2566 2568
refl 2530
law 2570
subst 2556 2530 2555 2569 2571
= 2527 178
spec 2542 1 2543
refl 2526
law 2575
subst 2573 25 42 2574 2576
subst 2529 2555 2530 2572 2577
subst 2529 2530 2525 2554 2578
subst 2528 2526 2525 2579 2576
+ 2199 5
= 2581 1
+ 51 143
= 2583 201
refl 2452
law 2585
subst 2584 25 42 2574 2586
= 2200 2151
spec 2209 17 2210
spec 2588 1 2589
subst 2582 2452 2525 2587 2590
= 2517 13
= 2077 1
= 1 2216
= 2216 1
= 2222 178
refl 2463
law 2597
subst 2596 1827 17 1829 2598
addS 17 0
law 2600
subst 2595 2463 153 2599 2601
refl 2460
law 2603
subst 2594 2460 153 2602 2604
subst 2593 2460 2443 2544 2605
refl 154
law 2607
subst 2592 153 2443 2606 2608
subst 2524 2451 2525 2591 2609
subst 2524 2525 2526 2580 2610
subst 2518 25 5 2523 2611
mp 155 2516 2612
intro 2613
mp 2515 353 2614
intro 2615
gen 2616
mp 104 353 2617
intro 2618
dne 2619
intro 2620
gen 2621
gen 2622
mp 161 2511 2623
intro 2624
spec 127 1 353
+ 110 5
= 2627 18
= 1459 110
= 1458 109
imp 2629 2630
+ 1214 1
= 2632 8
= 1214 5
imp 2633 2634
all 2635
spec 40 110 353
spec 2636 17 2637
spec 2631 5 2638
+ 1458 17
= 2640 1
+ 1 2531
+ 2133 5
= 1 2643
= 2643 1
+ 17 124
+ 2646 5
= 2647 1
+ 5 2141
spec 2488 1 2489
spec 32 109 2650
+ 17 1458
= 2652 25
refl 2486
law 2654
subst 2653 110 2141 2154 2655
+ 2646 1
+ 17 125
= 2657 2658
= 144 2485
all 2660
spec 23 5 353
spec 2661 109 2662
spec 2659 1 2663
subst 2648 2486 2649 2656 2664
subst 2648 2649 2642 2651 2665
= 2643 13
spec 1535 5 1536
refl 144
law 2669
subst 2667 143 2531 2668 2670
subst 2645 2548 2642 2666 2671
subst 2644 144 2642 2672 2670
+ 2141 5
+ 5 124
+ 2675 17
= 2676 1
+ 1 143
+ 5 2133
= 2679 8
refl 2678
law 2681
subst 2680 143 2531 2668 2682
+ 2675 1
+ 5 125
= 2684 2685
spec 22 109 2550
spec 2686 5 2687
subst 2677 2678 2642 2683 2688
= 2640 42
refl 2627
law 2691
subst 2690 110 2141 2154 2692
subst 2641 2674 2642 2689 2693
subst 2641 2642 144 2673 2694
subst 2641 144 18 353 2695
mp 2628 2639 2696
mp 111 2626 2697
intro 2698
mp 129 353 2699
intro 2700
gen 2701
mp 147 353 2702
intro 2703
dne 2704
intro 2705
gen 2706
gen 2707
gen 2708
mp 152 2625 2709
intro 2710
* 281 109
+ 2712 1
= 2713 130
imp 2714 86
all 2715
imp 2716 86
* 280 124
+ 2718 1
= 2719 2712
imp 2720 86
all 2721
imp 2722 86
* 5 109
+ 2724 1375
+ 2712 2725
= 2726 130
spec 2721 2725 353
* 17 124
+ 2729 61
+ 2718 2730
= 2731 933
= 1 281
+ 280 17
= 1 2734
refl 1470
law 2736
subst 2735 1470 124 353 2737
refl 124
law 2739
subst 2733 124 1470 2738 2740
* 2734 5
+ 2729 2742
+ 2718 2743
* 2734 1
= 2744 2745
= 1 1458
refl 110
law 2748
subst 2747 110 17 353 2749
subst 1439 17 110 2750 1441
= 2744 1
* 1 281
* 109 281
+ 2724 2754
+ 2753 2755
+ 61 2756
* 1470 110
* 2734 1458
= 1 2759
= 2759 1
+ 5 281
* 2762 2141
+ 17 280
* 2764 2675
= 2765 1
+ 61 2724
+ 2753 2754
+ 2767 2768
* 5 17
+ 2770 2729
* 5 280
* 124 280
+ 2772 2773
+ 2771 2774
= 2775 1
+ 2724 2768
+ 61 2777
+ 2729 2774
+ 2770 2779
+ 2770 1
= 2780 2781
+ 2772 1
+ 2729 2783
+ 2729 1
+ 2772 2785
= 2784 2786
+ 2754 8
+ 2754 1
+ 5 2789
= 2788 2790
all 2791
spec 34 2724 353
spec 2792 2753 2793
spec 2787 2754 2794
refl 2778
law 2796
subst 2782 2777 2756 2795 2797
+ 2771 1
+ 2770 2785
= 2799 2800
* 17 109
+ 2802 5
+ 2803 1
+ 2802 8
= 2804 2805
all 2806
spec 23 61 353
spec 2807 2724 2808
spec 2801 2768 2809
subst 2776 2778 2757 2798 2810
* 5 2141
* 281 2141
+ 2812 2813
* 17 2675
* 280 2675
+ 2815 2816
= 2817 1
+ 2767 2813
+ 2771 2816
= 2820 2799
= 2816 1
+ 1390 2712
+ 474 2718
= 2824 1
+ 2753 2712
+ 2772 2718
= 2827 2783
spec 871 109 872
refl 2826
law 2830
subst 2828 2712 2754 2829 2831
+ 1 2718
= 2824 2833
spec 871 1 872
refl 2823
law 2836
subst 2834 1390 2753 2835 2837
subst 2825 2826 2768 2832 2838
spec 1768 1 1769
spec 1906 109 2840
subst 2822 2823 2768 2839 2841
refl 2819
law 2843
subst 2821 2813 2768 2842 2844
+ 1 2816
= 2817 2846
= 2815 1
+ 56 2724
+ 66 2729
+ 1 2729
= 2850 2851
= 67 382
spec 63 5 353
spec 2853 1 2854
refl 2849
law 2856
subst 2852 56 61 2855 2857
* 109 8
+ 132 224
= 2859 2860
all 2861
spec 71 5 353
spec 2862 1 2863
spec 69 109 2864
subst 2848 2849 2767 2858 2865
refl 2814
law 2867
subst 2847 2812 2767 2866 2868
subst 2818 2819 2769 2845 2869
* 2764 1
+ 67 855
= 2871 2872
* 143 1
+ 224 56
= 2874 2875
all 2876
spec 77 5 353
spec 2877 281 2878
spec 2873 2141 2879
subst 2766 2814 2769 2870 2880
subst 2766 2769 2757 2811 2881
* 2762 110
* 2764 1458
= 2884 2871
refl 2883
law 2886
subst 2885 110 2141 2154 2887
* 1 1458
= 2759 2889
+ 1 280
= 1663 2891
spec 15 281 353
spec 2892 5 2893
refl 2758
law 2895
subst 2890 1470 2762 2894 2896
subst 2761 2883 2763 2888 2897
subst 2761 2763 2757 2882 2898
subst 2760 2758 2757 2899 2896
+ 2753 2724
+ 61 2901
+ 2754 2902
+ 2772 2729
+ 2770 2904
+ 2773 2905
= 2906 1
+ 2754 2901
+ 61 2908
+ 2773 2904
+ 2770 2910
= 2911 2781
= 2910 1
+ 2754 2724
+ 2753 2914
+ 2773 2729
+ 2772 2916
= 2917 2783
+ 2773 1
+ 1 2773
= 2919 2920
spec 15 2754 353
spec 2921 2724 2922
refl 2915
law 2924
subst 2918 2914 2755 2923 2925
+ 2773 2783
+ 2772 2919
= 2927 2928
* 281 296
+ 2930 8
+ 2930 1
+ 5 2932
= 2931 2933
all 2934
spec 34 2754 353
spec 2935 2753 2936
spec 2929 2724 2937
subst 2913 2915 2756 2926 2938
refl 2909
law 2940
subst 2912 2908 2756 2939 2941
+ 2773 2781
+ 2770 2919
= 2943 2944
spec 2935 61 2936
spec 2945 2901 2946
subst 2907 2909 2757 2942 2947
* 1470 1
+ 2724 2949
+ 2754 2950
+ 2773 2743
= 2952 2919
= 2743 1
+ 61 2753
+ 2724 2955
+ 2770 2772
+ 2729 2957
= 2958 1
+ 2724 2753
+ 61 2960
+ 2729 2772
+ 2770 2962
= 2963 2781
= 2785 2851
spec 15 2724 353
spec 2965 2753 2966
refl 2961
law 2968
subst 2964 2960 2901 2967 2969
+ 2729 2781
= 2971 2800
spec 2792 61 2793
spec 2972 2753 2973
subst 2959 2961 2902 2970 2974
= 2743 2785
= 2742 1
* 2762 1
* 2764 5
= 2979 1
+ 56 1390
+ 66 474
= 2982 1
+ 61 1390
+ 2770 474
= 2985 2781
refl 2984
law 2987
subst 2986 1390 2753 2835 2988
= 2982 1736
refl 2981
law 2991
subst 2990 56 61 2855 2992
subst 2983 2984 2955 2989 2993
spec 2873 1 2879
subst 2980 2981 2955 2994 2995
= 2742 61
refl 2949
law 2998
subst 2997 1470 2762 2894 2999
subst 2977 2978 2955 2996 3000
refl 2950
law 3002
subst 2976 2949 2955 3001 3003
subst 2954 2956 2902 2975 3004
refl 2951
law 3006
subst 2953 2950 2902 3005 3007
+ 1 2743
= 2744 3009
+ 2712 2950
refl 3011
law 3012
subst 3010 2712 2754 2829 3013
subst 2752 2951 2903 3008 3014
subst 2752 2903 2757 2948 3015
subst 2752 2757 2758 2900 3016
subst 2746 110 17 2751 3017
subst 2732 1470 124 2741 3018
mp 2727 2728 3019
intro 3020
mp 2723 353 3021
intro 3022
gen 3023
mp 113 353 3024
intro 3025
dne 3026
mp 2717 353 3027
intro 3028
gen 3029
mp 128 353 3030
intro 3031
dne 3032
intro 3033
intro 3034
gen 3035
gen 3036
gen 3037
gen 3038
mp 142 2711 3039
intro 3040
= 125 17
imp 3042 86
all 3043
imp 3044 86
= 1476 109
imp 3046 86
all 3047
imp 3048 86
+ 124 8
= 3050 17
spec 3047 8 353
+ 281 18
= 3053 1
= 3053 13
= 1 124
= 1 1214
refl 1458
law 3058
subst 3057 1458 109 353 3059
refl 109
law 3061
subst 3056 109 1458 3060 3062
+ 1 2675
+ 1214 5
= 1 3065
= 3065 1
+ 17 281
+ 3068 5
= 3069 1
+ 5 1534
spec 32 124 2650
+ 17 1470
= 3073 25
+ 1 281
= 1476 3075
spec 15 124 353
spec 3076 1 3077
refl 2685
law 3079
subst 3074 125 1534 3078 3080
+ 3068 1
+ 17 1476
= 3082 3083
spec 2661 124 2662
spec 3084 1 3085
subst 3070 2685 3071 3081 3086
subst 3070 3071 3064 3072 3087
= 3065 13
spec 3076 5 3077
refl 1459
law 3091
subst 3089 1458 2675 3090 3092
subst 3067 2684 3064 3088 3093
subst 3066 1459 3064 3094 3092
+ 124 13
+ 281 1370
= 3097 1
+ 1 1458
+ 5 1214
= 3100 8
refl 3099
law 3102
subst 3101 1458 2675 3090 3103
+ 280 8
+ 5 1663
= 3105 3106
all 3107
spec 34 124 353
spec 3108 1 3109
spec 2163 5 3110
subst 3098 3099 3064 3104 3111
= 3053 1476
refl 3050
law 3114
subst 3113 8 13 1412 3115
subst 3054 3096 3064 3112 3116
subst 3054 3064 1459 3095 3117
subst 3055 1458 109 3063 3118
subst 3054 110 17 2751 3119
mp 3051 3052 3120
intro 3121
mp 3049 353 3122
intro 3123
gen 3124
mp 113 353 3125
intro 3126
dne 3127
mp 3045 353 3128
intro 3129
gen 3130
mp 113 353 3131
intro 3132
dne 3133
intro 3134
intro 3135
gen 3136
gen 3137
gen 3138
mp 123 3041 3139
intro 3140
= 2179 1
spec 103 0 353
= 1827 1
subst 3144 5 1 353 2436
mp 3142 3143 3145
intro 3146
intro 3147
gen 3148
gen 3149
mp 108 3141 3150
intro 3151
spec 97 1 353
spec 3 1 353
mp 3 3153 3154
intro 3155
gen 3156
mp 100 3152 3157
intro 3158
= 2177 1
spec 92 0 353
mp 3160 3161 2183
intro 3162
gen 3163
mp 95 3159 3164
intro 3165
* 1 0
= 3167 0
spec 87 0 353
mul0 1
law 3170
mp 3168 3169 3171
intro 3172
gen 3173
mp 90 3166 3174
intro 3175
* 66 178
* 5 178
* 17 3178
= 3177 3179
imp 81 3180
all 3181
* 56 0
* 5 3167
= 3183 3184
ind 81
* 66 0
= 3187 1
* 5 0
* 17 0
= 3190 67
= 1 3189
refl 3167
law 3193
subst 3192 3167 0 3171 3194
refl 3189
law 3196
subst 3191 0 3167 3195 3197
= 1 3190
mul0 5
law 3200
subst 3199 3189 0 3201 3197
subst 1934 3189 3184 3198 3202
mul0 56
law 3204
subst 3188 0 3184 3203 3205
mp 3185 3186 3206
* 1201 6
= 3208 1
+ 79 66
* 1201 5
+ 3211 1201
= 3212 1
+ 80 66
* 109 66
+ 3215 1201
= 3216 1
+ 56 5
* 17 3218
+ 66 17
* 109 3220
= 3221 224
* 17 6
= 1 3223
mulS 5 1
law 3225
refl 3178
law 3227
subst 3224 3178 3218 3226 3228
refl 3219
law 3230
subst 3222 3218 3178 3229 3231
= 1 3221
+ 66 1
* 109 3234
+ 3215 224
= 3235 3236
= 1883 1888
all 3238
spec 71 17 353
spec 3239 56 3240
spec 3237 5 3241
subst 3233 3219 3214 3242 3231
subst 3217 3219 3179 3232 3243
+ 1 1201
= 3212 3245
refl 3210
law 3247
subst 3246 79 80 353 3248
subst 3213 3214 3179 3244 3249
mulS 66 1
law 3251
subst 3209 3210 3179 3250 3252
intro 3253
gen 3254
mp 3182 3207 3255
gen 3256
gen 3257
mp 84 3176 3258
intro 3259
* 243 5
= 3261 1
* 1 18
* 5 243
= 3264 1
+ 382 61
+ 2724 2770
= 3267 1
+ 67 61
+ 132 2770
+ 132 1
= 3270 3271
spec 63 1 353
spec 62 5 3273
refl 3269
law 3275
subst 3272 61 56 3274 3276
+ 1 2770
= 3267 3278
spec 62 17 3273
refl 3266
law 3281
subst 3279 382 67 3280 3282
subst 3268 3269 74 3277 3283
* 5 110
+ 2724 56
= 3285 3286
spec 71 1 353
spec 70 17 3288
spec 3287 5 3289
subst 3265 3266 74 3284 3290
* 243 1
* 1 243
= 3292 3293
spec 63 18 353
spec 3294 1 3295
subst 3262 3263 74 3291 3296
gen 3297
gen 3298
gen 3299
mp 78 3260 3300
intro 3301
* 17 2416
* 17 178
+ 66 3304
= 3303 3305
imp 69 3306
all 3307
* 5 2177
+ 56 3189
= 3309 3310
ind 69
* 17 2179
= 3313 1
= 66 1
+ 56 0
+ 66 0
= 3317 3234
refl 3316
law 3319
subst 3318 0 3189 3202 3320
= 1 3317
add0 56
law 3323
subst 3322 3316 56 3324 3320
subst 3315 3316 3310 3321 3325
= 3313 67
refl 3309
law 3328
subst 3327 2177 1 2183 3329
subst 3314 56 3310 3326 3330
mp 3311 3312 3331
* 109 2430
= 3333 1
* 17 9
s 18
* 109 3336
= 3337 1
+ 65 17
* 109 18
+ 3340 109
= 3341 1
+ 68 17
+ 1201 132
+ 3344 109
= 3345 1
+ 67 17
+ 66 3347
+ 132 109
+ 1201 3349
+ 1201 1
= 3350 3351
* 109 6
= 1 3353
mulS 17 1
law 3355
refl 3304
law 3357
subst 3354 3304 3347 3356 3358
refl 3348
law 3360
subst 3352 3347 3304 3359 3361
+ 3344 1
+ 1201 3271
= 3363 3364
+ 284 5
+ 3366 1
+ 284 8
= 3367 3368
all 3369
spec 23 66 353
spec 3370 67 3371
spec 3365 17 3372
subst 3346 3348 3305 3362 3373
= 3341 2141
refl 3339
law 3376
subst 3375 65 68 353 3377
subst 3342 3343 3305 3374 3378
mulS 17 8
law 3380
subst 3338 3339 3305 3379 3381
= 3333 224
addS 5 1
law 3384
refl 3303
law 3386
subst 3383 2416 9 3385 3387
subst 3334 3335 3305 3382 3388
intro 3389
gen 3390
mp 3308 3332 3391
gen 3392
gen 3393
mp 72 3302 3394
intro 3395
* 178 5
= 3178 3397
imp 62 3398
all 3399
= 3167 48
ind 62
= 3189 1
* 0 5
= 1 3404
spec 49 1 353
refl 48
law 3407
subst 3405 48 0 3406 3408
subst 3403 0 48 3409 3171
mp 3401 3402 3410
= 3223 1
= 3220 1
+ 61 5
* 6 17
= 1 3415
spec 59 1 353
spec 58 5 3417
refl 3397
law 3419
subst 3416 3397 3414 3418 3420
= 3220 42
refl 3218
law 3423
subst 3422 56 61 353 3424
subst 3413 3414 3397 3421 3425
subst 3412 3218 3397 3426 3226
intro 3427
gen 3428
mp 3400 3411 3429
gen 3430
mp 64 3396 3431
intro 3432
* 6 178
+ 3178 178
= 3434 3435
imp 58 3436
all 3437
* 178 0
+ 3167 0
= 3439 3440
ind 58
* 6 0
= 3443 1
+ 3189 0
= 1 3445
add0 3167
law 3447
refl 3440
law 3449
subst 3446 3440 3167 3448 3450
subst 1934 3167 3440 3451 3195
mul0 178
law 3453
subst 3444 0 3440 3452 3454
mp 3441 3442 3455
* 153 6
= 3457 1
+ 55 6
* 153 5
+ 3460 153
= 3461 1
+ 57 6
+ 66 5
+ 3464 153
= 3465 1
+ 57 5
s 3467
+ 3464 17
s 3469
= 3470 1
+ 3218 1
s 3472
+ 3220 5
s 3474
= 3475 1
+ 3218 178
+ 3220 6
= 3478 2418
refl 3477
law 3480
subst 3479 3218 3178 3229 3481
= 1 3478
addS 3218 1
law 3484
subst 3483 3477 3473 3485 3481
subst 3476 3477 3435 3482 3486
= 3470 178
+ 3464 1
+ 3234 5
= 3489 3490
+ 1201 5
+ 3492 1
+ 3351 5
= 3493 3494
all 3495
spec 29 56 353
spec 3496 1 3497
spec 3491 5 3498
refl 3468
law 3500
subst 3488 3467 3472 3499 3501
subst 3471 3473 3435 3487 3502
addS 57 5
law 3504
subst 3466 3468 3435 3503 3505
= 3461 2422
refl 3459
law 3508
subst 3507 55 57 353 3509
subst 3462 3463 3435 3506 3510
mulS 6 1
law 3512
subst 3458 3459 3435 3511 3513
intro 3514
gen 3515
mp 3438 3456 3516
gen 3517
mp 60 3433 3518
intro 3519
* 51 178
= 3521 178
imp 53 3522
all 3523
* 51 0
= 3525 0
ind 53
mul0 51
law 3528
mp 3526 3527 3529
* 51 6
= 3531 1
+ 52 51
* 51 5
+ 3534 51
= 3535 1
+ 52 0
s 3537
+ 3534 0
s 3539
= 3540 1
s 52
s 3534
= 3543 178
refl 3542
law 3545
subst 3544 52 1 353 3546
= 3540 178
add0 52
law 3549
refl 3538
law 3551
subst 3548 3537 52 3550 3552
subst 3541 3542 178 3547 3553
addS 52 0
law 3555
subst 3536 3538 178 3554 3556
mulS 51 1
law 3558
subst 3532 3533 178 3557 3559
intro 3560
gen 3561
mp 3524 3530 3562
mp 54 3520 3563
intro 3564
* 0 178
= 3566 0
imp 49 3567
all 3568
* 0 0
= 3570 0
ind 49
mul0 0
law 3573
mp 3571 3572 3574
* 0 6
= 3576 1
+ 48 0
+ 3404 0
= 3579 1
add0 48
law 3581
subst 3580 48 0 353 3582
mulS 0 1
law 3584
subst 3577 3578 0 3583 3585
intro 3586
gen 3587
mp 3569 3575 3588
mp 50 3565 3589
intro 3590
= 110 25
= 109 17
imp 3592 3593
= 125 8
= 124 5
imp 3595 3596
all 3597
spec 40 17 353
spec 3598 5 3599
spec 3594 1 3600
= 143 1
= 2531 1
spec 14 5 2172
subst 3603 13 8 3604 353
subst 3602 42 8 3605 2574
mp 36 3601 3606
intro 3607
gen 3608
gen 3609
gen 3610
mp 47 3591 3611
intro 3612
+ 17 178
= 3614 2416
imp 3615 37
imp 38 3616
all 3617
= 2179 2177
imp 3619 101
ind 38
subst 3144 2177 1 2183 353
subst 2105 2179 1 3622 2439
intro 3623
mp 3620 3621 3624
= 2526 9
inj 25 8
law 3627
+ 109 6
= 3629 1
subst 3630 2416 9 3385 353
= 1 3629
addS 17 1
law 3633
refl 3614
law 3635
subst 3632 3614 2526 3634 3636
subst 2529 3614 9 3631 3637
mp 3626 3628 3638
mp 36 353 3639
intro 3640
intro 3641
gen 3642
mp 3618 3625 3643
gen 3644
gen 3645
mp 41 3613 3646
intro 3647
+ 109 18
= 3649 1
+ 243 5
= 3651 1
+ 1370 1
+ 1524 1
+ 17 110
= 3654 3655
spec 2661 17 2662
spec 3656 1 3657
= 3651 13
spec 2542 5 2543
refl 19
law 3661
subst 3659 18 1370 3660 3662
subst 3652 3653 31 3658 3663
= 1 3651
+ 243 1
+ 109 25
= 3666 3667
= 1459 3050
all 3669
spec 23 17 353
spec 3670 5 3671
spec 3668 1 3672
subst 3665 19 20 3673 3662
subst 3650 19 31 3664 3674
gen 3675
gen 3676
gen 3677
mp 35 3648 3678
intro 3679
+ 17 13
+ 143 17
= 1 3682
spec 3670 1 3671
spec 2660 5 3684
refl 26
law 3686
subst 3683 26 3681 3685 3687
= 3649 110
refl 20
law 3690
subst 3689 8 13 1412 3691
subst 3650 3681 26 3688 3692
subst 3652 20 26 3693 3673
gen 3694
gen 3695
gen 3696
mp 30 3680 3697
intro 3698
+ 18 178
+ 17 2416
= 3700 3701
imp 21 3702
all 3703
+ 8 0
+ 5 2177
= 3705 3706
ind 21
+ 18 0
= 3709 1
= 18 25
= 1 2179
refl 2177
law 3713
subst 3712 2177 1 2183 3714
refl 8
law 3716
subst 3711 1 2177 3715 3717
add0 8
law 3719
subst 3710 8 3706 3718 3720
mp 3707 3708 3721
+ 243 6
= 3723 1
s 19
s 3651
= 3726 1
s 20
s 3649
= 3729 1
+ 17 9
+ 109 3336
= 3732 110
= 1 2430
subst 3734 2416 9 3385 2495
refl 3731
law 3736
subst 3733 9 2416 3735 3737
= 1 3732
addS 17 8
law 3740
subst 3739 3731 3728 3741 3737
subst 3730 3731 3701 3738 3742
= 3726 178
refl 3725
law 3745
subst 3744 19 20 353 3746
subst 3727 3728 3701 3743 3747
addS 18 1
law 3749
subst 3724 3725 3701 3748 3750
intro 3751
gen 3752
mp 3704 3722 3753
gen 3754
gen 3755
mp 24 3699 3756
intro 3757
+ 178 5
= 2416 3759
imp 14 3760
all 3761
= 2177 2
ind 14
= 1 1460
refl 2
law 3766
subst 3765 2 1 3154 3767
subst 3142 1 2 3768 2183
mp 3763 3764 3769
= 3336 1
s 13
+ 6 17
= 1 3773
spec 11 1 353
spec 10 5 3775
refl 3759
law 3777
subst 3774 3759 3772 3776 3778
= 3336 178
refl 9
law 3781
subst 3780 8 13 353 3782
subst 3771 3772 3759 3779 3783
subst 2431 9 3759 3784 3385
intro 3785
gen 3786
mp 3762 3770 3787
gen 3788
mp 16 3758 3789
intro 3790
+ 6 178
s 2416
= 3792 3793
imp 10 3794
all 3795
+ 178 0
= 3797 2178
ind 10
+ 6 0
= 3800 1
subst 2369 1 2177 3715 2392
add0 178
law 3803
subst 3801 178 2178 3802 3804
mp 3798 3799 3805
+ 153 6
= 3807 1
s 7
s 2432
= 3810 1
s 9
s 3336
= 3813 178
refl 3812
law 3815
subst 3814 9 2416 3735 3816
= 3810 178
refl 3809
law 3819
subst 3818 7 9 353 3820
subst 3811 3812 3793 3817 3821
addS 6 1
law 3823
subst 3808 3809 3793 3822 3824
intro 3825
gen 3826
mp 3796 3806 3827
gen 3828
mp 12 3791 3829
intro 3830
+ 0 178
= 3832 178
imp 3 3833
all 3834
+ 0 0
= 3836 0
ind 3
add0 0
law 3839
mp 3837 3838 3840
+ 0 6
= 3842 1
s 2
s 1460
= 3845 178
refl 3844
law 3847
subst 3846 2 1 353 3848
addS 0 1
law 3850
subst 3843 3844 178 3849 3851
intro 3852
gen 3853
mp 3835 3841 3854
mp 4 3831 3855"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n7) + (n2 * n6)) + n5) = (((n1 * n7) + (n3 * n6)) + n4)) → (((∀ n9 : Nat, (((n8 * n9) = ((n2 + n3) * n6)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = (n4 + n5)) → False)) → False) → ((∀ n9 : Nat, (((n8 * n9) = ((n0 + n1) * n7)) → False)) → False)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n7) + (n2 * n6)) + n5) = (((n1 * n7) + (n3 * n6)) + n4)) → ((∃ n9 : Nat, ((n8 * n9) = ((n2 + n3) * n6))) → ((∃ n9 : Nat, ((n8 * n9) = (n4 + n5))) → (∃ n9 : Nat, ((n8 * n9) = ((n0 + n1) * n7)))))))))))))))))) :=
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
