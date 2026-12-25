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
v n5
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
v n4
= 2 20
imp 21 5
all 22
imp 23 5
v n2
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
+ 15 1
= 33 25
imp 34 5
all 35
imp 36 5
= 33 0
imp 38 5
all 39
imp 40 5
* 9 1
* 25 0
= 42 43
= 9 25
= 0 1
imp 46 5
imp 45 47
imp 48 5
imp 44 49
imp 41 50
imp 37 51
imp 32 52
imp 19 53
all 54
all 55
all 56
all 57"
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
= 7 17
imp 241 89
all 242
imp 243 89
imp 210 244
all 245
all 246
imp 196 89
imp 248 214
all 249
all 250
s 137
+ 252 1
= 253 122
imp 254 89
all 255
imp 256 89
+ 51 1
= 258 17
imp 259 89
all 260
imp 261 89
s 156
+ 263 1
= 264 158
imp 265 89
all 266
imp 267 89
imp 118 268
imp 262 269
imp 257 270
all 271
all 272
all 273
all 274
= 258 5
imp 276 89
all 277
imp 278 89
= 25 69
imp 280 89
all 281
imp 282 89
imp 279 283
all 284
all 285
= 70 5
imp 287 89
all 288
imp 289 89
imp 202 118
imp 290 291
all 292
all 293
= 48 5
imp 295 89
all 296
imp 297 89
imp 298 201
all 299
= 59 17
imp 301 89
all 302
imp 303 89
imp 304 114
imp 290 305
all 306
all 307
imp 226 89
all 309
imp 310 89
imp 311 201
all 312
imp 304 304
imp 102 314
all 315
imp 316 89
imp 92 317
imp 318 89
imp 319 89
imp 102 320
imp 321 89
all 322
imp 279 207
all 324
= 258 6
imp 326 89
all 327
imp 328 89
all 329
s 122
= 7 331
imp 332 89
all 333
imp 334 89
* 331 1
+ 336 5
= 337 17
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
imp 344 89
all 345
imp 346 89
all 347
all 348
= 7 122
imp 350 89
all 351
imp 352 89
+ 69 1
= 354 122
imp 355 89
imp 353 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 361 89
all 362
imp 363 89
imp 279 364
all 365
all 366
= 17 0
= 1 122
imp 368 369
= 258 122
imp 371 89
all 372
imp 373 89
* 122 1
+ 375 5
= 376 137
imp 377 89
all 378
imp 379 89
imp 380 89
imp 353 381
imp 382 89
imp 374 383
imp 384 89
imp 370 385
imp 386 89
imp 358 387
all 388
all 389
all 390
all 391
= 5 0
= 1 17
imp 393 394
+ 70 5
= 396 122
imp 397 89
all 398
imp 399 89
imp 400 89
imp 244 401
imp 402 89
imp 262 403
imp 404 89
imp 395 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
imp 183 118
all 413
all 414
= 59 122
imp 416 89
all 417
imp 418 89
= 59 137
imp 420 89
all 421
imp 422 89
imp 419 304
imp 423 424
all 425
imp 426 89
imp 304 427
imp 428 89
imp 429 89
imp 419 430
imp 431 89
imp 423 304
imp 419 433
all 434
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 304 439
imp 440 89
imp 432 441
all 442
all 443
all 444
= 375 17
imp 446 89
all 447
imp 448 89
= 375 18
imp 450 89
all 451
imp 452 89
= 375 5
imp 454 89
all 455
imp 456 89
imp 453 457
imp 449 458
all 459
all 460
all 461
imp 453 449
imp 457 463
all 464
all 465
all 466
+ 17 158
+ 0 375
= 468 469
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
imp 476 290
all 477
all 478
v n5
* 480 5
+ 137 481
* 480 1
+ 122 483
= 482 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
+ 122 481
+ 17 483
= 492 493
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
= 482 493
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 500 507
imp 491 508
all 509
all 510
all 511
all 512
* 137 5
+ 122 514
* 137 1
+ 17 516
= 515 517
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
+ 17 514
+ 122 516
= 525 526
imp 527 89
all 528
imp 529 89
imp 530 89
all 531
imp 532 89
imp 524 533
all 534
all 535
all 536
= 516 122
imp 538 89
all 539
imp 540 89
imp 524 500
imp 541 542
all 543
all 544
all 545
all 546
imp 290 476
all 548
all 549
= 59 480
imp 551 89
all 552
imp 553 89
imp 554 304
imp 423 555
all 556
imp 557 89
imp 423 558
imp 559 89
imp 560 89
imp 419 561
imp 562 89
imp 419 555
all 564
imp 565 89
imp 423 566
imp 567 89
imp 568 89
imp 304 569
imp 570 89
imp 563 571
imp 491 572
all 573
all 574
all 575
all 576
imp 368 393
= 7 137
imp 579 89
all 580
imp 581 89
* 122 17
+ 583 1
= 584 137
imp 585 89
imp 582 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 374 591
imp 592 89
imp 578 593
imp 594 89
imp 358 595
all 596
all 597
all 598
all 599
imp 393 201
imp 262 361
imp 602 89
imp 601 603
imp 604 89
imp 605 89
all 606
imp 607 89
all 608
all 609
s 480
= 253 611
imp 612 89
all 613
imp 614 89
* 252 5
+ 616 122
= 617 480
* 252 1
+ 619 17
= 620 480
imp 621 214
imp 618 622
imp 615 623
all 624
all 625
all 626
all 627
all 628
all 629
+ 331 1
= 631 480
imp 632 89
all 633
imp 634 89
* 137 122
+ 636 17
= 637 480
imp 638 89
imp 635 639
imp 640 89
= 7 480
imp 642 89
all 643
imp 644 89
+ 514 1
= 646 480
imp 647 89
imp 645 648
imp 649 89
= 122 5
= 17 1
imp 652 89
imp 651 653
imp 654 89
imp 650 655
imp 641 656
all 657
all 658
all 659
all 660
all 661
all 662
imp 387 358
imp 595 664
imp 374 665
all 666
all 667
all 668
all 669
imp 387 355
imp 595 671
all 672
all 673
all 674
all 675
+ 137 375
= 468 677
imp 678 89
all 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 407 684
all 685
all 686
all 687
= 122 0
= 5 17
imp 689 690
= 258 137
imp 692 89
all 693
imp 694 89
= 179 137
imp 696 89
all 697
imp 698 89
+ 516 17
= 700 122
imp 701 89
all 702
imp 703 89
imp 704 89
imp 699 705
imp 706 89
imp 695 707
imp 708 89
imp 691 709
imp 710 89
imp 554 433
all 712
imp 713 89
imp 419 714
imp 715 89
imp 716 89
imp 423 717
imp 718 89
imp 571 719
imp 711 720
all 721
all 722
all 723
all 724
= 25 122
imp 726 89
all 727
imp 728 89
imp 432 89
all 730
imp 731 89
imp 729 732
all 733
all 734
all 735
all 732
all 737
imp 290 457
imp 449 739
all 740
all 741
all 742
* 583 1
= 744 158
imp 745 89
all 746
imp 747 89
imp 290 748
all 749
all 750
all 751
imp 368 89
imp 748 290
imp 753 754
all 755
all 756
all 757
= 375 480
imp 759 89
all 760
imp 761 89
= 375 137
imp 763 89
all 764
imp 765 89
v n6
= 59 767
imp 768 89
all 769
imp 770 89
imp 554 423
imp 771 772
all 773
imp 774 89
imp 766 775
imp 776 89
imp 777 89
imp 762 778
imp 779 89
* 17 480
= 59 781
imp 782 89
all 783
imp 784 89
* 17 137
= 59 786
imp 787 89
all 788
imp 789 89
* 17 122
= 59 791
imp 792 89
all 793
imp 794 89
imp 790 795
imp 785 796
imp 780 797
all 798
all 799
all 800
all 801
all 802
imp 114 290
all 804
all 805
= 1 51
imp 304 807
imp 419 808
all 809
= 55 17
imp 811 89
all 812
imp 813 89
= 59 51
imp 815 89
all 816
imp 817 89
imp 304 818
imp 419 819
all 820
imp 821 89
imp 97 822
imp 823 89
imp 824 89
imp 814 825
imp 826 89
imp 810 827
all 828
all 829
= 375 69
imp 831 89
all 832
imp 833 89
imp 449 834
all 835
all 836
all 837
imp 419 807
imp 304 839
all 840
= 59 583
imp 842 89
all 843
imp 844 89
imp 845 419
imp 419 845
imp 847 89
imp 846 848
imp 849 89
imp 841 850
all 851
all 852
all 853
imp 423 807
imp 554 855
all 856
= 158 70
= 516 5
imp 859 89
all 860
imp 861 89
imp 858 862
imp 857 863
all 864
all 865
all 866
all 867
imp 810 841
all 869
all 870
= 122 17
hyp
= 123 137
imp 874 89
all 875
imp 876 89
+ 480 1
= 878 5
imp 879 89
all 880
imp 881 89
= 8 480
imp 883 89
all 884
imp 885 89
= 137 1
imp 886 887
imp 882 888
spec 224 122 873
spec 889 17 890
= 631 137
imp 892 89
all 893
imp 894 89
imp 895 89
= 253 5
imp 897 89
all 898
imp 899 89
imp 900 89
= 8 137
imp 902 89
all 903
imp 904 89
imp 901 905
spec 250 17 873
spec 906 122 907
= 69 158
s 583
+ 910 1
= 911 156
imp 912 89
all 913
imp 914 89
s 636
+ 916 1
= 917 5
imp 918 89
all 919
imp 920 89
= 583 1
imp 922 89
imp 921 923
spec 199 69 873
spec 924 158 925
= 25 17
imp 927 89
all 928
imp 929 89
= 253 480
imp 931 89
all 932
imp 933 89
= 917 481
imp 935 89
all 936
imp 937 89
imp 131 938
imp 374 939
imp 934 940
+ 611 1
= 942 767
imp 943 89
all 944
imp 945 89
* 480 17
s 947
+ 948 1
* 767 5
= 949 950
imp 951 89
all 952
imp 953 89
imp 118 954
imp 262 955
imp 946 956
all 957
s 767
+ 959 1
= 960 122
imp 961 89
all 962
imp 963 89
* 767 17
s 965
+ 966 1
= 967 158
imp 968 89
all 969
imp 970 89
imp 118 971
imp 262 972
imp 964 973
all 974
all 975
spec 274 17 873
spec 976 122 977
spec 958 5 978
spec 941 5 979
mp 895 980 873
mp 262 981 873
spec 107 5 873
mp 930 982 983
mp 915 926 984
= 1 156
= 156 1
= 156 516
imp 419 652
imp 457 989
spec 307 5 873
spec 990 1 991
* 5 17
= 993 375
imp 554 807
imp 419 995
all 996
imp 771 807
imp 423 998
all 999
= 791 516
imp 1001 457
imp 1000 1002
v n7
= 59 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 807
imp 554 1009
all 1010
= 158 483
imp 1012 862
imp 1011 1013
all 1014
imp 771 855
all 1016
= 514 70
= 483 5
imp 1019 89
all 1020
imp 1021 89
imp 1018 1022
imp 1017 1023
all 1024
all 1025
spec 867 5 873
spec 1026 122 1027
spec 1015 17 1028
spec 1003 1 1029
imp 554 839
all 1031
imp 771 808
all 1033
imp 304 998
all 1035
imp 1034 1036
spec 870 122 873
spec 1037 5 1038
mp 1032 1039 873
mp 997 1030 1040
= 791 1
= 1 514
refl 375
law 1044
subst 1043 375 69 873 1045
= 1 583
* 1 122
= 375 1048
spec 66 17 873
spec 1049 5 1050
refl 69
law 1052
subst 1047 69 993 1051 1053
subst 1042 69 375 1046 1054
mp 994 1041 1055
mp 290 992 1056
= 1048 69
imp 304 855
all 1059
* 5 137
= 1061 375
imp 1062 290
imp 997 1063
= 69 516
imp 1065 457
imp 1000 1066
all 1067
spec 867 1 873
spec 866 17 1069
spec 1068 122 1070
spec 1064 5 1071
imp 423 808
all 1073
imp 554 808
all 1075
imp 304 995
all 1077
imp 1076 1078
spec 870 17 873
spec 1079 1 1080
mp 1074 1081 873
mp 1060 1072 1082
= 1061 1
* 1 137
= 516 1085
spec 66 122 873
spec 1086 1 1087
subst 1043 375 1048 1088 1045
subst 1084 375 69 873 1089
mp 1058 1083 1090
mp 304 1057 1091
refl 158
law 1093
subst 988 5 1 1092 1094
subst 987 375 69 873 1095
subst 986 158 69 1096 1094
mp 909 985 1097
intro 1098
mp 896 908 1099
mp 142 891 1100
imp 257 89
= 942 5
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1107 886
spec 250 122 873
spec 1108 17 1109
= 158 69
= 264 583
imp 1112 89
all 1113
imp 1114 89
* 480 122
s 1116
+ 1117 1
= 1118 5
imp 1119 89
all 1120
imp 1121 89
imp 987 89
imp 1122 1123
spec 199 158 873
spec 1124 69 1125
= 942 137
imp 1127 89
all 1128
imp 1129 89
= 1118 514
imp 1131 89
all 1132
imp 1133 89
imp 131 1134
imp 374 1135
imp 1130 1136
= 960 480
imp 1138 89
all 1139
imp 1140 89
= 967 481
imp 1142 89
all 1143
imp 1144 89
imp 118 1145
imp 262 1146
imp 1141 1147
all 1148
s 1004
+ 1150 1
= 1151 122
imp 1152 89
all 1153
imp 1154 89
* 1004 17
s 1156
+ 1157 1
= 1158 158
imp 1159 89
all 1160
imp 1161 89
imp 118 1162
imp 262 1163
imp 1155 1164
all 1165
all 1166
spec 274 122 873
spec 1167 17 1168
spec 1149 5 1169
spec 1137 5 1170
mp 257 1171 873
mp 262 1172 873
mp 930 1173 983
mp 1115 1126 1174
mp 1111 1175 1096
intro 1176
mp 1102 1110 1177
mp 877 1101 1178
mp 872 873 1179
mp 114 1180 1092
intro 1181
intro 1182
intro 1183
intro 1184
intro 1185
intro 1186
gen 1187
gen 1188
gen 1189
gen 1190
intro 1191
imp 423 839
spec 1193 1 873
mp 419 1194 873
mp 304 1195 873
intro 1196
intro 1197
gen 1198
intro 1199
gen 1200
gen 1201
mp 871 1192 1202
intro 1203
* 5 122
= 516 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 862
imp 862 1209
imp 1211 89
imp 1210 1212
imp 790 304
imp 304 790
imp 1215 89
imp 1214 1216
imp 1217 89
imp 1078 1218
spec 853 1 873
spec 852 17 1220
spec 1219 122 1221
mp 857 1222 873
mp 1210 873 873
intro 1224
intro 1225
mp 1213 1223 1226
intro 1227
dne 1228
* 1 17
= 158 1230
spec 1207 5 873
spec 1049 1 1050
subst 987 70 1230 1233 873
mp 1231 1232 1234
intro 1235
mp 1209 1229 1236
intro 1237
intro 1238
gen 1239
gen 1240
gen 1241
gen 1242
mp 868 1204 1243
intro 1244
* 17 51
spec 53 17 873
= 59 158
imp 1248 89
all 1249
imp 1250 89
imp 419 818
imp 304 1252
all 1253
imp 1254 89
imp 814 1255
imp 1256 89
imp 1257 89
imp 97 1258
imp 1259 89
= 55 122
imp 1261 89
all 1262
imp 1263 89
imp 423 818
imp 419 1265
all 1266
imp 1267 89
imp 1264 1268
imp 1269 89
imp 1270 89
imp 814 1271
imp 1272 89
= 59 156
imp 1274 89
all 1275
imp 1276 89
= 59 636
imp 1278 89
all 1279
imp 1280 89
* 137 51
= 59 1282
imp 1283 89
all 1284
imp 1285 89
imp 1281 1286
imp 1277 1287
imp 1273 1288
= 55 137
imp 1290 89
all 1291
imp 1292 89
imp 554 818
imp 423 1294
all 1295
imp 1296 89
imp 1293 1297
imp 1298 89
imp 1299 89
imp 1264 1300
imp 1301 89
= 59 1246
imp 1303 89
all 1304
imp 1305 89
imp 790 1306
imp 795 1307
imp 1302 1308
all 1309
imp 771 423
imp 554 1311
all 1312
imp 1313 89
imp 762 1314
imp 1315 89
imp 1316 89
imp 766 1317
imp 1318 89
imp 785 795
imp 790 1320
imp 1319 1321
all 1322
all 1323
spec 802 1 873
spec 801 5 1325
spec 1324 51 1326
spec 1310 17 1327
spec 1289 1 1328
spec 829 1 873
spec 828 5 1330
mp 841 1331 873
mp 1260 1329 1332
= 1230 70
spec 1249 17 873
= 1 158
refl 70
law 1337
subst 1336 70 1230 1233 1338
mp 1334 1335 1339
intro 1340
mp 1251 1333 1341
mp 845 1342 873
subst 290 1246 17 1247 1343
intro 1344
mp 846 873 1345
= 70 137
imp 1347 89
all 1348
imp 1349 89
= 70 514
imp 1351 89
all 1352
imp 1353 89
imp 1350 1354
spec 837 1 873
spec 836 17 1356
spec 1355 5 1357
mp 419 1358 873
intro 1359
mp 847 1346 1360
intro 1361
intro 1362
gen 1363
gen 1364
gen 1365
mp 854 1245 1366
intro 1367
= 516 583
imp 1369 89
all 1370
imp 1371 89
* 122 64
= 1373 69
spec 1370 64 873
* 137 993
= 1376 1
* 375 5
* 514 17
= 1379 1230
refl 1378
law 1381
subst 1380 375 17 873 1382
= 1 1379
* 514 1
* 137 59
= 1385 1386
* 481 1
* 480 59
= 1388 1389
all 1390
spec 86 122 873
spec 1391 1 1392
spec 1387 5 1393
subst 1384 1378 1373 1394 1382
subst 1377 1378 69 1383 1395
mp 1374 1375 1396
intro 1397
mp 1372 873 1398
intro 1399
gen 1400
mp 448 873 1401
intro 1402
dne 1403
intro 1404
gen 1405
gen 1406
gen 1407
mp 838 1368 1408
intro 1409
spec 97 5 873
mp 814 873 1411
spec 97 1 873
mp 97 873 1413
spec 805 1 873
spec 804 51 1415
mp 807 1416 1196
intro 1417
intro 1418
gen 1419
mp 821 1414 1420
intro 1421
mp 824 1412 1422
intro 1423
intro 1424
gen 1425
gen 1426
mp 830 1410 1427
intro 1428
spec 92 5 873
subst 457 5 1 873 1430
intro 1431
gen 1432
gen 1433
mp 806 1429 1434
intro 1435
imp 393 89
* 122 767
= 59 1438
imp 1439 89
all 1440
imp 1441 89
* 122 480
= 59 1443
imp 1444 89
all 1445
imp 1446 89
* 137 1004
= 59 1448
imp 1449 89
all 1450
imp 1451 89
* 137 767
= 59 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 304
imp 1452 1458
all 1459
imp 1460 89
imp 1447 1461
imp 1462 89
imp 1463 89
imp 1442 1464
imp 1465 89
imp 1466 89
all 1467
v n8
* 480 1469
= 59 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 424
all 1475
imp 1476 89
imp 304 1477
imp 1478 89
imp 1479 89
imp 1452 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
spec 737 1061 873
spec 1485 1205 1486
* 122 137
= 70 1488
imp 1489 89
all 1490
imp 1491 89
= 375 1443
imp 1493 89
all 1494
imp 1495 89
= 375 1438
imp 1497 89
all 1498
imp 1499 89
mp 1463 873 873
intro 1501
intro 1502
mp 1465 873 1503
intro 1504
dne 1505
mp 1460 873 873
intro 1507
intro 1508
mp 1462 1506 1509
intro 1510
dne 1511
spec 1459 17 1512
= 781 781
spec 1498 480 873
refl 781
law 1516
mp 1514 1515 1517
intro 1518
mp 1500 1513 1519
= 786 786
spec 1494 137 873
refl 786
law 1523
mp 1521 1522 1524
intro 1525
mp 1496 1520 1526
* 137 480
= 375 1528
imp 1529 89
all 1530
imp 1531 89
= 70 1528
imp 1533 89
all 1534
imp 1535 89
imp 457 862
imp 541 1537
= 483 17
imp 1539 89
all 1540
imp 1541 89
imp 290 1022
imp 1542 1543
all 1544
spec 742 17 873
spec 1545 5 1546
spec 1538 1488 1547
= 375 1453
imp 1549 89
all 1550
imp 1551 89
= 375 1448
imp 1553 89
all 1554
imp 1555 89
* 480 1004
= 59 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 419
imp 1474 1562
= 70 1453
imp 1564 89
all 1565
imp 1566 89
all 1563
imp 1568 89
imp 1567 1569
= 70 1448
imp 1571 89
all 1572
imp 1573 89
imp 1570 89
imp 1575 89
imp 1574 1576
mp 1575 873 873
intro 1578
intro 1579
mp 1577 873 1580
intro 1581
dne 1582
mp 1568 873 873
intro 1584
intro 1585
mp 1570 1583 1586
intro 1587
dne 1588
spec 1563 17 1589
mp 1556 1590 873
mp 1552 1591 873
mp 449 1548 1592
* 480 767
= 59 1594
imp 1595 89
all 1596
imp 1597 89
* 947 1
= 1599 481
imp 1600 89
all 1601
imp 1602 89
imp 290 1603
* 965 1
= 1605 950
imp 1606 89
all 1607
imp 1608 89
imp 290 1609
all 1610
spec 751 122 873
spec 1611 1 1612
spec 1604 137 1613
= 59 1469
imp 1615 89
all 1616
imp 1617 89
imp 1008 771
imp 1618 1619
= 483 767
imp 1621 89
all 1622
imp 1623 89
all 1620
imp 1625 89
imp 1624 1626
= 483 1004
imp 1628 89
all 1629
imp 1630 89
imp 1627 89
imp 1632 89
imp 1631 1633
mp 1632 873 873
intro 1635
intro 1636
mp 1634 873 1637
intro 1638
dne 1639
mp 1625 873 873
intro 1641
intro 1642
mp 1627 1640 1643
intro 1644
dne 1645
spec 1620 1 1646
= 1385 1448
imp 1648 89
all 1649
imp 1650 89
imp 689 89
= 137 0
imp 1653 89
imp 1603 290
imp 1654 1655
= 480 0
imp 1657 89
imp 1609 290
imp 1658 1659
all 1660
spec 757 122 873
spec 1661 1 1662
spec 1656 767 1663
mp 1652 1664 873
subst 1043 375 5 873 1045
mp 1574 873 873
intro 1667
intro 1668
mp 1577 873 1669
intro 1670
dne 1671
subst 1474 5 375 1666 1672
mp 1651 1665 1673
mp 1008 1647 1674
= 1385 1453
imp 1676 89
all 1677
imp 1678 89
spec 1656 480 1663
mp 1652 1680 873
mp 1567 873 873
intro 1682
intro 1683
mp 1570 1583 1684
intro 1685
dne 1686
subst 1561 5 375 1666 1687
mp 1679 1681 1688
mp 771 1675 1689
mp 554 1614 1690
subst 1598 375 5 873 1691
mp 1536 1593 1692
mp 1532 873 1693
intro 1694
gen 1695
mp 456 1527 1696
intro 1697
dne 1698
mp 1492 873 1699
intro 1700
gen 1701
mp 1468 1487 1702
intro 1703
dne 1704
mp 795 873 1705
intro 1706
= 1 791
= 1048 0
refl 5
law 1710
subst 394 5 0 873 1711
spec 49 17 873
subst 1709 0 5 1712 1713
refl 993
law 1715
subst 1708 993 0 1714 1716
spec 102 1 873
subst 290 0 993 1717 1718
mp 795 873 1719
intro 1720
mp 1437 1707 1721
intro 1722
dne 1723
intro 1724
intro 1725
intro 1726
gen 1727
gen 1728
gen 1729
gen 1730
gen 1731
mp 803 1436 1732
intro 1733
spec 447 1 873
= 137 203
imp 1736 89
all 1737
spec 208 122 873
mp 1652 1739 873
= 158 17
* 158 203
= 1742 230
* 156 203
* 122 203
= 1744 1745
= 156 122
imp 1746 1747
* 1116 203
= 1749 231
= 1116 5
imp 1750 1751
all 1752
spec 239 158 873
spec 1753 17 1754
spec 1748 1 1755
* 156 1
= 1757 375
* 156 480
= 1759 1
* 636 5
* 480 137
* 1762 17
= 1763 1
* 1 480
= 483 1765
spec 66 137 873
spec 1766 17 1767
subst 1764 156 786 1768 873
* 5 1488
= 1 1763
* 1488 5
* 1528 17
= 1773 1
* 122 1061
* 137 781
= 1776 1
* 1205 137
* 786 1
* 17 516
= 1779 1780
* 158 1
* 122 59
= 1782 1783
all 1784
spec 86 5 873
spec 1785 122 1786
spec 1781 137 1787
* 158 137
= 1759 1765
spec 1086 5 1087
refl 1789
law 1792
subst 1790 158 1205 1791 1793
= 1 1759
* 137 70
= 1757 1796
spec 1391 5 1392
spec 1797 137 1798
subst 1795 1789 1775 1799 1793
subst 1777 1789 1778 1794 1800
subst 1777 1778 1770 1788 1801
* 122 514
* 137 947
= 1804 516
spec 1766 5 1767
refl 1803
law 1807
subst 1805 514 1061 1806 1808
* 1528 1
* 137 483
= 1810 1811
spec 1391 137 1392
spec 1812 5 1813
subst 1774 1803 1775 1809 1814
subst 1774 1775 1770 1802 1815
= 1763 1230
spec 1766 122 1767
refl 1761
law 1819
subst 1817 636 1488 1818 1820
subst 1764 1772 1770 1816 1821
subst 1771 1761 1770 1822 1820
subst 1760 1778 1770 1788 1794
subst 1760 1770 1761 1823 1824
subst 1760 1761 786 1769 1825
subst 1758 137 203 873 1826
mp 1743 1756 1827
mp 1741 873 1828
intro 1829
gen 1830
mp 1738 1740 1831
intro 1832
dne 1833
mp 287 1735 1834
intro 1835
mp 449 873 1836
intro 1837
gen 1838
mp 747 873 1839
intro 1840
dne 1841
intro 1842
intro 1843
gen 1844
gen 1845
gen 1846
mp 758 1734 1847
intro 1848
* 636 1
= 1850 156
imp 1851 89
all 1852
imp 1853 89
spec 1852 1 873
= 1761 1
* 122 70
* 137 158
= 1858 516
refl 1857
law 1860
subst 1859 70 5 873 1861
* 1 791
= 1 1858
= 1858 1
* 122 1230
* 137 1205
= 1867 1
* 1 583
* 5 636
= 1870 59
spec 1086 17 1087
refl 1869
law 1873
subst 1871 583 791 1872 1874
* 1048 17
* 1061 1
* 5 516
= 1877 1878
spec 86 1 873
spec 85 122 1880
spec 1879 17 1881
* 375 17
* 514 122
= 1884 1048
refl 1883
law 1886
subst 1885 375 1048 1088 1887
= 1 1884
spec 1387 17 1393
subst 1889 1883 1866 1890 1887
subst 1868 1883 1876 1888 1891
subst 1868 1876 1869 1882 1892
subst 1868 1869 1863 1875 1893
subst 1859 70 1230 1233 1861
subst 1865 1866 1863 1894 1895
subst 1864 1857 1863 1896 1861
* 791 1
= 1772 1
* 17 1048
= 1775 1
* 1230 122
* 1205 1
* 5 375
= 1903 1904
spec 85 17 1880
spec 1905 122 1906
* 70 122
= 1789 1085
refl 1908
law 1910
subst 1909 70 1230 1233 1911
= 1 1789
all 1387
spec 86 17 873
spec 1914 1 1915
spec 1784 122 1916
subst 1913 1908 1900 1917 1911
subst 1901 1908 1902 1912 1918
subst 1901 1902 1863 1907 1919
* 17 375
= 1803 375
refl 1921
law 1923
subst 1922 375 1048 1088 1924
* 1488 1
* 122 516
= 1926 1927
spec 1914 122 1915
spec 1928 1 1929
subst 1899 1921 1900 1925 1930
subst 1899 1900 1863 1920 1931
= 1761 64
refl 744
law 1934
subst 1933 583 791 1872 1935
subst 1856 1898 1863 1932 1936
subst 1856 1863 1857 1897 1937
subst 1856 1857 158 1862 1938
mp 745 1855 1939
intro 1940
mp 1854 873 1941
intro 1942
gen 1943
mp 289 873 1944
intro 1945
dne 1946
intro 1947
gen 1948
gen 1949
gen 1950
mp 752 1849 1951
intro 1952
= 516 17
imp 1954 89
all 1955
imp 1956 89
= 483 122
imp 1958 89
all 1959
imp 1960 89
= 1386 17
spec 1959 59 873
* 480 69
= 1964 1
* 947 5
= 1966 1
= 1966 64
refl 1385
law 1969
subst 1968 514 122 873 1970
subst 1967 375 17 873 1971
= 1 1966
* 480 70
= 1599 1974
* 950 1
* 767 59
= 1976 1977
all 1978
spec 86 137 873
spec 1979 5 1980
spec 1975 1 1981
subst 1973 1385 1386 1982 1970
subst 1965 1385 17 1972 1983
mp 1962 1963 1984
intro 1985
mp 1961 873 1986
intro 1987
gen 1988
mp 448 873 1989
intro 1990
dne 1991
mp 1957 873 1992
intro 1993
gen 1994
mp 448 873 1995
intro 1996
dne 1997
intro 1998
intro 1999
gen 2000
gen 2001
gen 2002
mp 743 1953 2003
intro 2004
= 123 122
imp 2006 89
all 2007
imp 2008 89
imp 554 424
all 2010
imp 2011 89
imp 304 2012
imp 2013 89
imp 2014 89
imp 423 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2009 2020
= 25 137
imp 2022 89
all 2023
imp 2024 89
imp 2025 732
all 2026
spec 735 5 873
spec 2027 5 2028
spec 2021 1 2029
mp 930 2030 983
gen 2031
gen 2032
mp 738 2005 2033
intro 2034
= 25 331
imp 2036 89
all 2037
imp 2038 89
imp 2039 732
all 2040
all 2041
imp 735 2042
all 2043
= 25 0
imp 2045 89
all 2046
imp 2047 89
imp 2048 732
all 2049
all 2050
ind 735
imp 419 314
all 2053
imp 2054 89
imp 92 2055
imp 2056 89
imp 2057 89
imp 304 2058
imp 2059 89
spec 730 1 873
= 70 17
imp 2062 89
all 2063
imp 2064 89
imp 419 419
imp 304 2066
all 2067
imp 2068 89
imp 2065 2069
imp 2070 89
imp 2071 89
imp 290 2072
imp 2073 89
spec 312 5 873
mp 2048 2075 873
subst 394 5 0 2076 1711
spec 322 1 873
subst 2074 0 5 2077 2078
mp 2060 2061 2079
intro 2080
intro 2081
gen 2082
gen 2083
mp 2051 2052 2084
= 1 5
imp 368 2086
= 376 17
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 353 2092
imp 2093 89
imp 374 2094
imp 2095 89
imp 2087 2096
imp 2097 89
imp 2098 89
all 2099
spec 411 1 873
spec 410 5 2101
imp 719 89
all 2103
imp 2104 89
imp 571 89
all 2106
= 25 480
imp 2108 89
all 2109
imp 2110 89
imp 2111 732
= 25 767
imp 2113 89
all 2114
imp 2115 89
imp 2116 732
all 2117
spec 2118 1 873
spec 2112 17 2119
= 7 252
imp 2121 89
all 2122
imp 2123 89
spec 414 1 873
spec 413 122 2125
= 123 252
imp 2127 89
all 2128
imp 2129 89
= 138 5
imp 2131 89
all 2132
imp 2133 89
imp 2134 196
imp 699 2135
= 631 17
imp 2137 89
all 2138
imp 2139 89
= 631 5
imp 2141 89
all 2142
imp 2143 89
imp 118 2144
imp 2140 2145
all 2146
spec 135 203 873
spec 2147 17 2148
spec 2136 331 2149
mp 2095 873 873
intro 2151
intro 2152
mp 2097 873 2153
intro 2154
dne 2155
= 0 17
imp 2157 89
= 2 122
imp 2159 89
all 2160
imp 2161 89
= 0 1
imp 2163 89
imp 2164 279
imp 112 2165
spec 220 0 873
spec 2166 17 2167
spec 112 17 873
mp 2162 2168 2169
refl 0
law 2171
subst 201 0 17 873 2172
mp 368 873 2173
intro 2174
mp 2158 2170 2175
mp 374 2156 2176
mp 353 873 873
intro 2178
intro 2179
mp 2093 2177 2180
intro 2181
dne 2182
mp 353 2150 2183
mp 2130 2184 873
mp 2124 2126 2185
mp 905 2120 2186
imp 771 555
all 2188
imp 2189 89
imp 423 2190
imp 2191 89
imp 2192 89
imp 554 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
spec 2196 1 873
= 17 122
imp 1653 2200
= 258 480
imp 2202 89
all 2203
imp 2204 89
+ 483 122
= 2206 137
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 635 2211
imp 2212 89
imp 2205 2213
imp 2214 89
imp 2201 2215
imp 2216 89
imp 771 304
imp 423 2218
all 2219
imp 2220 89
imp 554 2221
imp 2222 89
imp 2223 89
imp 419 2224
imp 2225 89
imp 2226 2195
imp 2217 2227
= 5 137
imp 1657 2229
= 258 767
imp 2231 89
all 2232
imp 2233 89
= 179 767
imp 2235 89
all 2236
imp 2237 89
* 767 1
+ 2239 17
= 2240 480
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
imp 2234 2247
imp 2248 89
imp 2230 2249
imp 2250 89
imp 1008 304
imp 419 2252
all 2253
imp 2254 89
imp 771 2255
imp 2256 89
imp 2257 89
imp 304 2258
imp 2259 89
imp 1008 2218
all 2261
imp 2262 89
imp 554 2263
imp 2264 89
imp 2265 89
imp 771 2266
imp 2267 89
imp 2260 2268
imp 2251 2269
all 2270
= 767 0
imp 2272 690
= 258 1004
imp 2274 89
all 2275
imp 2276 89
= 179 1004
imp 2278 89
all 2279
imp 2280 89
* 1004 1
+ 2282 17
= 2283 122
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2281 2288
imp 2289 89
imp 2277 2290
imp 2291 89
imp 2273 2292
imp 2293 89
imp 1618 304
imp 419 2295
all 2296
imp 2297 89
imp 1008 2298
imp 2299 89
imp 2300 89
imp 304 2301
imp 2302 89
imp 1618 433
all 2304
imp 2305 89
imp 419 2306
imp 2307 89
imp 2308 89
imp 1008 2309
imp 2310 89
imp 2303 2311
imp 2294 2312
all 2313
all 2314
spec 724 122 873
spec 2315 17 2316
spec 2271 5 2317
spec 2228 1 2318
mp 711 2319 873
mp 571 2320 873
mp 719 2199 2321
intro 2322
mp 2198 873 2323
intro 2324
gen 2325
mp 2107 2187 2326
intro 2327
dne 2328
mp 2105 873 2329
intro 2330
gen 2331
mp 2100 2102 2332
intro 2333
dne 2334
mp 732 873 2335
intro 2336
subst 2074 0 5 1712 2078
mp 2060 2061 2338
intro 2339
mp 732 873 2340
intro 2341
mp 1437 2337 2342
intro 2343
dne 2344
intro 2345
gen 2346
gen 2347
intro 2348
gen 2349
mp 2044 2085 2350
mp 736 2035 2351
intro 2352
imp 554 2218
all 2354
imp 2355 89
imp 554 2356
imp 2357 89
imp 2358 89
imp 423 2359
imp 2360 89
imp 2361 2195
imp 771 424
all 2363
imp 2364 89
imp 304 2365
imp 2366 89
imp 2367 89
imp 554 2368
imp 2369 89
imp 419 2218
all 2371
imp 2372 89
imp 554 2373
imp 2374 89
imp 2375 89
imp 304 2376
imp 2377 89
imp 2370 2378
all 2379
spec 444 17 873
spec 2380 122 2381
spec 2362 1 2382
+ 137 483
= 492 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
+ 137 950
+ 480 2239
= 2392 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2226 2361
imp 2400 2401
* 1004 5
+ 480 2403
+ 122 2282
= 2404 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 554 2252
all 2413
imp 2414 89
imp 771 2415
imp 2416 89
imp 2417 89
imp 423 2418
imp 2419 89
imp 2420 2260
imp 2412 2421
all 2422
* 1469 5
+ 137 2424
* 1469 1
+ 122 2426
= 2425 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 423 2295
all 2435
imp 2436 89
imp 1008 2437
imp 2438 89
imp 2439 89
imp 419 2440
imp 2441 89
imp 2442 2303
imp 2434 2443
all 2444
all 2445
spec 576 122 873
spec 2446 5 2447
spec 2423 17 2448
spec 2402 1 2449
imp 1653 369
+ 483 5
= 2452 137
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 645 2457
imp 2458 89
imp 2205 2459
imp 2460 89
imp 2451 2461
imp 2462 89
+ 17 950
= 2464 2393
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2463 2471
= 1 137
imp 393 2473
= 396 480
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 244 2479
imp 2480 89
imp 262 2481
imp 2482 89
imp 2474 2483
imp 2484 89
+ 767 375
= 468 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2485 2493
all 2494
spec 687 17 873
spec 2495 122 2496
spec 2472 5 2497
mp 711 2498 873
mp 2391 2450 2499
mp 571 2500 873
mp 563 2383 2501
intro 2502
intro 2503
gen 2504
gen 2505
gen 2506
gen 2507
mp 725 2353 2508
intro 2509
imp 368 201
+ 158 1
= 2512 137
imp 2513 89
imp 582 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 374 2519
imp 2520 89
imp 2511 2521
imp 2522 89
imp 2523 89
all 2524
= 354 480
imp 2526 89
imp 353 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 262 2532
imp 2533 89
imp 601 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
spec 609 17 873
spec 2539 5 2540
+ 480 516
= 515 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
spec 2547 1 873
+ 5 70
* 17 0
+ 122 2552
= 2551 2553
spec 679 0 873
= 468 1
+ 158 17
= 2557 1
* 122 0
+ 137 2559
= 1 2560
= 2560 1
+ 122 0
add0 122
law 2564
= 2560 138
mul0 17
law 2567
refl 2553
law 2569
subst 2566 2552 0 2568 2570
subst 2562 2563 122 2565 2571
subst 2561 2553 122 2572 2570
= 5 122
imp 368 2574
= 179 122
imp 2576 89
all 2577
imp 2578 89
+ 375 17
= 2580 137
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2579 2585
imp 2586 89
imp 374 2587
imp 2588 89
imp 2575 2589
imp 2590 89
imp 689 393
= 157 480
imp 2593 89
imp 645 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 695 2599
imp 2600 89
imp 2592 2601
imp 2602 89
imp 689 2473
+ 516 5
= 2605 480
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 582 2610
imp 2611 89
imp 695 2612
imp 2613 89
imp 2604 2614
imp 2615 89
imp 2616 2513
imp 2603 2617
imp 1653 393
= 7 767
imp 2620 89
all 2621
imp 2622 89
+ 947 1
= 2624 767
imp 2625 89
imp 2623 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2205 2631
imp 2632 89
imp 2619 2633
imp 2634 89
= 1 480
imp 1653 2636
= 2452 767
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 645 2642
imp 2643 89
imp 2205 2644
imp 2645 89
imp 2637 2646
imp 2647 89
imp 2648 647
imp 2635 2649
all 2650
= 584 1004
imp 2652 89
imp 582 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 374 2658
imp 2659 89
imp 578 2660
imp 2661 89
= 1 767
imp 368 2663
= 376 1004
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 353 2669
imp 2670 89
imp 374 2671
imp 2672 89
imp 2664 2673
imp 2674 89
= 354 767
imp 2675 2676
imp 2662 2677
all 2678
all 2679
spec 675 122 873
spec 2680 17 2681
spec 2651 1 2682
spec 2618 5 2683
mp 2523 2684 873
mp 2591 2685 873
subst 2558 122 2553 2573 2686
+ 1230 5
= 1 2557
= 2557 42
refl 396
law 2691
subst 2690 70 1230 1233 2692
subst 2689 396 2688 2693 2692
+ 5 1230
= 25 42
spec 15 5 873
spec 2696 1230 2697
= 468 25
refl 2551
law 2700
subst 2699 70 1230 1233 2701
subst 2556 2695 2688 2698 2702
subst 2556 2688 396 2694 2703
subst 2556 396 2553 2687 2704
mp 2554 2555 2705
intro 2706
mp 681 2550 2707
intro 2708
mp 2549 873 2709
intro 2710
gen 2711
mp 2525 2541 2712
intro 2713
dne 2714
intro 2715
gen 2716
gen 2717
gen 2718
mp 688 2510 2719
intro 2720
imp 689 368
+ 636 1
= 2723 480
imp 2724 89
imp 645 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 695 2730
imp 2731 89
imp 2722 2732
imp 2733 89
imp 2616 588
imp 2734 2735
imp 695 2736
imp 2648 650
imp 2635 2738
imp 2205 2739
all 2740
imp 2676 89
imp 353 2742
imp 2743 89
imp 2675 2744
imp 2662 2745
imp 374 2746
all 2747
all 2748
spec 669 122 873
spec 2749 17 2750
spec 2741 5 2751
spec 2737 1 2752
mp 374 2753 2176
mp 595 2754 873
mp 387 2755 873
mp 355 873 873
intro 2757
intro 2758
mp 357 2756 2759
intro 2760
dne 2761
mp 355 873 2762
intro 2763
+ 583 5
= 2765 1
mp 370 873 873
intro 2767
intro 2768
mp 386 873 2769
intro 2770
dne 2771
mp 368 2772 873
spec 3 1 873
= 2765 13
* 0 5
spec 49 5 873
= 583 1230
subst 2778 17 0 873 1053
subst 922 2776 0 2777 2779
refl 354
law 2781
subst 2775 69 0 2780 2782
subst 2766 2 1 2774 2783
subst 2766 1 122 2773 2784
mp 355 873 2785
intro 2786
mp 753 2764 2787
intro 2788
dne 2789
intro 2790
intro 2791
gen 2792
gen 2793
gen 2794
gen 2795
mp 676 2721 2796
intro 2797
mp 592 873 873
intro 2799
intro 2800
mp 594 873 2801
intro 2802
dne 2803
mp 374 2804 873
= 2765 137
imp 2806 89
imp 699 2807
imp 2808 89
= 700 480
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 699 2814
imp 2815 89
imp 635 2811
imp 2817 89
+ 1762 1
= 2819 767
imp 2820 89
imp 2623 2821
imp 2822 89
= 122 1
imp 690 89
imp 2824 2825
= 179 480
imp 2827 89
all 2828
imp 2829 89
+ 636 5
= 2831 480
imp 2832 89
imp 2830 2833
imp 2834 89
= 631 767
imp 2836 89
all 2837
imp 2838 89
+ 1762 17
= 2840 767
imp 2841 89
imp 2839 2842
imp 2843 89
+ 481 1
= 2845 767
imp 2846 89
imp 2623 2847
imp 2848 89
= 137 5
imp 2850 653
imp 2851 89
imp 2849 2852
imp 2844 2853
= 253 1004
imp 2855 89
all 2856
imp 2857 89
* 767 480
+ 2859 122
= 2860 1004
imp 2861 89
imp 2858 2862
imp 2863 89
= 7 1004
imp 2865 89
all 2866
imp 2867 89
+ 950 1
= 2869 1004
imp 2870 89
imp 2868 2871
imp 2872 89
= 480 5
imp 2824 89
imp 2874 2875
imp 2876 89
imp 2873 2877
imp 2864 2878
all 2879
= 631 1469
imp 2881 89
all 2882
imp 2883 89
* 1004 767
+ 2885 17
= 2886 1469
imp 2887 89
imp 2884 2888
imp 2889 89
= 7 1469
imp 2891 89
all 2892
imp 2893 89
+ 2403 1
= 2895 1469
imp 2896 89
imp 2894 2897
imp 2898 89
= 767 5
imp 2900 653
imp 2901 89
imp 2899 2902
imp 2890 2903
all 2904
all 2905
v n9
= 631 2907
imp 2908 89
all 2909
imp 2910 89
* 1469 122
+ 2912 17
= 2913 2907
imp 2914 89
imp 2911 2915
imp 2916 89
= 7 2907
imp 2918 89
all 2919
imp 2920 89
+ 2424 1
= 2922 2907
imp 2923 89
imp 2921 2924
imp 2925 89
imp 2926 655
imp 2917 2927
all 2928
all 2929
all 2930
v n10
= 637 2932
imp 2933 89
imp 635 2934
imp 2935 89
= 646 2932
imp 2937 89
imp 645 2938
imp 2939 89
imp 2940 655
imp 2936 2941
all 2942
all 2943
all 2944
all 2945
spec 662 480 873
spec 2946 137 2947
spec 2931 122 2948
spec 2906 5 2949
spec 2880 1 2950
spec 2854 17 2951
mp 2835 2952 873
mp 2818 2953 873
mp 690 873 873
intro 2955
intro 2956
mp 2826 2954 2957
intro 2958
dne 2959
subst 2823 5 17 2960 873
intro 2961
mp 635 873 873
mp 2810 2963 873
intro 2964
mp 2818 2962 2965
mp 641 873 2966
intro 2967
gen 2968
mp 2812 873 2969
intro 2970
dne 2971
intro 2972
mp 2813 873 873
intro 2974
intro 2975
mp 2815 873 2976
intro 2977
dne 2978
mp 2813 2973 2979
intro 2980
mp 699 873 873
intro 2982
intro 2983
mp 2815 873 2984
intro 2985
dne 2986
mp 699 2981 2987
intro 2988
imp 689 2229
imp 695 2816
imp 2991 89
imp 2990 2992
mp 2991 873 873
intro 2994
intro 2995
mp 2993 873 2996
intro 2997
dne 2998
mp 695 2999 873
mp 2816 2989 3000
intro 3001
mp 585 873 873
intro 3003
intro 3004
mp 587 873 3005
intro 3006
dne 3007
mp 585 3002 3008
intro 3009
mp 582 873 873
intro 3011
intro 3012
mp 587 873 3013
intro 3014
dne 3015
mp 582 3010 3016
intro 3017
mp 588 3018 873
mp 2809 873 3019
intro 3020
gen 3021
mp 590 2805 3022
intro 3023
dne 3024
intro 3025
intro 3026
intro 3027
gen 3028
gen 3029
gen 3030
gen 3031
mp 670 2798 3032
intro 3033
= 480 203
imp 3035 89
all 3036
spec 324 137 873
= 258 331
imp 3039 89
all 3040
imp 3041 89
= 258 252
imp 3043 89
all 3044
imp 3045 89
imp 900 279
imp 3046 3047
imp 118 279
imp 262 3049
all 3050
spec 135 51 873
spec 3051 178 3052
spec 3048 137 3053
imp 112 329
spec 185 0 873
spec 3055 17 3056
mp 2162 3057 2169
mp 3042 3054 3058
intro 2963
intro 3060
mp 640 873 3061
intro 3062
dne 3063
mp 635 3059 3064
mp 2205 3038 3065
= 137 17
imp 651 89
imp 3067 3068
imp 3069 89
= 253 6
imp 3071 89
all 3072
imp 3073 89
* 203 137
+ 3075 122
= 3076 767
imp 3077 89
imp 3074 3078
imp 3079 89
* 203 17
+ 3081 5
= 3082 767
imp 3083 89
imp 183 3084
imp 3085 89
= 123 480
imp 3087 89
all 3088
imp 3089 89
= 878 122
imp 3091 89
all 3092
imp 3093 89
+ 767 1
= 3095 5
imp 3096 89
all 3097
imp 3098 89
= 8 767
imp 3100 89
all 3101
imp 3102 89
= 480 1
imp 3103 3104
imp 3099 3105
spec 224 137 873
spec 3106 17 3107
= 631 178
imp 3109 89
all 3110
imp 3111 89
* 6 122
+ 3113 17
= 3114 1004
+ 58 137
= 3116 1004
imp 3117 905
imp 3115 3118
imp 3112 3119
= 253 331
imp 3121 89
all 3122
imp 3123 89
* 178 5
+ 3125 122
= 3126 1469
* 178 1
+ 3128 480
= 3129 1469
imp 3130 214
imp 3127 3131
imp 3124 3132
all 3133
= 942 252
imp 3135 89
all 3136
imp 3137 89
* 331 5
+ 3139 137
= 3140 2907
+ 336 17
= 3142 2907
imp 3143 214
imp 3141 3144
imp 3138 3145
all 3146
all 3147
= 617 2932
= 620 2932
imp 3150 214
imp 3149 3151
imp 615 3152
all 3153
all 3154
all 3155
v n11
= 617 3157
= 620 3157
imp 3159 214
imp 3158 3160
imp 615 3161
all 3162
all 3163
all 3164
all 3165
spec 629 767 873
spec 3166 1 3167
spec 3156 5 3168
spec 3148 122 3169
spec 3134 17 3170
spec 3120 137 3171
mp 183 3172 873
mp 3083 3173 873
mp 3077 3174 873
mp 3094 3108 3175
= 942 178
imp 3177 89
all 3178
imp 3179 89
* 6 480
+ 3181 137
= 3182 1004
+ 58 17
= 3184 1004
imp 3185 3103
imp 3183 3186
imp 3180 3187
= 960 331
imp 3189 89
all 3190
imp 3191 89
+ 3125 480
= 3193 1469
+ 3128 122
= 3195 1469
imp 3196 214
imp 3194 3197
imp 3192 3198
all 3199
= 1151 252
imp 3201 89
all 3202
imp 3203 89
+ 3139 767
= 3205 2907
imp 3206 3144
imp 3204 3207
all 3208
all 3209
spec 3156 122 3168
spec 3210 5 3211
spec 3200 137 3212
spec 3188 17 3213
mp 3074 3214 873
mp 3077 3215 873
mp 3083 3216 873
mp 3090 3176 3217
mp 3067 873 3218
+ 3075 5
= 3076 3220
+ 1 137
= 3222 42
imp 3223 3067
+ 1 480
= 3225 13
imp 3226 2874
all 3227
spec 46 122 873
spec 3228 5 3229
spec 3224 3075 3230
= 3182 1
= 1004 1
= 3114 3184
refl 137
law 3235
subst 2636 137 17 3218 3236
refl 3082
law 3238
subst 3234 17 137 3237 3239
= 1 3114
subst 3241 3082 767 873 3239
subst 3233 3082 3220 3240 3242
subst 3232 767 3220 3243 873
mp 3221 3231 3244
mp 651 3219 3245
intro 3246
intro 3247
mp 3083 873 873
intro 3249
intro 3250
mp 3085 873 3251
intro 3252
dne 3253
mp 3083 3248 3254
intro 3255
mp 183 873 873
intro 3257
intro 3258
mp 3085 873 3259
intro 3260
dne 3261
mp 183 3256 3262
intro 3263
+ 1048 17
= 3265 1004
imp 3266 89
imp 2144 3267
imp 3268 89
subst 3269 480 203 873 873
mp 3086 3264 3270
intro 3271
mp 3077 873 873
intro 3273
intro 3274
mp 3079 873 3275
intro 3276
dne 3277
mp 3077 3272 3278
intro 3279
mp 3074 873 873
intro 3281
intro 3282
mp 3079 873 3283
intro 3284
dne 3285
mp 3074 3280 3286
intro 3287
+ 1765 137
= 3289 1004
imp 3290 89
imp 1106 3291
imp 3292 89
subst 3293 480 203 873 873
mp 3080 3288 3294
mp 3070 873 3295
intro 3296
gen 3297
mp 3037 3066 3298
intro 3299
dne 3300
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
gen 3307
gen 3308
mp 663 3034 3309
intro 3310
* 611 17
+ 3312 137
s 3313
+ 3314 1
= 3315 3313
imp 3316 89
all 3317
imp 3318 89
spec 191 617 873
* 611 5
+ 3321 122
+ 3322 1
= 3323 3313
imp 3324 89
all 3325
imp 3326 89
= 3315 3322
imp 3328 89
all 3329
imp 3330 89
* 959 122
+ 3332 480
s 3333
+ 3334 1
* 959 17
+ 3336 137
= 3335 3337
imp 3338 89
all 3339
imp 3340 89
+ 3337 1
= 3342 5
imp 3343 89
all 3344
imp 3345 89
= 3335 5
imp 3347 89
all 3348
imp 3349 89
imp 3346 3350
imp 3341 3351
* 1150 137
+ 3353 767
s 3354
+ 3355 1
= 3356 17
imp 3357 89
all 3358
imp 3359 89
= 3356 5
imp 3361 89
all 3362
imp 3363 89
imp 118 3364
imp 3360 3365
all 3366
s 617
spec 135 3368 873
spec 3367 620 3369
spec 3352 617 3370
+ 3312 611
+ 3372 1
= 3373 3322
imp 3374 89
all 3375
imp 3376 89
= 3315 3372
imp 3378 89
all 3379
imp 3380 89
+ 3332 959
= 3335 3382
imp 3383 89
all 3384
imp 3385 89
+ 3382 1
= 3387 5
imp 3388 89
all 3389
imp 3390 89
imp 3391 3350
imp 3386 3392
+ 616 252
spec 3367 3394 3369
spec 3393 620 3395
+ 3312 252
+ 3397 1
= 3398 3372
imp 3399 89
all 3400
imp 3401 89
= 3315 3397
imp 3403 89
all 3404
imp 3405 89
+ 3332 611
= 3335 3407
imp 3408 89
all 3409
imp 3410 89
+ 3407 1
= 3412 5
imp 3413 89
all 3414
imp 3415 89
imp 3416 3350
imp 3411 3417
+ 616 331
spec 3367 3419 3369
spec 3418 3394 3420
= 3368 3419
= 3314 1
imp 3423 3350
spec 120 3368 873
spec 3424 3419 3425
= 1 3397
addS 616 122
law 3428
refl 3419
law 3430
subst 3427 3419 3368 3429 3431
mp 3422 3426 3432
mp 3406 3421 3433
+ 3312 1
= 3435 3312
imp 3436 89
all 3437
imp 3438 89
+ 3332 1
= 3440 3332
imp 3441 89
all 3442
imp 3443 89
+ 3332 5
= 3412 3445
imp 3446 89
all 3447
imp 3448 89
imp 1106 3449
imp 3444 3450
+ 3353 1
= 3452 3353
imp 3453 89
all 3454
imp 3455 89
+ 3353 17
+ 3457 1
+ 3353 5
= 3458 3459
imp 3460 89
all 3461
imp 3462 89
imp 118 3463
imp 3456 3464
all 3465
s 1469
* 3467 480
+ 3468 1
= 3469 122
imp 3470 89
all 3471
imp 3472 89
+ 3468 17
+ 3474 1
= 3475 145
imp 3476 89
all 3477
imp 3478 89
imp 118 3479
imp 3473 3480
all 3481
all 3482
spec 154 616 873
spec 3483 616 3484
spec 3466 331 3485
spec 3451 252 3486
spec 107 616 873
mp 3439 3487 3488
mp 615 3489 873
mp 3402 3434 3490
mp 3381 3396 3491
+ 3321 1
= 3493 3322
imp 3494 89
all 3495
imp 3496 89
= 3373 3321
imp 3498 89
all 3499
imp 3500 89
= 3387 3336
imp 3502 89
all 3503
imp 3504 89
+ 3336 1
= 3506 5
imp 3507 89
all 3508
imp 3509 89
imp 3510 3391
imp 3505 3511
+ 3353 1150
+ 3513 1
= 3514 17
imp 3515 89
all 3516
imp 3517 89
= 3514 5
imp 3519 89
all 3520
imp 3521 89
imp 118 3522
imp 3518 3523
all 3524
spec 135 3394 873
spec 3525 619 3526
spec 3512 620 3527
* 611 178
+ 3529 1
= 3530 3321
imp 3531 89
all 3532
imp 3533 89
= 3373 3529
imp 3535 89
all 3536
imp 3537 89
* 959 331
= 3387 3539
imp 3540 89
all 3541
imp 3542 89
+ 3539 1
= 3544 5
imp 3545 89
all 3546
imp 3547 89
imp 3548 3391
imp 3543 3549
* 252 6
spec 3525 3551 3526
spec 3550 619 3552
= 3394 3551
= 3372 1
imp 3555 3391
spec 120 3394 873
spec 3556 3551 3557
= 1 3529
mulS 252 5
law 3560
refl 3551
law 3562
subst 3559 3551 3394 3561 3563
mp 3554 3558 3564
mp 3538 3553 3565
= 942 611
imp 3567 89
all 3568
imp 3569 89
= 960 959
imp 3571 89
all 3572
imp 3573 89
* 959 5
= 3544 3575
imp 3576 89
all 3577
imp 3578 89
imp 2144 3579
imp 3574 3580
= 1151 1150
imp 3582 89
all 3583
imp 3584 89
* 1150 17
+ 3586 1
* 1150 5
= 3587 3588
imp 3589 89
all 3590
imp 3591 89
imp 118 3592
imp 3585 3593
all 3594
+ 3467 1
= 3596 122
imp 3597 89
all 3598
imp 3599 89
* 3467 17
+ 3601 1
= 3602 158
imp 3603 89
all 3604
imp 3605 89
imp 118 3606
imp 3600 3607
all 3608
all 3609
spec 167 252 873
spec 3610 252 3611
spec 3595 6 3612
spec 3581 1 3613
spec 107 252 873
mp 3570 3614 3615
mp 196 3616 873
mp 3534 3566 3617
mp 3501 3528 3618
= 620 620
spec 3495 17 873
refl 620
law 3622
mp 3620 3621 3623
intro 3624
mp 3497 3619 3625
mp 3377 3492 3626
mp 3331 3371 3627
= 620 617
= 3322 1
imp 3630 3346
spec 120 620 873
spec 3631 617 3632
= 1 3313
refl 617
law 3635
subst 3634 617 480 873 3636
subst 3630 480 617 3637 873
mp 3629 3633 3638
mp 3327 3628 3639
mp 3319 3320 3640
intro 3641
imp 214 89
spec 246 1 873
spec 245 5 3644
mp 3643 3645 873
mp 196 3642 3646
intro 3647
dne 3648
intro 3649
intro 3650
intro 3651
gen 3652
gen 3653
gen 3654
gen 3655
gen 3656
gen 3657
mp 630 3311 3658
intro 3659
= 354 137
imp 3661 89
imp 353 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 279 3670
spec 366 5 873
spec 3671 1 3672
spec 2166 1 2167
spec 112 1 873
mp 112 3674 3675
subst 201 0 1 873 2172
mp 201 873 3677
intro 3678
mp 2164 3676 3679
mp 279 3673 3680
imp 2525 89
imp 689 201
imp 650 89
all 3684
imp 3685 89
imp 695 3686
imp 3687 89
imp 3683 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
spec 3691 5 873
imp 588 2734
imp 650 2635
all 3696
imp 2744 2662
all 3698
all 3699
spec 599 122 873
spec 3700 17 3701
spec 3697 5 3702
spec 3695 1 3703
mp 358 3704 873
mp 595 3694 3705
intro 3706
mp 3693 873 3707
intro 3708
gen 3709
mp 360 873 3710
intro 3711
dne 3712
mp 3682 873 3713
intro 3714
gen 3715
mp 363 3681 3716
intro 3717
dne 3718
mp 608 873 3719
intro 3720
= 0 0
imp 201 3722
* 5 0
+ 3724 1
= 3725 17
imp 3726 89
imp 244 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 279 3732
imp 3733 89
imp 3723 3734
imp 3735 89
spec 606 0 873
intro 2172
mp 3723 873 3738
imp 279 2164
spec 199 0 873
spec 3740 1 3741
mp 279 3742 873
refl 1
law 3744
subst 2086 1 0 873 3745
mp 2163 3743 3746
intro 3747
dne 3748
intro 3749
mp 3733 3739 3750
intro 3751
mp 3736 3737 3752
intro 3753
mp 608 873 3754
intro 3755
mp 202 3721 3756
intro 3757
dne 3758
gen 3759
gen 3760
mp 610 3660 3761
intro 3762
spec 3740 17 3741
= 258 178
imp 3765 89
all 3766
imp 3767 89
imp 196 279
imp 3768 3769
spec 3051 203 3052
spec 3770 17 3771
spec 3055 1 3056
mp 112 3773 3675
mp 329 3772 3774
mp 357 873 2180
intro 3776
dne 3777
mp 353 3775 3778
mp 374 3764 3779
refl 17
law 3781
subst 369 17 0 873 3782
mp 2157 3780 3783
intro 3784
dne 3785
intro 3786
mp 578 873 3787
spec 589 1 873
mp 358 3789 873
intro 3790
intro 3791
mp 592 3788 3792
intro 3793
intro 3794
gen 3795
gen 3796
gen 3797
gen 3798
mp 600 3763 3799
intro 3800
+ 122 69
+ 0 70
= 3802 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
spec 478 1 873
spec 477 5 3811
+ 137 69
= 3813 3803
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
+ 137 70
= 3802 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
+ 137 158
+ 480 375
= 3829 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
+ 480 158
+ 17 375
= 3838 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
= 3829 3839
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3846 3853
imp 3837 3854
+ 480 514
= 3856 526
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
= 3856 517
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 524 3870
imp 3863 3871
all 3872
spec 512 1 873
spec 511 5 3874
spec 3873 17 3875
spec 3855 0 3876
+ 122 70
= 3813 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
= 468 3830
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3846 3892
spec 536 1 873
spec 535 17 3894
spec 3893 5 3895
= 70 480
imp 3897 89
all 3898
imp 3899 89
+ 480 950
+ 17 2239
= 3901 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 3846
imp 3900 3910
= 375 767
imp 3912 89
all 3913
imp 3914 89
+ 122 2403
+ 17 2282
= 3916 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 524
imp 3915 3925
all 3926
spec 546 1 873
spec 545 122 3928
spec 3927 17 3929
spec 3911 5 3930
mp 560 873 873
intro 3932
intro 3933
mp 562 873 3934
intro 3935
dne 3936
mp 423 873 873
intro 3938
intro 3939
mp 559 3937 3940
intro 3941
dne 3942
mp 423 3931 3943
mp 491 3944 873
mp 3885 3896 3945
mp 3828 3877 3946
spec 549 1 873
spec 548 17 3948
mp 419 873 873
intro 3950
intro 3951
mp 562 873 3952
intro 3953
dne 3954
mp 419 3949 3955
mp 3820 3947 3956
mp 3810 3812 3957
mp 304 873 3958
mp 423 873 3943
imp 771 419
imp 554 3961
all 3962
imp 3963 89
imp 3900 3964
imp 3965 89
imp 3966 89
imp 1350 3967
mp 3966 873 873
intro 3969
intro 3970
mp 3968 873 3971
intro 3972
dne 3973
mp 3963 873 873
intro 3975
intro 3976
mp 3965 3974 3977
intro 3978
dne 3979
spec 3962 1 3980
+ 480 69
= 3982 3803
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
spec 477 122 3811
= 3982 3821
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
+ 767 158
= 3998 3830
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
= 3998 3839
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 3846 4012
imp 4005 4013
+ 1004 514
= 4015 526
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
= 4015 517
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 524 4029
imp 4022 4030
all 4031
spec 511 122 3874
spec 4032 17 4033
spec 4014 0 4034
+ 480 70
= 3813 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
spec 3893 122 3895
= 70 767
imp 4045 89
all 4046
imp 4047 89
= 2404 3917
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 3846
imp 4048 4056
= 375 1004
imp 4058 89
all 4059
imp 4060 89
+ 122 2424
+ 17 2426
= 4062 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 524
imp 4061 4071
all 4072
spec 545 137 3928
spec 4073 17 4074
spec 4057 122 4075
mp 554 4076 873
+ 137 2239
= 3901 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
+ 767 2403
= 4086 3917
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
+ 17 2403
+ 767 2282
= 4094 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4093 4102
+ 17 2424
= 4104 2427
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4070 4111
all 4112
spec 536 137 873
spec 4113 122 4114
spec 4103 17 4115
mp 4085 4116 873
mp 2400 4077 4117
mp 4043 4044 4118
mp 3997 4035 4119
mp 419 3949 873
mp 3820 4120 4121
mp 3989 3990 4122
mp 423 3981 4123
mp 554 4124 873
intro 4125
intro 4126
gen 4127
mp 565 3960 4128
intro 4129
mp 568 3959 4130
intro 4131
intro 4132
intro 4133
gen 4134
gen 4135
gen 4136
gen 4137
mp 577 3801 4138
intro 4139
+ 0 516
= 515 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
+ 17 2559
= 4149 469
imp 4150 89
all 4151
imp 4152 89
spec 4146 0 873
+ 5 2552
= 4155 3803
spec 4151 1 873
= 4149 1
= 158 1
+ 0 158
= 1 4160
= 4160 1
+ 0 1230
spec 3 1230 873
= 4160 2
refl 3803
law 4166
subst 4165 70 1230 1233 4167
subst 4162 4163 1230 4164 4168
subst 4161 3803 1230 4169 4167
subst 4159 1230 3803 4170 1233
subst 1336 70 5 873 1338
subst 652 70 3803 4171 4172
+ 5 0
add0 5
law 4175
= 4149 25
refl 4155
law 4178
subst 4177 2552 0 2568 4179
subst 4158 4174 5 4176 4180
subst 4158 5 3803 4173 4181
mp 4156 4157 4182
intro 4183
mp 4153 4154 4184
intro 4185
mp 4148 873 4186
intro 4187
gen 4188
mp 289 873 4189
intro 4190
dne 4191
intro 4192
gen 4193
gen 4194
mp 550 4140 4195
intro 4196
+ 122 2239
= 2392 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
+ 137 2282
= 2404 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
+ 767 2424
+ 480 2426
= 4214 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
* 1004 583
+ 480 4223
= 4224 4206
imp 4225 89
all 4226
imp 4227 89
spec 4220 69 873
* 767 69
+ 137 4230
* 767 70
+ 122 4232
= 4231 4233
spec 4226 70 873
= 4224 1
* 965 5
+ 137 4237
* 1004 122
* 4239 17
+ 480 4240
= 4241 1
+ 480 965
= 4243 1
= 2392 1
+ 122 1605
* 4239 5
+ 137 4247
= 4248 1
* 17 767
* 1 4250
+ 4251 122
* 1004 158
+ 137 4253
= 1 4254
= 4254 1
+ 122 4251
= 138 3222
spec 15 122 873
spec 4258 4251 4259
= 4254 138
= 4253 1
* 767 1230
* 1004 1205
= 4264 1
* 1 965
* 5 4239
= 4267 59
* 1 1004
= 2282 4269
spec 66 767 873
spec 4270 17 4271
refl 4266
law 4273
subst 4268 965 4250 4272 4274
* 1 767
* 4276 17
* 5 1004
* 4278 1
* 5 2282
= 4279 4280
spec 85 767 1880
spec 4281 17 4282
* 2239 17
* 2403 122
= 4285 1048
spec 4270 1 4271
refl 4284
law 4288
subst 4286 2239 4276 4287 4289
= 1 4285
* 2403 1
* 1004 59
= 4292 4293
* 2424 1
* 1469 59
= 4295 4296
all 4297
spec 86 767 873
spec 4298 1 4299
spec 4294 17 4300
subst 4291 4284 4263 4301 4289
subst 4265 4284 4277 4290 4302
subst 4265 4277 4266 4283 4303
subst 4265 4266 4251 4275 4304
= 4253 2282
refl 4232
law 4307
subst 4306 70 1230 1233 4308
subst 4262 4263 4251 4305 4309
refl 4233
law 4311
subst 4261 4232 4251 4310 4312
subst 4256 4257 4252 4260 4313
subst 4255 4233 4252 4314 4312
= 4248 138
= 4247 1
* 4250 1
* 122 1004
* 4319 5
= 4320 1
* 17 4276
* 122 4278
= 4323 1
* 1230 767
spec 1905 767 1906
* 70 767
* 158 1004
= 4328 4269
refl 4327
law 4330
subst 4329 70 1230 1233 4331
= 1 4328
spec 1784 767 1916
subst 4333 4327 4322 4334 4331
subst 4324 4327 4325 4332 4335
subst 4324 4325 4251 4326 4336
* 17 2239
* 122 2403
= 4339 375
refl 4338
law 4341
subst 4340 2239 4276 4287 4342
* 4319 1
* 122 2282
= 4344 4345
spec 1914 767 1915
spec 4346 1 4347
subst 4321 4338 4322 4343 4348
subst 4321 4322 4251 4337 4349
= 4247 64
refl 1605
law 4352
subst 4351 965 4250 4272 4353
subst 4317 4318 4251 4350 4354
refl 4246
law 4356
subst 4316 1605 4251 4355 4357
subst 4249 4257 4252 4260 4358
subst 4249 4252 4233 4315 4359
+ 137 64
= 2392 4361
= 1 4239
refl 965
law 4364
subst 4363 965 480 873 4365
refl 484
law 4367
subst 4362 480 965 4366 4368
subst 4245 4246 4233 4360 4369
subst 4244 484 4233 4370 873
+ 480 1230
= 4241 4372
refl 4238
law 4374
subst 4373 965 480 873 4375
subst 4242 482 4233 4371 4376
* 5 4250
+ 4378 137
= 1 4241
+ 137 4378
= 878 3225
spec 15 137 873
spec 4382 4378 4383
= 4241 878
= 4240 1
* 4250 5
* 4319 17
= 4388 1
* 5 767
* 17 4390
* 17 1004
* 122 4392
= 4393 1
* 993 767
= 1898 1921
spec 1785 17 1786
spec 4396 767 4397
* 69 767
* 583 1004
= 4400 4269
refl 4399
law 4402
subst 4401 69 993 1051 4403
= 1 4400
= 744 1857
spec 1914 5 1915
spec 4406 767 4407
subst 4405 4399 4391 4408 4403
subst 4394 4399 4395 4404 4409
subst 4394 4395 4378 4398 4410
* 17 950
* 122 1156
= 4413 375
spec 4270 5 4271
refl 4412
law 4416
subst 4414 950 4390 4415 4417
spec 4346 5 4347
subst 4389 4412 4391 4418 4419
subst 4389 4391 4378 4411 4420
= 4240 1230
refl 4237
law 4423
subst 4422 965 4250 4272 4424
subst 4386 4387 4378 4421 4425
subst 4385 4237 4378 4426 4375
subst 4242 4381 4379 4384 4427
subst 4380 4238 4379 4428 4375
= 4224 878
= 4223 1
* 767 993
* 1004 791
= 4433 1
* 5 965
* 17 4239
= 4436 70
refl 4435
law 4438
subst 4437 965 4250 4272 4439
* 4390 17
* 4392 1
* 17 2282
= 4442 4443
spec 1785 767 1786
spec 4444 17 4445
* 950 17
* 1156 122
= 4448 1048
refl 4447
law 4450
subst 4449 950 4390 4415 4451
= 1 4448
* 1156 1
* 1004 70
= 4454 4455
spec 4298 5 4299
spec 4456 17 4457
subst 4453 4447 4432 4458 4451
subst 4434 4447 4441 4452 4459
subst 4434 4441 4435 4446 4460
subst 4434 4435 4378 4440 4461
= 4223 2282
refl 4230
law 4464
subst 4463 69 993 1051 4465
subst 4431 4432 4378 4462 4466
refl 4231
law 4468
subst 4430 4230 4378 4467 4469
subst 4236 4381 4379 4384 4470
subst 4236 4379 4238 4429 4471
subst 4236 4238 4233 4377 4472
mp 4234 4235 4473
intro 4474
mp 4228 4229 4475
intro 4476
mp 4222 873 4477
intro 4478
gen 4479
mp 487 873 4480
intro 4481
dne 4482
mp 4213 873 4483
intro 4484
gen 4485
mp 490 873 4486
intro 4487
dne 4488
mp 4205 873 4489
intro 4490
gen 4491
mp 540 873 4492
intro 4493
dne 4494
intro 4495
intro 4496
gen 4497
gen 4498
gen 4499
gen 4500
mp 547 4197 4501
intro 4502
spec 2398 1 873
= 517 515
spec 2386 5 873
+ 137 947
= 1 4507
refl 515
law 4509
subst 4508 515 517 873 4510
mp 4505 4506 4511
intro 4512
mp 2388 4504 4513
intro 4514
mp 2400 873 4515
intro 4516
gen 4517
mp 520 873 4518
intro 4519
dne 4520
mp 2391 873 4521
intro 4522
gen 4523
mp 523 873 4524
intro 4525
dne 4526
intro 4527
gen 4528
gen 4529
gen 4530
mp 537 4503 4531
intro 4532
= 3901 4198
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
= 4086 4206
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
+ 1004 2424
= 4548 4215
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
* 2907 5
+ 1469 4556
* 2907 1
+ 767 4558
= 4557 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
* 1469 143
+ 1004 4567
= 4568 4215
imp 4569 89
all 4570
imp 4571 89
spec 4564 145 873
* 1004 145
+ 767 4574
* 1004 25
+ 137 4576
= 4575 4577
spec 4570 25 873
= 4568 1
+ 767 4239
+ 4581 2403
* 1469 137
+ 1004 4583
* 1469 17
+ 4584 4585
= 4586 1
+ 480 1156
+ 4588 2403
+ 767 2912
+ 4590 4585
= 4591 1
+ 2404 1156
+ 767 4585
+ 4594 2912
= 4595 1
+ 4206 1156
+ 480 2424
+ 4598 2912
= 4599 1
+ 4392 137
+ 4269 4601
* 1469 145
+ 480 4603
= 1 4604
= 4604 1
+ 4269 4392
+ 137 4607
* 5 1469
* 122 1469
+ 4609 4610
+ 480 4611
= 4612 1
+ 137 4392
+ 4269 4614
+ 480 4610
+ 4609 4616
+ 4609 1
= 4617 4618
spec 4382 4392 4383
refl 4615
law 4621
subst 4619 4614 4601 4620 4622
+ 480 4618
+ 4609 878
= 4624 4625
+ 767 8
+ 5 3095
= 4627 4628
all 4629
spec 34 137 873
spec 4630 4269 4631
spec 4626 4392 4632
subst 4613 4615 4602 4623 4633
= 4604 878
= 4603 1
* 1004 42
+ 5 122
* 1469 4638
= 4639 1
+ 2282 1156
+ 2424 2912
= 4642 1
+ 4269 1156
+ 4609 2912
= 4645 4618
* 1 1469
= 2426 4647
spec 66 1004 873
spec 4648 17 4649
refl 4644
law 4651
subst 4646 1156 4392 4650 4652
+ 1 2912
= 4642 4654
spec 4648 1 4649
refl 4641
law 4657
subst 4655 2282 4269 4656 4658
subst 4643 4644 4607 4653 4659
* 1469 8
+ 2424 2426
= 4661 4662
* 2907 8
+ 4556 4558
= 4664 4665
all 4666
spec 74 1004 873
spec 4667 1 4668
spec 4663 17 4669
subst 4640 4641 4607 4660 4670
= 4603 2426
+ 1 122
= 123 4673
spec 15 17 873
spec 4674 1 4675
refl 4576
law 4677
subst 4672 25 42 4676 4678
subst 4636 4637 4607 4671 4679
refl 4577
law 4681
subst 4635 4576 4607 4680 4682
subst 4606 4608 4602 4634 4683
subst 4605 4577 4602 4684 4682
+ 4269 137
+ 4686 4392
+ 4609 480
+ 4688 4610
= 4689 1
+ 4688 1
= 4691 4625
* 17 2907
+ 4693 5
+ 4694 1
+ 4693 8
= 4695 4696
all 4697
spec 23 4269 873
spec 4698 137 4699
spec 4692 4392 4700
subst 4690 4615 4602 4623 4701
+ 4686 1156
+ 4688 2912
= 4704 4691
refl 4703
law 4706
subst 4705 1156 4392 4650 4707
= 4599 4654
= 4598 1
+ 137 4269
spec 4382 4269 4383
= 4598 878
refl 4206
law 4714
subst 4713 2282 4269 4656 4715
subst 4710 4711 4686 4712 4716
refl 4597
law 4718
subst 4709 4206 4686 4717 4719
subst 4600 4703 4687 4708 4720
subst 4600 4687 4602 4702 4721
subst 4600 4602 4577 4685 4722
= 4595 4654
refl 4593
law 4725
subst 4724 2404 4206 873 4726
subst 4596 4597 4577 4723 4727
+ 4392 480
+ 4278 4729
= 1 4595
+ 4278 480
+ 4732 4392
* 17 1469
+ 4734 767
+ 4735 4610
= 4736 1
+ 480 4392
+ 4278 4738
+ 767 4610
+ 4734 4740
+ 4734 1
= 4741 4742
+ 1 767
= 3095 4744
spec 15 480 873
spec 4745 4392 4746
refl 4739
law 4748
subst 4743 4738 4729 4747 4749
+ 4735 1
+ 4734 3095
= 4751 4752
* 122 2907
+ 4754 5
+ 4755 1
+ 4754 8
= 4756 4757
all 4758
spec 23 4278 873
spec 4759 480 4760
spec 4753 4392 4761
subst 4737 4739 4730 4750 4762
+ 4732 1156
+ 4735 2912
= 4765 4751
refl 4764
law 4767
subst 4766 1156 4392 4650 4768
= 4594 1
+ 480 4278
spec 4745 4278 4746
= 4594 3095
spec 4648 5 4649
refl 2404
law 4775
subst 4773 2403 4278 4774 4776
subst 4770 4771 4732 4772 4777
subst 4724 2404 4732 4778 4726
subst 4596 4764 4733 4769 4779
subst 4596 4733 4730 4763 4780
subst 4731 4593 4730 4781 4726
+ 4729 4278
+ 4610 767
+ 4784 4734
= 4785 1
+ 4392 4732
+ 4610 4742
+ 4610 1
+ 4734 4789
= 4788 4790
* 137 2907
+ 4792 8
+ 4792 1
+ 5 4794
= 4793 4795
all 4796
spec 34 4392 873
spec 4797 4278 4798
spec 4791 480 4799
+ 4392 4771
+ 767 4734
+ 4610 4802
= 4803 4789
refl 4801
law 4805
subst 4804 4771 4732 4772 4806
+ 4784 1
+ 4610 3095
= 4808 4809
+ 4792 5
+ 4811 1
= 4812 4793
all 4813
spec 23 4392 873
spec 4814 480 4815
spec 4810 4278 4816
subst 4786 4801 4787 4807 4817
subst 4786 4787 4730 4800 4818
+ 4729 2403
+ 4784 4585
= 4821 4808
refl 4820
law 4823
subst 4822 2403 4278 4774 4824
+ 1 4585
= 4591 4826
= 4590 1
= 4590 3095
refl 4588
law 4830
subst 4829 1156 4392 4650 4831
subst 4828 4738 4729 4747 4832
refl 4589
law 4834
subst 4827 4588 4729 4833 4835
subst 4592 4820 4783 4825 4836
subst 4592 4783 4730 4819 4837
subst 4592 4730 4593 4782 4838
subst 4592 4593 4577 4728 4839
= 4586 4826
refl 4582
law 4842
subst 4841 4581 4588 873 4843
subst 4587 4589 4577 4840 4844
+ 4319 767
+ 4278 4846
= 1 4586
+ 4846 4278
* 137 1469
+ 4850 1004
+ 4851 4734
= 4852 1
+ 4278 767
+ 4319 4854
+ 4850 4742
+ 4850 1
+ 4734 4857
= 4856 4858
* 480 2907
+ 4860 8
+ 4860 1
+ 5 4862
= 4861 4863
all 4864
spec 34 4319 873
spec 4865 4278 4866
spec 4859 767 4867
+ 767 4278
+ 4319 4869
+ 1004 4734
+ 4850 4871
= 4872 4857
+ 1004 1
+ 1 1004
= 4874 4875
spec 15 767 873
spec 4876 4278 4877
refl 4870
law 4879
subst 4873 4869 4854 4878 4880
+ 4851 1
+ 4850 4874
= 4882 4883
+ 4860 5
+ 4885 1
= 4886 4861
all 4887
spec 23 4319 873
spec 4888 767 4889
spec 4884 4278 4890
subst 4853 4870 4855 4881 4891
subst 4853 4855 4847 4868 4892
+ 4846 2403
+ 4851 4585
= 4895 4882
refl 4894
law 4897
subst 4896 2403 4278 4774 4898
= 4584 1
+ 767 4319
spec 4876 4319 4877
= 4584 4874
spec 4648 122 4649
refl 4581
law 4905
subst 4903 4239 4319 4904 4906
subst 4900 4901 4846 4902 4907
subst 4841 4581 4846 4908 4843
subst 4587 4894 4849 4899 4909
subst 4587 4849 4847 4893 4910
subst 4848 4582 4847 4911 4843
+ 4278 4319
+ 767 4913
+ 4734 4850
+ 1004 4915
= 4916 1
+ 4278 4901
+ 1004 4850
+ 4734 4919
= 4920 4742
refl 4918
law 4922
subst 4921 4901 4846 4902 4923
+ 1004 4742
+ 4734 4874
= 4925 4926
+ 1469 8
+ 1469 1
+ 5 4929
= 4928 4930
all 4931
spec 34 767 873
spec 4932 4278 4933
spec 4927 4319 4934
subst 4917 4918 4847 4924 4935
= 4568 4874
= 4567 1
* 1004 4638
+ 17 137
* 1469 4940
= 4941 1
+ 2403 4239
+ 4585 4583
= 4944 1
+ 4278 4239
+ 4734 4583
= 4947 4742
refl 4946
law 4949
subst 4948 4239 4319 4904 4950
+ 1 4583
= 4944 4952
refl 4943
law 4954
subst 4953 2403 4278 4774 4955
subst 4945 4946 4913 4951 4956
* 1469 25
+ 4585 2426
= 4958 4959
spec 4667 5 4668
spec 4960 122 4961
subst 4942 4943 4913 4957 4962
= 4567 2426
spec 4258 5 4259
refl 4574
law 4966
subst 4964 145 4638 4965 4967
subst 4938 4939 4913 4963 4968
refl 4575
law 4970
subst 4937 4574 4913 4969 4971
subst 4580 4914 4847 4936 4972
subst 4580 4847 4582 4912 4973
subst 4580 4582 4577 4845 4974
mp 4578 4579 4975
intro 4976
mp 4572 4573 4977
intro 4978
mp 4566 873 4979
intro 4980
gen 4981
mp 4209 873 4982
intro 4983
dne 4984
mp 4555 873 4985
intro 4986
gen 4987
mp 4212 873 4988
intro 4989
dne 4990
mp 4547 873 4991
intro 4992
gen 4993
mp 487 873 4994
intro 4995
dne 4996
mp 4540 873 4997
intro 4998
gen 4999
mp 490 873 5000
intro 5001
dne 5002
intro 5003
intro 5004
gen 5005
gen 5006
gen 5007
gen 5008
mp 513 4533 5009
intro 5010
+ 122 156
= 516 5012
imp 5013 89
all 5014
imp 5015 89
= 516 156
imp 5017 89
all 5018
imp 5019 89
+ 137 5
= 483 5021
imp 5022 89
all 5023
imp 5024 89
= 483 137
imp 5026 89
all 5027
imp 5028 89
imp 5025 5029
imp 1022 5030
= 2239 5
imp 5032 89
all 5033
imp 5034 89
= 2239 18
imp 5036 89
all 5037
imp 5038 89
= 2239 17
imp 5040 89
all 5041
imp 5042 89
imp 5039 5043
imp 5035 5044
all 5045
spec 466 122 873
spec 5046 17 5047
spec 5031 158 5048
= 158 158
spec 5018 5 873
mp 5050 5051 1094
intro 5052
mp 5020 5049 5053
= 375 468
spec 5014 1 873
= 514 1
= 1 5012
refl 468
law 5059
subst 5058 468 469 873 5060
+ 0 514
= 1 5062
= 5062 1
+ 0 1048
spec 3 1048 873
= 5062 2
refl 469
law 5068
subst 5067 375 1048 1088 5069
subst 5064 5065 1048 5066 5070
subst 5063 469 1048 5071 5069
subst 5057 1048 469 5072 1088
subst 5057 469 468 5061 5073
mp 5055 5056 5074
intro 5075
mp 5016 5054 5076
mp 541 873 5077
intro 5078
gen 5079
mp 472 873 5080
intro 5081
dne 5082
mp 449 873 5083
intro 5084
gen 5085
mp 475 873 5086
intro 5087
dne 5088
intro 5089
gen 5090
gen 5091
mp 479 5011 5092
intro 5093
+ 5 17
= 375 5095
imp 5096 89
all 5097
imp 5098 89
= 516 18
imp 5100 89
all 5101
imp 5102 89
imp 5103 862
imp 1957 5104
= 483 18
imp 5106 89
all 5107
imp 5108 89
imp 5109 1022
imp 1542 5110
all 5111
spec 461 17 873
spec 5112 1 5113
spec 5105 5 5114
mp 457 5115 873
spec 2696 1 2697
subst 862 8 13 5117 873
mp 5099 5116 5118
intro 5119
intro 5120
gen 5121
gen 5122
gen 5123
mp 467 5094 5124
intro 5125
+ 122 17
= 516 5127
imp 5128 89
all 5129
+ 137 122
+ 5131 1
= 5132 137
imp 5133 89
all 5134
imp 5135 89
spec 102 137 873
subst 5035 0 17 3783 5137
intro 5138
= 123 0
imp 5140 89
all 5141
imp 5142 89
spec 312 17 873
+ 122 137
+ 5145 1
+ 0 137
= 5146 5147
imp 5148 89
all 5149
imp 5150 89
+ 5021 1
+ 0 5
= 5152 5153
imp 5154 89
all 5155
imp 5156 89
= 138 0
imp 5158 89
all 5159
imp 5160 89
imp 5157 5161
+ 480 5
+ 5163 1
= 5164 18
imp 5165 89
all 5166
imp 5167 89
= 878 17
imp 5169 89
all 5170
imp 5171 89
imp 5168 5172
all 5173
spec 176 17 873
spec 5174 0 5175
spec 5162 122 5176
= 5132 5147
imp 5178 89
all 5179
imp 5180 89
= 5146 5131
imp 5182 89
all 5183
imp 5184 89
+ 137 480
+ 5186 1
+ 480 137
= 5187 5188
imp 5189 89
all 5190
imp 5191 89
+ 5188 1
= 5193 5
imp 5194 89
all 5195
imp 5196 89
= 5187 5
imp 5198 89
all 5199
imp 5200 89
imp 5197 5201
imp 5192 5202
+ 0 122
+ 480 767
+ 5205 1
= 5206 17
imp 5207 89
all 5208
imp 5209 89
= 5206 5
imp 5211 89
all 5212
imp 5213 89
imp 118 5214
imp 5210 5215
all 5216
+ 17 122
spec 135 5218 873
spec 5217 5127 5219
spec 5203 5204 5220
= 5218 5127
= 5145 1
imp 5223 5201
spec 120 5218 873
spec 5224 5127 5225
= 1 5131
spec 4258 17 4259
refl 5127
law 5229
subst 5227 5127 5218 5228 5230
mp 5222 5226 5231
mp 5185 5221 5232
= 138 5147
imp 5234 89
all 5235
imp 5236 89
= 5193 480
imp 5238 89
all 5239
imp 5240 89
imp 882 5197
imp 5241 5242
+ 767 480
+ 5244 1
= 5245 17
imp 5246 89
all 5247
imp 5248 89
= 5245 5
imp 5250 89
all 5251
imp 5252 89
imp 118 5253
imp 5249 5254
all 5255
spec 135 5127 873
spec 5256 122 5257
spec 5243 5204 5258
mp 5136 5259 873
= 122 5204
imp 887 882
spec 120 122 873
spec 5262 5204 5263
= 1 5147
spec 3 122 873
refl 5204
law 5267
subst 5265 5204 122 5266 5268
mp 5261 5264 5269
mp 5237 5260 5270
mp 5181 5233 5271
mp 5151 5177 5272
mp 5143 5144 5273
mp 368 5139 5274
intro 5275
= 2845 137
imp 5277 89
all 5278
imp 5279 89
= 5132 481
imp 5281 89
all 5282
imp 5283 89
= 5193 965
imp 5285 89
all 5286
imp 5287 89
+ 965 1
= 5289 5
imp 5290 89
all 5291
imp 5292 89
imp 5293 5197
imp 5288 5294
spec 5256 516 5257
spec 5295 122 5296
= 5127 516
= 5131 1
imp 5299 5197
spec 120 5127 873
spec 5300 516 5301
= 1 481
refl 516
law 5304
subst 5303 516 5127 873 5305
mp 5298 5302 5306
mp 5284 5297 5307
= 2624 137
imp 5309 89
all 5310
imp 5311 89
= 2845 947
imp 5313 89
all 5314
imp 5315 89
* 767 122
= 5289 5317
imp 5318 89
all 5319
imp 5320 89
+ 5317 1
= 5322 5
imp 5323 89
all 5324
imp 5325 89
imp 5326 5293
imp 5321 5327
+ 4239 1
= 5329 17
imp 5330 89
all 5331
imp 5332 89
= 5329 5
imp 5334 89
all 5335
imp 5336 89
imp 118 5337
imp 5333 5338
all 5339
spec 135 516 873
spec 5340 514 5341
spec 5328 122 5342
= 878 480
imp 5344 89
all 5345
imp 5346 89
= 3095 767
imp 5348 89
all 5349
imp 5350 89
= 5289 950
imp 5352 89
all 5353
imp 5354 89
imp 118 5355
imp 5351 5356
= 4874 1004
imp 5358 89
all 5359
imp 5360 89
+ 1156 1
= 5362 2403
imp 5363 89
all 5364
imp 5365 89
imp 118 5366
imp 5361 5367
all 5368
= 4929 122
imp 5370 89
all 5371
imp 5372 89
+ 4585 1
= 5374 158
imp 5375 89
all 5376
imp 5377 89
imp 118 5378
imp 5373 5379
all 5380
all 5381
spec 167 137 873
spec 5382 137 5383
spec 5369 1 5384
spec 5357 5 5385
spec 107 137 873
mp 5347 5386 5387
imp 131 89
= 8 122
imp 5390 89
all 5391
imp 5392 89
imp 5389 5393
spec 216 5 873
spec 5394 1 5395
mp 210 5396 873
mp 214 5388 5397
mp 5316 5343 5398
= 514 122
= 947 1
imp 5401 5326
spec 120 514 873
spec 5402 122 5403
mp 5400 5404 873
mp 5312 5399 5405
mp 5280 5308 5406
mp 5136 5276 5407
mp 1961 873 5408
intro 5409
= 2239 137
imp 5411 89
all 5412
imp 5413 89
spec 5412 1 873
= 2384 5131
+ 1 950
= 5417 3222
= 950 137
imp 5418 5419
+ 1 1156
= 5421 13
= 1156 5
imp 5422 5423
all 5424
spec 46 483 873
spec 5425 122 5426
spec 5420 137 5427
= 3901 1
+ 947 483
+ 5317 950
= 5431 1
* 480 25
* 767 145
= 5434 1
= 5434 2239
refl 5433
law 5437
subst 5436 25 5 873 5438
subst 5435 481 5131 873 5439
= 1 5434
* 767 123
+ 5317 2239
= 5442 5443
* 1004 8
+ 2403 2282
= 5445 5446
all 5447
spec 74 480 873
spec 5448 17 5449
spec 5444 1 5450
subst 5441 5433 5430 5451 5438
subst 5432 5433 5131 5440 5452
= 3901 5417
= 1 5317
refl 947
law 5456
subst 5455 947 137 873 5457
refl 2384
law 5459
subst 5454 137 947 5458 5460
subst 5429 5430 5131 5453 5461
mp 5416 5428 5462
mp 1958 5415 5463
intro 5464
mp 5414 873 5465
intro 5466
gen 5467
mp 117 873 5468
intro 5469
dne 5470
mp 1961 873 5471
intro 5472
mp 210 5410 5473
intro 5474
dne 5475
mp 1961 873 5476
intro 5477
gen 5478
mp 5130 873 5479
intro 5480
dne 5481
mp 1957 873 5482
intro 5483
gen 5484
mp 448 873 5485
intro 5486
dne 5487
intro 5488
intro 5489
gen 5490
gen 5491
gen 5492
mp 462 5126 5493
intro 5494
mp 429 873 873
intro 5496
intro 5497
mp 431 873 5498
intro 5499
dne 5500
mp 304 873 873
intro 5502
intro 5503
mp 428 5501 5504
intro 5505
dne 5506
mp 304 873 5507
mp 431 873 3952
intro 5509
dne 5510
mp 419 873 5511
imp 423 419
imp 554 5513
= 70 122
imp 5515 89
all 5516
imp 5517 89
all 5514
imp 5519 89
imp 5518 5520
imp 5521 89
imp 5522 89
imp 1350 5523
mp 5522 873 873
intro 5525
intro 5526
mp 5524 873 5527
intro 5528
dne 5529
mp 5519 873 873
intro 5531
intro 5532
mp 5521 5530 5533
intro 5534
dne 5535
spec 5514 1 5536
mp 423 5537 873
mp 419 5538 873
intro 5539
intro 5540
gen 5541
mp 435 5512 5542
intro 5543
mp 438 5508 5544
intro 5545
intro 5546
gen 5547
gen 5548
gen 5549
mp 445 5495 5550
intro 5551
+ 17 51
+ 5553 1
+ 5 51
= 5554 5555
imp 5556 89
all 5557
imp 5558 89
= 5152 18
imp 5560 89
all 5561
imp 5562 89
= 138 17
imp 5564 89
all 5565
imp 5566 89
imp 5563 5567
all 5568
spec 176 5 873
spec 5569 1 5570
spec 174 51 5571
= 179 5555
imp 5573 89
all 5574
imp 5575 89
= 5554 178
imp 5577 89
all 5578
imp 5579 89
+ 122 51
+ 5581 1
= 5582 331
imp 5583 89
all 5584
imp 5585 89
= 5582 5
imp 5587 89
all 5588
imp 5589 89
imp 2144 5590
imp 5586 5591
+ 1 51
+ 137 51
+ 5594 1
= 5595 17
imp 5596 89
all 5597
imp 5598 89
= 5595 5
imp 5600 89
all 5601
imp 5602 89
imp 118 5603
imp 5599 5604
all 5605
spec 135 5555 873
spec 5606 6 5607
spec 5592 5593 5608
= 5555 6
= 5553 1
imp 5611 5590
spec 120 5555 873
spec 5612 6 5613
+ 51 5
= 1 178
= 178 1
spec 2696 51 2697
= 1 5553
s 4174
+ 17 0
s 5621
= 5622 203
refl 5620
law 5624
subst 5623 4174 5 4176 5625
addS 5 0
law 5627
subst 5611 5620 6 5626 5628
refl 5555
law 5630
subst 5619 5555 6 5629 5631
subst 5617 5555 5615 5618 5632
refl 6
law 5634
subst 5616 6 5615 5633 5635
subst 5611 5615 6 5636 5618
mp 5610 5614 5637
mp 5580 5609 5638
= 7 5555
imp 5640 89
all 5641
imp 5642 89
imp 196 2144
imp 3112 5644
= 253 17
imp 5646 89
all 5647
imp 5648 89
imp 118 900
imp 5649 5650
all 5651
spec 135 6 873
spec 5652 203 5653
spec 5645 5593 5654
mp 183 5655 873
= 203 5593
= 6 1
imp 5658 196
spec 120 203 873
spec 5659 5593 5660
= 1 5555
spec 15 1 873
spec 14 51 5663
refl 5593
law 5665
subst 5662 5593 258 5664 5666
= 5555 1
+ 1 0
s 5669
= 5620 203
add0 1
law 5672
refl 5670
law 5674
subst 5671 5669 1 5673 5675
addS 1 0
law 5677
subst 5668 5670 203 5676 5678
subst 5662 5593 203 5679 5666
subst 5658 5593 258 5664 5680
subst 5658 258 5593 5667 5681
mp 5657 5661 5682
mp 5643 5656 5683
mp 5576 5639 5684
mp 5559 5572 5685
intro 5686
gen 5687
gen 5688
mp 415 5552 5689
intro 5690
imp 387 89
all 5692
imp 5693 89
imp 2616 89
all 5695
imp 5696 89
spec 5695 1 873
imp 588 2616
imp 650 2648
all 5700
imp 2744 2675
all 5702
all 5703
spec 391 122 873
spec 5704 17 5705
spec 5701 5 5706
spec 5699 1 5707
mp 358 5708 873
mp 387 5698 5709
intro 5710
mp 5697 873 5711
intro 5712
gen 5713
mp 360 873 5714
intro 5715
dne 5716
mp 5694 873 5717
intro 5718
gen 5719
mp 363 3681 5720
intro 5721
dne 5722
mp 410 873 5723
intro 5724
= 5 5
imp 201 5726
+ 59 17
= 5728 17
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 196 5733
imp 5734 89
imp 279 5735
imp 5736 89
imp 5727 5737
imp 5738 89
spec 408 5 873
intro 1711
mp 5727 873 5741
mp 5736 5742 3750
intro 5743
mp 5739 5740 5744
intro 5745
mp 410 873 5746
intro 5747
mp 202 5725 5748
intro 5749
dne 5750
gen 5751
gen 5752
mp 412 5691 5753
intro 5754
mp 370 873 3787
mp 353 873 3778
spec 378 5 873
mp 357 873 2759
intro 5759
dne 5760
mp 355 5758 5761
intro 5762
mp 380 5757 5763
intro 5764
intro 5765
mp 384 5756 5766
intro 5767
intro 5768
gen 5769
gen 5770
gen 5771
gen 5772
mp 392 5755 5773
intro 5774
spec 324 1 873
mp 279 5776 873
imp 2519 89
all 5778
imp 5779 89
imp 2532 89
all 5781
imp 5782 89
subst 394 5 203 873 1711
= 7 178
imp 5785 89
all 5786
imp 5787 89
+ 3128 5
= 5789 137
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5788 5794
imp 5795 89
imp 5796 89
all 5797
spec 348 1 873
spec 347 17 5799
+ 3139 1
= 5801 480
imp 5802 89
imp 2124 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
= 7 611
imp 5812 89
all 5813
imp 5814 89
+ 616 1
= 5816 767
imp 5817 89
imp 5815 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
spec 5824 1 873
= 179 331
imp 5828 89
all 5829
imp 5830 89
imp 5831 5791
imp 5832 89
spec 5806 5 873
mp 5831 873 873
mp 5790 5835 873
intro 5836
mp 5833 5834 5837
intro 5838
mp 5808 5827 5839
intro 5840
mp 5826 873 5841
intro 5842
gen 5843
mp 5792 873 5844
intro 5845
dne 5846
intro 5847
mp 5793 873 873
intro 5849
intro 5850
mp 5795 873 5851
intro 5852
dne 5853
mp 5793 5848 5854
intro 5855
mp 5788 873 873
intro 5857
intro 5858
mp 5795 873 5859
intro 5860
dne 5861
mp 5788 5856 5862
intro 5863
mp 5796 5864 873
mp 5811 873 5865
intro 5866
gen 5867
mp 5798 5800 5868
intro 5869
dne 5870
subst 5783 203 5 5784 5871
mp 5780 873 5872
intro 5873
gen 5874
mp 206 5777 5875
intro 5876
dne 5877
intro 5878
gen 5879
gen 5880
mp 367 5775 5881
intro 5882
= 337 178
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 335 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 347 5893
all 5894
= 5789 0
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5788 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
ind 347
+ 58 0
= 5907 0
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 329 5912
imp 5913 89
spec 5903 0 873
spec 329 1 873
mp 329 873 5916
* 203 0
+ 5918 0
= 5919 0
spec 5909 0 873
* 6 0
+ 5922 0
= 5923 1
mul0 203
law 5925
add0 5918
law 5927
subst 5924 5918 0 5926 5928
mp 5920 5921 5929
intro 5930
mp 5911 5917 5931
intro 5932
mp 5914 5915 5933
intro 5934
mp 5905 5906 5935
+ 619 5
= 5937 331
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 2124 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
mp 341 873 873
intro 5948
intro 5949
mp 343 873 5950
intro 5951
dne 5952
* 611 1
+ 5954 5
= 5955 252
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5815 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
= 6 331
imp 5966 89
s 178
+ 5968 1
= 5969 252
imp 5970 89
all 5971
imp 5972 89
+ 619 178
= 5974 331
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5973 5979
imp 5980 89
spec 5963 6 873
= 179 252
imp 5983 89
all 5984
imp 5985 89
imp 5617 89
s 331
+ 5988 1
= 5989 5
imp 5990 89
all 5991
imp 5992 89
imp 5987 5993
imp 2144 5994
spec 220 6 873
spec 5995 331 5996
mp 5986 5997 873
mp 5967 5998 873
mp 5973 873 5999
+ 336 6
= 6001 178
spec 5976 1 873
+ 616 178
= 6004 1
s 337
+ 616 17
s 6007
= 6008 203
refl 6006
law 6010
subst 6009 337 17 873 6011
addS 336 5
law 6013
subst 6005 6006 178 6012 6014
mp 6002 6003 6015
intro 6016
mp 5978 6000 6017
intro 6018
mp 5981 5982 6019
intro 6020
mp 5965 873 6021
intro 6022
+ 619 0
= 6024 331
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 3046 6029
imp 6030 89
spec 5963 0 873
spec 329 122 873
mp 3046 873 6033
* 331 203
+ 6035 0
= 6036 178
spec 6026 203 873
+ 3551 0
= 6039 1
+ 336 331
= 3394 1
+ 64 1
+ 64 178
= 6043 6044
= 1 252
subst 5616 6 331 873 5635
refl 331
law 6048
subst 6046 331 6 6047 6049
+ 58 6
refl 6051
law 6052
subst 6045 6 331 6050 6053
subst 6042 6001 178 6015 6054
mulS 331 1
law 6056
add0 6035
law 6058
subst 6040 6035 6041 6057 6059
subst 6040 6041 178 6055 6060
mp 6037 6038 6061
intro 6062
mp 6028 6034 6063
intro 6064
mp 6031 6032 6065
intro 6066
mp 5965 873 6067
intro 6068
mp 5967 6023 6069
intro 6070
dne 6071
mp 5965 873 6072
intro 6073
gen 6074
mp 340 5953 6075
intro 6076
dne 6077
intro 6078
mp 335 873 873
intro 6080
intro 6081
mp 343 873 6082
intro 6083
dne 6084
mp 335 6079 6085
mp 5947 873 6086
intro 6087
gen 6088
mp 346 873 6089
intro 6090
dne 6091
intro 6092
gen 6093
mp 5895 5936 6094
gen 6095
mp 349 5883 6096
intro 6097
gen 3774
mp 330 6098 6099
intro 6100
spec 208 1 873
mp 202 6102 3748
intro 6103
gen 6104
mp 325 6101 6105
intro 6106
mp 102 873 1718
spec 92 1 873
mp 92 873 6109
intro 873
intro 6111
gen 6112
mp 316 6110 6113
intro 6114
mp 319 6108 6115
intro 6116
gen 6117
mp 323 6107 6118
intro 6119
spec 224 1 873
spec 223 0 6121
mp 311 6122 873
mp 112 6123 3675
intro 6124
gen 6125
mp 313 6120 6126
intro 6127
imp 5393 652
imp 131 6129
spec 224 5 873
spec 6130 1 6131
imp 202 131
imp 457 6133
spec 293 5 873
spec 6134 1 6135
mp 290 6136 873
mp 202 6137 873
mp 118 6132 6138
spec 293 1 873
spec 292 5 6140
mp 304 6141 873
mp 1437 6142 873
mp 214 6139 6143
mp 114 873 6144
intro 6145
subst 114 0 5 1712 873
intro 6147
= 48 17
imp 6149 89
all 6150
imp 6151 89
spec 299 5 873
subst 419 1 0 873 873
mp 6152 6153 6154
mp 393 6148 6155
subst 2086 1 5 6156 3745
mp 114 873 6157
intro 6158
mp 202 6146 6159
intro 6160
dne 6161
mp 114 873 6162
intro 6163
subst 652 0 1 3746 873
intro 6165
spec 299 1 873
subst 304 5 0 873 873
mp 298 6167 6168
mp 201 6166 6169
mp 114 873 6170
intro 6171
mp 1437 6164 6172
intro 6173
dne 6174
intro 6175
intro 6176
gen 6177
gen 6178
mp 308 6128 6179
intro 6180
spec 49 1 873
= 1 2776
refl 48
law 6184
subst 6183 48 5 873 6185
subst 652 48 0 6182 6186
mp 393 873 6187
intro 6188
gen 6189
mp 297 873 6190
intro 6191
dne 6192
intro 6193
gen 6194
mp 300 6181 6195
intro 6196
= 2512 17
imp 6198 89
all 6199
imp 6200 89
= 123 158
imp 6202 89
all 6203
imp 6204 89
= 138 156
imp 6206 89
all 6207
imp 6208 89
= 157 5
imp 6210 89
all 6211
imp 6212 89
imp 6213 2134
imp 6209 6214
imp 118 882
imp 5172 6216
all 6217
spec 135 17 873
spec 6218 70 6219
spec 6215 5 6220
= 138 514
imp 6222 89
all 6223
imp 6224 89
imp 279 6225
spec 285 17 873
spec 6226 1 6227
mp 279 6228 3680
mp 6205 6221 6229
imp 4159 6213
spec 120 70 873
spec 6231 5 6232
mp 287 6233 873
mp 6201 6230 6234
intro 6235
= 158 375
subst 6237 1 0 873 1338
subst 4159 2552 0 2568 6238
subst 652 70 0 6239 4172
mp 393 873 6240
intro 6241
mp 202 6236 6242
mp 127 873 6243
intro 6244
gen 6245
mp 289 873 6246
intro 6247
dne 6248
intro 6249
intro 6250
gen 6251
gen 6252
mp 294 6197 6253
intro 6254
+ 1246 1
= 6256 69
imp 6257 89
all 6258
imp 6259 89
= 25 1246
imp 6261 89
all 6262
imp 6263 89
* 122 51
= 123 6265
imp 6266 89
all 6267
imp 6268 89
+ 6265 1
= 6270 5
imp 6271 89
all 6272
imp 6273 89
imp 6274 131
imp 6269 6275
imp 118 2134
imp 5567 6277
all 6278
* 5 51
spec 135 5 873
spec 6279 6280 6281
spec 6276 59 6282
= 5 6280
imp 652 131
spec 120 5 873
spec 6285 6280 6286
= 1 1246
spec 53 5 873
refl 6280
law 6290
subst 6288 6280 5 6289 6291
mp 6284 6287 6292
mp 6264 6283 6293
= 6270 158
imp 6295 89
all 6296
imp 6297 89
imp 279 6298
imp 2009 6299
= 138 137
imp 6301 89
all 6302
imp 6303 89
= 157 514
imp 6305 89
all 6306
imp 6307 89
imp 118 6308
imp 6304 6309
all 6310
= 2624 158
imp 6312 89
all 6313
imp 6314 89
imp 118 6315
imp 3094 6316
all 6317
all 6318
spec 167 5 873
spec 6319 5 6320
spec 6311 51 6321
spec 6300 1 6322
mp 930 6323 983
mp 279 6324 873
mp 6260 6294 6325
intro 6326
gen 6327
gen 6328
mp 286 6255 6329
intro 6330
* 252 17
+ 6332 1
= 6333 158
imp 6334 89
all 6335
imp 6336 89
= 264 6332
imp 6338 89
all 6339
imp 6340 89
* 611 122
= 1118 6342
imp 6343 89
all 6344
imp 6345 89
+ 6342 1
= 6347 5
imp 6348 89
all 6349
imp 6350 89
imp 6351 1122
imp 6346 6352
* 767 137
s 6354
+ 6355 1
= 6356 17
imp 6357 89
all 6358
imp 6359 89
= 6356 5
imp 6361 89
all 6362
imp 6363 89
imp 118 6364
imp 6360 6365
all 6366
s 158
spec 135 6368 873
spec 6367 3139 6369
spec 6353 70 6370
+ 156 51
+ 6372 1
= 6373 6332
imp 6374 89
all 6375
imp 6376 89
= 264 6372
imp 6378 89
all 6379
imp 6380 89
+ 1116 51
= 1118 6382
imp 6383 89
all 6384
imp 6385 89
+ 6382 1
= 6387 5
imp 6388 89
all 6389
imp 6390 89
imp 6391 1122
imp 6386 6392
+ 158 51
spec 6367 6394 6369
spec 6393 3139 6395
= 6368 6394
= 263 1
imp 6398 1122
spec 120 6368 873
spec 6399 6394 6400
+ 51 1205
= 1 6372
= 6372 1
+ 1205 51
+ 786 1
+ 1 786
= 6406 6407
spec 15 1205 873
spec 6408 51 6409
= 6372 5593
refl 6394
law 6412
subst 6411 158 1205 1791 6413
subst 6404 6405 6402 6410 6414
subst 6403 6394 6402 6415 6413
s 1205
+ 786 51
= 1 6418
= 6418 1
+ 1205 0
s 6421
+ 786 0
s 6423
= 6424 203
add0 1205
law 6426
refl 6422
law 6428
subst 6425 6421 1205 6427 6429
addS 1205 0
law 6431
subst 6420 6422 6417 6430 6432
refl 6405
law 6434
subst 6419 6405 6417 6433 6435
= 263 203
refl 6368
law 6438
subst 6437 158 1205 1791 6439
subst 6398 6417 6405 6436 6440
subst 6398 6405 6402 6410 6441
subst 6398 6402 6394 6416 6442
mp 6397 6401 6443
mp 6381 6396 6444
+ 156 17
+ 6446 1
= 6447 6332
imp 6448 89
all 6449
imp 6450 89
= 6373 6446
imp 6452 89
all 6453
imp 6454 89
+ 1116 122
= 6387 6456
imp 6457 89
all 6458
imp 6459 89
+ 6456 1
= 6461 5
imp 6462 89
all 6463
imp 6464 89
imp 6465 6391
imp 6460 6466
+ 6354 51
+ 6468 1
= 6469 17
imp 6470 89
all 6471
imp 6472 89
= 6469 5
imp 6474 89
all 6475
imp 6476 89
imp 118 6477
imp 6473 6478
all 6479
+ 158 5
spec 135 6394 873
spec 6480 6481 6482
spec 6467 3139 6483
= 157 156
imp 6485 89
all 6486
imp 6487 89
+ 1116 1
= 6489 1116
imp 6490 89
all 6491
imp 6492 89
+ 1116 5
= 6387 6494
imp 6495 89
all 6496
imp 6497 89
imp 279 6498
imp 6493 6499
+ 6354 1
= 6501 6354
imp 6502 89
all 6503
imp 6504 89
+ 6354 17
+ 6506 1
+ 6354 5
= 6507 6508
imp 6509 89
all 6510
imp 6511 89
imp 118 6512
imp 6505 6513
all 6514
* 1004 480
+ 6516 1
= 6517 122
imp 6518 89
all 6519
imp 6520 89
+ 6516 17
+ 6522 1
= 6523 145
imp 6524 89
all 6525
imp 6526 89
imp 118 6527
imp 6521 6528
all 6529
all 6530
spec 154 158 873
spec 6531 158 6532
spec 6515 51 6533
spec 6500 5 6534
spec 107 158 873
mp 6488 6535 6536
mp 262 6537 873
mp 6455 6484 6538
= 6481 3139
= 6446 1
imp 6541 6465
spec 120 6481 873
spec 6542 3139 6543
+ 5 1205
= 1 6332
= 6332 1
+ 51 122
* 6548 5
+ 51 137
* 6550 17
= 6551 1
* 51 5
+ 6553 158
* 51 17
+ 6555 156
= 6556 1
+ 5 158
+ 17 156
= 6559 25
refl 6558
law 6561
subst 6560 158 1205 1791 6562
+ 1 156
= 6556 6564
spec 56 5 873
refl 6554
law 6567
subst 6565 6553 5 6566 6568
subst 6557 6558 6545 6563 6569
* 6550 1
+ 55 516
= 6571 6572
* 5615 1
+ 55 59
= 6574 6575
all 6576
spec 80 51 873
spec 6577 122 6578
spec 6573 5 6579
subst 6552 6554 6545 6570 6580
= 6332 1230
= 252 1
spec 4258 51 4259
= 1 5594
= 5594 1
s 2563
+ 137 0
s 6588
= 6589 203
refl 6587
law 6591
subst 6590 2563 122 2565 6592
addS 122 0
law 6594
subst 6586 6587 331 6593 6595
refl 5581
law 6597
subst 6585 5581 331 6596 6598
subst 6583 5581 6548 6584 6599
refl 3139
law 6601
subst 6582 331 6548 6600 6602
subst 6547 6549 6545 6581 6603
subst 6546 3139 6545 6604 6602
+ 1205 5
spec 6408 5 6409
= 6446 42
refl 6481
law 6609
subst 6608 158 1205 1791 6610
subst 6541 6606 6545 6607 6611
subst 6541 6545 3139 6605 6612
mp 6540 6544 6613
mp 6451 6539 6614
mp 6377 6445 6615
mp 6341 6371 6616
= 6347 514
imp 6618 89
all 6619
imp 6620 89
imp 131 6621
imp 1130 6622
= 3506 481
imp 6624 89
all 6625
imp 6626 89
imp 118 6627
imp 1141 6628
all 6629
= 3587 158
imp 6631 89
all 6632
imp 6633 89
imp 118 6634
imp 1155 6635
all 6636
all 6637
spec 167 331 873
spec 6638 17 6639
spec 6630 5 6640
spec 6623 1 6641
mp 257 6642 873
mp 118 6643 873
mp 6337 6617 6644
intro 6645
intro 6646
intro 6647
gen 6648
gen 6649
gen 6650
gen 6651
mp 275 6331 6652
intro 6653
mp 196 873 3646
intro 6655
dne 6656
intro 6657
gen 6658
gen 6659
mp 251 6654 6660
intro 6661
imp 2086 89
spec 220 1 873
spec 219 5 6664
mp 214 6665 5397
spec 6285 1 6286
subst 2086 1 5 873 3745
mp 114 6667 6668
mp 118 873 6669
intro 6670
mp 6663 6666 6671
intro 6672
gen 6673
gen 6674
mp 247 6662 6675
intro 6676
imp 127 89
= 231 230
= 230 1745
imp 6680 2200
imp 877 6681
= 1745 231
imp 6683 651
imp 5567 6684
all 6685
spec 236 5 873
spec 6686 17 6687
spec 6682 1 6688
imp 2134 89
imp 6690 905
spec 216 17 873
spec 6691 5 6692
mp 6678 6693 873
mp 729 6689 6694
* 122 6
= 1 6696
refl 230
law 6698
subst 6697 230 231 873 6699
mp 6679 6695 6700
subst 394 5 17 6701 1711
mp 37 873 6702
intro 6703
= 1745 230
imp 6705 872
imp 142 6706
* 137 203
= 6708 231
imp 6709 2850
imp 5172 6710
all 6711
spec 236 17 873
spec 6712 5 6713
spec 6707 1 6714
mp 127 6715 873
mp 232 6716 873
mp 37 873 6717
intro 6718
mp 6678 6704 6719
intro 6720
dne 6721
intro 6722
gen 6723
gen 6724
gen 6725
mp 240 6677 6726
intro 6727
* 1 6
= 6729 0
= 137 138
= 1 6588
refl 2563
law 6733
subst 6732 2563 122 2565 6734
subst 6731 0 1 3746 6735
subst 887 123 17 873 6736
intro 6737
= 6043 0
+ 993 1
= 6740 0
imp 6741 201
spec 228 64 873
spec 6742 1 6743
+ 993 5
= 6745 1
* 5 178
= 1 6747
mulS 1 5
law 6749
refl 6729
law 6751
subst 6748 6729 6043 6750 6752
subst 6746 6729 0 873 6753
mp 6739 6744 6754
mp 201 6738 6755
intro 6756
+ 6696 6729
+ 6696 0
= 6758 6759
+ 1 6747
= 6761 5669
= 6747 0
imp 6762 6763
* 17 331
+ 1 6765
= 6766 13
= 6765 5
imp 6767 6768
all 6769
spec 46 6729 873
spec 6770 0 6771
spec 6764 6696 6772
* 137 178
+ 6774 6747
= 6775 1
* 123 6
* 5021 178
= 6778 1
* 17 6
* 122 178
= 6781 1
+ 6774 0
= 1 6783
add0 6696
law 6785
refl 6759
law 6787
subst 6784 6759 6696 6786 6788
= 1 6774
refl 6696
law 6791
subst 6790 6696 6780 873 6792
subst 6782 6696 6759 6789 6793
* 1 178
= 6778 6795
refl 6777
law 6797
subst 6796 123 17 873 6798
subst 6779 6780 6759 6794 6799
+ 1205 122
+ 64 6801
+ 1 6802
= 1 6778
* 4673 5615
+ 5 137
+ 51 17
* 6806 6807
= 6808 1
+ 1 64
+ 6810 6801
+ 5 993
+ 6812 1
+ 5 6740
= 6813 6814
spec 23 1 873
spec 22 64 6816
spec 6815 6801 6817
* 1 5615
* 122 5615
+ 6819 6820
* 5 6807
* 137 6807
+ 6822 6823
= 6824 1
+ 6810 6820
+ 6812 6823
= 6827 6813
= 6823 1
+ 122 1205
spec 4258 1205 4259
+ 6265 158
+ 1282 156
= 6833 1
+ 122 158
+ 137 156
= 6836 138
refl 6835
law 6838
subst 6837 158 1205 1791 6839
= 6833 6564
spec 53 122 873
refl 6832
law 6843
subst 6841 6265 122 6842 6844
subst 6834 6835 6830 6840 6845
* 137 258
+ 1282 516
= 6847 6848
* 480 8
+ 481 483
= 6850 6851
all 6852
spec 74 122 873
spec 6853 51 6854
spec 6849 5 6855
subst 6829 6832 6830 6846 6856
subst 6829 6830 6801 6831 6857
refl 6826
law 6859
subst 6828 6820 6801 6858 6860
+ 1 6823
= 6824 6862
= 6822 1
+ 52 64
+ 6280 993
+ 1 993
= 6866 6867
spec 53 1 873
refl 6865
law 6870
subst 6868 52 1 6869 6871
* 5 258
+ 6280 59
= 6873 6874
spec 74 1 873
spec 73 51 6876
spec 6875 5 6877
subst 6864 6865 6810 6872 6878
refl 6821
law 6880
subst 6863 6819 6810 6879 6881
subst 6825 6826 6811 6861 6882
* 6806 1
+ 59 516
= 6884 6885
spec 80 1 873
spec 79 122 6887
spec 6886 5615 6888
subst 6809 6821 6811 6883 6889
subst 6809 6811 6803 6818 6890
* 4673 6
* 6806 178
= 6893 6884
refl 6892
law 6895
subst 6894 6 5615 5633 6896
spec 4258 1 4259
subst 6796 123 4673 6898 6798
subst 6779 6892 6805 6897 6899
subst 6779 6805 6803 6891 6900
subst 6804 6777 6803 6901 6798
+ 6801 6810
+ 786 137
+ 6904 6812
= 6905 1
+ 64 122
+ 1 6907
+ 1205 6908
+ 993 137
+ 5 6910
+ 786 6911
= 6912 1
+ 1205 6907
+ 1 6914
+ 786 6910
+ 5 6916
= 6917 8
+ 786 6740
+ 993 6406
= 6919 6920
+ 1443 8
+ 1443 1
+ 5 6923
= 6922 6924
all 6925
spec 34 1205 873
spec 6926 64 6927
spec 6921 122 6928
refl 6915
law 6930
subst 6918 6914 6802 6929 6931
+ 786 8
+ 5 6406
= 6933 6934
spec 6926 1 6927
spec 6935 6907 6936
subst 6913 6915 6803 6932 6937
+ 122 6810
+ 1205 6939
+ 137 6812
+ 786 6941
= 6942 6406
= 6941 1
+ 122 64
+ 1 6945
+ 137 993
+ 5 6947
= 6948 8
spec 4258 64 4259
refl 6946
law 6951
subst 6949 6945 6907 6950 6952
+ 137 8
+ 5 138
= 6954 6955
+ 480 8
+ 5 878
= 6957 6958
all 6959
spec 34 122 873
spec 6960 1 6961
spec 6956 64 6962
subst 6944 6946 6908 6953 6963
refl 6940
law 6965
subst 6943 6939 6908 6964 6966
+ 6904 1
+ 786 138
= 6968 6969
+ 1443 5
+ 6971 1
= 6972 6922
all 6973
spec 23 1205 873
spec 6974 122 6975
spec 6970 6810 6976
subst 6906 6940 6909 6967 6977
subst 6906 6909 6803 6938 6978
+ 6801 6729
+ 6904 6747
= 6981 6968
= 6747 1
= 6747 59
subst 6984 6 5615 5633 6752
subst 6983 6819 6810 6879 6985
refl 6980
law 6987
subst 6982 6729 6810 6986 6988
= 6775 6761
= 6774 1
= 6774 516
subst 6992 6 5615 5633 6792
subst 6991 6820 6801 6858 6993
refl 6758
law 6995
subst 6990 6696 6801 6994 6996
subst 6776 6980 6903 6989 6997
subst 6776 6903 6803 6979 6998
subst 6776 6803 6777 6902 6999
subst 6776 6777 6759 6800 7000
mp 6760 6773 7001
mp 6730 6757 7002
mp 872 873 7003
intro 7004
gen 7005
mp 126 873 7006
intro 7007
dne 7008
intro 7009
intro 7010
gen 7011
gen 7012
gen 7013
mp 237 6728 7014
intro 7015
+ 5 203
= 7017 0
= 203 0
imp 7018 7019
imp 227 7020
all 7021
= 5669 0
imp 7023 3722
ind 227
mp 7024 7025 3738
= 9 0
nz 8
law 7028
s 18
= 7030 1
+ 17 6
= 1 7032
addS 5 1
law 7034
refl 7017
law 7036
subst 7033 7017 9 7035 7037
subst 7031 7017 0 873 7038
mp 7027 7029 7039
intro 7040
dne 7041
intro 7042
intro 7043
gen 7044
mp 7022 7026 7045
gen 7046
mp 229 7016 7047
intro 7048
= 179 17
imp 7050 89
all 7051
imp 7052 89
spec 191 5 873
spec 5652 1 5653
spec 2146 5 7055
imp 653 2144
imp 131 7057
spec 220 5 873
spec 7058 1 7059
mp 118 7060 873
mp 197 7061 873
mp 196 7056 7062
mp 214 7063 873
mp 7053 7054 7064
intro 7065
dne 7066
intro 7067
intro 7068
gen 7069
gen 7070
mp 225 7049 7071
intro 7072
mp 202 6102 873
spec 255 1 873
+ 252 5
= 7076 1
= 1 143
refl 145
law 7079
subst 7078 145 17 873 7080
subst 369 17 145 7081 3782
= 7076 138
+ 51 4673
+ 122 203
+ 137 6
= 1 7086
= 7086 1
+ 122 258
+ 137 5615
= 7090 1
+ 51 123
+ 51 5021
= 7093 258
refl 7092
law 7095
subst 7094 123 4673 6898 7096
+ 137 258
+ 51 138
= 7098 7099
spec 6960 51 6961
spec 7100 1 7101
subst 7091 7092 7084 7097 7102
= 7086 138
refl 7085
law 7105
subst 7104 203 258 5681 7106
subst 7088 7089 7084 7103 7107
subst 7087 7085 7084 7108 7106
+ 6548 1
+ 6550 5
= 7111 1
+ 6550 1
= 7113 7099
+ 5615 1
+ 51 8
= 7115 7116
all 7117
spec 23 51 873
spec 7118 122 7119
spec 7114 1 7120
subst 7112 7092 7084 7097 7121
= 7076 13
refl 631
law 7124
subst 7123 331 6548 6600 7125
subst 7077 7110 7084 7122 7126
subst 7077 7084 7085 7109 7127
subst 7083 203 5 5784 7128
subst 7077 145 17 7082 7129
mp 2137 7075 7130
intro 7131
mp 257 873 7132
intro 7133
gen 7134
mp 206 7074 7135
intro 7136
dne 7137
mp 2140 873 7138
intro 7139
= 122 123
= 1 2563
add0 17
law 7143
refl 5621
law 7145
subst 7142 5621 17 7144 7146
subst 7141 0 1 3746 7147
subst 2824 25 5 873 7148
mp 37 873 7149
intro 7150
dne 7151
mp 2140 873 7152
intro 7153
mp 202 7140 7154
intro 7155
dne 7156
mp 2140 873 7157
intro 7158
gen 7159
mp 117 873 7160
intro 7161
dne 7162
intro 7163
intro 7164
gen 7165
gen 7166
mp 221 7073 7167
intro 7168
= 8 178
imp 7170 89
all 7171
imp 7172 89
imp 248 7173
all 7174
imp 216 7175
all 7176
imp 112 89
imp 7178 311
all 7179
ind 216
mp 112 873 3675
intro 7182
dne 7183
intro 7184
gen 7185
mp 7180 7181 7186
= 8 252
imp 7188 89
all 7189
imp 7190 89
spec 185 1 873
spec 184 17 7192
spec 6691 1 873
imp 2134 3074
spec 185 17 873
spec 7195 1 7196
mp 131 7197 873
subst 900 203 5 5784 7198
mp 2140 873 7199
intro 7200
mp 5389 7194 7201
mp 5393 7193 7202
subst 7191 203 5 5784 7203
mp 2039 873 7204
intro 7205
gen 7206
mp 206 7074 7207
intro 7208
dne 7209
mp 7173 873 7210
intro 7211
= 8 331
imp 7213 89
all 7214
imp 7215 89
spec 112 6 873
subst 7216 0 1 3746 7217
mp 7173 873 7218
intro 7219
mp 202 7212 7220
intro 7221
dne 7222
intro 7223
gen 7224
intro 7225
gen 7226
mp 7177 7187 7227
mp 217 7169 7228
intro 7229
imp 7019 89
= 6 203
imp 7232 89
all 7233
imp 7234 89
imp 7231 7235
imp 208 7236
all 7237
imp 3722 89
= 0 203
imp 7240 89
all 7241
imp 7242 89
imp 7239 7243
ind 208
mp 3722 873 2172
intro 7246
dne 7247
intro 7248
mp 7244 7245 7249
= 203 203
spec 7233 1 873
refl 203
law 7253
mp 7251 7252 7254
intro 7255
intro 7256
intro 7257
gen 7258
mp 7238 7250 7259
mp 209 7230 7260
intro 7261
mp 196 7056 873
spec 120 1 873
spec 119 5 7264
subst 394 5 1 873 1711
mp 2086 7265 7266
mp 214 7263 7267
mp 7053 7054 7268
intro 7269
intro 7270
gen 7271
gen 7272
mp 200 7262 7273
intro 7274
nz 1
law 7276
= 7017 4174
+ 1 6
= 7279 5669
= 6 0
imp 7280 7281
+ 1 178
= 7283 13
= 178 5
imp 7284 7285
all 7286
spec 46 203 873
spec 7287 0 7288
spec 7282 5 7289
= 7032 1
+ 178 5
= 7292 1
= 1 5621
refl 4174
law 7295
subst 7294 4174 5 4176 7296
subst 7293 5 4174 7297 873
+ 51 13
= 1 7292
+ 6807 5
= 7301 1
+ 51 18
= 7303 258
refl 7116
law 7305
subst 7304 8 13 5117 7306
+ 6807 1
+ 51 25
= 7308 7309
spec 7118 5 7119
spec 7310 1 7311
subst 7302 7116 7299 7307 7312
= 7292 13
refl 7
law 7315
subst 7314 6 5615 5633 7316
subst 7293 7115 7299 7313 7317
subst 7300 7 7299 7318 7316
+ 5 258
+ 17 5615
= 7321 1
+ 17 258
= 7323 7309
+ 122 8
+ 5 123
= 7325 7326
all 7327
spec 34 5 873
spec 7328 51 7329
spec 7324 1 7330
subst 7322 7116 7299 7307 7331
= 7032 25
subst 7333 203 258 5681 7037
subst 7291 7320 7299 7332 7334
subst 7291 7299 7 7319 7335
subst 7291 7 4174 7298 7336
mp 7278 7290 7337
mp 7019 7277 7338
mp 89 873 7339
intro 7340
gen 7341
mp 189 873 7342
intro 7343
dne 7344
intro 7345
gen 7346
mp 192 7275 7347
intro 7348
spec 3110 1 873
+ 331 5
= 7351 203
= 1 145
refl 25
law 7354
subst 7353 25 5 873 7355
subst 394 5 25 7356 1711
= 7351 1
+ 51 42
s 25
s 145
= 1 7361
= 7361 1
+ 42 51
+ 4638 51
= 7365 1
+ 1 6807
= 7320 7116
spec 34 1 873
spec 33 51 7369
spec 7368 17 7370
+ 1 5553
+ 5 5581
= 7373 8
spec 4674 51 4675
refl 7372
law 7376
subst 7374 5553 6807 7375 7377
+ 4638 1
= 7379 7326
spec 22 17 6816
spec 7380 51 7381
subst 7366 7372 7367 7378 7382
subst 7366 7367 7359 7371 7383
s 42
= 1 7365
+ 42 0
s 7387
+ 4638 0
s 7389
= 7390 203
add0 42
law 7392
refl 7388
law 7394
subst 7391 7387 42 7393 7395
addS 42 0
law 7397
subst 7366 7388 7385 7396 7398
refl 7364
law 7400
subst 7386 7364 7385 7399 7401
= 7361 203
refl 7360
law 7404
subst 7403 25 42 4676 7405
subst 7363 7385 7364 7402 7406
subst 7363 7364 7359 7384 7407
subst 7362 7360 7359 7408 7405
+ 6548 5
= 7410 1
+ 51 145
= 7412 258
refl 7309
law 7414
subst 7413 25 42 4676 7415
= 7110 7092
spec 7118 17 7119
spec 7417 1 7418
subst 7411 7309 7359 7416 7419
= 7351 13
= 331 1
= 1 5581
= 5581 1
= 6587 203
refl 5622
law 7426
subst 7425 5621 17 7144 7427
addS 17 0
law 7429
subst 7424 5622 178 7428 7430
refl 5553
law 7432
subst 7423 5553 178 7431 7433
subst 7422 5553 6807 7375 7434
refl 179
law 7436
subst 7421 178 6807 7435 7437
subst 7358 7308 7359 7420 7438
subst 7358 7359 7360 7409 7439
subst 7352 25 5 7357 7440
mp 180 7350 7441
intro 7442
mp 3112 873 7443
intro 7444
gen 7445
mp 117 873 7446
intro 7447
dne 7448
intro 7449
gen 7450
gen 7451
mp 186 7349 7452
intro 7453
spec 140 1 873
+ 123 5
= 7456 18
= 5152 123
= 5021 122
imp 7458 7459
+ 480 17
+ 7461 1
= 7462 8
= 7461 5
imp 7463 7464
all 7465
spec 40 123 873
spec 7466 17 7467
spec 7460 5 7468
+ 5021 17
= 7470 1
+ 1 4638
+ 143 5
= 1 7473
= 7473 1
+ 4940 5
= 7476 1
+ 5 4673
spec 7328 1 7329
spec 32 122 7479
+ 17 5021
= 7481 25
refl 7326
law 7483
subst 7482 123 4673 6898 7484
+ 4940 1
+ 17 138
= 7486 7487
= 169 7325
all 7489
spec 23 5 873
spec 7490 122 7491
spec 7488 1 7492
subst 7477 7326 7478 7485 7493
subst 7477 7478 7472 7480 7494
= 7473 13
refl 169
law 7497
subst 7496 145 4638 4965 7498
subst 7475 7379 7472 7495 7499
subst 7474 169 7472 7500 7498
+ 4673 5
+ 6806 17
= 7503 1
+ 1 145
+ 5 143
= 7506 8
refl 7505
law 7508
subst 7507 145 4638 4965 7509
+ 6806 1
= 7511 6955
spec 22 122 6816
spec 7512 5 7513
subst 7504 7505 7472 7510 7514
= 7470 42
refl 7456
law 7517
subst 7516 123 4673 6898 7518
subst 7471 7502 7472 7515 7519
subst 7471 7472 169 7501 7520
subst 7471 169 18 873 7521
mp 7457 7469 7522
mp 124 7455 7523
intro 7524
mp 142 873 7525
intro 7526
gen 7527
mp 172 873 7528
intro 7529
dne 7530
intro 7531
gen 7532
gen 7533
gen 7534
mp 177 7454 7535
intro 7536
= 6489 156
imp 7538 89
all 7539
imp 7540 89
= 6501 1116
imp 7542 89
all 7543
imp 7544 89
+ 1205 516
+ 1116 7546
= 7547 156
spec 7543 7546 873
+ 786 64
+ 6354 7550
= 7551 1048
+ 767 17
= 1 7553
refl 5163
law 7555
subst 7554 5163 137 873 7556
subst 2636 137 5163 7557 3236
* 7553 5
+ 786 7559
+ 6354 7560
* 7553 1
= 7561 7562
= 1 5021
refl 123
law 7565
subst 7564 123 17 873 7566
subst 369 17 123 7567 3782
= 7561 1
+ 1205 1443
+ 1765 7570
+ 64 7571
* 5163 123
* 7553 5021
= 1 7574
= 7574 1
+ 5 480
* 7577 4673
+ 17 767
* 7579 6806
= 7580 1
+ 64 1205
+ 1765 1443
+ 7582 7583
+ 993 786
+ 4390 1453
+ 7585 7586
= 7587 1
+ 1205 7583
+ 64 7589
+ 786 7586
+ 993 7591
= 7592 6740
+ 4390 1
+ 786 7594
+ 4390 6406
= 7595 7596
spec 6926 1765 6927
spec 7597 1443 7598
refl 7590
law 7600
subst 7593 7589 7571 7599 7601
+ 7585 1
= 7603 6920
+ 791 5
+ 7605 1
+ 791 8
= 7606 7607
all 7608
spec 23 64 873
spec 7609 1205 7610
spec 7604 7583 7611
subst 7588 7590 7572 7602 7612
* 5 4673
* 480 4673
+ 7614 7615
* 17 6806
* 767 6806
+ 7617 7618
= 7619 1
+ 7582 7615
+ 7585 7618
= 7622 7603
= 7618 1
+ 483 1116
+ 950 6354
= 7626 1
+ 1765 1116
+ 4390 6354
= 7629 7594
= 2239 4276
spec 66 480 873
spec 7631 122 7632
refl 7628
law 7634
subst 7630 1116 1443 7633 7635
+ 1 6354
= 7626 7637
spec 7631 1 7632
refl 7625
law 7640
subst 7638 483 1765 7639 7641
subst 7627 7628 7583 7636 7642
* 767 8
+ 950 2239
= 7644 7645
spec 5448 1 5449
spec 7646 122 7647
subst 7624 7625 7583 7643 7648
refl 7621
law 7650
subst 7623 7615 7583 7649 7651
+ 1 7618
= 7619 7653
= 7617 1
+ 59 1205
+ 69 786
= 7657 6407
= 70 1230
spec 66 5 873
spec 7659 1 7660
refl 7656
law 7662
subst 7658 59 64 7661 7663
* 122 8
+ 158 375
= 7665 7666
all 7667
spec 74 5 873
spec 7668 1 7669
spec 72 122 7670
subst 7655 7656 7582 7664 7671
refl 7616
law 7673
subst 7654 7614 7582 7672 7674
subst 7620 7621 7584 7652 7675
* 7579 1
+ 70 2239
= 7677 7678
* 145 1
+ 375 59
= 7680 7681
all 7682
spec 80 5 873
spec 7683 480 7684
spec 7679 4673 7685
subst 7581 7616 7584 7676 7686
subst 7581 7584 7572 7613 7687
* 7577 123
* 7579 5021
= 7690 7677
refl 7689
law 7692
subst 7691 123 4673 6898 7693
* 1 5021
= 7574 7695
spec 4745 5 4746
refl 7573
law 7698
subst 7696 5163 7577 7697 7699
subst 7576 7689 7578 7694 7700
subst 7576 7578 7572 7688 7701
subst 7575 7573 7572 7702 7699
+ 1765 1205
+ 64 7704
+ 1443 7705
+ 4390 786
+ 993 7707
+ 1453 7708
= 7709 1
+ 1443 7704
+ 64 7711
+ 1453 7707
+ 993 7713
= 7714 6740
= 7713 1
+ 1443 1205
+ 1765 7717
+ 1453 786
+ 4390 7719
= 7720 7594
+ 1453 1
+ 1 1453
= 7722 7723
spec 15 1443 873
spec 7724 1205 7725
refl 7718
law 7727
subst 7721 7717 7570 7726 7728
+ 1453 7594
+ 4390 7722
= 7730 7731
+ 1557 8
+ 1557 1
+ 5 7734
= 7733 7735
all 7736
spec 34 1443 873
spec 7737 1765 7738
spec 7732 1205 7739
subst 7716 7718 7571 7729 7740
refl 7712
law 7742
subst 7715 7711 7571 7741 7743
+ 1453 6740
+ 993 7722
= 7745 7746
spec 7737 64 7738
spec 7747 7704 7748
subst 7710 7712 7572 7744 7749
* 5163 1
+ 1205 7751
+ 1443 7752
+ 1453 7560
= 7754 7722
= 7560 1
+ 64 1765
+ 1205 7757
+ 993 4390
+ 786 7759
= 7760 1
+ 1205 1765
+ 64 7762
+ 786 4390
+ 993 7764
= 7765 6740
spec 6408 1765 6409
refl 7763
law 7768
subst 7766 7762 7704 7767 7769
spec 6921 1765 6928
subst 7761 7763 7705 7770 7771
= 7560 6406
= 7559 1
* 7577 1
* 7579 5
= 7776 1
+ 59 483
+ 69 950
= 7779 1
+ 64 483
+ 993 950
= 7782 6740
refl 7781
law 7784
subst 7783 483 1765 7639 7785
= 7779 5417
refl 7778
law 7788
subst 7787 59 64 7661 7789
subst 7780 7781 7757 7786 7790
spec 7679 1 7685
subst 7777 7778 7757 7791 7792
= 7559 64
refl 7751
law 7795
subst 7794 5163 7577 7697 7796
subst 7774 7775 7757 7793 7797
refl 7752
law 7799
subst 7773 7751 7757 7798 7800
subst 7756 7758 7705 7772 7801
refl 7753
law 7803
subst 7755 7752 7705 7802 7804
+ 1 7560
= 7561 7806
+ 1116 7752
refl 7808
law 7809
subst 7807 1116 1443 7633 7810
subst 7569 7753 7706 7805 7811
subst 7569 7706 7572 7750 7812
subst 7569 7572 7573 7703 7813
subst 7563 123 17 7568 7814
subst 7552 5163 137 7558 7815
mp 7548 7549 7816
intro 7817
mp 7545 873 7818
intro 7819
gen 7820
mp 126 873 7821
intro 7822
dne 7823
mp 7541 873 7824
intro 7825
gen 7826
mp 141 873 7827
intro 7828
dne 7829
intro 7830
intro 7831
gen 7832
gen 7833
gen 7834
gen 7835
mp 168 7537 7836
intro 7837
+ 480 122
+ 7839 1
= 7840 143
imp 7841 89
all 7842
imp 7843 89
+ 767 137
+ 7845 1
= 7846 7839
imp 7847 89
all 7848
imp 7849 89
+ 7839 8
= 7851 143
spec 7848 8 873
+ 7845 18
= 7854 4673
+ 7553 1
= 7854 7856
= 7854 1
+ 122 480
+ 5 7859
+ 1 7860
+ 5163 123
+ 7553 5021
= 1 7863
= 7863 1
+ 7577 4673
+ 7579 6806
= 7867 1
+ 1 7859
+ 5 7869
spec 32 7859 7479
+ 480 4673
+ 5 7872
+ 767 6806
+ 17 7874
= 7875 25
= 7874 1
+ 1 7839
+ 5 7845
= 7879 8
spec 4745 122 4746
refl 7878
law 7882
subst 7880 7839 7859 7881 7883
+ 1004 8
+ 5 4874
= 7885 7886
all 7887
spec 34 480 873
spec 7888 1 7889
spec 4629 122 7890
subst 7877 7878 7869 7884 7891
refl 7873
law 7893
subst 7876 7872 7869 7892 7894
+ 7579 1
+ 17 3095
= 7896 7897
spec 7490 480 7491
spec 7898 4673 7899
subst 7868 7873 7870 7895 7900
subst 7868 7870 7861 7871 7901
+ 7577 123
+ 7579 5021
= 7904 7896
refl 7903
law 7906
subst 7905 123 4673 6898 7907
+ 1 5021
= 7863 7909
refl 7862
law 7911
subst 7910 5163 7577 7697 7912
subst 7865 7903 7866 7908 7913
subst 7865 7866 7861 7902 7914
subst 7864 7862 7861 7915 7912
+ 7859 13
+ 137 767
+ 7918 5095
= 7919 1
+ 1 7577
+ 122 7921
+ 5 7579
+ 137 7923
= 7924 1
+ 122 7577
+ 1 7926
+ 137 7579
+ 5 7928
= 7929 8
+ 137 25
= 7931 7487
spec 6960 5 6961
spec 7932 480 7933
refl 7927
law 7935
subst 7930 7926 7860 7934 7936
spec 6956 7577 6962
subst 7925 7927 7861 7937 7938
+ 480 13
+ 122 7940
+ 767 5095
+ 137 7942
= 7943 138
= 7942 1
+ 1 5163
+ 5 7553
= 7947 8
refl 7946
law 7949
subst 7948 5163 7577 7697 7950
spec 4629 5 7890
subst 7945 7946 7921 7951 7952
refl 7941
law 7954
subst 7944 7940 7921 7953 7955
+ 7918 1
+ 137 3095
= 7957 7958
= 5164 6957
all 7960
spec 23 122 873
spec 7961 480 7962
spec 7959 13 7963
subst 7920 7941 7922 7956 7964
subst 7920 7922 7861 7939 7965
+ 7859 8
+ 7918 18
= 7968 7957
refl 7967
law 7970
subst 7969 8 13 5117 7971
+ 1 18
= 7854 7973
refl 7851
law 7975
subst 7974 7839 7859 7881 7976
subst 7858 7967 7917 7972 7977
subst 7858 7917 7861 7966 7978
subst 7858 7861 7862 7916 7979
subst 7857 123 17 7568 7980
subst 7855 5163 137 7558 7981
mp 7852 7853 7982
intro 7983
mp 7850 873 7984
intro 7985
gen 7986
mp 126 873 7987
intro 7988
dne 7989
mp 7844 873 7990
intro 7991
gen 7992
mp 141 873 7993
intro 7994
dne 7995
intro 7996
intro 7997
gen 7998
gen 7999
gen 8000
gen 8001
mp 155 7838 8002
intro 8003
= 6954 17
spec 3092 8 873
+ 480 18
= 8007 1
= 8007 13
= 1 7461
refl 5021
law 8011
subst 8010 5021 122 873 8012
refl 122
law 8014
subst 2473 122 5021 8013 8015
+ 1 6806
+ 7461 5
= 1 8018
= 8018 1
+ 17 480
+ 8021 5
= 8022 1
+ 5 3222
spec 32 137 7479
+ 17 5163
= 8026 25
spec 4382 1 4383
refl 6955
law 8029
subst 8027 138 3222 8028 8030
+ 8021 1
+ 17 878
= 8032 8033
spec 7490 137 7491
spec 8034 1 8035
subst 8023 6955 8024 8031 8036
subst 8023 8024 8017 8025 8037
= 8018 13
spec 4382 5 4383
refl 5152
law 8041
subst 8039 5021 6806 8040 8042
subst 8020 7511 8017 8038 8043
subst 8019 5152 8017 8044 8042
+ 137 13
+ 480 5095
= 8047 1
+ 5 7461
= 8049 8
refl 7909
law 8051
subst 8050 5021 6806 8040 8052
spec 4630 1 4631
spec 6959 5 8054
subst 8048 7909 8017 8053 8055
= 8007 878
refl 6954
law 8058
subst 8057 8 13 5117 8059
subst 8008 8046 8017 8056 8060
subst 8008 8017 5152 8045 8061
subst 8009 5021 122 8016 8062
subst 8008 123 17 7568 8063
mp 8005 8006 8064
intro 8065
mp 3094 873 8066
intro 8067
gen 8068
mp 126 873 8069
intro 8070
dne 8071
mp 5567 873 8072
intro 8073
gen 8074
mp 126 873 8075
intro 8076
dne 8077
intro 8078
intro 8079
gen 8080
gen 8081
gen 8082
mp 136 8004 8083
intro 8084
= 4174 1
spec 116 0 873
= 5621 1
subst 8088 5 1 873 4176
mp 8086 8087 8089
intro 8090
intro 8091
gen 8092
gen 8093
mp 121 8085 8094
intro 8095
spec 110 1 873
mp 3 8097 2774
intro 8098
gen 8099
mp 113 8096 8100
intro 8101
= 5669 1
spec 105 0 873
mp 8103 8104 5673
intro 8105
gen 8106
mp 108 8102 8107
intro 8108
* 1 0
= 8110 0
spec 100 0 873
mul0 1
law 8113
mp 8111 8112 8114
intro 8115
gen 8116
mp 103 8109 8117
intro 8118
spec 95 1 873
spec 56 1 873
mp 56 8120 8121
intro 8122
gen 8123
mp 98 8119 8124
intro 8125
spec 90 51 873
mp 53 8127 6869
intro 8128
gen 8129
mp 93 8126 8130
intro 8131
* 69 203
* 17 231
= 8133 8134
imp 84 8135
all 8136
* 59 0
* 5 8110
= 8138 8139
ind 84
* 69 0
= 8142 1
= 2552 70
= 1 3724
refl 8110
law 8146
subst 8145 8110 0 8114 8147
refl 3724
law 8149
subst 8144 0 8110 8148 8150
= 1 2552
mul0 5
law 8153
subst 8152 3724 0 8154 8150
subst 2163 3724 8139 8151 8155
mul0 59
law 8157
subst 8143 0 8139 8156 8158
mp 8140 8141 8159
* 583 6
= 8161 1
+ 82 69
* 583 5
+ 8164 583
= 8165 1
+ 83 69
* 122 69
+ 8168 583
= 8169 1
+ 59 5
* 17 8171
+ 69 17
* 122 8173
= 8174 375
= 1 6780
mulS 5 1
law 8177
refl 231
law 8179
subst 8176 231 8171 8178 8180
refl 8172
law 8182
subst 8175 8171 231 8181 8183
= 1 8174
* 122 354
+ 8168 375
= 8186 8187
* 137 8
+ 514 516
= 8189 8190
all 8191
spec 74 17 873
spec 8192 59 8193
spec 8188 5 8194
subst 8185 8172 8167 8195 8183
subst 8170 8172 8134 8184 8196
+ 1 583
= 8165 8198
refl 8163
law 8200
subst 8199 82 83 873 8201
subst 8166 8167 8134 8197 8202
mulS 69 1
law 8204
subst 8162 8163 8134 8203 8205
intro 8206
gen 8207
mp 8137 8160 8208
gen 8209
gen 8210
mp 87 8132 8211
intro 8212
* 5127 5
= 8214 1
* 1 18
* 5 5127
= 8217 1
+ 1230 64
+ 1205 993
= 8220 1
+ 70 64
+ 158 993
= 8223 2512
spec 66 1 873
spec 65 5 8225
refl 8222
law 8227
subst 8224 64 59 8226 8228
= 8220 6867
spec 65 17 8225
refl 8219
law 8232
subst 8230 1230 70 8231 8233
subst 8221 8222 77 8229 8234
* 5 123
+ 1205 59
= 8236 8237
spec 73 17 6876
spec 8238 5 8239
subst 8218 8219 77 8235 8240
* 5127 1
* 1 5127
= 8242 8243
spec 66 18 873
spec 8244 1 8245
subst 8215 8216 77 8241 8246
gen 8247
gen 8248
gen 8249
mp 81 8213 8250
intro 8251
* 17 7017
+ 69 230
= 8253 8254
imp 72 8255
all 8256
* 5 5669
+ 59 3724
= 8258 8259
ind 72
* 17 4174
= 8262 1
= 69 1
+ 59 0
+ 69 0
= 8266 354
refl 8265
law 8268
subst 8267 0 3724 8155 8269
= 1 8266
add0 59
law 8272
subst 8271 8265 59 8273 8269
subst 8264 8265 8259 8270 8274
= 8262 70
refl 8258
law 8277
subst 8276 5669 1 5673 8278
subst 8263 59 8259 8275 8279
mp 8260 8261 8280
* 122 7032
= 8282 1
* 17 9
* 122 7030
= 8285 1
+ 68 17
* 122 18
+ 8288 122
= 8289 1
+ 71 17
+ 583 158
+ 8292 122
= 8293 1
+ 70 17
+ 69 8295
+ 158 122
+ 583 8297
= 8298 584
mulS 17 1
law 8300
subst 6697 230 8295 8301 6699
refl 8296
law 8303
subst 8299 8295 230 8302 8304
+ 8292 1
+ 583 2512
= 8306 8307
+ 2831 1
+ 636 8
= 8309 8310
all 8311
spec 23 69 873
spec 8312 70 8313
spec 8308 17 8314
subst 8294 8296 8254 8305 8315
= 8289 4673
refl 8287
law 8318
subst 8317 68 71 873 8319
subst 8290 8291 8254 8316 8320
mulS 17 8
law 8322
subst 8286 8287 8254 8321 8323
= 8282 375
refl 8253
law 8326
subst 8325 7017 9 7035 8327
subst 8283 8284 8254 8324 8328
intro 8329
gen 8330
mp 8257 8281 8331
gen 8332
gen 8333
mp 75 8252 8334
intro 8335
* 203 5
= 231 8337
imp 65 8338
all 8339
= 8110 48
ind 65
= 3724 1
subst 6183 48 0 6182 6185
subst 8343 0 48 8344 8114
mp 8341 8342 8345
= 6780 1
= 8173 1
+ 64 5
* 6 17
= 1 8350
spec 62 1 873
spec 61 5 8352
refl 8337
law 8354
subst 8351 8337 8349 8353 8355
= 8173 42
refl 8171
law 8358
subst 8357 59 64 873 8359
subst 8348 8349 8337 8356 8360
subst 8347 8171 8337 8361 8178
intro 8362
gen 8363
mp 8340 8346 8364
gen 8365
mp 67 8336 8366
intro 8367
* 6 203
+ 231 203
= 8369 8370
imp 61 8371
all 8372
+ 8110 0
= 5918 8374
ind 61
= 5922 1
+ 3724 0
= 1 8378
add0 8110
law 8380
refl 8374
law 8382
subst 8379 8374 8110 8381 8383
subst 2163 8110 8374 8384 8148
subst 8377 0 8374 8385 5926
mp 8375 8376 8386
* 178 6
= 8388 1
+ 3125 178
= 8390 1
+ 60 6
+ 69 5
+ 8393 178
= 8394 1
+ 60 5
s 8396
+ 8393 17
s 8398
= 8399 1
+ 8171 1
s 8401
+ 8173 5
s 8403
= 8404 1
+ 8171 203
+ 8173 6
= 8407 7279
refl 8406
law 8409
subst 8408 8171 231 8181 8410
= 1 8407
addS 8171 1
law 8413
subst 8412 8406 8402 8414 8410
subst 8405 8406 8370 8411 8415
= 8399 203
+ 8393 1
+ 354 5
= 8418 8419
+ 2765 1
+ 584 5
= 8421 8422
all 8423
spec 29 59 873
spec 8424 1 8425
spec 8420 5 8426
refl 8397
law 8428
subst 8417 8396 8401 8427 8429
subst 8400 8402 8370 8416 8430
addS 60 5
law 8432
subst 8395 8397 8370 8431 8433
= 8390 7283
subst 8435 58 60 873 6053
subst 8391 8392 8370 8434 8436
mulS 6 1
law 8438
subst 8389 6051 8370 8437 8439
intro 8440
gen 8441
mp 8373 8387 8442
gen 8443
mp 63 8368 8444
intro 8445
* 51 203
= 8447 203
imp 56 8448
all 8449
* 51 0
= 8451 0
ind 56
mul0 51
law 8454
mp 8452 8453 8455
* 51 6
= 8457 1
+ 55 51
+ 6553 51
= 8460 1
+ 55 0
s 8462
+ 6553 0
s 8464
= 8465 1
s 55
s 6553
= 8468 203
refl 8467
law 8470
subst 8469 55 1 873 8471
= 8465 203
add0 55
law 8474
refl 8463
law 8476
subst 8473 8462 55 8475 8477
subst 8466 8467 203 8472 8478
addS 55 0
law 8480
subst 8461 8463 203 8479 8481
mulS 51 1
law 8483
subst 8458 8459 203 8482 8484
intro 8485
gen 8486
mp 8450 8456 8487
mp 57 8446 8488
intro 8489
= 6280 1
+ 8110 1
+ 3724 5
= 8493 1
= 8493 13
refl 8492
law 8496
subst 8495 8110 0 8114 8497
subst 8494 2 1 2774 8498
mulS 1 0
law 8500
subst 8491 8492 1 8499 8501
gen 8502
mp 54 8490 8503
intro 8504
* 0 203
= 8506 0
imp 49 8507
all 8508
* 0 0
= 8510 0
ind 49
mul0 0
law 8513
mp 8511 8512 8514
* 0 6
= 8516 1
+ 48 0
+ 2776 0
= 8519 1
add0 48
law 8521
subst 8520 48 0 873 8522
mulS 0 1
law 8524
subst 8517 8518 0 8523 8525
intro 8526
gen 8527
mp 8509 8515 8528
mp 50 8505 8529
intro 8530
= 123 25
imp 8532 872
= 138 8
imp 8534 2850
all 8535
spec 40 17 873
spec 8536 5 8537
spec 8533 1 8538
= 145 1
= 4638 1
spec 14 5 5663
subst 8541 13 8 8542 873
subst 8540 42 8 8543 4676
mp 36 8539 8544
intro 8545
gen 8546
gen 8547
gen 8548
mp 47 8531 8549
intro 8550
+ 17 203
= 8552 7017
imp 8553 37
imp 38 8554
all 8555
= 4174 5669
imp 8557 114
ind 38
subst 8088 5669 1 5673 873
subst 652 4174 1 8560 7297
intro 8561
mp 8558 8559 8562
= 7360 9
inj 25 8
law 8565
+ 122 6
= 8567 1
subst 8568 7017 9 7035 873
= 1 8567
addS 17 1
law 8571
refl 8552
law 8573
subst 8570 8552 7360 8572 8574
subst 7363 8552 9 8569 8575
mp 8564 8566 8576
mp 36 873 8577
intro 8578
intro 8579
gen 8580
mp 8556 8563 8581
gen 8582
gen 8583
mp 41 8551 8584
intro 8585
+ 122 18
= 8587 1
+ 5127 5
= 8589 1
+ 5095 1
+ 5218 1
+ 17 123
= 8592 8593
spec 7490 17 7491
spec 8594 1 8595
= 8589 13
spec 4674 5 4675
refl 19
law 8599
subst 8597 18 5095 8598 8600
subst 8590 8591 31 8596 8601
= 1 8589
+ 5127 1
+ 122 25
= 8604 8605
= 5152 6954
all 8607
spec 23 17 873
spec 8608 5 8609
spec 8606 1 8610
subst 8603 19 20 8611 8600
subst 8588 19 31 8602 8612
gen 8613
gen 8614
gen 8615
mp 35 8586 8616
intro 8617
+ 17 13
+ 145 17
= 1 8620
spec 8608 1 8609
spec 7489 5 8622
refl 26
law 8624
subst 8621 26 8619 8623 8625
= 8587 123
refl 20
law 8628
subst 8627 8 13 5117 8629
subst 8588 8619 26 8626 8630
subst 8590 20 26 8631 8611
gen 8632
gen 8633
gen 8634
mp 30 8618 8635
intro 8636
+ 18 203
+ 17 7017
= 8638 8639
imp 21 8640
all 8641
+ 8 0
+ 5 5669
= 8643 8644
ind 21
+ 18 0
= 8647 1
= 18 25
= 1 4174
refl 5669
law 8651
subst 8650 5669 1 5673 8652
refl 8
law 8654
subst 8649 1 5669 8653 8655
add0 8
law 8657
subst 8648 8 8644 8656 8658
mp 8645 8646 8659
+ 5127 6
= 8661 1
s 19
s 8589
= 8664 1
s 20
s 8587
= 8667 1
+ 17 9
+ 122 7030
= 8670 123
refl 8669
law 8672
subst 8671 9 7017 7038 8673
= 1 8670
addS 17 8
law 8676
subst 8675 8669 8666 8677 8673
subst 8668 8669 8639 8674 8678
= 8664 203
refl 8663
law 8681
subst 8680 19 20 873 8682
subst 8665 8666 8639 8679 8683
addS 18 1
law 8685
subst 8662 8663 8639 8684 8686
intro 8687
gen 8688
mp 8642 8660 8689
gen 8690
gen 8691
mp 24 8637 8692
intro 8693
+ 203 5
= 7017 8695
imp 14 8696
all 8697
= 5669 2
ind 14
= 1 5153
refl 2
law 8702
subst 8701 2 1 2774 8703
subst 8086 1 2 8704 5673
mp 8699 8700 8705
s 13
+ 6 17
= 1 8708
spec 11 1 873
spec 10 5 8710
refl 8695
law 8712
subst 8709 8695 8707 8711 8713
= 7030 203
refl 9
law 8716
subst 8715 8 13 873 8717
subst 7031 8707 8695 8714 8718
subst 7291 9 8695 8719 7035
intro 8720
gen 8721
mp 8698 8706 8722
gen 8723
mp 16 8694 8724
intro 8725
+ 6 203
s 7017
= 8727 8728
imp 10 8729
all 8730
+ 203 0
= 8732 5670
ind 10
+ 6 0
= 8735 1
subst 7232 1 5669 8653 7254
add0 203
law 8738
subst 8736 203 5670 8737 8739
mp 8733 8734 8740
+ 178 6
= 8742 1
s 7
s 7292
= 8745 1
s 9
s 7030
= 8748 203
refl 8747
law 8750
subst 8749 9 7017 7038 8751
= 8745 203
refl 8744
law 8754
subst 8753 7 9 873 8755
subst 8746 8747 8728 8752 8756
addS 6 1
law 8758
subst 8743 8744 8728 8757 8759
intro 8760
gen 8761
mp 8731 8741 8762
gen 8763
mp 12 8726 8764
intro 8765
+ 0 203
= 8767 203
imp 3 8768
all 8769
+ 0 0
= 8771 0
ind 3
add0 0
law 8774
mp 8772 8773 8775
+ 0 6
= 8777 1
s 2
s 5153
= 8780 203
refl 8779
law 8782
subst 8781 2 1 873 8783
addS 0 1
law 8785
subst 8778 8779 203 8784 8786
intro 8787
gen 8788
mp 8770 8776 8789
mp 4 8766 8790"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 9
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 9 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n0 * n3) = (n1 * n2)) → (((n0 = n1) → ((n2 = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → (((n0 * n3) = (n1 * n2)) → ((n0 = n1) ∧ (n2 = n3))))))))))) :=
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
