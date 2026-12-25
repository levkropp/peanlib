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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
v n1
* 10 11
* 10 2
= 12 13
= 11 2
imp 14 15
imp 9 16
all 17
all 18
all 19"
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
= 7 17
imp 193 80
all 194
imp 195 80
imp 177 196
all 197
all 198
imp 163 80
imp 200 181
all 201
all 202
s 113
+ 204 1
= 205 98
imp 206 80
all 207
imp 208 80
+ 51 1
= 210 17
imp 211 80
all 212
imp 213 80
s 132
+ 215 1
= 216 134
imp 217 80
all 218
imp 219 80
imp 94 220
imp 214 221
imp 209 222
all 223
all 224
all 225
all 226
= 8 98
imp 228 80
all 229
imp 230 80
= 17 1
imp 231 232
imp 107 233
hyp
spec 191 5 235
spec 234 1 236
imp 196 80
spec 202 1 235
spec 201 5 239
* 1 17
* 5 17
= 241 242
* 5 98
s 244
+ 245 1
* 17 98
= 246 247
imp 248 80
all 249
imp 250 80
* 17 113
s 252
+ 253 1
= 254 5
imp 255 80
all 256
imp 257 80
= 244 1
imp 259 80
imp 258 260
spec 166 241 235
spec 261 242 262
= 99 98
imp 264 80
all 265
imp 266 80
= 210 98
imp 268 80
all 269
imp 270 80
= 146 98
imp 272 80
all 273
imp 274 80
= 210 113
imp 276 80
all 277
imp 278 80
= 114 5
imp 280 80
all 281
imp 282 80
= 254 134
imp 284 80
all 285
imp 286 80
imp 283 287
imp 279 288
imp 275 289
s 98
+ 291 1
= 292 113
imp 293 80
all 294
imp 295 80
* 98 17
s 297
+ 298 1
* 113 5
= 299 300
imp 301 80
all 302
imp 303 80
imp 94 304
imp 214 305
imp 296 306
all 307
spec 226 1 235
spec 225 5 309
spec 308 17 310
spec 290 17 311
mp 196 312 235
mp 271 313 235
spec 83 17 235
mp 267 314 315
mp 251 263 316
= 1 247
= 247 1
= 297 1
* 98 1
* 1 98
= 321 322
spec 63 17 235
spec 323 1 324
subst 320 67 241 325 235
= 1 297
spec 323 5 324
refl 66
law 329
subst 327 66 242 328 330
subst 319 66 241 326 331
refl 242
law 333
subst 318 242 241 332 334
mp 243 317 335
intro 336
mp 238 240 337
mp 94 237 338
= 292 5
imp 340 80
all 341
imp 342 80
imp 343 80
imp 344 231
spec 202 5 235
spec 345 1 346
= 242 241
s 247
+ 349 1
= 350 244
imp 351 80
all 352
imp 353 80
* 98 113
s 355
+ 356 1
= 357 5
imp 358 80
all 359
imp 360 80
imp 319 80
imp 361 362
spec 166 242 235
spec 363 241 364
= 292 17
imp 366 80
all 367
imp 368 80
= 357 66
imp 370 80
all 371
imp 372 80
imp 283 373
imp 279 374
imp 369 375
v n5
s 377
+ 378 1
= 379 98
imp 380 80
all 381
imp 382 80
* 377 17
s 384
+ 385 1
= 386 134
imp 387 80
all 388
imp 389 80
imp 94 390
imp 214 391
imp 383 392
all 393
all 394
spec 226 5 235
spec 395 1 396
spec 224 17 397
spec 376 17 398
mp 163 399 235
mp 271 400 235
mp 267 401 315
mp 354 365 402
mp 348 403 332
intro 404
mp 200 347 405
mp 181 339 406
intro 407
intro 408
gen 409
gen 410
gen 411
intro 412
* 204 17
+ 414 1
= 415 134
imp 416 80
all 417
imp 418 80
= 216 414
imp 420 80
all 421
imp 422 80
* 377 98
s 424
+ 425 1
* 378 98
= 426 427
imp 428 80
all 429
imp 430 80
+ 427 1
= 432 5
imp 433 80
all 434
imp 435 80
= 426 5
imp 437 80
all 438
imp 439 80
imp 436 440
imp 431 441
v n6
* 443 113
s 444
+ 445 1
= 446 17
imp 447 80
all 448
imp 449 80
= 446 5
imp 451 80
all 452
imp 453 80
imp 94 454
imp 450 455
all 456
* 291 5
s 134
spec 111 459 235
spec 457 458 460
spec 442 67 461
+ 132 51
+ 463 1
= 464 414
imp 465 80
all 466
imp 467 80
= 216 463
imp 469 80
all 470
imp 471 80
+ 424 51
= 426 473
imp 474 80
all 475
imp 476 80
+ 473 1
= 478 5
imp 479 80
all 480
imp 481 80
imp 482 440
imp 477 483
+ 134 51
spec 457 485 460
spec 484 458 486
= 459 485
= 215 1
imp 489 440
spec 96 459 235
spec 490 485 491
+ 51 244
= 1 463
= 463 1
+ 244 51
+ 252 1
+ 1 252
= 497 498
spec 15 244 235
spec 499 51 500
+ 1 51
= 463 502
* 113 1
* 1 113
= 504 505
spec 63 98 235
spec 506 5 507
refl 485
law 509
subst 503 134 244 508 510
subst 495 496 493 501 511
subst 494 485 493 512 510
+ 252 51
= 1 514
= 514 1
+ 244 0
s 517
+ 252 0
s 519
= 520 170
add0 244
law 522
refl 518
law 524
subst 521 517 244 523 525
addS 244 0
law 527
subst 516 518 245 526 528
refl 496
law 530
subst 515 496 245 529 531
= 215 170
refl 459
law 534
subst 533 134 244 508 535
subst 489 245 496 532 536
subst 489 496 493 501 537
subst 489 493 485 513 538
mp 488 492 539
mp 472 487 540
+ 132 17
+ 542 1
= 543 414
imp 544 80
all 545
imp 546 80
= 464 542
imp 548 80
all 549
imp 550 80
+ 424 98
= 478 552
imp 553 80
all 554
imp 555 80
+ 552 1
= 557 5
imp 558 80
all 559
imp 560 80
imp 561 482
imp 556 562
+ 444 51
+ 564 1
= 565 17
imp 566 80
all 567
imp 568 80
= 565 5
imp 570 80
all 571
imp 572 80
imp 94 573
imp 569 574
all 575
+ 134 5
spec 111 485 235
spec 576 577 578
spec 563 458 579
= 133 132
imp 581 80
all 582
imp 583 80
+ 424 1
= 585 424
imp 586 80
all 587
imp 588 80
= 210 5
imp 590 80
all 591
imp 592 80
+ 424 5
= 478 594
imp 595 80
all 596
imp 597 80
imp 593 598
imp 589 599
+ 444 1
= 601 444
imp 602 80
all 603
imp 604 80
+ 444 17
+ 606 1
+ 444 5
= 607 608
imp 609 80
all 610
imp 611 80
imp 94 612
imp 605 613
all 614
v n7
* 616 377
+ 617 1
= 618 98
imp 619 80
all 620
imp 621 80
+ 617 17
+ 623 1
= 624 121
imp 625 80
all 626
imp 627 80
imp 94 628
imp 622 629
all 630
all 631
spec 130 134 235
spec 632 134 633
spec 615 51 634
spec 600 5 635
spec 83 134 235
mp 584 636 637
mp 214 638 235
mp 551 580 639
= 577 458
= 542 1
imp 642 561
spec 96 577 235
spec 643 458 644
+ 5 244
= 1 414
= 414 1
+ 51 98
* 649 5
+ 51 113
* 651 17
= 652 1
* 51 5
+ 654 134
* 51 17
+ 656 132
= 657 1
+ 5 134
+ 17 132
= 660 25
refl 659
law 662
subst 661 134 244 508 663
+ 1 132
= 657 665
spec 53 5 235
refl 655
law 668
subst 666 654 5 667 669
subst 658 659 646 664 670
* 651 1
+ 52 504
= 672 673
+ 51 5
* 675 1
+ 52 56
= 676 677
all 678
spec 77 51 235
spec 679 98 680
spec 674 5 681
subst 653 655 646 671 682
= 414 241
= 204 1
+ 98 51
+ 1 113
= 114 687
spec 15 98 235
spec 688 51 689
+ 113 51
= 1 691
= 691 1
+ 98 0
s 694
+ 113 0
s 696
= 697 170
add0 98
law 699
refl 695
law 701
subst 698 694 98 700 702
addS 98 0
law 704
subst 693 695 291 703 705
refl 686
law 707
subst 692 686 291 706 708
subst 685 686 649 690 709
refl 458
law 711
subst 684 291 649 710 712
subst 648 650 646 683 713
subst 647 458 646 714 712
+ 244 5
spec 499 5 500
= 542 42
refl 577
law 719
subst 718 134 244 508 720
subst 642 716 646 717 721
subst 642 646 458 715 722
mp 641 645 723
mp 547 640 724
mp 468 541 725
mp 423 462 726
= 379 113
imp 728 80
all 729
imp 730 80
= 432 300
imp 732 80
all 733
imp 734 80
imp 107 735
imp 731 736
s 443
+ 738 1
= 739 377
imp 740 80
all 741
imp 742 80
* 738 17
+ 744 1
* 377 5
= 745 746
imp 747 80
all 748
imp 749 80
imp 94 750
imp 743 751
all 752
s 616
+ 754 1
= 755 98
imp 756 80
all 757
imp 758 80
* 754 17
+ 760 1
= 761 134
imp 762 80
all 763
imp 764 80
imp 94 765
imp 759 766
all 767
all 768
spec 143 291 235
spec 769 17 770
spec 753 5 771
spec 737 1 772
mp 209 773 235
mp 94 774 235
mp 419 727 775
intro 776
intro 777
intro 778
gen 779
gen 780
gen 781
gen 782
mp 227 413 783
intro 784
imp 181 80
spec 198 1 235
spec 197 5 787
mp 786 788 235
mp 163 235 789
intro 790
dne 791
intro 792
gen 793
gen 794
mp 203 785 795
intro 796
= 1 5
imp 798 80
spec 187 1 235
spec 186 5 800
imp 107 80
imp 802 231
spec 183 5 235
spec 803 1 804
mp 177 805 235
mp 181 801 806
imp 232 107
spec 96 5 235
spec 808 1 809
refl 1
law 811
subst 798 1 5 235 812
mp 90 810 813
mp 94 235 814
intro 815
mp 799 807 816
intro 817
gen 818
gen 819
mp 199 797 820
intro 821
= 146 17
imp 823 80
all 824
imp 825 80
spec 158 5 235
imp 94 343
imp 369 828
= 205 17
imp 830 80
all 831
imp 832 80
= 205 5
imp 834 80
all 835
imp 836 80
imp 94 837
imp 833 838
all 839
spec 111 6 235
spec 840 1 841
spec 829 5 842
imp 232 80
imp 844 343
imp 107 845
spec 187 5 235
spec 846 1 847
mp 94 848 235
mp 164 849 235
mp 163 843 850
mp 181 851 235
mp 826 827 852
intro 853
dne 854
intro 855
intro 856
gen 857
gen 858
mp 192 822 859
intro 860
spec 175 1 235
mp 169 862 235
spec 207 1 235
+ 204 5
= 865 1
= 1 98
= 1 119
refl 121
law 869
subst 868 121 17 235 870
refl 17
law 872
subst 867 17 121 871 873
= 865 114
= 1 17
refl 5
law 877
subst 876 5 170 235 878
+ 1 98
+ 51 880
+ 98 170
+ 113 6
= 1 883
= 883 1
+ 98 210
+ 113 675
= 887 1
+ 51 99
+ 113 5
+ 51 890
= 891 210
spec 688 1 689
refl 889
law 894
subst 892 99 880 893 895
+ 113 210
+ 51 114
= 897 898
+ 377 8
+ 377 1
+ 5 901
= 900 902
all 903
spec 34 98 235
spec 904 51 905
spec 899 1 906
subst 888 889 881 896 907
= 883 114
= 6 1
spec 15 1 235
spec 14 51 911
+ 5 51
= 1 913
= 913 1
+ 1 0
s 916
+ 5 0
s 918
= 919 170
add0 1
law 921
refl 917
law 923
subst 920 916 1 922 924
addS 1 0
law 926
subst 915 917 170 925 927
refl 502
law 929
subst 914 502 170 928 930
subst 910 502 210 912 931
refl 882
law 933
subst 909 170 210 932 934
subst 885 886 881 908 935
subst 884 882 881 936 934
+ 649 1
+ 651 5
= 939 1
+ 651 1
= 941 898
+ 675 1
+ 51 8
= 943 944
all 945
spec 23 51 235
spec 946 98 947
spec 942 1 948
subst 940 889 881 896 949
= 865 13
refl 292
law 952
subst 951 291 649 710 953
subst 866 938 881 950 954
subst 866 881 882 937 955
subst 875 170 5 879 956
subst 866 121 17 874 957
mp 366 864 958
intro 959
mp 209 235 960
intro 961
gen 962
mp 173 863 963
intro 964
dne 965
mp 369 235 966
intro 967
= 98 1
= 98 99
subst 798 1 0 235 812
= 1 694
+ 17 0
add0 17
law 974
refl 973
law 976
subst 972 973 17 975 977
subst 970 0 1 971 978
subst 969 25 5 235 979
mp 37 235 980
intro 981
dne 982
mp 369 235 983
intro 984
mp 169 968 985
intro 986
dne 987
mp 369 235 988
intro 989
gen 990
mp 93 235 991
intro 992
dne 993
intro 994
intro 995
gen 996
gen 997
mp 188 861 998
intro 999
= 8 145
imp 1001 80
all 1002
imp 1003 80
imp 200 1004
all 1005
imp 183 1006
all 1007
imp 88 80
= 8 0
imp 1010 80
all 1011
imp 1012 80
imp 1009 1013
all 1014
ind 183
spec 88 1 235
mp 88 235 1017
intro 1018
dne 1019
intro 1020
gen 1021
mp 1015 1016 1022
= 25 291
imp 1024 80
all 1025
imp 1026 80
= 8 204
imp 1028 80
all 1029
imp 1030 80
spec 152 1 235
spec 151 17 1032
imp 283 80
= 8 113
imp 1035 80
all 1036
imp 1037 80
imp 1034 1038
spec 1039 1 235
= 205 6
imp 1041 80
all 1042
imp 1043 80
imp 283 1044
spec 152 17 235
spec 1045 1 1046
mp 107 1047 235
subst 837 170 5 879 1048
mp 369 235 1049
intro 1050
mp 802 1040 1051
mp 231 1033 1052
subst 1031 170 5 879 1053
mp 1027 235 1054
intro 1055
gen 1056
mp 173 863 1057
intro 1058
dne 1059
mp 1004 235 1060
intro 1061
= 8 291
imp 1063 80
all 1064
imp 1065 80
spec 88 6 235
subst 1066 0 1 971 1067
mp 1004 235 1068
intro 1069
mp 169 1062 1070
intro 1071
dne 1072
intro 1073
gen 1074
intro 1075
gen 1076
mp 1008 1023 1077
mp 184 1000 1078
intro 1079
= 170 0
imp 1081 80
= 6 170
imp 1083 80
all 1084
imp 1085 80
imp 1082 1086
imp 175 1087
all 1088
= 0 0
imp 1090 80
= 0 170
imp 1092 80
all 1093
imp 1094 80
imp 1091 1095
ind 175
refl 0
law 1098
mp 1090 235 1099
intro 1100
dne 1101
intro 1102
mp 1096 1097 1103
= 170 170
spec 1084 1 235
refl 170
law 1107
mp 1105 1106 1108
intro 1109
intro 1110
intro 1111
gen 1112
mp 1089 1104 1113
mp 176 1080 1114
intro 1115
mp 163 843 235
spec 96 1 235
spec 95 5 1118
subst 876 5 1 235 878
mp 798 1119 1120
mp 181 1117 1121
mp 826 827 1122
intro 1123
intro 1124
gen 1125
gen 1126
mp 167 1116 1127
intro 1128
nz 1
law 1130
+ 5 170
= 1132 918
+ 1 6
= 1134 916
= 6 0
imp 1135 1136
+ 1 145
= 1138 13
= 145 5
imp 1139 1140
all 1141
spec 46 170 235
spec 1142 0 1143
spec 1137 5 1144
+ 17 6
= 1146 1
+ 145 5
= 1148 1
= 1 973
add0 5
law 1151
refl 918
law 1153
subst 1150 918 5 1152 1154
subst 1149 5 918 1155 235
+ 51 13
= 1 1148
+ 51 17
+ 1159 5
= 1160 1
+ 51 18
= 1162 210
= 25 42
spec 15 5 235
spec 1164 1 1165
refl 944
law 1167
subst 1163 8 13 1166 1168
+ 1159 1
+ 51 25
= 1170 1171
spec 946 5 947
spec 1172 1 1173
subst 1161 944 1157 1169 1174
= 1148 13
= 145 1
spec 1164 51 1165
+ 17 51
= 1 1179
= 1179 1
s 973
= 1182 170
refl 919
law 1184
subst 1183 918 5 1152 1185
addS 5 0
law 1187
subst 1181 919 6 1186 1188
refl 913
law 1190
subst 1180 913 6 1189 1191
subst 1177 913 675 1178 1192
refl 7
law 1194
subst 1176 6 675 1193 1195
subst 1149 943 1157 1175 1196
subst 1158 7 1157 1197 1195
+ 5 210
+ 17 675
= 1200 1
+ 17 210
= 1202 1171
+ 98 8
+ 5 99
= 1204 1205
all 1206
spec 34 5 235
spec 1207 51 1208
spec 1203 1 1209
subst 1201 944 1157 1169 1210
= 1146 25
refl 1132
law 1213
subst 1212 170 210 932 1214
subst 1147 1199 1157 1211 1215
subst 1147 1157 7 1198 1216
subst 1147 7 918 1156 1217
mp 1133 1145 1218
mp 1081 1131 1219
mp 80 235 1220
intro 1221
gen 1222
mp 156 235 1223
intro 1224
dne 1225
intro 1226
gen 1227
mp 159 1129 1228
intro 1229
= 292 145
imp 1231 80
all 1232
imp 1233 80
spec 1232 1 235
+ 291 5
= 1236 170
= 1 121
refl 25
law 1239
subst 1238 25 5 235 1240
subst 876 5 25 1241 878
= 1236 1
+ 51 42
s 25
s 121
= 1 1246
= 1246 1
+ 42 51
+ 5 98
+ 1250 51
= 1251 1
+ 1 1159
= 1199 944
spec 34 1 235
spec 33 51 1255
spec 1254 17 1256
+ 1 1179
+ 5 686
= 1259 8
= 99 880
spec 15 17 235
spec 1261 51 1262
refl 1258
law 1264
subst 1260 1179 1159 1263 1265
+ 1250 1
= 1267 1205
spec 23 1 235
spec 22 17 1269
spec 1268 51 1270
subst 1252 1258 1253 1266 1271
subst 1252 1253 1244 1257 1272
s 42
= 1 1251
+ 42 0
s 1276
+ 1250 0
s 1278
= 1279 170
add0 42
law 1281
refl 1277
law 1283
subst 1280 1276 42 1282 1284
addS 42 0
law 1286
subst 1252 1277 1274 1285 1287
refl 1249
law 1289
subst 1275 1249 1274 1288 1290
= 1246 170
spec 1261 1 1262
refl 1245
law 1294
subst 1292 25 42 1293 1295
subst 1248 1274 1249 1291 1296
subst 1248 1249 1244 1273 1297
subst 1247 1245 1244 1298 1295
+ 649 5
= 1300 1
+ 51 121
= 1302 210
refl 1171
law 1304
subst 1303 25 42 1293 1305
= 938 889
spec 946 17 947
spec 1307 1 1308
subst 1301 1171 1244 1306 1309
= 1236 13
= 291 1
= 1 686
= 686 1
= 695 170
refl 1182
law 1316
subst 1315 973 17 975 1317
addS 17 0
law 1319
subst 1314 1182 145 1318 1320
refl 1179
law 1322
subst 1313 1179 145 1321 1323
subst 1312 1179 1159 1263 1324
refl 146
law 1326
subst 1311 145 1159 1325 1327
subst 1243 1170 1244 1310 1328
subst 1243 1244 1245 1299 1329
subst 1237 25 5 1242 1330
mp 147 1235 1331
intro 1332
mp 1234 235 1333
intro 1334
gen 1335
mp 93 235 1336
intro 1337
dne 1338
intro 1339
gen 1340
gen 1341
mp 153 1230 1342
intro 1343
= 585 132
imp 1345 80
all 1346
imp 1347 80
= 601 424
imp 1349 80
all 1350
imp 1351 80
+ 244 504
+ 424 1353
= 1354 132
spec 1350 1353 235
+ 252 61
+ 444 1357
= 1358 322
+ 377 5
= 1 377
+ 443 17
= 1 1362
refl 1360
law 1364
subst 1363 1360 113 235 1365
refl 113
law 1367
subst 1361 113 1360 1366 1368
* 1362 5
+ 252 1370
+ 444 1371
* 1362 1
= 1372 1373
= 1 890
refl 99
law 1376
subst 1375 99 17 235 1377
subst 867 17 99 1378 873
= 1372 1
* 1 377
* 98 377
+ 244 1382
+ 1381 1383
+ 61 1384
* 1360 99
* 1362 890
= 1 1387
= 1387 1
+ 5 377
* 1390 880
+ 17 443
+ 5 113
* 1392 1393
= 1394 1
+ 61 244
+ 1381 1382
+ 1396 1397
+ 242 252
* 5 443
* 113 443
+ 1400 1401
+ 1399 1402
= 1403 1
+ 244 1397
+ 61 1405
+ 252 1402
+ 242 1407
+ 242 1
= 1408 1409
+ 1400 1
+ 252 1411
+ 1400 497
= 1412 1413
+ 1382 8
+ 1382 1
+ 5 1416
= 1415 1417
all 1418
spec 34 244 235
spec 1419 1381 1420
spec 1414 1382 1421
refl 1406
law 1423
subst 1410 1405 1384 1422 1424
+ 1399 1
+ 242 497
= 1426 1427
+ 247 5
+ 1429 1
+ 247 8
= 1430 1431
all 1432
spec 23 61 235
spec 1433 244 1434
spec 1428 1397 1435
subst 1404 1406 1385 1425 1436
* 5 880
* 377 880
+ 1438 1439
* 17 1393
* 443 1393
+ 1441 1442
= 1443 1
+ 1396 1439
+ 1399 1442
= 1446 1426
= 1442 1
* 377 1
+ 1449 424
* 443 5
+ 1451 444
= 1452 1
+ 1381 424
+ 1400 444
= 1455 1411
* 443 1
* 1 443
= 1457 1458
spec 63 377 235
spec 1459 98 1460
refl 1454
law 1462
subst 1456 424 1382 1461 1463
+ 1 444
= 1452 1465
spec 1459 1 1460
refl 1450
law 1468
subst 1466 1449 1381 1467 1469
subst 1453 1454 1397 1464 1470
* 443 8
+ 1451 1457
= 1472 1473
* 616 8
* 616 5
* 616 1
+ 1476 1477
= 1475 1478
all 1479
spec 71 377 235
spec 1480 1 1481
spec 1474 98 1482
subst 1448 1450 1397 1471 1483
refl 1445
law 1485
subst 1447 1439 1397 1484 1486
+ 1 1442
= 1443 1488
= 1441 1
+ 56 244
+ 66 252
= 1492 498
= 67 241
spec 63 5 235
spec 1494 1 1495
refl 1491
law 1497
subst 1493 56 61 1496 1498
* 98 8
+ 134 321
= 1500 1501
all 1502
spec 71 5 235
spec 1503 1 1504
spec 69 98 1505
subst 1490 1491 1396 1499 1506
refl 1440
law 1508
subst 1489 1438 1396 1507 1509
subst 1444 1445 1398 1487 1510
* 1392 1
+ 67 1457
= 1512 1513
* 121 1
+ 321 56
= 1515 1516
all 1517
spec 77 5 235
spec 1518 377 1519
spec 1514 880 1520
subst 1395 1440 1398 1511 1521
subst 1395 1398 1385 1437 1522
* 1390 99
* 1392 890
= 1525 1512
refl 1524
law 1527
subst 1526 99 880 893 1528
* 1 890
= 1387 1530
+ 443 1
+ 1 443
= 1532 1533
spec 15 377 235
spec 1534 5 1535
refl 1386
law 1537
subst 1531 1360 1390 1536 1538
subst 1389 1524 1391 1529 1539
subst 1389 1391 1385 1523 1540
subst 1388 1386 1385 1541 1538
+ 1381 244
+ 61 1543
+ 1382 1544
+ 1400 252
+ 242 1546
+ 1401 1547
= 1548 1
+ 1382 1543
+ 61 1550
+ 1401 1546
+ 242 1552
= 1553 1409
= 1552 1
+ 1382 244
+ 1381 1556
+ 1401 252
+ 1400 1558
= 1559 1411
+ 1401 1
+ 1 1401
= 1561 1562
spec 15 1382 235
spec 1563 244 1564
refl 1557
law 1566
subst 1560 1556 1383 1565 1567
+ 1401 1411
+ 1400 1561
= 1569 1570
* 377 616
+ 1572 8
+ 1572 1
+ 5 1574
= 1573 1575
all 1576
spec 34 1382 235
spec 1577 1381 1578
spec 1571 244 1579
subst 1555 1557 1384 1568 1580
refl 1551
law 1582
subst 1554 1550 1384 1581 1583
+ 1401 1409
+ 242 1561
= 1585 1586
spec 1577 61 1578
spec 1587 1543 1588
subst 1549 1551 1385 1584 1589
* 1360 1
+ 244 1591
+ 1382 1592
+ 1401 1371
= 1594 1561
= 1371 1
+ 61 1381
+ 244 1597
+ 242 1400
+ 252 1599
= 1600 1
+ 244 1381
+ 61 1602
+ 252 1400
+ 242 1604
= 1605 1409
spec 499 1381 500
refl 1603
law 1608
subst 1606 1602 1543 1607 1609
+ 252 1409
= 1611 1427
spec 1419 61 1420
spec 1612 1381 1613
subst 1601 1603 1544 1610 1614
= 1371 497
= 1370 1
* 1390 1
* 1392 5
= 1619 1
+ 56 1449
+ 66 1451
= 1622 1
+ 61 1449
+ 242 1451
= 1625 1409
refl 1624
law 1627
subst 1626 1449 1381 1467 1628
+ 1 1451
= 1622 1630
refl 1621
law 1632
subst 1631 56 61 1496 1633
subst 1623 1624 1597 1629 1634
spec 1514 1 1520
subst 1620 1621 1597 1635 1636
= 1370 61
refl 1591
law 1639
subst 1638 1360 1390 1536 1640
subst 1617 1618 1597 1637 1641
refl 1592
law 1643
subst 1616 1591 1597 1642 1644
subst 1596 1598 1544 1615 1645
refl 1593
law 1647
subst 1595 1592 1544 1646 1648
+ 1 1371
= 1372 1650
+ 424 1592
refl 1652
law 1653
subst 1651 424 1382 1461 1654
subst 1380 1593 1545 1649 1655
subst 1380 1545 1385 1590 1656
subst 1380 1385 1386 1542 1657
subst 1374 99 17 1379 1658
subst 1359 1360 113 1369 1659
mp 1355 1356 1660
intro 1661
mp 1352 235 1662
intro 1663
gen 1664
mp 102 235 1665
intro 1666
dne 1667
mp 1348 235 1668
intro 1669
gen 1670
mp 117 235 1671
intro 1672
dne 1673
intro 1674
intro 1675
gen 1676
gen 1677
gen 1678
gen 1679
mp 144 1344 1680
intro 1681
+ 377 98
+ 1683 1
= 1684 119
imp 1685 80
all 1686
imp 1687 80
+ 443 113
+ 1689 1
= 1690 1683
imp 1691 80
all 1692
imp 1693 80
+ 1683 8
= 1695 119
spec 1692 8 235
+ 1689 18
= 1698 880
+ 1362 1
= 1698 1700
= 1698 1
+ 98 377
+ 5 1703
+ 1 1704
+ 1360 99
+ 1362 890
= 1 1707
= 1707 1
+ 1390 880
+ 1392 1393
= 1711 1
+ 1 1703
+ 5 1713
spec 1207 1 1208
spec 32 1703 1715
+ 377 880
+ 5 1717
+ 443 1393
+ 17 1719
= 1720 25
= 1719 1
+ 1 1683
+ 5 1689
= 1724 8
spec 1534 98 1535
refl 1723
law 1727
subst 1725 1683 1703 1726 1728
+ 443 8
+ 5 1532
= 1730 1731
+ 616 8
+ 616 1
+ 5 1734
= 1733 1735
all 1736
spec 34 377 235
spec 1737 1 1738
spec 1732 98 1739
subst 1722 1723 1713 1729 1740
refl 1718
law 1742
subst 1721 1717 1713 1741 1743
+ 1392 1
+ 17 1532
= 1745 1746
+ 121 1
= 1748 1204
all 1749
spec 23 5 235
spec 1750 377 1751
spec 1747 880 1752
subst 1712 1718 1714 1744 1753
subst 1712 1714 1705 1716 1754
+ 1390 99
+ 1392 890
= 1757 1745
refl 1756
law 1759
subst 1758 99 880 893 1760
+ 1 890
= 1707 1762
refl 1706
law 1764
subst 1763 1360 1390 1536 1765
subst 1709 1756 1710 1761 1766
subst 1709 1710 1705 1755 1767
subst 1708 1706 1705 1768 1765
+ 1703 13
+ 113 443
+ 5 17
+ 1771 1772
= 1773 1
+ 1 1390
+ 98 1775
+ 5 1392
+ 113 1777
= 1778 1
+ 98 1390
+ 1 1780
+ 113 1392
+ 5 1782
= 1783 8
+ 113 25
+ 17 114
= 1785 1786
spec 904 5 905
spec 1787 377 1788
refl 1781
law 1790
subst 1784 1780 1704 1789 1791
+ 113 8
+ 5 114
= 1793 1794
spec 904 1 905
spec 1795 1390 1796
subst 1779 1781 1705 1792 1797
+ 377 13
+ 98 1799
+ 443 1772
+ 113 1801
= 1802 114
= 1801 1
+ 1 1360
+ 5 1362
= 1806 8
refl 1805
law 1808
subst 1807 1360 1390 1536 1809
spec 1732 5 1739
subst 1804 1805 1775 1810 1811
refl 1800
law 1813
subst 1803 1799 1775 1812 1814
+ 1771 1
+ 113 1532
= 1816 1817
+ 1360 1
= 1819 900
all 1820
spec 23 98 235
spec 1821 377 1822
spec 1818 13 1823
subst 1774 1800 1776 1815 1824
subst 1774 1776 1705 1798 1825
+ 1703 8
+ 1771 18
= 1828 1816
refl 1827
law 1830
subst 1829 8 13 1166 1831
+ 1 18
= 1698 1833
refl 1695
law 1835
subst 1834 1683 1703 1726 1836
subst 1702 1827 1770 1832 1837
subst 1702 1770 1705 1826 1838
subst 1702 1705 1706 1769 1839
subst 1701 99 17 1379 1840
subst 1699 1360 113 1369 1841
mp 1696 1697 1842
intro 1843
mp 1694 235 1844
intro 1845
gen 1846
mp 102 235 1847
intro 1848
dne 1849
mp 1688 235 1850
intro 1851
gen 1852
mp 117 235 1853
intro 1854
dne 1855
intro 1856
intro 1857
gen 1858
gen 1859
gen 1860
gen 1861
mp 131 1682 1862
intro 1863
= 114 17
imp 1865 80
all 1866
imp 1867 80
= 901 98
imp 1869 80
all 1870
imp 1871 80
= 1793 17
spec 1870 8 235
+ 377 18
= 1875 1
= 1875 13
= 1 113
+ 377 17
= 1 1879
refl 890
law 1881
subst 1880 890 98 235 1882
refl 98
law 1884
subst 1878 98 890 1883 1885
+ 1 1393
+ 890 1
+ 1879 5
= 1 1889
= 1889 1
+ 1393 1
+ 17 377
+ 1893 5
= 1894 1
+ 5 687
spec 32 113 1715
+ 17 1360
= 1898 25
+ 1 377
= 901 1900
spec 15 113 235
spec 1901 1 1902
refl 1794
law 1904
subst 1899 114 687 1903 1905
+ 1893 1
+ 17 901
= 1907 1908
spec 1750 113 1751
spec 1909 1 1910
subst 1895 1794 1896 1906 1911
subst 1895 1896 1887 1897 1912
= 1889 13
spec 1901 5 1902
refl 1888
law 1916
subst 1914 890 1393 1915 1917
subst 1891 1892 1887 1913 1918
subst 1890 1888 1887 1919 1917
+ 113 13
+ 377 1772
= 1922 1
+ 5 1879
= 1924 8
refl 1762
law 1926
subst 1925 890 1393 1915 1927
all 1732
spec 34 113 235
spec 1929 1 1930
spec 903 5 1931
subst 1923 1762 1887 1928 1932
= 1875 901
refl 1793
law 1935
subst 1934 8 13 1166 1936
subst 1876 1921 1887 1933 1937
subst 1876 1887 1888 1920 1938
subst 1877 890 98 1886 1939
subst 1876 99 17 1379 1940
mp 1873 1874 1941
intro 1942
mp 1872 235 1943
intro 1944
gen 1945
mp 102 235 1946
intro 1947
dne 1948
mp 1868 235 1949
intro 1950
gen 1951
mp 102 235 1952
intro 1953
dne 1954
intro 1955
intro 1956
gen 1957
gen 1958
gen 1959
mp 112 1864 1960
intro 1961
= 918 1
spec 92 0 235
= 973 1
subst 1965 5 1 235 1152
mp 1963 1964 1966
intro 1967
intro 1968
gen 1969
gen 1970
mp 97 1962 1971
intro 1972
spec 86 1 235
spec 3 1 235
mp 3 1974 1975
intro 1976
gen 1977
mp 89 1973 1978
intro 1979
= 916 1
spec 81 0 235
mp 1981 1982 922
intro 1983
gen 1984
mp 84 1980 1985
intro 1986
+ 98 17
* 1988 5
= 1989 1
* 1 18
* 5 1988
= 1992 1
+ 241 61
+ 244 242
= 1995 1
+ 67 61
+ 134 242
+ 134 1
= 1998 1999
spec 63 1 235
spec 62 5 2001
refl 1997
law 2003
subst 2000 61 56 2002 2004
+ 1 242
= 1995 2006
spec 62 17 2001
refl 1994
law 2009
subst 2007 241 67 2008 2010
subst 1996 1997 74 2005 2011
* 5 99
+ 244 56
= 2013 2014
spec 71 1 235
spec 70 17 2016
spec 2015 5 2017
subst 1993 1994 74 2012 2018
* 1988 1
* 1 1988
= 2020 2021
spec 63 18 235
spec 2022 1 2023
subst 1990 1991 74 2019 2024
gen 2025
gen 2026
gen 2027
mp 78 1987 2028
intro 2029
* 17 1132
* 17 170
+ 66 2032
= 2031 2033
imp 69 2034
all 2035
* 5 916
* 5 0
+ 56 2038
= 2037 2039
ind 69
* 17 918
= 2042 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2046 2047
* 17 0
= 1 2049
mul0 5
law 2051
refl 2038
law 2053
subst 2050 2038 0 2052 2054
refl 2045
law 2056
subst 2048 0 2038 2055 2057
= 1 2046
add0 56
law 2060
subst 2059 2045 56 2061 2057
subst 2044 2045 2039 2058 2062
= 2042 67
refl 2037
law 2065
subst 2064 916 1 922 2066
subst 2043 56 2039 2063 2067
mp 2040 2041 2068
* 98 1146
= 2070 1
* 17 9
s 18
* 98 2073
= 2074 1
+ 65 17
* 98 18
+ 2077 98
= 2078 1
+ 68 17
+ 297 134
+ 2081 98
= 2082 1
+ 67 17
+ 66 2084
+ 134 98
+ 297 2086
+ 297 1
= 2087 2088
* 98 6
= 1 2090
mulS 17 1
law 2092
refl 2032
law 2094
subst 2091 2032 2084 2093 2095
refl 2085
law 2097
subst 2089 2084 2032 2096 2098
+ 2081 1
+ 297 1999
= 2100 2101
* 113 98
+ 2103 5
+ 2104 1
+ 2103 8
= 2105 2106
all 2107
spec 23 66 235
spec 2108 67 2109
spec 2102 17 2110
subst 2083 2085 2033 2099 2111
= 2078 880
refl 2076
law 2114
subst 2113 65 68 235 2115
subst 2079 2080 2033 2112 2116
mulS 17 8
law 2118
subst 2075 2076 2033 2117 2119
= 2070 321
addS 5 1
law 2122
refl 2031
law 2124
subst 2121 1132 9 2123 2125
subst 2071 2072 2033 2120 2126
intro 2127
gen 2128
mp 2036 2069 2129
gen 2130
gen 2131
mp 72 2030 2132
intro 2133
* 5 170
* 170 5
= 2135 2136
imp 62 2137
all 2138
* 1 0
= 2140 48
ind 62
= 2038 1
* 0 5
= 1 2144
spec 49 1 235
refl 48
law 2147
subst 2145 48 0 2146 2148
mul0 1
law 2150
subst 2143 0 48 2149 2151
mp 2141 2142 2152
* 17 6
= 2154 1
+ 56 5
+ 66 17
= 2157 1
+ 61 5
* 6 17
= 1 2160
spec 59 1 235
spec 58 5 2162
refl 2136
law 2164
subst 2161 2136 2159 2163 2165
= 2157 42
refl 2156
law 2168
subst 2167 56 61 235 2169
subst 2158 2159 2136 2166 2170
mulS 5 1
law 2172
subst 2155 2156 2136 2171 2173
intro 2174
gen 2175
mp 2139 2153 2176
gen 2177
mp 64 2134 2178
intro 2179
* 6 170
+ 2135 170
= 2181 2182
imp 58 2183
all 2184
* 170 0
+ 2140 0
= 2186 2187
ind 58
* 6 0
= 2190 1
= 0 1
+ 2038 0
= 1 2193
add0 2140
law 2195
refl 2187
law 2197
subst 2194 2187 2140 2196 2198
= 1 2038
refl 2140
law 2201
subst 2200 2140 0 2151 2202
subst 2192 2140 2187 2199 2203
mul0 170
law 2205
subst 2191 0 2187 2204 2206
mp 2188 2189 2207
* 145 6
= 2209 1
+ 55 6
* 145 5
+ 2212 145
= 2213 1
+ 57 6
+ 66 5
+ 2216 145
= 2217 1
+ 57 5
s 2219
+ 2216 17
s 2221
= 2222 1
+ 2156 1
s 2224
+ 2157 5
s 2226
= 2227 1
+ 2156 170
+ 2157 6
= 2230 1134
= 1 2154
refl 2135
law 2233
subst 2232 2135 2156 2173 2234
refl 2229
law 2236
subst 2231 2156 2135 2235 2237
= 1 2230
addS 2156 1
law 2240
subst 2239 2229 2225 2241 2237
subst 2228 2229 2182 2238 2242
= 2222 170
+ 2216 1
+ 2047 5
= 2245 2246
+ 297 5
+ 2248 1
+ 2088 5
= 2249 2250
all 2251
spec 29 56 235
spec 2252 1 2253
spec 2247 5 2254
refl 2220
law 2256
subst 2244 2219 2224 2255 2257
subst 2223 2225 2182 2243 2258
addS 57 5
law 2260
subst 2218 2220 2182 2259 2261
= 2213 1138
refl 2211
law 2264
subst 2263 55 57 235 2265
subst 2214 2215 2182 2262 2266
mulS 6 1
law 2268
subst 2210 2211 2182 2267 2269
intro 2270
gen 2271
mp 2185 2208 2272
gen 2273
mp 60 2180 2274
intro 2275
* 51 170
= 2277 170
imp 53 2278
all 2279
* 51 0
= 2281 0
ind 53
mul0 51
law 2284
mp 2282 2283 2285
* 51 6
= 2287 1
+ 52 51
+ 654 51
= 2290 1
+ 52 0
s 2292
+ 654 0
s 2294
= 2295 1
s 52
s 654
= 2298 170
refl 2297
law 2300
subst 2299 52 1 235 2301
= 2295 170
add0 52
law 2304
refl 2293
law 2306
subst 2303 2292 52 2305 2307
subst 2296 2297 170 2302 2308
addS 52 0
law 2310
subst 2291 2293 170 2309 2311
mulS 51 1
law 2313
subst 2288 2289 170 2312 2314
intro 2315
gen 2316
mp 2280 2286 2317
mp 54 2276 2318
intro 2319
* 0 170
= 2321 0
imp 49 2322
all 2323
* 0 0
= 2325 0
ind 49
mul0 0
law 2328
mp 2326 2327 2329
* 0 6
= 2331 1
+ 48 0
+ 2144 0
= 2334 1
add0 48
law 2336
subst 2335 48 0 235 2337
mulS 0 1
law 2339
subst 2332 2333 0 2338 2340
intro 2341
gen 2342
mp 2324 2330 2343
mp 50 2320 2344
intro 2345
= 99 25
= 98 17
imp 2347 2348
= 114 8
= 113 5
imp 2350 2351
all 2352
spec 40 17 235
spec 2353 5 2354
spec 2349 1 2355
= 121 1
= 1250 1
spec 14 5 911
subst 2358 13 8 2359 235
subst 2357 42 8 2360 1293
mp 36 2356 2361
intro 2362
gen 2363
gen 2364
gen 2365
mp 47 2346 2366
intro 2367
+ 17 170
= 2369 1132
imp 2370 37
imp 38 2371
all 2372
= 918 916
imp 2374 90
ind 38
subst 1965 916 1 922 235
subst 232 918 1 2377 1155
intro 2378
mp 2375 2376 2379
= 1245 9
inj 25 8
law 2382
+ 98 6
= 2384 1
subst 2385 1132 9 2123 235
= 1 2384
addS 17 1
law 2388
refl 2369
law 2390
subst 2387 2369 1245 2389 2391
subst 1248 2369 9 2386 2392
mp 2381 2383 2393
mp 36 235 2394
intro 2395
intro 2396
gen 2397
mp 2373 2380 2398
gen 2399
gen 2400
mp 41 2368 2401
intro 2402
+ 98 18
= 2404 1
+ 1988 5
= 2406 1
+ 1772 1
+ 17 98
+ 2409 1
+ 17 99
= 2410 2411
spec 1750 17 1751
spec 2412 1 2413
= 2406 13
spec 1261 5 1262
refl 19
law 2417
subst 2415 18 1772 2416 2418
subst 2407 2408 31 2414 2419
= 1 2406
+ 1988 1
+ 98 25
= 2422 2423
= 1888 1793
all 2425
spec 23 17 235
spec 2426 5 2427
spec 2424 1 2428
subst 2421 19 20 2429 2418
subst 2405 19 31 2420 2430
gen 2431
gen 2432
gen 2433
mp 35 2403 2434
intro 2435
+ 17 13
+ 121 17
= 1 2438
spec 2426 1 2427
spec 1749 5 2440
refl 26
law 2442
subst 2439 26 2437 2441 2443
= 2404 99
refl 20
law 2446
subst 2445 8 13 1166 2447
subst 2405 2437 26 2444 2448
subst 2407 20 26 2449 2429
gen 2450
gen 2451
gen 2452
mp 30 2436 2453
intro 2454
+ 18 170
+ 17 1132
= 2456 2457
imp 21 2458
all 2459
+ 8 0
+ 5 916
= 2461 2462
ind 21
+ 18 0
= 2465 1
= 18 25
= 1 918
refl 916
law 2469
subst 2468 916 1 922 2470
refl 8
law 2472
subst 2467 1 916 2471 2473
add0 8
law 2475
subst 2466 8 2462 2474 2476
mp 2463 2464 2477
+ 1988 6
= 2479 1
s 19
s 2406
= 2482 1
s 20
s 2404
= 2485 1
+ 17 9
+ 98 2073
= 2488 99
= 1 1146
subst 2490 1132 9 2123 1214
refl 2487
law 2492
subst 2489 9 1132 2491 2493
= 1 2488
addS 17 8
law 2496
subst 2495 2487 2484 2497 2493
subst 2486 2487 2457 2494 2498
= 2482 170
refl 2481
law 2501
subst 2500 19 20 235 2502
subst 2483 2484 2457 2499 2503
addS 18 1
law 2505
subst 2480 2481 2457 2504 2506
intro 2507
gen 2508
mp 2460 2478 2509
gen 2510
gen 2511
mp 24 2455 2512
intro 2513
+ 170 5
= 1132 2515
imp 14 2516
all 2517
= 916 2
ind 14
+ 0 5
= 1 2521
refl 2
law 2523
subst 2522 2 1 1975 2524
subst 1963 1 2 2525 922
mp 2519 2520 2526
= 2073 1
s 13
+ 6 17
= 1 2530
spec 11 1 235
spec 10 5 2532
refl 2515
law 2534
subst 2531 2515 2529 2533 2535
= 2073 170
refl 9
law 2538
subst 2537 8 13 235 2539
subst 2528 2529 2515 2536 2540
subst 1147 9 2515 2541 2123
intro 2542
gen 2543
mp 2518 2527 2544
gen 2545
mp 16 2514 2546
intro 2547
+ 6 170
s 1132
= 2549 2550
imp 10 2551
all 2552
+ 170 0
= 2554 917
ind 10
+ 6 0
= 2557 1
subst 1083 1 916 2471 1108
add0 170
law 2560
subst 2558 170 917 2559 2561
mp 2555 2556 2562
+ 145 6
= 2564 1
s 7
s 1148
= 2567 1
s 9
s 2073
= 2570 170
refl 2569
law 2572
subst 2571 9 1132 2491 2573
= 2567 170
refl 2566
law 2576
subst 2575 7 9 235 2577
subst 2568 2569 2550 2574 2578
addS 6 1
law 2580
subst 2565 2566 2550 2579 2581
intro 2582
gen 2583
mp 2553 2563 2584
gen 2585
mp 12 2548 2586
intro 2587
+ 0 170
= 2589 170
imp 3 2590
all 2591
+ 0 0
= 2593 0
ind 3
add0 0
law 2596
mp 2594 2595 2597
+ 0 6
= 2599 1
s 2
s 2521
= 2602 170
refl 2601
law 2604
subst 2603 2 1 235 2605
addS 0 1
law 2607
subst 2600 2601 170 2606 2608
intro 2609
gen 2610
mp 2592 2598 2611
mp 4 2588 2612"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) :=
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
