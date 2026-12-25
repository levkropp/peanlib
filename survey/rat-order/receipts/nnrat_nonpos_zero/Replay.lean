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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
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
+ 9 1
= 20 14
imp 21 5
all 22
imp 23 5
= 0 14
imp 16 5
imp 25 26
imp 27 5
imp 24 28
imp 19 29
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
s 0
* 1 43
= 44 1
all 45
* 5 1
= 47 5
bot
imp 48 49
all 50
imp 51 49
all 52
= 2 5
imp 54 49
all 55
imp 56 49
all 57
v n3
+ 59 1
= 60 17
imp 61 49
all 62
imp 63 49
= 25 5
imp 65 49
all 66
imp 67 49
= 60 5
imp 69 49
all 70
imp 71 49
imp 68 72
imp 64 73
all 74
all 75
all 76
= 7 5
imp 78 49
all 79
imp 80 49
imp 81 49
all 82
= 1 0
imp 84 49
s 1
= 5 86
imp 87 49
all 88
imp 89 49
imp 85 90
all 91
= 5 1
imp 93 49
s 17
+ 95 1
= 96 5
imp 97 49
all 98
imp 99 49
imp 94 100
imp 68 101
all 102
all 103
= 8 17
imp 105 49
all 106
imp 107 49
imp 108 93
imp 68 109
all 110
all 111
= 5 0
= 1 43
hyp
mp 113 115 115
= 47 17
imp 117 49
all 118
imp 119 49
= 47 59
imp 121 49
all 122
imp 123 49
imp 120 114
imp 124 125
spec 126 1 115
* 1 0
= 128 5
spec 118 0 115
* 5 0
= 131 1
= 1 17
refl 5
law 134
subst 133 5 0 115 135
mul0 1
law 137
subst 132 0 5 136 138
mp 129 130 139
intro 140
mp 120 127 141
spec 52 1 115
mp 52 142 143
mp 114 116 144
intro 145
intro 146
= 2 17
imp 148 49
all 149
imp 150 49
= 25 0
imp 152 49
all 153
imp 154 49
= 8 59
imp 156 49
all 157
imp 158 49
= 17 1
imp 159 160
imp 72 161
spec 111 5 115
spec 162 0 163
mp 155 164 115
spec 57 5 115
mp 151 165 166
mp 113 147 167
intro 168
intro 169
gen 170
gen 171
intro 172
= 96 17
imp 174 49
all 175
imp 176 49
spec 82 5 115
s 59
+ 179 1
= 180 17
imp 181 49
all 182
imp 183 49
= 180 5
imp 185 49
all 186
imp 187 49
imp 68 188
imp 184 189
v n4
s 191
+ 192 1
= 193 17
imp 194 49
all 195
imp 196 49
= 193 5
imp 198 49
all 199
imp 200 49
imp 68 201
imp 197 202
all 203
spec 76 6 115
spec 204 1 205
spec 190 5 206
imp 160 49
imp 208 188
imp 72 209
spec 103 5 115
spec 210 1 211
mp 68 212 115
mp 94 213 115
mp 100 207 214
mp 108 215 115
mp 177 178 216
intro 217
dne 218
intro 219
intro 220
gen 221
gen 222
mp 112 173 223
intro 224
spec 91 1 115
mp 85 226 115
= 193 59
imp 228 49
all 229
imp 230 49
spec 229 1 115
+ 192 5
= 233 1
+ 59 5
= 1 59
+ 191 17
= 1 237
refl 235
law 239
subst 238 235 17 115 240
refl 17
law 242
subst 236 17 235 241 243
+ 191 1
= 233 245
subst 133 5 86 115 135
+ 1 59
+ 43 248
+ 59 86
+ 191 6
= 1 251
= 251 1
+ 43 1
+ 59 254
+ 43 5
+ 191 256
= 257 1
+ 43 60
+ 191 5
+ 43 260
= 261 254
+ 1 191
= 245 263
spec 15 59 115
spec 264 1 265
refl 259
law 267
subst 262 60 248 266 268
+ 191 254
+ 43 245
= 270 271
v n5
+ 273 8
+ 273 1
+ 5 275
= 274 276
all 277
spec 29 59 115
spec 278 43 279
spec 272 1 280
subst 258 259 249 269 281
= 251 245
= 6 1
+ 1 43
spec 15 1 115
spec 14 43 286
+ 5 43
= 1 288
= 288 1
+ 1 0
s 291
+ 5 0
s 293
= 294 86
add0 1
law 296
refl 292
law 298
subst 295 291 1 297 299
addS 1 0
law 301
subst 290 292 86 300 302
refl 285
law 304
subst 289 285 86 303 305
subst 284 285 254 287 306
refl 250
law 308
subst 283 86 254 307 309
subst 253 255 249 282 310
subst 252 250 249 311 309
+ 43 59
+ 313 1
+ 43 191
+ 315 5
= 316 1
+ 315 1
= 318 271
+ 256 1
+ 43 8
= 320 321
all 322
spec 23 43 115
spec 323 59 324
spec 319 1 325
subst 317 259 249 269 326
= 233 13
= 192 1
+ 59 43
spec 264 43 265
+ 191 43
= 1 332
= 332 1
+ 59 0
s 335
+ 191 0
s 337
= 338 86
add0 59
law 340
refl 336
law 342
subst 339 335 59 341 343
addS 59 0
law 345
subst 334 336 179 344 346
refl 330
law 348
subst 333 330 179 347 349
subst 329 330 313 331 350
refl 180
law 352
subst 328 179 313 351 353
subst 234 314 249 327 354
subst 234 249 250 312 355
subst 246 86 5 247 356
subst 234 235 17 244 357
mp 181 232 358
intro 359
mp 231 115 360
intro 361
gen 362
mp 89 227 363
intro 364
dne 365
mp 184 115 366
intro 367
= 59 1
= 59 60
= 1 5
refl 1
law 372
subst 371 1 0 115 373
= 1 335
+ 17 0
add0 17
law 377
refl 376
law 379
subst 375 376 17 378 380
subst 370 0 1 374 381
subst 369 25 5 115 382
mp 32 115 383
intro 384
dne 385
mp 184 115 386
intro 387
mp 85 368 388
intro 389
dne 390
mp 184 115 391
intro 392
gen 393
mp 67 115 394
intro 395
dne 396
intro 397
intro 398
gen 399
gen 400
mp 104 225 401
intro 402
= 86 0
imp 404 49
= 6 86
imp 406 49
all 407
imp 408 49
imp 405 409
imp 91 410
all 411
= 0 0
imp 413 49
= 0 86
imp 415 49
all 416
imp 417 49
imp 414 418
ind 91
refl 0
law 421
mp 413 115 422
intro 423
dne 424
intro 425
mp 419 420 426
= 86 86
spec 407 1 115
refl 86
law 430
mp 428 429 431
intro 432
intro 433
intro 434
gen 435
mp 412 427 436
mp 92 403 437
intro 438
nz 1
law 440
+ 5 86
= 442 293
+ 1 6
= 444 291
= 6 0
imp 445 446
+ 1 95
= 448 13
= 95 5
imp 449 450
all 451
spec 41 86 115
spec 452 0 453
spec 447 5 454
+ 17 6
= 456 1
+ 95 5
= 458 1
= 1 376
add0 5
law 461
refl 293
law 463
subst 460 293 5 462 464
subst 459 5 293 465 115
+ 43 13
= 1 458
+ 43 17
+ 469 5
= 470 1
+ 43 18
= 472 254
= 25 37
spec 15 5 115
spec 474 1 475
refl 321
law 477
subst 473 8 13 476 478
+ 469 1
+ 43 25
= 480 481
spec 323 5 324
spec 482 1 483
subst 471 321 467 479 484
= 458 13
= 95 1
spec 474 43 475
+ 17 43
= 1 489
= 489 1
s 376
= 492 86
refl 294
law 494
subst 493 293 5 462 495
addS 5 0
law 497
subst 491 294 6 496 498
refl 288
law 500
subst 490 288 6 499 501
subst 487 288 256 488 502
refl 7
law 504
subst 486 6 256 503 505
subst 459 320 467 485 506
subst 468 7 467 507 505
+ 5 254
+ 17 256
= 510 1
+ 17 254
= 512 481
+ 59 8
+ 5 60
= 514 515
all 516
spec 29 5 115
spec 517 43 518
spec 513 1 519
subst 511 321 467 479 520
= 456 25
refl 442
law 523
subst 522 86 254 307 524
subst 457 509 467 521 525
subst 457 467 7 508 526
subst 457 7 293 466 527
mp 443 455 528
mp 404 441 529
mp 49 115 530
intro 531
gen 532
mp 80 115 533
intro 534
dne 535
intro 536
gen 537
mp 83 439 538
intro 539
= 245 17
imp 541 49
all 542
imp 543 49
= 275 59
imp 545 49
all 546
imp 547 49
+ 191 8
= 549 17
spec 546 8 115
+ 273 18
= 552 1
= 1 260
refl 60
law 555
subst 554 60 17 115 556
subst 236 17 60 557 243
= 552 13
= 1 191
+ 273 17
= 1 561
refl 260
law 563
subst 562 260 59 115 564
refl 59
law 566
subst 560 59 260 565 567
+ 5 191
+ 1 569
+ 260 1
+ 561 5
= 1 572
= 572 1
+ 569 1
+ 17 273
+ 576 5
= 577 1
+ 5 263
spec 517 1 518
spec 27 191 580
+ 5 245
+ 273 5
+ 17 583
= 584 25
+ 1 273
= 275 586
spec 15 191 115
spec 587 1 588
refl 582
law 590
subst 585 245 263 589 591
+ 576 1
+ 17 275
= 593 594
+ 235 1
= 596 514
all 597
spec 23 5 115
spec 598 191 599
spec 595 1 600
subst 578 582 579 592 601
subst 578 579 570 581 602
= 572 13
spec 587 5 588
refl 571
law 606
subst 604 260 569 605 607
subst 574 575 570 603 608
subst 573 571 570 609 607
+ 191 13
+ 5 17
+ 273 612
= 613 1
+ 1 260
+ 5 561
= 616 8
refl 615
law 618
subst 617 260 569 605 619
v n6
+ 621 8
+ 621 1
+ 5 623
= 622 624
all 625
spec 29 191 115
spec 626 1 627
spec 277 5 628
subst 614 615 570 620 629
= 552 275
refl 549
law 632
subst 631 8 13 476 633
subst 553 611 570 630 634
subst 553 570 571 610 635
subst 559 260 59 568 636
subst 553 60 17 558 637
mp 550 551 638
intro 639
mp 548 115 640
intro 641
gen 642
mp 63 115 643
intro 644
dne 645
mp 544 115 646
intro 647
gen 648
mp 63 115 649
intro 650
dne 651
intro 652
intro 653
gen 654
gen 655
gen 656
mp 77 540 657
intro 658
spec 55 1 115
spec 3 1 115
mp 3 660 661
intro 662
gen 663
mp 58 659 664
intro 665
spec 50 43 115
spec 45 1 115
mp 45 667 668
intro 669
gen 670
mp 53 666 671
intro 672
* 5 43
= 674 1
+ 128 1
+ 131 5
= 677 1
= 677 13
refl 676
law 680
subst 679 128 0 138 681
subst 678 2 1 661 682
mulS 1 0
law 684
subst 675 676 1 683 685
gen 686
mp 46 673 687
intro 688
= 60 25
= 59 17
imp 690 691
= 245 8
= 191 5
imp 693 694
all 695
spec 35 17 115
spec 696 5 697
spec 692 1 698
= 235 1
+ 5 59
= 701 1
spec 14 5 286
subst 702 13 8 703 115
= 60 248
spec 15 17 115
spec 705 1 706
subst 700 37 8 704 707
mp 31 699 708
intro 709
gen 710
gen 711
gen 712
mp 42 689 713
intro 714
+ 17 86
= 716 442
imp 717 32
imp 33 718
all 719
= 293 291
imp 721 93
ind 33
= 376 1
subst 724 291 1 297 115
subst 160 293 1 725 465
intro 726
mp 722 723 727
s 25
= 729 9
inj 25 8
law 731
s 235
= 733 1
+ 59 6
= 735 1
addS 5 1
law 737
subst 736 442 9 738 115
= 1 735
addS 17 1
law 741
refl 716
law 743
subst 740 716 729 742 744
subst 734 716 9 739 745
mp 730 732 746
mp 31 115 747
intro 748
intro 749
gen 750
mp 720 728 751
gen 752
gen 753
mp 36 715 754
intro 755
+ 59 18
= 757 1
+ 59 17
+ 759 5
= 760 1
+ 612 1
+ 17 59
+ 763 1
+ 17 60
= 764 765
spec 598 17 599
spec 766 1 767
= 760 13
spec 705 5 706
refl 19
law 771
subst 769 18 612 770 772
subst 761 762 26 768 773
= 1 760
+ 759 1
+ 59 25
= 776 777
= 571 549
all 779
spec 23 17 115
spec 780 5 781
spec 778 1 782
subst 775 19 20 783 772
subst 758 19 26 774 784
gen 785
gen 786
gen 787
mp 30 756 788
intro 789
+ 18 86
+ 17 442
= 791 792
imp 21 793
all 794
+ 8 0
+ 5 291
= 796 797
ind 21
+ 18 0
= 800 1
= 18 25
= 1 293
refl 291
law 804
subst 803 291 1 297 805
refl 8
law 807
subst 802 1 291 806 808
add0 8
law 810
subst 801 8 797 809 811
mp 798 799 812
+ 759 6
= 814 1
s 19
s 760
= 817 1
s 20
s 757
= 820 1
+ 17 9
s 18
+ 59 823
= 824 60
= 1 456
subst 826 442 9 738 524
refl 822
law 828
subst 825 9 442 827 829
= 1 824
addS 17 8
law 832
subst 831 822 819 833 829
subst 821 822 792 830 834
= 817 86
refl 816
law 837
subst 836 19 20 115 838
subst 818 819 792 835 839
addS 18 1
law 841
subst 815 816 792 840 842
intro 843
gen 844
mp 795 813 845
gen 846
gen 847
mp 24 790 848
intro 849
+ 86 5
= 442 851
imp 14 852
all 853
= 291 2
ind 14
= 293 1
+ 0 5
= 1 858
refl 2
law 860
subst 859 2 1 661 861
subst 857 1 2 862 297
mp 855 856 863
= 823 1
s 13
+ 6 17
= 1 867
spec 11 1 115
spec 10 5 869
refl 851
law 871
subst 868 851 866 870 872
= 823 86
refl 9
law 875
subst 874 8 13 115 876
subst 865 866 851 873 877
subst 457 9 851 878 738
intro 879
gen 880
mp 854 864 881
gen 882
mp 16 850 883
intro 884
+ 6 86
s 442
= 886 887
imp 10 888
all 889
+ 86 0
= 891 292
ind 10
+ 6 0
= 894 1
subst 406 1 291 806 431
add0 86
law 897
subst 895 86 292 896 898
mp 892 893 899
+ 95 6
= 901 1
s 7
s 458
= 904 1
s 9
s 823
= 907 86
refl 906
law 909
subst 908 9 442 827 910
= 904 86
refl 903
law 913
subst 912 7 9 115 914
subst 905 906 887 911 915
addS 6 1
law 917
subst 902 903 887 916 918
intro 919
gen 920
mp 890 900 921
gen 922
mp 12 885 923
intro 924
+ 0 86
= 926 86
imp 3 927
all 928
+ 0 0
= 930 0
ind 3
add0 0
law 933
mp 931 932 934
+ 0 6
= 936 1
s 2
s 858
= 939 86
refl 938
law 941
subst 940 2 1 115 942
addS 0 1
law 944
subst 937 938 86 943 945
intro 946
gen 947
mp 929 935 948
mp 4 925 949"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((n0 + n2) = 0) → False)) → False) → (((n0 = 0) → ((n1 = (Nat.succ 0)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, ((n0 + n2) = 0)) → ((n0 = 0) ∧ (n1 = (Nat.succ 0))))))) :=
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
