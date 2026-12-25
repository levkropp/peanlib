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
v n4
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
v n3
= 2 20
imp 21 5
all 22
imp 23 5
imp 24 17
all 25
* 3 20
= 2 27
imp 28 5
all 29
imp 30 5
imp 31 17
all 32
imp 26 33
imp 19 34
all 35
all 36
all 37"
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
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 765
imp 249 813
all 814
imp 803 249
imp 249 803
imp 817 89
imp 816 818
imp 819 89
imp 815 820
all 821
all 822
all 823
imp 372 766
all 825
imp 768 826
imp 398 827
all 828
all 829
all 830
imp 768 799
all 832
all 833
imp 372 797
hyp
spec 835 1 836
= 59 594
imp 838 89
all 839
imp 840 89
imp 841 368
imp 368 841
imp 843 89
imp 842 844
imp 507 765
imp 249 846
all 847
imp 729 765
imp 249 849
all 850
* 433 137
= 59 852
imp 853 89
all 854
imp 855 89
imp 856 372
imp 372 856
imp 858 89
imp 857 859
imp 860 89
imp 851 861
v n7
= 59 863
imp 864 89
all 865
imp 866 89
imp 867 765
imp 249 868
all 869
* 725 17
= 59 871
imp 872 89
all 873
imp 874 89
imp 875 249
imp 249 875
imp 877 89
imp 876 878
imp 879 89
imp 870 880
all 881
spec 823 122 836
spec 882 17 883
spec 862 1 884
imp 368 846
all 886
= 70 122
imp 888 89
all 889
imp 890 89
imp 826 768
imp 891 892
spec 830 1 836
spec 829 5 894
spec 893 122 895
mp 249 896 836
imp 507 797
all 898
imp 729 766
all 900
imp 901 851
spec 833 122 836
spec 902 5 903
mp 899 904 836
mp 887 897 905
mp 848 885 906
mp 842 836 836
intro 908
intro 909
mp 845 907 910
intro 911
dne 912
mp 841 913 836
mp 368 837 914
mp 249 915 836
intro 916
intro 917
gen 918
intro 919
intro 920
gen 921
gen 922
gen 923
intro 924
mp 368 837 836
mp 249 926 836
intro 927
intro 928
gen 929
intro 930
gen 931
gen 932
mp 834 925 933
intro 934
= 70 433
imp 936 89
all 937
imp 938 89
= 436 5
imp 940 89
all 941
imp 942 89
imp 943 429
imp 939 944
spec 700 1 836
spec 699 122 946
spec 945 17 947
mp 372 948 836
mp 494 949 836
mp 368 837 950
mp 249 951 836
intro 952
intro 953
gen 954
intro 955
intro 956
gen 957
gen 958
gen 959
mp 831 935 960
intro 961
imp 753 249
imp 249 753
imp 964 89
imp 963 965
* 122 137
= 59 967
imp 968 89
all 969
imp 970 89
imp 971 368
imp 368 971
imp 973 89
imp 972 974
imp 975 89
imp 848 976
= 59 156
imp 978 89
all 979
imp 980 89
imp 981 372
imp 372 981
imp 983 89
imp 982 984
imp 985 89
imp 799 986
all 987
spec 811 5 836
spec 988 17 989
spec 977 1 990
mp 815 991 836
mp 963 836 836
intro 993
intro 994
mp 966 992 995
intro 996
dne 997
* 5 17
* 1 122
= 316 1000
spec 66 17 836
spec 1001 5 1002
subst 429 69 999 1003 836
mp 753 998 1004
intro 1005
mp 816 836 1006
= 1 536
refl 69
law 1009
subst 1008 69 999 1003 1010
= 70 158
imp 1012 89
all 1013
imp 1014 89
imp 891 1015
spec 795 1 836
spec 794 5 1017
spec 1016 17 1018
mp 249 1019 836
subst 429 999 69 1011 1020
intro 1021
mp 817 1007 1022
intro 1023
intro 1024
gen 1025
gen 1026
gen 1027
mp 824 962 1028
intro 1029
* 17 51
spec 53 17 836
= 59 158
imp 1033 89
all 1034
imp 1035 89
imp 368 776
imp 249 1037
all 1038
imp 1039 89
imp 772 1040
imp 1041 89
imp 1042 89
imp 97 1043
imp 1044 89
= 55 122
imp 1046 89
all 1047
imp 1048 89
imp 372 776
imp 368 1050
all 1051
imp 1052 89
imp 1049 1053
imp 1054 89
imp 1055 89
imp 772 1056
imp 1057 89
* 137 51
= 59 1059
imp 1060 89
all 1061
imp 1062 89
imp 841 1063
imp 981 1064
imp 1058 1065
= 55 137
imp 1067 89
all 1068
imp 1069 89
imp 507 776
imp 372 1071
all 1072
imp 1073 89
imp 1070 1074
imp 1075 89
imp 1076 89
imp 1049 1077
imp 1078 89
= 59 1031
imp 1080 89
all 1081
imp 1082 89
imp 748 1083
imp 753 1084
imp 1079 1085
all 1086
imp 729 372
imp 507 1088
all 1089
imp 1090 89
imp 720 1091
imp 1092 89
imp 1093 89
imp 724 1094
imp 1095 89
imp 743 753
imp 748 1097
imp 1096 1098
all 1099
all 1100
spec 760 1 836
spec 759 5 1102
spec 1101 51 1103
spec 1087 17 1104
spec 1066 1 1105
spec 787 1 836
spec 786 5 1107
mp 799 1108 836
mp 1045 1106 1109
* 1 17
= 1111 70
spec 1034 17 836
= 1 158
spec 1001 1 1002
refl 70
law 1116
subst 1114 70 1111 1115 1117
mp 1112 1113 1118
intro 1119
mp 1036 1110 1120
mp 803 1121 836
subst 429 1031 17 1032 1122
intro 1123
mp 804 836 1124
= 70 137
imp 1126 89
all 1127
imp 1128 89
= 70 467
imp 1130 89
all 1131
imp 1132 89
imp 1129 1133
spec 794 17 1017
spec 1134 5 1135
mp 368 1136 836
intro 1137
mp 805 1125 1138
intro 1139
intro 1140
gen 1141
gen 1142
gen 1143
mp 812 1030 1144
intro 1145
= 469 536
imp 1147 89
all 1148
imp 1149 89
* 122 64
= 1151 69
spec 1148 64 836
* 137 999
= 1154 1
* 316 5
* 467 17
= 1157 1111
refl 1156
law 1159
subst 1158 316 17 836 1160
= 1 1157
* 467 1
* 137 59
= 1163 1164
* 434 1
* 433 59
= 1166 1167
all 1168
spec 86 122 836
spec 1169 1 1170
spec 1165 5 1171
subst 1162 1156 1151 1172 1160
subst 1155 1156 69 1161 1173
mp 1152 1153 1174
intro 1175
mp 1150 836 1176
intro 1177
gen 1178
mp 397 836 1179
intro 1180
dne 1181
intro 1182
gen 1183
gen 1184
gen 1185
mp 796 1146 1186
intro 1187
spec 97 5 836
mp 772 836 1189
spec 97 1 836
mp 97 836 1191
spec 763 1 836
spec 762 51 1193
mp 765 1194 927
intro 1195
intro 1196
gen 1197
mp 779 1192 1198
intro 1199
mp 782 1190 1200
intro 1201
intro 1202
gen 1203
gen 1204
mp 788 1188 1205
intro 1206
spec 92 5 836
subst 406 5 1 836 1208
intro 1209
gen 1210
gen 1211
mp 764 1207 1212
intro 1213
imp 334 89
* 122 725
= 59 1216
imp 1217 89
all 1218
imp 1219 89
* 122 433
= 59 1221
imp 1222 89
all 1223
imp 1224 89
* 137 863
= 59 1226
imp 1227 89
all 1228
imp 1229 89
* 137 725
= 59 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 249
imp 1230 1236
all 1237
imp 1238 89
imp 1225 1239
imp 1240 89
imp 1241 89
imp 1220 1242
imp 1243 89
imp 1244 89
all 1245
v n8
* 433 1247
= 59 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 373
all 1253
imp 1254 89
imp 249 1255
imp 1256 89
imp 1257 89
imp 1230 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
* 5 122
* 5 137
spec 695 1265 836
spec 1263 1264 1266
= 70 967
imp 1268 89
all 1269
imp 1270 89
= 316 1221
imp 1272 89
all 1273
imp 1274 89
= 316 1216
imp 1276 89
all 1277
imp 1278 89
mp 1241 836 836
intro 1280
intro 1281
mp 1243 836 1282
intro 1283
dne 1284
mp 1238 836 836
intro 1286
intro 1287
mp 1240 1285 1288
intro 1289
dne 1290
spec 1237 17 1291
= 739 739
spec 1277 433 836
refl 739
law 1295
mp 1293 1294 1296
intro 1297
mp 1279 1292 1298
= 744 744
spec 1273 137 836
refl 744
law 1302
mp 1300 1301 1303
intro 1304
mp 1275 1299 1305
* 137 433
= 316 1307
imp 1308 89
all 1309
imp 1310 89
= 70 1307
imp 1312 89
all 1313
imp 1314 89
= 469 5
imp 1316 89
all 1317
imp 1318 89
imp 406 1319
imp 494 1320
= 436 17
imp 1322 89
all 1323
imp 1324 89
imp 429 943
imp 1325 1326
all 1327
spec 700 17 836
spec 1328 5 1329
spec 1321 967 1330
= 316 1231
imp 1332 89
all 1333
imp 1334 89
= 316 1226
imp 1336 89
all 1337
imp 1338 89
* 433 863
= 59 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 368
imp 1252 1345
= 70 1231
imp 1347 89
all 1348
imp 1349 89
all 1346
imp 1351 89
imp 1350 1352
= 70 1226
imp 1354 89
all 1355
imp 1356 89
imp 1353 89
imp 1358 89
imp 1357 1359
mp 1358 836 836
intro 1361
intro 1362
mp 1360 836 1363
intro 1364
dne 1365
mp 1351 836 836
intro 1367
intro 1368
mp 1353 1366 1369
intro 1370
dne 1371
spec 1346 17 1372
mp 1339 1373 836
mp 1335 1374 836
mp 398 1331 1375
* 433 725
= 59 1377
imp 1378 89
all 1379
imp 1380 89
* 433 17
* 1382 1
= 1383 434
imp 1384 89
all 1385
imp 1386 89
imp 429 1387
* 871 1
* 725 5
= 1389 1390
imp 1391 89
all 1392
imp 1393 89
imp 429 1394
all 1395
spec 709 122 836
spec 1396 1 1397
spec 1388 137 1398
= 59 1247
imp 1400 89
all 1401
imp 1402 89
imp 867 729
imp 1403 1404
= 436 725
imp 1406 89
all 1407
imp 1408 89
all 1405
imp 1410 89
imp 1409 1411
= 436 863
imp 1413 89
all 1414
imp 1415 89
imp 1412 89
imp 1417 89
imp 1416 1418
mp 1417 836 836
intro 1420
intro 1421
mp 1419 836 1422
intro 1423
dne 1424
mp 1410 836 836
intro 1426
intro 1427
mp 1412 1425 1428
intro 1429
dne 1430
spec 1405 1 1431
= 1163 1226
imp 1433 89
all 1434
imp 1435 89
imp 647 89
= 137 0
imp 1438 89
imp 1387 429
imp 1439 1440
= 433 0
imp 1442 89
imp 1394 429
imp 1443 1444
all 1445
spec 715 122 836
spec 1446 1 1447
spec 1441 725 1448
mp 1437 1449 836
= 1 467
refl 316
law 1452
subst 1451 316 5 836 1453
mp 1357 836 836
intro 1455
intro 1456
mp 1360 836 1457
intro 1458
dne 1459
subst 1252 5 316 1454 1460
mp 1436 1450 1461
mp 867 1432 1462
= 1163 1231
imp 1464 89
all 1465
imp 1466 89
spec 1441 433 1448
mp 1437 1468 836
mp 1350 836 836
intro 1470
intro 1471
mp 1353 1366 1472
intro 1473
dne 1474
subst 1344 5 316 1454 1475
mp 1467 1469 1476
mp 729 1463 1477
mp 507 1399 1478
subst 1381 316 5 836 1479
mp 1315 1376 1480
mp 1311 836 1481
intro 1482
gen 1483
mp 405 1306 1484
intro 1485
dne 1486
mp 1271 836 1487
intro 1488
gen 1489
mp 1246 1267 1490
intro 1491
dne 1492
mp 753 836 1493
intro 1494
= 1 749
= 1000 0
refl 5
law 1498
subst 335 5 0 836 1499
spec 49 17 836
subst 1497 0 5 1500 1501
refl 999
law 1503
subst 1496 999 0 1502 1504
spec 102 1 836
subst 429 0 999 1505 1506
mp 753 836 1507
intro 1508
mp 1215 1495 1509
intro 1510
dne 1511
intro 1512
intro 1513
intro 1514
gen 1515
gen 1516
gen 1517
gen 1518
gen 1519
mp 761 1214 1520
intro 1521
spec 396 1 836
= 137 203
imp 1524 89
all 1525
spec 208 122 836
mp 1437 1527 836
= 158 17
* 158 203
= 1530 230
* 156 203
* 122 203
= 1532 1533
= 156 122
imp 1534 1535
* 433 122
* 1537 203
= 1538 231
= 1537 5
imp 1539 1540
all 1541
spec 239 158 836
spec 1542 17 1543
spec 1536 1 1544
* 156 1
= 1546 316
* 156 433
= 1548 1
* 594 5
* 852 17
= 1551 1
* 1 433
= 436 1553
spec 66 137 836
spec 1554 17 1555
subst 1552 156 744 1556 836
* 5 967
= 1 1551
* 967 5
* 1307 17
= 1561 1
* 122 1265
* 137 739
= 1564 1
* 1264 137
* 744 1
* 17 469
= 1567 1568
* 158 1
* 122 59
= 1570 1571
all 1572
spec 86 5 836
spec 1573 122 1574
spec 1569 137 1575
* 158 137
= 1548 1553
* 1 137
= 469 1579
spec 66 122 836
spec 1580 5 1581
refl 1577
law 1583
subst 1578 158 1264 1582 1584
= 1 1548
* 137 70
= 1546 1587
spec 1169 5 1170
spec 1588 137 1589
subst 1586 1577 1563 1590 1584
subst 1565 1577 1566 1585 1591
subst 1565 1566 1558 1576 1592
* 122 467
* 137 1382
= 1595 469
spec 1554 5 1555
refl 1594
law 1598
subst 1596 467 1265 1597 1599
* 1307 1
* 137 436
= 1601 1602
spec 1169 137 1170
spec 1603 5 1604
subst 1562 1594 1563 1600 1605
subst 1562 1563 1558 1593 1606
= 1551 1111
spec 1554 122 1555
refl 1550
law 1610
subst 1608 594 967 1609 1611
subst 1552 1560 1558 1607 1612
subst 1559 1550 1558 1613 1611
subst 1549 1566 1558 1576 1585
subst 1549 1558 1550 1614 1615
subst 1549 1550 744 1557 1616
subst 1547 137 203 836 1617
mp 1531 1545 1618
mp 1529 836 1619
intro 1620
gen 1621
mp 1526 1528 1622
intro 1623
dne 1624
mp 426 1523 1625
intro 1626
mp 398 836 1627
intro 1628
gen 1629
mp 705 836 1630
intro 1631
dne 1632
intro 1633
intro 1634
gen 1635
gen 1636
gen 1637
mp 716 1522 1638
intro 1639
* 594 1
= 1641 156
imp 1642 89
all 1643
imp 1644 89
spec 1643 1 836
= 1550 1
* 122 70
* 137 158
= 1649 469
refl 1648
law 1651
subst 1650 70 5 836 1652
* 1 749
= 1 1649
= 1649 1
* 122 1111
* 137 1264
= 1658 1
* 1 536
* 5 594
= 1661 59
spec 1580 17 1581
refl 1660
law 1664
subst 1662 536 749 1663 1665
* 1000 17
* 1265 1
* 5 469
= 1668 1669
spec 86 1 836
spec 85 122 1671
spec 1670 17 1672
* 316 17
* 467 122
= 1675 1000
spec 1580 1 1581
refl 1674
law 1678
subst 1676 316 1000 1677 1679
= 1 1675
spec 1165 17 1171
subst 1681 1674 1657 1682 1679
subst 1659 1674 1667 1680 1683
subst 1659 1667 1660 1673 1684
subst 1659 1660 1654 1666 1685
subst 1650 70 1111 1115 1652
subst 1656 1657 1654 1686 1687
subst 1655 1648 1654 1688 1652
* 749 1
= 1560 1
* 17 1000
= 1563 1
* 1111 122
* 1264 1
* 5 316
= 1695 1696
spec 85 17 1671
spec 1697 122 1698
* 70 122
= 1577 1579
refl 1700
law 1702
subst 1701 70 1111 1115 1703
= 1 1577
all 1165
spec 86 17 836
spec 1706 1 1707
spec 1572 122 1708
subst 1705 1700 1692 1709 1703
subst 1693 1700 1694 1704 1710
subst 1693 1694 1654 1699 1711
* 17 316
= 1594 316
refl 1713
law 1715
subst 1714 316 1000 1677 1716
* 967 1
* 122 469
= 1718 1719
spec 1706 122 1707
spec 1720 1 1721
subst 1691 1713 1692 1717 1722
subst 1691 1692 1654 1712 1723
= 1550 64
refl 702
law 1726
subst 1725 536 749 1663 1727
subst 1647 1690 1654 1724 1728
subst 1647 1654 1648 1689 1729
subst 1647 1648 158 1653 1730
mp 703 1646 1731
intro 1732
mp 1645 836 1733
intro 1734
gen 1735
mp 428 836 1736
intro 1737
dne 1738
intro 1739
gen 1740
gen 1741
gen 1742
mp 710 1640 1743
intro 1744
= 469 17
imp 1746 89
all 1747
imp 1748 89
= 436 122
imp 1750 89
all 1751
imp 1752 89
= 1164 17
spec 1751 59 836
* 433 69
= 1756 1
* 1382 5
= 1758 1
= 1758 64
refl 1163
law 1761
subst 1760 467 122 836 1762
subst 1759 316 17 836 1763
= 1 1758
* 433 70
= 1383 1766
* 1390 1
* 725 59
= 1768 1769
all 1770
spec 86 137 836
spec 1771 5 1772
spec 1767 1 1773
subst 1765 1163 1164 1774 1762
subst 1757 1163 17 1764 1775
mp 1754 1755 1776
intro 1777
mp 1753 836 1778
intro 1779
gen 1780
mp 397 836 1781
intro 1782
dne 1783
mp 1749 836 1784
intro 1785
gen 1786
mp 397 836 1787
intro 1788
dne 1789
intro 1790
intro 1791
gen 1792
gen 1793
gen 1794
mp 701 1745 1795
intro 1796
= 25 17
imp 1798 89
all 1799
imp 1800 89
= 123 122
imp 1802 89
all 1803
imp 1804 89
imp 507 373
all 1806
imp 1807 89
imp 249 1808
imp 1809 89
imp 1810 89
imp 372 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1805 1816
= 25 137
imp 1818 89
all 1819
imp 1820 89
imp 1821 690
all 1822
spec 693 5 836
spec 1823 5 1824
spec 1817 1 1825
spec 107 5 836
mp 1801 1826 1827
gen 1828
gen 1829
mp 696 1797 1830
intro 1831
= 25 272
imp 1833 89
all 1834
imp 1835 89
imp 1836 690
all 1837
all 1838
imp 693 1839
all 1840
= 25 0
imp 1842 89
all 1843
imp 1844 89
imp 1845 690
all 1846
all 1847
ind 693
imp 368 250
all 1850
imp 1851 89
imp 92 1852
imp 1853 89
imp 1854 89
imp 249 1855
imp 1856 89
spec 688 1 836
= 70 17
imp 1859 89
all 1860
imp 1861 89
imp 368 368
imp 249 1863
all 1864
imp 1865 89
imp 1862 1866
imp 1867 89
imp 1868 89
imp 429 1869
imp 1870 89
spec 244 5 836
mp 1845 1872 836
subst 335 5 0 1873 1499
spec 258 1 836
subst 1871 0 5 1874 1875
mp 1857 1858 1876
intro 1877
intro 1878
gen 1879
gen 1880
mp 1848 1849 1881
= 1 5
imp 309 1883
= 317 17
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 294 1889
imp 1890 89
imp 315 1891
imp 1892 89
imp 1884 1893
imp 1894 89
imp 1895 89
all 1896
spec 360 1 836
spec 359 5 1898
imp 677 89
all 1900
imp 1901 89
imp 524 89
all 1903
= 8 137
imp 1905 89
all 1906
imp 1907 89
= 25 433
imp 1909 89
all 1910
imp 1911 89
imp 1912 690
= 25 725
imp 1914 89
all 1915
imp 1916 89
imp 1917 690
all 1918
spec 1919 1 836
spec 1913 17 1920
= 7 567
imp 1922 89
all 1923
imp 1924 89
spec 363 1 836
spec 362 122 1926
= 123 567
imp 1928 89
all 1929
imp 1930 89
= 138 5
imp 1932 89
all 1933
imp 1934 89
imp 1935 196
imp 657 1936
= 589 17
imp 1938 89
all 1939
imp 1940 89
= 589 5
imp 1942 89
all 1943
imp 1944 89
imp 118 1945
imp 1941 1946
all 1947
spec 135 203 836
spec 1948 17 1949
spec 1937 272 1950
mp 1892 836 836
intro 1952
intro 1953
mp 1894 836 1954
intro 1955
dne 1956
= 0 17
imp 1958 89
= 2 122
imp 1960 89
all 1961
imp 1962 89
= 0 1
imp 1964 89
imp 1965 264
imp 112 1966
spec 220 0 836
spec 1967 17 1968
spec 112 17 836
mp 1963 1969 1970
refl 0
law 1972
subst 201 0 17 836 1973
mp 309 836 1974
intro 1975
mp 1959 1971 1976
mp 315 1957 1977
mp 294 836 836
intro 1979
intro 1980
mp 1890 1978 1981
intro 1982
dne 1983
mp 294 1951 1984
mp 1931 1985 836
mp 1925 1927 1986
mp 1908 1921 1987
imp 729 508
all 1989
imp 1990 89
imp 372 1991
imp 1992 89
imp 1993 89
imp 507 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
spec 1997 1 836
= 17 122
imp 1438 2001
= 260 433
imp 2003 89
all 2004
imp 2005 89
+ 436 122
= 2007 137
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 593 2012
imp 2013 89
imp 2006 2014
imp 2015 89
imp 2002 2016
imp 2017 89
imp 729 249
imp 372 2019
all 2020
imp 2021 89
imp 507 2022
imp 2023 89
imp 2024 89
imp 368 2025
imp 2026 89
imp 2027 1996
imp 2018 2028
= 5 137
imp 1442 2030
= 260 725
imp 2032 89
all 2033
imp 2034 89
= 179 725
imp 2036 89
all 2037
imp 2038 89
* 725 1
+ 2040 17
= 2041 433
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2039 2046
imp 2047 89
imp 2035 2048
imp 2049 89
imp 2031 2050
imp 2051 89
imp 867 249
imp 368 2053
all 2054
imp 2055 89
imp 729 2056
imp 2057 89
imp 2058 89
imp 249 2059
imp 2060 89
imp 867 2019
all 2062
imp 2063 89
imp 507 2064
imp 2065 89
imp 2066 89
imp 729 2067
imp 2068 89
imp 2061 2069
imp 2052 2070
all 2071
= 725 0
imp 2073 648
= 260 863
imp 2075 89
all 2076
imp 2077 89
= 179 863
imp 2079 89
all 2080
imp 2081 89
* 863 1
+ 2083 17
= 2084 122
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2082 2089
imp 2090 89
imp 2078 2091
imp 2092 89
imp 2074 2093
imp 2094 89
imp 1403 249
imp 368 2096
all 2097
imp 2098 89
imp 867 2099
imp 2100 89
imp 2101 89
imp 249 2102
imp 2103 89
imp 1403 382
all 2105
imp 2106 89
imp 368 2107
imp 2108 89
imp 2109 89
imp 867 2110
imp 2111 89
imp 2104 2112
imp 2095 2113
all 2114
all 2115
spec 682 122 836
spec 2116 17 2117
spec 2072 5 2118
spec 2029 1 2119
mp 669 2120 836
mp 524 2121 836
mp 677 2000 2122
intro 2123
mp 1999 836 2124
intro 2125
gen 2126
mp 1904 1988 2127
intro 2128
dne 2129
mp 1902 836 2130
intro 2131
gen 2132
mp 1897 1899 2133
intro 2134
dne 2135
mp 690 836 2136
intro 2137
subst 1871 0 5 1500 1875
mp 1857 1858 2139
intro 2140
mp 690 836 2141
intro 2142
mp 1215 2138 2143
intro 2144
dne 2145
intro 2146
gen 2147
gen 2148
intro 2149
gen 2150
mp 1841 1882 2151
mp 694 1832 2152
intro 2153
imp 507 2019
all 2155
imp 2156 89
imp 507 2157
imp 2158 89
imp 2159 89
imp 372 2160
imp 2161 89
imp 2162 1996
imp 729 373
all 2164
imp 2165 89
imp 249 2166
imp 2167 89
imp 2168 89
imp 507 2169
imp 2170 89
imp 368 2019
all 2172
imp 2173 89
imp 507 2174
imp 2175 89
imp 2176 89
imp 249 2177
imp 2178 89
imp 2171 2179
all 2180
spec 393 17 836
spec 2181 122 2182
spec 2163 1 2183
+ 137 436
= 445 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
+ 137 1390
+ 433 2040
= 2193 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2027 2162
imp 2201 2202
* 863 5
+ 433 2204
+ 122 2083
= 2205 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 507 2053
all 2214
imp 2215 89
imp 729 2216
imp 2217 89
imp 2218 89
imp 372 2219
imp 2220 89
imp 2221 2061
imp 2213 2222
all 2223
* 1247 5
+ 137 2225
* 1247 1
+ 122 2227
= 2226 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 372 2096
all 2236
imp 2237 89
imp 867 2238
imp 2239 89
imp 2240 89
imp 368 2241
imp 2242 89
imp 2243 2104
imp 2235 2244
all 2245
all 2246
spec 529 122 836
spec 2247 5 2248
spec 2224 17 2249
spec 2203 1 2250
imp 1438 310
+ 436 5
= 2253 137
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 603 2258
imp 2259 89
imp 2006 2260
imp 2261 89
imp 2252 2262
imp 2263 89
+ 17 1390
= 2265 2194
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2264 2272
= 1 137
imp 334 2274
= 345 433
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 344 2280
imp 2281 89
imp 340 2282
imp 2283 89
imp 2275 2284
imp 2285 89
+ 725 316
= 417 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2286 2294
all 2295
spec 645 17 836
spec 2296 122 2297
spec 2273 5 2298
mp 669 2299 836
mp 2192 2251 2300
mp 524 2301 836
mp 516 2184 2302
intro 2303
intro 2304
gen 2305
gen 2306
gen 2307
gen 2308
mp 683 2154 2309
intro 2310
imp 309 201
+ 158 1
= 2313 137
imp 2314 89
imp 535 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 315 2320
imp 2321 89
imp 2312 2322
imp 2323 89
imp 2324 89
all 2325
= 295 433
imp 2327 89
imp 294 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 340 2333
imp 2334 89
imp 554 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
spec 562 17 836
spec 2340 5 2341
+ 433 469
= 468 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
spec 2348 1 836
+ 5 70
* 17 0
+ 122 2353
= 2352 2354
spec 637 0 836
= 417 1
+ 158 17
= 2358 1
* 122 0
+ 137 2360
= 1 2361
= 2361 1
+ 122 0
add0 122
law 2365
= 2361 138
mul0 17
law 2368
refl 2354
law 2370
subst 2367 2353 0 2369 2371
subst 2363 2364 122 2366 2372
subst 2362 2354 122 2373 2371
= 5 122
imp 309 2375
= 179 122
imp 2377 89
all 2378
imp 2379 89
+ 316 17
= 2381 137
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2380 2386
imp 2387 89
imp 315 2388
imp 2389 89
imp 2376 2390
imp 2391 89
imp 647 334
= 157 433
imp 2394 89
imp 603 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 653 2400
imp 2401 89
imp 2393 2402
imp 2403 89
imp 647 2274
+ 469 5
= 2406 433
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 535 2411
imp 2412 89
imp 653 2413
imp 2414 89
imp 2405 2415
imp 2416 89
imp 2417 2314
imp 2404 2418
imp 1438 334
= 7 725
imp 2421 89
all 2422
imp 2423 89
+ 1382 1
= 2425 725
imp 2426 89
imp 2424 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2006 2432
imp 2433 89
imp 2420 2434
imp 2435 89
= 1 433
imp 1438 2437
= 2253 725
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 603 2443
imp 2444 89
imp 2006 2445
imp 2446 89
imp 2438 2447
imp 2448 89
imp 2449 605
imp 2436 2450
all 2451
= 537 863
imp 2453 89
imp 535 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 315 2459
imp 2460 89
imp 531 2461
imp 2462 89
= 1 725
imp 309 2464
= 317 863
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 294 2470
imp 2471 89
imp 315 2472
imp 2473 89
imp 2465 2474
imp 2475 89
= 295 725
imp 2476 2477
imp 2463 2478
all 2479
all 2480
spec 633 122 836
spec 2481 17 2482
spec 2452 1 2483
spec 2419 5 2484
mp 2324 2485 836
mp 2392 2486 836
subst 2359 122 2354 2374 2487
+ 1111 5
= 1 2358
= 2358 42
refl 345
law 2492
subst 2491 70 1111 1115 2493
subst 2490 345 2489 2494 2493
+ 5 1111
= 25 42
spec 15 5 836
spec 2497 1111 2498
= 417 25
refl 2352
law 2501
subst 2500 70 1111 1115 2502
subst 2357 2496 2489 2499 2503
subst 2357 2489 345 2495 2504
subst 2357 345 2354 2488 2505
mp 2355 2356 2506
intro 2507
mp 639 2351 2508
intro 2509
mp 2350 836 2510
intro 2511
gen 2512
mp 2326 2342 2513
intro 2514
dne 2515
intro 2516
gen 2517
gen 2518
gen 2519
mp 646 2311 2520
intro 2521
imp 647 309
+ 594 1
= 2524 433
imp 2525 89
imp 603 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 653 2531
imp 2532 89
imp 2523 2533
imp 2534 89
imp 2417 541
imp 2535 2536
imp 653 2537
imp 2449 608
imp 2436 2539
imp 2006 2540
all 2541
imp 2477 89
imp 294 2543
imp 2544 89
imp 2476 2545
imp 2463 2546
imp 315 2547
all 2548
all 2549
spec 627 122 836
spec 2550 17 2551
spec 2542 5 2552
spec 2538 1 2553
mp 315 2554 1977
mp 548 2555 836
mp 328 2556 836
mp 296 836 836
intro 2558
intro 2559
mp 298 2557 2560
intro 2561
dne 2562
mp 296 836 2563
intro 2564
+ 536 5
= 2566 1
mp 311 836 836
intro 2568
intro 2569
mp 327 836 2570
intro 2571
dne 2572
mp 309 2573 836
spec 3 1 836
= 2566 13
= 536 1
* 0 5
spec 49 5 836
= 536 1111
subst 2580 17 0 836 1010
subst 2577 2578 0 2579 2581
refl 295
law 2583
subst 2576 69 0 2582 2584
subst 2567 2 1 2575 2585
subst 2567 1 122 2574 2586
mp 296 836 2587
intro 2588
mp 711 2565 2589
intro 2590
dne 2591
intro 2592
intro 2593
gen 2594
gen 2595
gen 2596
gen 2597
mp 634 2522 2598
intro 2599
mp 545 836 836
intro 2601
intro 2602
mp 547 836 2603
intro 2604
dne 2605
mp 315 2606 836
= 2566 137
imp 2608 89
imp 657 2609
imp 2610 89
= 658 433
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 657 2616
imp 2617 89
imp 593 2613
imp 2619 89
+ 852 1
= 2621 725
imp 2622 89
imp 2424 2623
imp 2624 89
= 122 1
imp 648 89
imp 2626 2627
= 179 433
imp 2629 89
all 2630
imp 2631 89
+ 594 5
= 2633 433
imp 2634 89
imp 2632 2635
imp 2636 89
= 589 725
imp 2638 89
all 2639
imp 2640 89
+ 852 17
= 2642 725
imp 2643 89
imp 2641 2644
imp 2645 89
+ 434 1
= 2647 725
imp 2648 89
imp 2424 2649
imp 2650 89
= 137 5
imp 2652 611
imp 2653 89
imp 2651 2654
imp 2646 2655
= 568 863
imp 2657 89
all 2658
imp 2659 89
* 725 433
+ 2661 122
= 2662 863
imp 2663 89
imp 2660 2664
imp 2665 89
= 7 863
imp 2667 89
all 2668
imp 2669 89
+ 1390 1
= 2671 863
imp 2672 89
imp 2670 2673
imp 2674 89
= 433 5
imp 2626 89
imp 2676 2677
imp 2678 89
imp 2675 2679
imp 2666 2680
all 2681
= 589 1247
imp 2683 89
all 2684
imp 2685 89
* 863 725
+ 2687 17
= 2688 1247
imp 2689 89
imp 2686 2690
imp 2691 89
= 7 1247
imp 2693 89
all 2694
imp 2695 89
+ 2204 1
= 2697 1247
imp 2698 89
imp 2696 2699
imp 2700 89
= 725 5
imp 2702 611
imp 2703 89
imp 2701 2704
imp 2692 2705
all 2706
all 2707
v n9
= 589 2709
imp 2710 89
all 2711
imp 2712 89
* 1247 122
+ 2714 17
= 2715 2709
imp 2716 89
imp 2713 2717
imp 2718 89
= 7 2709
imp 2720 89
all 2721
imp 2722 89
+ 2225 1
= 2724 2709
imp 2725 89
imp 2723 2726
imp 2727 89
imp 2728 613
imp 2719 2729
all 2730
all 2731
all 2732
v n10
= 595 2734
imp 2735 89
imp 593 2736
imp 2737 89
= 604 2734
imp 2739 89
imp 603 2740
imp 2741 89
imp 2742 613
imp 2738 2743
all 2744
all 2745
all 2746
all 2747
spec 620 433 836
spec 2748 137 2749
spec 2733 122 2750
spec 2708 5 2751
spec 2682 1 2752
spec 2656 17 2753
mp 2637 2754 836
mp 2620 2755 836
mp 648 836 836
intro 2757
intro 2758
mp 2628 2756 2759
intro 2760
dne 2761
subst 2625 5 17 2762 836
intro 2763
mp 593 836 836
mp 2612 2765 836
intro 2766
mp 2620 2764 2767
mp 599 836 2768
intro 2769
gen 2770
mp 2614 836 2771
intro 2772
dne 2773
intro 2774
mp 2615 836 836
intro 2776
intro 2777
mp 2617 836 2778
intro 2779
dne 2780
mp 2615 2775 2781
intro 2782
mp 657 836 836
intro 2784
intro 2785
mp 2617 836 2786
intro 2787
dne 2788
mp 657 2783 2789
intro 2790
imp 647 2030
imp 653 2618
imp 2793 89
imp 2792 2794
mp 2793 836 836
intro 2796
intro 2797
mp 2795 836 2798
intro 2799
dne 2800
mp 653 2801 836
mp 2618 2791 2802
intro 2803
mp 538 836 836
intro 2805
intro 2806
mp 540 836 2807
intro 2808
dne 2809
mp 538 2804 2810
intro 2811
mp 535 836 836
intro 2813
intro 2814
mp 540 836 2815
intro 2816
dne 2817
mp 535 2812 2818
intro 2819
mp 541 2820 836
mp 2611 836 2821
intro 2822
gen 2823
mp 543 2607 2824
intro 2825
dne 2826
intro 2827
intro 2828
intro 2829
gen 2830
gen 2831
gen 2832
gen 2833
mp 628 2600 2834
intro 2835
= 433 203
imp 2837 89
all 2838
spec 265 137 836
= 260 272
imp 2841 89
all 2842
imp 2843 89
= 260 567
imp 2845 89
all 2846
imp 2847 89
= 568 5
imp 2849 89
all 2850
imp 2851 89
imp 2852 264
imp 2848 2853
imp 118 264
imp 340 2855
all 2856
spec 135 51 836
spec 2857 178 2858
spec 2854 137 2859
imp 112 270
spec 185 0 836
spec 2861 17 2862
mp 1963 2863 1970
mp 2844 2860 2864
intro 2765
intro 2866
mp 598 836 2867
intro 2868
dne 2869
mp 593 2865 2870
mp 2006 2840 2871
= 137 17
imp 609 89
imp 2873 2874
imp 2875 89
= 568 6
imp 2877 89
all 2878
imp 2879 89
* 203 137
+ 2881 122
= 2882 725
imp 2883 89
imp 2880 2884
imp 2885 89
* 203 17
+ 2887 5
= 2888 725
imp 2889 89
imp 183 2890
imp 2891 89
= 123 433
imp 2893 89
all 2894
imp 2895 89
+ 433 1
= 2897 122
imp 2898 89
all 2899
imp 2900 89
+ 725 1
= 2902 5
imp 2903 89
all 2904
imp 2905 89
= 8 725
imp 2907 89
all 2908
imp 2909 89
= 433 1
imp 2910 2911
imp 2906 2912
spec 224 137 836
spec 2913 17 2914
= 589 178
imp 2916 89
all 2917
imp 2918 89
* 6 122
+ 2920 17
= 2921 863
+ 58 137
= 2923 863
imp 2924 1908
imp 2922 2925
imp 2919 2926
= 568 272
imp 2928 89
all 2929
imp 2930 89
* 178 5
+ 2932 122
= 2933 1247
* 178 1
+ 2935 433
= 2936 1247
imp 2937 214
imp 2934 2938
imp 2931 2939
all 2940
+ 569 1
= 2942 567
imp 2943 89
all 2944
imp 2945 89
* 272 5
+ 2947 137
= 2948 2709
+ 277 17
= 2950 2709
imp 2951 214
imp 2949 2952
imp 2946 2953
all 2954
all 2955
= 575 2734
= 578 2734
imp 2958 214
imp 2957 2959
imp 573 2960
all 2961
all 2962
all 2963
v n11
= 575 2965
= 578 2965
imp 2967 214
imp 2966 2968
imp 573 2969
all 2970
all 2971
all 2972
all 2973
spec 587 725 836
spec 2974 1 2975
spec 2964 5 2976
spec 2956 122 2977
spec 2941 17 2978
spec 2927 137 2979
mp 183 2980 836
mp 2889 2981 836
mp 2883 2982 836
mp 2901 2915 2983
= 2942 178
imp 2985 89
all 2986
imp 2987 89
* 6 433
+ 2989 137
= 2990 863
+ 58 17
= 2992 863
imp 2993 2910
imp 2991 2994
imp 2988 2995
s 725
+ 2997 1
= 2998 272
imp 2999 89
all 3000
imp 3001 89
+ 2932 433
= 3003 1247
+ 2935 122
= 3005 1247
imp 3006 214
imp 3004 3007
imp 3002 3008
all 3009
s 863
+ 3011 1
= 3012 567
imp 3013 89
all 3014
imp 3015 89
+ 2947 725
= 3017 2709
imp 3018 2952
imp 3016 3019
all 3020
all 3021
spec 2964 122 2976
spec 3022 5 3023
spec 3010 137 3024
spec 2996 17 3025
mp 2880 3026 836
mp 2883 3027 836
mp 2889 3028 836
mp 2896 2984 3029
mp 2873 836 3030
+ 2881 5
= 2882 3032
+ 1 137
= 3034 42
imp 3035 2873
+ 1 433
= 3037 13
imp 3038 2676
all 3039
spec 46 122 836
spec 3040 5 3041
spec 3036 2881 3042
= 2990 1
= 863 1
= 2921 2992
refl 137
law 3047
subst 2437 137 17 3030 3048
refl 2888
law 3050
subst 3046 17 137 3049 3051
= 1 2921
subst 3053 2888 725 836 3051
subst 3045 2888 3032 3052 3054
subst 3044 725 3032 3055 836
mp 3033 3043 3056
mp 609 3031 3057
intro 3058
intro 3059
mp 2889 836 836
intro 3061
intro 3062
mp 2891 836 3063
intro 3064
dne 3065
mp 2889 3060 3066
intro 3067
mp 183 836 836
intro 3069
intro 3070
mp 2891 836 3071
intro 3072
dne 3073
mp 183 3068 3074
intro 3075
+ 1000 17
= 3077 863
imp 3078 89
imp 1945 3079
imp 3080 89
subst 3081 433 203 836 836
mp 2892 3076 3082
intro 3083
mp 2883 836 836
intro 3085
intro 3086
mp 2885 836 3087
intro 3088
dne 3089
mp 2883 3084 3090
intro 3091
mp 2880 836 836
intro 3093
intro 3094
mp 2885 836 3095
intro 3096
dne 3097
mp 2880 3092 3098
intro 3099
= 2942 5
imp 3101 89
all 3102
imp 3103 89
+ 1553 137
= 3105 863
imp 3106 89
imp 3104 3107
imp 3108 89
subst 3109 433 203 836 836
mp 2886 3100 3110
mp 2876 836 3111
intro 3112
gen 3113
mp 2839 2872 3114
intro 3115
dne 3116
intro 3117
intro 3118
gen 3119
gen 3120
gen 3121
gen 3122
gen 3123
gen 3124
mp 621 2836 3125
intro 3126
* 569 17
+ 3128 137
s 3129
+ 3130 1
= 3131 3129
imp 3132 89
all 3133
imp 3134 89
spec 191 575 836
* 569 5
+ 3137 122
+ 3138 1
= 3139 3129
imp 3140 89
all 3141
imp 3142 89
= 3131 3138
imp 3144 89
all 3145
imp 3146 89
* 2997 122
+ 3148 433
s 3149
+ 3150 1
* 2997 17
+ 3152 137
= 3151 3153
imp 3154 89
all 3155
imp 3156 89
+ 3153 1
= 3158 5
imp 3159 89
all 3160
imp 3161 89
= 3151 5
imp 3163 89
all 3164
imp 3165 89
imp 3162 3166
imp 3157 3167
* 3011 137
+ 3169 725
s 3170
+ 3171 1
= 3172 17
imp 3173 89
all 3174
imp 3175 89
= 3172 5
imp 3177 89
all 3178
imp 3179 89
imp 118 3180
imp 3176 3181
all 3182
s 575
spec 135 3184 836
spec 3183 578 3185
spec 3168 575 3186
+ 3128 569
+ 3188 1
= 3189 3138
imp 3190 89
all 3191
imp 3192 89
= 3131 3188
imp 3194 89
all 3195
imp 3196 89
+ 3148 2997
= 3151 3198
imp 3199 89
all 3200
imp 3201 89
+ 3198 1
= 3203 5
imp 3204 89
all 3205
imp 3206 89
imp 3207 3166
imp 3202 3208
+ 574 567
spec 3183 3210 3185
spec 3209 578 3211
+ 3128 567
+ 3213 1
= 3214 3188
imp 3215 89
all 3216
imp 3217 89
= 3131 3213
imp 3219 89
all 3220
imp 3221 89
+ 3148 569
= 3151 3223
imp 3224 89
all 3225
imp 3226 89
+ 3223 1
= 3228 5
imp 3229 89
all 3230
imp 3231 89
imp 3232 3166
imp 3227 3233
+ 574 272
spec 3183 3235 3185
spec 3234 3210 3236
= 3184 3235
= 3130 1
imp 3239 3166
spec 120 3184 836
spec 3240 3235 3241
= 1 3213
addS 574 122
law 3244
refl 3235
law 3246
subst 3243 3235 3184 3245 3247
mp 3238 3242 3248
mp 3222 3237 3249
+ 3128 1
= 3251 3128
imp 3252 89
all 3253
imp 3254 89
+ 3148 1
= 3256 3148
imp 3257 89
all 3258
imp 3259 89
+ 3148 5
= 3228 3261
imp 3262 89
all 3263
imp 3264 89
imp 3104 3265
imp 3260 3266
+ 3169 1
= 3268 3169
imp 3269 89
all 3270
imp 3271 89
+ 3169 17
+ 3273 1
+ 3169 5
= 3274 3275
imp 3276 89
all 3277
imp 3278 89
imp 118 3279
imp 3272 3280
all 3281
s 1247
* 3283 433
+ 3284 1
= 3285 122
imp 3286 89
all 3287
imp 3288 89
+ 3284 17
+ 3290 1
= 3291 145
imp 3292 89
all 3293
imp 3294 89
imp 118 3295
imp 3289 3296
all 3297
all 3298
spec 154 574 836
spec 3299 574 3300
spec 3282 272 3301
spec 3267 567 3302
spec 107 574 836
mp 3255 3303 3304
mp 573 3305 836
mp 3218 3250 3306
mp 3197 3212 3307
+ 3137 1
= 3309 3138
imp 3310 89
all 3311
imp 3312 89
= 3189 3137
imp 3314 89
all 3315
imp 3316 89
= 3203 3152
imp 3318 89
all 3319
imp 3320 89
+ 3152 1
= 3322 5
imp 3323 89
all 3324
imp 3325 89
imp 3326 3207
imp 3321 3327
+ 3169 3011
+ 3329 1
= 3330 17
imp 3331 89
all 3332
imp 3333 89
= 3330 5
imp 3335 89
all 3336
imp 3337 89
imp 118 3338
imp 3334 3339
all 3340
spec 135 3210 836
spec 3341 577 3342
spec 3328 578 3343
* 569 178
+ 3345 1
= 3346 3137
imp 3347 89
all 3348
imp 3349 89
= 3189 3345
imp 3351 89
all 3352
imp 3353 89
* 2997 272
= 3203 3355
imp 3356 89
all 3357
imp 3358 89
+ 3355 1
= 3360 5
imp 3361 89
all 3362
imp 3363 89
imp 3364 3207
imp 3359 3365
* 567 6
spec 3341 3367 3342
spec 3366 577 3368
= 3210 3367
= 3188 1
imp 3371 3207
spec 120 3210 836
spec 3372 3367 3373
= 1 3345
mulS 567 5
law 3376
refl 3367
law 3378
subst 3375 3367 3210 3377 3379
mp 3370 3374 3380
mp 3354 3369 3381
= 2942 569
imp 3383 89
all 3384
imp 3385 89
= 2998 2997
imp 3387 89
all 3388
imp 3389 89
* 2997 5
= 3360 3391
imp 3392 89
all 3393
imp 3394 89
imp 1945 3395
imp 3390 3396
= 3012 3011
imp 3398 89
all 3399
imp 3400 89
* 3011 17
+ 3402 1
* 3011 5
= 3403 3404
imp 3405 89
all 3406
imp 3407 89
imp 118 3408
imp 3401 3409
all 3410
+ 3283 1
= 3412 122
imp 3413 89
all 3414
imp 3415 89
* 3283 17
+ 3417 1
= 3418 158
imp 3419 89
all 3420
imp 3421 89
imp 118 3422
imp 3416 3423
all 3424
all 3425
spec 167 567 836
spec 3426 567 3427
spec 3411 6 3428
spec 3397 1 3429
spec 107 567 836
mp 3386 3430 3431
mp 196 3432 836
mp 3350 3382 3433
mp 3317 3344 3434
= 578 578
spec 3311 17 836
refl 578
law 3438
mp 3436 3437 3439
intro 3440
mp 3313 3435 3441
mp 3193 3308 3442
mp 3147 3187 3443
= 578 575
= 3138 1
imp 3446 3162
spec 120 578 836
spec 3447 575 3448
= 1 3129
refl 575
law 3451
subst 3450 575 433 836 3452
subst 3446 433 575 3453 836
mp 3445 3449 3454
mp 3143 3444 3455
mp 3135 3136 3456
intro 3457
imp 214 89
spec 565 1 836
spec 564 5 3460
mp 3459 3461 836
mp 196 3458 3462
intro 3463
dne 3464
intro 3465
intro 3466
intro 3467
gen 3468
gen 3469
gen 3470
gen 3471
gen 3472
gen 3473
mp 588 3127 3474
intro 3475
imp 1883 89
spec 220 1 836
spec 219 5 3478
imp 131 89
= 8 122
imp 3481 89
all 3482
imp 3483 89
imp 3480 3484
spec 216 5 836
spec 3485 1 3486
mp 210 3487 836
mp 214 3479 3488
imp 610 131
spec 120 5 836
spec 3490 1 3491
refl 1
law 3493
subst 1883 1 5 836 3494
mp 114 3492 3495
mp 118 836 3496
intro 3497
mp 3477 3489 3498
intro 3499
gen 3500
gen 3501
mp 566 3476 3502
intro 3503
= 295 137
imp 3505 89
imp 294 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 264 3514
spec 307 5 836
spec 3515 1 3516
spec 1967 1 1968
spec 112 1 836
mp 112 3518 3519
subst 201 0 1 836 1973
mp 201 836 3521
intro 3522
mp 1965 3520 3523
mp 264 3517 3524
imp 2326 89
imp 647 201
imp 608 89
all 3528
imp 3529 89
imp 653 3530
imp 3531 89
imp 3527 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
spec 3535 5 836
imp 541 2535
imp 608 2436
all 3540
imp 2545 2463
all 3542
all 3543
spec 552 122 836
spec 3544 17 3545
spec 3541 5 3546
spec 3539 1 3547
mp 299 3548 836
mp 548 3538 3549
intro 3550
mp 3537 836 3551
intro 3552
gen 3553
mp 301 836 3554
intro 3555
dne 3556
mp 3526 836 3557
intro 3558
gen 3559
mp 304 3525 3560
intro 3561
dne 3562
mp 561 836 3563
intro 3564
= 0 0
imp 201 3566
* 5 0
+ 3568 1
= 3569 17
imp 3570 89
imp 344 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 264 3576
imp 3577 89
imp 3567 3578
imp 3579 89
spec 559 0 836
intro 1973
mp 3567 836 3582
imp 264 1965
spec 199 0 836
spec 3584 1 3585
mp 264 3586 836
subst 1883 1 0 836 3494
mp 1964 3587 3588
intro 3589
dne 3590
intro 3591
mp 3577 3583 3592
intro 3593
mp 3580 3581 3594
intro 3595
mp 561 836 3596
intro 3597
mp 202 3565 3598
intro 3599
dne 3600
gen 3601
gen 3602
mp 563 3504 3603
intro 3604
spec 3584 17 3585
= 260 178
imp 3607 89
all 3608
imp 3609 89
imp 196 264
imp 3610 3611
spec 2857 203 2858
spec 3612 17 3613
spec 2861 1 2862
mp 112 3615 3519
mp 270 3614 3616
mp 298 836 1981
intro 3618
dne 3619
mp 294 3617 3620
mp 315 3606 3621
refl 17
law 3623
subst 310 17 0 836 3624
mp 1958 3622 3625
intro 3626
dne 3627
intro 3628
mp 531 836 3629
spec 542 1 836
mp 299 3631 836
intro 3632
intro 3633
mp 545 3630 3634
intro 3635
intro 3636
gen 3637
gen 3638
gen 3639
gen 3640
mp 553 3605 3641
intro 3642
+ 122 69
+ 0 70
= 3644 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
spec 431 1 836
spec 430 5 3653
+ 137 69
= 3655 3645
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
+ 137 70
= 3644 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
+ 137 158
+ 433 316
= 3671 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
+ 433 158
+ 17 316
= 3680 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
= 3671 3681
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3688 3695
imp 3679 3696
+ 433 467
= 3698 479
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
= 3698 470
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 477 3712
imp 3705 3713
all 3714
spec 465 1 836
spec 464 5 3716
spec 3715 17 3717
spec 3697 0 3718
+ 122 70
= 3655 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
= 417 3672
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3688 3734
spec 489 1 836
spec 488 17 3736
spec 3735 5 3737
+ 433 1390
+ 17 2040
= 3739 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 3688
imp 939 3748
= 316 725
imp 3750 89
all 3751
imp 3752 89
+ 122 2204
+ 17 2083
= 3754 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 477
imp 3753 3763
all 3764
spec 499 1 836
spec 498 122 3766
spec 3765 17 3767
spec 3749 5 3768
mp 513 836 836
intro 3770
intro 3771
mp 515 836 3772
intro 3773
dne 3774
mp 372 836 836
intro 3776
intro 3777
mp 512 3775 3778
intro 3779
dne 3780
mp 372 3769 3781
mp 444 3782 836
mp 3727 3738 3783
mp 3670 3719 3784
spec 502 1 836
spec 501 17 3786
mp 368 836 836
intro 3788
intro 3789
mp 515 836 3790
intro 3791
dne 3792
mp 368 3787 3793
mp 3662 3785 3794
mp 3652 3654 3795
mp 249 836 3796
mp 372 836 3781
imp 729 368
imp 507 3799
all 3800
imp 3801 89
imp 939 3802
imp 3803 89
imp 3804 89
imp 1129 3805
mp 3804 836 836
intro 3807
intro 3808
mp 3806 836 3809
intro 3810
dne 3811
mp 3801 836 836
intro 3813
intro 3814
mp 3803 3812 3815
intro 3816
dne 3817
spec 3800 1 3818
+ 433 69
= 3820 3645
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
spec 430 122 3653
= 3820 3663
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
+ 725 158
= 3836 3672
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
= 3836 3681
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3688 3850
imp 3843 3851
+ 863 467
= 3853 479
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 3853 470
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 477 3867
imp 3860 3868
all 3869
spec 464 122 3716
spec 3870 17 3871
spec 3852 0 3872
+ 433 70
= 3655 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
spec 3735 122 3737
= 70 725
imp 3883 89
all 3884
imp 3885 89
= 2205 3755
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 3688
imp 3886 3894
= 316 863
imp 3896 89
all 3897
imp 3898 89
+ 122 2225
+ 17 2227
= 3900 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 477
imp 3899 3909
all 3910
spec 498 137 3766
spec 3911 17 3912
spec 3895 122 3913
mp 507 3914 836
+ 137 2040
= 3739 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
+ 725 2204
= 3924 3755
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
+ 17 2204
+ 725 2083
= 3932 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3931 3940
+ 17 2225
= 3942 2228
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3908 3949
all 3950
spec 489 137 836
spec 3951 122 3952
spec 3941 17 3953
mp 3923 3954 836
mp 2201 3915 3955
mp 3881 3882 3956
mp 3835 3873 3957
mp 368 3787 836
mp 3662 3958 3959
mp 3827 3828 3960
mp 372 3819 3961
mp 507 3962 836
intro 3963
intro 3964
gen 3965
mp 518 3798 3966
intro 3967
mp 521 3797 3968
intro 3969
intro 3970
intro 3971
gen 3972
gen 3973
gen 3974
gen 3975
mp 530 3643 3976
intro 3977
+ 0 469
= 468 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
+ 17 2360
= 3987 418
imp 3988 89
all 3989
imp 3990 89
spec 3984 0 836
+ 5 2353
= 3993 3645
spec 3989 1 836
= 3987 1
= 158 1
+ 0 158
= 1 3998
= 3998 1
+ 0 1111
spec 3 1111 836
= 3998 2
refl 3645
law 4004
subst 4003 70 1111 1115 4005
subst 4000 4001 1111 4002 4006
subst 3999 3645 1111 4007 4005
subst 3997 1111 3645 4008 1115
subst 1114 70 5 836 1117
subst 610 70 3645 4009 4010
+ 5 0
add0 5
law 4013
= 3987 25
refl 3993
law 4016
subst 4015 2353 0 2369 4017
subst 3996 4012 5 4014 4018
subst 3996 5 3645 4011 4019
mp 3994 3995 4020
intro 4021
mp 3991 3992 4022
intro 4023
mp 3986 836 4024
intro 4025
gen 4026
mp 428 836 4027
intro 4028
dne 4029
intro 4030
gen 4031
gen 4032
mp 503 3978 4033
intro 4034
+ 122 2040
= 2193 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
+ 137 2083
= 2205 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
+ 725 2225
+ 433 2227
= 4052 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
* 863 536
+ 433 4061
= 4062 4044
imp 4063 89
all 4064
imp 4065 89
spec 4058 69 836
* 725 69
+ 137 4068
* 725 70
+ 122 4070
= 4069 4071
spec 4064 70 836
= 4062 1
* 871 5
+ 137 4075
* 863 122
* 4077 17
+ 433 4078
= 4079 1
+ 433 871
= 4081 1
= 2193 1
+ 122 1389
* 4077 5
+ 137 4085
= 4086 1
* 17 725
* 1 4088
+ 4089 122
* 863 158
+ 137 4091
= 1 4092
= 4092 1
+ 122 4089
= 138 3034
spec 15 122 836
spec 4096 4089 4097
= 4092 138
= 4091 1
* 725 1111
* 863 1264
= 4102 1
* 1 871
* 5 4077
= 4105 59
* 1 863
= 2083 4107
spec 66 725 836
spec 4108 17 4109
refl 4104
law 4111
subst 4106 871 4088 4110 4112
* 1 725
* 4114 17
* 5 863
* 4116 1
* 5 2083
= 4117 4118
spec 85 725 1671
spec 4119 17 4120
* 2040 17
* 2204 122
= 4123 1000
spec 4108 1 4109
refl 4122
law 4126
subst 4124 2040 4114 4125 4127
= 1 4123
* 2204 1
* 863 59
= 4130 4131
* 2225 1
* 1247 59
= 4133 4134
all 4135
spec 86 725 836
spec 4136 1 4137
spec 4132 17 4138
subst 4129 4122 4101 4139 4127
subst 4103 4122 4115 4128 4140
subst 4103 4115 4104 4121 4141
subst 4103 4104 4089 4113 4142
= 4091 2083
refl 4070
law 4145
subst 4144 70 1111 1115 4146
subst 4100 4101 4089 4143 4147
refl 4071
law 4149
subst 4099 4070 4089 4148 4150
subst 4094 4095 4090 4098 4151
subst 4093 4071 4090 4152 4150
= 4086 138
= 4085 1
* 4088 1
* 122 863
* 4157 5
= 4158 1
* 17 4114
* 122 4116
= 4161 1
* 1111 725
spec 1697 725 1698
* 70 725
* 158 863
= 4166 4107
refl 4165
law 4168
subst 4167 70 1111 1115 4169
= 1 4166
spec 1572 725 1708
subst 4171 4165 4160 4172 4169
subst 4162 4165 4163 4170 4173
subst 4162 4163 4089 4164 4174
* 17 2040
* 122 2204
= 4177 316
refl 4176
law 4179
subst 4178 2040 4114 4125 4180
* 4157 1
* 122 2083
= 4182 4183
spec 1706 725 1707
spec 4184 1 4185
subst 4159 4176 4160 4181 4186
subst 4159 4160 4089 4175 4187
= 4085 64
refl 1389
law 4190
subst 4189 871 4088 4110 4191
subst 4155 4156 4089 4188 4192
refl 4084
law 4194
subst 4154 1389 4089 4193 4195
subst 4087 4095 4090 4098 4196
subst 4087 4090 4071 4153 4197
+ 137 64
= 2193 4199
= 1 4077
refl 871
law 4202
subst 4201 871 433 836 4203
refl 437
law 4205
subst 4200 433 871 4204 4206
subst 4083 4084 4071 4198 4207
subst 4082 437 4071 4208 836
+ 433 1111
= 4079 4210
refl 4076
law 4212
subst 4211 871 433 836 4213
subst 4080 435 4071 4209 4214
* 5 4088
+ 4216 137
= 1 4079
+ 137 4216
= 2897 3037
spec 15 137 836
spec 4220 4216 4221
= 4079 2897
= 4078 1
* 4088 5
* 4157 17
= 4226 1
* 5 725
* 17 4228
* 17 863
* 122 4230
= 4231 1
* 999 725
= 1690 1713
spec 1573 17 1574
spec 4234 725 4235
* 69 725
* 536 863
= 4238 4107
refl 4237
law 4240
subst 4239 69 999 1003 4241
= 1 4238
= 702 1648
spec 1706 5 1707
spec 4244 725 4245
subst 4243 4237 4229 4246 4241
subst 4232 4237 4233 4242 4247
subst 4232 4233 4216 4236 4248
* 17 1390
* 863 17
* 122 4251
= 4252 316
spec 4108 5 4109
refl 4250
law 4255
subst 4253 1390 4228 4254 4256
spec 4184 5 4185
subst 4227 4250 4229 4257 4258
subst 4227 4229 4216 4249 4259
= 4078 1111
refl 4075
law 4262
subst 4261 871 4088 4110 4263
subst 4224 4225 4216 4260 4264
subst 4223 4075 4216 4265 4213
subst 4080 4219 4217 4222 4266
subst 4218 4076 4217 4267 4213
= 4062 2897
= 4061 1
* 725 999
* 863 749
= 4272 1
* 5 871
* 17 4077
= 4275 70
refl 4274
law 4277
subst 4276 871 4088 4110 4278
* 4228 17
* 4230 1
* 17 2083
= 4281 4282
spec 1573 725 1574
spec 4283 17 4284
* 1390 17
* 4251 122
= 4287 1000
refl 4286
law 4289
subst 4288 1390 4228 4254 4290
= 1 4287
* 4251 1
* 863 70
= 4293 4294
spec 4136 5 4137
spec 4295 17 4296
subst 4292 4286 4271 4297 4290
subst 4273 4286 4280 4291 4298
subst 4273 4280 4274 4285 4299
subst 4273 4274 4216 4279 4300
= 4061 2083
refl 4068
law 4303
subst 4302 69 999 1003 4304
subst 4270 4271 4216 4301 4305
refl 4069
law 4307
subst 4269 4068 4216 4306 4308
subst 4074 4219 4217 4222 4309
subst 4074 4217 4076 4268 4310
subst 4074 4076 4071 4215 4311
mp 4072 4073 4312
intro 4313
mp 4066 4067 4314
intro 4315
mp 4060 836 4316
intro 4317
gen 4318
mp 440 836 4319
intro 4320
dne 4321
mp 4051 836 4322
intro 4323
gen 4324
mp 443 836 4325
intro 4326
dne 4327
mp 4043 836 4328
intro 4329
gen 4330
mp 493 836 4331
intro 4332
dne 4333
intro 4334
intro 4335
gen 4336
gen 4337
gen 4338
gen 4339
mp 500 4035 4340
intro 4341
spec 2199 1 836
= 470 468
spec 2187 5 836
+ 137 1382
= 1 4346
refl 468
law 4348
subst 4347 468 470 836 4349
mp 4344 4345 4350
intro 4351
mp 2189 4343 4352
intro 4353
mp 2201 836 4354
intro 4355
gen 4356
mp 473 836 4357
intro 4358
dne 4359
mp 2192 836 4360
intro 4361
gen 4362
mp 476 836 4363
intro 4364
dne 4365
intro 4366
gen 4367
gen 4368
gen 4369
mp 490 4342 4370
intro 4371
= 3739 4036
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
= 3924 4044
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
+ 863 2225
= 4387 4053
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
* 2709 5
+ 1247 4395
* 2709 1
+ 725 4397
= 4396 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
* 1247 143
+ 863 4406
= 4407 4053
imp 4408 89
all 4409
imp 4410 89
spec 4403 145 836
* 863 145
+ 725 4413
* 863 25
+ 137 4415
= 4414 4416
spec 4409 25 836
= 4407 1
+ 725 4077
+ 4420 2204
* 1247 137
+ 863 4422
* 1247 17
+ 4423 4424
= 4425 1
+ 433 4251
+ 4427 2204
+ 725 2714
+ 4429 4424
= 4430 1
+ 2205 4251
+ 725 4424
+ 4433 2714
= 4434 1
+ 4044 4251
+ 433 2225
+ 4437 2714
= 4438 1
+ 4230 137
+ 4107 4440
* 1247 145
+ 433 4442
= 1 4443
= 4443 1
+ 4107 4230
+ 137 4446
* 5 1247
* 122 1247
+ 4448 4449
+ 433 4450
= 4451 1
+ 137 4230
+ 4107 4453
+ 433 4449
+ 4448 4455
+ 4448 1
= 4456 4457
spec 4220 4230 4221
refl 4454
law 4460
subst 4458 4453 4440 4459 4461
+ 433 4457
+ 4448 2897
= 4463 4464
+ 725 8
+ 5 2902
= 4466 4467
all 4468
spec 34 137 836
spec 4469 4107 4470
spec 4465 4230 4471
subst 4452 4454 4441 4462 4472
= 4443 2897
= 4442 1
* 863 42
+ 5 122
* 1247 4477
= 4478 1
+ 2083 4251
+ 2225 2714
= 4481 1
+ 4107 4251
+ 4448 2714
= 4484 4457
* 1 1247
= 2227 4486
spec 66 863 836
spec 4487 17 4488
refl 4483
law 4490
subst 4485 4251 4230 4489 4491
+ 1 2714
= 4481 4493
spec 4487 1 4488
refl 4480
law 4496
subst 4494 2083 4107 4495 4497
subst 4482 4483 4446 4492 4498
* 1247 8
+ 2225 2227
= 4500 4501
* 2709 8
+ 4395 4397
= 4503 4504
all 4505
spec 74 863 836
spec 4506 1 4507
spec 4502 17 4508
subst 4479 4480 4446 4499 4509
= 4442 2227
+ 1 122
= 123 4512
spec 15 17 836
spec 4513 1 4514
refl 4415
law 4516
subst 4511 25 42 4515 4517
subst 4475 4476 4446 4510 4518
refl 4416
law 4520
subst 4474 4415 4446 4519 4521
subst 4445 4447 4441 4473 4522
subst 4444 4416 4441 4523 4521
+ 4107 137
+ 4525 4230
+ 4448 433
+ 4527 4449
= 4528 1
+ 4527 1
= 4530 4464
* 17 2709
+ 4532 5
+ 4533 1
+ 4532 8
= 4534 4535
all 4536
spec 23 4107 836
spec 4537 137 4538
spec 4531 4230 4539
subst 4529 4454 4441 4462 4540
+ 4525 4251
+ 4527 2714
= 4543 4530
refl 4542
law 4545
subst 4544 4251 4230 4489 4546
= 4438 4493
= 4437 1
+ 137 4107
spec 4220 4107 4221
= 4437 2897
refl 4044
law 4553
subst 4552 2083 4107 4495 4554
subst 4549 4550 4525 4551 4555
refl 4436
law 4557
subst 4548 4044 4525 4556 4558
subst 4439 4542 4526 4547 4559
subst 4439 4526 4441 4541 4560
subst 4439 4441 4416 4524 4561
= 4434 4493
refl 4432
law 4564
subst 4563 2205 4044 836 4565
subst 4435 4436 4416 4562 4566
+ 4230 433
+ 4116 4568
= 1 4434
+ 4116 433
+ 4571 4230
* 17 1247
+ 4573 725
+ 4574 4449
= 4575 1
+ 433 4230
+ 4116 4577
+ 725 4449
+ 4573 4579
+ 4573 1
= 4580 4581
+ 1 725
= 2902 4583
spec 15 433 836
spec 4584 4230 4585
refl 4578
law 4587
subst 4582 4577 4568 4586 4588
+ 4574 1
+ 4573 2902
= 4590 4591
* 122 2709
+ 4593 5
+ 4594 1
+ 4593 8
= 4595 4596
all 4597
spec 23 4116 836
spec 4598 433 4599
spec 4592 4230 4600
subst 4576 4578 4569 4589 4601
+ 4571 4251
+ 4574 2714
= 4604 4590
refl 4603
law 4606
subst 4605 4251 4230 4489 4607
= 4433 1
+ 433 4116
spec 4584 4116 4585
= 4433 2902
spec 4487 5 4488
refl 2205
law 4614
subst 4612 2204 4116 4613 4615
subst 4609 4610 4571 4611 4616
subst 4563 2205 4571 4617 4565
subst 4435 4603 4572 4608 4618
subst 4435 4572 4569 4602 4619
subst 4570 4432 4569 4620 4565
+ 4568 4116
+ 4449 725
+ 4623 4573
= 4624 1
+ 4230 4571
+ 4449 4581
+ 4449 1
+ 4573 4628
= 4627 4629
* 137 2709
+ 4631 8
+ 4631 1
+ 5 4633
= 4632 4634
all 4635
spec 34 4230 836
spec 4636 4116 4637
spec 4630 433 4638
+ 4230 4610
+ 725 4573
+ 4449 4641
= 4642 4628
refl 4640
law 4644
subst 4643 4610 4571 4611 4645
+ 4623 1
+ 4449 2902
= 4647 4648
+ 4631 5
+ 4650 1
= 4651 4632
all 4652
spec 23 4230 836
spec 4653 433 4654
spec 4649 4116 4655
subst 4625 4640 4626 4646 4656
subst 4625 4626 4569 4639 4657
+ 4568 2204
+ 4623 4424
= 4660 4647
refl 4659
law 4662
subst 4661 2204 4116 4613 4663
+ 1 4424
= 4430 4665
= 4429 1
= 4429 2902
refl 4427
law 4669
subst 4668 4251 4230 4489 4670
subst 4667 4577 4568 4586 4671
refl 4428
law 4673
subst 4666 4427 4568 4672 4674
subst 4431 4659 4622 4664 4675
subst 4431 4622 4569 4658 4676
subst 4431 4569 4432 4621 4677
subst 4431 4432 4416 4567 4678
= 4425 4665
refl 4421
law 4681
subst 4680 4420 4427 836 4682
subst 4426 4428 4416 4679 4683
+ 4157 725
+ 4116 4685
= 1 4425
+ 4685 4116
* 137 1247
+ 4689 863
+ 4690 4573
= 4691 1
+ 4116 725
+ 4157 4693
+ 4689 4581
+ 4689 1
+ 4573 4696
= 4695 4697
* 433 2709
+ 4699 8
+ 4699 1
+ 5 4701
= 4700 4702
all 4703
spec 34 4157 836
spec 4704 4116 4705
spec 4698 725 4706
+ 725 4116
+ 4157 4708
+ 863 4573
+ 4689 4710
= 4711 4696
+ 863 1
+ 1 863
= 4713 4714
spec 15 725 836
spec 4715 4116 4716
refl 4709
law 4718
subst 4712 4708 4693 4717 4719
+ 4690 1
+ 4689 4713
= 4721 4722
+ 4699 5
+ 4724 1
= 4725 4700
all 4726
spec 23 4157 836
spec 4727 725 4728
spec 4723 4116 4729
subst 4692 4709 4694 4720 4730
subst 4692 4694 4686 4707 4731
+ 4685 2204
+ 4690 4424
= 4734 4721
refl 4733
law 4736
subst 4735 2204 4116 4613 4737
= 4423 1
+ 725 4157
spec 4715 4157 4716
= 4423 4713
spec 4487 122 4488
refl 4420
law 4744
subst 4742 4077 4157 4743 4745
subst 4739 4740 4685 4741 4746
subst 4680 4420 4685 4747 4682
subst 4426 4733 4688 4738 4748
subst 4426 4688 4686 4732 4749
subst 4687 4421 4686 4750 4682
+ 4116 4157
+ 725 4752
+ 4573 4689
+ 863 4754
= 4755 1
+ 4116 4740
+ 863 4689
+ 4573 4758
= 4759 4581
refl 4757
law 4761
subst 4760 4740 4685 4741 4762
+ 863 4581
+ 4573 4713
= 4764 4765
+ 1247 8
+ 1247 1
+ 5 4768
= 4767 4769
all 4770
spec 34 725 836
spec 4771 4116 4772
spec 4766 4157 4773
subst 4756 4757 4686 4763 4774
= 4407 4713
= 4406 1
* 863 4477
+ 17 137
* 1247 4779
= 4780 1
+ 2204 4077
+ 4424 4422
= 4783 1
+ 4116 4077
+ 4573 4422
= 4786 4581
refl 4785
law 4788
subst 4787 4077 4157 4743 4789
+ 1 4422
= 4783 4791
refl 4782
law 4793
subst 4792 2204 4116 4613 4794
subst 4784 4785 4752 4790 4795
* 1247 25
+ 4424 2227
= 4797 4798
spec 4506 5 4507
spec 4799 122 4800
subst 4781 4782 4752 4796 4801
= 4406 2227
spec 4096 5 4097
refl 4413
law 4805
subst 4803 145 4477 4804 4806
subst 4777 4778 4752 4802 4807
refl 4414
law 4809
subst 4776 4413 4752 4808 4810
subst 4419 4753 4686 4775 4811
subst 4419 4686 4421 4751 4812
subst 4419 4421 4416 4684 4813
mp 4417 4418 4814
intro 4815
mp 4411 4412 4816
intro 4817
mp 4405 836 4818
intro 4819
gen 4820
mp 4047 836 4821
intro 4822
dne 4823
mp 4394 836 4824
intro 4825
gen 4826
mp 4050 836 4827
intro 4828
dne 4829
mp 4386 836 4830
intro 4831
gen 4832
mp 440 836 4833
intro 4834
dne 4835
mp 4379 836 4836
intro 4837
gen 4838
mp 443 836 4839
intro 4840
dne 4841
intro 4842
intro 4843
gen 4844
gen 4845
gen 4846
gen 4847
mp 466 4372 4848
intro 4849
+ 122 156
= 469 4851
imp 4852 89
all 4853
imp 4854 89
= 469 156
imp 4856 89
all 4857
imp 4858 89
+ 137 5
= 436 4860
imp 4861 89
all 4862
imp 4863 89
= 436 137
imp 4865 89
all 4866
imp 4867 89
imp 4864 4868
imp 943 4869
= 2040 5
imp 4871 89
all 4872
imp 4873 89
= 2040 18
imp 4875 89
all 4876
imp 4877 89
= 2040 17
imp 4879 89
all 4880
imp 4881 89
imp 4878 4882
imp 4874 4883
all 4884
spec 415 122 836
spec 4885 17 4886
spec 4870 158 4887
= 158 158
spec 4857 5 836
refl 158
law 4891
mp 4889 4890 4892
intro 4893
mp 4859 4888 4894
= 316 417
spec 4853 1 836
= 467 1
= 1 4851
refl 417
law 4900
subst 4899 417 418 836 4901
+ 0 467
= 1 4903
= 4903 1
+ 0 1000
spec 3 1000 836
= 4903 2
refl 418
law 4909
subst 4908 316 1000 1677 4910
subst 4905 4906 1000 4907 4911
subst 4904 418 1000 4912 4910
subst 4898 1000 418 4913 1677
subst 4898 418 417 4902 4914
mp 4896 4897 4915
intro 4916
mp 4855 4895 4917
mp 494 836 4918
intro 4919
gen 4920
mp 421 836 4921
intro 4922
dne 4923
mp 398 836 4924
intro 4925
gen 4926
mp 424 836 4927
intro 4928
dne 4929
intro 4930
gen 4931
gen 4932
mp 432 4850 4933
intro 4934
+ 5 17
= 316 4936
imp 4937 89
all 4938
imp 4939 89
= 469 18
imp 4941 89
all 4942
imp 4943 89
imp 4944 1319
imp 1749 4945
= 436 18
imp 4947 89
all 4948
imp 4949 89
imp 4950 943
imp 1325 4951
all 4952
spec 410 17 836
spec 4953 1 4954
spec 4946 5 4955
mp 406 4956 836
spec 2497 1 2498
subst 1319 8 13 4958 836
mp 4940 4957 4959
intro 4960
intro 4961
gen 4962
gen 4963
gen 4964
mp 416 4935 4965
intro 4966
+ 122 17
= 469 4968
imp 4969 89
all 4970
+ 137 122
+ 4972 1
= 4973 137
imp 4974 89
all 4975
imp 4976 89
spec 102 137 836
subst 4874 0 17 3625 4978
intro 4979
= 123 0
imp 4981 89
all 4982
imp 4983 89
spec 244 17 836
+ 122 137
+ 4986 1
+ 0 137
= 4987 4988
imp 4989 89
all 4990
imp 4991 89
+ 4860 1
+ 0 5
= 4993 4994
imp 4995 89
all 4996
imp 4997 89
= 138 0
imp 4999 89
all 5000
imp 5001 89
imp 4998 5002
+ 433 5
+ 5004 1
= 5005 18
imp 5006 89
all 5007
imp 5008 89
= 2897 17
imp 5010 89
all 5011
imp 5012 89
imp 5009 5013
all 5014
spec 176 17 836
spec 5015 0 5016
spec 5003 122 5017
= 4973 4988
imp 5019 89
all 5020
imp 5021 89
= 4987 4972
imp 5023 89
all 5024
imp 5025 89
+ 137 433
+ 5027 1
+ 433 137
= 5028 5029
imp 5030 89
all 5031
imp 5032 89
+ 5029 1
= 5034 5
imp 5035 89
all 5036
imp 5037 89
= 5028 5
imp 5039 89
all 5040
imp 5041 89
imp 5038 5042
imp 5033 5043
+ 0 122
+ 433 725
+ 5046 1
= 5047 17
imp 5048 89
all 5049
imp 5050 89
= 5047 5
imp 5052 89
all 5053
imp 5054 89
imp 118 5055
imp 5051 5056
all 5057
+ 17 122
spec 135 5059 836
spec 5058 4968 5060
spec 5044 5045 5061
= 5059 4968
= 4986 1
imp 5064 5042
spec 120 5059 836
spec 5065 4968 5066
= 1 4972
spec 4096 17 4097
refl 4968
law 5070
subst 5068 4968 5059 5069 5071
mp 5063 5067 5072
mp 5026 5062 5073
= 138 4988
imp 5075 89
all 5076
imp 5077 89
= 5034 433
imp 5079 89
all 5080
imp 5081 89
= 2897 5
imp 5083 89
all 5084
imp 5085 89
imp 5086 5038
imp 5082 5087
+ 725 433
+ 5089 1
= 5090 17
imp 5091 89
all 5092
imp 5093 89
= 5090 5
imp 5095 89
all 5096
imp 5097 89
imp 118 5098
imp 5094 5099
all 5100
spec 135 4968 836
spec 5101 122 5102
spec 5088 5045 5103
mp 4977 5104 836
= 122 5045
= 137 1
imp 5107 5086
spec 120 122 836
spec 5108 5045 5109
= 1 4988
spec 3 122 836
refl 5045
law 5113
subst 5111 5045 122 5112 5114
mp 5106 5110 5115
mp 5078 5105 5116
mp 5022 5074 5117
mp 4992 5018 5118
mp 4984 4985 5119
mp 309 4980 5120
intro 5121
= 2647 137
imp 5123 89
all 5124
imp 5125 89
= 4973 434
imp 5127 89
all 5128
imp 5129 89
= 5034 871
imp 5131 89
all 5132
imp 5133 89
+ 871 1
= 5135 5
imp 5136 89
all 5137
imp 5138 89
imp 5139 5038
imp 5134 5140
spec 5101 469 5102
spec 5141 122 5142
= 4968 469
= 4972 1
imp 5145 5038
spec 120 4968 836
spec 5146 469 5147
= 1 434
refl 469
law 5150
subst 5149 469 4968 836 5151
mp 5144 5148 5152
mp 5130 5143 5153
= 2425 137
imp 5155 89
all 5156
imp 5157 89
= 2647 1382
imp 5159 89
all 5160
imp 5161 89
* 725 122
= 5135 5163
imp 5164 89
all 5165
imp 5166 89
+ 5163 1
= 5168 5
imp 5169 89
all 5170
imp 5171 89
imp 5172 5139
imp 5167 5173
+ 4077 1
= 5175 17
imp 5176 89
all 5177
imp 5178 89
= 5175 5
imp 5180 89
all 5181
imp 5182 89
imp 118 5183
imp 5179 5184
all 5185
spec 135 469 836
spec 5186 467 5187
spec 5174 122 5188
= 2897 433
imp 5190 89
all 5191
imp 5192 89
= 2902 725
imp 5194 89
all 5195
imp 5196 89
= 5135 1390
imp 5198 89
all 5199
imp 5200 89
imp 118 5201
imp 5197 5202
= 4713 863
imp 5204 89
all 5205
imp 5206 89
+ 4251 1
= 5208 2204
imp 5209 89
all 5210
imp 5211 89
imp 118 5212
imp 5207 5213
all 5214
= 4768 122
imp 5216 89
all 5217
imp 5218 89
+ 4424 1
= 5220 158
imp 5221 89
all 5222
imp 5223 89
imp 118 5224
imp 5219 5225
all 5226
all 5227
spec 167 137 836
spec 5228 137 5229
spec 5215 1 5230
spec 5203 5 5231
spec 107 137 836
mp 5193 5232 5233
mp 214 5234 3488
mp 5162 5189 5235
= 467 122
= 1382 1
imp 5238 5172
spec 120 467 836
spec 5239 122 5240
mp 5237 5241 836
mp 5158 5236 5242
mp 5126 5154 5243
mp 4977 5122 5244
mp 1753 836 5245
intro 5246
= 2040 137
imp 5248 89
all 5249
imp 5250 89
spec 5249 1 836
= 2185 4972
+ 1 1390
= 5254 3034
= 1390 137
imp 5255 5256
+ 1 4251
= 5258 13
= 4251 5
imp 5259 5260
all 5261
spec 46 436 836
spec 5262 122 5263
spec 5257 137 5264
= 3739 1
+ 1382 436
+ 5163 1390
= 5268 1
* 433 25
* 725 145
= 5271 1
= 5271 2040
refl 5270
law 5274
subst 5273 25 5 836 5275
subst 5272 434 4972 836 5276
= 1 5271
* 725 123
+ 5163 2040
= 5279 5280
* 863 8
+ 2204 2083
= 5282 5283
all 5284
spec 74 433 836
spec 5285 17 5286
spec 5281 1 5287
subst 5278 5270 5267 5288 5275
subst 5269 5270 4972 5277 5289
= 3739 5254
= 1 5163
refl 1382
law 5293
subst 5292 1382 137 836 5294
refl 2185
law 5296
subst 5291 137 1382 5295 5297
subst 5266 5267 4972 5290 5298
mp 5253 5265 5299
mp 1750 5252 5300
intro 5301
mp 5251 836 5302
intro 5303
gen 5304
mp 117 836 5305
intro 5306
dne 5307
mp 1753 836 5308
intro 5309
mp 210 5247 5310
intro 5311
dne 5312
mp 1753 836 5313
intro 5314
gen 5315
mp 4971 836 5316
intro 5317
dne 5318
mp 1749 836 5319
intro 5320
gen 5321
mp 397 836 5322
intro 5323
dne 5324
intro 5325
intro 5326
gen 5327
gen 5328
gen 5329
mp 411 4967 5330
intro 5331
mp 378 836 836
intro 5333
intro 5334
mp 380 836 5335
intro 5336
dne 5337
mp 249 836 836
intro 5339
intro 5340
mp 377 5338 5341
intro 5342
dne 5343
mp 249 836 5344
mp 380 836 3790
intro 5346
dne 5347
mp 368 836 5348
imp 372 368
imp 507 5350
all 5351
imp 5352 89
imp 891 5353
imp 5354 89
imp 5355 89
imp 1129 5356
mp 5355 836 836
intro 5358
intro 5359
mp 5357 836 5360
intro 5361
dne 5362
mp 5352 836 836
intro 5364
intro 5365
mp 5354 5363 5366
intro 5367
dne 5368
spec 5351 1 5369
mp 372 5370 836
mp 368 5371 836
intro 5372
intro 5373
gen 5374
mp 384 5349 5375
intro 5376
mp 387 5345 5377
intro 5378
intro 5379
gen 5380
gen 5381
gen 5382
mp 394 5332 5383
intro 5384
+ 17 51
+ 5386 1
+ 5 51
= 5387 5388
imp 5389 89
all 5390
imp 5391 89
= 4993 18
imp 5393 89
all 5394
imp 5395 89
= 138 17
imp 5397 89
all 5398
imp 5399 89
imp 5396 5400
all 5401
spec 176 5 836
spec 5402 1 5403
spec 174 51 5404
= 179 5388
imp 5406 89
all 5407
imp 5408 89
= 5387 178
imp 5410 89
all 5411
imp 5412 89
+ 122 51
+ 5414 1
= 5415 272
imp 5416 89
all 5417
imp 5418 89
= 5415 5
imp 5420 89
all 5421
imp 5422 89
imp 1945 5423
imp 5419 5424
+ 1 51
+ 137 51
+ 5427 1
= 5428 17
imp 5429 89
all 5430
imp 5431 89
= 5428 5
imp 5433 89
all 5434
imp 5435 89
imp 118 5436
imp 5432 5437
all 5438
spec 135 5388 836
spec 5439 6 5440
spec 5425 5426 5441
= 5388 6
= 5386 1
imp 5444 5423
spec 120 5388 836
spec 5445 6 5446
+ 51 5
= 1 178
= 178 1
spec 2497 51 2498
= 1 5386
s 4012
+ 17 0
s 5454
= 5455 203
refl 5453
law 5457
subst 5456 4012 5 4014 5458
addS 5 0
law 5460
subst 5444 5453 6 5459 5461
refl 5388
law 5463
subst 5452 5388 6 5462 5464
subst 5450 5388 5448 5451 5465
refl 6
law 5467
subst 5449 6 5448 5466 5468
subst 5444 5448 6 5469 5451
mp 5443 5447 5470
mp 5413 5442 5471
= 7 5388
imp 5473 89
all 5474
imp 5475 89
imp 196 1945
imp 2919 5477
= 568 17
imp 5479 89
all 5480
imp 5481 89
imp 118 2852
imp 5482 5483
all 5484
spec 135 6 836
spec 5485 203 5486
spec 5478 5426 5487
mp 183 5488 836
= 203 5426
= 6 1
imp 5491 196
spec 120 203 836
spec 5492 5426 5493
= 1 5388
spec 15 1 836
spec 14 51 5496
refl 5426
law 5498
subst 5495 5426 260 5497 5499
= 5388 1
+ 1 0
s 5502
= 5453 203
add0 1
law 5505
refl 5503
law 5507
subst 5504 5502 1 5506 5508
addS 1 0
law 5510
subst 5501 5503 203 5509 5511
subst 5495 5426 203 5512 5499
subst 5491 5426 260 5497 5513
subst 5491 260 5426 5500 5514
mp 5490 5494 5515
mp 5476 5489 5516
mp 5409 5472 5517
mp 5392 5405 5518
intro 5519
gen 5520
gen 5521
mp 364 5385 5522
intro 5523
imp 328 89
all 5525
imp 5526 89
imp 2417 89
all 5528
imp 5529 89
spec 5528 1 836
imp 541 2417
imp 608 2449
all 5533
imp 2545 2476
all 5535
all 5536
spec 332 122 836
spec 5537 17 5538
spec 5534 5 5539
spec 5532 1 5540
mp 299 5541 836
mp 328 5531 5542
intro 5543
mp 5530 836 5544
intro 5545
gen 5546
mp 301 836 5547
intro 5548
dne 5549
mp 5527 836 5550
intro 5551
gen 5552
mp 304 3525 5553
intro 5554
dne 5555
mp 359 836 5556
intro 5557
= 5 5
imp 201 5559
+ 59 17
= 5561 17
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 196 5566
imp 5567 89
imp 264 5568
imp 5569 89
imp 5560 5570
imp 5571 89
spec 357 5 836
intro 1499
mp 5560 836 5574
mp 5569 5575 3592
intro 5576
mp 5572 5573 5577
intro 5578
mp 359 836 5579
intro 5580
mp 202 5558 5581
intro 5582
dne 5583
gen 5584
gen 5585
mp 361 5524 5586
intro 5587
mp 311 836 3629
mp 294 836 3620
spec 319 5 836
mp 298 836 2560
intro 5592
dne 5593
mp 296 5591 5594
intro 5595
mp 321 5590 5596
intro 5597
intro 5598
mp 325 5589 5599
intro 5600
intro 5601
gen 5602
gen 5603
gen 5604
gen 5605
mp 333 5588 5606
intro 5607
spec 265 1 836
mp 264 5609 836
imp 2320 89
all 5611
imp 5612 89
imp 2333 89
all 5614
imp 5615 89
subst 335 5 203 836 1499
= 7 178
imp 5618 89
all 5619
imp 5620 89
+ 2935 5
= 5622 137
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
imp 5629 89
all 5630
spec 289 1 836
spec 288 17 5632
+ 2947 1
= 5634 433
imp 5635 89
imp 1925 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
= 7 569
imp 5645 89
all 5646
imp 5647 89
+ 574 1
= 5649 725
imp 5650 89
imp 5648 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
spec 5657 1 836
= 179 272
imp 5661 89
all 5662
imp 5663 89
imp 5664 5624
imp 5665 89
spec 5639 5 836
mp 5664 836 836
mp 5623 5668 836
intro 5669
mp 5666 5667 5670
intro 5671
mp 5641 5660 5672
intro 5673
mp 5659 836 5674
intro 5675
gen 5676
mp 5625 836 5677
intro 5678
dne 5679
intro 5680
mp 5626 836 836
intro 5682
intro 5683
mp 5628 836 5684
intro 5685
dne 5686
mp 5626 5681 5687
intro 5688
mp 5621 836 836
intro 5690
intro 5691
mp 5628 836 5692
intro 5693
dne 5694
mp 5621 5689 5695
intro 5696
mp 5629 5697 836
mp 5644 836 5698
intro 5699
gen 5700
mp 5631 5633 5701
intro 5702
dne 5703
subst 5616 203 5 5617 5704
mp 5613 836 5705
intro 5706
gen 5707
mp 206 5610 5708
intro 5709
dne 5710
intro 5711
gen 5712
gen 5713
mp 308 5608 5714
intro 5715
= 278 178
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 276 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 288 5726
all 5727
= 5622 0
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5621 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
ind 288
+ 58 0
= 5740 0
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 270 5745
imp 5746 89
spec 5736 0 836
spec 270 1 836
mp 270 836 5749
* 203 0
+ 5751 0
= 5752 0
spec 5742 0 836
* 6 0
+ 5755 0
= 5756 1
mul0 203
law 5758
add0 5751
law 5760
subst 5757 5751 0 5759 5761
mp 5753 5754 5762
intro 5763
mp 5744 5750 5764
intro 5765
mp 5747 5748 5766
intro 5767
mp 5738 5739 5768
+ 577 5
= 5770 272
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 1925 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
mp 282 836 836
intro 5781
intro 5782
mp 284 836 5783
intro 5784
dne 5785
* 569 1
+ 5787 5
= 5788 567
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5648 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
= 6 272
imp 5799 89
s 178
+ 5801 1
= 5802 567
imp 5803 89
all 5804
imp 5805 89
+ 577 178
= 5807 272
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5806 5812
imp 5813 89
spec 5796 6 836
= 179 567
imp 5816 89
all 5817
imp 5818 89
imp 5450 89
s 272
+ 5821 1
= 5822 5
imp 5823 89
all 5824
imp 5825 89
imp 5820 5826
imp 1945 5827
spec 220 6 836
spec 5828 272 5829
mp 5819 5830 836
mp 5800 5831 836
mp 5806 836 5832
+ 277 6
= 5834 178
spec 5809 1 836
+ 574 178
= 5837 1
s 278
+ 574 17
s 5840
= 5841 203
refl 5839
law 5843
subst 5842 278 17 836 5844
addS 277 5
law 5846
subst 5838 5839 178 5845 5847
mp 5835 5836 5848
intro 5849
mp 5811 5833 5850
intro 5851
mp 5814 5815 5852
intro 5853
mp 5798 836 5854
intro 5855
+ 577 0
= 5857 272
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 2848 5862
imp 5863 89
spec 5796 0 836
spec 270 122 836
mp 2848 836 5866
* 272 203
+ 5868 0
= 5869 178
spec 5859 203 836
+ 3367 0
= 5872 1
+ 277 272
= 3210 1
+ 64 1
+ 64 178
= 5876 5877
= 1 567
subst 5449 6 272 836 5468
refl 272
law 5881
subst 5879 272 6 5880 5882
+ 58 6
refl 5884
law 5885
subst 5878 6 272 5883 5886
subst 5875 5834 178 5848 5887
mulS 272 1
law 5889
add0 5868
law 5891
subst 5873 5868 5874 5890 5892
subst 5873 5874 178 5888 5893
mp 5870 5871 5894
intro 5895
mp 5861 5867 5896
intro 5897
mp 5864 5865 5898
intro 5899
mp 5798 836 5900
intro 5901
mp 5800 5856 5902
intro 5903
dne 5904
mp 5798 836 5905
intro 5906
gen 5907
mp 281 5786 5908
intro 5909
dne 5910
intro 5911
mp 276 836 836
intro 5913
intro 5914
mp 284 836 5915
intro 5916
dne 5917
mp 276 5912 5918
mp 5780 836 5919
intro 5920
gen 5921
mp 287 836 5922
intro 5923
dne 5924
intro 5925
gen 5926
mp 5728 5769 5927
gen 5928
mp 290 5716 5929
intro 5930
gen 3616
mp 271 5931 5932
intro 5933
spec 208 1 836
mp 202 5935 3590
intro 5936
gen 5937
mp 266 5934 5938
intro 5939
mp 102 836 1506
spec 92 1 836
mp 92 836 5942
intro 836
intro 5944
gen 5945
mp 252 5943 5946
intro 5947
mp 255 5941 5948
intro 5949
gen 5950
mp 259 5940 5951
intro 5952
spec 224 1 836
spec 223 0 5954
mp 243 5955 836
mp 112 5956 3519
intro 5957
gen 5958
mp 245 5953 5959
intro 5960
imp 127 89
= 231 230
= 123 137
imp 5964 89
all 5965
imp 5966 89
= 230 1533
imp 5968 2001
imp 5967 5969
= 1533 231
imp 5971 609
imp 5400 5972
all 5973
spec 236 5 836
spec 5974 17 5975
spec 5970 1 5976
imp 1935 89
imp 5978 1908
spec 216 17 836
spec 5979 5 5980
mp 5962 5981 836
mp 687 5977 5982
* 122 6
= 1 5984
refl 230
law 5986
subst 5985 230 231 836 5987
mp 5963 5983 5988
subst 335 5 17 5989 1499
mp 37 836 5990
intro 5991
= 1533 230
= 122 17
imp 5993 5994
imp 142 5995
* 137 203
= 5997 231
imp 5998 2652
imp 5013 5999
all 6000
spec 236 17 836
spec 6001 5 6002
spec 5996 1 6003
mp 127 6004 836
mp 232 6005 836
mp 37 836 6006
intro 6007
mp 5962 5992 6008
intro 6009
dne 6010
intro 6011
gen 6012
gen 6013
gen 6014
mp 240 5961 6015
intro 6016
* 1 6
= 6018 0
= 137 138
+ 137 0
= 1 6021
refl 2364
law 6023
subst 6022 2364 122 2366 6024
subst 6020 0 1 3588 6025
subst 5107 123 17 836 6026
intro 6027
= 5876 0
+ 999 1
= 6030 0
imp 6031 201
spec 228 64 836
spec 6032 1 6033
+ 999 5
= 6035 1
* 5 178
= 1 6037
mulS 1 5
law 6039
refl 6018
law 6041
subst 6038 6018 5876 6040 6042
subst 6036 6018 0 836 6043
mp 6029 6034 6044
mp 201 6028 6045
intro 6046
+ 5984 6018
+ 5984 0
= 6048 6049
+ 1 6037
= 6051 5502
= 6037 0
imp 6052 6053
* 17 272
+ 1 6055
= 6056 13
= 6055 5
imp 6057 6058
all 6059
spec 46 6018 836
spec 6060 0 6061
spec 6054 5984 6062
* 137 178
+ 6064 6037
= 6065 1
* 123 6
* 4860 178
= 6068 1
* 17 6
* 122 178
= 6071 1
+ 6064 0
= 1 6073
add0 5984
law 6075
refl 6049
law 6077
subst 6074 6049 5984 6076 6078
= 1 6064
refl 5984
law 6081
subst 6080 5984 6070 836 6082
subst 6072 5984 6049 6079 6083
* 1 178
= 6068 6085
refl 6067
law 6087
subst 6086 123 17 836 6088
subst 6069 6070 6049 6084 6089
+ 1264 122
+ 64 6091
+ 1 6092
= 1 6068
* 4512 5448
+ 5 137
+ 51 17
* 6096 6097
= 6098 1
+ 1 64
+ 6100 6091
+ 5 999
+ 6102 1
+ 5 6030
= 6103 6104
spec 23 1 836
spec 22 64 6106
spec 6105 6091 6107
* 1 5448
* 122 5448
+ 6109 6110
* 5 6097
* 137 6097
+ 6112 6113
= 6114 1
+ 6100 6110
+ 6102 6113
= 6117 6103
= 6113 1
+ 122 1264
spec 4096 1264 4097
* 122 51
+ 6122 158
+ 1059 156
= 6124 1
+ 122 158
+ 137 156
= 6127 138
refl 6126
law 6129
subst 6128 158 1264 1582 6130
+ 1 156
= 6124 6132
spec 53 122 836
refl 6123
law 6135
subst 6133 6122 122 6134 6136
subst 6125 6126 6120 6131 6137
* 137 260
+ 1059 469
= 6139 6140
* 433 8
+ 434 436
= 6142 6143
all 6144
spec 74 122 836
spec 6145 51 6146
spec 6141 5 6147
subst 6119 6123 6120 6138 6148
subst 6119 6120 6091 6121 6149
refl 6116
law 6151
subst 6118 6110 6091 6150 6152
+ 1 6113
= 6114 6154
= 6112 1
+ 52 64
* 5 51
+ 6158 999
+ 1 999
= 6159 6160
spec 53 1 836
refl 6157
law 6163
subst 6161 52 1 6162 6164
* 5 260
+ 6158 59
= 6166 6167
spec 74 1 836
spec 73 51 6169
spec 6168 5 6170
subst 6156 6157 6100 6165 6171
refl 6111
law 6173
subst 6155 6109 6100 6172 6174
subst 6115 6116 6101 6153 6175
* 6096 1
+ 59 469
= 6177 6178
spec 80 1 836
spec 79 122 6180
spec 6179 5448 6181
subst 6099 6111 6101 6176 6182
subst 6099 6101 6093 6108 6183
* 4512 6
* 6096 178
= 6186 6177
refl 6185
law 6188
subst 6187 6 5448 5466 6189
spec 4096 1 4097
subst 6086 123 4512 6191 6088
subst 6069 6185 6095 6190 6192
subst 6069 6095 6093 6184 6193
subst 6094 6067 6093 6194 6088
+ 6091 6100
+ 744 137
+ 6197 6102
= 6198 1
+ 64 122
+ 1 6200
+ 1264 6201
+ 999 137
+ 5 6203
+ 744 6204
= 6205 1
+ 1264 6200
+ 1 6207
+ 744 6203
+ 5 6209
= 6210 8
+ 744 6030
+ 744 1
+ 999 6213
= 6212 6214
+ 1221 8
+ 1221 1
+ 5 6217
= 6216 6218
all 6219
spec 34 1264 836
spec 6220 64 6221
spec 6215 122 6222
refl 6208
law 6224
subst 6211 6207 6092 6223 6225
+ 744 8
+ 5 6213
= 6227 6228
spec 6220 1 6221
spec 6229 6200 6230
subst 6206 6208 6093 6226 6231
+ 122 6100
+ 1264 6233
+ 137 6102
+ 744 6235
= 6236 6213
= 6235 1
+ 122 64
+ 1 6239
+ 137 999
+ 5 6241
= 6242 8
spec 4096 64 4097
refl 6240
law 6245
subst 6243 6239 6200 6244 6246
+ 137 8
+ 5 138
= 6248 6249
+ 433 8
+ 5 2897
= 6251 6252
all 6253
spec 34 122 836
spec 6254 1 6255
spec 6250 64 6256
subst 6238 6240 6201 6247 6257
refl 6234
law 6259
subst 6237 6233 6201 6258 6260
+ 6197 1
+ 744 138
= 6262 6263
+ 1221 5
+ 6265 1
= 6266 6216
all 6267
spec 23 1264 836
spec 6268 122 6269
spec 6264 6100 6270
subst 6199 6234 6202 6261 6271
subst 6199 6202 6093 6232 6272
+ 6091 6018
+ 6197 6037
= 6275 6262
= 6037 1
= 6037 59
subst 6278 6 5448 5466 6042
subst 6277 6109 6100 6172 6279
refl 6274
law 6281
subst 6276 6018 6100 6280 6282
= 6065 6051
= 6064 1
= 6064 469
subst 6286 6 5448 5466 6082
subst 6285 6110 6091 6150 6287
refl 6048
law 6289
subst 6284 5984 6091 6288 6290
subst 6066 6274 6196 6283 6291
subst 6066 6196 6093 6273 6292
subst 6066 6093 6067 6195 6293
subst 6066 6067 6049 6090 6294
mp 6050 6063 6295
mp 6019 6047 6296
mp 5994 836 6297
intro 6298
gen 6299
mp 126 836 6300
intro 6301
dne 6302
intro 6303
intro 6304
gen 6305
gen 6306
gen 6307
mp 237 6017 6308
intro 6309
+ 5 203
= 6311 0
= 203 0
imp 6312 6313
imp 227 6314
all 6315
= 5502 0
imp 6317 3566
ind 227
mp 6318 6319 3582
= 9 0
nz 8
law 6322
s 18
= 6324 1
+ 17 6
= 1 6326
addS 5 1
law 6328
refl 6311
law 6330
subst 6327 6311 9 6329 6331
subst 6325 6311 0 836 6332
mp 6321 6323 6333
intro 6334
dne 6335
intro 6336
intro 6337
gen 6338
mp 6316 6320 6339
gen 6340
mp 229 6310 6341
intro 6342
= 179 17
imp 6344 89
all 6345
imp 6346 89
spec 191 5 836
spec 5485 1 5486
spec 1947 5 6349
imp 611 1945
imp 131 6351
spec 220 5 836
spec 6352 1 6353
mp 118 6354 836
mp 197 6355 836
mp 196 6350 6356
mp 214 6357 836
mp 6347 6348 6358
intro 6359
dne 6360
intro 6361
intro 6362
gen 6363
gen 6364
mp 225 6343 6365
intro 6366
mp 202 5935 836
= 568 122
imp 6369 89
all 6370
imp 6371 89
spec 6370 1 836
+ 567 5
= 6374 1
= 1 143
refl 145
law 6377
subst 6376 145 17 836 6378
subst 310 17 145 6379 3624
= 6374 138
+ 51 4512
+ 122 203
+ 137 6
= 1 6384
= 6384 1
+ 122 260
+ 137 5448
= 6388 1
+ 51 123
+ 51 4860
= 6391 260
refl 6390
law 6393
subst 6392 123 4512 6191 6394
+ 137 260
+ 51 138
= 6396 6397
spec 6254 51 6255
spec 6398 1 6399
subst 6389 6390 6382 6395 6400
= 6384 138
refl 6383
law 6403
subst 6402 203 260 5514 6404
subst 6386 6387 6382 6401 6405
subst 6385 6383 6382 6406 6404
+ 51 122
+ 6408 1
+ 51 137
+ 6410 5
= 6411 1
+ 6410 1
= 6413 6397
+ 5448 1
+ 51 8
= 6415 6416
all 6417
spec 23 51 836
spec 6418 122 6419
spec 6414 1 6420
subst 6412 6390 6382 6395 6421
= 6374 13
= 567 1
spec 4096 51 4097
= 1 5427
= 5427 1
s 2364
s 6021
= 6429 203
refl 6428
law 6431
subst 6430 2364 122 2366 6432
addS 122 0
law 6434
subst 6427 6428 272 6433 6435
refl 5414
law 6437
subst 6426 5414 272 6436 6438
subst 6424 5414 6408 6425 6439
refl 589
law 6441
subst 6423 272 6408 6440 6442
subst 6375 6409 6382 6422 6443
subst 6375 6382 6383 6407 6444
subst 6381 203 5 5617 6445
subst 6375 145 17 6380 6446
mp 1938 6373 6447
intro 6448
mp 6372 836 6449
intro 6450
gen 6451
mp 206 6368 6452
intro 6453
dne 6454
mp 1941 836 6455
intro 6456
= 122 123
= 1 2364
add0 17
law 6460
refl 5454
law 6462
subst 6459 5454 17 6461 6463
subst 6458 0 1 3588 6464
subst 2626 25 5 836 6465
mp 37 836 6466
intro 6467
dne 6468
mp 1941 836 6469
intro 6470
mp 202 6457 6471
intro 6472
dne 6473
mp 1941 836 6474
intro 6475
gen 6476
mp 117 836 6477
intro 6478
dne 6479
intro 6480
intro 6481
gen 6482
gen 6483
mp 221 6367 6484
intro 6485
imp 196 89
= 8 178
imp 6488 89
all 6489
imp 6490 89
imp 6487 6491
all 6492
imp 216 6493
all 6494
imp 112 89
imp 6496 243
all 6497
ind 216
mp 112 836 3519
intro 6500
dne 6501
intro 6502
gen 6503
mp 6498 6499 6504
= 8 567
imp 6506 89
all 6507
imp 6508 89
spec 185 1 836
spec 184 17 6510
spec 5979 1 836
imp 1935 2880
spec 185 17 836
spec 6513 1 6514
mp 131 6515 836
subst 2852 203 5 5617 6516
mp 1941 836 6517
intro 6518
mp 3480 6512 6519
mp 3484 6511 6520
subst 6509 203 5 5617 6521
mp 1836 836 6522
intro 6523
gen 6524
mp 206 6368 6525
intro 6526
dne 6527
mp 6491 836 6528
intro 6529
= 8 272
imp 6531 89
all 6532
imp 6533 89
spec 112 6 836
subst 6534 0 1 3588 6535
mp 6491 836 6536
intro 6537
mp 202 6530 6538
intro 6539
dne 6540
intro 6541
gen 6542
intro 6543
gen 6544
mp 6495 6505 6545
mp 217 6486 6546
intro 6547
imp 6313 89
= 6 203
imp 6550 89
all 6551
imp 6552 89
imp 6549 6553
imp 208 6554
all 6555
imp 3566 89
= 0 203
imp 6558 89
all 6559
imp 6560 89
imp 6557 6561
ind 208
mp 3566 836 1973
intro 6564
dne 6565
intro 6566
mp 6562 6563 6567
= 203 203
spec 6551 1 836
refl 203
law 6571
mp 6569 6570 6572
intro 6573
intro 6574
intro 6575
gen 6576
mp 6556 6568 6577
mp 209 6548 6578
intro 6579
mp 196 6350 836
spec 120 1 836
spec 119 5 6582
subst 335 5 1 836 1499
mp 1883 6583 6584
mp 214 6581 6585
mp 6347 6348 6586
intro 6587
intro 6588
gen 6589
gen 6590
mp 200 6580 6591
intro 6592
nz 1
law 6594
= 6311 4012
+ 1 6
= 6597 5502
= 6 0
imp 6598 6599
+ 1 178
= 6601 13
= 178 5
imp 6602 6603
all 6604
spec 46 203 836
spec 6605 0 6606
spec 6600 5 6607
= 6326 1
+ 178 5
= 6610 1
= 1 5454
refl 4012
law 6613
subst 6612 4012 5 4014 6614
subst 6611 5 4012 6615 836
+ 51 13
= 1 6610
+ 6097 5
= 6619 1
+ 51 18
= 6621 260
refl 6416
law 6623
subst 6622 8 13 4958 6624
+ 6097 1
+ 51 25
= 6626 6627
spec 6418 5 6419
spec 6628 1 6629
subst 6620 6416 6617 6625 6630
= 6610 13
refl 7
law 6633
subst 6632 6 5448 5466 6634
subst 6611 6415 6617 6631 6635
subst 6618 7 6617 6636 6634
+ 5 260
+ 17 5448
= 6639 1
+ 17 260
= 6641 6627
+ 122 8
+ 5 123
= 6643 6644
all 6645
spec 34 5 836
spec 6646 51 6647
spec 6642 1 6648
subst 6640 6416 6617 6625 6649
= 6326 25
subst 6651 203 260 5514 6331
subst 6609 6638 6617 6650 6652
subst 6609 6617 7 6637 6653
subst 6609 7 4012 6616 6654
mp 6596 6608 6655
mp 6313 6595 6656
mp 89 836 6657
intro 6658
gen 6659
mp 189 836 6660
intro 6661
dne 6662
intro 6663
gen 6664
mp 192 6593 6665
intro 6666
spec 2917 1 836
+ 272 5
= 6669 203
= 1 145
refl 25
law 6672
subst 6671 25 5 836 6673
subst 335 5 25 6674 1499
= 6669 1
+ 51 42
s 25
s 145
= 1 6679
= 6679 1
+ 42 51
+ 4477 51
= 6683 1
+ 1 6097
= 6638 6416
spec 34 1 836
spec 33 51 6687
spec 6686 17 6688
+ 1 5386
+ 5 5414
= 6691 8
spec 4513 51 4514
refl 6690
law 6694
subst 6692 5386 6097 6693 6695
+ 4477 1
= 6697 6644
spec 22 17 6106
spec 6698 51 6699
subst 6684 6690 6685 6696 6700
subst 6684 6685 6677 6689 6701
s 42
= 1 6683
+ 42 0
s 6705
+ 4477 0
s 6707
= 6708 203
add0 42
law 6710
refl 6706
law 6712
subst 6709 6705 42 6711 6713
addS 42 0
law 6715
subst 6684 6706 6703 6714 6716
refl 6682
law 6718
subst 6704 6682 6703 6717 6719
= 6679 203
refl 6678
law 6722
subst 6721 25 42 4515 6723
subst 6681 6703 6682 6720 6724
subst 6681 6682 6677 6702 6725
subst 6680 6678 6677 6726 6723
+ 6408 5
= 6728 1
+ 51 145
= 6730 260
refl 6627
law 6732
subst 6731 25 42 4515 6733
= 6409 6390
spec 6418 17 6419
spec 6735 1 6736
subst 6729 6627 6677 6734 6737
= 6669 13
= 272 1
= 1 5414
= 5414 1
= 6428 203
refl 5455
law 6744
subst 6743 5454 17 6461 6745
addS 17 0
law 6747
subst 6742 5455 178 6746 6748
refl 5386
law 6750
subst 6741 5386 178 6749 6751
subst 6740 5386 6097 6693 6752
refl 179
law 6754
subst 6739 178 6097 6753 6755
subst 6676 6626 6677 6738 6756
subst 6676 6677 6678 6727 6757
subst 6670 25 5 6675 6758
mp 180 6668 6759
intro 6760
mp 2919 836 6761
intro 6762
gen 6763
mp 117 836 6764
intro 6765
dne 6766
intro 6767
gen 6768
gen 6769
mp 186 6667 6770
intro 6771
spec 140 1 836
+ 123 5
= 6774 18
= 4993 123
= 4860 122
imp 6776 6777
+ 433 17
+ 6779 1
= 6780 8
= 6779 5
imp 6781 6782
all 6783
spec 40 123 836
spec 6784 17 6785
spec 6778 5 6786
+ 4860 17
= 6788 1
+ 1 4477
+ 143 5
= 1 6791
= 6791 1
+ 4779 5
= 6794 1
+ 5 4512
spec 6646 1 6647
spec 32 122 6797
+ 17 4860
= 6799 25
refl 6644
law 6801
subst 6800 123 4512 6191 6802
+ 4779 1
+ 17 138
= 6804 6805
= 169 6643
all 6807
spec 23 5 836
spec 6808 122 6809
spec 6806 1 6810
subst 6795 6644 6796 6803 6811
subst 6795 6796 6790 6798 6812
= 6791 13
refl 169
law 6815
subst 6814 145 4477 4804 6816
subst 6793 6697 6790 6813 6817
subst 6792 169 6790 6818 6816
+ 4512 5
+ 6096 17
= 6821 1
+ 1 145
+ 5 143
= 6824 8
refl 6823
law 6826
subst 6825 145 4477 4804 6827
+ 6096 1
= 6829 6249
spec 22 122 6106
spec 6830 5 6831
subst 6822 6823 6790 6828 6832
= 6788 42
refl 6774
law 6835
subst 6834 123 4512 6191 6836
subst 6789 6820 6790 6833 6837
subst 6789 6790 169 6819 6838
subst 6789 169 18 836 6839
mp 6775 6787 6840
mp 124 6773 6841
intro 6842
mp 142 836 6843
intro 6844
gen 6845
mp 172 836 6846
intro 6847
dne 6848
intro 6849
gen 6850
gen 6851
gen 6852
mp 177 6772 6853
intro 6854
+ 1537 1
= 6856 156
imp 6857 89
all 6858
imp 6859 89
* 725 137
+ 6861 1
= 6862 1537
imp 6863 89
all 6864
imp 6865 89
+ 1264 469
+ 1537 6867
= 6868 156
spec 6864 6867 836
+ 744 64
+ 6861 6871
= 6872 1000
+ 725 17
= 1 6874
refl 5004
law 6876
subst 6875 5004 137 836 6877
subst 2437 137 5004 6878 3048
* 6874 5
+ 744 6880
+ 6861 6881
* 6874 1
= 6882 6883
= 1 4860
refl 123
law 6886
subst 6885 123 17 836 6887
subst 310 17 123 6888 3624
= 6882 1
+ 1264 1221
+ 1553 6891
+ 64 6892
* 5004 123
* 6874 4860
= 1 6895
= 6895 1
+ 5 433
* 6898 4512
+ 17 725
* 6900 6096
= 6901 1
+ 64 1264
+ 1553 1221
+ 6903 6904
+ 999 744
+ 4228 1231
+ 6906 6907
= 6908 1
+ 1264 6904
+ 64 6910
+ 744 6907
+ 999 6912
= 6913 6030
+ 4228 1
+ 744 6915
+ 4228 6213
= 6916 6917
spec 6220 1553 6221
spec 6918 1221 6919
refl 6911
law 6921
subst 6914 6910 6892 6920 6922
+ 6906 1
= 6924 6214
+ 749 5
+ 6926 1
+ 749 8
= 6927 6928
all 6929
spec 23 64 836
spec 6930 1264 6931
spec 6925 6904 6932
subst 6909 6911 6893 6923 6933
* 5 4512
* 433 4512
+ 6935 6936
* 17 6096
* 725 6096
+ 6938 6939
= 6940 1
+ 6903 6936
+ 6906 6939
= 6943 6924
= 6939 1
+ 436 1537
+ 1390 6861
= 6947 1
+ 1553 1537
+ 4228 6861
= 6950 6915
= 2040 4114
spec 66 433 836
spec 6952 122 6953
refl 6949
law 6955
subst 6951 1537 1221 6954 6956
+ 1 6861
= 6947 6958
spec 6952 1 6953
refl 6946
law 6961
subst 6959 436 1553 6960 6962
subst 6948 6949 6904 6957 6963
* 725 8
+ 1390 2040
= 6965 6966
spec 5285 1 5286
spec 6967 122 6968
subst 6945 6946 6904 6964 6969
refl 6942
law 6971
subst 6944 6936 6904 6970 6972
+ 1 6939
= 6940 6974
= 6938 1
+ 59 1264
+ 69 744
+ 1 744
= 6978 6979
= 70 1111
spec 66 5 836
spec 6981 1 6982
refl 6977
law 6984
subst 6980 59 64 6983 6985
* 122 8
+ 158 316
= 6987 6988
all 6989
spec 74 5 836
spec 6990 1 6991
spec 72 122 6992
subst 6976 6977 6903 6986 6993
refl 6937
law 6995
subst 6975 6935 6903 6994 6996
subst 6941 6942 6905 6973 6997
* 6900 1
+ 70 2040
= 6999 7000
* 145 1
+ 316 59
= 7002 7003
all 7004
spec 80 5 836
spec 7005 433 7006
spec 7001 4512 7007
subst 6902 6937 6905 6998 7008
subst 6902 6905 6893 6934 7009
* 6898 123
* 6900 4860
= 7012 6999
refl 7011
law 7014
subst 7013 123 4512 6191 7015
* 1 4860
= 6895 7017
spec 4584 5 4585
refl 6894
law 7020
subst 7018 5004 6898 7019 7021
subst 6897 7011 6899 7016 7022
subst 6897 6899 6893 7010 7023
subst 6896 6894 6893 7024 7021
+ 1553 1264
+ 64 7026
+ 1221 7027
+ 4228 744
+ 999 7029
+ 1231 7030
= 7031 1
+ 1221 7026
+ 64 7033
+ 1231 7029
+ 999 7035
= 7036 6030
= 7035 1
+ 1221 1264
+ 1553 7039
+ 1231 744
+ 4228 7041
= 7042 6915
+ 1231 1
+ 1 1231
= 7044 7045
spec 15 1221 836
spec 7046 1264 7047
refl 7040
law 7049
subst 7043 7039 6891 7048 7050
+ 1231 6915
+ 4228 7044
= 7052 7053
+ 1340 8
+ 1340 1
+ 5 7056
= 7055 7057
all 7058
spec 34 1221 836
spec 7059 1553 7060
spec 7054 1264 7061
subst 7038 7040 6892 7051 7062
refl 7034
law 7064
subst 7037 7033 6892 7063 7065
+ 1231 6030
+ 999 7044
= 7067 7068
spec 7059 64 7060
spec 7069 7026 7070
subst 7032 7034 6893 7066 7071
* 5004 1
+ 1264 7073
+ 1221 7074
+ 1231 6881
= 7076 7044
= 6881 1
+ 64 1553
+ 1264 7079
+ 999 4228
+ 744 7081
= 7082 1
+ 1264 1553
+ 64 7084
+ 744 4228
+ 999 7086
= 7087 6030
= 6213 6979
spec 15 1264 836
spec 7089 1553 7090
refl 7085
law 7092
subst 7088 7084 7026 7091 7093
spec 6215 1553 6222
subst 7083 7085 7027 7094 7095
= 6881 6213
= 6880 1
* 6898 1
* 6900 5
= 7100 1
+ 59 436
+ 69 1390
= 7103 1
+ 64 436
+ 999 1390
= 7106 6030
refl 7105
law 7108
subst 7107 436 1553 6960 7109
= 7103 5254
refl 7102
law 7112
subst 7111 59 64 6983 7113
subst 7104 7105 7079 7110 7114
spec 7001 1 7007
subst 7101 7102 7079 7115 7116
= 6880 64
refl 7073
law 7119
subst 7118 5004 6898 7019 7120
subst 7098 7099 7079 7117 7121
refl 7074
law 7123
subst 7097 7073 7079 7122 7124
subst 7078 7080 7027 7096 7125
refl 7075
law 7127
subst 7077 7074 7027 7126 7128
+ 1 6881
= 6882 7130
+ 1537 7074
refl 7132
law 7133
subst 7131 1537 1221 6954 7134
subst 6890 7075 7028 7129 7135
subst 6890 7028 6893 7072 7136
subst 6890 6893 6894 7025 7137
subst 6884 123 17 6889 7138
subst 6873 5004 137 6879 7139
mp 6869 6870 7140
intro 7141
mp 6866 836 7142
intro 7143
gen 7144
mp 126 836 7145
intro 7146
dne 7147
mp 6860 836 7148
intro 7149
gen 7150
mp 141 836 7151
intro 7152
dne 7153
intro 7154
intro 7155
gen 7156
gen 7157
gen 7158
gen 7159
mp 168 6855 7160
intro 7161
+ 433 122
+ 7163 1
= 7164 143
imp 7165 89
all 7166
imp 7167 89
+ 725 137
+ 7169 1
= 7170 7163
imp 7171 89
all 7172
imp 7173 89
+ 7163 8
= 7175 143
spec 7172 8 836
+ 7169 18
= 7178 4512
+ 6874 1
= 7178 7180
= 7178 1
+ 122 433
+ 5 7183
+ 1 7184
+ 5004 123
+ 6874 4860
= 1 7187
= 7187 1
+ 6898 4512
+ 6900 6096
= 7191 1
+ 1 7183
+ 5 7193
spec 32 7183 6797
+ 433 4512
+ 5 7196
+ 725 6096
+ 17 7198
= 7199 25
= 7198 1
+ 1 7163
+ 5 7169
= 7203 8
spec 4584 122 4585
refl 7202
law 7206
subst 7204 7163 7183 7205 7207
+ 863 8
+ 5 4713
= 7209 7210
all 7211
spec 34 433 836
spec 7212 1 7213
spec 4468 122 7214
subst 7201 7202 7193 7208 7215
refl 7197
law 7217
subst 7200 7196 7193 7216 7218
+ 6900 1
+ 17 2902
= 7220 7221
spec 6808 433 6809
spec 7222 4512 7223
subst 7192 7197 7194 7219 7224
subst 7192 7194 7185 7195 7225
+ 6898 123
+ 6900 4860
= 7228 7220
refl 7227
law 7230
subst 7229 123 4512 6191 7231
+ 1 4860
= 7187 7233
refl 7186
law 7235
subst 7234 5004 6898 7019 7236
subst 7189 7227 7190 7232 7237
subst 7189 7190 7185 7226 7238
subst 7188 7186 7185 7239 7236
+ 7183 13
+ 137 725
+ 7242 4936
= 7243 1
+ 1 6898
+ 122 7245
+ 5 6900
+ 137 7247
= 7248 1
+ 122 6898
+ 1 7250
+ 137 6900
+ 5 7252
= 7253 8
+ 137 25
= 7255 6805
spec 6254 5 6255
spec 7256 433 7257
refl 7251
law 7259
subst 7254 7250 7184 7258 7260
spec 6250 6898 6256
subst 7249 7251 7185 7261 7262
+ 433 13
+ 122 7264
+ 725 4936
+ 137 7266
= 7267 138
= 7266 1
+ 1 5004
+ 5 6874
= 7271 8
refl 7270
law 7273
subst 7272 5004 6898 7019 7274
spec 4468 5 7214
subst 7269 7270 7245 7275 7276
refl 7265
law 7278
subst 7268 7264 7245 7277 7279
+ 7242 1
+ 137 2902
= 7281 7282
= 5005 6251
all 7284
spec 23 122 836
spec 7285 433 7286
spec 7283 13 7287
subst 7244 7265 7246 7280 7288
subst 7244 7246 7185 7263 7289
+ 7183 8
+ 7242 18
= 7292 7281
refl 7291
law 7294
subst 7293 8 13 4958 7295
+ 1 18
= 7178 7297
refl 7175
law 7299
subst 7298 7163 7183 7205 7300
subst 7182 7291 7241 7296 7301
subst 7182 7241 7185 7290 7302
subst 7182 7185 7186 7240 7303
subst 7181 123 17 6889 7304
subst 7179 5004 137 6879 7305
mp 7176 7177 7306
intro 7307
mp 7174 836 7308
intro 7309
gen 7310
mp 126 836 7311
intro 7312
dne 7313
mp 7168 836 7314
intro 7315
gen 7316
mp 141 836 7317
intro 7318
dne 7319
intro 7320
intro 7321
gen 7322
gen 7323
gen 7324
gen 7325
mp 155 7162 7326
intro 7327
= 6248 17
spec 2899 8 836
+ 433 18
= 7331 1
= 7331 13
= 1 6779
refl 4860
law 7335
subst 7334 4860 122 836 7336
refl 122
law 7338
subst 2274 122 4860 7337 7339
+ 1 6096
+ 6779 5
= 1 7342
= 7342 1
+ 17 433
+ 7345 5
= 7346 1
+ 5 3034
spec 32 137 6797
+ 17 5004
= 7350 25
spec 4220 1 4221
refl 6249
law 7353
subst 7351 138 3034 7352 7354
+ 7345 1
+ 17 2897
= 7356 7357
spec 6808 137 6809
spec 7358 1 7359
subst 7347 6249 7348 7355 7360
subst 7347 7348 7341 7349 7361
= 7342 13
spec 4220 5 4221
refl 4993
law 7365
subst 7363 4860 6096 7364 7366
subst 7344 6829 7341 7362 7367
subst 7343 4993 7341 7368 7366
+ 137 13
+ 433 4936
= 7371 1
+ 5 6779
= 7373 8
refl 7233
law 7375
subst 7374 4860 6096 7364 7376
spec 4469 1 4470
spec 6253 5 7378
subst 7372 7233 7341 7377 7379
= 7331 2897
refl 6248
law 7382
subst 7381 8 13 4958 7383
subst 7332 7370 7341 7380 7384
subst 7332 7341 4993 7369 7385
subst 7333 4860 122 7340 7386
subst 7332 123 17 6889 7387
mp 7329 7330 7388
intro 7389
mp 2901 836 7390
intro 7391
gen 7392
mp 126 836 7393
intro 7394
dne 7395
mp 5400 836 7396
intro 7397
gen 7398
mp 126 836 7399
intro 7400
dne 7401
intro 7402
intro 7403
gen 7404
gen 7405
gen 7406
mp 136 7328 7407
intro 7408
= 4012 1
spec 116 0 836
= 5454 1
subst 7412 5 1 836 4014
mp 7410 7411 7413
intro 7414
intro 7415
gen 7416
gen 7417
mp 121 7409 7418
intro 7419
spec 110 1 836
mp 3 7421 2575
intro 7422
gen 7423
mp 113 7420 7424
intro 7425
= 5502 1
spec 105 0 836
mp 7427 7428 5506
intro 7429
gen 7430
mp 108 7426 7431
intro 7432
* 1 0
= 7434 0
spec 100 0 836
mul0 1
law 7437
mp 7435 7436 7438
intro 7439
gen 7440
mp 103 7433 7441
intro 7442
spec 95 1 836
spec 56 1 836
mp 56 7444 7445
intro 7446
gen 7447
mp 98 7443 7448
intro 7449
spec 90 51 836
mp 53 7451 6162
intro 7452
gen 7453
mp 93 7450 7454
intro 7455
* 69 203
* 17 231
= 7457 7458
imp 84 7459
all 7460
* 59 0
* 5 7434
= 7462 7463
ind 84
* 69 0
= 7466 1
= 2353 70
= 1 3568
refl 7434
law 7470
subst 7469 7434 0 7438 7471
refl 3568
law 7473
subst 7468 0 7434 7472 7474
= 1 2353
mul0 5
law 7477
subst 7476 3568 0 7478 7474
subst 1964 3568 7463 7475 7479
mul0 59
law 7481
subst 7467 0 7463 7480 7482
mp 7464 7465 7483
* 536 6
= 7485 1
+ 82 69
* 536 5
+ 7488 536
= 7489 1
+ 83 69
* 122 69
+ 7492 536
= 7493 1
+ 59 5
* 17 7495
+ 69 17
* 122 7497
= 7498 316
= 1 6070
mulS 5 1
law 7501
refl 231
law 7503
subst 7500 231 7495 7502 7504
refl 7496
law 7506
subst 7499 7495 231 7505 7507
= 1 7498
* 122 295
+ 7492 316
= 7510 7511
* 137 8
+ 467 469
= 7513 7514
all 7515
spec 74 17 836
spec 7516 59 7517
spec 7512 5 7518
subst 7509 7496 7491 7519 7507
subst 7494 7496 7458 7508 7520
+ 1 536
= 7489 7522
refl 7487
law 7524
subst 7523 82 83 836 7525
subst 7490 7491 7458 7521 7526
mulS 69 1
law 7528
subst 7486 7487 7458 7527 7529
intro 7530
gen 7531
mp 7461 7484 7532
gen 7533
gen 7534
mp 87 7456 7535
intro 7536
* 4968 5
= 7538 1
* 1 18
* 5 4968
= 7541 1
+ 1111 64
+ 1264 999
= 7544 1
+ 70 64
+ 158 999
= 7547 2313
spec 66 1 836
spec 65 5 7549
refl 7546
law 7551
subst 7548 64 59 7550 7552
= 7544 6160
spec 65 17 7549
refl 7543
law 7556
subst 7554 1111 70 7555 7557
subst 7545 7546 77 7553 7558
* 5 123
+ 1264 59
= 7560 7561
spec 73 17 6169
spec 7562 5 7563
subst 7542 7543 77 7559 7564
* 4968 1
* 1 4968
= 7566 7567
spec 66 18 836
spec 7568 1 7569
subst 7539 7540 77 7565 7570
gen 7571
gen 7572
gen 7573
mp 81 7537 7574
intro 7575
* 17 6311
+ 69 230
= 7577 7578
imp 72 7579
all 7580
* 5 5502
+ 59 3568
= 7582 7583
ind 72
* 17 4012
= 7586 1
= 69 1
+ 59 0
+ 69 0
= 7590 295
refl 7589
law 7592
subst 7591 0 3568 7479 7593
= 1 7590
add0 59
law 7596
subst 7595 7589 59 7597 7593
subst 7588 7589 7583 7594 7598
= 7586 70
refl 7582
law 7601
subst 7600 5502 1 5506 7602
subst 7587 59 7583 7599 7603
mp 7584 7585 7604
* 122 6326
= 7606 1
* 17 9
* 122 6324
= 7609 1
+ 68 17
* 122 18
+ 7612 122
= 7613 1
+ 71 17
+ 536 158
+ 7616 122
= 7617 1
+ 70 17
+ 69 7619
+ 158 122
+ 536 7621
= 7622 537
mulS 17 1
law 7624
subst 5985 230 7619 7625 5987
refl 7620
law 7627
subst 7623 7619 230 7626 7628
+ 7616 1
+ 536 2313
= 7630 7631
+ 2633 1
+ 594 8
= 7633 7634
all 7635
spec 23 69 836
spec 7636 70 7637
spec 7632 17 7638
subst 7618 7620 7578 7629 7639
= 7613 4512
refl 7611
law 7642
subst 7641 68 71 836 7643
subst 7614 7615 7578 7640 7644
mulS 17 8
law 7646
subst 7610 7611 7578 7645 7647
= 7606 316
refl 7577
law 7650
subst 7649 6311 9 6329 7651
subst 7607 7608 7578 7648 7652
intro 7653
gen 7654
mp 7581 7605 7655
gen 7656
gen 7657
mp 75 7576 7658
intro 7659
* 203 5
= 231 7661
imp 65 7662
all 7663
= 7434 48
ind 65
= 3568 1
= 1 2578
spec 49 1 836
refl 48
law 7670
subst 7668 48 0 7669 7671
subst 7667 0 48 7672 7438
mp 7665 7666 7673
= 6070 1
= 7497 1
+ 64 5
* 6 17
= 1 7678
spec 62 1 836
spec 61 5 7680
refl 7661
law 7682
subst 7679 7661 7677 7681 7683
= 7497 42
refl 7495
law 7686
subst 7685 59 64 836 7687
subst 7676 7677 7661 7684 7688
subst 7675 7495 7661 7689 7502
intro 7690
gen 7691
mp 7664 7674 7692
gen 7693
mp 67 7660 7694
intro 7695
* 6 203
+ 231 203
= 7697 7698
imp 61 7699
all 7700
+ 7434 0
= 5751 7702
ind 61
= 5755 1
+ 3568 0
= 1 7706
add0 7434
law 7708
refl 7702
law 7710
subst 7707 7702 7434 7709 7711
subst 1964 7434 7702 7712 7472
subst 7705 0 7702 7713 5759
mp 7703 7704 7714
* 178 6
= 7716 1
+ 2932 178
= 7718 1
+ 60 6
+ 69 5
+ 7721 178
= 7722 1
+ 60 5
s 7724
+ 7721 17
s 7726
= 7727 1
+ 7495 1
s 7729
+ 7497 5
s 7731
= 7732 1
+ 7495 203
+ 7497 6
= 7735 6597
refl 7734
law 7737
subst 7736 7495 231 7505 7738
= 1 7735
addS 7495 1
law 7741
subst 7740 7734 7730 7742 7738
subst 7733 7734 7698 7739 7743
= 7727 203
+ 7721 1
+ 295 5
= 7746 7747
+ 2566 1
+ 537 5
= 7749 7750
all 7751
spec 29 59 836
spec 7752 1 7753
spec 7748 5 7754
refl 7725
law 7756
subst 7745 7724 7729 7755 7757
subst 7728 7730 7698 7744 7758
addS 60 5
law 7760
subst 7723 7725 7698 7759 7761
= 7718 6601
subst 7763 58 60 836 5886
subst 7719 7720 7698 7762 7764
mulS 6 1
law 7766
subst 7717 5884 7698 7765 7767
intro 7768
gen 7769
mp 7701 7715 7770
gen 7771
mp 63 7696 7772
intro 7773
* 51 203
= 7775 203
imp 56 7776
all 7777
* 51 0
= 7779 0
ind 56
mul0 51
law 7782
mp 7780 7781 7783
* 51 6
= 7785 1
+ 55 51
* 51 5
+ 7788 51
= 7789 1
+ 55 0
s 7791
+ 7788 0
s 7793
= 7794 1
s 55
s 7788
= 7797 203
refl 7796
law 7799
subst 7798 55 1 836 7800
= 7794 203
add0 55
law 7803
refl 7792
law 7805
subst 7802 7791 55 7804 7806
subst 7795 7796 203 7801 7807
addS 55 0
law 7809
subst 7790 7792 203 7808 7810
mulS 51 1
law 7812
subst 7786 7787 203 7811 7813
intro 7814
gen 7815
mp 7778 7784 7816
mp 57 7774 7817
intro 7818
= 6158 1
+ 7434 1
+ 3568 5
= 7822 1
= 7822 13
refl 7821
law 7825
subst 7824 7434 0 7438 7826
subst 7823 2 1 2575 7827
mulS 1 0
law 7829
subst 7820 7821 1 7828 7830
gen 7831
mp 54 7819 7832
intro 7833
* 0 203
= 7835 0
imp 49 7836
all 7837
* 0 0
= 7839 0
ind 49
mul0 0
law 7842
mp 7840 7841 7843
* 0 6
= 7845 1
+ 48 0
+ 2578 0
= 7848 1
add0 48
law 7850
subst 7849 48 0 836 7851
mulS 0 1
law 7853
subst 7846 7847 0 7852 7854
intro 7855
gen 7856
mp 7838 7844 7857
mp 50 7834 7858
intro 7859
= 123 25
imp 7861 5994
= 138 8
imp 7863 2652
all 7864
spec 40 17 836
spec 7865 5 7866
spec 7862 1 7867
= 145 1
= 4477 1
spec 14 5 5496
subst 7870 13 8 7871 836
subst 7869 42 8 7872 4515
mp 36 7868 7873
intro 7874
gen 7875
gen 7876
gen 7877
mp 47 7860 7878
intro 7879
+ 17 203
= 7881 6311
imp 7882 37
imp 38 7883
all 7884
= 4012 5502
imp 7886 114
ind 38
subst 7412 5502 1 5506 836
subst 610 4012 1 7889 6615
intro 7890
mp 7887 7888 7891
= 6678 9
inj 25 8
law 7894
+ 122 6
= 7896 1
subst 7897 6311 9 6329 836
= 1 7896
addS 17 1
law 7900
refl 7881
law 7902
subst 7899 7881 6678 7901 7903
subst 6681 7881 9 7898 7904
mp 7893 7895 7905
mp 36 836 7906
intro 7907
intro 7908
gen 7909
mp 7885 7892 7910
gen 7911
gen 7912
mp 41 7880 7913
intro 7914
+ 122 18
= 7916 1
+ 4968 5
= 7918 1
+ 4936 1
+ 5059 1
+ 17 123
= 7921 7922
spec 6808 17 6809
spec 7923 1 7924
= 7918 13
spec 4513 5 4514
refl 19
law 7928
subst 7926 18 4936 7927 7929
subst 7919 7920 31 7925 7930
= 1 7918
+ 4968 1
+ 122 25
= 7933 7934
= 4993 6248
all 7936
spec 23 17 836
spec 7937 5 7938
spec 7935 1 7939
subst 7932 19 20 7940 7929
subst 7917 19 31 7931 7941
gen 7942
gen 7943
gen 7944
mp 35 7915 7945
intro 7946
+ 17 13
+ 145 17
= 1 7949
spec 7937 1 7938
spec 6807 5 7951
refl 26
law 7953
subst 7950 26 7948 7952 7954
= 7916 123
refl 20
law 7957
subst 7956 8 13 4958 7958
subst 7917 7948 26 7955 7959
subst 7919 20 26 7960 7940
gen 7961
gen 7962
gen 7963
mp 30 7947 7964
intro 7965
+ 18 203
+ 17 6311
= 7967 7968
imp 21 7969
all 7970
+ 8 0
+ 5 5502
= 7972 7973
ind 21
+ 18 0
= 7976 1
= 18 25
= 1 4012
refl 5502
law 7980
subst 7979 5502 1 5506 7981
refl 8
law 7983
subst 7978 1 5502 7982 7984
add0 8
law 7986
subst 7977 8 7973 7985 7987
mp 7974 7975 7988
+ 4968 6
= 7990 1
s 19
s 7918
= 7993 1
s 20
s 7916
= 7996 1
+ 17 9
+ 122 6324
= 7999 123
refl 7998
law 8001
subst 8000 9 6311 6332 8002
= 1 7999
addS 17 8
law 8005
subst 8004 7998 7995 8006 8002
subst 7997 7998 7968 8003 8007
= 7993 203
refl 7992
law 8010
subst 8009 19 20 836 8011
subst 7994 7995 7968 8008 8012
addS 18 1
law 8014
subst 7991 7992 7968 8013 8015
intro 8016
gen 8017
mp 7971 7989 8018
gen 8019
gen 8020
mp 24 7966 8021
intro 8022
+ 203 5
= 6311 8024
imp 14 8025
all 8026
= 5502 2
ind 14
= 1 4994
refl 2
law 8031
subst 8030 2 1 2575 8032
subst 7410 1 2 8033 5506
mp 8028 8029 8034
s 13
+ 6 17
= 1 8037
spec 11 1 836
spec 10 5 8039
refl 8024
law 8041
subst 8038 8024 8036 8040 8042
= 6324 203
refl 9
law 8045
subst 8044 8 13 836 8046
subst 6325 8036 8024 8043 8047
subst 6609 9 8024 8048 6329
intro 8049
gen 8050
mp 8027 8035 8051
gen 8052
mp 16 8023 8053
intro 8054
+ 6 203
s 6311
= 8056 8057
imp 10 8058
all 8059
+ 203 0
= 8061 5503
ind 10
+ 6 0
= 8064 1
subst 6550 1 5502 7982 6572
add0 203
law 8067
subst 8065 203 5503 8066 8068
mp 8062 8063 8069
+ 178 6
= 8071 1
s 7
s 6610
= 8074 1
s 9
s 6324
= 8077 203
refl 8076
law 8079
subst 8078 9 6311 6332 8080
= 8074 203
refl 8073
law 8083
subst 8082 7 9 836 8084
subst 8075 8076 8057 8081 8085
addS 6 1
law 8087
subst 8072 8073 8057 8086 8088
intro 8089
gen 8090
mp 8060 8070 8091
gen 8092
mp 12 8055 8093
intro 8094
+ 0 203
= 8096 203
imp 3 8097
all 8098
+ 0 0
= 8100 0
ind 3
add0 0
law 8103
mp 8101 8102 8104
+ 0 6
= 8106 1
s 2
s 4994
= 8109 203
refl 8108
law 8111
subst 8110 2 1 836 8112
addS 0 1
law 8114
subst 8107 8108 203 8113 8115
intro 8116
gen 8117
mp 8099 8105 8118
mp 4 8095 8119"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) :=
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
