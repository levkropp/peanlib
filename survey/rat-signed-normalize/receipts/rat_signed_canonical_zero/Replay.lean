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
= 12 4
* 11 2
= 14 4
imp 15 6
all 16
imp 17 6
= 14 10
imp 19 6
all 20
imp 21 6
= 2 1
imp 22 23
imp 18 24
all 25
= 4 0
= 11 0
imp 23 6
imp 28 29
imp 30 6
imp 27 31
imp 26 32
imp 13 33
imp 9 34
all 35
all 36
all 37
all 38"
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
= 59 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
* 116 17
+ 122 1
* 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
= 7 5
imp 135 83
all 136
imp 137 83
imp 138 83
all 139
s 17
+ 141 1
= 142 5
imp 143 83
all 144
imp 145 83
imp 93 83
imp 146 147
all 148
all 149
= 1 0
imp 151 83
s 1
= 5 153
imp 154 83
all 155
imp 156 83
imp 152 157
all 158
imp 147 146
imp 97 160
all 161
all 162
+ 51 1
= 164 17
imp 165 83
all 166
imp 167 83
= 164 5
imp 169 83
all 170
imp 171 83
= 164 69
imp 173 83
all 174
imp 175 83
imp 172 176
imp 168 177
all 178
all 179
= 59 17
= 17 0
imp 182 151
imp 151 182
imp 184 83
imp 183 185
imp 186 83
imp 181 187
imp 168 188
all 189
all 190
all 191
= 5 0
= 1 51
hyp
mp 193 195 195
imp 181 83
all 197
imp 198 83
= 59 101
imp 200 83
all 201
imp 202 83
imp 199 194
imp 203 204
spec 205 1 195
* 1 0
= 207 5
spec 197 0 195
* 5 0
= 210 1
= 1 17
refl 5
law 213
subst 212 5 0 195 214
mul0 1
law 216
subst 211 0 5 215 217
mp 208 209 218
intro 219
mp 199 206 220
spec 86 1 195
mp 86 221 222
mp 194 196 223
intro 224
intro 225
= 101 0
imp 227 193
imp 193 227
imp 229 83
imp 228 230
= 69 101
= 164 101
imp 233 83
all 234
imp 235 83
= 164 116
imp 237 83
all 238
imp 239 83
* 101 1
= 241 116
= 116 0
imp 243 151
imp 151 243
imp 245 83
imp 244 246
imp 247 83
imp 242 248
imp 240 249
v n5
= 59 251
= 251 0
imp 253 151
imp 151 253
imp 255 83
imp 254 256
imp 257 83
imp 252 258
imp 168 259
all 260
spec 191 101 195
spec 261 17 262
spec 250 5 263
mp 236 264 195
mp 232 265 195
mp 228 195 195
intro 267
intro 268
mp 231 266 269
intro 270
dne 271
mp 227 272 195
mp 193 226 273
intro 274
intro 275
intro 276
intro 277
gen 278
gen 279
gen 280
gen 281
intro 282
= 0 59
= 0 1
imp 285 83
imp 172 286
spec 149 0 195
spec 287 59 288
= 164 124
imp 290 83
all 291
imp 292 83
imp 172 293
imp 236 294
spec 179 5 195
spec 295 1 296
mp 168 297 195
imp 286 172
imp 91 299
spec 162 0 195
spec 300 1 301
spec 91 1 195
mp 91 302 303
refl 0
law 305
subst 151 0 1 195 306
mp 151 195 307
intro 308
mp 286 304 309
mp 172 298 310
mp 176 289 311
= 1 69
= 69 1
subst 314 17 0 195 195
refl 59
law 316
subst 313 59 0 315 317
mp 284 312 318
intro 319
dne 320
mp 151 195 321
intro 322
mp 151 195 195
intro 324
mp 152 323 325
intro 326
dne 327
intro 328
mp 183 195 329
= 101 1
mul0 5
law 332
= 69 70
subst 334 1 0 195 317
subst 314 210 0 333 335
subst 313 59 17 195 317
subst 331 59 0 336 337
intro 338
mp 184 330 339
intro 340
intro 341
intro 342
gen 343
gen 344
gen 345
mp 192 283 346
intro 347
* 51 51
+ 349 1
= 350 69
imp 351 83
all 352
imp 353 83
= 164 349
imp 355 83
all 356
imp 357 83
= 350 5
imp 359 83
all 360
imp 361 83
imp 362 172
imp 358 363
imp 97 172
imp 168 365
all 366
spec 114 51 195
spec 367 349 368
spec 364 59 369
= 51 349
= 51 1
imp 372 172
spec 99 51 195
spec 373 349 374
= 1 349
spec 56 51 195
refl 349
law 378
subst 376 349 51 377 379
mp 371 375 380
mp 358 370 381
= 350 124
imp 383 83
all 384
imp 385 83
imp 172 386
imp 236 387
* 51 17
+ 389 1
* 116 5
= 390 391
imp 392 83
all 393
imp 394 83
imp 97 395
imp 240 396
all 397
= 390 124
imp 399 83
all 400
imp 401 83
imp 97 402
imp 236 403
all 404
all 405
spec 133 51 195
spec 406 5 407
spec 398 51 408
spec 388 1 409
mp 168 410 195
mp 172 411 195
mp 354 382 412
intro 413
intro 414
gen 415
gen 416
mp 180 348 417
intro 418
s 101
+ 420 1
= 421 17
imp 422 83
all 423
imp 424 83
spec 158 1 195
mp 152 426 195
s 116
+ 428 1
= 429 101
imp 430 83
all 431
imp 432 83
spec 431 1 195
+ 428 5
= 435 1
+ 101 5
= 1 101
+ 116 17
= 1 439
refl 437
law 441
subst 440 437 17 195 442
refl 17
law 444
subst 438 17 437 443 445
= 435 117
subst 212 5 153 195 214
+ 1 101
+ 51 449
+ 101 153
+ 116 6
= 1 452
= 452 1
+ 101 164
+ 51 5
+ 116 456
= 457 1
+ 51 102
+ 116 5
+ 51 460
= 461 164
+ 1 116
= 117 463
spec 15 101 195
spec 464 1 465
refl 459
law 467
subst 462 102 449 466 468
+ 116 164
+ 51 117
= 470 471
+ 251 8
+ 251 1
+ 5 474
= 473 475
all 476
spec 34 101 195
spec 477 51 478
spec 472 1 479
subst 458 459 450 469 480
= 452 117
= 6 1
+ 1 51
spec 15 1 195
spec 14 51 485
+ 5 51
= 1 487
= 487 1
+ 1 0
s 490
+ 5 0
s 492
= 493 153
add0 1
law 495
refl 491
law 497
subst 494 490 1 496 498
addS 1 0
law 500
subst 489 491 153 499 501
refl 484
law 503
subst 488 484 153 502 504
subst 483 484 164 486 505
refl 451
law 507
subst 482 153 164 506 508
subst 454 455 450 481 509
subst 453 451 450 510 508
+ 51 101
+ 512 1
+ 51 116
+ 514 5
= 515 1
+ 514 1
= 517 471
+ 456 1
+ 51 8
= 519 520
all 521
spec 23 51 195
spec 522 101 523
spec 518 1 524
subst 516 459 450 469 525
= 435 13
= 428 1
+ 101 51
spec 464 51 465
+ 116 51
= 1 531
= 531 1
+ 101 0
s 534
+ 116 0
s 536
= 537 153
add0 101
law 539
refl 535
law 541
subst 538 534 101 540 542
addS 101 0
law 544
subst 533 535 420 543 545
refl 529
law 547
subst 532 529 420 546 548
subst 528 529 512 530 549
refl 421
law 551
subst 527 420 512 550 552
subst 436 513 450 526 553
subst 436 450 451 511 554
subst 447 153 5 448 555
subst 436 437 17 446 556
mp 422 434 557
intro 558
mp 433 195 559
intro 560
gen 561
mp 156 427 562
intro 563
dne 564
mp 425 195 565
intro 566
= 101 102
= 1 5
refl 1
law 570
subst 569 1 0 195 571
= 1 534
+ 17 0
add0 17
law 575
refl 574
law 577
subst 573 574 17 576 578
subst 568 0 1 572 579
subst 331 25 5 195 580
mp 37 195 581
intro 582
dne 583
mp 425 195 584
intro 585
mp 152 567 586
intro 587
dne 588
mp 425 195 589
intro 590
gen 591
mp 96 195 592
intro 593
dne 594
intro 595
intro 596
gen 597
gen 598
mp 163 419 599
intro 600
= 153 0
imp 602 83
= 6 153
imp 604 83
all 605
imp 606 83
imp 603 607
imp 158 608
all 609
= 0 0
imp 611 83
= 0 153
imp 613 83
all 614
imp 615 83
imp 612 616
ind 158
mp 611 195 306
intro 619
dne 620
intro 621
mp 617 618 622
= 153 153
spec 605 1 195
refl 153
law 626
mp 624 625 627
intro 628
intro 629
intro 630
gen 631
mp 610 623 632
mp 159 601 633
intro 634
= 142 17
imp 636 83
all 637
imp 638 83
spec 139 5 195
= 8 17
imp 641 83
all 642
imp 643 83
= 421 5
imp 645 83
all 646
imp 647 83
imp 97 648
imp 425 649
= 429 17
imp 651 83
all 652
imp 653 83
= 429 5
imp 655 83
all 656
imp 657 83
imp 97 658
imp 654 659
all 660
spec 114 6 195
spec 661 1 662
spec 650 5 663
mp 146 664 195
spec 99 1 195
spec 98 5 666
subst 212 5 1 195 214
mp 569 667 668
mp 644 665 669
mp 639 640 670
intro 671
intro 672
gen 673
gen 674
mp 150 635 675
intro 676
nz 1
law 678
+ 5 153
= 680 492
+ 1 6
= 682 490
= 6 0
imp 683 684
+ 1 141
= 686 13
= 141 5
imp 687 688
all 689
spec 46 153 195
spec 690 0 691
spec 685 5 692
+ 17 6
= 694 1
+ 141 5
= 696 1
= 1 574
add0 5
law 699
refl 492
law 701
subst 698 492 5 700 702
subst 697 5 492 703 195
+ 51 13
= 1 696
+ 51 17
+ 707 5
= 708 1
+ 51 18
= 710 164
= 25 42
spec 15 5 195
spec 712 1 713
refl 520
law 715
subst 711 8 13 714 716
+ 707 1
+ 51 25
= 718 719
spec 522 5 523
spec 720 1 721
subst 709 520 705 717 722
= 696 13
= 141 1
spec 712 51 713
+ 17 51
= 1 727
= 727 1
s 574
= 730 153
refl 493
law 732
subst 731 492 5 700 733
addS 5 0
law 735
subst 729 493 6 734 736
refl 487
law 738
subst 728 487 6 737 739
subst 725 487 456 726 740
refl 7
law 742
subst 724 6 456 741 743
subst 697 519 705 723 744
subst 706 7 705 745 743
+ 5 164
+ 17 456
= 748 1
+ 17 164
= 750 719
+ 101 8
+ 5 102
= 752 753
all 754
spec 34 5 195
spec 755 51 756
spec 751 1 757
subst 749 520 705 717 758
= 694 25
refl 680
law 761
subst 760 153 164 506 762
subst 695 747 705 759 763
subst 695 705 7 746 764
subst 695 7 492 704 765
mp 681 693 766
mp 602 679 767
mp 83 195 768
intro 769
gen 770
mp 137 195 771
intro 772
dne 773
intro 774
gen 775
mp 140 677 776
intro 777
* 251 101
+ 779 1
= 780 122
imp 781 83
all 782
imp 783 83
v n6
* 785 116
+ 786 1
= 787 779
imp 788 83
all 789
imp 790 83
* 5 101
* 116 1
+ 792 793
+ 779 794
= 795 122
spec 789 794 195
* 17 116
+ 798 64
+ 786 799
* 1 101
= 800 801
+ 251 5
= 1 251
+ 785 17
= 1 805
refl 803
law 807
subst 806 803 116 195 808
refl 116
law 810
subst 804 116 803 809 811
* 805 5
+ 798 813
+ 786 814
* 805 1
= 815 816
= 1 460
refl 102
law 819
subst 818 102 17 195 820
subst 438 17 102 821 445
= 815 1
* 1 251
* 101 251
+ 792 825
+ 824 826
+ 64 827
* 803 102
* 805 460
= 1 830
= 830 1
+ 5 251
* 833 449
+ 17 785
+ 5 116
* 835 836
= 837 1
+ 64 792
+ 824 825
+ 839 840
* 5 17
+ 842 798
* 5 785
* 116 785
+ 844 845
+ 843 846
= 847 1
+ 792 840
+ 64 849
+ 798 846
+ 842 851
+ 842 1
= 852 853
+ 844 1
+ 798 855
+ 798 1
+ 844 857
= 856 858
+ 825 8
+ 825 1
+ 5 861
= 860 862
all 863
spec 34 792 195
spec 864 824 865
spec 859 825 866
refl 850
law 868
subst 854 849 827 867 869
+ 843 1
+ 842 857
= 871 872
* 17 101
+ 874 5
+ 875 1
+ 874 8
= 876 877
all 878
spec 23 64 195
spec 879 792 880
spec 873 840 881
subst 848 850 828 870 882
* 5 449
* 251 449
+ 884 885
* 17 836
* 785 836
+ 887 888
= 889 1
+ 839 885
+ 843 888
= 892 871
= 888 1
* 251 1
+ 895 779
* 785 5
+ 897 786
= 898 1
+ 824 779
+ 844 786
= 901 855
* 785 1
* 1 785
= 903 904
spec 66 251 195
spec 905 101 906
refl 900
law 908
subst 902 779 825 907 909
+ 1 786
= 898 911
spec 905 1 906
refl 896
law 914
subst 912 895 824 913 915
subst 899 900 840 910 916
* 785 8
+ 897 903
= 918 919
v n7
* 921 8
* 921 5
* 921 1
+ 923 924
= 922 925
all 926
spec 74 251 195
spec 927 1 928
spec 920 101 929
subst 894 896 840 917 930
refl 891
law 932
subst 893 885 840 931 933
+ 1 888
= 889 935
= 887 1
+ 59 792
+ 69 798
+ 1 798
= 939 940
* 1 17
= 70 942
spec 66 5 195
spec 943 1 944
refl 938
law 946
subst 941 59 64 945 947
* 101 8
+ 124 241
= 949 950
all 951
spec 74 5 195
spec 952 1 953
spec 72 101 954
subst 937 938 839 948 955
refl 886
law 957
subst 936 884 839 956 958
subst 890 891 841 934 959
* 835 1
+ 70 903
= 961 962
* 437 1
+ 241 59
= 964 965
all 966
spec 80 5 195
spec 967 251 968
spec 963 449 969
subst 838 886 841 960 970
subst 838 841 828 883 971
* 833 102
* 835 460
= 974 961
refl 973
law 976
subst 975 102 449 466 977
* 1 460
= 830 979
+ 785 1
+ 1 785
= 981 982
spec 15 251 195
spec 983 5 984
refl 829
law 986
subst 980 803 833 985 987
subst 832 973 834 978 988
subst 832 834 828 972 989
subst 831 829 828 990 987
+ 824 792
+ 64 992
+ 825 993
+ 844 798
+ 842 995
+ 845 996
= 997 1
+ 825 992
+ 64 999
+ 845 995
+ 842 1001
= 1002 853
= 1001 1
+ 825 792
+ 824 1005
+ 845 798
+ 844 1007
= 1008 855
+ 845 1
+ 1 845
= 1010 1011
spec 15 825 195
spec 1012 792 1013
refl 1006
law 1015
subst 1009 1005 826 1014 1016
+ 845 855
+ 844 1010
= 1018 1019
* 251 921
+ 1021 8
+ 1021 1
+ 5 1023
= 1022 1024
all 1025
spec 34 825 195
spec 1026 824 1027
spec 1020 792 1028
subst 1004 1006 827 1017 1029
refl 1000
law 1031
subst 1003 999 827 1030 1032
+ 845 853
+ 842 1010
= 1034 1035
spec 1026 64 1027
spec 1036 992 1037
subst 998 1000 828 1033 1038
* 803 1
+ 792 1040
+ 825 1041
+ 845 814
= 1043 1010
= 814 1
+ 64 824
+ 792 1046
+ 842 844
+ 798 1048
= 1049 1
+ 792 824
+ 64 1051
+ 798 844
+ 842 1053
= 1054 853
= 857 940
spec 15 792 195
spec 1056 824 1057
refl 1052
law 1059
subst 1055 1051 992 1058 1060
+ 798 853
= 1062 872
spec 864 64 865
spec 1063 824 1064
subst 1050 1052 993 1061 1065
= 814 857
= 813 1
* 833 1
* 835 5
= 1070 1
+ 59 895
+ 69 897
= 1073 1
+ 64 895
+ 842 897
= 1076 853
refl 1075
law 1078
subst 1077 895 824 913 1079
+ 1 897
= 1073 1081
refl 1072
law 1083
subst 1082 59 64 945 1084
subst 1074 1075 1046 1080 1085
spec 963 1 969
subst 1071 1072 1046 1086 1087
= 813 64
refl 1040
law 1090
subst 1089 803 833 985 1091
subst 1068 1069 1046 1088 1092
refl 1041
law 1094
subst 1067 1040 1046 1093 1095
subst 1045 1047 993 1066 1096
refl 1042
law 1098
subst 1044 1041 993 1097 1099
+ 1 814
= 815 1101
+ 779 1041
refl 1103
law 1104
subst 1102 779 825 907 1105
subst 823 1042 994 1100 1106
subst 823 994 828 1039 1107
subst 823 828 829 991 1108
subst 817 102 17 822 1109
subst 802 803 116 812 1110
mp 796 797 1111
intro 1112
mp 791 195 1113
intro 1114
gen 1115
mp 105 195 1116
intro 1117
dne 1118
mp 784 195 1119
intro 1120
gen 1121
mp 120 195 1122
intro 1123
dne 1124
intro 1125
intro 1126
gen 1127
gen 1128
gen 1129
gen 1130
mp 134 778 1131
intro 1132
= 117 17
imp 1134 83
all 1135
imp 1136 83
= 474 101
imp 1138 83
all 1139
imp 1140 83
+ 116 8
= 1142 17
spec 1139 8 195
+ 251 18
= 1145 1
= 1145 13
= 1 116
+ 251 17
= 1 1149
refl 460
law 1151
subst 1150 460 101 195 1152
refl 101
law 1154
subst 1148 101 460 1153 1155
+ 1 836
+ 460 1
+ 1149 5
= 1 1159
= 1159 1
+ 836 1
+ 17 251
+ 1163 5
= 1164 1
+ 5 463
spec 755 1 756
spec 32 116 1167
+ 5 117
+ 17 803
= 1170 25
+ 1 251
= 474 1172
spec 15 116 195
spec 1173 1 1174
refl 1169
law 1176
subst 1171 117 463 1175 1177
+ 1163 1
+ 17 474
= 1179 1180
+ 437 1
= 1182 752
all 1183
spec 23 5 195
spec 1184 116 1185
spec 1181 1 1186
subst 1165 1169 1166 1178 1187
subst 1165 1166 1157 1168 1188
= 1159 13
spec 1173 5 1174
refl 1158
law 1192
subst 1190 460 836 1191 1193
subst 1161 1162 1157 1189 1194
subst 1160 1158 1157 1195 1193
+ 116 13
+ 5 17
+ 251 1198
= 1199 1
+ 1 460
+ 5 1149
= 1202 8
refl 1201
law 1204
subst 1203 460 836 1191 1205
+ 785 8
+ 5 981
= 1207 1208
all 1209
spec 34 116 195
spec 1210 1 1211
spec 476 5 1212
subst 1200 1201 1157 1206 1213
= 1145 474
refl 1142
law 1216
subst 1215 8 13 714 1217
subst 1146 1197 1157 1214 1218
subst 1146 1157 1158 1196 1219
subst 1147 460 101 1156 1220
subst 1146 102 17 822 1221
mp 1143 1144 1222
intro 1223
mp 1141 195 1224
intro 1225
gen 1226
mp 105 195 1227
intro 1228
dne 1229
mp 1137 195 1230
intro 1231
gen 1232
mp 105 195 1233
intro 1234
dne 1235
intro 1236
intro 1237
gen 1238
gen 1239
gen 1240
mp 115 1133 1241
intro 1242
= 492 1
spec 95 0 195
= 574 1
subst 1246 5 1 195 700
mp 1244 1245 1247
intro 1248
intro 1249
gen 1250
gen 1251
mp 100 1243 1252
intro 1253
spec 89 1 195
spec 3 1 195
mp 3 1255 1256
intro 1257
gen 1258
mp 92 1254 1259
intro 1260
spec 84 51 195
spec 53 1 195
mp 53 1262 1263
intro 1264
gen 1265
mp 87 1261 1266
intro 1267
+ 101 17
* 1269 5
= 1270 1
* 1 18
* 5 1269
= 1273 1
+ 942 64
+ 792 842
= 1276 1
+ 70 64
+ 124 842
+ 124 1
= 1279 1280
spec 66 1 195
spec 65 5 1282
refl 1278
law 1284
subst 1281 64 59 1283 1285
+ 1 842
= 1276 1287
spec 65 17 1282
refl 1275
law 1290
subst 1288 942 70 1289 1291
subst 1277 1278 77 1286 1292
* 5 102
+ 792 59
= 1294 1295
spec 74 1 195
spec 73 17 1297
spec 1296 5 1298
subst 1274 1275 77 1293 1299
* 1269 1
* 1 1269
= 1301 1302
spec 66 18 195
spec 1303 1 1304
subst 1271 1272 77 1300 1305
gen 1306
gen 1307
gen 1308
mp 81 1268 1309
intro 1310
* 17 680
* 17 153
+ 69 1313
= 1312 1314
imp 72 1315
all 1316
* 5 490
+ 59 210
= 1318 1319
ind 72
* 17 492
= 1322 1
+ 59 0
+ 69 0
+ 69 1
= 1325 1326
* 17 0
= 1 1328
refl 210
law 1330
subst 1329 210 0 333 1331
refl 1324
law 1333
subst 1327 0 210 1332 1334
= 1 1325
add0 59
law 1337
subst 1336 1324 59 1338 1334
subst 314 1324 1319 1335 1339
= 1322 70
refl 1318
law 1342
subst 1341 490 1 496 1343
subst 1323 59 1319 1340 1344
mp 1320 1321 1345
* 101 694
= 1347 1
* 17 9
s 18
* 101 1350
= 1351 1
+ 68 17
* 101 18
+ 1354 101
= 1355 1
+ 71 17
* 101 17
+ 1358 124
+ 1359 101
= 1360 1
+ 70 17
+ 69 1362
+ 124 101
+ 1358 1364
+ 1358 1
= 1365 1366
* 101 6
= 1 1368
mulS 17 1
law 1370
refl 1313
law 1372
subst 1369 1313 1362 1371 1373
refl 1363
law 1375
subst 1367 1362 1313 1374 1376
+ 1359 1
+ 1358 1280
= 1378 1379
* 116 101
+ 1381 5
+ 1382 1
+ 1381 8
= 1383 1384
all 1385
spec 23 69 195
spec 1386 70 1387
spec 1380 17 1388
subst 1361 1363 1314 1377 1389
= 1355 449
refl 1353
law 1392
subst 1391 68 71 195 1393
subst 1356 1357 1314 1390 1394
mulS 17 8
law 1396
subst 1352 1353 1314 1395 1397
= 1347 241
addS 5 1
law 1400
refl 1312
law 1402
subst 1399 680 9 1401 1403
subst 1348 1349 1314 1398 1404
intro 1405
gen 1406
mp 1317 1346 1407
gen 1408
gen 1409
mp 75 1311 1410
intro 1411
* 5 153
* 153 5
= 1413 1414
imp 65 1415
all 1416
= 207 48
ind 65
* 0 5
= 1 1420
spec 49 1 195
refl 48
law 1423
subst 1421 48 0 1422 1424
subst 211 0 48 1425 217
mp 1418 1419 1426
* 17 6
= 1428 1
+ 59 5
+ 69 17
= 1431 1
+ 64 5
* 6 17
= 1 1434
spec 62 1 195
spec 61 5 1436
refl 1414
law 1438
subst 1435 1414 1433 1437 1439
= 1431 42
refl 1430
law 1442
subst 1441 59 64 195 1443
subst 1432 1433 1414 1440 1444
mulS 5 1
law 1446
subst 1429 1430 1414 1445 1447
intro 1448
gen 1449
mp 1417 1427 1450
gen 1451
mp 67 1412 1452
intro 1453
* 6 153
+ 1413 153
= 1455 1456
imp 61 1457
all 1458
* 153 0
+ 207 0
= 1460 1461
ind 61
* 6 0
= 1464 1
+ 210 0
= 1 1466
add0 207
law 1468
refl 1461
law 1470
subst 1467 1461 207 1469 1471
= 1 210
refl 207
law 1474
subst 1473 207 0 217 1475
subst 285 207 1461 1472 1476
mul0 153
law 1478
subst 1465 0 1461 1477 1479
mp 1462 1463 1480
* 141 6
= 1482 1
+ 58 6
* 141 5
+ 1485 141
= 1486 1
+ 60 6
+ 69 5
+ 1489 141
= 1490 1
+ 60 5
s 1492
+ 1489 17
s 1494
= 1495 1
+ 1430 1
s 1497
+ 1431 5
s 1499
= 1500 1
+ 1430 153
+ 1431 6
= 1503 682
= 1 1428
refl 1413
law 1506
subst 1505 1413 1430 1447 1507
refl 1502
law 1509
subst 1504 1430 1413 1508 1510
= 1 1503
addS 1430 1
law 1513
subst 1512 1502 1498 1514 1510
subst 1501 1502 1456 1511 1515
= 1495 153
+ 1489 1
+ 1326 5
= 1518 1519
+ 1358 5
+ 1521 1
+ 1366 5
= 1522 1523
all 1524
spec 29 59 195
spec 1525 1 1526
spec 1520 5 1527
refl 1493
law 1529
subst 1517 1492 1497 1528 1530
subst 1496 1498 1456 1516 1531
addS 60 5
law 1533
subst 1491 1493 1456 1532 1534
= 1486 686
refl 1484
law 1537
subst 1536 58 60 195 1538
subst 1487 1488 1456 1535 1539
mulS 6 1
law 1541
subst 1483 1484 1456 1540 1542
intro 1543
gen 1544
mp 1459 1481 1545
gen 1546
mp 63 1454 1547
intro 1548
* 51 153
= 1550 153
imp 56 1551
all 1552
* 51 0
= 1554 0
ind 56
mul0 51
law 1557
mp 1555 1556 1558
* 51 6
= 1560 1
+ 55 51
* 51 5
+ 1563 51
= 1564 1
+ 55 0
s 1566
+ 1563 0
s 1568
= 1569 1
s 55
s 1563
= 1572 153
refl 1571
law 1574
subst 1573 55 1 195 1575
= 1569 153
add0 55
law 1578
refl 1567
law 1580
subst 1577 1566 55 1579 1581
subst 1570 1571 153 1576 1582
addS 55 0
law 1584
subst 1565 1567 153 1583 1585
mulS 51 1
law 1587
subst 1561 1562 153 1586 1588
intro 1589
gen 1590
mp 1553 1559 1591
mp 57 1549 1592
intro 1593
* 5 51
= 1595 1
+ 207 1
+ 210 5
= 1598 1
= 1598 13
refl 1597
law 1601
subst 1600 207 0 217 1602
subst 1599 2 1 1256 1603
mulS 1 0
law 1605
subst 1596 1597 1 1604 1606
gen 1607
mp 54 1594 1608
intro 1609
* 0 153
= 1611 0
imp 49 1612
all 1613
* 0 0
= 1615 0
ind 49
mul0 0
law 1618
mp 1616 1617 1619
* 0 6
= 1621 1
+ 48 0
+ 1420 0
= 1624 1
add0 48
law 1626
subst 1625 48 0 195 1627
mulS 0 1
law 1629
subst 1622 1623 0 1628 1630
intro 1631
gen 1632
mp 1614 1620 1633
mp 50 1610 1634
intro 1635
= 102 25
= 101 17
imp 1637 1638
= 117 8
= 116 5
imp 1640 1641
all 1642
spec 40 17 195
spec 1643 5 1644
spec 1639 1 1645
= 437 1
+ 5 101
= 1648 1
spec 14 5 485
subst 1649 13 8 1650 195
= 102 449
spec 15 17 195
spec 1652 1 1653
subst 1647 42 8 1651 1654
mp 36 1646 1655
intro 1656
gen 1657
gen 1658
gen 1659
mp 47 1636 1660
intro 1661
+ 17 153
= 1663 680
imp 1664 37
imp 38 1665
all 1666
= 492 490
imp 1668 93
ind 38
= 17 1
subst 1246 490 1 496 195
subst 1671 492 1 1672 703
intro 1673
mp 1669 1670 1674
s 25
= 1676 9
inj 25 8
law 1678
s 437
= 1680 1
+ 101 6
= 1682 1
subst 1683 680 9 1401 195
= 1 1682
addS 17 1
law 1686
refl 1663
law 1688
subst 1685 1663 1676 1687 1689
subst 1681 1663 9 1684 1690
mp 1677 1679 1691
mp 36 195 1692
intro 1693
intro 1694
gen 1695
mp 1667 1675 1696
gen 1697
gen 1698
mp 41 1662 1699
intro 1700
+ 101 18
= 1702 1
+ 1269 5
= 1704 1
+ 1198 1
+ 17 101
+ 1707 1
+ 17 102
= 1708 1709
spec 1184 17 1185
spec 1710 1 1711
= 1704 13
spec 1652 5 1653
refl 19
law 1715
subst 1713 18 1198 1714 1716
subst 1705 1706 31 1712 1717
= 1 1704
+ 1269 1
+ 101 25
= 1720 1721
= 1158 1142
all 1723
spec 23 17 195
spec 1724 5 1725
spec 1722 1 1726
subst 1719 19 20 1727 1716
subst 1703 19 31 1718 1728
gen 1729
gen 1730
gen 1731
mp 35 1701 1732
intro 1733
+ 17 13
+ 437 17
= 1 1736
spec 1724 1 1725
spec 1183 5 1738
refl 26
law 1740
subst 1737 26 1735 1739 1741
= 1702 102
refl 20
law 1744
subst 1743 8 13 714 1745
subst 1703 1735 26 1742 1746
subst 1705 20 26 1747 1727
gen 1748
gen 1749
gen 1750
mp 30 1734 1751
intro 1752
+ 18 153
+ 17 680
= 1754 1755
imp 21 1756
all 1757
+ 8 0
+ 5 490
= 1759 1760
ind 21
+ 18 0
= 1763 1
= 18 25
= 1 492
refl 490
law 1767
subst 1766 490 1 496 1768
refl 8
law 1770
subst 1765 1 490 1769 1771
add0 8
law 1773
subst 1764 8 1760 1772 1774
mp 1761 1762 1775
+ 1269 6
= 1777 1
s 19
s 1704
= 1780 1
s 20
s 1702
= 1783 1
+ 17 9
+ 101 1350
= 1786 102
= 1 694
subst 1788 680 9 1401 762
refl 1785
law 1790
subst 1787 9 680 1789 1791
= 1 1786
addS 17 8
law 1794
subst 1793 1785 1782 1795 1791
subst 1784 1785 1755 1792 1796
= 1780 153
refl 1779
law 1799
subst 1798 19 20 195 1800
subst 1781 1782 1755 1797 1801
addS 18 1
law 1803
subst 1778 1779 1755 1802 1804
intro 1805
gen 1806
mp 1758 1776 1807
gen 1808
gen 1809
mp 24 1753 1810
intro 1811
+ 153 5
= 680 1813
imp 14 1814
all 1815
= 490 2
ind 14
+ 0 5
= 1 1819
refl 2
law 1821
subst 1820 2 1 1256 1822
subst 1244 1 2 1823 496
mp 1817 1818 1824
= 1350 1
s 13
+ 6 17
= 1 1828
spec 11 1 195
spec 10 5 1830
refl 1813
law 1832
subst 1829 1813 1827 1831 1833
= 1350 153
refl 9
law 1836
subst 1835 8 13 195 1837
subst 1826 1827 1813 1834 1838
subst 695 9 1813 1839 1401
intro 1840
gen 1841
mp 1816 1825 1842
gen 1843
mp 16 1812 1844
intro 1845
+ 6 153
s 680
= 1847 1848
imp 10 1849
all 1850
+ 153 0
= 1852 491
ind 10
+ 6 0
= 1855 1
subst 604 1 490 1769 627
add0 153
law 1858
subst 1856 153 491 1857 1859
mp 1853 1854 1860
+ 141 6
= 1862 1
s 7
s 696
= 1865 1
s 9
s 1350
= 1868 153
refl 1867
law 1870
subst 1869 9 680 1789 1871
= 1865 153
refl 1864
law 1874
subst 1873 7 9 195 1875
subst 1866 1867 1848 1872 1876
addS 6 1
law 1878
subst 1863 1864 1848 1877 1879
intro 1880
gen 1881
mp 1851 1861 1882
gen 1883
mp 12 1846 1884
intro 1885
+ 0 153
= 1887 153
imp 3 1888
all 1889
+ 0 0
= 1891 0
ind 3
add0 0
law 1894
mp 1892 1893 1895
+ 0 6
= 1897 1
s 2
s 1819
= 1900 153
refl 1899
law 1902
subst 1901 2 1 195 1903
addS 0 1
law 1905
subst 1898 1899 153 1904 1906
intro 1907
gen 1908
mp 1890 1896 1909
mp 4 1886 1910"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((n1 * n2) = n0) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → ((n0 = 0) → (((n2 = 0) → ((n3 = (Nat.succ 0)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (((n1 * n2) = n0) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → ((n0 = 0) → ((n2 = 0) ∧ (n3 = (Nat.succ 0))))))))))) :=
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
