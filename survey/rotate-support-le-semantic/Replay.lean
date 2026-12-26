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
s 0
v n0
+ 1 2
v n3
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
z
= 1 11
v n1
s 13
= 2 14
imp 12 15
s 11
+ 17 2
= 18 5
imp 19 7
all 20
imp 21 7
+ 14 2
= 23 5
imp 24 7
all 25
imp 26 7
* 5 2
+ 28 13
= 29 1
imp 30 7
all 31
imp 32 7
imp 33 7
imp 27 34
imp 35 7
imp 22 36
imp 37 7
imp 16 38
imp 39 7
imp 10 40
+ 5 2
= 42 0
imp 43 7
all 44
imp 45 7
= 2 13
imp 46 47
imp 48 7
imp 41 49
imp 50 7
imp 51 48
all 52
all 53
all 54
= 3 4
imp 56 7
all 57
imp 58 7
imp 59 15
imp 51 60
all 61
all 62
all 63
= 3 1
imp 65 7
all 66
imp 67 7
= 14 11
imp 69 15
= 18 1
imp 71 7
all 72
imp 73 7
= 23 1
imp 75 7
all 76
imp 77 7
* 1 2
+ 79 13
= 80 1
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 74 87
imp 88 7
imp 70 89
imp 90 7
imp 68 91
= 3 0
imp 93 7
all 94
imp 95 7
imp 96 47
imp 97 7
imp 92 98
imp 99 7
= 2 11
imp 100 101
all 102
all 103
s 5
+ 105 2
v n4
= 106 107
imp 108 7
all 109
imp 110 7
= 4 11
= 13 17
imp 112 113
= 18 107
imp 115 7
all 116
imp 117 7
= 3 107
imp 119 7
all 120
imp 121 7
* 107 2
+ 123 0
= 124 17
imp 125 7
all 126
imp 127 7
imp 128 7
imp 122 129
imp 130 7
imp 118 131
imp 132 7
imp 114 133
imp 134 7
+ 0 13
= 2 136
imp 112 137
= 23 107
imp 139 7
all 140
imp 141 7
+ 123 13
+ 4 0
= 143 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 142 149
imp 150 7
imp 118 151
imp 152 7
imp 138 153
imp 154 7
= 2 1
imp 155 156
imp 135 157
imp 111 158
all 159
all 160
all 161
all 162
= 13 11
imp 164 101
= 18 0
imp 166 7
all 167
imp 168 7
= 23 0
imp 170 7
all 171
imp 172 7
* 0 2
+ 174 13
= 175 11
imp 176 7
all 177
imp 178 7
imp 179 7
imp 173 180
imp 181 7
imp 169 182
imp 183 7
imp 165 184
imp 185 7
imp 186 101
all 187
all 188
s 107
= 3 190
imp 191 7
all 192
imp 193 7
= 5 11
imp 195 15
= 18 190
imp 197 7
all 198
imp 199 7
= 23 190
imp 201 7
all 202
imp 203 7
* 190 2
+ 205 13
= 206 1
imp 207 7
all 208
imp 209 7
imp 210 7
imp 204 211
imp 212 7
imp 200 213
imp 214 7
imp 196 215
imp 216 7
imp 194 217
+ 190 2
= 219 0
imp 220 7
all 221
imp 222 7
imp 223 47
imp 224 7
imp 218 225
imp 226 7
= 42 107
imp 228 7
all 229
imp 230 7
= 13 0
imp 231 232
+ 107 2
= 234 4
imp 235 7
all 236
imp 237 7
= 13 1
imp 238 239
imp 240 7
imp 233 241
imp 242 7
imp 243 156
imp 227 244
all 245
all 246
all 247
all 248
imp 249 7
imp 189 250
imp 251 7
imp 252 7
imp 163 253
imp 254 7
imp 255 7
imp 104 256
imp 257 7
imp 258 7
imp 64 259
imp 260 7
imp 261 7
imp 55 262
imp 263 7
= 136 2
+ 4 2
= 266 13
imp 267 7
all 268
imp 269 7
imp 265 270
all 271
all 272
all 273
= 3 13
imp 275 7
all 276
imp 277 7
+ 13 2
= 279 0
imp 280 7
all 281
imp 282 7
imp 283 7
imp 278 284
all 285
all 286
v n6
+ 288 4
v n5
= 289 290
+ 288 0
= 292 107
+ 288 13
= 294 2
= 42 190
imp 296 7
all 297
imp 298 7
imp 195 239
+ 205 0
= 301 5
imp 302 7
all 303
imp 304 7
imp 305 7
imp 194 306
imp 307 7
imp 200 308
imp 309 7
imp 300 310
imp 311 7
imp 299 312
= 219 4
imp 314 7
all 315
imp 316 7
imp 317 232
imp 318 7
imp 313 319
imp 320 7
s 288
+ 322 2
= 323 290
imp 324 7
all 325
imp 326 7
= 2 107
imp 327 328
imp 321 329
imp 295 330
imp 293 331
imp 291 332
all 333
all 334
all 335
all 336
all 337
all 338
all 339
= 107 290
= 2 288
imp 341 342
imp 321 343
imp 295 344
imp 293 345
imp 291 346
all 347
all 348
all 349
all 350
all 351
all 352
all 353
s 290
+ 355 2
= 356 288
imp 357 7
all 358
imp 359 7
= 2 190
imp 360 361
imp 321 362
imp 295 363
imp 293 364
imp 291 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372
imp 373 7
imp 354 374
imp 375 7
imp 376 7
imp 340 377
imp 378 7
imp 379 7
imp 287 380
imp 381 7
imp 382 7
imp 274 383
imp 384 7
imp 385 7
imp 264 386
imp 387 7
* 190 13
s 389
= 42 390
imp 391 7
all 392
imp 393 7
* 2 390
+ 395 4
= 0 396
imp 397 7
all 398
imp 399 7
imp 400 7
imp 394 401
imp 402 7
= 3 288
imp 404 7
all 405
imp 406 7
v n7
* 1 408
s 409
= 23 410
imp 411 7
all 412
imp 413 7
v n8
* 2 410
+ 416 13
= 415 417
imp 418 7
all 419
imp 420 7
imp 421 7
imp 414 422
imp 423 7
* 1 4
s 425
= 23 426
imp 427 7
all 428
imp 429 7
* 2 426
+ 431 13
= 107 432
imp 433 7
all 434
imp 435 7
imp 436 7
imp 430 437
imp 438 7
imp 424 439
imp 407 440
all 441
all 442
imp 443 7
imp 403 444
imp 445 7
imp 446 7
all 447
imp 448 7
imp 449 7
all 450
imp 451 7
all 452
all 453
all 454
all 455
* 17 13
s 457
= 356 458
imp 459 7
all 460
imp 461 7
* 2 458
+ 463 290
= 0 464
imp 465 7
all 466
imp 467 7
imp 468 7
imp 462 469
imp 470 7
= 3 290
imp 472 7
all 473
imp 474 7
+ 408 2
= 476 13
imp 477 7
all 478
imp 479 7
= 23 288
imp 481 7
all 482
imp 483 7
s 14
+ 485 2
s 1
* 487 4
s 488
= 486 489
imp 490 7
all 491
imp 492 7
* 2 489
+ 494 14
= 107 495
imp 496 7
all 497
imp 498 7
imp 499 7
imp 493 500
imp 501 7
imp 484 502
imp 480 503
imp 439 504
imp 475 505
all 506
all 507
+ 290 4
+ 509 2
= 510 107
imp 511 7
all 512
imp 513 7
s 509
+ 515 2
* 5 13
s 517
= 516 518
imp 519 7
all 520
imp 521 7
* 2 518
+ 523 509
= 0 524
imp 525 7
all 526
imp 527 7
imp 528 7
imp 522 529
imp 530 7
imp 514 531
imp 508 532
imp 471 533
all 534
all 535
all 536
all 537
all 538
imp 539 7
imp 456 540
imp 541 7
imp 542 7
imp 388 543
imp 544 7
= 18 4
imp 546 7
all 547
imp 548 7
+ 0 2
= 550 4
imp 551 7
all 552
imp 553 7
imp 47 7
imp 51 555
imp 554 556
imp 549 557
all 558
all 559
all 560
imp 561 7
imp 545 562
imp 563 7"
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
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
= 7 17
imp 223 89
all 224
imp 225 89
imp 200 226
all 227
all 228
s 127
+ 230 1
v n5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 230 5
+ 238 112
= 239 232
* 230 1
+ 241 17
= 242 232
imp 243 204
imp 240 244
imp 237 245
all 246
all 247
all 248
all 249
all 250
all 251
s 112
+ 253 1
= 254 232
imp 255 89
all 256
imp 257 89
* 127 112
+ 259 17
= 260 232
imp 261 89
imp 258 262
imp 263 89
= 7 232
imp 265 89
all 266
imp 267 89
* 127 5
+ 269 1
= 270 232
imp 271 89
imp 268 272
imp 273 89
= 112 5
= 17 1
imp 276 89
imp 275 277
imp 278 89
imp 274 279
imp 264 280
all 281
all 282
all 283
all 284
all 285
all 286
= 17 0
= 5 112
imp 288 289
= 216 112
imp 291 89
all 292
imp 293 89
= 169 112
imp 295 89
all 296
imp 297 89
* 112 1
+ 299 17
= 300 127
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 294 307
imp 308 89
imp 290 309
imp 310 89
= 1 112
imp 288 312
= 7 112
imp 314 89
all 315
imp 316 89
+ 299 5
= 318 127
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 294 325
imp 326 89
imp 313 327
imp 328 89
imp 329 104
imp 311 330
all 331
all 332
all 333
all 334
= 5 0
imp 336 191
= 216 17
imp 338 89
all 339
imp 340 89
+ 70 5
= 342 0
imp 343 89
all 344
imp 345 89
imp 346 89
imp 226 347
imp 348 89
imp 341 349
imp 350 89
imp 337 351
imp 352 89
imp 353 191
all 354
all 355
imp 186 89
imp 357 204
all 358
all 359
s 135
+ 361 1
= 362 18
imp 363 89
all 364
imp 365 89
= 254 17
imp 367 89
all 368
imp 369 89
imp 366 370
all 371
all 372
all 373
= 216 6
imp 375 89
all 376
imp 377 89
all 378
= 216 69
imp 380 89
all 381
imp 382 89
imp 220 383
imp 341 384
all 385
all 386
= 299 17
imp 388 89
all 389
imp 390 89
= 299 69
imp 392 89
all 393
imp 394 89
imp 391 395
all 396
all 397
all 398
imp 173 108
all 400
all 401
= 25 69
imp 403 89
all 404
imp 405 89
imp 220 406
all 407
all 408
= 8 112
imp 410 89
all 411
imp 412 89
= 59 17
imp 414 89
all 415
imp 416 89
imp 413 417
imp 220 418
all 419
imp 121 89
imp 420 421
imp 422 89
imp 423 89
imp 220 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
= 7 253
imp 432 89
all 433
imp 434 89
* 253 1
+ 436 5
= 437 17
imp 438 89
all 439
imp 440 89
imp 441 89
imp 435 442
imp 443 89
imp 444 89
all 445
imp 446 89
all 447
all 448
* 168 112
s 450
= 7 451
imp 452 89
all 453
imp 454 89
* 451 1
+ 456 5
= 457 127
imp 458 89
all 459
imp 460 89
imp 461 89
imp 455 462
imp 463 89
* 1 451
+ 465 5
= 127 466
imp 467 89
all 468
imp 469 89
imp 470 89
imp 455 471
imp 472 89
imp 464 473
all 474
all 475
all 476
all 477
imp 473 89
all 479
imp 480 89
all 481
all 482
all 483
* 5 5
* 5 485
s 486
= 58 487
imp 488 89
all 489
imp 490 89
imp 220 491
all 492
* 112 17
* 494 59
* 148 70
= 495 496
all 497
all 498
all 499
all 500
= 216 127
imp 502 89
all 503
imp 504 89
= 8 127
imp 506 89
all 507
imp 508 89
= 59 232
imp 510 89
all 511
imp 512 89
imp 509 513
imp 220 514
all 515
= 25 112
imp 517 89
all 518
imp 519 89
* 168 232
s 521
* 522 5
* 253 232
s 524
* 525 1
s 526
= 523 527
imp 528 89
all 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 226 534
imp 520 535
imp 516 536
imp 505 537
all 538
all 539
all 540
all 541
s 70
* 5 543
+ 544 1
* 17 545
s 546
s 69
* 548 543
= 547 549
all 550
all 551
all 552
= 59 112
imp 554 89
all 555
imp 556 89
imp 204 557
imp 220 558
all 559
* 6 127
s 561
* 562 1
* 253 127
s 564
* 565 17
s 566
= 563 567
imp 568 89
all 569
imp 570 89
imp 317 571
all 572
imp 573 89
all 574
imp 575 89
imp 560 576
imp 341 577
all 578
all 579
s 436
+ 494 5
* 581 582
+ 17 583
* 1 582
+ 585 17
* 586 253
+ 587 5
= 584 588
all 589
all 590
all 591
all 592
= 169 565
imp 594 89
all 595
imp 596 89
* 1 565
+ 598 17
= 232 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 597 604
imp 605 89
* 565 1
= 607 5
imp 608 89
all 609
imp 610 89
+ 232 5
= 612 599
imp 613 89
all 614
imp 615 89
imp 616 89
imp 597 617
imp 618 89
imp 611 619
imp 606 620
all 621
all 622
all 623
all 624
all 625
= 59 127
imp 627 89
all 628
imp 629 89
imp 413 630
imp 220 631
all 632
= 5 599
imp 634 89
all 635
imp 636 89
imp 637 89
imp 597 638
imp 639 89
= 169 232
imp 641 89
all 642
imp 643 89
v n6
* 168 645
s 646
= 7 647
imp 648 89
all 649
imp 650 89
v n7
* 1 647
+ 653 5
= 652 654
imp 655 89
all 656
imp 657 89
imp 658 89
imp 651 659
imp 660 89
= 112 654
imp 662 89
all 663
imp 664 89
imp 665 89
imp 651 666
imp 667 89
imp 661 668
imp 644 669
all 670
all 671
imp 672 89
imp 640 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 413 678
imp 633 679
imp 294 680
all 681
all 682
all 683
all 684
imp 473 509
all 686
all 687
all 688
all 689
= 169 253
imp 691 89
all 692
imp 693 89
+ 436 17
= 695 127
imp 696 89
all 697
imp 698 89
imp 699 89
imp 694 700
imp 701 89
= 437 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 435 707
imp 708 89
imp 709 104
imp 702 710
all 711
all 712
all 713
all 714
imp 473 464
all 716
all 717
all 718
all 719
= 7 565
imp 721 89
all 722
imp 723 89
+ 598 5
= 232 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 724 730
imp 731 89
imp 732 104
imp 606 733
all 734
all 735
all 736
all 737
all 738
= 128 5
imp 740 89
all 741
imp 742 89
* 168 127
s 744
= 7 745
imp 746 89
all 747
imp 748 89
* 1 745
+ 750 5
= 112 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 749 756
imp 757 89
imp 661 758
imp 644 759
all 760
all 761
imp 762 89
all 763
imp 764 89
imp 743 765
imp 420 766
imp 220 767
all 768
all 769
all 770
all 771
s 238
= 254 773
imp 774 89
all 775
imp 776 89
* 1 773
+ 778 112
= 17 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 777 784
imp 785 89
= 169 645
imp 787 89
all 788
imp 789 89
* 168 652
s 791
= 7 792
imp 793 89
all 794
imp 795 89
v n8
* 1 792
+ 798 5
= 797 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 796 804
imp 805 89
imp 806 473
imp 790 807
all 808
all 809
imp 810 89
imp 786 811
imp 812 89
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
all 819
all 820
all 821
all 822
= 168 0
= 1 6
imp 824 825
= 216 253
imp 827 89
all 828
imp 829 89
= 437 168
imp 831 89
all 832
imp 833 89
imp 834 89
imp 435 835
imp 836 89
imp 830 837
imp 838 89
imp 826 839
imp 840 89
imp 694 841
= 1 5
imp 370 843
imp 844 89
imp 842 845
imp 846 89
imp 847 844
all 848
all 849
all 850
imp 298 825
imp 847 852
all 853
all 854
all 855
= 169 168
imp 857 89
all 858
imp 859 89
= 6 0
imp 861 825
= 216 168
imp 863 89
all 864
imp 865 89
= 7 168
imp 867 89
all 868
imp 869 89
* 168 1
+ 871 5
= 872 168
imp 873 89
all 874
imp 875 89
imp 876 89
imp 870 877
imp 878 89
imp 866 879
imp 880 89
imp 862 881
imp 882 89
imp 860 883
= 169 17
imp 885 89
all 886
imp 887 89
imp 888 843
imp 889 89
imp 884 890
imp 891 89
imp 892 191
all 893
all 894
s 253
+ 896 1
= 897 127
imp 898 89
all 899
imp 900 89
= 112 0
= 5 51
imp 902 903
= 169 127
imp 905 89
all 906
imp 907 89
* 127 1
+ 909 17
= 910 51
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
imp 505 917
imp 918 89
imp 904 919
imp 920 89
= 1 18
imp 902 922
= 7 127
imp 924 89
all 925
imp 926 89
+ 909 5
+ 112 17
= 928 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 505 936
imp 937 89
imp 923 938
imp 939 89
= 1 168
imp 940 941
imp 921 942
imp 901 943
all 944
all 945
all 946
all 947
= 169 230
imp 949 89
all 950
imp 951 89
= 253 0
imp 953 825
= 216 230
imp 955 89
all 956
imp 957 89
= 7 230
imp 959 89
all 960
imp 961 89
+ 241 5
= 963 168
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 958 970
imp 971 89
imp 954 972
imp 973 89
imp 952 974
= 231 17
imp 976 89
all 977
imp 978 89
imp 979 843
imp 980 89
imp 975 981
imp 982 89
= 254 127
imp 984 89
all 985
imp 986 89
= 5 17
imp 987 988
= 5 168
imp 132 990
imp 991 89
imp 989 992
imp 993 89
imp 994 941
imp 983 995
all 996
all 997
all 998
all 999
= 18 1
imp 1001 121
all 1002
all 1003
all 1004
imp 204 89
imp 186 1006
all 1007
all 1008
+ 645 112
= 1010 232
+ 645 17
= 1012 127
+ 645 5
= 1014 1
= 254 230
imp 1016 89
all 1017
imp 1018 89
imp 953 990
= 242 253
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 952 1025
imp 1026 89
imp 958 1027
imp 1028 89
imp 1020 1029
imp 1030 89
imp 1019 1031
= 231 112
imp 1033 89
all 1034
imp 1035 89
imp 1036 988
imp 1037 89
imp 1032 1038
imp 1039 89
s 645
+ 1041 1
= 1042 232
imp 1043 89
all 1044
imp 1045 89
= 1 127
imp 1046 1047
imp 1040 1048
imp 1015 1049
imp 1013 1050
imp 1011 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
= 127 232
= 1 645
imp 1060 1061
imp 1040 1062
imp 1015 1063
imp 1013 1064
imp 1011 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
+ 233 1
= 1074 645
imp 1075 89
all 1076
imp 1077 89
= 1 230
imp 1078 1079
imp 1040 1080
imp 1015 1081
imp 1013 1082
imp 1011 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
* 51 5
s 1092
= 1074 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 232
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
+ 652 1
= 1107 5
imp 1108 89
all 1109
imp 1110 89
= 7 645
imp 1112 89
all 1113
imp 1114 89
s 6
+ 1116 1
s 168
* 1118 112
s 1119
= 1117 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 6
= 127 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1115 1133
imp 1111 1134
imp 473 1135
imp 644 1136
all 1137
all 1138
+ 1014 1
= 1140 232
imp 1141 89
all 1142
imp 1143 89
s 1014
+ 1145 1
* 6 17
s 1147
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 1014
= 112 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1144 1161
imp 509 1162
all 1163
imp 1139 1164
imp 1106 1165
all 1166
all 1167
all 1168
all 1169
all 1170
+ 232 112
+ 1172 1
= 1173 127
imp 1174 89
all 1175
imp 1176 89
s 1172
+ 1178 1
* 253 5
s 1180
= 1179 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 1172
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
imp 1177 1194
imp 1139 1195
imp 1106 1196
all 1197
all 1198
all 1199
all 1200
all 1201
imp 843 89
imp 847 1203
imp 520 1204
imp 294 1205
all 1206
all 1207
all 1208
imp 1000 89
imp 356 1210
imp 1211 89
imp 1212 89
imp 948 1213
imp 1214 89
imp 1215 89
imp 895 1216
imp 1217 89
imp 1218 89
imp 856 1219
imp 1220 89
imp 1221 89
imp 851 1222
imp 1223 89
imp 1091 89
imp 1073 1225
imp 1226 89
imp 1227 89
imp 1059 1228
imp 1229 89
imp 1230 89
imp 1009 1231
imp 1232 89
imp 1233 89
imp 1005 1234
imp 1235 89
imp 1236 89
imp 1224 1237
imp 1238 89
imp 1202 89
imp 823 1240
imp 1241 89
imp 1242 89
imp 1239 1243
imp 1244 89
hyp
mp 851 1246 1246
mp 856 1246 1246
mp 895 1246 1246
mp 948 1246 1246
mp 356 1246 1246
mp 1000 1251 1246
intro 1252
mp 1212 1250 1253
intro 1254
mp 1215 1249 1255
intro 1256
mp 1218 1248 1257
intro 1258
mp 1221 1247 1259
intro 1260
mp 1224 1246 1261
mp 1005 1246 1246
mp 1009 1246 1246
mp 1059 1246 1246
mp 1073 1246 1246
mp 1091 1266 1246
intro 1267
mp 1227 1265 1268
intro 1269
mp 1230 1264 1270
intro 1271
mp 1233 1263 1272
intro 1273
mp 1236 1262 1274
intro 1275
mp 1239 1246 1276
mp 823 1246 1246
mp 1202 1278 1246
intro 1279
mp 1242 1277 1280
intro 1281
mp 1245 1246 1282
mp 1209 1283 1246
intro 1284
intro 1285
imp 298 89
= 0 17
= 0 1
imp 1289 89
imp 220 1290
spec 189 0 1246
spec 1291 17 1292
mp 294 1293 1246
subst 104 5 17 1246 1246
refl 1
law 1296
subst 843 1 0 1246 1297
subst 1289 1 17 1295 1298
mp 1288 1294 1299
intro 1300
intro 1301
= 254 253
imp 1303 89
all 1304
imp 1305 89
imp 824 941
= 437 253
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 435 1312
imp 1313 89
imp 830 1314
imp 1315 89
imp 1307 1316
imp 1317 89
imp 1306 1318
= 254 112
imp 1320 89
all 1321
imp 1322 89
= 1 17
imp 1323 1324
imp 1325 89
imp 1319 1326
imp 1327 89
= 231 230
imp 1329 89
all 1330
imp 1331 89
= 1 253
imp 953 1333
= 963 230
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 962 1339
imp 1340 89
imp 958 1341
imp 1342 89
imp 1334 1343
imp 1344 89
imp 1332 1345
= 231 127
imp 1347 89
all 1348
imp 1349 89
imp 1350 312
imp 1351 89
imp 1346 1352
imp 1353 89
imp 1354 191
spec 894 17 1246
spec 1355 1 1356
imp 953 194
= 242 6
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 952 1363
imp 1364 89
imp 958 1365
imp 1366 89
imp 1358 1367
imp 1368 89
imp 962 1369
= 231 5
imp 1371 89
all 1372
imp 1373 89
imp 1374 104
imp 1375 89
imp 1370 1376
imp 1377 89
subst 1378 5 17 1246 1246
mp 1328 1357 1379
mp 191 1302 1380
intro 1381
imp 413 276
imp 121 1383
spec 214 5 1246
spec 1384 17 1385
mp 520 1386 1246
= 254 5
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1392 413
spec 359 5 1246
spec 1393 17 1394
mp 1287 1395 1246
mp 117 1387 1396
mp 988 1382 1397
mp 1203 1246 1398
intro 1399
= 5 6
imp 1391 277
spec 189 5 1246
spec 1402 6 1403
spec 92 6 1246
mp 860 1404 1405
imp 953 941
= 963 253
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 962 1412
imp 1413 89
imp 958 1414
imp 1415 89
imp 1407 1416
imp 1417 89
imp 1019 1418
imp 1036 1324
imp 1420 89
imp 1419 1421
imp 1422 89
imp 987 941
imp 1423 1424
= 169 233
imp 1426 89
all 1427
imp 1428 89
= 230 0
imp 1430 825
= 216 233
imp 1432 89
all 1433
imp 1434 89
= 7 233
imp 1436 89
all 1437
imp 1438 89
* 233 1
+ 1440 5
= 1441 168
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1439 1446
imp 1447 89
imp 1435 1448
imp 1449 89
imp 1431 1450
imp 1451 89
imp 1429 1452
= 1074 17
imp 1454 89
all 1455
imp 1456 89
imp 1457 843
imp 1458 89
imp 1453 1459
imp 1460 89
imp 644 825
imp 1461 1462
all 1463
spec 855 17 1246
spec 1464 5 1465
spec 1425 1 1466
mp 847 1467 1246
mp 298 1468 1246
subst 843 1 5 1246 1297
subst 276 1 6 1469 1470
mp 1401 1406 1471
intro 1472
mp 1203 1246 1473
intro 1474
mp 1287 1400 1475
intro 1476
dne 1477
intro 1478
intro 1479
intro 1480
gen 1481
gen 1482
gen 1483
mp 1209 1286 1484
intro 1485
= 113 112
imp 1487 89
all 1488
imp 1489 89
= 1042 1093
imp 1491 89
all 1492
imp 1493 89
+ 1098 645
= 112 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1494 1500
imp 1501 89
= 232 466
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 455 1507
imp 1508 89
+ 797 1
= 1510 5
imp 1511 89
all 1512
imp 1513 89
= 7 652
imp 1515 89
all 1516
imp 1517 89
= 232 1126
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1124 1523
imp 1524 89
imp 1518 1525
imp 1514 1526
imp 1509 1527
imp 790 1528
all 1529
all 1530
= 8 232
imp 1532 89
all 1533
imp 1534 89
+ 652 5
+ 1536 1
= 1537 645
imp 1538 89
all 1539
imp 1540 89
s 1536
+ 1542 1
= 1543 1148
imp 1544 89
all 1545
imp 1546 89
+ 1153 1536
= 127 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 1541 1555
imp 1535 1556
all 1557
imp 1531 1558
imp 1502 1559
s 652
+ 1561 1
= 1562 1093
imp 1563 89
all 1564
imp 1565 89
+ 1098 652
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
= 169 652
imp 1575 89
all 1576
imp 1577 89
v n9
+ 1579 1
= 1580 5
imp 1581 89
all 1582
imp 1583 89
= 7 797
imp 1585 89
all 1586
imp 1587 89
imp 1588 1133
imp 1584 1589
imp 473 1590
imp 1578 1591
all 1592
all 1593
= 8 645
imp 1595 89
all 1596
imp 1597 89
+ 797 5
+ 1599 1
= 1600 652
imp 1601 89
all 1602
imp 1603 89
s 1599
+ 1605 1
= 1606 1148
imp 1607 89
all 1608
imp 1609 89
+ 1153 1599
= 112 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1610 1616
imp 1617 89
imp 1604 1618
imp 1598 1619
all 1620
imp 1594 1621
imp 1574 1622
all 1623
s 797
+ 1625 1
= 1626 1093
imp 1627 89
all 1628
imp 1629 89
+ 1098 797
= 17 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
v n10
+ 1639 1
= 1640 5
imp 1641 89
all 1642
imp 1643 89
= 7 1579
imp 1645 89
all 1646
imp 1647 89
imp 1648 1133
imp 1644 1649
imp 473 1650
imp 644 1651
all 1652
all 1653
+ 1579 5
+ 1655 1
= 1656 797
imp 1657 89
all 1658
imp 1659 89
s 1655
+ 1661 1
= 1662 1148
imp 1663 89
all 1664
imp 1665 89
+ 1153 1655
= 112 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 1660 1674
imp 509 1675
all 1676
imp 1654 1677
imp 1638 1678
all 1679
all 1680
s 1579
+ 1682 1
= 1683 1093
imp 1684 89
all 1685
imp 1686 89
+ 1098 1579
= 17 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
v n11
+ 1696 1
= 1697 5
imp 1698 89
all 1699
imp 1700 89
imp 1701 1134
imp 473 1702
imp 644 1703
all 1704
all 1705
+ 1639 5
+ 1707 1
= 1708 232
imp 1709 89
all 1710
imp 1711 89
s 1707
+ 1713 1
= 1714 1148
imp 1715 89
all 1716
imp 1717 89
+ 1153 1707
= 112 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
imp 1712 1726
imp 509 1727
all 1728
imp 1706 1729
imp 1695 1730
all 1731
all 1732
all 1733
spec 1170 127 1246
spec 1734 112 1735
spec 1681 17 1736
spec 1624 5 1737
spec 1560 1 1738
mp 1106 1739 1246
mp 1139 1740 1246
spec 1163 17 1741
spec 92 17 1246
mp 1490 1742 1743
mp 1177 1744 1246
intro 1745
intro 1746
intro 1747
gen 1748
gen 1749
gen 1750
gen 1751
gen 1752
mp 1202 1486 1753
intro 1754
+ 645 6
+ 1756 1
= 1757 232
imp 1758 89
all 1759
imp 1760 89
s 1756
+ 1762 1
* 1116 17
s 1764
= 1763 1765
imp 1766 89
all 1767
imp 1768 89
* 1 1765
+ 1770 1756
= 112 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1769 1776
imp 1777 89
imp 1761 1778
imp 927 1779
imp 1163 1780
all 1781
= 2 112
imp 1783 89
all 1784
imp 1785 89
+ 232 0
+ 1787 1
= 1788 127
imp 1789 89
all 1790
imp 1791 89
s 1787
+ 1793 1
= 1794 1093
imp 1795 89
all 1796
imp 1797 89
+ 1098 1787
= 17 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
imp 1792 1806
imp 1786 1807
ind 1163
* 51 17
s 1810
= 7 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 5
= 112 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
+ 127 0
= 1 1787
add0 127
law 1827
refl 1825
law 1829
subst 1826 1825 127 1828 1830
subst 1824 127 1825 1831 1246
intro 1832
intro 1833
mp 1808 1809 1834
= 1146 232
imp 1836 89
all 1837
imp 1838 89
= 7 1120
imp 1840 89
all 1841
imp 1842 89
+ 1125 5
= 127 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
+ 232 1
s 1852
+ 232 193
= 1145 1
+ 1 232
+ 51 1856
= 1 1756
= 1756 1
+ 232 216
+ 51 5
+ 645 1861
= 1862 1
+ 51 1852
+ 51 1014
= 1865 216
+ 645 1
+ 1 645
= 1867 1868
spec 15 232 1246
spec 1869 1 1870
refl 1864
law 1872
subst 1866 1852 1856 1871 1873
+ 645 216
+ 51 1867
= 1875 1876
+ 652 8
+ 5 1107
= 1878 1879
all 1880
spec 34 232 1246
spec 1881 51 1882
spec 1877 1 1883
subst 1863 1864 1857 1874 1884
= 1756 1867
= 6 1
+ 1 51
spec 15 1 1246
spec 14 51 1889
+ 5 51
= 1 1891
= 1891 1
+ 1 0
s 1894
+ 5 0
s 1896
= 1897 193
add0 1
law 1899
refl 1895
law 1901
subst 1898 1894 1 1900 1902
addS 1 0
law 1904
subst 1893 1895 193 1903 1905
refl 1888
law 1907
subst 1892 1888 193 1906 1908
subst 1887 1888 216 1890 1909
refl 1854
law 1911
subst 1886 193 216 1910 1912
subst 1859 1860 1857 1885 1913
subst 1858 1854 1857 1914 1912
+ 1856 51
+ 5 645
+ 1917 51
= 1918 1
+ 51 232
+ 1 1920
+ 5 216
+ 51 8
= 1922 1923
spec 34 1 1246
spec 33 51 1925
spec 1924 232 1926
+ 232 51
+ 1 1928
+ 645 51
+ 5 1930
= 1931 8
spec 1869 51 1870
refl 1929
law 1934
subst 1932 1928 1920 1933 1935
+ 1917 1
+ 5 1867
= 1937 1938
spec 23 1 1246
spec 22 232 1940
spec 1939 51 1941
subst 1919 1929 1921 1936 1942
subst 1919 1921 1857 1927 1943
s 1856
= 1 1918
+ 1856 0
s 1947
+ 1917 0
s 1949
= 1950 193
add0 1856
law 1952
refl 1948
law 1954
subst 1951 1947 1856 1953 1955
addS 1856 0
law 1957
subst 1919 1948 1945 1956 1958
refl 1916
law 1960
subst 1946 1916 1945 1959 1961
= 1145 193
refl 1853
law 1964
subst 1963 1852 1856 1871 1965
subst 1855 1945 1916 1962 1966
subst 1855 1916 1857 1944 1967
subst 1855 1857 1854 1915 1968
= 1867 1014
imp 1970 89
all 1971
imp 1972 89
= 232 751
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 749 1978
imp 1979 89
* 1118 127
s 1981
= 1117 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 6
= 232 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1518 1995
imp 1514 1996
imp 1980 1997
imp 790 1998
all 1999
spec 2000 1 1246
spec 1137 1852 2001
mp 927 2002 1246
= 25 168
imp 2004 89
all 2005
imp 2006 89
imp 186 108
imp 2007 2008
spec 125 1 1246
spec 124 193 2010
spec 2009 112 2011
spec 102 1 1246
mp 102 2012 2013
mp 927 2014 1246
mp 509 1246 2015
= 1140 1145
imp 2017 89
all 2018
imp 2019 89
+ 652 17
+ 2021 1
s 2021
= 2022 2023
imp 2024 89
all 2025
imp 2026 89
+ 2023 1
= 2028 5
imp 2029 89
all 2030
imp 2031 89
= 2022 5
imp 2033 89
all 2034
imp 2035 89
imp 2032 2036
imp 2027 2037
+ 797 112
+ 2039 1
= 2040 17
imp 2041 89
all 2042
imp 2043 89
= 2040 5
imp 2045 89
all 2046
imp 2047 89
imp 108 2048
imp 2044 2049
all 2050
spec 125 1852 1246
spec 2051 1853 2052
spec 2038 127 2053
spec 102 1852 1246
mp 2020 2054 2055
mp 1839 2056 1246
mp 1144 2016 2057
mp 1161 2003 2058
+ 645 0
+ 2060 1
= 2061 1014
imp 2062 89
all 2063
imp 2064 89
= 1867 2060
imp 2066 89
all 2067
imp 2068 89
+ 652 0
= 1107 2070
imp 2071 89
all 2072
imp 2073 89
+ 2070 1
= 2075 5
imp 2076 89
all 2077
imp 2078 89
imp 2079 1111
imp 2074 2080
= 1510 17
imp 2082 89
all 2083
imp 2084 89
imp 108 1514
imp 2085 2086
all 2087
spec 125 232 1246
spec 2088 1787 2089
spec 2081 1852 2090
= 232 1787
= 645 1
imp 2093 1111
spec 110 232 1246
spec 2094 1787 2095
= 1 2060
add0 232
law 2098
refl 1787
law 2100
subst 2097 1787 232 2099 2101
mp 2092 2096 2102
mp 2069 2091 2103
= 1140 1014
imp 2105 89
all 2106
imp 2107 89
= 2075 2021
imp 2109 89
all 2110
imp 2111 89
imp 2036 2079
imp 2112 2113
+ 797 0
+ 2115 1
= 2116 17
imp 2117 89
all 2118
imp 2119 89
= 2116 5
imp 2121 89
all 2122
imp 2123 89
imp 108 2124
imp 2120 2125
all 2126
spec 125 1787 1246
spec 2127 1852 2128
spec 2114 1852 2129
= 1867 645
imp 2131 89
all 2132
imp 2133 89
= 1107 652
imp 2135 89
all 2136
imp 2137 89
= 2075 1536
imp 2139 89
all 2140
imp 2141 89
imp 97 2142
imp 2138 2143
= 1510 797
imp 2145 89
all 2146
imp 2147 89
+ 797 17
+ 2149 1
= 2150 1599
imp 2151 89
all 2152
imp 2153 89
imp 108 2154
imp 2148 2155
all 2156
= 1580 112
imp 2158 89
all 2159
imp 2160 89
+ 1579 17
+ 2162 1
= 2163 135
imp 2164 89
all 2165
imp 2166 89
imp 108 2167
imp 2161 2168
all 2169
all 2170
spec 144 232 1246
spec 2171 232 2172
spec 2157 0 2173
spec 2144 1 2174
spec 92 232 1246
mp 2134 2175 2176
spec 97 1 1246
mp 97 2177 2178
mp 2065 2130 2179
= 1852 1852
imp 1015 2036
spec 110 1852 1246
spec 2182 1852 2183
refl 1852
law 2185
mp 2181 2184 2186
mp 2108 2180 2187
mp 2065 2104 2188
mp 1973 2059 2189
mp 1839 2190 1246
subst 1851 1853 1854 1969 2191
intro 2192
= 1 1145
subst 2194 1853 1857 1968 1965
subst 1859 1857 1853 2195 1914
subst 1598 1854 1853 2196 1246
mp 1839 2193 2197
intro 2198
mp 927 2199 1246
intro 2200
intro 2201
intro 2202
gen 2203
mp 1782 1835 2204
intro 2205
intro 2206
gen 2207
gen 2208
gen 2209
gen 2210
gen 2211
mp 1171 1755 2212
intro 2213
= 2021 1
+ 645 168
+ 652 253
= 2217 193
= 2217 1
+ 17 645
+ 51 2220
s 1012
+ 652 112
s 2223
= 1 2224
= 2224 1
+ 2220 51
+ 112 652
+ 2228 51
= 2229 1
+ 51 645
+ 17 2231
+ 112 216
+ 51 113
= 2233 2234
+ 127 8
+ 5 128
= 2236 2237
all 2238
spec 34 17 1246
spec 2239 51 2240
spec 2235 645 2241
+ 17 1930
+ 652 51
+ 112 2244
= 2245 113
+ 1 652
= 1107 2247
spec 15 645 1246
spec 2248 51 2249
refl 2243
law 2251
subst 2246 1930 2231 2250 2252
+ 2228 1
+ 112 1107
= 2254 2255
+ 127 5
+ 2257 1
= 2258 2236
all 2259
spec 23 17 1246
spec 2260 645 2261
spec 2256 51 2262
subst 2230 2243 2232 2253 2263
subst 2230 2232 2221 2242 2264
s 2220
= 1 2229
+ 2220 0
s 2268
+ 2228 0
s 2270
= 2271 193
add0 2220
law 2273
refl 2269
law 2275
subst 2272 2268 2220 2274 2276
addS 2220 0
law 2278
subst 2230 2269 2266 2277 2279
refl 2227
law 2281
subst 2267 2227 2266 2280 2282
= 2224 193
spec 2248 17 2249
refl 2222
law 2286
subst 2284 1012 2220 2285 2287
subst 2226 2266 2227 2283 2288
subst 2226 2227 2221 2265 2289
subst 2225 2222 2221 2290 2287
+ 51 17
+ 645 2292
+ 51 112
+ 652 2294
= 2295 1
+ 51 1012
+ 51 2223
= 2298 216
refl 2297
law 2300
subst 2299 1012 2220 2285 2301
+ 652 216
+ 51 1107
= 2303 2304
+ 797 8
+ 5 1510
= 2306 2307
all 2308
spec 34 645 1246
spec 2309 51 2310
spec 2305 17 2311
subst 2296 2297 2221 2302 2312
= 2217 1107
= 253 1
+ 17 51
+ 1 112
= 113 2317
spec 15 17 1246
spec 2318 51 2319
+ 112 51
= 1 2321
= 2321 1
+ 17 0
s 2324
+ 112 0
s 2326
= 2327 193
add0 17
law 2329
refl 2325
law 2331
subst 2328 2324 17 2330 2332
addS 17 0
law 2334
subst 2323 2325 168 2333 2335
refl 2316
law 2337
subst 2322 2316 168 2336 2338
subst 2315 2316 2292 2320 2339
refl 2216
law 2341
subst 2314 168 2292 2340 2342
subst 2219 2293 2221 2313 2343
subst 2219 2221 2222 2291 2344
subst 2218 1012 127 1246 2345
= 1107 2217
refl 5
law 2348
subst 1324 5 168 1246 2349
subst 2347 168 5 2350 2342
subst 2215 2216 230 2346 2351
= 1 2021
refl 1014
law 2354
subst 2353 1014 1 1246 2355
subst 104 1014 230 2352 2356
intro 2357
imp 1430 1333
= 1441 230
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 1439 2364
imp 2365 89
imp 1435 2366
imp 2367 89
imp 2359 2368
imp 2369 89
imp 237 2370
= 1074 127
imp 2372 89
all 2373
imp 2374 89
imp 2375 312
imp 2376 89
imp 2371 2377
imp 2378 89
= 231 232
imp 2380 89
all 2381
imp 2382 89
imp 2383 1333
imp 2379 2384
= 169 1041
imp 2386 89
all 2387
imp 2388 89
= 233 0
imp 2390 825
= 216 1041
imp 2392 89
all 2393
imp 2394 89
= 7 1041
imp 2396 89
all 2397
imp 2398 89
* 1041 1
+ 2400 5
= 2401 168
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 2395 2408
imp 2409 89
imp 2391 2410
imp 2411 89
imp 2389 2412
= 1042 17
imp 2414 89
all 2415
imp 2416 89
imp 2417 843
imp 2418 89
imp 2413 2419
imp 2420 89
imp 790 825
imp 2421 2422
all 2423
spec 855 112 1246
spec 2424 17 2425
spec 2385 5 2426
mp 1040 2427 1246
mp 987 2428 1246
mp 990 2358 2429
intro 2430
s 2228
+ 2432 1
+ 127 652
= 2433 2434
imp 2435 89
all 2436
imp 2437 89
s 2257
+ 2439 1
= 2440 612
imp 2441 89
all 2442
imp 2443 89
imp 2444 2383
s 612
+ 2446 1
= 2447 18
imp 2448 89
all 2449
imp 2450 89
imp 2451 1457
all 2452
spec 373 17 1246
spec 2453 112 2454
spec 2445 645 2455
+ 127 797
s 2457
+ 2458 1
= 2459 5
imp 2460 89
all 2461
imp 2462 89
+ 112 645
spec 2248 112 2249
+ 797 232
= 7 2466
imp 2467 89
all 2468
imp 2469 89
+ 797 127
s 2471
+ 2472 1
= 2473 5
imp 2474 89
all 2475
imp 2476 89
+ 652 127
= 1 2478
refl 1010
law 2480
subst 2479 1010 232 1246 2481
= 1 2223
refl 1012
law 2484
subst 2483 1012 127 1246 2485
subst 1518 127 1012 2486 1246
subst 2477 232 1010 2482 2487
subst 2470 1012 2220 2285 2488
subst 2463 1010 2464 2465 2489
mp 2438 2456 2490
mp 987 2431 2491
intro 2492
intro 2493
intro 2494
intro 2495
intro 2496
gen 2497
gen 2498
gen 2499
gen 2500
gen 2501
gen 2502
gen 2503
mp 1091 2214 2504
intro 2505
= 112 17
subst 1324 5 0 1246 2349
add0 645
law 2509
subst 2135 0 5 2508 2510
subst 104 1014 645 2511 2356
intro 2512
= 5 253
imp 953 2514
= 242 230
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 952 2520
imp 2521 89
imp 958 2522
imp 2523 89
imp 2515 2524
imp 2525 89
imp 1332 2526
imp 1350 289
imp 2528 89
imp 2527 2529
imp 2530 89
= 1074 233
imp 2532 89
all 2533
imp 2534 89
imp 1430 1079
= 1441 233
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 1439 2541
imp 2542 89
imp 1435 2543
imp 2544 89
imp 2536 2545
imp 2546 89
imp 2535 2547
= 1074 232
imp 2549 89
all 2550
imp 2551 89
imp 2552 1047
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2556 191
spec 894 112 1246
spec 2557 5 2558
= 17 193
imp 1430 2560
= 254 233
imp 2562 89
all 2563
imp 2564 89
+ 1440 112
= 2566 6
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 1435 2573
imp 2574 89
imp 2561 2575
imp 2576 89
imp 1439 2577
= 1074 5
imp 2579 89
all 2580
imp 2581 89
imp 2582 276
imp 2583 89
imp 2578 2584
imp 2585 89
refl 112
law 2587
subst 1047 112 17 1246 2588
subst 2586 17 112 2589 1246
mp 2531 2559 2590
mp 336 2513 2591
intro 2592
= 1010 1012
+ 1 127
= 2595 2317
= 127 112
imp 2596 2597
= 1856 13
= 232 5
imp 2599 2600
all 2601
spec 46 112 1246
spec 2602 17 2603
spec 2598 645 2604
= 2478 1
= 1 232
refl 127
law 2608
subst 2607 127 232 1246 2609
subst 2093 127 1012 2486 2610
subst 2606 232 1012 2611 1246
mp 2594 2605 2612
mp 2507 2593 2613
intro 2614
intro 2615
intro 2616
intro 2617
intro 2618
gen 2619
gen 2620
gen 2621
gen 2622
gen 2623
gen 2624
gen 2625
mp 1073 2506 2626
intro 2627
= 1107 2223
imp 2379 2376
imp 2421 2418
all 2631
spec 850 112 1246
spec 2632 17 2633
spec 2630 5 2634
mp 1040 2635 1246
mp 1036 2636 1246
subst 1324 5 17 2637 2349
subst 2629 17 5 2638 2485
subst 2215 1012 127 1246 2639
subst 104 1014 127 2640 2356
intro 2641
s 2434
+ 2643 1
= 2644 2228
imp 2645 89
all 2646
imp 2647 89
= 2447 2257
imp 2649 89
all 2650
imp 2651 89
imp 2652 2375
= 1146 18
imp 2654 89
all 2655
imp 2656 89
imp 2657 2417
all 2658
spec 373 112 1246
spec 2659 17 2660
spec 2653 645 2661
+ 232 797
s 2663
+ 2664 1
= 2665 5
imp 2666 89
all 2667
imp 2668 89
= 7 2471
imp 2670 89
all 2671
imp 2672 89
s 2466
+ 2674 1
= 2675 5
imp 2676 89
all 2677
imp 2678 89
subst 1115 232 1010 2482 1246
subst 2679 127 1012 2486 2680
subst 2673 1010 2464 2465 2681
subst 2669 1012 2220 2285 2682
mp 2648 2662 2683
mp 1036 2642 2684
intro 2685
intro 2686
intro 2687
intro 2688
intro 2689
gen 2690
gen 2691
gen 2692
gen 2693
gen 2694
gen 2695
gen 2696
mp 1059 2628 2697
intro 2698
spec 181 5 1246
imp 108 1391
imp 370 2701
imp 108 1374
imp 979 2703
all 2704
spec 125 6 1246
spec 2705 1 2706
spec 2702 5 2707
mp 186 2708 1246
mp 204 2709 1246
mp 888 2700 2710
intro 2711
intro 2712
gen 2713
gen 2714
mp 1009 2699 2715
intro 2716
+ 2326 1
= 2718 929
imp 2719 89
all 2720
imp 2721 89
= 113 2326
imp 2723 89
all 2724
imp 2725 89
= 128 1825
imp 2727 89
all 2728
imp 2729 89
+ 1825 1
= 2731 5
imp 2732 89
all 2733
imp 2734 89
imp 2735 743
imp 2730 2736
= 1852 17
imp 2738 89
all 2739
imp 2740 89
= 1852 5
imp 2742 89
all 2743
imp 2744 89
imp 108 2745
imp 2741 2746
all 2747
spec 125 17 1246
spec 2748 2324 2749
spec 2737 18 2750
= 17 2324
= 112 1
imp 2753 743
spec 110 17 1246
spec 2754 2324 2755
= 1 2326
refl 2324
law 2758
subst 2757 2324 17 2330 2759
mp 2752 2756 2760
mp 2726 2751 2761
+ 929 1
= 2763 929
imp 2764 89
all 2765
imp 2766 89
+ 127 112
= 2731 2768
imp 2769 89
all 2770
imp 2771 89
+ 2768 1
= 2773 5
imp 2774 89
all 2775
imp 2776 89
imp 2777 2735
imp 2772 2778
= 1788 17
imp 2780 89
all 2781
imp 2782 89
= 1788 5
imp 2784 89
all 2785
imp 2786 89
imp 108 2787
imp 2783 2788
all 2789
spec 125 2324 1246
spec 2790 18 2791
spec 2779 18 2792
= 2 17
imp 2794 89
all 2795
imp 2796 89
= 128 127
imp 2798 89
all 2799
imp 2800 89
= 2731 2257
imp 2802 89
all 2803
imp 2804 89
imp 97 2805
imp 2801 2806
= 1852 232
imp 2808 89
all 2809
imp 2810 89
+ 232 17
+ 2812 1
= 2813 612
imp 2814 89
all 2815
imp 2816 89
imp 108 2817
imp 2811 2818
all 2819
= 1867 112
imp 2821 89
all 2822
imp 2823 89
+ 1012 1
= 2825 135
imp 2826 89
all 2827
imp 2828 89
imp 108 2829
imp 2824 2830
all 2831
all 2832
spec 144 17 1246
spec 2833 17 2834
spec 2820 0 2835
spec 2807 5 2836
mp 1490 2837 1743
spec 97 5 1246
mp 2797 2838 2839
mp 2722 2793 2840
= 18 18
= 929 1
imp 2843 2777
spec 110 18 1246
spec 2844 18 2845
refl 18
law 2847
mp 2842 2846 2848
mp 2767 2841 2849
mp 2722 2762 2850
subst 743 18 1 1246 2851
intro 2852
gen 2853
gen 2854
gen 2855
mp 1005 2717 2856
intro 2857
imp 987 89
imp 1430 941
= 1441 253
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 1439 2865
imp 2866 89
imp 1435 2867
imp 2868 89
imp 2860 2869
imp 2870 89
imp 2565 2871
= 1074 112
imp 2873 89
all 2874
imp 2875 89
imp 2876 1324
imp 2877 89
imp 2872 2878
imp 2879 89
imp 2880 2877
spec 2632 5 2633
spec 2881 1 2882
mp 983 2883 1246
= 1074 6
imp 2885 89
all 2886
imp 2887 89
imp 2745 2888
spec 175 112 1246
spec 2889 17 2890
mp 132 2891 1246
subst 2582 168 5 2350 2892
mp 979 2884 2893
subst 104 5 168 1246 2894
intro 2895
mp 991 1246 1246
intro 2897
intro 2898
mp 993 1246 2899
intro 2900
dne 2901
mp 132 2902 1246
mp 990 2896 2903
intro 2904
imp 1374 89
imp 2906 509
spec 359 17 1246
spec 2907 112 2908
mp 2859 2909 1246
mp 132 2905 2910
mp 941 1246 2911
intro 2912
spec 2385 1 2426
imp 1430 194
+ 1440 17
= 2916 6
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 1429 2921
imp 2922 89
imp 1435 2923
imp 2924 89
imp 2915 2925
imp 2926 89
imp 1439 2927
imp 2582 104
imp 2929 89
imp 2928 2930
imp 2931 89
subst 2932 5 17 1246 1246
mp 1423 2914 2933
mp 987 2934 1246
intro 2935
mp 989 1246 1246
intro 2937
intro 2938
mp 993 1246 2939
intro 2940
dne 2941
mp 987 2942 1246
mp 988 2936 2943
mp 941 1246 2944
intro 2945
mp 2859 2913 2946
intro 2947
dne 2948
intro 2949
intro 2950
gen 2951
gen 2952
gen 2953
gen 2954
mp 1000 2858 2955
intro 2956
imp 288 191
= 318 0
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 317 2963
imp 2964 89
imp 294 2965
imp 2966 89
imp 2958 2967
imp 2968 89
imp 2969 191
spec 355 5 1246
spec 2970 1 2971
mp 353 2972 1246
intro 2973
gen 2974
gen 2975
mp 356 2957 2976
intro 2977
= 168 168
imp 902 2979
+ 909 253
= 2981 253
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 901 2986
imp 2987 89
imp 505 2988
imp 2989 89
imp 2980 2990
imp 2991 89
imp 902 941
= 928 253
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 927 2998
imp 2999 89
imp 505 3000
imp 3001 89
imp 2993 3002
imp 3003 89
= 127 0
imp 3005 2514
= 216 232
imp 3007 89
all 3008
imp 3009 89
* 232 1
+ 3011 17
= 3012 230
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 644 3017
imp 3018 89
imp 3010 3019
imp 3020 89
imp 3006 3021
imp 3022 89
imp 3005 1333
+ 3011 5
= 3025 230
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 268 3030
imp 3031 89
imp 3010 3032
imp 3033 89
imp 3024 3034
imp 3035 89
imp 3036 104
imp 3023 3037
= 232 0
= 5 230
imp 3039 3040
= 216 645
imp 3042 89
all 3043
imp 3044 89
* 645 1
+ 3046 17
= 3047 233
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 790 3052
imp 3053 89
imp 3045 3054
imp 3055 89
imp 3041 3056
imp 3057 89
imp 3039 1079
+ 3046 5
= 3060 233
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 1115 3065
imp 3066 89
imp 3045 3067
imp 3068 89
imp 3059 3069
imp 3070 89
imp 3071 104
imp 3058 3072
all 3073
= 5 233
imp 288 3075
= 300 1041
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 298 3081
imp 3082 89
imp 294 3083
imp 3084 89
imp 3076 3085
imp 3086 89
= 1 233
imp 288 3088
= 318 1041
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 317 3094
imp 3095 89
imp 294 3096
imp 3097 89
imp 3089 3098
imp 3099 89
imp 3100 104
imp 3087 3101
all 3102
all 3103
spec 334 168 1246
spec 3104 112 3105
spec 3074 1 3106
spec 3038 168 3107
imp 3005 104
= 3012 5
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 644 3114
imp 3115 89
imp 3010 3116
imp 3117 89
imp 3109 3118
imp 3119 89
refl 168
law 3121
subst 1333 168 2292 2340 3122
subst 2323 2292 168 3123 2320
= 113 2321
subst 1324 5 51 1246 2349
subst 3125 51 5 3126 2338
subst 2843 2316 168 3124 3127
subst 3120 18 168 3128 1246
mp 3004 3108 3129
intro 3122
mp 2980 1246 3131
mp 901 1246 1246
* 112 0
+ 3134 168
= 3135 168
spec 2983 0 1246
* 127 0
+ 3138 253
= 3139 1
+ 0 2292
spec 3 2292 1246
+ 0 168
+ 0 253
= 3144 2
refl 3143
law 3146
subst 3145 168 2292 2340 3147
+ 1 253
= 3139 3149
mul0 112
law 3151
refl 3135
law 3153
subst 3150 3134 0 3152 3154
subst 3140 3143 3141 3148 3155
subst 3140 3141 2292 3142 3156
subst 3140 2292 168 3123 3157
mp 3136 3137 3158
intro 3159
mp 2985 3133 3160
intro 3161
intro 3162
mp 2989 3132 3163
intro 3164
mp 2992 3130 3165
intro 3166
= 51 51
imp 902 3168
s 51
+ 3170 1
= 3171 127
imp 3172 89
all 3173
imp 3174 89
+ 909 51
= 3176 51
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3175 3181
imp 3182 89
imp 505 3183
imp 3184 89
imp 3169 3185
imp 3186 89
= 17 51
imp 3005 3188
+ 3011 112
= 3190 51
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 258 3195
imp 3196 89
imp 3010 3197
imp 3198 89
imp 3189 3199
imp 3200 89
= 1 51
imp 3005 3202
= 3025 51
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 268 3208
imp 3209 89
imp 3010 3210
imp 3211 89
imp 3203 3212
imp 3213 89
imp 3214 276
imp 3201 3215
imp 3039 903
= 3047 51
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 790 3222
imp 3223 89
imp 3045 3224
imp 3225 89
imp 3217 3226
imp 3227 89
imp 3039 3202
= 3060 51
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 1115 3234
imp 3235 89
imp 3045 3236
imp 3237 89
imp 3229 3238
imp 3239 89
imp 3240 104
imp 3228 3241
all 3242
imp 288 903
= 300 51
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 298 3249
imp 3250 89
imp 294 3251
imp 3252 89
imp 3244 3253
imp 3254 89
imp 288 3202
= 318 51
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 317 3261
imp 3262 89
imp 294 3263
imp 3264 89
imp 3256 3265
imp 3266 89
imp 3267 104
imp 3255 3268
all 3269
all 3270
spec 334 51 1246
spec 3271 112 3272
spec 3243 5 3273
spec 3216 51 3274
mp 921 3275 1246
refl 51
law 3277
intro 3278
mp 3169 1246 3279
= 3171 896
imp 3281 89
all 3282
imp 3283 89
s 230
= 3171 3285
imp 3286 89
all 3287
imp 3288 89
+ 3285 1
= 3290 5
imp 3291 89
all 3292
imp 3293 89
= 3171 5
imp 3295 89
all 3296
imp 3297 89
imp 3294 3298
imp 3289 3299
= 3171 17
imp 3301 89
all 3302
imp 3303 89
imp 108 3298
imp 3304 3305
all 3306
spec 125 3170 1246
spec 3307 1118 3308
spec 3300 112 3309
= 3171 6
imp 3311 89
all 3312
imp 3313 89
imp 220 3314
spec 175 51 1246
spec 3315 168 3316
imp 97 378
spec 175 0 1246
spec 3318 17 3319
spec 97 17 1246
mp 1786 3320 3321
mp 830 3317 3322
mp 3284 3310 3323
mp 901 3324 1246
mp 3175 1246 3325
+ 3134 51
= 3327 51
spec 3178 0 1246
+ 3138 51
= 3330 1
+ 0 51
spec 3 51 1246
= 3330 1888
refl 3327
law 3335
subst 3334 3134 0 3152 3336
subst 3331 3332 51 3333 3337
mp 3328 3329 3338
intro 3339
mp 3180 3326 3340
intro 3341
intro 3342
mp 3184 3280 3343
intro 3344
mp 3187 3276 3345
mp 903 3167 3346
intro 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 948 2978 3354
intro 3355
= 0 6
imp 861 3357
+ 871 0
= 3359 168
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 866 3364
imp 3365 89
imp 866 3366
imp 3367 89
imp 3358 3368
imp 3369 89
imp 824 990
= 695 253
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 694 3376
imp 3377 89
imp 830 3378
imp 3379 89
imp 3371 3380
imp 3381 89
imp 1318 104
imp 3382 3383
imp 1345 104
imp 2526 3385
all 3386
imp 288 3040
= 300 233
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 298 3393
imp 3394 89
imp 294 3395
imp 3396 89
imp 3388 3397
imp 3398 89
imp 288 1079
= 318 233
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 317 3405
imp 3406 89
imp 294 3407
imp 3408 89
imp 3400 3409
imp 3410 89
imp 3411 104
imp 3399 3412
all 3413
all 3414
spec 334 6 1246
spec 3415 6 3416
spec 3387 1 3417
spec 3384 0 3418
mp 884 1246 1246
intro 3420
intro 3421
mp 891 1246 3422
intro 3423
dne 3424
mp 860 3425 1405
mp 883 3419 3426
refl 6
law 3428
subst 941 6 0 1246 3429
intro 3430
mp 3358 1246 3431
mp 866 1246 1246
* 6 51
+ 3434 0
= 3435 6
spec 3361 51 1246
* 168 51
+ 3438 0
= 3439 1
= 168 1
= 25 42
spec 15 5 1246
spec 3442 51 3443
= 1 2316
= 2316 1
= 2325 193
add0 5
law 3448
refl 1897
law 3450
subst 3447 1896 5 3449 3451
addS 5 0
law 3453
subst 3446 1897 6 3452 3454
refl 1891
law 3456
subst 3445 1891 6 3455 3457
subst 3441 1891 1861 3444 3458
subst 941 6 1861 3459 3429
+ 1861 0
add0 1861
law 3462
= 3439 1894
= 3438 1
* 1861 51
* 2292 51
= 3467 1
* 51 51
* 5 51
+ 3469 3470
* 17 51
+ 3469 3472
= 3473 1
+ 51 3470
+ 51 3472
= 3476 216
spec 53 5 1246
refl 3475
law 3479
subst 3477 3470 5 3478 3480
+ 1 3472
= 3473 3482
spec 56 51 1246
refl 3471
law 3485
subst 3483 3469 51 3484 3486
subst 3474 3475 1861 3481 3487
* 2292 1
+ 55 70
= 3489 3490
* 1861 1
+ 55 59
= 3492 3493
all 3494
spec 80 51 1246
spec 3495 5 3496
spec 3491 51 3497
subst 3468 3471 1861 3488 3498
= 3438 52
refl 3434
law 3501
subst 3500 6 1861 3459 3502
subst 3465 3466 1861 3499 3503
refl 3435
law 3505
subst 3464 3434 1861 3504 3506
subst 3440 3461 1861 3463 3507
subst 3440 1861 6 3460 3508
mp 3436 3437 3509
intro 3510
mp 3363 3433 3511
intro 3512
intro 3513
mp 3367 3432 3514
intro 3515
mp 3370 3427 3516
intro 3517
gen 3518
gen 3519
mp 895 3356 3520
intro 3521
= 6 6
imp 824 3523
+ 1118 1
= 3525 253
imp 3526 89
all 3527
imp 3528 89
+ 436 168
= 3530 168
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3529 3535
imp 3536 89
imp 830 3537
imp 3538 89
imp 3524 3539
imp 3540 89
imp 1418 104
imp 1031 3542
imp 1430 2514
= 2916 230
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 1429 3549
imp 3550 89
imp 1435 3551
imp 3552 89
imp 3544 3553
imp 3554 89
imp 2370 104
imp 3555 3556
all 3557
spec 3415 168 3416
spec 3558 1 3559
spec 3543 6 3560
mp 842 1246 1246
intro 3562
intro 3563
mp 846 1246 3564
intro 3565
dne 3566
= 113 253
imp 3568 89
all 3569
imp 3570 89
imp 743 1391
imp 987 3572
spec 2705 17 2706
spec 3573 168 3574
mp 298 3575 1246
spec 102 17 1246
mp 3571 3576 3577
mp 694 3567 3578
mp 841 3561 3579
intro 3429
mp 3524 1246 3581
= 897 6
imp 3583 89
all 3584
imp 3585 89
imp 1391 3586
spec 175 6 1246
spec 3587 17 3588
mp 298 3589 1246
mp 3529 1246 3590
* 168 0
+ 3592 6
= 3593 6
spec 3532 0 1246
* 253 0
+ 3596 168
= 3597 1
+ 0 1861
spec 3 1861 1246
+ 0 6
= 3143 2
refl 3601
law 3603
subst 3602 6 1861 3459 3604
+ 1 168
= 3597 3606
= 3596 1
* 2292 0
mul0 2292
law 3610
* 1 0
= 3596 3612
refl 3592
law 3614
subst 3613 168 2292 2340 3615
subst 3608 3609 0 3611 3616
refl 3593
law 3618
subst 3607 3592 0 3617 3619
subst 3598 3601 3599 3605 3620
subst 3598 3599 1861 3600 3621
subst 3598 1861 6 3460 3622
mp 3594 3595 3623
intro 3624
mp 3534 3591 3625
intro 3626
intro 3627
mp 3538 3582 3628
intro 3629
mp 3541 3580 3630
intro 3631
intro 3632
gen 3633
gen 3634
gen 3635
mp 856 3522 3636
intro 3637
mp 844 1246 1246
intro 3639
intro 3640
mp 846 1246 3641
intro 3642
dne 3643
mp 370 3644 1246
intro 3645
intro 3646
gen 3647
gen 3648
gen 3649
mp 851 3638 3650
intro 3651
imp 509 417
imp 220 3653
all 3654
= 2813 5
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3655 3660
imp 3661 89
imp 3662 89
imp 220 3663
imp 3664 89
imp 3665 89
all 3666
+ 1010 1
= 3668 5
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 420 3673
imp 3674 89
imp 3675 89
imp 220 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
spec 430 113 1246
spec 3681 5 3682
* 233 5
s 3684
= 231 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 127
= 17 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
* 168 797
s 3699
= 7 3700
imp 3701 89
all 3702
imp 3703 89
* 1 3700
+ 3705 5
= 1579 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3704 3711
imp 3712 89
imp 3713 473
imp 1578 3714
all 3715
all 3716
imp 3717 89
imp 3698 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 806 758
imp 790 3727
all 3728
all 3729
imp 3730 89
all 3731
imp 1535 417
imp 220 3733
all 3734
= 1867 5
imp 3736 89
all 3737
imp 3738 89
imp 3713 758
imp 1578 3740
all 3741
all 3742
imp 3743 89
all 3744
imp 3745 89
imp 3739 3746
imp 3735 3747
imp 220 3748
* 168 1579
s 3750
= 7 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 5
= 1639 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 3764 758
imp 644 3765
all 3766
all 3767
imp 3768 89
all 3769
imp 3770 89
imp 1111 3771
imp 420 3772
imp 220 3773
all 3774
= 1696 654
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 651 3780
imp 3781 89
imp 3782 758
imp 644 3783
all 3784
all 3785
imp 3786 89
all 3787
imp 3788 89
imp 1514 3789
imp 420 3790
imp 220 3791
all 3792
all 3793
spec 771 127 1246
spec 3794 112 3795
spec 3775 17 3796
spec 3749 1 3797
mp 220 3798 1246
mp 3655 3799 1246
= 1852 2812
imp 3801 89
all 3802
imp 3803 89
= 1867 1010
imp 3805 89
all 3806
imp 3807 89
imp 3672 3739
imp 3808 3809
= 1107 17
imp 3811 89
all 3812
imp 3813 89
imp 108 1111
imp 3814 3815
all 3816
spec 125 127 1246
spec 3817 2257 3818
spec 3810 1 3819
= 2257 2257
spec 3802 5 1246
refl 2257
law 3823
mp 3821 3822 3824
intro 3825
mp 3804 3820 3826
mp 3659 3827 1246
mp 2745 3800 3828
* 1041 5
s 3830
= 1074 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 232
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
= 169 797
imp 3845 89
all 3846
imp 3847 89
imp 3764 473
imp 3848 3849
all 3850
all 3851
imp 3852 89
imp 3844 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
* 233 112
s 3862
= 231 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 127
= 5 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
= 7 522
imp 3877 89
all 3878
imp 3879 89
* 1 522
+ 3881 5
= 127 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
= 112 3882
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3880 3894
imp 3895 89
imp 3889 3896
imp 1578 3897
all 3898
all 3899
imp 3900 89
imp 3876 3901
imp 3902 89
imp 3903 89
all 3904
imp 1535 557
imp 220 3906
all 3907
imp 1598 630
imp 220 3909
all 3910
* 1041 127
s 3912
= 169 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 17
= 5 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
= 232 654
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 651 3931
imp 3932 89
imp 3933 668
imp 3848 3934
all 3935
all 3936
imp 3937 89
imp 3926 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 413 3943
imp 3911 3944
imp 294 3945
imp 413 513
imp 220 3947
all 3948
= 169 525
imp 3950 89
all 3951
imp 3952 89
* 1 525
+ 3954 17
= 5 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
= 645 799
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 796 3967
imp 3968 89
= 112 799
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 796 3974
imp 3975 89
imp 3969 3976
imp 644 3977
all 3978
all 3979
imp 3980 89
imp 3962 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 509 3986
imp 3949 3987
imp 505 3988
all 3989
spec 684 1 1246
spec 683 5 3991
spec 3990 112 3992
spec 3946 17 3993
mp 341 3994 1246
mp 3908 3995 1246
= 3668 17
imp 3997 89
all 3998
imp 3999 89
= 113 1010
imp 4001 89
all 4002
imp 4003 89
= 128 2478
imp 4005 89
all 4006
imp 4007 89
+ 2478 1
= 4009 5
imp 4010 89
all 4011
imp 4012 89
imp 4013 743
imp 4008 4014
spec 2748 2812 2749
spec 4015 5 4016
+ 17 232
= 4018 2812
spec 4002 232 1246
spec 2318 232 2319
mp 4019 4020 4021
intro 4022
mp 4004 4017 4023
mp 4000 4024 1246
mp 117 3996 4025
* 1561 5
s 4027
= 1042 4028
imp 4029 89
all 4030
imp 4031 89
* 1 4028
+ 4033 645
= 17 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4032 4039
imp 4040 89
= 169 1579
imp 4042 89
all 4043
imp 4044 89
* 168 1639
s 4046
= 7 4047
imp 4048 89
all 4049
imp 4050 89
* 1 4047
+ 4052 5
= 1696 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4051 4058
imp 4059 89
imp 4060 473
imp 4045 4061
all 4062
all 4063
imp 4064 89
imp 4041 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
spec 4071 1 1246
imp 3713 3896
imp 1578 4075
all 4076
all 4077
imp 4078 89
imp 3876 4079
imp 4080 89
spec 3856 17 1246
mp 3876 1246 1246
= 254 797
imp 4084 89
all 4085
imp 4086 89
* 253 645
s 4088
= 7 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 5
= 232 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
= 127 4095
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4093 4107
imp 4108 89
imp 4102 4109
imp 4087 4110
= 232 799
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 796 4116
imp 4117 89
imp 3969 4118
imp 4045 4119
all 4120
spec 4121 5 1246
spec 4111 1 4122
mp 1578 4123 1246
* 253 1579
s 4125
= 7 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 5
= 1639 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 4139 4102
imp 4087 4140
imp 4060 3969
imp 4045 4142
all 4143
spec 4144 5 1246
spec 4141 1 4145
mp 1578 4146 1246
mp 3713 4147 1246
mp 3889 4124 4148
intro 4149
intro 4150
gen 4151
gen 4152
mp 4078 4083 4153
intro 4154
mp 4081 4082 4155
intro 4156
mp 3858 4074 4157
intro 4158
intro 4159
mp 3900 1246 1246
intro 4161
intro 4162
mp 3902 1246 4163
intro 4164
dne 4165
mp 3900 4160 4166
intro 4167
intro 4083
intro 4169
mp 3902 1246 4170
intro 4171
dne 4172
mp 3876 4168 4173
intro 4174
mp 3903 4175 1246
mp 4073 1246 4176
intro 4177
gen 4178
mp 3905 4026 4179
intro 4180
dne 4181
mp 3861 1246 4182
intro 4183
gen 4184
mp 3732 3829 4185
intro 4186
dne 4187
intro 4188
mp 3659 1246 1246
intro 4190
intro 4191
mp 3661 1246 4192
intro 4193
dne 4194
mp 3659 4189 4195
intro 4196
mp 3655 1246 1246
intro 4198
intro 4199
mp 3661 1246 4200
intro 4201
dne 4202
mp 3655 4197 4203
intro 4204
mp 3662 1246 1246
intro 4206
intro 4207
mp 3664 1246 4208
intro 4209
dne 4210
mp 3662 4205 4211
intro 4212
mp 220 1246 1246
intro 4214
intro 4215
mp 3664 1246 4216
intro 4217
dne 4218
mp 220 4213 4219
intro 4220
mp 3665 4221 1246
mp 3726 1246 4222
intro 4223
gen 4224
mp 3667 3683 4225
intro 4226
dne 4227
gen 4228
gen 4229
gen 4230
gen 4231
mp 823 3652 4232
intro 4233
imp 806 3896
imp 908 4235
all 4236
all 4237
imp 4238 89
all 4239
imp 4240 89
imp 413 4241
all 4242
= 25 17
imp 4244 89
all 4245
imp 4246 89
spec 4242 5 1246
spec 92 5 1246
mp 4247 4248 4249
intro 4250
imp 952 4235
all 4252
all 4253
imp 4254 89
all 4255
imp 4256 89
imp 317 4257
imp 4242 4258
all 4259
= 169 0
imp 4261 89
all 4262
imp 4263 89
imp 4264 759
all 4265
all 4266
imp 4267 89
all 4268
imp 4269 89
imp 2797 4270
ind 4242
= 645 3882
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 3880 4277
imp 4278 89
= 0 466
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 455 4284
imp 4285 89
imp 4279 4286
imp 4264 4287
all 4288
all 4289
spec 4268 0 1246
= 254 0
imp 4292 89
all 4293
imp 4294 89
imp 97 1391
imp 4295 4296
spec 2705 0 2706
spec 4297 5 4298
mp 4264 4299 1246
mp 2797 4300 2839
mp 888 2700 4301
intro 4302
dne 4303
intro 4304
intro 4305
gen 4306
gen 4307
mp 4290 4291 4308
intro 4309
intro 4310
mp 4271 4272 4311
mp 413 1246 1246
imp 3713 668
imp 1429 4314
all 4315
all 4316
imp 4317 89
all 4318
imp 4319 89
= 652 4095
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4093 4325
imp 4326 89
imp 4327 89
all 4328
imp 806 89
all 4330
imp 4331 89
= 1579 466
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 455 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
all 4342
spec 483 232 1246
spec 4343 127 4344
spec 4332 5 4345
imp 3764 3976
imp 2389 4347
all 4348
all 4349
imp 4350 89
all 4351
imp 4352 89
* 230 232
s 4354
= 169 4355
imp 4356 89
all 4357
imp 4358 89
* 1 4355
+ 4360 17
= 5 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4359 4366
imp 4367 89
imp 4118 3976
imp 790 4369
all 4370
all 4371
imp 4372 89
imp 4368 4373
imp 4374 89
imp 4375 89
all 4376
= 59 645
imp 4378 89
all 4379
imp 4380 89
imp 1535 4381
imp 220 4382
all 4383
* 233 645
s 4385
= 169 4386
imp 4387 89
all 4388
imp 4389 89
* 1 4386
+ 4391 17
= 5 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4390 4397
imp 4398 89
= 645 3706
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 3704 4404
imp 4405 89
= 112 3706
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 3704 4411
imp 4412 89
imp 4406 4413
imp 1578 4414
all 4415
all 4416
imp 4417 89
imp 4399 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 1535 4423
imp 4384 4424
imp 3010 4425
= 59 652
imp 4427 89
all 4428
imp 4429 89
imp 413 4430
imp 220 4431
all 4432
* 253 652
s 4434
= 169 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 17
= 5 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
= 652 3757
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 3755 4453
imp 4454 89
= 112 3757
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 3755 4460
imp 4461 89
imp 4455 4462
imp 644 4463
all 4464
all 4465
imp 4466 89
imp 4448 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 1598 4472
imp 4433 4473
imp 3045 4474
all 4475
= 797 654
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 651 4481
imp 4482 89
imp 4483 668
imp 644 4484
all 4485
all 4486
imp 4487 89
imp 640 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 413 4493
imp 633 4494
imp 294 4495
all 4496
all 4497
spec 684 5 1246
spec 4498 112 4499
spec 4476 17 4500
spec 4426 1 4501
mp 505 4502 1246
= 8 652
imp 4504 89
all 4505
imp 4506 89
imp 4507 4381
imp 220 4508
spec 4509 1 1246
mp 220 4510 1246
= 128 645
imp 4512 89
all 4513
imp 4514 89
= 25 232
imp 4516 89
all 4517
imp 4518 89
imp 2745 108
imp 4519 4520
spec 124 112 2010
spec 4521 232 4522
mp 509 4523 1246
mp 4515 4524 1246
mp 1598 4511 4525
intro 4526
intro 4527
gen 4528
mp 516 4503 4529
= 1107 127
imp 4531 89
all 4532
imp 4533 89
= 25 797
imp 4535 89
all 4536
imp 4537 89
imp 1514 108
imp 4538 4539
spec 124 645 2010
spec 4540 112 4541
* 230 652
s 4543
= 7 4544
imp 4545 89
all 4546
imp 4547 89
* 1 4544
+ 4549 5
= 797 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4548 4555
imp 4556 89
= 8 797
imp 4558 89
all 4559
imp 4560 89
imp 4557 4561
= 8 1579
imp 4563 89
all 4564
imp 4565 89
imp 3713 4566
all 4567
= 1639 466
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 455 4573
imp 4574 89
= 8 1639
imp 4576 89
all 4577
imp 4578 89
imp 4575 4579
all 4580
all 4581
spec 689 645 1246
spec 4582 232 4583
spec 4568 17 4584
spec 4562 1 4585
mp 4327 4586 1246
mp 4507 4542 4587
mp 4534 4588 1246
mp 509 4530 4589
= 169 1561
imp 4591 89
all 4592
imp 4593 89
imp 4060 4413
imp 4594 4595
all 4596
all 4597
imp 4598 89
all 4599
imp 4600 89
spec 4599 1 1246
= 5 232
imp 4603 89
= 254 652
imp 4605 89
all 4606
imp 4607 89
* 253 797
s 4609
= 7 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 5
= 645 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
= 127 4616
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4614 4628
imp 4629 89
imp 4623 4630
imp 4608 4631
= 232 3757
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 3755 4637
imp 4638 89
imp 4455 4639
imp 3848 4640
all 4641
spec 4642 5 1246
spec 4632 1 4643
mp 790 4644 1246
* 253 1639
s 4646
= 7 4647
imp 4648 89
all 4649
imp 4650 89
* 1 4647
+ 4652 5
= 1696 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4651 4658
imp 4659 89
imp 4660 4623
imp 4608 4661
* 168 1696
s 4663
= 7 4664
imp 4665 89
all 4666
imp 4667 89
v n12
* 1 4664
+ 4670 5
= 4669 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4668 4676
imp 4677 89
imp 4678 4455
imp 3848 4679
all 4680
spec 4681 5 1246
spec 4662 1 4682
mp 790 4683 1246
mp 3764 4684 1246
mp 4118 4645 4685
intro 4686
= 25 645
imp 4688 89
all 4689
imp 4690 89
imp 277 1391
imp 121 4692
spec 210 5 1246
spec 4693 232 4694
= 254 6
imp 4696 89
all 4697
imp 4698 89
imp 4699 121
spec 401 5 1246
spec 4700 232 4701
mp 2389 4702 1246
mp 4691 4695 4703
mp 4604 4704 1246
mp 790 4687 4705
mp 3976 1246 4706
intro 4707
* 6 797
s 4709
= 169 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 17
= 127 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
subst 1324 5 232 1246 2349
* 1041 1579
s 4725
= 7 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 5
= 1639 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
* 1561 797
s 4740
= 7 4741
imp 4742 89
all 4743
imp 4744 89
* 1 4741
+ 4746 5
= 127 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4745 4752
imp 4753 89
= 231 4726
imp 4755 89
all 4756
imp 4757 89
+ 4731 127
= 1639 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
* 1561 1639
s 4767
= 1074 4768
imp 4769 89
all 4770
imp 4771 89
* 1 4768
+ 4773 232
= 1696 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
= 7 4768
imp 4782 89
all 4783
imp 4784 89
+ 4773 5
= 1696 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4785 4791
imp 4792 89
= 127 1
imp 4793 4794
imp 4781 4795
* 1625 1696
s 4797
= 169 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 17
= 4669 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
= 7 4798
imp 4812 89
all 4813
imp 4814 89
+ 4803 5
= 4669 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 104
imp 4811 4824
all 4825
* 253 4669
s 4827
= 169 4828
imp 4829 89
all 4830
imp 4831 89
v n13
* 1 4828
+ 4834 17
= 4833 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4832 4840
imp 4841 89
= 7 4828
imp 4843 89
all 4844
imp 4845 89
+ 4834 5
= 4833 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4846 4852
imp 4853 89
imp 4854 104
imp 4842 4855
all 4856
all 4857
v n14
= 4859 599
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 597 4864
imp 4865 89
= 4859 725
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 724 4871
imp 4872 89
imp 4873 104
imp 4866 4874
all 4875
all 4876
all 4877
spec 738 1579 1246
spec 4878 797 4879
spec 4858 232 4880
spec 4826 112 4881
spec 4796 1 4882
mp 4766 4883 1246
mp 4739 4884 1246
subst 4754 112 1 4885 1246
intro 4886
* 6 1639
s 4888
= 169 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 17
= 1696 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
refl 232
law 4903
subst 1061 232 5 4724 4904
subst 4902 5 232 4905 1246
mp 4739 4887 4906
subst 4723 232 5 4724 4907
mp 3976 1246 4908
intro 4909
mp 4604 4708 4910
intro 4911
dne 4912
intro 4913
intro 4914
gen 4915
gen 4916
mp 4350 4602 4917
intro 4918
intro 4919
mp 4372 1246 1246
intro 4921
intro 4922
mp 4374 1246 4923
intro 4924
dne 4925
mp 4372 4920 4926
intro 4927
mp 4368 1246 1246
intro 4929
intro 4930
mp 4374 1246 4931
intro 4932
dne 4933
mp 4368 4928 4934
intro 4935
mp 4375 4936 1246
mp 4601 1246 4937
intro 4938
gen 4939
mp 4377 4590 4940
intro 4941
dne 4942
mp 4353 1246 4943
intro 4944
gen 4945
mp 4329 4346 4946
intro 4947
dne 4948
mp 4320 1246 4949
intro 4950
gen 4951
mp 4240 4313 4952
intro 4953
dne 4954
intro 4955
spec 2009 17 2011
mp 102 4957 2013
mp 317 4958 1246
mp 413 4956 4959
intro 4960
intro 4961
gen 4962
mp 4260 4312 4963
mp 4243 4251 4964
intro 4965
intro 4966
intro 4967
gen 4968
gen 4969
gen 4970
gen 4971
mp 772 4234 4972
intro 4973
+ 607 5
= 4975 232
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 724 4980
imp 4981 89
+ 607 17
= 4983 232
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 597 4988
imp 4989 89
= 254 4355
imp 4991 89
all 4992
imp 4993 89
* 4355 1
+ 4995 112
= 4996 645
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4994 5001
imp 5002 89
= 7 4355
imp 5004 89
all 5005
imp 5006 89
+ 4995 5
= 5008 645
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5007 5013
imp 5014 89
imp 5015 276
imp 5003 5016
* 4386 1
+ 5018 17
= 5019 652
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 4390 5024
imp 5025 89
= 7 4386
imp 5027 89
all 5028
imp 5029 89
+ 5018 5
= 5031 652
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5038 104
imp 5026 5039
all 5040
= 695 797
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 694 5046
imp 5047 89
= 437 797
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 435 5053
imp 5054 89
imp 5055 104
imp 5048 5056
all 5057
all 5058
spec 714 127 1246
spec 5059 450 5060
spec 5041 5 5061
spec 5017 1 5062
+ 4360 5
= 645 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5007 5069
imp 5070 89
imp 5071 5015
* 647 1
+ 5073 5
= 5074 652
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 651 5079
imp 5080 89
imp 661 5081
all 5082
= 797 466
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 455 5088
imp 5089 89
= 457 797
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 455 5095
imp 5096 89
imp 5090 5097
all 5098
all 5099
spec 719 127 1246
spec 5100 112 5101
spec 5083 17 5102
spec 5072 5 5103
mp 606 5104 1246
mp 4990 5063 5105
spec 5072 1 5103
mp 732 5107 1246
mp 4982 5106 5108
intro 5109
intro 5110
gen 5111
gen 5112
gen 5113
gen 5114
gen 5115
mp 739 4974 5116
intro 5117
mp 455 1246 1246
intro 5119
intro 5120
mp 472 1246 5121
intro 5122
dne 5123
mp 455 1246 5124
mp 470 1246 1246
intro 5126
intro 5127
mp 472 1246 5128
intro 5129
dne 5130
spec 4985 1 1246
* 565 5
+ 5133 17
= 5134 1
subst 2607 127 466 1246 2609
= 5134 42
= 607 598
spec 66 451 1246
spec 5138 1 5139
refl 457
law 5141
subst 5137 456 465 5140 5142
subst 5135 466 127 5136 5143
mp 458 5132 5144
intro 5145
mp 4987 1246 5146
intro 5147
gen 5148
mp 469 5131 5149
intro 5150
dne 5151
mp 461 5125 5152
intro 5153
intro 5154
gen 5155
gen 5156
gen 5157
gen 5158
mp 720 5118 5159
intro 5160
imp 243 89
all 5162
+ 238 17
= 239 5164
spec 2598 238 2604
* 233 17
+ 5167 127
= 5168 1
+ 5167 112
= 2566 5170
spec 1384 1 1385
= 231 1041
imp 5173 89
all 5174
imp 5175 89
+ 3684 112
= 5177 645
+ 1440 127
= 5179 645
imp 5180 204
imp 5178 5181
imp 5176 5182
= 1074 1561
imp 5184 89
all 5185
imp 5186 89
+ 3830 127
= 5188 652
+ 2400 232
= 5190 652
imp 5191 204
imp 5189 5192
imp 5187 5193
all 5194
= 1042 1625
imp 5196 89
all 5197
imp 5198 89
+ 4027 232
= 5200 797
* 1561 1
+ 5202 17
= 5203 797
imp 5204 204
imp 5201 5205
imp 5199 5206
all 5207
all 5208
= 231 1682
imp 5210 89
all 5211
imp 5212 89
* 1625 5
+ 5214 112
= 5215 1579
* 1625 1
+ 5217 17
= 5218 1579
imp 5219 204
imp 5216 5220
imp 5213 5221
all 5222
all 5223
all 5224
= 239 1639
= 242 1639
imp 5227 204
imp 5226 5228
imp 237 5229
all 5230
all 5231
all 5232
all 5233
spec 251 232 1246
spec 5234 127 5235
spec 5225 17 5236
spec 5209 112 5237
spec 5195 1 5238
spec 5183 5 5239
mp 2565 5240 1246
mp 243 5241 1246
mp 240 5242 1246
mp 108 5172 5243
= 1074 1041
imp 5245 89
all 5246
imp 5247 89
= 5168 645
= 2566 645
imp 5250 413
imp 5249 5251
imp 5248 5252
= 1042 1561
imp 5254 89
all 5255
imp 5256 89
+ 3830 232
= 5258 652
+ 2400 127
= 5260 652
imp 5261 204
imp 5259 5262
imp 5257 5263
all 5264
= 1562 1625
imp 5266 89
all 5267
imp 5268 89
+ 4027 645
= 5270 797
imp 5271 5205
imp 5269 5272
all 5273
all 5274
spec 5225 112 5236
spec 5275 17 5276
spec 5265 5 5277
spec 5253 1 5278
mp 237 5279 1246
mp 240 5280 1246
mp 243 5281 1246
mp 204 5244 5282
subst 1324 5 1 5283 2349
subst 843 1 5 5284 1297
refl 5164
law 5286
subst 5171 5 1 5285 5287
= 1 5177
refl 242
law 5290
subst 5289 242 232 1246 5291
subst 2093 242 5164 5288 5292
subst 5169 232 5164 5293 1246
mp 5165 5166 5294
mp 2507 1246 5295
intro 5296
gen 5297
mp 5163 1246 5298
intro 5299
dne 5300
mp 37 1246 5301
intro 5302
gen 5303
mp 698 1246 5304
intro 5305
dne 5306
intro 5307
mp 706 1246 1246
intro 5309
intro 5310
mp 708 1246 5311
intro 5312
dne 5313
mp 706 5308 5314
intro 5315
mp 435 1246 1246
intro 5317
intro 5318
mp 708 1246 5319
intro 5320
dne 5321
mp 435 5316 5322
intro 5323
mp 709 5324 1246
intro 5325
mp 699 1246 1246
intro 5327
intro 5328
mp 701 1246 5329
intro 5330
dne 5331
mp 699 5326 5332
intro 5333
mp 694 1246 1246
intro 5335
intro 5336
mp 701 1246 5337
intro 5338
dne 5339
mp 694 5334 5340
intro 5341
mp 702 5342 1246
intro 5343
intro 5344
gen 5345
gen 5346
gen 5347
gen 5348
mp 715 5161 5349
intro 5350
+ 5 465
= 5352 127
spec 4517 465 1246
* 5 565
+ 17 5355
= 5356 1
spec 3442 465 3443
subst 5357 466 127 5136 5358
mp 5353 5354 5359
intro 5360
mp 4519 1246 5361
intro 5362
gen 5363
mp 469 5131 5364
intro 5365
dne 5366
intro 5367
gen 5368
gen 5369
gen 5370
gen 5371
mp 690 5351 5372
intro 5373
* 6 232
s 5375
* 5376 1
* 4355 17
s 5378
= 5377 5379
imp 5380 89
all 5381
imp 5382 89
imp 927 5383
all 5384
imp 5385 89
all 5386
imp 204 513
imp 220 5388
all 5389
* 6 645
s 5391
* 5392 1
* 4089 17
s 5394
= 5393 5395
imp 5396 89
all 5397
imp 5398 89
imp 317 5399
all 5400
imp 5401 89
all 5402
imp 5403 89
imp 5390 5404
imp 505 5405
spec 579 17 1246
spec 5406 5 5407
mp 294 5408 1246
mp 633 5409 1246
+ 4360 112
= 5 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 4994 5416
imp 5417 89
imp 806 3976
imp 790 5419
all 5420
all 5421
imp 5422 89
imp 5418 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
s 5133
* 564 232
+ 5430 17
* 5429 5431
+ 232 5432
= 5433 599
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 597 5438
imp 5439 89
* 4386 112
s 5441
* 4385 652
+ 5443 127
* 5442 5444
+ 652 5445
= 5446 654
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 651 5451
imp 5452 89
imp 661 5453
imp 644 5454
all 5455
all 5456
imp 5457 89
imp 5440 5458
imp 5459 89
s 456
* 450 127
+ 5462 5
* 5461 5463
+ 127 5464
spec 5426 5465 1246
= 25 564
imp 5467 89
all 5468
imp 5469 89
imp 121 4699
spec 175 5 1246
spec 5471 450 5472
= 128 564
imp 5474 89
all 5475
imp 5476 89
= 25 127
imp 5478 89
all 5479
imp 5480 89
= 113 232
imp 5482 89
all 5483
imp 5484 89
imp 2745 121
imp 5485 5486
= 128 17
imp 5488 89
all 5489
imp 5490 89
imp 108 743
imp 5491 5492
all 5493
spec 125 5 1246
spec 5494 112 5495
spec 5487 450 5496
mp 5481 5497 1246
* 51 127
+ 5499 1
= 5500 564
imp 5501 89
all 5502
imp 5503 89
= 128 5499
imp 5505 89
all 5506
imp 5507 89
* 51 232
= 1852 5509
imp 5510 89
all 5511
imp 5512 89
+ 5509 1
= 5514 5
imp 5515 89
all 5516
imp 5517 89
imp 5518 2745
imp 5513 5519
= 1867 17
imp 5521 89
all 5522
imp 5523 89
imp 108 3739
imp 5524 5525
all 5526
* 51 112
spec 125 112 1246
spec 5527 5528 5529
spec 5520 450 5530
= 112 5528
imp 4794 2745
spec 110 112 1246
spec 5533 5528 5534
= 1 5499
spec 56 112 1246
refl 5528
law 5538
subst 5536 5528 112 5537 5539
mp 5532 5535 5540
mp 5508 5531 5541
= 5514 238
imp 5543 89
all 5544
imp 5545 89
imp 2745 5546
imp 958 5547
+ 1810 1
= 5549 3684
imp 5550 89
all 5551
imp 5552 89
imp 108 5553
imp 1435 5554
all 5555
= 5549 148
imp 5557 89
all 5558
imp 5559 89
imp 108 5560
imp 294 5561
all 5562
all 5563
spec 157 51 1246
spec 5564 168 5565
spec 5556 112 5566
spec 5548 112 5567
spec 378 17 1246
mp 830 5568 5569
spec 92 112 1246
mp 2801 5570 5571
mp 5504 5542 5572
mp 5477 5498 5573
mp 5470 5473 5574
mp 597 1246 5575
* 1 5463
+ 5577 127
* 5578 451
+ 5579 5
= 5465 5580
spec 5435 5578 1246
s 607
* 5583 5431
+ 232 5584
* 1 5431
+ 5586 232
* 5587 565
+ 5588 17
= 5585 5589
s 4995
* 4354 645
+ 5592 5
* 5591 5593
+ 645 5594
* 1 5593
+ 5596 645
* 5597 4355
+ 5598 5
= 5595 5599
all 5600
s 5018
* 4385 17
+ 5603 5
* 5602 5604
+ 17 5605
* 1 5604
+ 5607 17
* 5608 4386
+ 5609 5
= 5606 5610
all 5611
all 5612
spec 592 450 1246
spec 5613 127 5614
spec 5601 5 5615
spec 5590 1 5616
mp 5581 5582 5617
intro 5618
mp 5437 5576 5619
intro 5620
mp 5440 1246 5621
= 5073 5445
imp 5623 89
all 5624
imp 5625 89
= 797 4441
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 4439 5631
imp 5632 89
* 4435 1
= 5634 5
imp 5635 89
all 5636
imp 5637 89
= 1599 4441
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 4439 5643
imp 5644 89
imp 5638 5645
imp 5633 5646
+ 5592 112
* 5379 5648
* 230 797
s 5650
= 169 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 17
= 1579 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
* 5651 1
= 5665 5
imp 5666 89
all 5667
imp 5668 89
= 1655 5657
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5655 5674
imp 5675 89
imp 5669 5676
imp 5664 5677
all 5678
= 169 4126
imp 5680 89
all 5681
imp 5682 89
+ 4131 17
= 1639 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5683 5689
imp 5690 89
* 4126 1
= 5692 5
imp 5693 89
all 5694
imp 5695 89
= 1707 5684
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5683 5701
imp 5702 89
imp 5696 5703
imp 5691 5704
all 5705
all 5706
= 1696 599
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 597 5712
imp 5713 89
+ 1696 5
= 5715 599
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 597 5720
imp 5721 89
imp 611 5722
imp 5714 5723
all 5724
all 5725
all 5726
spec 625 645 1246
spec 5727 232 5728
spec 5707 5 5729
spec 5679 1 5730
spec 5647 5649 5731
mp 661 5732 1246
= 5073 5442
imp 5734 89
all 5735
imp 5736 89
* 1041 652
s 5738
* 5739 127
s 5740
= 5634 5741
imp 5742 89
all 5743
imp 5744 89
* 5741 5
= 5634 5746
imp 5747 89
all 5748
imp 5749 89
imp 5745 5750
= 5665 17
imp 5752 89
all 5753
imp 5754 89
= 5665 69
imp 5756 89
all 5757
imp 5758 89
imp 5755 5759
all 5760
spec 398 5376 1246
spec 5761 5379 5762
spec 5751 5648 5763
* 6 652
s 5765
* 5766 1
= 5767 5741
imp 5768 89
all 5769
imp 5770 89
imp 1115 5771
spec 5772 5 1246
mp 644 5773 1246
mp 5737 5764 5774
mp 5626 5733 5775
intro 5776
intro 5777
gen 5778
gen 5779
mp 5457 5622 5780
intro 5781
mp 5460 5466 5782
intro 5783
mp 5428 1246 5784
intro 5785
gen 5786
mp 5387 5410 5787
intro 5788
dne 5789
intro 5790
intro 5791
intro 5792
gen 5793
gen 5794
gen 5795
gen 5796
mp 685 5374 5797
intro 5798
mp 597 1246 1246
intro 5800
intro 5801
mp 605 1246 5802
intro 5803
dne 5804
mp 597 1246 5805
mp 603 1246 1246
intro 5807
intro 5808
mp 605 1246 5809
intro 5810
dne 5811
= 1012 5411
imp 5813 89
all 5814
imp 5815 89
= 4995 17
imp 5817 89
all 5818
+ 4391 127
= 2223 5820
imp 5821 89
all 5822
imp 5823 89
* 8 4355
+ 5825 112
= 1012 5826
spec 5822 8 1246
* 18 4386
+ 5829 127
= 2317 5830
* 5 4355
+ 5832 112
= 1 652
refl 645
law 5835
subst 5834 645 5833 1246 5836
* 17 4386
+ 5838 127
+ 5839 1
= 5840 5830
* 4386 5
= 1 5842
refl 4995
law 5844
subst 5843 4995 17 1246 5845
refl 17
law 5847
subst 312 17 4995 5846 5848
+ 5839 5842
= 5850 1
* 127 232
* 1 5852
* 1 232
* 5 5852
* 5 232
+ 5856 112
+ 5855 5857
+ 5 5858
+ 5854 5859
+ 5853 5860
+ 1 5861
= 1 5830
= 5830 1
+ 5855 5856
+ 5 5865
+ 5854 5866
+ 5853 5867
+ 1 5868
+ 5869 112
* 232 645
* 5 5871
* 5 645
* 17 5871
* 17 645
+ 5874 5875
+ 17 5876
+ 5873 5877
+ 5872 5878
+ 5 5879
+ 5880 127
= 5881 1
+ 5868 112
+ 1 5883
+ 5879 127
+ 5 5885
= 5886 8
= 5885 1
+ 5867 112
+ 5853 5889
+ 5878 127
+ 5872 5891
+ 5872 1
= 5892 5893
= 5891 1
+ 5866 112
+ 5854 5896
+ 5877 127
+ 5873 5898
+ 5873 1
= 5899 5900
= 5898 1
+ 5865 112
+ 5 5903
+ 5876 127
+ 17 5905
= 5906 25
+ 5876 1
+ 5875 1
+ 5874 5909
= 5908 5910
* 645 652
* 112 5912
+ 5913 5
+ 5914 1
+ 5913 8
= 5915 5916
all 5917
spec 23 5855 1246
spec 5918 5856 5919
spec 5911 112 5920
refl 5904
law 5922
subst 5907 5903 5858 5921 5923
+ 5877 1
+ 17 5908
= 5925 5926
+ 112 8
= 159 5928
all 5929
spec 23 5 1246
spec 5930 5865 5931
spec 5927 112 5932
subst 5902 5904 5859 5924 5933
refl 5897
law 5935
subst 5901 5896 5859 5934 5936
+ 5878 1
+ 5873 5925
= 5938 5939
* 17 652
+ 5941 5
+ 5942 1
+ 5941 8
= 5943 5944
all 5945
spec 23 5854 1246
spec 5946 5866 5947
spec 5940 112 5948
subst 5895 5897 5860 5937 5949
refl 5890
law 5951
subst 5894 5889 5860 5950 5952
+ 5879 1
+ 5872 5938
= 5954 5955
* 17 5912
+ 5957 5
+ 5958 1
+ 5957 8
= 5959 5960
all 5961
spec 23 5853 1246
spec 5962 5867 5963
spec 5956 112 5964
subst 5888 5890 5861 5953 5965
refl 5884
law 5967
subst 5887 5883 5861 5966 5968
+ 5880 1
+ 5 5954
= 5970 5971
spec 22 5868 1940
spec 5972 112 5973
subst 5882 5884 5862 5969 5974
= 5830 2595
= 5829 1
+ 5852 232
+ 51 5978
* 13 5979
+ 5 17
+ 5871 645
+ 51 5982
* 5981 5983
= 5984 1
+ 5853 5854
+ 1 5986
+ 5987 5866
+ 5872 5873
+ 5 5989
+ 5990 5877
= 5991 1
+ 5986 5866
+ 1 5993
+ 5989 5877
+ 5 5995
= 5996 8
+ 5989 1
+ 5872 5900
= 5998 5999
spec 5962 5854 5963
spec 6000 5866 6001
refl 5994
law 6003
subst 5997 5993 5868 6002 6004
+ 5990 1
+ 5 5998
= 6006 6007
spec 22 5986 1940
spec 6008 5866 6009
subst 5992 5994 5869 6005 6010
* 1 5979
* 5 5979
+ 6012 6013
* 5 5983
* 17 5983
+ 6015 6016
= 6017 1
+ 5987 6013
+ 5990 6016
= 6020 6006
= 6016 1
* 5 5978
+ 3470 6023
* 17 5982
+ 3472 6025
= 6026 1
+ 5 6023
+ 17 6025
= 6029 25
+ 5871 1
* 17 6031
+ 5874 70
= 6032 6033
* 112 8
+ 148 299
= 6035 6036
all 6037
spec 74 5 1246
spec 6038 5852 6039
spec 6034 232 6040
refl 6028
law 6042
subst 6030 6023 5865 6041 6043
+ 1 6025
= 6026 6045
refl 6024
law 6047
subst 6046 3470 5 3478 6048
subst 6027 6028 5866 6044 6049
* 17 216
+ 3472 70
= 6051 6052
spec 6038 51 6039
spec 6053 5978 6054
subst 6022 6024 5866 6050 6055
refl 6019
law 6057
subst 6021 6013 5866 6056 6058
+ 1 6016
= 6017 6060
= 6015 1
* 1 5978
+ 52 6063
* 5 5982
+ 3470 6065
= 6066 1
+ 1 6063
+ 5 6065
= 6069 8
* 5 6031
+ 5872 59
= 6071 6072
spec 74 1 1246
spec 73 5852 6074
spec 6073 232 6075
refl 6068
law 6077
subst 6070 6063 5986 6076 6078
+ 1 6065
= 6066 6080
spec 53 1 1246
refl 6064
law 6083
subst 6081 52 1 6082 6084
subst 6067 6068 5987 6079 6085
* 5 216
+ 3470 59
= 6087 6088
spec 73 51 6074
spec 6089 5978 6090
subst 6062 6064 5987 6086 6091
refl 6014
law 6093
subst 6061 6012 5987 6092 6094
subst 6018 6019 5988 6059 6095
* 5981 1
+ 59 70
= 6097 6098
spec 80 1 1246
spec 79 5 6100
spec 6099 5979 6101
subst 5985 6014 5988 6096 6102
subst 5985 5988 5869 6011 6103
* 13 4355
* 5981 4386
= 6106 6097
= 4386 1
+ 5978 51
+ 5982 51
= 6110 1
+ 5852 1920
+ 5871 216
+ 51 6031
= 6113 6114
+ 5912 8
+ 5912 1
+ 5 6117
= 6116 6118
all 6119
spec 34 5852 1246
spec 6120 51 6121
spec 6115 232 6122
+ 5852 1928
+ 5871 1930
= 6125 6031
refl 6124
law 6127
subst 6126 1928 1920 1933 6128
+ 5982 1
+ 5871 1867
= 6130 6131
+ 5912 5
+ 6133 1
= 6134 6116
all 6135
spec 23 5852 1246
spec 6136 232 6137
spec 6132 51 6138
subst 6111 6124 6112 6129 6139
subst 6111 6112 5979 6123 6140
s 5978
= 1 6110
+ 5978 0
s 6144
+ 5982 0
s 6146
= 6147 193
add0 5978
law 6149
refl 6145
law 6151
subst 6148 6144 5978 6150 6152
addS 5978 0
law 6154
subst 6111 6145 6142 6153 6155
refl 6109
law 6157
subst 6143 6109 6142 6156 6158
= 4386 193
= 4385 1
+ 51 127
* 6162 232
* 1920 645
= 6164 1
+ 232 5852
spec 1869 5852 1870
+ 5509 5852
* 51 645
+ 6169 5871
+ 1 5871
= 6170 6171
spec 56 232 1246
refl 6168
law 6174
subst 6172 5509 232 6173 6175
* 1920 1
+ 55 3011
= 6177 6178
spec 3495 127 3496
spec 6179 232 6180
subst 6165 6168 6166 6176 6181
subst 6165 6166 5978 6167 6182
* 1 645
= 4385 6184
= 233 1
+ 127 51
= 1852 1856
spec 15 127 1246
spec 6188 51 6189
= 1 1928
= 1928 1
s 1825
= 1793 193
refl 6193
law 6195
subst 6194 1825 127 1828 6196
addS 127 0
law 6198
subst 6192 6193 230 6197 6199
refl 6187
law 6201
subst 6191 6187 230 6200 6202
subst 6186 6187 6162 6190 6203
refl 4354
law 6205
subst 6185 230 6162 6204 6206
subst 6161 6163 5978 6183 6207
refl 4355
law 6209
subst 6160 4354 5978 6208 6210
subst 6108 6142 6109 6159 6211
subst 6108 6109 5979 6141 6212
refl 6105
law 6214
subst 6107 4355 5979 6213 6215
= 5829 4391
spec 3442 1 3443
refl 5825
law 6219
subst 6217 8 13 6218 6220
subst 5977 6105 5980 6216 6221
subst 5977 5980 5869 6104 6222
refl 5826
law 6224
subst 5976 5825 5869 6223 6225
subst 5864 5870 5862 5975 6226
subst 5863 5826 5862 6227 6225
+ 5859 5987
+ 5875 127
+ 5874 6230
+ 17 6231
+ 6232 5990
= 6233 1
+ 5854 5858
+ 5853 6235
+ 1 6236
+ 5 6237
+ 5873 6231
+ 5872 6239
+ 5 6240
+ 17 6241
= 6242 1
+ 5 6236
+ 1 6244
+ 17 6240
+ 5 6246
= 6247 8
= 6246 1
+ 5 6235
+ 5853 6250
+ 17 6239
+ 5872 6252
= 6253 5893
+ 17 5900
+ 5873 25
= 6255 6256
+ 5 113
= 5928 6258
all 6259
spec 34 5 1246
spec 6260 5854 6261
spec 6257 5858 6262
refl 6251
law 6264
subst 6254 6250 5860 6263 6265
+ 17 5893
+ 5872 25
= 6267 6268
spec 6260 5853 6261
spec 6269 6235 6270
subst 6249 6251 5861 6266 6271
refl 6245
law 6273
subst 6248 6244 5861 6272 6274
spec 6260 1 6261
spec 32 6236 6276
subst 6243 6245 5862 6275 6277
+ 5858 5987
+ 5 6279
+ 6231 5990
+ 17 6281
= 6282 25
= 6281 1
+ 5854 5857
+ 5853 6285
+ 1 6286
+ 5855 6287
+ 5873 6230
+ 5872 6289
+ 5 6290
+ 5874 6291
= 6292 1
+ 5855 6286
+ 1 6294
+ 5874 6290
+ 5 6296
= 6297 8
= 6296 1
+ 5855 6285
+ 5853 6300
+ 5874 6289
+ 5872 6302
= 6303 5893
+ 5874 5900
+ 5874 1
+ 5873 6306
= 6305 6307
+ 5913 1
+ 5 6309
= 5916 6310
all 6311
spec 34 5855 1246
spec 6312 5854 6313
spec 6308 5857 6314
refl 6301
law 6316
subst 6304 6300 6235 6315 6317
+ 5874 5893
+ 5872 6306
= 6319 6320
spec 6312 5853 6313
spec 6321 6285 6322
subst 6299 6301 6236 6318 6323
refl 6295
law 6325
subst 6298 6294 6236 6324 6326
+ 5874 8
+ 5 6306
= 6328 6329
spec 6312 1 6313
spec 6330 6286 6331
subst 6293 6295 6237 6327 6332
+ 5857 5987
+ 5855 6334
+ 6230 5990
+ 5874 6336
= 6337 6306
= 6336 1
+ 5854 112
+ 5853 6340
+ 1 6341
+ 5856 6342
+ 5873 127
+ 5872 6344
+ 5 6345
+ 5875 6346
= 6347 1
+ 5856 6341
+ 1 6349
+ 5875 6345
+ 5 6351
= 6352 8
= 6351 1
+ 5856 6340
+ 5853 6355
+ 5875 6344
+ 5872 6357
= 6358 5893
+ 5875 5900
+ 5873 5909
= 6360 6361
* 112 652
+ 6363 8
+ 6363 1
+ 5 6365
= 6364 6366
all 6367
spec 34 5856 1246
spec 6368 5854 6369
spec 6362 112 6370
refl 6356
law 6372
subst 6359 6355 6285 6371 6373
+ 5875 5893
+ 5872 5909
= 6375 6376
spec 6368 5853 6369
spec 6377 6340 6378
subst 6354 6356 6286 6374 6379
refl 6350
law 6381
subst 6353 6349 6286 6380 6382
+ 5875 8
+ 5 5909
= 6384 6385
spec 6368 1 6369
spec 6386 6341 6387
subst 6348 6350 6287 6383 6388
+ 112 5987
+ 5856 6390
+ 127 5990
+ 5875 6392
= 6393 5909
= 6392 1
+ 112 5986
+ 1 6396
+ 127 5989
+ 5 6398
= 6399 8
= 6398 1
+ 112 5854
+ 5853 6402
+ 127 5873
+ 5872 6404
= 6405 5893
= 128 2595
spec 15 112 1246
spec 6407 5854 6408
refl 6403
law 6410
subst 6406 6402 6340 6409 6411
+ 127 5893
+ 5872 128
= 6413 6414
+ 232 8
+ 5 1852
= 6416 6417
all 6418
spec 34 112 1246
spec 6419 5853 6420
spec 6415 5854 6421
subst 6401 6403 6341 6412 6422
refl 6397
law 6424
subst 6400 6396 6341 6423 6425
spec 6419 1 6420
spec 2238 5986 6427
subst 6395 6397 6342 6426 6428
refl 6391
law 6430
subst 6394 6390 6342 6429 6431
+ 6230 1
+ 5875 128
= 6433 6434
+ 6363 5
+ 6436 1
= 6437 6364
all 6438
spec 23 5856 1246
spec 6439 112 6440
spec 6435 5987 6441
subst 6339 6391 6343 6432 6442
subst 6339 6343 6287 6389 6443
refl 6335
law 6445
subst 6338 6334 6287 6444 6446
+ 6231 1
+ 5874 6433
= 6448 6449
spec 5918 5857 5919
spec 6450 5987 6451
subst 6284 6335 6288 6447 6452
subst 6284 6288 6237 6333 6453
refl 6280
law 6455
subst 6283 6279 6237 6454 6456
+ 6232 1
+ 17 6448
= 6458 6459
spec 5930 5858 5931
spec 6460 5987 6461
subst 6234 6280 6238 6457 6462
subst 6234 6238 5862 6278 6463
+ 5859 4995
+ 6232 5842
= 6466 6458
= 5842 1
* 5979 1
* 5983 5
= 6470 1
* 5978 1
+ 55 6472
* 5982 5
+ 1092 6474
= 6475 1
+ 1 6472
+ 5 6474
= 6478 8
= 6474 1
* 5852 1
+ 6481 3011
* 5871 5
* 645 5
+ 6483 6484
= 6485 1
+ 5853 3011
+ 5872 6484
= 6488 5893
= 3046 6184
spec 66 232 1246
spec 6490 1 6491
refl 6487
law 6493
subst 6489 3011 5854 6492 6494
+ 1 6484
= 6485 6496
= 6483 1
* 127 5854
* 232 5873
= 6500 1
* 1 127
* 6502 232
* 5856 1
* 5 3011
= 6504 6505
spec 86 1 1246
spec 85 127 6507
spec 6506 232 6508
* 909 232
* 232 5
* 6511 645
= 6512 6184
= 3011 5854
spec 66 127 1246
spec 6514 1 6515
refl 6510
law 6517
subst 6513 909 6502 6516 6518
= 1 6512
* 6511 1
* 232 59
= 6521 6522
* 6484 1
* 645 59
= 6524 6525
all 6526
spec 86 127 1246
spec 6527 1 6528
spec 6523 232 6529
subst 6520 6510 6499 6530 6518
subst 6501 6510 6503 6519 6531
subst 6501 6503 5853 6509 6532
* 127 3011
* 232 6484
= 6535 3011
refl 6534
law 6537
subst 6536 3011 5854 6492 6538
* 5871 1
* 232 3046
= 6540 6541
spec 6527 232 6528
spec 6542 1 6543
subst 6498 6534 6499 6539 6544
subst 6498 6499 5853 6533 6545
refl 6482
law 6547
subst 6497 6481 5853 6546 6548
subst 6486 6487 5986 6495 6549
* 5982 1
+ 6540 3046
= 6551 6552
* 6133 1
* 5912 1
+ 6555 59
= 6554 6556
all 6557
spec 80 5852 1246
spec 6558 232 6559
spec 6553 1 6560
subst 6480 6482 5986 6550 6561
refl 6477
law 6563
subst 6479 6472 5986 6562 6564
+ 1 6474
= 6475 6566
spec 56 1 1246
refl 6473
law 6569
subst 6567 55 1 6568 6570
subst 6476 6477 5987 6565 6571
* 5983 1
+ 55 6551
= 6573 6574
spec 3495 5978 3496
spec 6575 1 6576
subst 6471 6473 5987 6572 6577
= 5842 64
subst 6579 4355 5979 6213 5845
subst 6468 6469 5987 6578 6580
refl 6465
law 6582
subst 6467 4995 5987 6581 6583
+ 1 5842
= 5850 6585
= 5839 1
= 5839 2595
= 5838 1
= 5838 70
refl 5832
law 6591
subst 6590 4355 5979 6213 6592
subst 6589 6013 5866 6056 6593
refl 5833
law 6595
subst 6588 5832 5866 6594 6596
subst 6587 5896 5859 5934 6597
+ 5833 4995
refl 6599
law 6600
subst 6586 5833 5859 6598 6601
subst 5851 6465 6229 6584 6602
subst 5851 6229 5862 6464 6603
subst 5851 5862 5826 6228 6604
subst 5841 4995 17 5849 6605
subst 5831 5833 645 5837 6606
mp 5827 5828 6607
intro 6608
mp 5824 1246 6609
intro 6610
gen 6611
mp 5819 1246 6612
intro 6613
dne 6614
mp 5816 1246 6615
intro 6616
gen 6617
mp 602 5812 6618
intro 6619
dne 6620
mp 616 5806 6621
intro 6622
intro 6623
intro 6624
gen 6625
gen 6626
gen 6627
gen 6628
gen 6629
mp 626 5799 6630
intro 6631
* 773 260
+ 112 6633
= 6634 1
* 5 112
* 1 6636
* 17 112
* 1 6638
* 112 112
* 17 6640
* 1 6641
+ 17 6638
+ 5 6643
+ 6642 6644
+ 6639 6645
+ 6637 6646
+ 64 6647
* 5 260
+ 6649 112
* 6650 230
+ 6651 17
= 1 6652
= 6652 1
+ 6642 6643
+ 6639 6655
+ 6637 6656
+ 64 6657
+ 6658 5
* 5 17
* 17 127
* 5 6661
* 112 127
* 5 6663
* 127 127
* 112 6665
* 5 6666
+ 112 6663
+ 6667 6668
+ 6664 6669
+ 6662 6670
+ 6660 6671
+ 6672 17
= 6673 1
+ 6657 5
+ 64 6675
+ 6671 17
+ 6660 6677
+ 6660 1
= 6678 6679
= 6677 1
+ 6656 5
+ 6637 6682
+ 6670 17
+ 6662 6684
+ 6662 1
= 6685 6686
= 6684 1
+ 6655 5
+ 6639 6689
+ 6669 17
+ 6664 6691
+ 6664 1
= 6692 6693
= 6691 1
+ 6643 5
+ 6642 6696
+ 6668 17
+ 6667 6698
+ 6667 1
= 6699 6700
= 6698 1
+ 5 6638
+ 17 6703
+ 112 25
+ 17 113
= 6705 6706
spec 2239 5 2240
spec 6707 6638 6708
+ 6638 5
+ 17 6710
+ 6663 17
+ 112 6712
= 6713 113
+ 6663 1
+ 1 6663
= 6715 6716
spec 15 6638 1246
spec 6717 5 6718
refl 6711
law 6720
subst 6714 6710 6703 6719 6721
+ 6668 1
+ 112 6715
= 6723 6724
spec 2260 6638 2261
spec 6725 5 6726
subst 6702 6711 6704 6722 6727
subst 6702 6704 6644 6709 6728
refl 6697
law 6730
subst 6701 6696 6644 6729 6731
+ 6669 1
+ 6667 6723
= 6733 6734
* 232 232
* 127 6736
* 17 6737
+ 6738 5
+ 6739 1
+ 6738 8
= 6740 6741
all 6742
spec 23 6642 1246
spec 6743 6643 6744
spec 6735 5 6745
subst 6695 6697 6645 6732 6746
refl 6690
law 6748
subst 6694 6689 6645 6747 6749
+ 6670 1
+ 6664 6733
= 6751 6752
* 17 5852
+ 6754 5
+ 6755 1
+ 6754 8
= 6756 6757
all 6758
spec 23 6639 1246
spec 6759 6655 6760
spec 6753 5 6761
subst 6688 6690 6646 6750 6762
refl 6683
law 6764
subst 6687 6682 6646 6763 6765
+ 6671 1
+ 6662 6751
= 6767 6768
* 112 232
* 17 6770
+ 6771 5
+ 6772 1
+ 6771 8
= 6773 6774
all 6775
spec 23 6637 1246
spec 6776 6656 6777
spec 6769 5 6778
subst 6681 6683 6647 6766 6779
refl 6676
law 6781
subst 6680 6675 6647 6780 6782
+ 6672 1
+ 6660 6767
= 6784 6785
+ 6710 1
+ 6638 8
= 6787 6788
all 6789
spec 23 64 1246
spec 6790 6657 6791
spec 6786 5 6792
subst 6674 6676 6648 6783 6793
= 6652 42
= 6651 1
+ 6639 17
+ 64 6797
* 6798 2294
+ 6664 112
+ 6660 6800
* 6801 6162
= 6802 1
+ 64 6637
+ 6804 6656
+ 6660 6662
+ 6806 1
+ 6660 6686
= 6807 6808
spec 6790 6637 6791
spec 6809 6656 6810
* 64 2294
* 6797 2294
+ 6812 6813
* 6660 6162
* 6800 6162
+ 6815 6816
= 6817 1
+ 6804 6813
+ 6806 6816
= 6820 6807
= 6816 1
+ 6639 6642
+ 6823 6643
+ 6664 6667
+ 6825 1
+ 6664 6700
= 6826 6827
spec 6759 6642 6760
spec 6828 6643 6829
* 6639 2294
* 17 2294
+ 6831 6832
* 6664 6162
* 112 6162
+ 6834 6835
= 6836 1
+ 6823 6832
+ 6825 6835
= 6839 6826
= 6835 1
+ 3472 6638
* 112 51
+ 6843 6663
= 6844 6716
spec 53 17 1246
refl 6842
law 6847
subst 6845 3472 17 6846 6848
* 112 216
+ 6843 299
= 6850 6851
* 127 8
+ 269 909
= 6853 6854
all 6855
spec 74 17 1246
spec 6856 51 6857
spec 6852 112 6858
subst 6841 6842 6643 6849 6859
refl 6838
law 6861
subst 6840 6832 6643 6860 6862
+ 1 6835
= 6836 6864
= 6834 1
* 6639 51
* 6639 112
+ 6867 6868
* 6664 51
* 6664 127
+ 6870 6871
= 6872 1
+ 6639 6868
+ 6664 6871
= 6875 6693
= 6871 1
* 6638 112
* 1 6878
* 6663 127
* 5 6880
= 6881 59
* 6663 1
* 112 909
= 6883 6884
* 269 1
* 127 59
= 6886 6887
all 6888
spec 86 17 1246
spec 6889 112 6890
spec 6885 112 6891
refl 6879
law 6893
subst 6882 6878 6641 6892 6894
* 6664 1
* 5 6883
= 6896 6897
spec 85 6638 6507
spec 6898 112 6899
subst 6877 6879 6642 6895 6900
refl 6874
law 6902
subst 6876 6868 6642 6901 6903
+ 1 6871
= 6872 6905
spec 53 6639 1246
refl 6869
law 6908
subst 6906 6867 6639 6907 6909
subst 6873 6874 6823 6904 6910
* 6664 216
+ 6870 6896
= 6912 6913
* 6754 8
* 6754 5
* 6754 1
+ 6916 6917
= 6915 6918
all 6919
spec 74 6639 1246
spec 6920 51 6921
spec 6914 112 6922
subst 6866 6869 6823 6911 6923
refl 6833
law 6925
subst 6865 6831 6823 6924 6926
subst 6837 6838 6824 6863 6927
* 6800 1
+ 6896 299
= 6929 6930
* 6755 1
+ 6917 59
= 6932 6933
all 6934
spec 80 6639 1246
spec 6935 17 6936
spec 6931 2294 6937
subst 6822 6833 6824 6928 6938
subst 6822 6824 6656 6830 6939
refl 6819
law 6941
subst 6821 6813 6656 6940 6942
+ 1 6816
= 6817 6944
= 6815 1
* 64 51
* 64 112
+ 6947 6948
* 6660 51
* 6660 127
+ 6950 6951
= 6952 1
+ 64 6948
+ 6660 6951
= 6955 6679
* 6660 1
* 5 70
= 6957 6958
spec 85 5 6507
spec 6959 112 6960
refl 6954
law 6962
subst 6956 6948 6637 6961 6963
+ 1 6951
= 6952 6965
spec 53 64 1246
refl 6949
law 6968
subst 6966 6947 64 6967 6969
subst 6953 6954 6804 6964 6970
* 6660 216
+ 6950 6957
= 6972 6973
* 6638 8
* 6638 5
* 6638 1
+ 6976 6977
= 6975 6978
all 6979
spec 74 64 1246
spec 6980 51 6981
spec 6974 112 6982
subst 6946 6949 6804 6971 6983
refl 6814
law 6985
subst 6945 6812 6804 6984 6986
subst 6818 6819 6805 6943 6987
* 6801 1
+ 6957 6929
= 6989 6990
* 6710 1
+ 6977 59
= 6992 6993
all 6994
spec 80 64 1246
spec 6995 6797 6996
spec 6991 2294 6997
subst 6803 6814 6805 6988 6998
subst 6803 6805 6658 6811 6999
* 6798 253
* 6801 230
= 7002 6989
= 230 1
spec 6407 51 6408
= 1 6187
= 6187 1
= 6193 193
add0 112
law 7009
refl 2327
law 7011
subst 7008 2326 112 7010 7012
addS 112 0
law 7014
subst 7007 2327 253 7013 7015
refl 2321
law 7017
subst 7006 2321 253 7016 7018
subst 7004 2321 2294 7005 7019
refl 7001
law 7021
subst 7003 253 2294 7020 7022
* 1 230
= 6651 7024
= 6650 1
+ 64 6639
+ 7027 17
+ 6660 6664
+ 7029 1
+ 6660 6693
= 7030 7031
spec 6790 6639 6791
spec 7032 17 7033
= 6650 2317
= 6649 1
* 1 6703
* 5 25
+ 6660 59
= 7038 7039
spec 73 5 6074
spec 7040 6638 7041
= 6649 59
= 260 1
= 260 42
= 909 6502
spec 66 112 1246
spec 7046 17 7047
refl 582
law 7049
subst 7045 494 6638 7048 7050
subst 7044 6710 6703 6719 7051
refl 585
law 7053
subst 7043 582 6703 7052 7054
subst 7036 7037 7027 7042 7055
refl 586
law 7057
subst 7035 585 7027 7056 7058
subst 7026 7028 6798 7034 7059
refl 587
law 7061
subst 7025 586 6798 7060 7062
subst 6796 7001 6799 7023 7063
subst 6796 6799 6658 7000 7064
refl 588
law 7066
subst 6795 587 6658 7065 7067
subst 6654 6659 6648 6794 7068
subst 6653 588 6648 7069 7067
+ 6642 6703
+ 6639 7071
+ 6637 7072
+ 64 7073
+ 17 7074
+ 17 6663
+ 6667 7076
+ 6664 7077
+ 6662 7078
+ 6660 7079
+ 112 7080
= 7081 1
+ 17 7073
+ 64 7083
+ 112 7079
+ 6660 7085
= 7086 6679
= 7085 1
+ 17 7072
+ 6637 7089
+ 112 7078
+ 6662 7091
= 7092 6686
= 7091 1
+ 17 7071
+ 6639 7095
+ 112 7077
+ 6664 7097
= 7098 6693
= 7097 1
+ 6642 6704
+ 112 7076
+ 6667 7102
= 7103 6700
refl 7101
law 7105
subst 7104 6704 6644 6709 7106
+ 112 6700
+ 6667 113
= 7108 7109
spec 2239 6642 2240
spec 7110 6703 7111
subst 7100 7101 6645 7107 7112
refl 7096
law 7114
subst 7099 7095 6645 7113 7115
+ 112 6693
+ 6664 113
= 7117 7118
spec 2239 6639 2240
spec 7119 7071 7120
subst 7094 7096 6646 7116 7121
refl 7090
law 7123
subst 7093 7089 6646 7122 7124
+ 112 6686
+ 6662 113
= 7126 7127
spec 2239 6637 2240
spec 7128 7072 7129
subst 7088 7090 6647 7125 7130
refl 7084
law 7132
subst 7087 7083 6647 7131 7133
+ 112 6679
+ 6660 113
= 7135 7136
spec 2239 64 2240
spec 7137 7073 7138
subst 7082 7084 6648 7134 7139
= 6634 113
= 6633 1
* 1 112
+ 1 7143
+ 51 7144
* 7145 6703
* 5 127
+ 5 7147
+ 51 7148
* 7149 7076
= 7150 1
+ 6637 6823
+ 64 7152
+ 6703 7153
+ 6662 6825
+ 6660 7155
+ 7076 7156
= 7157 1
+ 6642 6638
+ 6639 7159
+ 6637 7160
+ 64 7161
+ 5 7162
+ 6667 6663
+ 6664 7164
+ 6662 7165
+ 6660 7166
+ 17 7167
= 7168 1
+ 5 7161
+ 64 7170
+ 17 7166
+ 6660 7172
= 7173 6679
= 7172 1
+ 5 7160
+ 6637 7176
+ 17 7165
+ 6662 7178
= 7179 6686
= 7178 1
+ 5 7159
+ 6639 7182
+ 17 7164
+ 6664 7184
= 7185 6693
+ 17 6700
+ 6667 25
= 7187 7188
spec 6260 6642 6261
spec 7189 6638 7190
refl 7183
law 7192
subst 7186 7182 7071 7191 7193
+ 17 6693
+ 6664 25
= 7195 7196
spec 6260 6639 6261
spec 7197 7159 7198
subst 7181 7183 7072 7194 7199
refl 7177
law 7201
subst 7180 7176 7072 7200 7202
+ 17 6686
+ 6662 25
= 7204 7205
spec 6260 6637 6261
spec 7206 7160 7207
subst 7175 7177 7073 7203 7208
refl 7171
law 7210
subst 7174 7170 7073 7209 7211
+ 17 6679
+ 6660 25
= 7213 7214
spec 6260 64 6261
spec 7215 7161 7216
subst 7169 7171 7074 7212 7217
+ 6638 7153
+ 5 7219
+ 6663 7156
+ 17 7221
= 7222 25
= 7221 1
+ 6638 7152
+ 64 7225
+ 6663 7155
+ 6660 7227
= 7228 6679
= 7227 1
+ 6638 6823
+ 6637 7231
+ 6663 6825
+ 6662 7233
= 7234 6686
= 7233 1
+ 6638 6642
+ 6639 7237
+ 6663 6667
+ 6664 7239
= 7240 6693
spec 6717 6642 6718
refl 7238
law 7243
subst 7241 7237 7159 7242 7244
+ 6663 6693
+ 6664 6715
= 7246 7247
+ 5852 8
+ 5852 1
+ 5 7250
= 7249 7251
all 7252
spec 34 6638 1246
spec 7253 6639 7254
spec 7248 6642 7255
subst 7236 7238 7160 7245 7256
refl 7232
law 7258
subst 7235 7231 7160 7257 7259
+ 6663 6686
+ 6662 6715
= 7261 7262
spec 7253 6637 7254
spec 7263 6823 7264
subst 7230 7232 7161 7260 7265
refl 7226
law 7267
subst 7229 7225 7161 7266 7268
+ 6663 6679
+ 6660 6715
= 7270 7271
spec 7253 64 7254
spec 7272 7152 7273
subst 7224 7226 7162 7269 7274
refl 7220
law 7276
subst 7223 7219 7162 7275 7277
+ 7076 1
+ 17 6715
= 7279 7280
spec 5930 6638 5931
spec 7281 7153 7282
subst 7158 7220 7163 7278 7283
subst 7158 7163 7074 7218 7284
* 51 6703
* 7144 6703
+ 7286 7287
* 51 7076
* 7148 7076
+ 7289 7290
= 7291 1
+ 6703 7287
+ 7076 7290
= 7294 7279
= 7290 1
+ 6637 6642
+ 7027 7297
+ 6662 6667
+ 7029 7299
= 7300 1
+ 6639 7297
+ 64 7302
+ 6664 7299
+ 6660 7304
= 7305 6679
+ 6664 6686
+ 6662 6693
= 7307 7308
+ 6754 1
+ 5 7310
= 6757 7311
all 7312
spec 34 6639 1246
spec 7313 6637 7314
spec 7309 6642 7315
refl 7303
law 7317
subst 7306 7302 7152 7316 7318
spec 7032 7297 7033
subst 7301 7303 7153 7319 7320
* 7143 6703
+ 7037 7322
* 5 7076
* 7147 7076
+ 7324 7325
= 7326 1
+ 7027 7322
+ 7029 7325
= 7329 7030
= 7325 1
* 7143 5
* 7143 6638
+ 7332 7333
* 7147 17
* 7147 6663
+ 7335 7336
= 7337 1
+ 6637 7333
+ 6662 7336
= 7340 6686
= 7336 1
* 112 6638
* 1 7343
* 127 6663
* 5 7345
= 7346 59
= 7345 1
* 494 112
* 259 127
= 7350 6502
refl 7349
law 7352
subst 7351 494 6638 7048 7353
= 1 7350
* 259 1
* 127 299
= 7356 7357
all 6523
spec 86 112 1246
spec 7359 17 7360
spec 7358 112 7361
subst 7355 7349 7343 7362 7353
subst 7348 7349 6878 7354 7363
subst 7348 6878 6641 6892 7364
refl 7344
law 7366
subst 7347 7343 6641 7365 7367
* 7147 1
* 5 909
= 7369 7370
spec 85 112 6507
spec 7371 6638 7372
subst 7342 7344 6642 7368 7373
refl 7339
law 7375
subst 7341 7333 6642 7374 7376
+ 1 7336
= 7337 7378
= 7335 1
* 1 148
* 5 146
= 7382 59
spec 7046 5 7047
refl 7381
law 7385
subst 7383 148 6636 7384 7386
spec 7371 5 7372
subst 7380 7381 6637 7387 7388
refl 7334
law 7390
subst 7379 7332 6637 7389 7391
subst 7338 7339 7297 7377 7392
* 7147 25
+ 7335 7369
= 7394 7395
* 17 232
* 7397 8
* 7397 5
* 7397 1
+ 7399 7400
= 7398 7401
all 7402
spec 74 7143 1246
spec 7403 5 7404
spec 7396 6638 7405
subst 7331 7334 7297 7393 7406
refl 7328
law 7408
subst 7330 7322 7297 7407 7409
+ 1 7325
= 7326 7411
refl 7323
law 7413
subst 7412 7037 7027 7042 7414
subst 7327 7328 7298 7410 7415
* 7148 1
+ 59 7369
= 7417 7418
spec 79 7143 6100
spec 7419 6703 7420
subst 7296 7323 7298 7416 7421
subst 7296 7298 7153 7321 7422
refl 7293
law 7424
subst 7295 7287 7153 7423 7425
+ 1 7290
= 7291 7427
= 7289 1
* 51 6638
+ 1092 7430
* 51 6663
+ 1810 7432
= 7433 1
+ 5 7430
+ 17 7432
= 7436 25
spec 56 6638 1246
refl 7435
law 7439
subst 7437 7430 6638 7438 7440
+ 1 7432
= 7433 7442
spec 56 5 1246
refl 7431
law 7445
subst 7443 1092 5 7444 7446
subst 7434 7435 6703 7441 7447
* 51 25
+ 1810 55
= 7449 7450
* 51 8
+ 1092 55
= 7452 7453
all 7454
spec 74 51 1246
spec 7455 5 7456
spec 7451 6638 7457
subst 7429 7431 6703 7448 7458
refl 7288
law 7460
subst 7428 7286 6703 7459 7461
subst 7292 7293 7154 7426 7462
* 7149 1
+ 55 7417
= 7464 7465
spec 3495 7144 3496
spec 7466 6703 7467
subst 7151 7288 7154 7463 7468
subst 7151 7154 7074 7285 7469
* 7145 582
* 7149 260
= 7472 7464
refl 7471
law 7474
subst 7473 582 6703 7052 7475
* 1 260
= 6633 7477
= 773 1
+ 7144 51
+ 7148 51
= 7481 1
+ 51 7143
+ 1 7483
spec 1924 7143 1926
+ 7143 51
+ 1 7486
+ 7147 51
+ 5 7488
= 7489 8
+ 7147 1
+ 1 7147
= 7491 7492
spec 15 7143 1246
spec 7493 51 7494
refl 7487
law 7496
subst 7490 7486 7483 7495 7497
+ 7148 1
+ 5 7491
= 7499 7500
spec 22 7143 1940
spec 7501 51 7502
subst 7482 7487 7484 7498 7503
subst 7482 7484 7145 7485 7504
s 7144
= 1 7481
+ 7144 0
s 7508
+ 7148 0
s 7510
= 7511 193
add0 7144
law 7513
refl 7509
law 7515
subst 7512 7508 7144 7514 7516
addS 7144 0
law 7518
subst 7482 7509 7506 7517 7519
refl 7480
law 7521
subst 7507 7480 7506 7520 7522
= 773 193
= 238 1
* 2294 1
* 6162 5
= 7527 1
+ 55 299
+ 1092 269
= 7530 1
+ 1 299
+ 5 269
= 7533 8
spec 7046 1 7047
refl 7532
law 7536
subst 7534 299 7143 7535 7537
+ 1 269
= 7530 7539
refl 7529
law 7541
subst 7540 55 1 6568 7542
subst 7531 7532 7144 7538 7543
* 6162 1
+ 55 909
= 7545 7546
spec 3495 112 3496
spec 7547 1 7548
subst 7528 7529 7144 7544 7549
= 238 64
refl 436
law 7552
subst 7551 253 2294 7020 7553
subst 7525 7526 7144 7550 7554
refl 581
law 7556
subst 7524 436 7144 7555 7557
subst 7479 7506 7480 7523 7558
subst 7479 7480 7145 7505 7559
refl 583
law 7561
subst 7478 581 7145 7560 7562
subst 7142 7471 7146 7476 7563
subst 7142 7146 7074 7470 7564
refl 584
law 7566
subst 7141 583 7074 7565 7567
subst 6635 7075 6648 7140 7568
subst 6635 6648 588 7070 7569
gen 7570
gen 7571
gen 7572
gen 7573
mp 593 6632 7574
intro 7575
imp 317 5383
all 7577
imp 7578 89
all 7579
imp 7580 89
imp 204 7581
all 7582
spec 7582 1 1246
spec 92 1 1246
mp 92 7584 7585
intro 7586
imp 435 5383
all 7588
imp 7589 89
all 7590
imp 7591 89
imp 226 7592
imp 7582 7593
all 7594
= 7 0
imp 7596 89
all 7597
imp 7598 89
imp 7599 571
all 7600
imp 7601 89
all 7602
imp 7603 89
imp 97 7604
ind 7582
* 6 112
s 7607
* 7608 1
* 451 0
s 7610
= 7609 7611
imp 7612 89
all 7613
imp 7614 89
imp 7599 7615
all 7616
spec 7602 0 1246
spec 181 1 1246
imp 97 186
imp 4264 7620
all 2702
spec 125 193 1246
spec 7622 0 7623
spec 7621 1 7624
mp 7599 7625 1246
mp 97 7626 2178
mp 180 7619 7627
intro 7628
dne 7629
intro 7630
gen 7631
mp 7617 7618 7632
intro 7633
intro 7634
mp 7605 7606 7635
spec 2009 5 2011
mp 102 7637 2013
mp 226 7638 1246
mp 204 1246 7639
* 4386 17
s 7641
= 5393 7642
imp 7643 89
all 7644
imp 7645 89
imp 962 7646
all 7647
imp 7648 89
all 7649
imp 7650 89
* 525 5
= 7652 5591
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
* 647 5
= 7659 5602
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 927 7666
imp 2801 7667
imp 4384 7668
imp 3010 7669
imp 1598 4430
imp 220 7671
all 7672
* 792 5
s 5634
= 7674 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 226 7682
imp 4519 7683
imp 7673 7684
imp 3045 7685
all 7686
= 216 652
imp 7688 89
all 7689
imp 7690 89
= 59 797
imp 7692 89
all 7693
imp 7694 89
imp 509 7695
imp 220 7696
all 7697
* 3700 5
* 4610 1
s 7700
= 7699 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 226 7708
imp 520 7709
imp 7698 7710
imp 7691 7711
all 7712
all 7713
spec 541 112 1246
spec 7714 17 7715
spec 7687 17 7716
spec 7670 5 7717
mp 505 7718 1246
mp 516 7719 1246
mp 1490 7720 1743
mp 298 7721 1246
* 5739 17
s 7723
= 5767 7724
imp 7725 89
all 7726
imp 7727 89
imp 1439 7728
all 7729
imp 7730 89
all 7731
imp 7732 89
* 4710 1
* 4741 17
s 7735
= 7734 7736
imp 7737 89
all 7738
imp 7739 89
imp 2399 7740
all 7741
imp 7742 89
all 7743
imp 7744 89
* 127 7724
+ 7746 17
* 5739 7747
s 7748
= 5767 7749
imp 7750 89
all 7751
imp 7752 89
imp 1439 7753
all 7754
* 17 5591
+ 7756 1
spec 7743 7757 1246
* 3700 1
= 7759 5
imp 7760 89
all 7761
imp 7762 89
s 5842
* 5442 7764
* 112 7764
+ 7766 5
* 4386 7767
s 7768
= 1 7749
* 5739 1
s 7771
* 127 7772
+ 7773 1
* 5739 7774
s 7775
* 5741 7772
= 7776 7777
* 4741 1
s 7779
* 5 7780
+ 7781 1
* 4741 7782
s 7783
* 4741 5
s 7785
* 7786 7780
= 7784 7787
all 7788
spec 552 4386 1246
spec 7789 112 7790
spec 7778 5 7791
refl 7769
law 7793
subst 7770 7769 7765 7792 7794
imp 1047 89
* 5741 7724
= 5767 7797
imp 7798 89
all 7799
imp 7800 89
* 4741 232
s 7802
= 7759 7803
imp 7804 89
all 7805
imp 7806 89
* 7803 5
= 7759 7808
imp 7809 89
all 7810
imp 7811 89
imp 7807 7812
= 5692 17
imp 7814 89
all 7815
imp 7816 89
= 5692 69
imp 7818 89
all 7819
imp 7820 89
imp 7817 7821
all 7822
* 193 645
s 7824
spec 398 7825 1246
spec 7823 5442 7826
spec 7813 7764 7827
= 7734 7803
imp 7829 89
all 7830
imp 7831 89
imp 1115 7832
spec 7833 1 1246
spec 210 1 1246
spec 209 127 7835
spec 401 1 1246
spec 400 127 7837
mp 1439 7838 1246
mp 1535 7836 7839
mp 7796 7840 1246
mp 268 7834 7841
mp 5771 7828 7842
mp 7801 1246 7843
intro 7844
* 4741 112
s 7846
* 7803 7847
= 7734 7848
imp 7849 89
all 7850
imp 7851 89
subst 843 1 127 1246 1297
* 1041 797
s 7854
* 7855 1
= 7856 5
imp 7857 89
all 7858
imp 7859 89
* 7764 5442
= 1 7797
* 5741 1
* 1 5741
= 7863 7864
spec 66 5442 1246
spec 7865 7764 7866
refl 7765
law 7868
subst 7862 7765 7861 7867 7869
* 233 652
s 7871
* 7872 1
= 7873 7724
imp 7874 89
all 7875
imp 7876 89
= 7856 7847
imp 7878 89
all 7879
imp 7880 89
* 7847 5
= 7856 7882
imp 7883 89
all 7884
imp 7885 89
imp 7881 7886
* 1561 1579
s 7888
* 7889 1
= 7890 17
imp 7891 89
all 7892
imp 7893 89
= 7890 69
imp 7895 89
all 7896
imp 7897 89
imp 7894 7898
all 7899
* 230 645
s 7901
spec 398 7902 1246
spec 7900 7764 7903
spec 7887 5442 7904
* 7902 17
= 7906 7764
spec 7875 17 1246
mp 7907 7908 1246
intro 7909
mp 7877 7905 7910
subst 7860 7861 7765 7870 7911
subst 7852 127 1 7853 7912
mp 7801 1246 7913
intro 7914
mp 7796 7845 7915
intro 7916
dne 7917
subst 7763 7765 7769 7795 7918
intro 7919
gen 7920
mp 7755 7758 7921
intro 7922
mp 7745 1246 7923
intro 7924
gen 7925
mp 7655 1246 7926
intro 7927
dne 7928
mp 7733 1246 7929
intro 7930
gen 7931
mp 7658 7722 7932
intro 7933
dne 7934
mp 7651 1246 7935
intro 7936
gen 7937
mp 7580 7640 7938
intro 7939
dne 7940
intro 7941
intro 7942
gen 7943
mp 7595 7636 7944
mp 7583 7587 7945
intro 7946
intro 7947
gen 7948
gen 7949
mp 580 7576 7950
intro 7951
s 148
* 17 7953
+ 7954 5
* 112 7955
s 7956
= 7957 1
* 17 17
* 5 7959
* 1 7960
* 1 17
+ 7962 6660
+ 7961 7963
+ 51 7964
s 494
* 7966 7953
= 1 7967
= 7967 1
+ 51 6660
+ 51 7962
* 7970 7971
+ 51 6638
+ 51 6636
* 7973 7974
= 7975 1
+ 7961 6660
+ 7971 7977
* 5 6641
+ 7979 6638
+ 7974 7980
= 7981 1
+ 7962 7977
+ 51 7983
+ 6636 7980
+ 51 7985
= 7986 216
+ 7979 1
+ 6636 7988
+ 6636 1
+ 7979 7990
= 7989 7991
+ 6661 8
+ 6661 1
+ 5 7994
= 7993 7995
all 7996
spec 34 7962 1246
spec 7997 7961 7998
spec 7992 6660 7999
refl 7984
law 8001
subst 7987 7983 7964 8000 8002
+ 7974 1
+ 51 7990
= 8004 8005
+ 1861 1
= 8007 1923
all 8008
spec 23 51 1246
spec 8009 7962 8010
spec 8006 7977 8011
subst 7982 7984 7965 8003 8012
* 51 7971
* 6660 7971
+ 8014 8015
* 51 7974
* 6638 7974
+ 8017 8018
= 8019 1
+ 7971 8015
+ 7974 8018
= 8022 8004
= 8018 1
+ 6660 7961
+ 6638 1
+ 1 6638
= 8026 8027
spec 15 6660 1246
spec 8028 7961 8029
* 6660 7962
+ 6950 8031
* 6638 51
* 6638 6636
+ 8033 8034
= 8035 1
+ 6660 8031
+ 6638 8034
= 8038 8026
= 8034 1
* 1 7959
* 5 8041
* 5 6640
* 17 8043
= 8044 1
* 64 7959
spec 6959 7959 6960
* 59 7959
* 69 6640
* 1 6640
= 8049 8050
= 70 7962
spec 66 5 1246
spec 8052 1 8053
refl 8048
law 8055
subst 8051 59 64 8054 8056
= 1 8049
* 148 1
* 112 59
= 8059 8060
all 8061
spec 86 5 1246
spec 8062 1 8063
spec 84 7959 8064
subst 8058 8048 8042 8065 8056
subst 8045 8048 8046 8057 8066
subst 8045 8046 7961 8047 8067
* 17 7962
* 5 8069
* 112 6636
* 17 8071
= 8072 70
= 8071 1
* 7962 17
* 6636 1
* 5 299
= 8076 8077
spec 85 17 6507
spec 8078 17 8079
* 70 17
* 148 112
= 8082 7143
= 299 7143
spec 66 17 1246
spec 8084 1 8085
refl 8081
law 8087
subst 8083 70 7962 8086 8088
= 1 8082
spec 6889 1 6890
spec 8061 17 8091
subst 8090 8081 8069 8092 8088
subst 8074 8081 8075 8089 8093
subst 8074 8075 8041 8080 8094
refl 8070
law 8096
subst 8073 8069 8041 8095 8097
* 17 299
= 6977 8099
spec 8062 17 8063
spec 8100 7962 8101
subst 8040 8070 8042 8098 8102
subst 8040 8042 7961 8068 8103
refl 8037
law 8105
subst 8039 8031 7961 8104 8106
+ 1 8034
= 8035 8108
spec 53 6660 1246
refl 8032
law 8111
subst 8109 6950 6660 8110 8112
subst 8036 8037 8025 8107 8113
* 6638 216
+ 8033 6977
= 8115 8116
* 6663 8
* 6663 5
+ 8119 6883
= 8118 8120
all 8121
spec 74 6660 1246
spec 8122 51 8123
spec 8117 7962 8124
subst 8024 8032 8025 8114 8125
subst 8024 8025 7977 8030 8126
refl 8021
law 8128
subst 8023 8015 7977 8127 8129
+ 1 8018
= 8019 8131
= 8017 1
* 51 7962
+ 3469 8134
* 51 6636
+ 3469 8136
= 8137 1
+ 51 8134
+ 51 8136
= 8140 216
spec 56 7962 1246
refl 8139
law 8143
subst 8141 8134 7962 8142 8144
+ 1 8136
= 8137 8146
refl 8135
law 8148
subst 8147 3469 51 3484 8149
subst 8138 8139 7971 8145 8150
* 51 216
+ 3469 55
= 8152 8153
spec 7455 51 7456
spec 8154 7962 8155
subst 8133 8135 7971 8151 8156
refl 8016
law 8158
subst 8132 8014 7971 8157 8159
subst 8020 8021 7978 8130 8160
* 7973 1
+ 55 6977
= 8162 8163
spec 3495 6660 3496
spec 8164 7971 8165
subst 7976 8016 7978 8161 8166
subst 7976 7978 7965 8013 8167
* 7970 543
* 7973 7953
= 8170 8162
= 7953 1
+ 7962 51
+ 1 6636
= 7990 8174
spec 15 7962 1246
spec 8175 51 8176
s 7962
+ 6636 51
= 1 8179
= 8179 1
+ 7962 0
s 8182
+ 6636 0
s 8184
= 8185 193
add0 7962
law 8187
refl 8183
law 8189
subst 8186 8182 7962 8188 8190
addS 7962 0
law 8192
subst 8181 8183 8178 8191 8193
refl 8173
law 8195
subst 8180 8173 8178 8194 8196
= 7953 193
refl 543
law 8199
subst 8198 70 7962 8086 8200
subst 8172 8178 8173 8197 8201
subst 8172 8173 7971 8177 8202
refl 8169
law 8204
subst 8171 543 7971 8203 8205
* 1 7953
= 7967 8207
= 7966 1
+ 6660 51
spec 8028 51 8029
s 6660
+ 6638 51
= 1 8213
= 8213 1
+ 6660 0
s 8216
+ 6638 0
s 8218
= 8219 193
add0 6660
law 8221
refl 8217
law 8223
subst 8220 8216 6660 8222 8224
addS 6660 0
law 8226
subst 8215 8217 8212 8225 8227
refl 8210
law 8229
subst 8214 8210 8212 8228 8230
= 7966 193
spec 8084 5 8085
refl 548
law 8234
subst 8232 69 6660 8233 8235
subst 8209 8212 8210 8231 8236
subst 8209 8210 7970 8211 8237
refl 549
law 8239
subst 8208 548 7970 8238 8240
subst 7969 8169 7972 8206 8241
subst 7969 7972 7965 8168 8242
subst 7968 549 7965 8243 8240
+ 7964 51
+ 6636 6638
+ 7979 8246
+ 8247 51
= 8248 1
+ 51 7963
+ 7961 8250
+ 7979 216
+ 51 7988
= 8252 8253
* 17 6666
+ 8255 8
+ 8255 1
+ 5 8257
= 8256 8258
all 8259
spec 34 7961 1246
spec 8260 51 8261
spec 8254 7963 8262
+ 7963 51
+ 7961 8264
+ 8246 51
+ 7979 8266
= 8267 7988
= 8266 1
+ 7962 7970
+ 6636 216
= 8271 8005
spec 7997 51 7998
spec 8272 6660 8273
+ 7962 8210
+ 6636 8213
= 8276 7990
refl 8275
law 8278
subst 8277 8210 7970 8211 8279
+ 8246 1
+ 6636 8026
= 8281 8282
+ 6661 5
+ 8284 1
= 8285 7993
all 8286
spec 23 7962 1246
spec 8287 6660 8288
spec 8283 51 8289
subst 8269 8275 8270 8280 8290
subst 8269 8270 8250 8274 8291
refl 8265
law 8293
subst 8268 8264 8250 8292 8294
+ 8247 1
+ 7979 8281
= 8296 8297
+ 8255 5
+ 8299 1
= 8300 8256
all 8301
spec 23 7961 1246
spec 8302 7963 8303
spec 8298 51 8304
subst 8249 8265 8251 8295 8305
subst 8249 8251 7965 8263 8306
s 7964
= 1 8248
+ 7964 0
s 8310
+ 8247 0
s 8312
= 8313 193
add0 7964
law 8315
refl 8311
law 8317
subst 8314 8310 7964 8316 8318
addS 7964 0
law 8320
subst 8249 8311 8308 8319 8321
refl 8245
law 8323
subst 8309 8245 8308 8322 8324
= 7957 193
= 7956 1
* 1 6660
+ 8328 5
+ 1 8329
* 17 8330
* 5 6638
+ 8332 17
+ 5 8333
* 112 8334
= 8335 1
* 17 8329
+ 70 8337
* 112 8333
+ 148 8339
= 8340 1
+ 7962 8337
+ 6636 8339
= 8343 7990
= 8339 1
* 17 8328
+ 8346 69
* 112 8332
+ 8348 494
= 8349 1
+ 7961 69
+ 7979 494
= 8352 7988
refl 8351
law 8354
subst 8353 69 6660 8233 8355
+ 1 494
= 8349 8357
= 8348 1
* 17 6660
* 1 8360
* 5 7343
= 8362 59
= 7343 1
* 6660 17
spec 8100 17 8101
* 69 17
= 7349 7143
refl 8367
law 8369
subst 8368 69 6660 8233 8370
= 1 7349
* 494 1
* 112 70
= 8373 8374
spec 6889 5 6890
spec 8375 17 8376
subst 8372 8367 8360 8377 8370
subst 8364 8367 8365 8371 8378
subst 8364 8365 7960 8366 8379
refl 8361
law 8381
subst 8363 8360 7960 8380 8382
* 7962 6660
spec 8078 6660 8079
* 70 6660
* 148 6638
= 8387 6639
refl 8386
law 8389
subst 8388 70 7962 8086 8390
= 1 8387
spec 8061 6660 8091
subst 8392 8386 8346 8393 8390
subst 8359 8386 8384 8391 8394
subst 8359 8384 8361 8385 8395
subst 8359 8361 7961 8383 8396
refl 8347
law 8398
subst 8358 8346 7961 8397 8399
subst 8350 8351 7977 8356 8400
+ 8332 1
* 112 8402
+ 8348 299
= 8403 8404
spec 6856 8328 6857
spec 8405 5 8406
subst 8345 8347 7977 8401 8407
refl 8342
law 8409
subst 8344 8337 7977 8408 8410
+ 1 8339
= 8340 8412
refl 8338
law 8414
subst 8413 70 7962 8086 8415
subst 8341 8342 7983 8411 8416
spec 6856 1 6857
spec 6037 8329 8418
subst 8336 8338 7983 8417 8419
subst 8336 7983 7964 8000 8420
= 7956 299
= 7955 1
+ 8329 1
+ 8333 5
= 8425 1
+ 8328 13
+ 8332 8
+ 5 8402
= 8428 8429
* 17 6663
+ 8431 8
+ 8431 1
+ 5 8433
= 8432 8434
all 8435
spec 34 8328 1246
spec 8436 1 8437
spec 8430 5 8438
+ 8328 8
+ 8332 18
= 8441 8402
refl 8440
law 8443
subst 8442 8 13 6218 8444
+ 8333 1
+ 8332 25
= 8446 8447
+ 8431 5
+ 8449 1
= 8450 8432
all 8451
spec 23 8328 1246
spec 8452 5 8453
spec 8448 1 8454
subst 8426 8440 8427 8445 8455
subst 8426 8427 8330 8439 8456
= 7955 13
= 7954 1
* 5 7971
* 17 7974
= 8461 1
+ 5 8328
spec 3442 8328 3443
* 5 7962
+ 3470 8465
* 17 6636
+ 3472 8467
= 8468 1
+ 5 8465
+ 17 8467
= 8471 25
= 8467 1
* 64 17
spec 6959 17 6960
* 59 17
* 69 112
= 8477 7143
refl 8476
law 8479
subst 8478 59 64 8054 8480
= 1 8477
spec 84 17 8064
subst 8482 8476 8465 8483 8480
subst 8473 8476 8474 8481 8484
subst 8473 8474 8328 8475 8485
refl 8470
law 8487
subst 8472 8465 8328 8486 8488
+ 1 8467
= 8468 8490
refl 8466
law 8492
subst 8491 3470 5 3478 8493
subst 8469 8470 8463 8489 8494
spec 6053 7962 6054
subst 8462 8466 8463 8495 8496
subst 8462 8463 8329 8464 8497
= 7954 70
refl 544
law 8500
subst 8499 543 7971 8203 8501
subst 8459 8460 8329 8498 8502
refl 545
law 8504
subst 8458 544 8329 8503 8505
subst 8423 8424 8330 8457 8506
refl 546
law 8508
subst 8422 545 8330 8507 8509
subst 8327 8331 7964 8421 8510
refl 547
law 8512
subst 8326 546 7964 8511 8513
subst 7958 8308 8245 8325 8514
subst 7958 8245 7965 8307 8515
subst 7958 7965 549 8244 8516
gen 8517
gen 8518
gen 8519
mp 553 7952 8520
intro 8521
* 4089 5
* 7902 1
s 8524
= 8523 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
= 58 232
imp 8533 89
all 8534
spec 4383 193 1246
spec 378 1 1246
mp 378 8536 8537
= 113 127
imp 8539 89
all 8540
imp 8541 89
imp 743 186
imp 908 8543
spec 7622 17 7623
spec 8544 112 8545
+ 193 5
= 8547 17
spec 315 5 1246
+ 6 17
= 8550 1
+ 51 13
+ 168 5
= 1 8553
= 8553 1
+ 2292 5
= 8556 1
+ 51 18
= 8558 216
refl 1923
law 8560
subst 8559 8 13 6218 8561
+ 2292 1
+ 51 25
= 8563 8564
spec 8009 5 8010
spec 8565 1 8566
subst 8557 1923 8552 8562 8567
= 8553 13
refl 7
law 8570
subst 8569 6 1861 3459 8571
subst 8555 8007 8552 8568 8572
subst 8554 7 8552 8573 8571
+ 216 5
spec 8009 1 8010
spec 8008 5 8576
= 8550 42
refl 8547
law 8579
subst 8578 193 216 1910 8580
subst 8551 8575 8552 8577 8581
subst 8551 8552 7 8574 8582
subst 8551 7 17 1246 8583
mp 8548 8549 8584
intro 8585
mp 317 8546 8586
mp 8542 8587 1246
mp 927 8538 8588
* 4544 5
s 7873
= 8590 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
* 4089 1
* 4088 4088
* 4088 8600
s 8601
= 8599 8602
imp 8603 89
all 8604
= 216 4088
imp 8606 89
all 8607
imp 8608 89
spec 492 521 1246
= 216 238
imp 8611 89
all 8612
imp 8613 89
imp 220 8614
imp 958 8615
spec 386 168 1246
spec 8616 232 8617
mp 830 8618 5569
mp 3045 8619 1246
mp 8609 8610 8620
* 233 797
s 8622
* 8623 5
s 7856
= 8624 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
* 230 17
* 230 4543
* 8633 8634
+ 8635 5
* 4544 8636
= 8637 8591
imp 8638 89
all 8639
imp 8640 89
* 253 4088
* 1180 8642
+ 8643 1
spec 8630 8644 1246
* 4089 8644
* 7902 8643
s 8647
= 8646 8648
spec 8639 8643 1246
= 8637 1
* 4089 8643
+ 8652 8599
* 4544 8635
+ 8654 8590
= 8655 1
+ 8652 8602
* 4543 4543
* 4543 8658
s 8659
+ 8654 8660
= 8661 1
* 646 8643
s 8663
+ 8652 8664
* 4434 8635
s 8666
+ 8654 8667
= 8668 1
+ 4089 646
* 8670 8643
s 8671
+ 4544 4434
* 8673 8635
s 8674
* 1 8635
s 8676
= 8675 8677
= 1 7872
= 7872 1
+ 253 168
* 8681 645
s 8682
+ 230 253
* 8684 652
s 8685
= 8686 1
+ 4088 646
s 8688
= 1 8673
+ 4544 1
+ 4543 1
s 8692
= 8691 8693
spec 11 4088 1246
spec 8694 646 8695
refl 8670
law 8697
subst 8690 8670 8689 8696 8698
= 8686 193
* 8684 1
+ 241 436
= 8701 8702
+ 233 5
* 8704 1
+ 1440 59
= 8705 8706
all 8707
spec 80 253 1246
spec 8708 168 8709
spec 8703 645 8710
refl 8683
law 8712
subst 8700 8682 8688 8711 8713
subst 8687 8689 8670 8699 8714
* 1 652
s 8716
= 7872 8717
+ 253 17
s 8719
= 1 8684
addS 253 17
law 8722
refl 8681
law 8724
subst 8721 8681 8720 8723 8725
= 233 193
+ 230 112
= 1 8728
refl 8719
law 8730
subst 8729 8719 127 1246 8731
refl 230
law 8733
subst 8727 127 8719 8732 8734
subst 6186 8720 8681 8726 8735
refl 7902
law 8737
subst 8718 230 8681 8736 8738
subst 8680 8683 8670 8715 8739
subst 8679 7902 8670 8740 8738
refl 8672
law 8742
subst 8678 8670 7902 8741 8743
+ 8652 8663
s 8745
+ 8654 8666
s 8747
= 8748 193
= 1 8674
* 8673 1
* 4544 1
* 4434 1
+ 8752 8753
= 8751 8754
+ 8623 5
* 8756 1
* 8623 1
+ 8758 59
= 8757 8759
all 8760
spec 80 4089 1246
spec 8761 646 8762
spec 8755 8643 8763
refl 8671
law 8765
subst 8750 8671 8745 8764 8766
refl 8746
law 8768
subst 8749 8745 8671 8767 8769
addS 8652 8663
law 8771
subst 8669 8746 8672 8770 8772
subst 8669 8672 8648 8744 8773
+ 8654 193
= 8661 8775
= 1 8666
= 8666 1
* 168 1180
* 645 8642
* 8779 8780
* 652 8634
* 1 8782
= 8783 8659
* 253 8633
= 1 8785
= 8785 1
* 168 5
* 253 8788
* 253 17
* 230 8790
= 8791 241
refl 8789
law 8793
subst 8792 8788 645 1246 8794
+ 8332 6636
+ 6660 8796
+ 5 8797
= 1 8791
= 8791 1
+ 5 6660
* 2294 8801
* 6162 6643
= 8803 1
+ 8801 8796
+ 6643 1
+ 17 8026
= 8806 8807
spec 5930 6660 5931
spec 8808 8796 8809
* 51 8801
* 112 8801
+ 8811 8812
* 51 6643
* 127 6643
+ 8814 8815
= 8816 1
+ 8801 8812
+ 6643 8815
= 8819 8806
= 8815 1
+ 6636 8332
+ 1 6661
= 7994 8823
spec 15 6636 1246
spec 8824 8332 8825
* 112 6660
+ 148 8827
* 127 6638
+ 146 8829
= 8830 1
+ 6636 8827
+ 6661 8829
= 8833 7994
= 8829 1
* 5 494
* 17 259
= 8837 70
refl 8836
law 8839
subst 8838 494 6638 7048 8840
* 6636 17
* 6661 1
* 17 909
= 8843 8844
spec 8062 112 8063
spec 8845 17 8846
* 148 17
* 146 112
= 8849 7143
refl 8848
law 8851
subst 8850 148 6636 7384 8852
= 1 8849
* 146 1
* 127 70
= 8855 8856
spec 7359 5 7360
spec 8857 17 8858
subst 8854 8848 8827 8859 8852
subst 8835 8848 8842 8853 8860
subst 8835 8842 8836 8847 8861
subst 8835 8836 8332 8841 8862
refl 8832
law 8864
subst 8834 8827 8332 8863 8865
+ 1 8829
= 8830 8867
refl 8828
law 8869
subst 8868 148 6636 7384 8870
subst 8831 8832 8822 8866 8871
* 127 25
+ 146 909
= 8873 8874
* 232 8
+ 6511 3011
= 8876 8877
all 8878
spec 74 112 1246
spec 8879 5 8880
spec 8875 6660 8881
subst 8821 8828 8822 8872 8882
subst 8821 8822 8796 8826 8883
refl 8818
law 8885
subst 8820 8812 8796 8884 8886
+ 1 8815
= 8816 8888
= 8814 1
* 51 6660
+ 1092 8891
+ 1810 7430
= 8893 1
+ 5 8891
+ 17 7430
= 8896 25
spec 56 6660 1246
refl 8895
law 8899
subst 8897 8891 6660 8898 8900
+ 1 7430
= 8893 8902
refl 8892
law 8904
subst 8903 1092 5 7444 8905
subst 8894 8895 8801 8901 8906
spec 7451 6660 7457
subst 8890 8892 8801 8907 8908
refl 8813
law 8910
subst 8889 8811 8801 8909 8911
subst 8817 8818 8805 8887 8912
spec 7547 8801 7548
subst 8804 8813 8805 8913 8914
subst 8804 8805 8798 8810 8915
* 2294 8788
* 6162 8790
= 8918 7545
= 8790 1
* 2292 5
* 2294 17
= 8922 1
+ 1092 69
+ 1810 494
= 8925 1
+ 5 69
+ 17 494
= 8928 25
refl 8927
law 8930
subst 8929 69 6660 8233 8931
= 8925 8357
refl 8924
law 8934
subst 8933 1092 5 7444 8935
subst 8926 8927 8801 8932 8936
= 7526 7529
spec 3495 17 3496
spec 8938 5 8939
subst 8923 8924 8801 8937 8940
= 8790 7962
refl 8788
law 8943
subst 8942 168 2292 2340 8944
subst 8920 8921 8801 8941 8945
refl 8917
law 8947
subst 8919 8788 8801 8946 8948
* 1 8790
= 8791 8950
subst 8951 253 2294 7020 8794
subst 8800 8917 8802 8949 8952
subst 8800 8802 8798 8916 8953
subst 8799 8789 8798 8954 8794
+ 5 6636
* 2292 8956
+ 17 6661
* 2294 8958
= 8959 1
+ 6660 8332
+ 8956 8961
+ 6638 8431
+ 8958 8963
= 8964 1
+ 6636 8961
+ 5 8966
+ 6661 8963
+ 17 8968
= 8969 25
= 8968 1
+ 6660 8822
+ 6661 8431
+ 6638 8973
= 8974 8026
refl 8972
law 8976
subst 8975 8822 8796 8826 8977
+ 6661 8026
+ 6638 7994
= 8979 8980
+ 6770 8
+ 6770 1
+ 5 8983
= 8982 8984
all 8985
spec 34 6636 1246
spec 8986 6660 8987
spec 8981 8332 8988
subst 8971 8972 8797 8978 8989
refl 8967
law 8991
subst 8970 8966 8797 8990 8992
+ 8958 1
+ 17 7994
= 8994 8995
spec 5930 6636 5931
spec 8996 8961 8997
subst 8965 8967 8798 8993 8998
* 51 8956
* 17 8956
+ 9000 9001
* 51 8958
* 112 8958
+ 9003 9004
= 9005 1
+ 8956 9001
+ 8958 9004
= 9008 8994
= 9004 1
+ 69 8467
* 112 6661
+ 494 9012
= 9013 1
+ 6660 8467
+ 6638 9012
= 9016 8026
= 9012 1
* 6660 112
spec 8100 112 8101
* 494 127
= 9021 6502
refl 8477
law 9023
subst 9022 69 6660 8233 9024
= 1 9021
spec 8375 112 8376
subst 9026 8477 8467 9027 9024
subst 9018 8477 9019 9025 9028
subst 9018 9019 8332 9020 9029
refl 9015
law 9031
subst 9017 8467 8332 9030 9032
+ 1 9012
= 9013 9034
refl 9011
law 9036
subst 9035 69 6660 8233 9037
subst 9014 9015 8961 9033 9038
* 112 25
+ 494 299
= 9040 9041
spec 6856 5 6857
spec 9042 6636 9043
subst 9010 9011 8961 9039 9044
refl 9007
law 9046
subst 9009 9001 8961 9045 9047
+ 1 9004
= 9005 9049
= 9003 1
+ 1092 8136
* 51 6661
+ 1810 9053
= 9054 1
+ 5 8136
+ 17 9053
= 9057 25
spec 56 6636 1246
refl 9056
law 9060
subst 9058 8136 6636 9059 9061
+ 1 9053
= 9054 9063
refl 9052
law 9065
subst 9064 1092 5 7444 9066
subst 9055 9056 8956 9062 9067
spec 7451 6636 7457
subst 9051 9052 8956 9068 9069
refl 9002
law 9071
subst 9050 9000 8956 9070 9072
subst 9006 9007 8962 9048 9073
spec 8938 8956 8939
subst 8960 9002 8962 9074 9075
subst 8960 8962 8798 8999 9076
* 2292 1180
* 2294 8633
= 9079 7526
= 8633 1
* 2294 5
* 6162 17
= 9083 1
+ 1092 148
+ 1810 146
= 9086 1
+ 5 148
+ 17 146
= 9089 25
refl 9088
law 9091
subst 9090 148 6636 7384 9092
+ 1 146
= 9086 9094
refl 9085
law 9096
subst 9095 1092 5 7444 9097
subst 9087 9088 8956 9093 9098
spec 7547 5 7548
subst 9084 9085 8956 9099 9100
= 8633 7962
refl 1180
law 9103
subst 9102 253 2294 7020 9104
subst 9081 9082 8956 9101 9105
refl 9078
law 9107
subst 9080 1180 8956 9106 9108
* 1 8633
= 8785 9110
refl 8779
law 9112
subst 9111 168 2292 2340 9113
subst 8787 9078 8957 9109 9114
subst 8787 8957 8798 9077 9115
subst 8787 8798 8789 8955 9116
subst 8787 8789 4088 8795 9117
subst 8786 8779 4088 9118 9113
* 4543 1
= 9120 8659
= 1 8782
= 8782 1
* 645 253
* 9124 4088
* 652 230
* 9126 4543
* 1 4543
= 9127 9128
* 652 1
= 9130 8716
spec 66 645 1246
spec 9131 253 9132
refl 9125
law 9134
subst 9129 9124 4088 9133 9135
= 1 9127
* 9126 1
* 652 241
= 9138 9139
* 797 5
* 9141 1
* 797 59
= 9142 9143
all 9144
spec 86 645 1246
spec 9145 253 9146
spec 9140 4088 9147
subst 9137 9125 8780 9148 9135
subst 9123 9125 8600 9136 9149
refl 8780
law 9151
subst 9122 8780 8600 9150 9152
refl 8601
law 9154
subst 9121 8600 8780 9153 9155
subst 8784 4088 8779 9119 9156
* 8633 1
* 4434 9158
* 8785 9130
= 9159 9160
* 5650 59
* 797 1
* 238 9163
= 9162 9164
all 9165
* 5167 59
* 3684 70
= 9167 9168
all 9169
all 9170
spec 500 168 1246
spec 9171 645 9172
spec 9166 1180 9173
spec 9161 8642 9174
subst 8778 8781 8601 9157 9175
refl 8663
law 9177
subst 8777 8663 8601 9176 9178
refl 8657
law 9180
subst 8776 8601 8663 9179 9181
subst 8662 8665 8648 8774 9182
+ 8654 1
= 8655 9184
refl 8653
law 9186
subst 9185 8599 8602 1246 9187
subst 8656 8657 8648 9183 9188
+ 8635 1
* 4544 9190
+ 8654 8752
= 9191 9192
* 8623 8
+ 8624 8758
= 9194 9195
all 9196
spec 74 4089 1246
spec 9197 8643 9198
spec 9193 1 9199
subst 8651 8653 8648 9189 9200
mp 8649 8650 9201
intro 9202
mp 8641 8645 9203
intro 9204
mp 8632 1246 9205
intro 9206
gen 9207
mp 8605 8621 9208
intro 9209
dne 9210
mp 8598 1246 9211
intro 9212
gen 9213
mp 8535 8589 9214
intro 9215
dne 9216
mp 8532 1246 9217
intro 9218
gen 9219
mp 225 1246 9220
intro 9221
dne 9222
intro 9223
intro 9224
intro 9225
intro 9226
gen 9227
gen 9228
gen 9229
gen 9230
mp 542 8522 9231
intro 9232
* 259 69
= 9234 1
* 112 83
* 112 69
* 127 9237
= 9238 1
* 112 6958
* 146 148
= 1 9241
spec 8857 70 8858
refl 496
law 9244
subst 9242 496 9240 9243 9245
= 9238 909
= 9237 1
* 17 148
= 1 9249
= 9249 1
= 9249 70
refl 6958
law 9253
subst 9252 70 7962 8086 9254
subst 9251 8465 8328 8486 9255
subst 9250 6958 8328 9256 9254
* 17 64
= 8827 1
* 1 69
= 8836 59
refl 9260
law 9262
subst 9261 69 6660 8233 9263
* 7962 5
spec 8078 5 8079
* 70 5
= 8848 7962
refl 9267
law 9269
subst 9268 70 7962 8086 9270
= 1 8848
spec 8061 5 8091
subst 9272 9267 9258 9273 9270
subst 9259 9267 9265 9271 9274
subst 9259 9265 9260 9266 9275
subst 9259 9260 8328 9264 9276
= 9237 299
refl 83
law 9279
subst 9278 59 64 8054 9280
subst 9248 9258 8328 9277 9281
subst 9248 8328 6958 9257 9282
refl 9236
law 9284
subst 9247 83 6958 9283 9285
subst 9239 9240 496 9246 9286
spec 7358 59 7361
subst 9235 9236 496 9287 9288
gen 9289
gen 9290
gen 9291
gen 9292
mp 501 9233 9293
intro 9294
spec 221 1 1246
mp 220 9296 1246
* 17 7959
s 9298
= 871 9299
imp 9300 89
all 9301
imp 9302 89
s 59
* 6 9304
= 9305 487
spec 9301 9304 1246
s 64
* 193 9308
* 1 1
* 1 9310
s 9311
= 9309 9312
subst 1324 5 193 1246 2349
* 6 5
s 9315
* 1116 9316
= 9317 1
+ 9310 9311
+ 9310 9319
+ 9310 9320
+ 1 9321
+ 1 9322
+ 1 9323
+ 51 9324
+ 51 9325
* 193 193
* 193 9327
s 9328
* 6 6
* 6 9330
s 9331
= 1 9332
= 9332 1
+ 9325 51
+ 485 486
+ 485 9336
+ 485 9337
+ 5 9338
+ 5 9339
+ 5 9340
+ 51 9341
+ 9342 51
= 9343 1
+ 9324 51
+ 51 9345
+ 9341 51
+ 51 9347
= 9348 216
= 9347 1
+ 51 9323
+ 1 9351
spec 1924 9323 1926
+ 9323 51
+ 1 9354
+ 9340 51
+ 5 9356
= 9357 8
= 9356 1
+ 51 9322
+ 1 9360
spec 1924 9322 1926
+ 9322 51
+ 1 9363
+ 9339 51
+ 5 9365
= 9366 8
= 9365 1
+ 51 9321
+ 1 9369
spec 1924 9321 1926
+ 9321 51
+ 1 9372
+ 9338 51
+ 5 9374
= 9375 8
= 9374 1
+ 51 9320
+ 9310 9378
+ 485 216
+ 485 1
+ 51 9381
= 9380 9382
+ 7959 8
+ 7959 1
+ 5 9385
= 9384 9386
all 9387
spec 34 9310 1246
spec 9388 51 9389
spec 9383 9320 9390
+ 9320 51
+ 9310 9392
+ 9337 51
+ 485 9394
= 9395 9381
= 9394 1
+ 51 9319
+ 9310 9398
spec 9383 9319 9390
+ 9319 51
+ 9310 9401
+ 9336 51
+ 485 9403
= 9404 9381
= 9403 1
+ 51 9311
+ 9310 9407
spec 9383 9311 9390
+ 9311 51
+ 9310 9410
+ 486 51
+ 485 9412
= 9413 9381
+ 486 1
+ 1 486
= 9415 9416
spec 15 9311 1246
spec 9417 51 9418
refl 9411
law 9420
subst 9414 9410 9407 9419 9421
+ 9336 1
+ 485 9415
= 9423 9424
+ 7959 5
+ 9426 1
= 9427 9384
all 9428
spec 23 9310 1246
spec 9429 9311 9430
spec 9425 51 9431
subst 9406 9411 9408 9422 9432
subst 9406 9408 9398 9409 9433
refl 9402
law 9435
subst 9405 9401 9398 9434 9436
+ 9337 1
+ 485 9423
= 9438 9439
spec 9429 9319 9430
spec 9440 51 9441
subst 9397 9402 9399 9437 9442
subst 9397 9399 9378 9400 9443
refl 9393
law 9445
subst 9396 9392 9378 9444 9446
+ 9338 1
+ 485 9438
= 9448 9449
spec 9429 9320 9430
spec 9450 51 9451
subst 9377 9393 9379 9447 9452
subst 9377 9379 9369 9391 9453
refl 9373
law 9455
subst 9376 9372 9369 9454 9456
+ 9339 1
+ 5 9448
= 9458 9459
spec 22 9321 1940
spec 9460 51 9461
subst 9368 9373 9370 9457 9462
subst 9368 9370 9360 9371 9463
refl 9364
law 9465
subst 9367 9363 9360 9464 9466
+ 9340 1
+ 5 9458
= 9468 9469
spec 22 9322 1940
spec 9470 51 9471
subst 9359 9364 9361 9467 9472
subst 9359 9361 9351 9362 9473
refl 9355
law 9475
subst 9358 9354 9351 9474 9476
+ 9341 1
+ 5 9468
= 9478 9479
spec 22 9323 1940
spec 9480 51 9481
subst 9350 9355 9352 9477 9482
subst 9350 9352 9325 9353 9483
refl 9346
law 9485
subst 9349 9345 9325 9484 9486
+ 9342 1
+ 51 9478
= 9488 9489
spec 8009 9324 8010
spec 9490 51 9491
subst 9344 9346 9326 9487 9492
s 9325
= 1 9343
+ 9325 0
s 9496
+ 9342 0
s 9498
= 9499 193
add0 9325
law 9501
refl 9497
law 9503
subst 9500 9496 9325 9502 9504
addS 9325 0
law 9506
subst 9344 9497 9494 9505 9507
refl 9335
law 9509
subst 9495 9335 9494 9508 9510
= 9332 193
= 9331 1
+ 1 9310
+ 1 9514
+ 51 9515
* 216 9516
+ 5 485
+ 5 9518
+ 51 9519
* 1861 9520
= 9521 1
+ 1 9320
+ 9516 9523
+ 5 9337
+ 9520 9525
= 9526 1
+ 9515 9523
+ 51 9528
+ 9519 9525
+ 51 9530
= 9531 216
= 9530 1
+ 9514 9523
+ 1 9534
+ 9518 9525
+ 5 9536
= 9537 8
= 9536 1
+ 9310 9523
+ 1 9540
+ 485 9525
+ 5 9542
= 9543 8
+ 485 8
+ 5 9381
= 9545 9546
spec 9388 1 9389
spec 9547 9320 9548
refl 9541
law 9550
subst 9544 9540 9322 9549 9551
+ 9518 1
= 9553 9546
spec 22 9310 1940
spec 9554 9523 9555
subst 9539 9541 9323 9552 9556
refl 9535
law 9558
subst 9538 9534 9323 9557 9559
+ 9519 1
+ 5 9553
= 9561 9562
spec 22 9514 1940
spec 9563 9523 9564
subst 9533 9535 9324 9560 9565
refl 9529
law 9567
subst 9532 9528 9324 9566 9568
+ 9520 1
+ 51 9561
= 9570 9571
spec 8009 9515 8010
spec 9572 9523 9573
subst 9527 9529 9325 9569 9574
* 51 9516
* 1 9516
+ 9576 9577
* 51 9520
* 5 9520
+ 9579 9580
= 9581 1
+ 9516 9577
+ 9520 9580
= 9584 9570
= 9580 1
* 1 9515
+ 52 9587
* 5 9519
+ 3470 9589
= 9590 1
+ 1 9587
+ 5 9589
= 9593 8
= 9589 1
* 1 9514
+ 9310 9596
* 5 9518
+ 485 9598
= 9599 9381
* 5 8
+ 485 59
= 9601 9602
spec 73 1 6074
spec 9603 9310 9604
refl 9597
law 9606
subst 9600 9596 9319 9605 9607
spec 9603 9514 9604
subst 9595 9597 9320 9608 9609
refl 9592
law 9611
subst 9594 9587 9320 9610 9612
+ 1 9589
= 9590 9614
refl 9588
law 9616
subst 9615 52 1 6082 9617
subst 9591 9592 9523 9613 9618
spec 6089 9515 6090
subst 9586 9588 9523 9619 9620
refl 9583
law 9622
subst 9585 9577 9523 9621 9623
+ 1 9580
= 9581 9625
= 9579 1
* 51 9515
+ 3469 9628
* 51 9519
+ 3469 9630
= 9631 1
+ 51 9628
+ 51 9630
= 9634 216
= 9630 1
* 51 9514
+ 55 9637
* 51 9518
+ 1092 9639
= 9640 1
+ 1 9637
+ 5 9639
= 9643 8
= 9639 1
* 51 9310
+ 55 9646
* 51 485
+ 1092 9648
= 9649 1
+ 1 9646
+ 5 9648
= 9652 8
spec 56 9310 1246
refl 9651
law 9655
subst 9653 9646 9310 9654 9656
+ 1 9648
= 9649 9658
refl 9647
law 9660
subst 9659 55 1 6568 9661
subst 9650 9651 9514 9657 9662
spec 7455 1 7456
spec 7454 9310 9664
subst 9645 9647 9514 9663 9665
refl 9642
law 9667
subst 9644 9637 9514 9666 9668
+ 1 9639
= 9640 9670
refl 9638
law 9672
subst 9671 55 1 6568 9673
subst 9641 9642 9515 9669 9674
spec 7454 9514 9664
subst 9636 9638 9515 9675 9676
refl 9633
law 9678
subst 9635 9628 9515 9677 9679
+ 1 9630
= 9631 9681
refl 9629
law 9683
subst 9682 3469 51 3484 9684
subst 9632 9633 9516 9680 9685
spec 8154 9515 8155
subst 9627 9629 9516 9686 9687
refl 9578
law 9689
subst 9626 9576 9516 9688 9690
subst 9582 9583 9524 9624 9691
spec 3495 1 3496
spec 3494 9516 9693
subst 9522 9578 9524 9692 9694
subst 9522 9524 9325 9575 9695
* 216 9327
* 1861 9330
= 9698 3492
= 9330 1
* 216 216
* 1861 1861
= 9702 1
+ 216 9514
spec 8008 9514 8576
* 1 216
+ 8152 9706
* 51 1861
* 5 1861
+ 9708 9709
= 9710 1
+ 216 9706
+ 1861 9709
= 9713 8007
= 9709 1
+ 52 9310
+ 3470 485
+ 1 485
= 9717 9718
refl 9716
law 9720
subst 9719 52 1 6082 9721
spec 6089 1 6090
subst 9715 9716 9514 9722 9723
refl 9712
law 9725
subst 9714 9706 9514 9724 9726
+ 1 9709
= 9710 9728
= 9708 1
+ 3469 1092
= 9731 1
+ 51 55
+ 51 1092
= 9734 216
refl 9733
law 9736
subst 9735 55 1 6568 9737
+ 1 1092
= 9731 9739
refl 8153
law 9741
subst 9740 3469 51 3484 9742
subst 9732 9733 216 9738 9743
spec 8154 1 8155
subst 9730 8153 216 9744 9745
refl 9707
law 9747
subst 9729 8152 216 9746 9748
subst 9711 9712 9704 9727 9749
spec 3494 216 9693
subst 9703 9707 9704 9750 9751
subst 9703 9704 9516 9705 9752
* 216 193
* 1861 6
= 9755 3492
refl 9754
law 9757
subst 9756 193 216 1910 9758
* 1 6
= 9330 9760
refl 9327
law 9762
subst 9761 193 216 1910 9763
subst 9700 9754 9701 9759 9764
subst 9700 9701 9516 9753 9765
refl 9697
law 9767
subst 9699 9327 9516 9766 9768
* 1 9330
= 9331 9770
refl 9328
law 9772
subst 9771 193 216 1910 9773
subst 9513 9697 9517 9769 9774
subst 9513 9517 9325 9696 9775
refl 9329
law 9777
subst 9512 9328 9325 9776 9778
subst 9334 9494 9335 9511 9779
subst 9334 9335 9326 9493 9780
subst 9333 9329 9326 9781 9778
+ 51 216
+ 51 9514
* 9783 9784
+ 51 1861
+ 51 9518
* 9786 9787
= 9788 1
+ 1 9523
+ 51 9790
+ 9784 9791
+ 5 9525
+ 51 9793
+ 9787 9794
= 9795 1
+ 9514 9791
+ 51 9797
+ 9518 9794
+ 51 9799
= 9800 216
= 9799 1
+ 9310 9791
+ 1 9803
+ 485 9794
+ 5 9805
= 9806 8
= 9805 1
+ 9310 9790
+ 51 9809
+ 485 9793
+ 51 9811
= 9812 216
= 9811 1
spec 9547 9523 9548
subst 9814 9541 9323 9552 9815
refl 9810
law 9817
subst 9813 9809 9323 9816 9818
spec 9383 9790 9390
subst 9808 9810 9351 9819 9820
refl 9804
law 9822
subst 9807 9803 9351 9821 9823
spec 9554 9791 9555
subst 9802 9804 9352 9824 9825
subst 9802 9352 9325 9353 9826
refl 9798
law 9828
subst 9801 9797 9325 9827 9829
+ 9787 1
+ 51 9553
= 9831 9832
spec 8009 9514 8010
spec 9833 9791 9834
subst 9796 9798 9326 9830 9835
* 51 9784
* 216 9784
+ 9837 9838
* 51 9787
* 1861 9787
+ 9840 9841
= 9842 1
+ 9784 9838
+ 9787 9841
= 9845 9831
= 9841 1
+ 1 9319
+ 9784 9848
+ 5 9336
+ 9787 9850
= 9851 1
+ 9514 9848
+ 51 9853
+ 9518 9850
+ 51 9855
= 9856 216
= 9855 1
+ 9310 9848
+ 1 9859
+ 485 9850
+ 5 9861
= 9862 8
spec 9547 9319 9548
refl 9860
law 9865
subst 9863 9859 9523 9864 9866
spec 9554 9848 9555
subst 9858 9860 9790 9867 9868
refl 9854
law 9870
subst 9857 9853 9790 9869 9871
spec 9833 9848 9834
subst 9852 9854 9791 9872 9873
* 1 9784
+ 9837 9875
* 5 9787
+ 9840 9877
= 9878 1
+ 9784 9875
+ 9787 9877
= 9881 9831
= 9877 1
+ 52 9596
+ 3470 9598
= 9885 1
+ 1 9596
+ 5 9598
= 9888 8
refl 9887
law 9890
subst 9889 9596 9319 9605 9891
+ 1 9598
= 9885 9893
refl 9884
law 9895
subst 9894 52 1 6082 9896
subst 9886 9887 9848 9892 9897
spec 6089 9514 6090
subst 9883 9884 9848 9898 9899
refl 9880
law 9901
subst 9882 9875 9848 9900 9902
+ 1 9877
= 9878 9904
= 9840 1
+ 3469 9637
+ 3469 9639
= 9908 1
+ 51 9637
+ 51 9639
= 9911 216
refl 9910
law 9913
subst 9912 9637 9514 9666 9914
= 9908 9670
refl 9907
law 9917
subst 9916 3469 51 3484 9918
subst 9909 9910 9784 9915 9919
spec 8154 9514 8155
subst 9906 9907 9784 9920 9921
refl 9876
law 9923
subst 9905 9837 9784 9922 9924
subst 9879 9880 9849 9903 9925
spec 3494 9784 9693
subst 9847 9876 9849 9926 9927
subst 9847 9849 9791 9874 9928
refl 9844
law 9930
subst 9846 9838 9791 9929 9931
+ 1 9841
= 9842 9933
refl 9839
law 9935
subst 9934 9837 9784 9922 9936
subst 9843 9844 9792 9932 9937
* 9786 1
+ 55 3492
= 9939 9940
spec 3495 216 3496
spec 9941 9784 9942
subst 9789 9839 9792 9938 9943
subst 9789 9792 9326 9836 9944
* 193 1
s 9946
* 9783 9947
* 9786 9316
= 9949 9939
= 9316 1
+ 9514 51
+ 9518 51
= 9953 1
+ 51 9310
+ 1 9955
spec 1924 9310 1926
+ 9310 51
+ 1 9958
+ 485 51
+ 5 9960
= 9961 8
= 9381 9718
spec 15 9310 1246
spec 9963 51 9964
refl 9959
law 9966
subst 9962 9958 9955 9965 9967
spec 9554 51 9555
subst 9954 9959 9956 9968 9969
subst 9954 9956 9784 9957 9970
s 9514
= 1 9953
+ 9514 0
s 9974
+ 9518 0
s 9976
= 9977 193
add0 9514
law 9979
refl 9975
law 9981
subst 9978 9974 9514 9980 9982
addS 9514 0
law 9984
subst 9954 9975 9972 9983 9985
refl 9952
law 9987
subst 9973 9952 9972 9986 9988
= 9316 193
= 9315 1
* 216 1
* 1861 5
= 9993 1
+ 55 9310
+ 1092 485
= 9996 9718
refl 9995
law 9998
subst 9997 55 1 6568 9999
spec 3494 1 9693
subst 9994 9995 9514 10000 10001
= 9315 64
refl 9946
law 10004
subst 10003 193 216 1910 10005
subst 9991 9992 9514 10002 10006
refl 9947
law 10008
subst 9990 9946 9514 10007 10009
subst 9951 9972 9952 9989 10010
subst 9951 9952 9784 9971 10011
refl 9948
law 10013
subst 9950 9947 9784 10012 10014
* 1 9316
= 9317 10016
s 193
= 1116 1
+ 216 51
+ 1861 51
= 10021 1
+ 51 1888
+ 51 1891
= 10024 216
refl 10023
law 10026
subst 10025 1888 216 1890 10027
spec 8008 51 8576
subst 10022 10023 9783 10028 10029
s 216
= 1 10021
+ 216 0
s 10033
s 3461
= 10035 193
add0 216
law 10037
refl 10034
law 10039
subst 10036 10033 216 10038 10040
addS 216 0
law 10042
subst 10022 10034 10031 10041 10043
refl 10020
law 10045
subst 10032 10020 10031 10044 10046
= 1116 193
refl 10018
law 10049
subst 10048 193 216 1910 10050
subst 10019 10031 10020 10047 10051
subst 10019 10020 9783 10030 10052
* 10018 9947
refl 10054
law 10055
subst 10017 10018 9783 10053 10056
subst 9318 9948 9785 10015 10057
subst 9318 9785 9326 9945 10058
subst 9318 9326 9329 9782 10059
subst 9313 193 5 9314 10060
mp 9306 9307 10061
intro 10062
mp 9303 1246 10063
intro 10064
gen 10065
mp 196 9297 10066
intro 10067
dne 10068
intro 10069
gen 10070
mp 493 9295 10071
intro 10072
imp 464 89
all 10074
= 4975 17
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 724 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
* 193 5
spec 448 10086 1246
spec 10085 17 10087
imp 732 89
all 10089
imp 10090 89
spec 10089 1 1246
imp 4982 732
* 522 1
+ 10094 5
= 10095 645
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 3880 10100
imp 10101 89
imp 10102 4279
all 10103
= 457 652
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 455 10109
imp 10110 89
= 652 466
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 455 10116
imp 10117 89
imp 10111 10118
all 10119
all 10120
spec 477 112 1246
spec 10121 17 10122
spec 10104 5 10123
spec 10093 1 10124
mp 464 10125 1246
mp 473 10092 10126
intro 10127
mp 10091 1246 10128
intro 10129
gen 10130
mp 10075 10088 10131
intro 10132
dne 10133
gen 10134
gen 10135
gen 10136
mp 484 10073 10137
intro 10138
mp 463 1246 5121
intro 10140
dne 10141
mp 455 1246 10142
mp 461 1246 1246
intro 10144
intro 10145
mp 463 1246 10146
intro 10147
dne 10148
spec 601 1 1246
= 232 1
= 1 5134
subst 10152 457 127 1246 5142
subst 10151 457 466 5143 10153
mp 467 10150 10154
intro 10155
mp 603 1246 10156
intro 10157
gen 10158
mp 460 10149 10159
intro 10160
dne 10161
mp 470 10143 10162
intro 10163
intro 10164
gen 10165
gen 10166
gen 10167
gen 10168
mp 478 10139 10169
intro 10170
imp 837 89
all 10172
imp 10173 89
imp 447 10174
all 10175
= 872 0
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 870 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
ind 447
+ 58 0
= 10188 0
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 378 10193
imp 10194 89
spec 10184 0 1246
mp 378 1246 8537
* 193 0
+ 10198 0
= 10199 0
spec 10190 0 1246
* 6 0
+ 10202 0
= 10203 1
mul0 193
law 10205
add0 10198
law 10207
subst 10204 10198 0 10206 10208
mp 10200 10201 10209
intro 10210
mp 10192 10197 10211
intro 10212
mp 10195 10196 10213
intro 10214
mp 10186 10187 10215
imp 1414 89
all 10217
imp 10218 89
mp 441 1246 1246
intro 10220
intro 10221
mp 443 1246 10222
intro 10223
dne 10224
imp 2366 89
all 10226
imp 10227 89
= 6 253
imp 10229 89
= 3525 230
imp 10231 89
all 10232
imp 10233 89
+ 241 168
= 10235 253
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
imp 10234 10240
imp 10241 89
spec 10226 6 1246
imp 3441 89
= 897 5
imp 10245 89
all 10246
imp 10247 89
imp 10244 10248
imp 1391 10249
spec 210 6 1246
spec 10250 253 10251
mp 952 10252 1246
mp 10230 10253 1246
mp 10234 1246 10254
+ 436 6
= 10256 168
spec 10237 1 1246
+ 238 168
= 10259 1
s 437
s 5164
= 10262 193
refl 10261
law 10264
subst 10263 437 17 1246 10265
addS 436 5
law 10267
subst 10260 10261 168 10266 10268
mp 10257 10258 10269
intro 10270
mp 10239 10255 10271
intro 10272
mp 10242 10243 10273
intro 10274
mp 10228 1246 10275
intro 10276
+ 241 0
= 10278 253
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 958 10283
imp 10284 89
spec 10226 0 1246
spec 378 112 1246
mp 958 1246 10287
* 253 193
+ 10289 0
= 10290 168
spec 10280 193 1246
* 230 6
+ 10293 0
= 10294 1
+ 436 253
+ 238 230
= 10297 1
+ 64 1
+ 64 168
= 10299 10300
subst 941 6 253 1246 3429
refl 253
law 10303
subst 1079 253 6 10302 10304
+ 58 6
refl 10306
law 10307
subst 10301 6 253 10305 10308
subst 10298 10256 168 10269 10309
mulS 253 1
law 10311
add0 10289
law 10313
subst 10295 10289 10296 10312 10314
subst 10295 10296 168 10310 10315
mp 10291 10292 10316
intro 10317
mp 10282 10288 10318
intro 10319
mp 10285 10286 10320
intro 10321
mp 10228 1246 10322
intro 10323
mp 10230 10277 10324
intro 10325
dne 10326
mp 10228 1246 10327
intro 10328
gen 10329
mp 440 10225 10330
intro 10331
dne 10332
intro 10333
mp 443 1246 5319
intro 10335
dne 10336
mp 435 10334 10337
mp 10219 1246 10338
intro 10339
gen 10340
mp 446 1246 10341
intro 10342
dne 10343
intro 10344
gen 10345
mp 10176 10216 10346
gen 10347
mp 449 10171 10348
intro 10349
= 8 253
imp 10351 89
all 10352
imp 10353 89
imp 10354 417
imp 220 10355
all 10356
imp 10357 421
imp 10358 89
imp 10359 89
imp 220 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 429 10365
all 10366
= 8 0
imp 10368 89
all 10369
imp 10370 89
imp 10371 417
imp 220 10372
all 10373
imp 10374 200
imp 10375 89
imp 10376 89
imp 220 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
ind 429
= 59 168
imp 10384 89
all 10385
imp 10386 89
imp 10371 10387
imp 220 10388
all 10389
imp 102 89
imp 10390 10391
imp 10392 89
imp 10393 89
imp 378 10394
imp 10395 89
spec 10380 193 1246
= 216 0
imp 10398 89
all 10399
imp 10400 89
spec 181 0 1246
imp 108 220
imp 341 10403
all 10404
spec 125 51 1246
spec 10405 1 10406
spec 10404 0 10407
mp 220 10408 1246
mp 10371 10409 1246
mp 10401 10402 10410
intro 10411
dne 10412
intro 10413
intro 10414
gen 10415
mp 10390 1246 10416
mp 102 10417 2013
intro 10418
mp 10393 10197 10419
intro 10420
mp 10396 10397 10421
intro 10422
mp 10382 10383 10423
= 8 230
imp 10425 89
all 10426
imp 10427 89
imp 10428 417
imp 220 10429
all 10430
imp 743 89
imp 10431 10432
imp 10433 89
imp 10434 89
imp 220 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
* 5 168
= 216 10441
imp 10442 89
all 10443
imp 10444 89
* 17 253
= 59 10446
imp 10447 89
all 10448
imp 10449 89
imp 10354 10450
imp 220 10451
all 10452
= 113 10441
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 10453 10458
imp 10459 89
imp 10460 89
imp 10445 10461
imp 10462 89
spec 10438 9760 1246
spec 386 1 1246
spec 385 6 10465
mp 220 10466 1246
spec 378 5 1246
mp 866 10467 10468
mp 10445 1246 10469
imp 941 89
= 70 112
imp 10472 89
all 10473
imp 10474 89
= 70 148
imp 10476 89
all 10477
imp 10478 89
imp 10475 10479
spec 398 1 1246
spec 397 5 10481
spec 10480 168 10482
imp 509 557
imp 220 10484
spec 10485 1 1246
mp 220 10486 1246
spec 400 17 7837
spec 209 168 7835
mp 10354 10489 1246
mp 10471 10490 1246
mp 435 10488 10491
mp 413 10487 10492
mp 417 10483 10493
mp 10450 1246 10494
intro 10495
= 64 10441
spec 10448 5 1246
= 7962 10446
subst 843 1 168 1246 1297
* 1 253
= 436 10501
spec 66 168 1246
spec 10502 5 10503
subst 10499 168 1 10500 10504
mp 10497 10498 10505
intro 10506
mp 10450 1246 10507
intro 10508
mp 10471 10496 10509
intro 10510
dne 10511
intro 10512
intro 10513
gen 10514
mp 10453 1246 10515
= 8 10441
imp 10517 89
all 10518
imp 10519 89
spec 2748 1 2749
spec 5493 9760 10521
mp 121 10522 1246
spec 408 1 1246
spec 407 6 10524
mp 866 10525 10468
mp 10520 10523 10526
mp 10457 10516 10527
intro 10528
mp 10460 10470 10529
intro 10530
mp 10463 10464 10531
intro 10532
intro 10533
mp 121 1246 1246
intro 10535
intro 10536
mp 422 1246 10537
intro 10538
dne 10539
mp 121 10534 10540
intro 10541
mp 420 1246 1246
intro 10543
intro 10544
mp 422 1246 10545
intro 10546
dne 10547
mp 420 10542 10548
intro 10549
mp 423 1246 1246
intro 10551
intro 10552
mp 425 1246 10553
intro 10554
dne 10555
mp 423 10550 10556
intro 10557
mp 425 1246 4216
intro 10559
dne 10560
mp 220 10558 10561
intro 10562
mp 426 10563 1246
mp 10440 1246 10564
intro 10565
gen 10566
mp 428 1246 10567
intro 10568
dne 10569
intro 10570
gen 10571
mp 10367 10424 10572
gen 10573
mp 431 10350 10574
intro 10575
+ 3472 1
= 10577 69
imp 10578 89
all 10579
imp 10580 89
= 25 3472
imp 10582 89
all 10583
imp 10584 89
= 113 6843
imp 10586 89
all 10587
imp 10588 89
+ 6843 1
= 10590 5
imp 10591 89
all 10592
imp 10593 89
imp 10594 121
imp 10589 10595
spec 5494 3470 5495
spec 10596 59 10597
= 5 3470
imp 276 121
spec 110 5 1246
spec 10600 3470 10601
= 1 3472
refl 3470
law 10604
subst 10603 3470 5 3478 10605
mp 10599 10602 10606
mp 10585 10598 10607
= 10590 148
imp 10609 89
all 10610
imp 10611 89
imp 220 10612
imp 1490 10613
= 147 269
imp 10615 89
all 10616
imp 10617 89
imp 108 10618
imp 2801 10619
all 10620
= 1852 112
imp 10622 89
all 10623
imp 10624 89
* 232 17
+ 10626 1
= 10627 148
imp 10628 89
all 10629
imp 10630 89
imp 108 10631
imp 10625 10632
all 10633
all 10634
spec 157 5 1246
spec 10635 5 10636
spec 10621 51 10637
spec 10614 1 10638
mp 4247 10639 4249
mp 220 10640 1246
mp 10581 10608 10641
intro 10642
gen 10643
gen 10644
mp 409 10576 10645
intro 10646
+ 2316 1
= 10648 1891
imp 10649 89
all 10650
imp 10651 89
= 2258 18
imp 10653 89
all 10654
imp 10655 89
imp 10656 5491
all 10657
spec 166 5 1246
spec 10658 1 10659
spec 164 51 10660
= 169 1891
imp 10662 89
all 10663
imp 10664 89
= 10648 168
imp 10666 89
all 10667
imp 10668 89
+ 2321 1
= 10670 253
imp 10671 89
all 10672
imp 10673 89
= 10670 5
imp 10675 89
all 10676
imp 10677 89
imp 1391 10678
imp 10674 10679
+ 6187 1
= 10681 17
imp 10682 89
all 10683
imp 10684 89
= 10681 5
imp 10686 89
all 10687
imp 10688 89
imp 108 10689
imp 10685 10690
all 10691
spec 125 1891 1246
spec 10692 6 10693
spec 10680 1888 10694
= 1891 6
imp 3446 10678
spec 110 1891 1246
spec 10697 6 10698
subst 3446 1861 6 3460 3444
mp 10696 10699 10700
mp 10669 10695 10701
= 7 1891
imp 10703 89
all 10704
imp 10705 89
= 254 168
imp 10707 89
all 10708
imp 10709 89
imp 186 1391
imp 10710 10711
spec 2705 193 2706
spec 10712 1888 10713
mp 173 10714 1246
= 193 1888
imp 1887 186
spec 110 193 1246
spec 10717 1888 10718
subst 1892 1888 216 1890 1908
subst 1887 216 1888 10720 1910
mp 10716 10719 10721
mp 10706 10715 10722
mp 10665 10702 10723
mp 10652 10661 10724
intro 10725
gen 10726
gen 10727
mp 402 10647 10728
intro 10729
= 909 494
imp 10731 89
all 10732
imp 10733 89
* 112 64
= 10735 69
spec 10732 64 1246
* 127 6660
= 10738 1
* 299 5
* 269 17
= 10741 7962
refl 10740
law 10743
subst 10742 299 17 1246 10744
= 1 10741
spec 7359 1 7360
spec 6888 5 10747
subst 10746 10740 10735 10748 10744
subst 10739 10740 69 10745 10749
mp 10736 10737 10750
intro 10751
mp 10734 1246 10752
intro 10753
gen 10754
mp 390 1246 10755
intro 10756
dne 10757
intro 10758
gen 10759
gen 10760
gen 10761
mp 399 10730 10762
intro 10763
+ 3469 1
= 10765 69
imp 10766 89
all 10767
imp 10768 89
= 216 3469
imp 10770 89
all 10771
imp 10772 89
= 10765 5
imp 10774 89
all 10775
imp 10776 89
imp 10777 220
imp 10773 10778
spec 10405 3469 10406
spec 10779 59 10780
= 51 3469
= 51 1
imp 10783 220
spec 110 51 1246
spec 10784 3469 10785
= 1 3469
refl 3469
law 10788
subst 10787 3469 51 3484 10789
mp 10782 10786 10790
mp 10773 10781 10791
= 10765 148
imp 10793 89
all 10794
imp 10795 89
imp 220 10796
imp 294 10797
= 5549 269
imp 10799 89
all 10800
imp 10801 89
imp 108 10802
imp 505 10803
all 10804
spec 5564 5 5565
spec 10805 51 10806
spec 10798 1 10807
mp 341 10808 1246
mp 220 10809 1246
mp 10769 10792 10810
intro 10811
intro 10812
gen 10813
gen 10814
mp 387 10764 10815
intro 10816
spec 3318 1 3319
mp 97 10818 2178
gen 10819
mp 379 10817 10820
intro 10821
+ 253 5
+ 10823 1
= 10824 18
imp 10825 89
all 10826
imp 10827 89
+ 230 5
+ 10829 1
= 10830 135
imp 10831 89
all 10832
imp 10833 89
imp 10834 1036
+ 8704 1
= 10836 18
imp 10837 89
all 10838
imp 10839 89
imp 10840 1457
all 10841
spec 166 168 1246
spec 10842 5 10843
spec 10835 1 10844
= 10824 361
imp 10846 89
all 10847
imp 10848 89
+ 230 17
+ 10850 1
s 133
= 10851 10852
imp 10853 89
all 10854
imp 10855 89
+ 10852 1
= 10857 5
imp 10858 89
all 10859
imp 10860 89
= 10851 5
imp 10862 89
all 10863
imp 10864 89
imp 10861 10865
imp 10856 10866
+ 233 112
+ 10868 1
= 10869 17
imp 10870 89
all 10871
imp 10872 89
= 10869 5
imp 10874 89
all 10875
imp 10876 89
imp 108 10877
imp 10873 10878
all 10879
s 25
spec 125 169 1246
spec 10880 10881 10882
spec 10867 8 10883
= 169 10881
= 10823 1
imp 10886 10865
spec 110 169 1246
spec 10887 10881 10888
s 113
= 254 10890
spec 11 17 1246
spec 10891 1 10892
mp 10885 10889 10893
mp 10849 10884 10894
mp 366 10895 1246
mp 10828 10845 10896
intro 10897
gen 10898
gen 10899
gen 10900
mp 374 10822 10901
intro 10902
spec 228 1 1246
spec 227 5 10904
mp 1006 10905 1246
mp 186 1246 10906
intro 10907
dne 10908
intro 10909
gen 10910
gen 10911
mp 360 10903 10912
intro 10913
= 0 0
imp 336 10915
+ 70 0
= 10917 0
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 341 10922
imp 10923 89
imp 341 10924
imp 10925 89
imp 10916 10926
imp 10927 89
imp 288 336
= 300 0
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 298 10934
imp 10935 89
imp 294 10936
imp 10937 89
imp 10929 10938
imp 10939 89
imp 2969 104
imp 10940 10941
imp 902 336
= 910 0
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 908 10948
imp 10949 89
imp 505 10950
imp 10951 89
imp 10943 10952
imp 10953 89
imp 902 191
= 928 0
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 927 10960
imp 10961 89
imp 505 10962
imp 10963 89
imp 10955 10964
imp 10965 89
imp 10966 104
imp 10954 10967
all 10968
all 10942
all 10970
spec 334 0 1246
spec 10971 5 10972
spec 10969 1 10973
spec 10942 0 10974
mp 353 10975 1246
refl 0
law 10977
intro 10978
mp 10916 1246 10979
mp 341 1246 1246
* 5 0
+ 10982 0
= 10983 0
spec 10919 0 1246
* 17 0
+ 10986 0
= 10987 1
+ 0 0
add0 0
law 10990
= 10987 1894
mul0 5
law 10993
refl 10983
law 10995
subst 10992 10982 0 10994 10996
subst 10988 10989 0 10991 10997
mp 10984 10985 10998
intro 10999
mp 10921 10981 11000
intro 11001
intro 11002
mp 10925 10980 11003
intro 11004
mp 10928 10976 11005
intro 11006
gen 11007
gen 11008
mp 356 10914 11009
intro 11010
imp 288 89
imp 987 302
imp 11013 89
= 910 232
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
imp 908 11019
imp 11020 89
imp 258 11016
imp 11022 89
imp 2507 89
imp 104 11024
+ 269 112
= 11026 232
imp 11027 89
imp 2383 11028
imp 11029 89
+ 10626 127
= 11031 645
imp 11032 89
imp 1078 11033
imp 11034 89
+ 6511 1
= 11036 645
imp 11037 89
imp 1115 11038
imp 11039 89
imp 4794 89
imp 37 11041
imp 11042 89
imp 11040 11043
imp 11035 11044
= 1042 652
imp 11046 89
all 11047
imp 11048 89
* 645 112
+ 11050 232
= 11051 652
imp 11052 89
imp 11049 11053
imp 11054 89
+ 6484 1
= 11056 652
imp 11057 89
imp 1518 11058
imp 11059 89
imp 10151 89
imp 275 11061
imp 11062 89
imp 11060 11063
imp 11055 11064
all 11065
* 652 127
+ 11067 17
= 11068 797
imp 11069 89
imp 4087 11070
imp 11071 89
* 652 5
+ 11073 1
= 11074 797
imp 11075 89
imp 1588 11076
imp 11077 89
= 127 5
imp 11079 277
imp 11080 89
imp 11078 11081
imp 11072 11082
all 11083
all 11084
= 254 1579
imp 11086 89
all 11087
imp 11088 89
* 797 112
+ 11090 17
= 11091 1579
imp 11092 89
imp 11089 11093
imp 11094 89
+ 9141 1
= 11096 1579
imp 11097 89
imp 1648 11098
imp 11099 89
imp 11100 279
imp 11095 11101
all 11102
all 11103
all 11104
= 260 1639
imp 11106 89
imp 258 11107
imp 11108 89
= 270 1639
imp 11110 89
imp 268 11111
imp 11112 89
imp 11113 279
imp 11109 11114
all 11115
all 11116
all 11117
all 11118
spec 286 232 1246
spec 11119 127 11120
spec 11105 5 11121
spec 11085 112 11122
spec 11066 1 11123
spec 11045 17 11124
mp 11030 11125 1246
mp 11023 11126 1246
mp 2507 1246 1246
intro 11128
intro 11129
mp 11025 11127 11130
intro 11131
dne 11132
intro 11133
mp 258 1246 1246
mp 11015 11135 1246
intro 11136
mp 11023 11134 11137
mp 2507 1246 11138
intro 11139
gen 11140
mp 11017 1246 11141
intro 11142
dne 11143
intro 11144
mp 11018 1246 1246
intro 11146
intro 11147
mp 11020 1246 11148
intro 11149
dne 11150
mp 11018 11145 11151
intro 11152
mp 908 1246 1246
intro 11154
intro 11155
mp 11020 1246 11156
intro 11157
dne 11158
mp 908 11153 11159
intro 11160
= 5 127
imp 902 11162
imp 505 11021
imp 11164 89
imp 11163 11165
mp 11164 1246 1246
intro 11167
intro 11168
mp 11166 1246 11169
intro 11170
dne 11171
= 0 112
imp 11173 89
= 2 127
imp 11175 89
all 11176
imp 11177 89
imp 1290 220
imp 97 11179
spec 210 0 1246
spec 11180 112 11181
spec 97 112 1246
mp 11178 11182 11183
subst 191 0 112 1246 10978
mp 902 1246 11185
intro 11186
mp 11174 11184 11187
mp 505 11172 11188
mp 11021 11161 11189
intro 11190
mp 987 1246 1246
mp 301 11192 1246
intro 11193
mp 11014 11191 11194
mp 37 1246 11195
intro 11196
gen 11197
mp 303 1246 11198
intro 11199
dne 11200
intro 11201
mp 304 1246 1246
intro 11203
intro 11204
mp 306 1246 11205
intro 11206
dne 11207
mp 304 11202 11208
intro 11209
mp 298 1246 1246
intro 11211
intro 11212
mp 306 1246 11213
intro 11214
dne 11215
mp 298 11210 11216
intro 11217
mp 308 1246 1246
intro 11219
intro 11220
mp 310 1246 11221
intro 11222
dne 11223
imp 1288 89
spec 11180 17 11181
mp 1786 11226 3321
subst 191 0 17 1246 10978
mp 288 1246 11228
intro 11229
mp 11225 11227 11230
mp 294 11224 11231
mp 307 11218 11232
mp 104 1246 11233
intro 11234
mp 313 1246 1246
intro 11236
intro 11237
mp 328 1246 11238
intro 11239
dne 11240
mp 288 11241 1246
subst 843 1 112 11242 1297
mp 290 1246 1246
intro 11244
intro 11245
mp 310 1246 11246
intro 11247
dne 11248
mp 288 11249 1246
subst 276 112 1 11243 11250
mp 104 1246 11251
intro 11252
mp 11012 11235 11253
intro 11254
dne 11255
intro 11256
intro 11257
gen 11258
gen 11259
gen 11260
gen 11261
mp 335 11011 11262
intro 11263
= 232 193
imp 11265 89
all 11266
spec 221 127 1246
imp 1374 220
imp 958 11269
spec 10405 168 10406
spec 11270 127 11271
mp 830 11272 3322
intro 11135
intro 11274
mp 263 1246 11275
intro 11276
dne 11277
mp 258 11273 11278
mp 3010 11268 11279
= 127 17
imp 275 89
imp 11281 11282
imp 11283 89
= 231 6
imp 11285 89
all 11286
imp 11287 89
* 193 127
+ 11289 112
= 11290 645
imp 11291 89
imp 11288 11292
imp 11293 89
* 193 17
+ 11295 5
= 11296 645
imp 11297 89
imp 173 11298
imp 11299 89
imp 1598 10151
imp 3739 11301
spec 214 127 1246
spec 11302 17 11303
+ 7607 17
= 11305 652
+ 58 127
= 11307 652
imp 11308 509
imp 11306 11309
imp 10710 11310
= 231 253
imp 11312 89
all 11313
imp 11314 89
+ 8788 112
= 11316 797
+ 871 232
= 11318 797
imp 11319 204
imp 11317 11320
imp 11315 11321
all 11322
= 1074 230
imp 11324 89
all 11325
imp 11326 89
+ 1180 127
= 11328 1579
= 695 1579
imp 11330 204
imp 11329 11331
imp 11327 11332
all 11333
all 11334
= 239 1696
= 242 1696
imp 11337 204
imp 11336 11338
imp 237 11339
all 11340
all 11341
all 11342
all 11343
spec 251 645 1246
spec 11344 1 11345
spec 5233 5 11346
spec 11335 112 11347
spec 11323 17 11348
spec 11311 127 11349
mp 173 11350 1246
mp 11297 11351 1246
mp 11291 11352 1246
mp 10625 11304 11353
= 1074 168
imp 11355 89
all 11356
imp 11357 89
+ 5375 127
= 11359 652
+ 58 17
= 11361 652
imp 11362 1598
imp 11360 11363
imp 11358 11364
= 1042 253
imp 11366 89
all 11367
imp 11368 89
+ 8788 232
= 11370 797
+ 871 112
= 11372 797
imp 11373 204
imp 11371 11374
imp 11369 11375
all 11376
= 1562 230
imp 11378 89
all 11379
imp 11380 89
+ 1180 645
= 11382 1579
imp 11383 11331
imp 11381 11384
all 11385
all 11386
spec 5233 112 11346
spec 11387 5 11388
spec 11377 127 11389
spec 11365 17 11390
mp 11288 11391 1246
mp 11291 11392 1246
mp 11297 11393 1246
mp 5485 11354 11394
mp 11281 1246 11395
+ 11289 5
= 11290 11397
= 2595 42
imp 11399 11281
spec 2602 5 2603
spec 11400 11289 11401
= 11359 1
= 652 1
= 11305 11361
subst 2607 127 17 11395 2609
refl 11296
law 11407
subst 11405 17 127 11406 11408
= 1 11305
subst 11410 11296 645 1246 11408
subst 11404 11296 11397 11409 11411
subst 11403 645 11397 11412 1246
mp 11398 11402 11413
mp 275 11396 11414
intro 11415
intro 11416
mp 11297 1246 1246
intro 11418
intro 11419
mp 11299 1246 11420
intro 11421
dne 11422
mp 11297 11417 11423
intro 11424
mp 173 1246 1246
intro 11426
intro 11427
mp 11299 1246 11428
intro 11429
dne 11430
mp 173 11425 11431
intro 11432
+ 7143 17
= 11434 652
imp 11435 89
imp 1391 11436
imp 11437 89
subst 11438 232 193 1246 1246
mp 11300 11433 11439
intro 11440
mp 11291 1246 1246
intro 11442
intro 11443
mp 11293 1246 11444
intro 11445
dne 11446
mp 11291 11441 11447
intro 11448
mp 11288 1246 1246
intro 11450
intro 11451
mp 11293 1246 11452
intro 11453
dne 11454
mp 11288 11449 11455
intro 11456
+ 5854 127
= 11458 652
imp 11459 89
imp 2582 11460
imp 11461 89
subst 11462 232 193 1246 1246
mp 11294 11457 11463
mp 11284 1246 11464
intro 11465
gen 11466
mp 11267 11280 11467
intro 11468
dne 11469
intro 11470
intro 11471
gen 11472
gen 11473
gen 11474
gen 11475
gen 11476
gen 11477
mp 287 11264 11478
intro 11479
s 5168
+ 11481 1
= 11482 5168
imp 11483 89
all 11484
imp 11485 89
spec 181 239 1246
+ 5177 1
= 11488 5168
imp 11489 89
all 11490
imp 11491 89
= 11482 5177
imp 11493 89
all 11494
imp 11495 89
* 1041 112
+ 11497 232
s 11498
+ 11499 1
* 1041 17
+ 11501 127
= 11500 11502
imp 11503 89
all 11504
imp 11505 89
+ 11502 1
= 11507 5
imp 11508 89
all 11509
imp 11510 89
= 11500 5
imp 11512 89
all 11513
imp 11514 89
imp 11511 11515
imp 11506 11516
* 1561 127
+ 11518 645
s 11519
+ 11520 1
= 11521 17
imp 11522 89
all 11523
imp 11524 89
= 11521 5
imp 11526 89
all 11527
imp 11528 89
imp 108 11529
imp 11525 11530
all 11531
s 239
spec 125 11533 1246
spec 11532 242 11534
spec 11517 239 11535
+ 5167 233
+ 11537 1
= 11538 5177
imp 11539 89
all 11540
imp 11541 89
= 11482 11537
imp 11543 89
all 11544
imp 11545 89
+ 11497 1041
= 11500 11547
imp 11548 89
all 11549
imp 11550 89
+ 11547 1
= 11552 5
imp 11553 89
all 11554
imp 11555 89
imp 11556 11515
imp 11551 11557
spec 11532 10297 11534
spec 11558 242 11559
+ 5167 230
+ 11561 1
= 11562 11537
imp 11563 89
all 11564
imp 11565 89
= 11482 11561
imp 11567 89
all 11568
imp 11569 89
+ 11497 233
= 11500 11571
imp 11572 89
all 11573
imp 11574 89
+ 11571 1
= 11576 5
imp 11577 89
all 11578
imp 11579 89
imp 11580 11515
imp 11575 11581
+ 238 253
spec 11532 11583 11534
spec 11582 10297 11584
= 11533 11583
= 11481 1
imp 11587 11515
spec 110 11533 1246
spec 11588 11583 11589
= 1 11561
addS 238 112
law 11592
refl 11583
law 11594
subst 11591 11583 11533 11593 11595
mp 11586 11590 11596
mp 11570 11585 11597
+ 5167 1
= 11599 5167
imp 11600 89
all 11601
imp 11602 89
+ 11497 1
= 11604 11497
imp 11605 89
all 11606
imp 11607 89
+ 11497 5
= 11576 11609
imp 11610 89
all 11611
imp 11612 89
imp 2582 11613
imp 11608 11614
+ 11518 1
= 11616 11518
imp 11617 89
all 11618
imp 11619 89
+ 11518 17
+ 11621 1
+ 11518 5
= 11622 11623
imp 11624 89
all 11625
imp 11626 89
imp 108 11627
imp 11620 11628
all 11629
* 1625 232
+ 11631 1
= 11632 112
imp 11633 89
all 11634
imp 11635 89
+ 11631 17
+ 11637 1
= 11638 135
imp 11639 89
all 11640
imp 11641 89
imp 108 11642
imp 11636 11643
all 11644
all 11645
spec 144 238 1246
spec 11646 238 11647
spec 11630 253 11648
spec 11615 230 11649
spec 92 238 1246
mp 11603 11650 11651
mp 237 11652 1246
mp 11566 11598 11653
mp 11546 11560 11654
+ 3684 1
= 11656 5177
imp 11657 89
all 11658
imp 11659 89
= 11538 3684
imp 11661 89
all 11662
imp 11663 89
= 11552 11501
imp 11665 89
all 11666
imp 11667 89
+ 11501 1
= 11669 5
imp 11670 89
all 11671
imp 11672 89
imp 11673 11556
imp 11668 11674
+ 11518 1561
+ 11676 1
= 11677 17
imp 11678 89
all 11679
imp 11680 89
= 11677 5
imp 11682 89
all 11683
imp 11684 89
imp 108 11685
imp 11681 11686
all 11687
spec 125 10297 1246
spec 11688 241 11689
spec 11675 242 11690
* 233 168
+ 11692 1
= 11693 3684
imp 11694 89
all 11695
imp 11696 89
= 11538 11692
imp 11698 89
all 11699
imp 11700 89
* 1041 253
= 11552 11702
imp 11703 89
all 11704
imp 11705 89
+ 11702 1
= 11707 5
imp 11708 89
all 11709
imp 11710 89
imp 11711 11556
imp 11706 11712
spec 11688 10293 11689
spec 11713 241 11714
= 10297 10293
= 11537 1
imp 11717 11556
spec 110 10297 1246
spec 11718 10293 11719
= 1 11692
mulS 230 5
law 11722
refl 10293
law 11724
subst 11721 10293 10297 11723 11725
mp 11716 11720 11726
mp 11701 11715 11727
= 1042 1041
imp 11729 89
all 11730
imp 11731 89
= 11707 3830
imp 11733 89
all 11734
imp 11735 89
imp 1391 11736
imp 11732 11737
= 1562 1561
imp 11739 89
all 11740
imp 11741 89
* 1561 17
+ 11743 1
= 11744 4027
imp 11745 89
all 11746
imp 11747 89
imp 108 11748
imp 11742 11749
all 11750
= 1626 112
imp 11752 89
all 11753
imp 11754 89
* 1625 17
+ 11756 1
= 11757 148
imp 11758 89
all 11759
imp 11760 89
imp 108 11761
imp 11755 11762
all 11763
all 11764
spec 157 230 1246
spec 11765 230 11766
spec 11751 6 11767
spec 11738 1 11768
spec 92 230 1246
mp 2535 11769 11770
mp 186 11771 1246
mp 11697 11728 11772
mp 11664 11691 11773
= 242 242
spec 11658 17 1246
mp 11775 11776 5291
intro 11777
mp 11660 11774 11778
mp 11542 11655 11779
mp 11496 11536 11780
= 242 239
= 5177 1
imp 11783 11511
spec 110 242 1246
spec 11784 239 11785
= 1 5168
refl 239
law 11788
subst 11787 239 232 1246 11789
subst 11783 232 239 11790 1246
mp 11782 11786 11791
mp 11492 11781 11792
mp 11486 11487 11793
intro 11794
mp 186 11795 10906
intro 11796
dne 11797
intro 11798
intro 11799
intro 11800
gen 11801
gen 11802
gen 11803
gen 11804
gen 11805
gen 11806
mp 252 11480 11807
intro 11808
spec 209 5 7835
imp 421 413
spec 206 5 1246
spec 11811 1 11812
mp 200 11813 1246
mp 204 11810 11814
spec 10600 1 10601
mp 104 11816 1470
mp 108 1246 11817
intro 11818
mp 1203 11815 11819
intro 11820
gen 11821
gen 11822
mp 229 11809 11823
intro 11824
spec 198 1 1246
spec 1291 1 1292
mp 220 11827 1246
mp 1289 11828 1298
intro 11829
mp 192 11826 11830
intro 11831
gen 11832
mp 222 11825 11833
intro 11834
spec 4693 1 4694
mp 108 11836 1246
mp 187 11837 1246
mp 186 2708 11838
mp 204 11839 1246
mp 888 2700 11840
intro 11841
dne 11842
intro 11843
intro 11844
gen 11845
gen 11846
mp 215 11835 11847
intro 11848
mp 192 11826 1246
spec 1034 1 1246
= 10829 1
= 1 133
refl 135
law 11854
subst 11853 135 17 1246 11855
subst 312 17 135 11856 5848
= 10829 128
+ 51 2317
+ 112 193
+ 127 6
= 1 11861
= 11861 1
+ 127 1861
= 11864 1
+ 51 2257
= 11866 216
spec 6407 1 6408
refl 2234
law 11869
subst 11867 113 2317 11868 11870
+ 127 216
+ 51 128
= 11872 11873
spec 6419 51 6420
spec 11874 1 11875
subst 11865 2234 11859 11871 11876
= 11861 128
refl 11860
law 11879
subst 11878 193 216 1910 11880
subst 11863 2233 11859 11877 11881
subst 11862 11860 11859 11882 11880
+ 2294 1
+ 6162 5
= 11885 1
+ 6162 1
= 11887 11873
spec 8009 112 8010
spec 11888 1 11889
subst 11886 2234 11859 11871 11890
= 10829 13
refl 254
law 11893
subst 11892 253 2294 7020 11894
subst 11852 11884 11859 11891 11895
subst 11852 11859 11860 11883 11896
subst 11858 193 5 9314 11897
subst 11852 135 17 11857 11898
mp 367 11851 11899
intro 11900
mp 1036 1246 11901
intro 11902
gen 11903
mp 196 11850 11904
intro 11905
dne 11906
mp 370 1246 11907
intro 11908
= 112 113
subst 11910 0 1 1298 2760
subst 2753 25 5 1246 11911
mp 37 1246 11912
intro 11913
dne 11914
mp 370 1246 11915
intro 11916
mp 192 11909 11917
intro 11918
dne 11919
mp 370 1246 11920
intro 11921
gen 11922
mp 107 1246 11923
intro 11924
dne 11925
intro 11926
intro 11927
gen 11928
gen 11929
mp 211 11849 11930
intro 11931
= 8 168
imp 11933 89
all 11934
imp 11935 89
imp 357 11936
all 11937
imp 206 11938
all 11939
imp 97 89
imp 11941 10371
all 11942
ind 206
mp 97 1246 2178
intro 11945
dne 11946
intro 11947
gen 11948
mp 11943 11944 11949
= 25 253
imp 11951 89
all 11952
imp 11953 89
spec 175 1 1246
spec 174 17 11955
imp 10432 509
spec 11957 1 1246
imp 743 11288
spec 175 17 1246
spec 11959 1 11960
mp 121 11961 1246
subst 1374 193 5 9314 11962
mp 370 1246 11963
intro 11964
mp 421 11958 11965
mp 413 11956 11966
subst 10428 193 5 9314 11967
mp 11954 1246 11968
intro 11969
gen 11970
mp 196 11850 11971
intro 11972
dne 11973
mp 11936 1246 11974
intro 11975
spec 97 6 1246
subst 10354 0 1 1298 11977
mp 11936 1246 11978
intro 11979
mp 192 11976 11980
intro 11981
dne 11982
intro 11983
gen 11984
intro 11985
gen 11986
mp 11940 11950 11987
mp 207 11932 11988
intro 11989
= 193 0
imp 11991 89
= 6 193
imp 11993 89
all 11994
imp 11995 89
imp 11992 11996
imp 198 11997
all 11998
imp 10915 89
= 0 193
imp 12001 89
all 12002
imp 12003 89
imp 12000 12004
ind 198
mp 10915 1246 10978
intro 12007
dne 12008
intro 12009
mp 12005 12006 12010
= 193 193
spec 11994 1 1246
refl 193
law 12014
mp 12012 12013 12015
intro 12016
intro 12017
intro 12018
gen 12019
mp 11999 12011 12020
mp 199 11990 12021
intro 12022
spec 110 1 1246
spec 109 5 12024
subst 1324 5 1 1246 2349
mp 843 12025 12026
mp 204 2709 12027
mp 888 2700 12028
intro 12029
intro 12030
gen 12031
gen 12032
mp 190 12023 12033
intro 12034
nz 1
law 12036
+ 5 193
= 12038 1896
+ 1 6
= 12040 1894
imp 12041 861
= 3606 13
= 168 5
imp 12043 12044
all 12045
spec 46 193 1246
spec 12046 0 12047
spec 12042 5 12048
+ 17 6
= 12050 1
= 1 2324
refl 1896
law 12053
subst 12052 1896 5 3449 12054
subst 8555 5 1896 12055 1246
+ 17 1861
= 12057 1
+ 17 216
= 12059 8564
spec 6260 51 6261
spec 12060 1 12061
subst 12058 1923 8552 8562 12062
= 12050 25
refl 12038
law 12065
subst 12064 193 216 1910 12066
subst 12051 1922 8552 12063 12067
subst 12051 8552 7 8574 12068
subst 12051 7 1896 12056 12069
mp 12039 12049 12070
mp 11991 12037 12071
mp 89 1246 12072
intro 12073
gen 12074
mp 179 1246 12075
intro 12076
dne 12077
intro 12078
gen 12079
mp 182 12035 12080
intro 12081
spec 10708 1 1246
= 10823 193
= 1 135
refl 25
law 12086
subst 12085 25 5 1246 12087
subst 1324 5 25 12088 2349
+ 51 42
= 1 361
= 361 1
+ 42 51
+ 5 112
+ 12094 51
= 12095 1
+ 1 2292
spec 1924 17 1926
+ 1 2316
+ 5 2321
= 12100 8
refl 12099
law 12102
subst 12101 2316 2292 2320 12103
+ 12094 1
= 12105 6258
spec 22 17 1940
spec 12106 51 12107
subst 12096 12099 12097 12104 12108
subst 12096 12097 12090 12098 12109
s 42
= 1 12095
+ 42 0
s 12113
+ 12094 0
s 12115
= 12116 193
add0 42
law 12118
refl 12114
law 12120
subst 12117 12113 42 12119 12121
addS 42 0
law 12123
subst 12096 12114 12111 12122 12124
refl 12093
law 12126
subst 12112 12093 12111 12125 12127
= 361 193
spec 2318 1 2319
refl 10881
law 12131
subst 12129 25 42 12130 12132
subst 12092 12111 12093 12128 12133
subst 12092 12093 12090 12110 12134
subst 12091 10881 12090 12135 12132
+ 2294 5
= 12137 1
+ 51 135
= 12139 216
refl 8564
law 12141
subst 12140 25 42 12130 12142
= 11884 2234
spec 8009 17 8010
spec 12144 1 12145
subst 12138 8564 12090 12143 12146
= 10823 13
refl 169
law 12149
subst 12148 168 2292 2340 12150
subst 10886 8563 12090 12147 12151
subst 10886 12090 10881 12136 12152
subst 12084 25 5 12089 12153
mp 170 12083 12154
intro 12155
mp 10710 1246 12156
intro 12157
gen 12158
mp 107 1246 12159
intro 12160
dne 12161
intro 12162
gen 12163
gen 12164
mp 176 12082 12165
intro 12166
spec 130 1 1246
+ 113 5
= 12169 18
= 2258 113
= 2257 112
imp 12171 12172
= 2813 8
= 2812 5
imp 12174 12175
all 12176
spec 40 113 1246
spec 12177 17 12178
spec 12173 5 12179
+ 2257 17
= 12181 1
+ 1 12094
+ 133 5
= 1 12184
= 12184 1
+ 17 127
+ 12187 5
= 12188 1
+ 5 2317
spec 32 112 6276
+ 17 2257
= 12192 25
refl 6258
law 12194
subst 12193 113 2317 11868 12195
+ 12187 1
+ 17 128
= 12197 12198
spec 5930 112 5931
spec 12199 1 12200
subst 12189 6258 12190 12196 12201
subst 12189 12190 12183 12191 12202
= 12184 13
spec 6407 5 6408
refl 159
law 12206
subst 12204 135 12094 12205 12207
subst 12186 12105 12183 12203 12208
subst 12185 159 12183 12209 12207
+ 2317 5
+ 5 127
+ 12212 17
= 12213 1
+ 1 135
+ 5 133
= 12216 8
refl 12215
law 12218
subst 12217 135 12094 12205 12219
+ 12212 1
= 12221 2237
spec 22 112 1940
spec 12222 5 12223
subst 12214 12215 12183 12220 12224
= 12181 42
refl 12169
law 12227
subst 12226 113 2317 11868 12228
subst 12182 12211 12183 12225 12229
subst 12182 12183 159 12210 12230
subst 12182 159 18 1246 12231
mp 12170 12180 12232
mp 114 12168 12233
intro 12234
mp 132 1246 12235
intro 12236
gen 12237
mp 162 1246 12238
intro 12239
dne 12240
intro 12241
gen 12242
gen 12243
gen 12244
mp 167 12167 12245
intro 12246
* 232 112
+ 12248 1
= 12249 146
imp 12250 89
all 12251
imp 12252 89
* 645 127
+ 12254 1
= 12255 12248
imp 12256 89
all 12257
imp 12258 89
+ 6636 909
+ 12248 12260
= 12261 146
spec 12257 12260 1246
+ 6661 64
+ 12254 12264
= 12265 7143
= 1 1012
refl 612
law 12268
subst 12267 612 127 1246 12269
subst 2607 127 612 12270 2609
* 1012 5
+ 6661 12272
+ 12254 12273
* 1012 1
= 12274 12275
= 1 2257
refl 113
law 12278
subst 12277 113 17 1246 12279
subst 312 17 113 12280 5848
= 12274 1
+ 6636 6770
+ 5854 12283
+ 64 12284
* 612 113
* 1012 2257
= 1 12287
= 12287 1
+ 5 232
* 12290 2317
* 2220 12212
= 12292 1
+ 64 6636
+ 5854 6770
+ 12294 12295
+ 6660 6661
* 127 645
+ 5873 12298
+ 12297 12299
= 12300 1
+ 6636 12295
+ 64 12302
+ 6661 12299
+ 6660 12304
= 12305 6679
+ 6661 5900
+ 5873 7994
= 12307 12308
spec 8986 5854 8987
spec 12309 6770 12310
refl 12303
law 12312
subst 12306 12302 12284 12311 12313
+ 12297 1
+ 6660 7994
= 12315 12316
spec 6790 6636 6791
spec 12317 12295 12318
subst 12301 12303 12285 12314 12319
* 5 2317
* 232 2317
+ 12321 12322
* 17 12212
* 645 12212
+ 12324 12325
= 12326 1
+ 12294 12322
+ 12297 12325
= 12329 12315
= 12325 1
+ 3011 12248
+ 6484 12254
= 12333 1
+ 5854 12248
+ 5873 12254
= 12336 5900
spec 6490 112 6491
refl 12335
law 12339
subst 12337 12248 6770 12338 12340
+ 1 12254
= 12333 12342
refl 12332
law 12344
subst 12343 3011 5854 6492 12345
subst 12334 12335 12295 12341 12346
* 645 8
+ 6484 3046
= 12348 12349
* 652 8
+ 11073 9130
= 12351 12352
all 12353
spec 74 232 1246
spec 12354 1 12355
spec 12350 112 12356
subst 12331 12332 12295 12347 12357
refl 12328
law 12359
subst 12330 12322 12295 12358 12360
+ 1 12325
= 12326 12362
= 12324 1
+ 59 6636
+ 69 6661
= 12366 8823
refl 12365
law 12368
subst 12367 59 64 8054 12369
spec 6038 1 6039
spec 72 112 12371
subst 12364 12365 12294 12370 12372
refl 12323
law 12374
subst 12363 12321 12294 12373 12375
subst 12327 12328 12296 12361 12376
* 2220 1
+ 70 3046
= 12378 12379
* 135 1
+ 299 59
= 12381 12382
all 12383
spec 80 5 1246
spec 12384 232 12385
spec 12380 2317 12386
subst 12293 12323 12296 12377 12387
subst 12293 12296 12285 12320 12388
* 12290 113
* 2220 2257
= 12391 12378
refl 12390
law 12393
subst 12392 113 2317 11868 12394
* 1 2257
= 12287 12396
spec 1869 5 1870
refl 12286
law 12399
subst 12397 612 12290 12398 12400
subst 12289 12390 12291 12395 12401
subst 12289 12291 12285 12389 12402
subst 12288 12286 12285 12403 12400
+ 5854 6636
+ 64 12405
+ 6770 12406
+ 5873 6661
+ 6660 12408
+ 12298 12409
= 12410 1
+ 6770 12405
+ 64 12412
+ 12298 12408
+ 6660 12414
= 12415 6679
= 12414 1
+ 6770 6636
+ 5854 12418
+ 12298 6661
+ 5873 12420
= 12421 5900
+ 12298 1
+ 1 12298
= 12423 12424
spec 15 6770 1246
spec 12425 6636 12426
refl 12419
law 12428
subst 12422 12418 12283 12427 12429
+ 12298 5900
+ 5873 12423
= 12431 12432
* 232 652
+ 12434 8
+ 12434 1
+ 5 12436
= 12435 12437
all 12438
spec 34 6770 1246
spec 12439 5854 12440
spec 12433 6636 12441
subst 12417 12419 12284 12430 12442
refl 12413
law 12444
subst 12416 12412 12284 12443 12445
+ 12298 6679
+ 6660 12423
= 12447 12448
spec 12439 64 12440
spec 12449 12405 12450
subst 12411 12413 12285 12446 12451
* 612 1
+ 6636 12453
+ 6770 12454
+ 12298 12273
= 12456 12423
= 12273 1
+ 64 5854
+ 6636 12459
+ 6660 5873
+ 6661 12461
= 12462 1
+ 6636 5854
+ 64 12464
+ 6661 5873
+ 6660 12466
= 12467 6679
spec 8824 5854 8825
refl 12465
law 12470
subst 12468 12464 12405 12469 12471
+ 6661 6679
= 12473 12316
spec 8986 64 8987
spec 12474 5854 12475
subst 12463 12465 12406 12472 12476
= 12273 7994
= 12272 1
* 12290 1
* 2220 5
= 12481 1
+ 59 3011
+ 69 6484
= 12484 1
+ 64 3011
+ 6660 6484
= 12487 6679
refl 12486
law 12489
subst 12488 3011 5854 6492 12490
= 12484 6496
refl 12483
law 12493
subst 12492 59 64 8054 12494
subst 12485 12486 12459 12491 12495
spec 12380 1 12386
subst 12482 12483 12459 12496 12497
= 12272 64
refl 12453
law 12500
subst 12499 612 12290 12398 12501
subst 12479 12480 12459 12498 12502
refl 12454
law 12504
subst 12478 12453 12459 12503 12505
subst 12458 12460 12406 12477 12506
refl 12455
law 12508
subst 12457 12454 12406 12507 12509
+ 1 12273
= 12274 12511
+ 12248 12454
refl 12513
law 12514
subst 12512 12248 6770 12338 12515
subst 12282 12455 12407 12510 12516
subst 12282 12407 12285 12452 12517
subst 12282 12285 12286 12404 12518
subst 12276 113 17 12281 12519
subst 12266 612 127 12271 12520
mp 12262 12263 12521
intro 12522
mp 12259 1246 12523
intro 12524
gen 12525
mp 116 1246 12526
intro 12527
dne 12528
mp 12253 1246 12529
intro 12530
gen 12531
mp 131 1246 12532
intro 12533
dne 12534
intro 12535
intro 12536
gen 12537
gen 12538
gen 12539
gen 12540
mp 158 12247 12541
intro 12542
= 1173 133
imp 12544 89
all 12545
imp 12546 89
+ 645 127
+ 12548 1
= 12549 1172
imp 12550 89
all 12551
imp 12552 89
+ 1172 8
= 12554 133
spec 12551 8 1246
+ 12548 18
= 12557 2317
= 12557 2825
= 12557 1
+ 112 232
+ 5 12561
+ 1 12562
+ 612 113
+ 1012 2257
= 1 12565
= 12565 1
+ 12290 2317
+ 2220 12212
= 12569 1
+ 1 12561
+ 5 12571
spec 32 12561 6276
+ 232 2317
+ 5 12574
+ 645 12212
+ 17 12576
= 12577 25
= 12576 1
+ 1 1172
+ 5 12548
= 12581 8
spec 1869 112 1870
refl 12580
law 12584
subst 12582 1172 12561 12583 12585
+ 645 8
= 12587 1938
spec 1881 1 1882
spec 12588 112 12589
subst 12579 12580 12571 12586 12590
refl 12575
law 12592
subst 12578 12574 12571 12591 12593
+ 2220 1
+ 17 1867
= 12595 12596
spec 5930 232 5931
spec 12597 2317 12598
subst 12570 12575 12572 12594 12599
subst 12570 12572 12563 12573 12600
+ 12290 113
+ 2220 2257
= 12603 12595
refl 12602
law 12605
subst 12604 113 2317 11868 12606
+ 1 2257
= 12565 12608
refl 12564
law 12610
subst 12609 612 12290 12398 12611
subst 12567 12602 12568 12607 12612
subst 12567 12568 12563 12601 12613
subst 12566 12564 12563 12614 12611
+ 12561 13
+ 127 645
+ 12617 5981
= 12618 1
+ 1 12290
+ 112 12620
+ 5 2220
+ 127 12622
= 12623 1
+ 112 12290
+ 1 12625
+ 127 2220
+ 5 12627
= 12628 8
+ 127 25
= 12630 12198
spec 6419 5 6420
spec 12631 232 12632
refl 12626
law 12634
subst 12629 12625 12562 12633 12635
spec 2238 12290 6427
subst 12624 12626 12563 12636 12637
+ 232 13
+ 112 12639
+ 645 5981
+ 127 12641
= 12642 128
= 12641 1
+ 1 612
+ 5 1012
= 12646 8
refl 12645
law 12648
subst 12647 612 12290 12398 12649
spec 12588 5 12589
subst 12644 12645 12620 12650 12651
refl 12640
law 12653
subst 12643 12639 12620 12652 12654
+ 12617 1
+ 127 1867
= 12656 12657
+ 612 1
= 12659 6416
all 12660
spec 23 112 1246
spec 12661 232 12662
spec 12658 13 12663
subst 12619 12640 12621 12655 12664
subst 12619 12621 12563 12638 12665
+ 12561 8
+ 12617 18
= 12668 12656
refl 12667
law 12670
subst 12669 8 13 6218 12671
+ 1 18
= 12557 12673
refl 12554
law 12675
subst 12674 1172 12561 12583 12676
subst 12560 12667 12616 12672 12677
subst 12560 12616 12563 12666 12678
subst 12560 12563 12564 12615 12679
subst 12559 113 17 12281 12680
subst 12558 612 127 12271 12681
mp 12555 12556 12682
intro 12683
mp 12553 1246 12684
intro 12685
gen 12686
mp 116 1246 12687
intro 12688
dne 12689
mp 12547 1246 12690
intro 12691
gen 12692
mp 131 1246 12693
intro 12694
dne 12695
intro 12696
intro 12697
gen 12698
gen 12699
gen 12700
gen 12701
mp 145 12543 12702
intro 12703
= 2236 17
spec 10623 8 1246
+ 232 18
= 12707 1
= 12707 13
= 1 2812
subst 12710 2257 112 1246 3824
subst 1047 112 2257 12711 2588
+ 1 12212
+ 2812 5
= 1 12714
= 12714 1
+ 4018 5
= 12717 1
+ 5 2595
spec 32 127 6276
+ 17 612
= 12721 25
spec 6188 1 6189
refl 2237
law 12724
subst 12722 128 2595 12723 12725
+ 4018 1
+ 17 1852
= 12727 12728
spec 5930 127 5931
spec 12729 1 12730
subst 12718 2237 12719 12726 12731
subst 12718 12719 12713 12720 12732
= 12714 13
spec 6188 5 6189
refl 2258
law 12736
subst 12734 2257 12212 12735 12737
subst 12716 12221 12713 12733 12738
subst 12715 2258 12713 12739 12737
+ 127 13
+ 232 5981
= 12742 1
+ 5 2812
= 12744 8
refl 12608
law 12746
subst 12745 2257 12212 12735 12747
all 12588
spec 34 127 1246
spec 12749 1 12750
spec 6418 5 12751
subst 12743 12608 12713 12748 12752
= 12707 1852
refl 2236
law 12755
subst 12754 8 13 6218 12756
subst 12708 12741 12713 12753 12757
subst 12708 12713 2258 12740 12758
subst 12709 2257 112 12712 12759
subst 12708 113 17 12281 12760
mp 12705 12706 12761
intro 12762
mp 10625 1246 12763
intro 12764
gen 12765
mp 116 1246 12766
intro 12767
dne 12768
mp 5491 1246 12769
intro 12770
gen 12771
mp 116 1246 12772
intro 12773
dne 12774
intro 12775
intro 12776
gen 12777
gen 12778
gen 12779
mp 126 12704 12780
intro 12781
= 1896 1
spec 106 0 1246
= 2324 1
subst 12785 5 1 1246 3449
mp 12783 12784 12786
intro 12787
intro 12788
gen 12789
gen 12790
mp 111 12782 12791
intro 12792
= 1888 193
spec 100 51 1246
subst 825 193 216 1910 12015
subst 1893 216 193 12796 1890
mp 12794 12795 12797
intro 12798
gen 12799
mp 103 12793 12800
intro 12801
spec 95 1 1246
spec 3 1 1246
mp 3 12803 12804
intro 12805
gen 12806
mp 98 12802 12807
intro 12808
= 1894 1
spec 90 0 1246
mp 12810 12811 1900
intro 12812
gen 12813
mp 93 12809 12814
intro 12815
* 69 193
* 5 193
* 17 12818
= 12817 12819
imp 84 12820
all 12821
* 59 0
* 5 3612
= 12823 12824
ind 84
* 69 0
= 12827 1
= 10986 70
= 1 10982
mul0 1
law 12831
refl 3612
law 12833
subst 12830 3612 0 12832 12834
refl 10982
law 12836
subst 12829 0 3612 12835 12837
= 1 10986
subst 12839 10982 0 10994 12837
subst 1289 10982 12824 12838 12840
mul0 59
law 12842
subst 12828 0 12824 12841 12843
mp 12825 12826 12844
* 494 6
= 12846 1
+ 82 69
* 494 5
+ 12849 494
= 12850 1
+ 83 69
+ 9237 494
= 12853 1
+ 59 5
* 17 12855
+ 69 17
* 112 12857
= 12858 299
* 17 6
= 1 12860
mulS 5 1
law 12862
refl 12818
law 12864
subst 12861 12818 12855 12863 12865
refl 12856
law 12867
subst 12859 12855 12818 12866 12868
= 1 12858
+ 69 1
* 112 12871
+ 9237 299
= 12872 12873
spec 6856 59 6857
spec 12874 5 12875
subst 12870 12856 12852 12876 12868
subst 12854 12856 12819 12869 12877
= 12850 8357
refl 12848
law 12880
subst 12879 82 83 1246 12881
subst 12851 12852 12819 12878 12882
mulS 69 1
law 12884
subst 12847 12848 12819 12883 12885
intro 12886
gen 12887
mp 12822 12845 12888
gen 12889
gen 12890
mp 87 12816 12891
intro 12892
* 929 5
= 12894 1
* 1 18
* 5 929
= 12897 1
+ 7962 64
+ 6636 6660
= 12900 1
+ 70 64
+ 148 6660
+ 148 1
= 12903 12904
spec 66 1 1246
spec 65 5 12906
refl 12902
law 12908
subst 12905 64 59 12907 12909
+ 1 6660
= 12900 12911
spec 65 17 12906
refl 12899
law 12914
subst 12912 7962 70 12913 12915
subst 12901 12902 77 12910 12916
* 5 113
+ 6636 59
= 12918 12919
spec 73 17 6074
spec 12920 5 12921
subst 12898 12899 77 12917 12922
* 929 1
* 1 929
= 12924 12925
spec 66 18 1246
spec 12926 1 12927
subst 12895 12896 77 12923 12928
gen 12929
gen 12930
gen 12931
mp 81 12893 12932
intro 12933
* 17 12038
* 17 193
+ 69 12936
= 12935 12937
imp 72 12938
all 12939
* 5 1894
+ 59 10982
= 12941 12942
ind 72
* 17 1896
= 12945 1
= 69 1
+ 59 0
+ 69 0
= 12949 12871
refl 12948
law 12951
subst 12950 0 10982 12840 12952
= 1 12949
add0 59
law 12955
subst 12954 12948 59 12956 12952
subst 12947 12948 12942 12953 12957
= 12945 70
refl 12941
law 12960
subst 12959 1894 1 1900 12961
subst 12946 59 12942 12958 12962
mp 12943 12944 12963
* 112 12050
= 12965 1
* 17 9
s 18
* 112 12968
= 12969 1
+ 68 17
* 112 18
+ 12972 112
= 12973 1
+ 71 17
+ 494 148
+ 12976 112
= 12977 1
+ 70 17
+ 69 12979
+ 148 112
+ 494 12981
+ 494 1
= 12982 12983
* 112 6
= 1 12985
mulS 17 1
law 12987
refl 12936
law 12989
subst 12986 12936 12979 12988 12990
refl 12980
law 12992
subst 12984 12979 12936 12991 12993
+ 12976 1
+ 494 12904
= 12995 12996
+ 259 5
+ 12998 1
+ 259 8
= 12999 13000
all 13001
spec 23 69 1246
spec 13002 70 13003
spec 12997 17 13004
subst 12978 12980 12937 12994 13005
= 12973 2317
refl 12971
law 13008
subst 13007 68 71 1246 13009
subst 12974 12975 12937 13006 13010
mulS 17 8
law 13012
subst 12970 12971 12937 13011 13013
= 12965 299
addS 5 1
law 13016
refl 12935
law 13018
subst 13015 12038 9 13017 13019
subst 12966 12967 12937 13014 13020
intro 13021
gen 13022
mp 12940 12964 13023
gen 13024
gen 13025
mp 75 12934 13026
intro 13027
= 12818 10086
imp 65 13029
all 13030
= 3612 48
ind 65
= 10982 1
* 0 5
= 1 13035
spec 49 1 1246
refl 48
law 13038
subst 13036 48 0 13037 13039
subst 13034 0 48 13040 12832
mp 13032 13033 13041
= 12860 1
= 12857 1
+ 64 5
= 1 1147
spec 62 1 1246
spec 61 5 13047
refl 10086
law 13049
subst 13046 10086 13045 13048 13050
= 12857 42
refl 12855
law 13053
subst 13052 59 64 1246 13054
subst 13044 13045 10086 13051 13055
subst 13043 12855 10086 13056 12863
intro 13057
gen 13058
mp 13031 13042 13059
gen 13060
mp 67 13028 13061
intro 13062
* 6 193
+ 12818 193
= 13064 13065
imp 61 13066
all 13067
+ 3612 0
= 10198 13069
ind 61
= 10202 1
= 1 10983
add0 3612
law 13074
refl 13069
law 13076
subst 13073 13069 3612 13075 13077
subst 1289 3612 13069 13078 12835
subst 13072 0 13069 13079 10206
mp 13070 13071 13080
* 168 6
= 13082 1
+ 8788 168
= 13084 1
+ 60 6
+ 69 5
+ 13087 168
= 13088 1
+ 60 5
s 13090
+ 13087 17
s 13092
= 13093 1
+ 12855 1
s 13095
+ 12857 5
s 13097
= 13098 1
+ 12855 193
+ 12857 6
= 13101 12040
refl 13100
law 13103
subst 13102 12855 12818 12866 13104
= 1 13101
addS 12855 1
law 13107
subst 13106 13100 13096 13108 13104
subst 13099 13100 13065 13105 13109
= 13093 193
+ 13087 1
+ 12871 5
= 13112 13113
+ 582 1
+ 12983 5
= 13115 13116
all 13117
spec 29 59 1246
spec 13118 1 13119
spec 13114 5 13120
refl 13091
law 13122
subst 13111 13090 13095 13121 13123
subst 13094 13096 13065 13110 13124
addS 60 5
law 13126
subst 13089 13091 13065 13125 13127
= 13084 3606
subst 13129 58 60 1246 10308
subst 13085 13086 13065 13128 13130
mulS 6 1
law 13132
subst 13083 10306 13065 13131 13133
intro 13134
gen 13135
mp 13068 13081 13136
gen 13137
mp 63 13063 13138
intro 13139
* 51 193
= 13141 193
imp 56 13142
all 13143
* 51 0
= 13145 0
ind 56
mul0 51
law 13148
mp 13146 13147 13149
* 51 6
= 13151 1
+ 55 51
+ 1092 51
= 13154 1
+ 55 0
s 13156
+ 1092 0
s 13158
= 13159 1
s 55
= 1093 193
refl 13161
law 13163
subst 13162 55 1 1246 13164
= 13159 193
add0 55
law 13167
refl 13157
law 13169
subst 13166 13156 55 13168 13170
subst 13160 13161 193 13165 13171
addS 55 0
law 13173
subst 13155 13157 193 13172 13174
mulS 51 1
law 13176
subst 13152 13153 193 13175 13177
intro 13178
gen 13179
mp 13144 13150 13180
mp 57 13140 13181
intro 13182
= 3470 1
+ 3612 1
+ 10982 5
= 13186 1
= 13186 13
refl 13185
law 13189
subst 13188 3612 0 12832 13190
subst 13187 2 1 12804 13191
mulS 1 0
law 13193
subst 13184 13185 1 13192 13194
gen 13195
mp 54 13183 13196
intro 13197
* 0 193
= 13199 0
imp 49 13200
all 13201
* 0 0
= 13203 0
ind 49
mul0 0
law 13206
mp 13204 13205 13207
* 0 6
= 13209 1
+ 48 0
+ 13035 0
= 13212 1
add0 48
law 13214
subst 13213 48 0 1246 13215
mulS 0 1
law 13217
subst 13210 13211 0 13216 13218
intro 13219
gen 13220
mp 13202 13208 13221
mp 50 13198 13222
intro 13223
= 113 25
imp 13225 2507
= 128 8
imp 13227 11079
all 13228
spec 40 17 1246
spec 13229 5 13230
spec 13226 1 13231
= 135 1
= 12094 1
spec 14 5 1889
subst 13234 13 8 13235 1246
subst 13233 42 8 13236 12130
mp 36 13232 13237
intro 13238
gen 13239
gen 13240
gen 13241
mp 47 13224 13242
intro 13243
+ 17 193
= 13245 12038
imp 13246 37
imp 38 13247
all 13248
= 1896 1894
imp 13250 104
ind 38
subst 12785 1894 1 1900 1246
subst 276 1896 1 13253 12055
intro 13254
mp 13251 13252 13255
= 10881 9
inj 25 8
law 13258
+ 112 6
= 13260 1
subst 13261 12038 9 13017 1246
= 1 13260
addS 17 1
law 13264
refl 13245
law 13266
subst 13263 13245 10881 13265 13267
subst 12092 13245 9 13262 13268
mp 13257 13259 13269
mp 36 1246 13270
intro 13271
intro 13272
gen 13273
mp 13249 13256 13274
gen 13275
gen 13276
mp 41 13244 13277
intro 13278
+ 112 18
= 13280 1
+ 929 5
= 13282 1
+ 5981 1
+ 17 112
+ 13285 1
= 13286 6706
spec 5930 17 5931
spec 13287 1 13288
= 13282 13
spec 2318 5 2319
refl 19
law 13292
subst 13290 18 5981 13291 13293
subst 13283 13284 31 13289 13294
= 1 13282
= 2763 6705
spec 2260 5 2261
spec 13297 1 13298
subst 13296 19 20 13299 13293
subst 13281 19 31 13295 13300
gen 13301
gen 13302
gen 13303
mp 35 13279 13304
intro 13305
+ 17 13
+ 135 17
= 1 13308
spec 2260 1 2261
spec 5929 5 13310
refl 26
law 13312
subst 13309 26 13307 13311 13313
= 13280 113
refl 20
law 13316
subst 13315 8 13 6218 13317
subst 13281 13307 26 13314 13318
subst 13283 20 26 13319 13299
gen 13320
gen 13321
gen 13322
mp 30 13306 13323
intro 13324
+ 18 193
+ 17 12038
= 13326 13327
imp 21 13328
all 13329
+ 8 0
+ 5 1894
= 13331 13332
ind 21
+ 18 0
= 13335 1
= 18 25
= 1 1896
refl 1894
law 13339
subst 13338 1894 1 1900 13340
refl 8
law 13342
subst 13337 1 1894 13341 13343
add0 8
law 13345
subst 13336 8 13332 13344 13346
mp 13333 13334 13347
+ 929 6
= 13349 1
s 19
s 13282
= 13352 1
s 20
s 13280
= 13355 1
+ 17 9
+ 112 12968
= 13358 113
= 1 12050
subst 13360 12038 9 13017 12066
refl 13357
law 13362
subst 13359 9 12038 13361 13363
= 1 13358
addS 17 8
law 13366
subst 13365 13357 13354 13367 13363
subst 13356 13357 13327 13364 13368
= 13352 193
refl 13351
law 13371
subst 13370 19 20 1246 13372
subst 13353 13354 13327 13369 13373
addS 18 1
law 13375
subst 13350 13351 13327 13374 13376
intro 13377
gen 13378
mp 13330 13348 13379
gen 13380
gen 13381
mp 24 13325 13382
intro 13383
= 12038 8547
imp 14 13385
all 13386
= 1894 2
ind 14
+ 0 5
= 1 13390
refl 2
law 13392
subst 13391 2 1 12804 13393
subst 12783 1 2 13394 1900
mp 13388 13389 13395
= 12968 1
s 13
= 1 8550
spec 11 1 1246
spec 10 5 13400
subst 13399 8547 13398 13401 8580
= 12968 193
refl 9
law 13404
subst 13403 8 13 1246 13405
subst 13397 13398 8547 13402 13406
subst 12051 9 8547 13407 13017
intro 13408
gen 13409
mp 13387 13396 13410
gen 13411
mp 16 13384 13412
intro 13413
+ 6 193
s 12038
= 13415 13416
imp 10 13417
all 13418
+ 193 0
= 13420 1895
ind 10
+ 6 0
= 13423 1
subst 11993 1 1894 13341 12015
add0 193
law 13426
subst 13424 193 1895 13425 13427
mp 13421 13422 13428
+ 168 6
= 13430 1
s 7
s 8553
= 13433 1
s 9
s 12968
= 13436 193
refl 13435
law 13438
subst 13437 9 12038 13361 13439
= 13433 193
refl 13432
law 13442
subst 13441 7 9 1246 13443
subst 13434 13435 13416 13440 13444
addS 6 1
law 13446
subst 13431 13432 13416 13445 13447
intro 13448
gen 13449
mp 13419 13429 13450
gen 13451
mp 12 13414 13452
intro 13453
+ 0 193
= 13455 193
imp 3 13456
all 13457
= 10989 0
ind 3
mp 13459 13460 10991
= 3601 1
s 2
s 13390
= 13464 193
refl 13463
law 13466
subst 13465 2 1 1246 13467
addS 0 1
law 13469
subst 13462 13463 193 13468 13470
intro 13471
gen 13472
mp 13458 13461 13473
mp 4 13454 13474"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 11
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 11 result8 bodyOk)))))))))
theorem exportedNegative :
    (((((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ n0) * n2) + n1) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = n0)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ n1))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n0) * n4) + n3) = (Nat.succ n2)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = n2)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (n3 = (Nat.succ n1)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = n2) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n2) → False)) → False) → (n6 = n2))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → ((n2 = n1) → (n6 = n0))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n1) → False)) → False) → (n6 = (Nat.succ n2)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n0 + n7) = n6) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False))))))) → (((∀ n5 : Nat, ((((n0 + n2) + n5) = n1) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n0 + n2)) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + (n0 + n2))) → False)) → False) → False)) → False))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → ((n2 = n1) → False))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ n0))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) ∧ (∃ n2 : Nat, ((((Nat.succ n0) * n2) + n1) = (Nat.succ n0))))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = n0))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = n0)) → ((((n0 = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = (Nat.succ 0)))))) → ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 + n2)))))) → (n3 = (Nat.succ n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0))) ∧ (∃ n4 : Nat, ((((Nat.succ n0) * n4) + n3) = (Nat.succ n2))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = n2))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → (n3 = (Nat.succ n1))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = n2) → (∃ n3 : Nat, ((n0 + n3) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((∃ n7 : Nat, (((Nat.succ n1) + n7) = n2)) → (n6 = n2))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((n2 = n1) → (n6 = n0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((∃ n7 : Nat, (((Nat.succ n2) + n7) = n1)) → (n6 = (Nat.succ n2))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, ((n0 + n7) = n6)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))))))))))) → ((∃ n5 : Nat, (((n0 + n2) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (n0 + n2)) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + (n0 + n2))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((n2 = n1) → False)))))))) :=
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
