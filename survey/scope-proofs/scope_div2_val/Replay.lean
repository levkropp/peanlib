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
s 1
= 2 0
v n1
= 4 0
imp 3 5
v n0
+ 1 7
= 8 2
bot
imp 9 10
all 11
imp 12 10
s 4
+ 14 7
= 15 2
imp 16 10
all 17
imp 18 10
v n2
* 2 20
+ 21 7
v n3
= 22 23
imp 24 10
imp 19 25
imp 26 10
imp 27 10
all 28
imp 29 10
imp 13 30
imp 31 10
imp 6 32
imp 33 10
= 7 0
imp 3 35
* 2 4
+ 37 7
= 38 23
imp 39 10
imp 19 40
imp 41 10
imp 42 10
all 43
imp 44 10
imp 13 45
imp 46 10
imp 36 47
imp 48 10
= 4 7
imp 49 50
imp 34 51
all 52
all 53
all 54"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 107
+ 239 1
= 240 218
imp 241 89
all 242
imp 243 89
* 122 107
+ 245 17
= 246 218
imp 247 89
imp 244 248
imp 249 89
= 7 218
imp 251 89
all 252
imp 253 89
* 122 5
+ 255 1
= 256 218
imp 257 89
imp 254 258
imp 259 89
= 107 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 260 265
imp 250 266
all 267
all 268
all 269
all 270
all 271
all 272
= 17 0
= 5 0
imp 274 275
= 202 107
imp 277 89
all 278
imp 279 89
= 7 122
imp 281 89
all 282
imp 283 89
* 107 17
+ 285 1
= 286 122
imp 287 89
imp 284 288
imp 289 89
imp 290 89
all 291
imp 292 89
imp 280 293
imp 294 89
imp 276 295
imp 296 89
imp 274 177
+ 143 1
= 299 122
imp 300 89
imp 284 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 280 306
imp 307 89
imp 298 308
imp 309 89
imp 310 99
imp 297 311
all 312
all 313
all 314
all 315
s 51
= 317 0
imp 318 177
= 202 317
imp 320 89
all 321
imp 322 89
= 7 317
imp 324 89
all 325
imp 326 89
* 317 5
+ 328 1
= 329 107
imp 330 89
imp 327 331
imp 332 89
imp 333 89
all 334
imp 335 89
imp 323 336
imp 337 89
imp 319 338
imp 339 89
imp 318 275
* 317 17
+ 342 1
= 343 107
imp 344 89
imp 327 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 323 350
imp 351 89
imp 341 352
imp 353 89
imp 318 274
* 317 107
+ 356 1
= 357 122
imp 358 89
imp 327 359
imp 360 89
imp 361 89
all 362
imp 363 89
imp 323 364
imp 365 89
imp 355 366
imp 367 89
= 329 122
imp 369 89
imp 327 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 323 375
imp 376 89
imp 319 377
imp 378 89
imp 379 262
imp 368 380
= 343 218
imp 382 89
imp 327 383
imp 384 89
imp 385 89
all 386
imp 387 89
imp 323 388
imp 389 89
imp 341 390
imp 391 89
= 329 218
imp 393 89
imp 327 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 323 399
imp 400 89
imp 319 401
imp 402 89
imp 403 99
imp 392 404
all 405
v n6
= 286 407
imp 408 89
imp 284 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 280 414
imp 415 89
imp 276 416
imp 417 89
= 299 407
imp 419 89
imp 284 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 280 425
imp 426 89
imp 298 427
imp 428 89
imp 429 99
imp 418 430
all 431
all 432
hyp
spec 315 17 434
spec 433 317 435
spec 406 5 436
spec 381 1 437
mp 354 438 434
mp 340 439 434
intro 440
intro 441
gen 442
gen 443
gen 444
intro 445
imp 274 89
mp 294 434 434
intro 448
intro 449
mp 296 434 450
intro 451
dne 452
= 0 17
imp 454 89
= 2 107
imp 456 89
all 457
imp 458 89
= 0 1
imp 460 89
imp 461 206
imp 97 462
spec 196 0 434
spec 463 17 464
spec 97 17 434
mp 459 465 466
refl 0
law 468
subst 177 0 17 434 469
mp 274 434 470
intro 471
mp 455 467 472
mp 280 453 473
= 142 218
imp 475 89
imp 254 476
imp 477 89
imp 478 89
all 479
= 202 122
imp 481 89
all 482
imp 483 89
= 107 0
imp 485 275
imp 480 89
imp 484 487
imp 488 89
imp 486 489
mp 488 434 434
intro 491
intro 492
mp 490 434 493
intro 494
dne 495
= 0 107
imp 497 89
= 2 122
imp 499 89
all 500
imp 501 89
spec 463 107 464
spec 97 107 434
mp 502 503 504
subst 177 0 107 434 469
mp 485 434 506
intro 507
mp 498 505 508
mp 484 496 509
= 107 17
imp 511 173
= 155 218
imp 513 89
all 514
imp 515 89
+ 245 5
= 517 218
imp 518 89
imp 516 519
imp 520 89
= 240 407
imp 522 89
all 523
imp 524 89
* 218 122
+ 526 17
= 527 407
imp 528 89
imp 525 529
imp 530 89
= 7 407
imp 532 89
all 533
imp 534 89
* 218 107
+ 536 1
= 537 407
imp 538 89
imp 535 539
imp 540 89
= 122 107
imp 542 263
imp 543 89
imp 541 544
imp 531 545
v n7
= 217 547
imp 548 89
all 549
imp 550 89
* 407 218
+ 552 107
= 553 547
imp 554 89
imp 551 555
imp 556 89
= 7 547
imp 558 89
all 559
imp 560 89
* 407 5
+ 562 1
= 563 547
imp 564 89
imp 561 565
imp 566 89
= 218 5
= 107 1
imp 569 89
imp 568 570
imp 571 89
imp 567 572
imp 557 573
all 574
v n8
= 240 576
imp 577 89
all 578
imp 579 89
* 547 407
+ 581 17
= 582 576
imp 583 89
imp 580 584
imp 585 89
= 7 576
imp 587 89
all 588
imp 589 89
* 547 5
+ 591 1
= 592 576
imp 593 89
imp 590 594
imp 595 89
= 407 5
imp 597 263
imp 598 89
imp 596 599
imp 586 600
all 601
all 602
v n9
= 240 604
imp 605 89
all 606
imp 607 89
* 576 107
+ 609 17
= 610 604
imp 611 89
imp 608 612
imp 613 89
= 7 604
imp 615 89
all 616
imp 617 89
* 576 5
+ 619 1
= 620 604
imp 621 89
imp 618 622
imp 623 89
imp 624 265
imp 614 625
all 626
all 627
all 628
v n10
= 246 630
imp 631 89
imp 244 632
imp 633 89
= 256 630
imp 635 89
imp 254 636
imp 637 89
imp 638 265
imp 634 639
all 640
all 641
all 642
all 643
spec 272 218 434
spec 644 122 645
spec 629 107 646
spec 603 5 647
spec 575 17 648
spec 546 1 649
mp 521 650 434
mp 478 651 434
mp 511 434 434
intro 653
intro 654
mp 512 652 655
intro 656
dne 657
intro 658
mp 475 434 434
intro 660
intro 661
mp 477 434 662
intro 663
dne 664
mp 475 659 665
intro 666
mp 254 434 434
intro 668
intro 669
mp 477 434 670
intro 671
dne 672
mp 254 667 673
intro 674
mp 478 675 434
mp 511 434 676
intro 677
gen 678
mp 480 510 679
intro 680
dne 681
intro 682
mp 287 434 434
intro 684
intro 685
mp 289 434 686
intro 687
dne 688
mp 287 683 689
intro 690
mp 284 434 434
intro 692
intro 693
mp 289 434 694
intro 695
dne 696
mp 284 691 697
intro 698
mp 290 699 434
mp 37 434 700
intro 701
gen 702
mp 292 474 703
intro 704
dne 705
mp 99 434 706
intro 707
= 1 5
mp 298 434 434
intro 710
intro 711
mp 309 434 712
intro 713
dne 714
mp 274 715 434
refl 1
law 717
subst 709 1 0 716 718
mp 276 434 434
intro 720
intro 721
mp 296 434 722
intro 723
dne 724
mp 274 725 434
subst 262 0 1 719 726
mp 99 434 727
intro 728
mp 447 708 729
intro 730
dne 731
intro 732
intro 733
gen 734
gen 735
gen 736
gen 737
mp 316 446 738
intro 739
= 218 179
imp 741 89
all 742
= 202 218
imp 744 89
all 745
imp 746 89
spec 207 122 434
= 202 239
imp 749 89
all 750
imp 751 89
= 202 216
imp 753 89
all 754
imp 755 89
= 217 5
imp 757 89
all 758
imp 759 89
imp 760 206
imp 756 761
= 202 17
imp 763 89
all 764
imp 765 89
imp 103 206
imp 766 767
all 768
spec 120 51 434
spec 769 154 770
spec 762 122 771
= 202 6
imp 773 89
all 774
imp 775 89
imp 97 776
spec 161 0 434
spec 777 17 778
mp 459 779 466
mp 752 772 780
mp 244 434 434
intro 782
intro 783
mp 249 434 784
intro 785
dne 786
mp 244 781 787
mp 747 748 788
= 122 17
imp 261 89
imp 790 791
imp 792 89
= 217 6
imp 794 89
all 795
imp 796 89
* 179 122
+ 798 107
= 799 407
imp 800 89
imp 797 801
imp 802 89
* 179 17
+ 804 5
= 805 407
imp 806 89
imp 159 807
imp 808 89
= 108 218
imp 810 89
all 811
imp 812 89
+ 218 1
= 814 107
imp 815 89
all 816
imp 817 89
+ 407 1
= 819 5
imp 820 89
all 821
imp 822 89
= 8 407
imp 824 89
all 825
imp 826 89
= 218 1
imp 827 828
imp 823 829
spec 200 122 434
spec 830 17 831
= 240 154
imp 833 89
all 834
imp 835 89
* 6 107
+ 837 17
= 838 547
+ 58 122
= 840 547
= 8 122
imp 842 89
all 843
imp 844 89
imp 841 845
imp 839 846
imp 836 847
= 217 239
imp 849 89
all 850
imp 851 89
* 154 5
+ 853 107
= 854 576
* 154 1
+ 856 218
= 857 576
imp 858 190
imp 855 859
imp 852 860
all 861
+ 219 1
= 863 216
imp 864 89
all 865
imp 866 89
* 239 5
+ 868 122
= 869 604
* 239 1
+ 871 17
= 872 604
imp 873 190
imp 870 874
imp 867 875
all 876
all 877
= 225 630
= 228 630
imp 880 190
imp 879 881
imp 223 882
all 883
all 884
all 885
v n11
= 225 887
= 228 887
imp 889 190
imp 888 890
imp 223 891
all 892
all 893
all 894
all 895
spec 237 407 434
spec 896 1 897
spec 886 5 898
spec 878 107 899
spec 862 17 900
spec 848 122 901
mp 159 902 434
mp 806 903 434
mp 800 904 434
mp 818 832 905
= 863 154
imp 907 89
all 908
imp 909 89
* 6 218
+ 911 122
= 912 547
+ 58 17
= 914 547
imp 915 827
imp 913 916
imp 910 917
s 407
+ 919 1
= 920 239
imp 921 89
all 922
imp 923 89
+ 853 218
= 925 576
+ 856 107
= 927 576
imp 928 190
imp 926 929
imp 924 930
all 931
s 547
+ 933 1
= 934 216
imp 935 89
all 936
imp 937 89
+ 868 407
= 939 604
imp 940 874
imp 938 941
all 942
all 943
spec 886 107 898
spec 944 5 945
spec 932 122 946
spec 918 17 947
mp 797 948 434
mp 800 949 434
mp 806 950 434
mp 813 906 951
mp 790 434 952
+ 798 5
= 799 954
+ 1 122
= 956 42
imp 957 790
+ 1 218
= 959 13
imp 960 568
all 961
spec 46 107 434
spec 962 5 963
spec 958 798 964
= 912 1
= 547 1
= 838 914
= 1 218
refl 122
law 970
subst 969 122 17 952 971
refl 805
law 973
subst 968 17 122 972 974
= 1 838
subst 976 805 407 434 974
subst 967 805 954 975 977
subst 966 407 954 978 434
mp 955 965 979
mp 261 953 980
intro 981
intro 982
mp 806 434 434
intro 984
intro 985
mp 808 434 986
intro 987
dne 988
mp 806 983 989
intro 990
mp 159 434 434
intro 992
intro 993
mp 808 434 994
intro 995
dne 996
mp 159 991 997
intro 998
= 240 5
imp 1000 89
all 1001
imp 1002 89
* 1 107
+ 1004 17
= 1005 547
imp 1006 89
imp 1003 1007
imp 1008 89
subst 1009 218 179 434 434
mp 809 999 1010
intro 1011
mp 800 434 434
intro 1013
intro 1014
mp 802 434 1015
intro 1016
dne 1017
mp 800 1012 1018
intro 1019
mp 797 434 434
intro 1021
intro 1022
mp 802 434 1023
intro 1024
dne 1025
mp 797 1020 1026
intro 1027
= 863 5
imp 1029 89
all 1030
imp 1031 89
* 1 218
+ 1033 122
= 1034 547
imp 1035 89
imp 1032 1036
imp 1037 89
subst 1038 218 179 434 434
mp 803 1028 1039
mp 793 434 1040
intro 1041
gen 1042
mp 743 789 1043
intro 1044
dne 1045
intro 1046
intro 1047
gen 1048
gen 1049
gen 1050
gen 1051
gen 1052
gen 1053
mp 273 740 1054
intro 1055
* 219 17
+ 1057 122
s 1058
+ 1059 1
= 1060 1058
imp 1061 89
all 1062
imp 1063 89
spec 167 225 434
* 219 5
+ 1066 107
+ 1067 1
= 1068 1058
imp 1069 89
all 1070
imp 1071 89
= 1060 1067
imp 1073 89
all 1074
imp 1075 89
* 919 107
+ 1077 218
s 1078
+ 1079 1
* 919 17
+ 1081 122
= 1080 1082
imp 1083 89
all 1084
imp 1085 89
+ 1082 1
= 1087 5
imp 1088 89
all 1089
imp 1090 89
= 1080 5
imp 1092 89
all 1093
imp 1094 89
imp 1091 1095
imp 1086 1096
* 933 122
+ 1098 407
s 1099
+ 1100 1
= 1101 17
imp 1102 89
all 1103
imp 1104 89
= 1101 5
imp 1106 89
all 1107
imp 1108 89
imp 103 1109
imp 1105 1110
all 1111
s 225
spec 120 1113 434
spec 1112 228 1114
spec 1097 225 1115
+ 1057 219
+ 1117 1
= 1118 1067
imp 1119 89
all 1120
imp 1121 89
= 1060 1117
imp 1123 89
all 1124
imp 1125 89
+ 1077 919
= 1080 1127
imp 1128 89
all 1129
imp 1130 89
+ 1127 1
= 1132 5
imp 1133 89
all 1134
imp 1135 89
imp 1136 1095
imp 1131 1137
+ 224 216
spec 1112 1139 1114
spec 1138 228 1140
+ 1057 216
+ 1142 1
= 1143 1117
imp 1144 89
all 1145
imp 1146 89
= 1060 1142
imp 1148 89
all 1149
imp 1150 89
+ 1077 219
= 1080 1152
imp 1153 89
all 1154
imp 1155 89
+ 1152 1
= 1157 5
imp 1158 89
all 1159
imp 1160 89
imp 1161 1095
imp 1156 1162
+ 224 239
spec 1112 1164 1114
spec 1163 1139 1165
= 1113 1164
= 1059 1
imp 1168 1095
spec 105 1113 434
spec 1169 1164 1170
= 1 1142
addS 224 107
law 1173
refl 1164
law 1175
subst 1172 1164 1113 1174 1176
mp 1167 1171 1177
mp 1151 1166 1178
+ 1057 1
= 1180 1057
imp 1181 89
all 1182
imp 1183 89
+ 1077 1
= 1185 1077
imp 1186 89
all 1187
imp 1188 89
+ 1077 5
= 1157 1190
imp 1191 89
all 1192
imp 1193 89
imp 1032 1194
imp 1189 1195
+ 1098 1
= 1197 1098
imp 1198 89
all 1199
imp 1200 89
+ 1098 17
+ 1202 1
+ 1098 5
= 1203 1204
imp 1205 89
all 1206
imp 1207 89
imp 103 1208
imp 1201 1209
all 1210
s 576
* 1212 218
+ 1213 1
= 1214 107
imp 1215 89
all 1216
imp 1217 89
+ 1213 17
+ 1219 1
= 1220 130
imp 1221 89
all 1222
imp 1223 89
imp 103 1224
imp 1218 1225
all 1226
all 1227
spec 139 224 434
spec 1228 224 1229
spec 1211 239 1230
spec 1196 216 1231
spec 92 224 434
mp 1184 1232 1233
mp 223 1234 434
mp 1147 1179 1235
mp 1126 1141 1236
+ 1066 1
= 1238 1067
imp 1239 89
all 1240
imp 1241 89
= 1118 1066
imp 1243 89
all 1244
imp 1245 89
= 1132 1081
imp 1247 89
all 1248
imp 1249 89
+ 1081 1
= 1251 5
imp 1252 89
all 1253
imp 1254 89
imp 1255 1136
imp 1250 1256
+ 1098 933
+ 1258 1
= 1259 17
imp 1260 89
all 1261
imp 1262 89
= 1259 5
imp 1264 89
all 1265
imp 1266 89
imp 103 1267
imp 1263 1268
all 1269
spec 120 1139 434
spec 1270 227 1271
spec 1257 228 1272
* 219 154
+ 1274 1
= 1275 1066
imp 1276 89
all 1277
imp 1278 89
= 1118 1274
imp 1280 89
all 1281
imp 1282 89
* 919 239
= 1132 1284
imp 1285 89
all 1286
imp 1287 89
+ 1284 1
= 1289 5
imp 1290 89
all 1291
imp 1292 89
imp 1293 1136
imp 1288 1294
* 216 6
spec 1270 1296 1271
spec 1295 227 1297
= 1139 1296
= 1117 1
imp 1300 1136
spec 105 1139 434
spec 1301 1296 1302
= 1 1274
mulS 216 5
law 1305
refl 1296
law 1307
subst 1304 1296 1139 1306 1308
mp 1299 1303 1309
mp 1283 1298 1310
= 863 219
imp 1312 89
all 1313
imp 1314 89
= 920 919
imp 1316 89
all 1317
imp 1318 89
* 919 5
= 1289 1320
imp 1321 89
all 1322
imp 1323 89
imp 1003 1324
imp 1319 1325
= 934 933
imp 1327 89
all 1328
imp 1329 89
* 933 17
+ 1331 1
* 933 5
= 1332 1333
imp 1334 89
all 1335
imp 1336 89
imp 103 1337
imp 1330 1338
all 1339
+ 1212 1
= 1341 107
imp 1342 89
all 1343
imp 1344 89
* 1212 17
+ 1346 1
= 1347 143
imp 1348 89
all 1349
imp 1350 89
imp 103 1351
imp 1345 1352
all 1353
all 1354
spec 152 216 434
spec 1355 216 1356
spec 1340 6 1357
spec 1326 1 1358
spec 92 216 434
mp 1315 1359 1360
mp 172 1361 434
mp 1279 1311 1362
mp 1246 1273 1363
= 228 228
spec 1240 17 434
refl 228
law 1367
mp 1365 1366 1368
intro 1369
mp 1242 1364 1370
mp 1122 1237 1371
mp 1076 1116 1372
= 228 225
= 1067 1
imp 1375 1091
spec 105 228 434
spec 1376 225 1377
= 1 1058
refl 225
law 1380
subst 1379 225 218 434 1381
subst 1375 218 225 1382 434
mp 1374 1378 1383
mp 1072 1373 1384
mp 1064 1065 1385
intro 1386
imp 190 89
spec 214 1 434
spec 213 5 1389
mp 1388 1390 434
mp 172 1387 1391
intro 1392
dne 1393
intro 1394
intro 1395
intro 1396
gen 1397
gen 1398
gen 1399
gen 1400
gen 1401
gen 1402
mp 238 1056 1403
intro 1404
imp 709 89
spec 196 1 434
spec 195 5 1407
imp 116 89
= 8 107
imp 1410 89
all 1411
imp 1412 89
imp 1409 1413
spec 192 5 434
spec 1414 1 1415
mp 186 1416 434
mp 190 1408 1417
imp 262 116
spec 105 5 434
spec 1419 1 1420
subst 709 1 5 434 718
mp 99 1421 1422
mp 103 434 1423
intro 1424
mp 1406 1418 1425
intro 1426
gen 1427
gen 1428
mp 215 1405 1429
intro 1430
spec 184 1 434
imp 206 461
spec 175 0 434
spec 1433 1 1434
mp 206 1435 434
subst 709 1 0 434 718
mp 460 1436 1437
intro 1438
mp 178 1432 1439
intro 1440
gen 1441
mp 208 1431 1442
intro 1443
= 155 17
imp 1445 89
all 1446
imp 1447 89
spec 167 5 434
= 240 17
imp 1450 89
all 1451
imp 1452 89
imp 103 1003
imp 1453 1454
= 217 17
imp 1456 89
all 1457
imp 1458 89
imp 103 760
imp 1459 1460
all 1461
spec 120 6 434
spec 1462 1 1463
spec 1455 5 1464
imp 263 1003
imp 116 1466
spec 196 5 434
spec 1467 1 1468
mp 103 1469 434
mp 173 1470 434
mp 172 1465 1471
mp 190 1472 434
mp 1448 1449 1473
intro 1474
dne 1475
intro 1476
intro 1477
gen 1478
gen 1479
mp 201 1444 1480
intro 1481
mp 178 1432 434
= 217 107
imp 1484 89
all 1485
imp 1486 89
spec 1485 1 434
+ 216 5
= 1489 1
= 1 107
= 1 128
refl 130
law 1493
subst 1492 130 17 434 1494
refl 17
law 1496
subst 1491 17 130 1495 1497
= 1489 123
= 1 17
refl 5
law 1501
subst 1500 5 179 434 1502
+ 1 107
+ 51 1504
+ 107 179
+ 122 6
= 1 1507
= 1507 1
+ 107 202
+ 51 5
+ 122 1511
= 1512 1
+ 51 108
+ 122 5
+ 51 1515
= 1516 202
= 123 956
spec 15 107 434
spec 1518 1 1519
refl 1514
law 1521
subst 1517 108 1504 1520 1522
+ 122 202
+ 51 123
= 1524 1525
+ 218 8
+ 5 814
= 1527 1528
all 1529
spec 34 107 434
spec 1530 51 1531
spec 1526 1 1532
subst 1513 1514 1505 1523 1533
= 1507 123
= 6 1
+ 1 51
spec 15 1 434
spec 14 51 1538
+ 5 51
= 1 1540
= 1540 1
+ 1 0
s 1543
+ 5 0
s 1545
= 1546 179
add0 1
law 1548
refl 1544
law 1550
subst 1547 1543 1 1549 1551
addS 1 0
law 1553
subst 1542 1544 179 1552 1554
refl 1537
law 1556
subst 1541 1537 179 1555 1557
subst 1536 1537 202 1539 1558
refl 1506
law 1560
subst 1535 179 202 1559 1561
subst 1509 1510 1505 1534 1562
subst 1508 1506 1505 1563 1561
+ 51 107
+ 1565 1
+ 51 122
+ 1567 5
= 1568 1
+ 1567 1
= 1570 1525
+ 1511 1
+ 51 8
= 1572 1573
all 1574
spec 23 51 434
spec 1575 107 1576
spec 1571 1 1577
subst 1569 1514 1505 1523 1578
= 1489 13
= 216 1
+ 107 51
spec 1518 51 1519
+ 122 51
= 1 1584
= 1584 1
+ 107 0
s 1587
+ 122 0
s 1589
= 1590 179
add0 107
law 1592
refl 1588
law 1594
subst 1591 1587 107 1593 1595
addS 107 0
law 1597
subst 1586 1588 239 1596 1598
refl 1582
law 1600
subst 1585 1582 239 1599 1601
subst 1581 1582 1565 1583 1602
refl 240
law 1604
subst 1580 239 1565 1603 1605
subst 1490 1566 1505 1579 1606
subst 1490 1505 1506 1564 1607
subst 1499 179 5 1503 1608
subst 1490 130 17 1498 1609
mp 1450 1488 1610
intro 1611
mp 1487 434 1612
intro 1613
gen 1614
mp 182 1483 1615
intro 1616
dne 1617
mp 1453 434 1618
intro 1619
= 107 108
= 1 1587
+ 17 0
add0 17
law 1624
refl 1623
law 1626
subst 1622 1623 17 1625 1627
subst 1621 0 1 1437 1628
subst 569 25 5 434 1629
mp 37 434 1630
intro 1631
dne 1632
mp 1453 434 1633
intro 1634
mp 178 1620 1635
intro 1636
dne 1637
mp 1453 434 1638
intro 1639
gen 1640
mp 102 434 1641
intro 1642
dne 1643
intro 1644
intro 1645
gen 1646
gen 1647
mp 197 1482 1648
intro 1649
imp 172 89
= 8 154
imp 1652 89
all 1653
imp 1654 89
imp 1651 1655
all 1656
imp 192 1657
all 1658
imp 97 89
= 8 0
imp 1661 89
all 1662
imp 1663 89
imp 1660 1664
all 1665
ind 192
spec 97 1 434
mp 97 434 1668
intro 1669
dne 1670
intro 1671
gen 1672
mp 1666 1667 1673
= 25 239
imp 1675 89
all 1676
imp 1677 89
= 8 216
imp 1679 89
all 1680
imp 1681 89
spec 161 1 434
spec 160 17 1683
= 123 5
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1689 845
spec 1690 1 434
imp 1688 797
spec 161 17 434
spec 1692 1 1693
mp 116 1694 434
subst 760 179 5 1503 1695
mp 1453 434 1696
intro 1697
mp 1409 1691 1698
mp 1413 1684 1699
subst 1682 179 5 1503 1700
mp 1678 434 1701
intro 1702
gen 1703
mp 182 1483 1704
intro 1705
dne 1706
mp 1655 434 1707
intro 1708
= 8 239
imp 1710 89
all 1711
imp 1712 89
spec 97 6 434
subst 1713 0 1 1437 1714
mp 1655 434 1715
intro 1716
mp 178 1709 1717
intro 1718
dne 1719
intro 1720
gen 1721
intro 1722
gen 1723
mp 1659 1674 1724
mp 193 1650 1725
intro 1726
= 179 0
imp 1728 89
= 6 179
imp 1730 89
all 1731
imp 1732 89
imp 1729 1733
imp 184 1734
all 1735
= 0 0
imp 1737 89
= 0 179
imp 1739 89
all 1740
imp 1741 89
imp 1738 1742
ind 184
mp 1737 434 469
intro 1745
dne 1746
intro 1747
mp 1743 1744 1748
= 179 179
spec 1731 1 434
refl 179
law 1752
mp 1750 1751 1753
intro 1754
intro 1755
intro 1756
gen 1757
mp 1736 1749 1758
mp 185 1727 1759
intro 1760
mp 172 1465 434
spec 105 1 434
spec 104 5 1763
subst 1500 5 1 434 1502
mp 709 1764 1765
mp 190 1762 1766
mp 1448 1449 1767
intro 1768
intro 1769
gen 1770
gen 1771
mp 176 1761 1772
intro 1773
nz 1
law 1775
+ 5 179
= 1777 1545
+ 1 6
= 1779 1543
= 6 0
imp 1780 1781
+ 1 154
= 1783 13
= 154 5
imp 1784 1785
all 1786
spec 46 179 434
spec 1787 0 1788
spec 1782 5 1789
+ 17 6
= 1791 1
+ 154 5
= 1793 1
= 1 1623
add0 5
law 1796
refl 1545
law 1798
subst 1795 1545 5 1797 1799
subst 1794 5 1545 1800 434
+ 51 13
= 1 1793
+ 51 17
+ 1804 5
= 1805 1
+ 51 18
= 1807 202
= 25 42
spec 15 5 434
spec 1809 1 1810
refl 1573
law 1812
subst 1808 8 13 1811 1813
+ 1804 1
+ 51 25
= 1815 1816
spec 1575 5 1576
spec 1817 1 1818
subst 1806 1573 1802 1814 1819
= 1793 13
= 154 1
spec 1809 51 1810
+ 17 51
= 1 1824
= 1824 1
s 1623
= 1827 179
refl 1546
law 1829
subst 1828 1545 5 1797 1830
addS 5 0
law 1832
subst 1826 1546 6 1831 1833
refl 1540
law 1835
subst 1825 1540 6 1834 1836
subst 1822 1540 1511 1823 1837
refl 7
law 1839
subst 1821 6 1511 1838 1840
subst 1794 1572 1802 1820 1841
subst 1803 7 1802 1842 1840
+ 5 202
+ 17 1511
= 1845 1
+ 17 202
= 1847 1816
+ 107 8
+ 5 108
= 1849 1850
all 1851
spec 34 5 434
spec 1852 51 1853
spec 1848 1 1854
subst 1846 1573 1802 1814 1855
= 1791 25
refl 1777
law 1858
subst 1857 179 202 1559 1859
subst 1792 1844 1802 1856 1860
subst 1792 1802 7 1843 1861
subst 1792 7 1545 1801 1862
mp 1778 1790 1863
mp 1728 1776 1864
mp 89 434 1865
intro 1866
gen 1867
mp 165 434 1868
intro 1869
dne 1870
intro 1871
gen 1872
mp 168 1774 1873
intro 1874
spec 834 1 434
+ 239 5
= 1877 179
= 1 130
refl 25
law 1880
subst 1879 25 5 434 1881
subst 1500 5 25 1882 1502
= 1877 1
+ 51 42
s 25
s 130
= 1 1887
= 1887 1
+ 42 51
+ 5 107
+ 1891 51
= 1892 1
+ 1 1804
= 1844 1573
spec 34 1 434
spec 33 51 1896
spec 1895 17 1897
+ 1 1824
+ 5 1582
= 1900 8
= 108 1504
spec 15 17 434
spec 1902 51 1903
refl 1899
law 1905
subst 1901 1824 1804 1904 1906
+ 1891 1
= 1908 1850
spec 23 1 434
spec 22 17 1910
spec 1909 51 1911
subst 1893 1899 1894 1907 1912
subst 1893 1894 1885 1898 1913
s 42
= 1 1892
+ 42 0
s 1917
+ 1891 0
s 1919
= 1920 179
add0 42
law 1922
refl 1918
law 1924
subst 1921 1917 42 1923 1925
addS 42 0
law 1927
subst 1893 1918 1915 1926 1928
refl 1890
law 1930
subst 1916 1890 1915 1929 1931
= 1887 179
spec 1902 1 1903
refl 1886
law 1935
subst 1933 25 42 1934 1936
subst 1889 1915 1890 1932 1937
subst 1889 1890 1885 1914 1938
subst 1888 1886 1885 1939 1936
+ 1565 5
= 1941 1
+ 51 130
= 1943 202
refl 1816
law 1945
subst 1944 25 42 1934 1946
= 1566 1514
spec 1575 17 1576
spec 1948 1 1949
subst 1942 1816 1885 1947 1950
= 1877 13
= 239 1
= 1 1582
= 1582 1
= 1588 179
refl 1827
law 1957
subst 1956 1623 17 1625 1958
addS 17 0
law 1960
subst 1955 1827 154 1959 1961
refl 1824
law 1963
subst 1954 1824 154 1962 1964
subst 1953 1824 1804 1904 1965
refl 155
law 1967
subst 1952 154 1804 1966 1968
subst 1884 1815 1885 1951 1969
subst 1884 1885 1886 1940 1970
subst 1878 25 5 1883 1971
mp 156 1876 1972
intro 1973
mp 836 434 1974
intro 1975
gen 1976
mp 102 434 1977
intro 1978
dne 1979
intro 1980
gen 1981
gen 1982
mp 162 1875 1983
intro 1984
= 537 141
imp 1986 89
all 1987
imp 1988 89
* 407 122
+ 1990 1
= 1991 536
imp 1992 89
all 1993
imp 1994 89
* 5 107
* 122 1
+ 1996 1997
+ 536 1998
= 1999 141
spec 1993 1998 434
* 17 122
+ 2002 64
+ 1990 2003
= 2004 1004
+ 218 5
+ 407 17
= 1 2007
refl 2006
law 2009
subst 2008 2006 122 434 2010
subst 969 122 2006 2011 971
* 2007 5
+ 2002 2013
+ 1990 2014
* 2007 1
= 2015 2016
= 1 1515
refl 108
law 2019
subst 2018 108 17 434 2020
subst 1491 17 108 2021 1497
= 2015 1
* 107 218
+ 1996 2024
+ 1033 2025
+ 64 2026
* 2006 108
* 2007 1515
= 1 2029
= 2029 1
+ 5 218
* 2032 1504
+ 17 407
+ 5 122
* 2034 2035
= 2036 1
+ 64 1996
+ 1033 2024
+ 2038 2039
* 5 17
+ 2041 2002
* 5 407
* 122 407
+ 2043 2044
+ 2042 2045
= 2046 1
+ 1996 2039
+ 64 2048
+ 2002 2045
+ 2041 2050
+ 2041 1
= 2051 2052
+ 2043 1
+ 2002 2054
+ 2002 1
+ 2043 2056
= 2055 2057
+ 2024 8
+ 2024 1
+ 5 2060
= 2059 2061
all 2062
spec 34 1996 434
spec 2063 1033 2064
spec 2058 2024 2065
refl 2049
law 2067
subst 2053 2048 2026 2066 2068
+ 2042 1
+ 2041 2056
= 2070 2071
* 17 107
+ 2073 5
+ 2074 1
+ 2073 8
= 2075 2076
all 2077
spec 23 64 434
spec 2078 1996 2079
spec 2072 2039 2080
subst 2047 2049 2027 2069 2081
* 5 1504
* 218 1504
+ 2083 2084
* 17 2035
* 407 2035
+ 2086 2087
= 2088 1
+ 2038 2084
+ 2042 2087
= 2091 2070
= 2087 1
* 218 1
+ 2094 536
+ 562 1990
= 2096 1
+ 1033 536
+ 2043 1990
= 2099 2054
* 407 1
* 1 407
= 2101 2102
spec 66 218 434
spec 2103 107 2104
refl 2098
law 2106
subst 2100 536 2024 2105 2107
+ 1 1990
= 2096 2109
spec 2103 1 2104
refl 2095
law 2112
subst 2110 2094 1033 2111 2113
subst 2097 2098 2039 2108 2114
* 407 8
+ 562 2101
= 2116 2117
* 547 8
* 547 1
+ 591 2120
= 2119 2121
all 2122
spec 74 218 434
spec 2123 1 2124
spec 2118 107 2125
subst 2093 2095 2039 2115 2126
refl 2090
law 2128
subst 2092 2084 2039 2127 2129
+ 1 2087
= 2088 2131
= 2086 1
+ 59 1996
+ 69 2002
+ 1 2002
= 2135 2136
* 1 17
= 70 2138
spec 66 5 434
spec 2139 1 2140
refl 2134
law 2142
subst 2137 59 64 2141 2143
* 107 8
* 107 1
+ 143 2146
= 2145 2147
all 2148
spec 74 5 434
spec 2149 1 2150
spec 72 107 2151
subst 2133 2134 2038 2144 2152
refl 2085
law 2154
subst 2132 2083 2038 2153 2155
subst 2089 2090 2040 2130 2156
* 2034 1
+ 70 2101
= 2158 2159
* 130 1
+ 2146 59
= 2161 2162
all 2163
spec 80 5 434
spec 2164 218 2165
spec 2160 1504 2166
subst 2037 2085 2040 2157 2167
subst 2037 2040 2027 2082 2168
* 2032 108
* 2034 1515
= 2171 2158
refl 2170
law 2173
subst 2172 108 1504 1520 2174
* 1 1515
= 2029 2176
+ 1 407
= 819 2178
spec 15 218 434
spec 2179 5 2180
refl 2028
law 2182
subst 2177 2006 2032 2181 2183
subst 2031 2170 2033 2175 2184
subst 2031 2033 2027 2169 2185
subst 2030 2028 2027 2186 2183
+ 1033 1996
+ 64 2188
+ 2024 2189
+ 2043 2002
+ 2041 2191
+ 2044 2192
= 2193 1
+ 2024 2188
+ 64 2195
+ 2044 2191
+ 2041 2197
= 2198 2052
= 2197 1
+ 2024 1996
+ 1033 2201
+ 2044 2002
+ 2043 2203
= 2204 2054
+ 2044 1
+ 1 2044
= 2206 2207
spec 15 2024 434
spec 2208 1996 2209
refl 2202
law 2211
subst 2205 2201 2025 2210 2212
+ 2044 2054
+ 2043 2206
= 2214 2215
* 218 547
+ 2217 8
+ 2217 1
+ 5 2219
= 2218 2220
all 2221
spec 34 2024 434
spec 2222 1033 2223
spec 2216 1996 2224
subst 2200 2202 2026 2213 2225
refl 2196
law 2227
subst 2199 2195 2026 2226 2228
+ 2044 2052
+ 2041 2206
= 2230 2231
spec 2222 64 2223
spec 2232 2188 2233
subst 2194 2196 2027 2229 2234
* 2006 1
+ 1996 2236
+ 2024 2237
+ 2044 2014
= 2239 2206
= 2014 1
+ 64 1033
+ 1996 2242
+ 2041 2043
+ 2002 2244
= 2245 1
+ 1996 1033
+ 64 2247
+ 2002 2043
+ 2041 2249
= 2250 2052
= 2056 2136
spec 15 1996 434
spec 2252 1033 2253
refl 2248
law 2255
subst 2251 2247 2188 2254 2256
+ 2002 2052
= 2258 2071
spec 2063 64 2064
spec 2259 1033 2260
subst 2246 2248 2189 2257 2261
= 2014 2056
= 2013 1
* 2032 1
* 2034 5
= 2266 1
+ 59 2094
+ 69 562
= 2269 1
+ 64 2094
+ 2041 562
= 2272 2052
refl 2271
law 2274
subst 2273 2094 1033 2111 2275
+ 1 562
= 2269 2277
refl 2268
law 2279
subst 2278 59 64 2141 2280
subst 2270 2271 2242 2276 2281
spec 2160 1 2166
subst 2267 2268 2242 2282 2283
= 2013 64
refl 2236
law 2286
subst 2285 2006 2032 2181 2287
subst 2264 2265 2242 2284 2288
refl 2237
law 2290
subst 2263 2236 2242 2289 2291
subst 2241 2243 2189 2262 2292
refl 2238
law 2294
subst 2240 2237 2189 2293 2295
+ 1 2014
= 2015 2297
+ 536 2237
refl 2299
law 2300
subst 2298 536 2024 2105 2301
subst 2023 2238 2190 2296 2302
subst 2023 2190 2027 2235 2303
subst 2023 2027 2028 2187 2304
subst 2017 108 17 2022 2305
subst 2005 2006 122 2012 2306
mp 2000 2001 2307
intro 2308
mp 1995 434 2309
intro 2310
gen 2311
mp 111 434 2312
intro 2313
dne 2314
mp 1989 434 2315
intro 2316
gen 2317
mp 126 434 2318
intro 2319
dne 2320
intro 2321
intro 2322
gen 2323
gen 2324
gen 2325
gen 2326
mp 153 1985 2327
intro 2328
+ 218 107
+ 2330 1
= 2331 128
imp 2332 89
all 2333
imp 2334 89
+ 407 122
+ 2336 1
= 2337 2330
imp 2338 89
all 2339
imp 2340 89
+ 2330 8
= 2342 128
spec 2339 8 434
+ 2336 18
= 2345 1504
+ 2007 1
= 2345 2347
= 2345 1
+ 107 218
+ 5 2350
+ 1 2351
+ 2006 108
+ 2007 1515
= 1 2354
= 2354 1
+ 2032 1504
+ 2034 2035
= 2358 1
+ 1 2350
+ 5 2360
spec 1852 1 1853
spec 32 2350 2362
+ 218 1504
+ 5 2364
+ 407 2035
+ 17 2366
= 2367 25
= 2366 1
+ 1 2330
+ 5 2336
= 2371 8
spec 2179 107 2180
refl 2370
law 2374
subst 2372 2330 2350 2373 2375
+ 407 8
+ 5 819
= 2377 2378
+ 547 8
+ 547 1
+ 5 2381
= 2380 2382
all 2383
spec 34 218 434
spec 2384 1 2385
spec 2379 107 2386
subst 2369 2370 2360 2376 2387
refl 2365
law 2389
subst 2368 2364 2360 2388 2390
+ 2034 1
+ 17 819
= 2392 2393
+ 130 1
= 2395 1849
all 2396
spec 23 5 434
spec 2397 218 2398
spec 2394 1504 2399
subst 2359 2365 2361 2391 2400
subst 2359 2361 2352 2363 2401
+ 2032 108
+ 2034 1515
= 2404 2392
refl 2403
law 2406
subst 2405 108 1504 1520 2407
+ 1 1515
= 2354 2409
refl 2353
law 2411
subst 2410 2006 2032 2181 2412
subst 2356 2403 2357 2408 2413
subst 2356 2357 2352 2402 2414
subst 2355 2353 2352 2415 2412
+ 2350 13
+ 122 407
+ 5 17
+ 2418 2419
= 2420 1
+ 1 2032
+ 107 2422
+ 5 2034
+ 122 2424
= 2425 1
+ 107 2032
+ 1 2427
+ 122 2034
+ 5 2429
= 2430 8
+ 122 25
+ 17 123
= 2432 2433
spec 1530 5 1531
spec 2434 218 2435
refl 2428
law 2437
subst 2431 2427 2351 2436 2438
+ 122 8
+ 5 123
= 2440 2441
spec 1530 1 1531
spec 2442 2032 2443
subst 2426 2428 2352 2439 2444
+ 218 13
+ 107 2446
+ 407 2419
+ 122 2448
= 2449 123
= 2448 1
+ 1 2006
+ 5 2007
= 2453 8
refl 2452
law 2455
subst 2454 2006 2032 2181 2456
spec 2379 5 2386
subst 2451 2452 2422 2457 2458
refl 2447
law 2460
subst 2450 2446 2422 2459 2461
+ 2418 1
+ 122 819
= 2463 2464
+ 2006 1
= 2466 1527
all 2467
spec 23 107 434
spec 2468 218 2469
spec 2465 13 2470
subst 2421 2447 2423 2462 2471
subst 2421 2423 2352 2445 2472
+ 2350 8
+ 2418 18
= 2475 2463
refl 2474
law 2477
subst 2476 8 13 1811 2478
+ 1 18
= 2345 2480
refl 2342
law 2482
subst 2481 2330 2350 2373 2483
subst 2349 2474 2417 2479 2484
subst 2349 2417 2352 2473 2485
subst 2349 2352 2353 2416 2486
subst 2348 108 17 2022 2487
subst 2346 2006 122 2012 2488
mp 2343 2344 2489
intro 2490
mp 2341 434 2491
intro 2492
gen 2493
mp 111 434 2494
intro 2495
dne 2496
mp 2335 434 2497
intro 2498
gen 2499
mp 126 434 2500
intro 2501
dne 2502
intro 2503
intro 2504
gen 2505
gen 2506
gen 2507
gen 2508
mp 140 2329 2509
intro 2510
= 123 17
imp 2512 89
all 2513
imp 2514 89
= 2440 17
spec 816 8 434
+ 218 18
= 2518 1
= 2518 13
= 1 122
+ 218 17
= 1 2522
refl 1515
law 2524
subst 2523 1515 107 434 2525
refl 107
law 2527
subst 2521 107 1515 2526 2528
+ 1 2035
+ 1515 1
+ 2522 5
= 1 2532
= 2532 1
+ 2035 1
+ 17 218
+ 2536 5
= 2537 1
+ 5 956
spec 32 122 2362
+ 17 2006
= 2541 25
= 814 959
spec 15 122 434
spec 2543 1 2544
refl 2441
law 2546
subst 2542 123 956 2545 2547
+ 2536 1
+ 17 814
= 2549 2550
spec 2397 122 2398
spec 2551 1 2552
subst 2538 2441 2539 2548 2553
subst 2538 2539 2530 2540 2554
= 2532 13
spec 2543 5 2544
refl 2531
law 2558
subst 2556 1515 2035 2557 2559
subst 2534 2535 2530 2555 2560
subst 2533 2531 2530 2561 2559
+ 122 13
+ 218 2419
= 2564 1
+ 5 2522
= 2566 8
refl 2409
law 2568
subst 2567 1515 2035 2557 2569
all 2379
spec 34 122 434
spec 2571 1 2572
spec 1529 5 2573
subst 2565 2409 2530 2570 2574
= 2518 814
refl 2440
law 2577
subst 2576 8 13 1811 2578
subst 2519 2563 2530 2575 2579
subst 2519 2530 2531 2562 2580
subst 2520 1515 107 2529 2581
subst 2519 108 17 2022 2582
mp 2516 2517 2583
intro 2584
mp 818 434 2585
intro 2586
gen 2587
mp 111 434 2588
intro 2589
dne 2590
mp 2515 434 2591
intro 2592
gen 2593
mp 111 434 2594
intro 2595
dne 2596
intro 2597
intro 2598
gen 2599
gen 2600
gen 2601
mp 121 2511 2602
intro 2603
= 1545 1
spec 101 0 434
= 1623 1
subst 2607 5 1 434 1797
mp 2605 2606 2608
intro 2609
intro 2610
gen 2611
gen 2612
mp 106 2604 2613
intro 2614
spec 95 1 434
spec 3 1 434
mp 3 2616 2617
intro 2618
gen 2619
mp 98 2615 2620
intro 2621
= 1543 1
spec 90 0 434
mp 2623 2624 1549
intro 2625
gen 2626
mp 93 2622 2627
intro 2628
* 69 179
* 5 179
* 17 2631
= 2630 2632
imp 84 2633
all 2634
* 59 0
* 1 0
* 5 2637
= 2636 2638
ind 84
* 69 0
= 2641 1
* 5 0
* 17 0
= 2644 70
= 1 2643
mul0 1
law 2647
refl 2637
law 2649
subst 2646 2637 0 2648 2650
refl 2643
law 2652
subst 2645 0 2637 2651 2653
= 1 2644
mul0 5
law 2656
subst 2655 2643 0 2657 2653
subst 460 2643 2638 2654 2658
mul0 59
law 2660
subst 2642 0 2638 2659 2661
mp 2639 2640 2662
* 285 6
= 2664 1
+ 82 69
* 285 5
+ 2667 285
= 2668 1
+ 83 69
* 107 69
+ 2671 285
= 2672 1
+ 59 5
* 17 2674
+ 69 17
* 107 2676
= 2677 2146
* 17 6
= 1 2679
mulS 5 1
law 2681
refl 2631
law 2683
subst 2680 2631 2674 2682 2684
refl 2675
law 2686
subst 2678 2674 2631 2685 2687
= 1 2677
+ 69 1
* 107 2690
+ 2671 2146
= 2691 2692
* 122 8
+ 255 1997
= 2694 2695
all 2696
spec 74 17 434
spec 2697 59 2698
spec 2693 5 2699
subst 2689 2675 2670 2700 2687
subst 2673 2675 2632 2688 2701
+ 1 285
= 2668 2703
refl 2666
law 2705
subst 2704 82 83 434 2706
subst 2669 2670 2632 2702 2707
mulS 69 1
law 2709
subst 2665 2666 2632 2708 2710
intro 2711
gen 2712
mp 2635 2663 2713
gen 2714
gen 2715
mp 87 2629 2716
intro 2717
+ 107 17
* 2719 5
= 2720 1
* 1 18
* 5 2719
= 2723 1
+ 2138 64
+ 1996 2041
= 2726 1
+ 70 64
+ 143 2041
= 2729 299
spec 66 1 434
spec 65 5 2731
refl 2728
law 2733
subst 2730 64 59 2732 2734
+ 1 2041
= 2726 2736
spec 65 17 2731
refl 2725
law 2739
subst 2737 2138 70 2738 2740
subst 2727 2728 77 2735 2741
* 5 108
+ 1996 59
= 2743 2744
spec 74 1 434
spec 73 17 2746
spec 2745 5 2747
subst 2724 2725 77 2742 2748
* 2719 1
* 1 2719
= 2750 2751
spec 66 18 434
spec 2752 1 2753
subst 2721 2722 77 2749 2754
gen 2755
gen 2756
gen 2757
mp 81 2718 2758
intro 2759
* 17 1777
* 17 179
+ 69 2762
= 2761 2763
imp 72 2764
all 2765
* 5 1543
+ 59 2643
= 2767 2768
ind 72
* 17 1545
= 2771 1
= 69 1
+ 59 0
+ 69 0
= 2775 2690
refl 2774
law 2777
subst 2776 0 2643 2658 2778
= 1 2775
add0 59
law 2781
subst 2780 2774 59 2782 2778
subst 2773 2774 2768 2779 2783
= 2771 70
refl 2767
law 2786
subst 2785 1543 1 1549 2787
subst 2772 59 2768 2784 2788
mp 2769 2770 2789
* 107 1791
= 2791 1
* 17 9
s 18
* 107 2794
= 2795 1
+ 68 17
* 107 18
+ 2798 107
= 2799 1
+ 71 17
+ 285 143
+ 2802 107
= 2803 1
+ 70 17
+ 69 2805
+ 143 107
+ 285 2807
= 2808 286
* 107 6
= 1 2810
mulS 17 1
law 2812
refl 2762
law 2814
subst 2811 2762 2805 2813 2815
refl 2806
law 2817
subst 2809 2805 2762 2816 2818
+ 2802 1
+ 285 299
= 2820 2821
+ 517 1
+ 245 8
= 2823 2824
all 2825
spec 23 69 434
spec 2826 70 2827
spec 2822 17 2828
subst 2804 2806 2763 2819 2829
= 2799 1504
refl 2797
law 2832
subst 2831 68 71 434 2833
subst 2800 2801 2763 2830 2834
mulS 17 8
law 2836
subst 2796 2797 2763 2835 2837
= 2791 2146
addS 5 1
law 2840
refl 2761
law 2842
subst 2839 1777 9 2841 2843
subst 2792 2793 2763 2838 2844
intro 2845
gen 2846
mp 2766 2790 2847
gen 2848
gen 2849
mp 75 2760 2850
intro 2851
* 179 5
= 2631 2853
imp 65 2854
all 2855
= 2637 48
ind 65
= 2643 1
* 0 5
= 1 2860
spec 49 1 434
refl 48
law 2863
subst 2861 48 0 2862 2864
subst 2859 0 48 2865 2648
mp 2857 2858 2866
= 2679 1
= 2676 1
+ 64 5
* 6 17
= 1 2871
spec 62 1 434
spec 61 5 2873
refl 2853
law 2875
subst 2872 2853 2870 2874 2876
= 2676 42
refl 2674
law 2879
subst 2878 59 64 434 2880
subst 2869 2870 2853 2877 2881
subst 2868 2674 2853 2882 2682
intro 2883
gen 2884
mp 2856 2867 2885
gen 2886
mp 67 2852 2887
intro 2888
* 6 179
+ 2631 179
= 2890 2891
imp 61 2892
all 2893
* 179 0
+ 2637 0
= 2895 2896
ind 61
* 6 0
= 2899 1
+ 2643 0
= 1 2901
add0 2637
law 2903
refl 2896
law 2905
subst 2902 2896 2637 2904 2906
subst 460 2637 2896 2907 2651
mul0 179
law 2909
subst 2900 0 2896 2908 2910
mp 2897 2898 2911
* 154 6
= 2913 1
+ 58 6
+ 853 154
= 2916 1
+ 60 6
+ 69 5
+ 2919 154
= 2920 1
+ 60 5
s 2922
+ 2919 17
s 2924
= 2925 1
+ 2674 1
s 2927
+ 2676 5
s 2929
= 2930 1
+ 2674 179
+ 2676 6
= 2933 1779
refl 2932
law 2935
subst 2934 2674 2631 2685 2936
= 1 2933
addS 2674 1
law 2939
subst 2938 2932 2928 2940 2936
subst 2931 2932 2891 2937 2941
= 2925 179
+ 2919 1
+ 2690 5
= 2944 2945
+ 285 5
+ 2947 1
+ 286 5
= 2948 2949
all 2950
spec 29 59 434
spec 2951 1 2952
spec 2946 5 2953
refl 2923
law 2955
subst 2943 2922 2927 2954 2956
subst 2926 2928 2891 2942 2957
addS 60 5
law 2959
subst 2921 2923 2891 2958 2960
= 2916 1783
refl 2915
law 2963
subst 2962 58 60 434 2964
subst 2917 2918 2891 2961 2965
mulS 6 1
law 2967
subst 2914 2915 2891 2966 2968
intro 2969
gen 2970
mp 2894 2912 2971
gen 2972
mp 63 2889 2973
intro 2974
* 51 179
= 2976 179
imp 56 2977
all 2978
* 51 0
= 2980 0
ind 56
mul0 51
law 2983
mp 2981 2982 2984
* 51 6
= 2986 1
+ 55 51
* 51 5
+ 2989 51
= 2990 1
+ 55 0
s 2992
+ 2989 0
s 2994
= 2995 1
s 55
s 2989
= 2998 179
refl 2997
law 3000
subst 2999 55 1 434 3001
= 2995 179
add0 55
law 3004
refl 2993
law 3006
subst 3003 2992 55 3005 3007
subst 2996 2997 179 3002 3008
addS 55 0
law 3010
subst 2991 2993 179 3009 3011
mulS 51 1
law 3013
subst 2987 2988 179 3012 3014
intro 3015
gen 3016
mp 2979 2985 3017
mp 57 2975 3018
intro 3019
* 5 51
= 3021 1
+ 2637 1
+ 2643 5
= 3024 1
= 3024 13
refl 3023
law 3027
subst 3026 2637 0 2648 3028
subst 3025 2 1 2617 3029
mulS 1 0
law 3031
subst 3022 3023 1 3030 3032
gen 3033
mp 54 3020 3034
intro 3035
* 0 179
= 3037 0
imp 49 3038
all 3039
* 0 0
= 3041 0
ind 49
mul0 0
law 3044
mp 3042 3043 3045
* 0 6
= 3047 1
+ 48 0
+ 2860 0
= 3050 1
add0 48
law 3052
subst 3051 48 0 434 3053
mulS 0 1
law 3055
subst 3048 3049 0 3054 3056
intro 3057
gen 3058
mp 3040 3046 3059
mp 50 3036 3060
intro 3061
= 108 25
imp 3063 511
= 123 8
= 122 5
imp 3065 3066
all 3067
spec 40 17 434
spec 3068 5 3069
spec 3064 1 3070
= 130 1
= 1891 1
spec 14 5 1538
subst 3073 13 8 3074 434
subst 3072 42 8 3075 1934
mp 36 3071 3076
intro 3077
gen 3078
gen 3079
gen 3080
mp 47 3062 3081
intro 3082
+ 17 179
= 3084 1777
imp 3085 37
imp 38 3086
all 3087
= 1545 1543
imp 3089 99
ind 38
subst 2607 1543 1 1549 434
subst 262 1545 1 3092 1800
intro 3093
mp 3090 3091 3094
= 1886 9
inj 25 8
law 3097
+ 107 6
= 3099 1
subst 3100 1777 9 2841 434
= 1 3099
addS 17 1
law 3103
refl 3084
law 3105
subst 3102 3084 1886 3104 3106
subst 1889 3084 9 3101 3107
mp 3096 3098 3108
mp 36 434 3109
intro 3110
intro 3111
gen 3112
mp 3088 3095 3113
gen 3114
gen 3115
mp 41 3083 3116
intro 3117
+ 107 18
= 3119 1
+ 2719 5
= 3121 1
+ 2419 1
+ 17 107
+ 3124 1
+ 17 108
= 3125 3126
spec 2397 17 2398
spec 3127 1 3128
= 3121 13
spec 1902 5 1903
refl 19
law 3132
subst 3130 18 2419 3131 3133
subst 3122 3123 31 3129 3134
= 1 3121
+ 2719 1
+ 107 25
= 3137 3138
= 2531 2440
all 3140
spec 23 17 434
spec 3141 5 3142
spec 3139 1 3143
subst 3136 19 20 3144 3133
subst 3120 19 31 3135 3145
gen 3146
gen 3147
gen 3148
mp 35 3118 3149
intro 3150
+ 17 13
+ 130 17
= 1 3153
spec 3141 1 3142
spec 2396 5 3155
refl 26
law 3157
subst 3154 26 3152 3156 3158
= 3119 108
refl 20
law 3161
subst 3160 8 13 1811 3162
subst 3120 3152 26 3159 3163
subst 3122 20 26 3164 3144
gen 3165
gen 3166
gen 3167
mp 30 3151 3168
intro 3169
+ 18 179
+ 17 1777
= 3171 3172
imp 21 3173
all 3174
+ 8 0
+ 5 1543
= 3176 3177
ind 21
+ 18 0
= 3180 1
= 18 25
= 1 1545
refl 1543
law 3184
subst 3183 1543 1 1549 3185
refl 8
law 3187
subst 3182 1 1543 3186 3188
add0 8
law 3190
subst 3181 8 3177 3189 3191
mp 3178 3179 3192
+ 2719 6
= 3194 1
s 19
s 3121
= 3197 1
s 20
s 3119
= 3200 1
+ 17 9
+ 107 2794
= 3203 108
= 1 1791
subst 3205 1777 9 2841 1859
refl 3202
law 3207
subst 3204 9 1777 3206 3208
= 1 3203
addS 17 8
law 3211
subst 3210 3202 3199 3212 3208
subst 3201 3202 3172 3209 3213
= 3197 179
refl 3196
law 3216
subst 3215 19 20 434 3217
subst 3198 3199 3172 3214 3218
addS 18 1
law 3220
subst 3195 3196 3172 3219 3221
intro 3222
gen 3223
mp 3175 3193 3224
gen 3225
gen 3226
mp 24 3170 3227
intro 3228
+ 179 5
= 1777 3230
imp 14 3231
all 3232
= 1543 2
ind 14
+ 0 5
= 1 3236
refl 2
law 3238
subst 3237 2 1 2617 3239
subst 2605 1 2 3240 1549
mp 3234 3235 3241
= 2794 1
s 13
+ 6 17
= 1 3245
spec 11 1 434
spec 10 5 3247
refl 3230
law 3249
subst 3246 3230 3244 3248 3250
= 2794 179
refl 9
law 3253
subst 3252 8 13 434 3254
subst 3243 3244 3230 3251 3255
subst 1792 9 3230 3256 2841
intro 3257
gen 3258
mp 3233 3242 3259
gen 3260
mp 16 3229 3261
intro 3262
+ 6 179
s 1777
= 3264 3265
imp 10 3266
all 3267
+ 179 0
= 3269 1544
ind 10
+ 6 0
= 3272 1
subst 1730 1 1543 3186 1753
add0 179
law 3275
subst 3273 179 1544 3274 3276
mp 3270 3271 3277
+ 154 6
= 3279 1
s 7
s 1793
= 3282 1
s 9
s 2794
= 3285 179
refl 3284
law 3287
subst 3286 9 1777 3206 3288
= 3282 179
refl 3281
law 3291
subst 3290 7 9 434 3292
subst 3283 3284 3265 3289 3293
addS 6 1
law 3295
subst 3280 3281 3265 3294 3296
intro 3297
gen 3298
mp 3268 3278 3299
gen 3300
mp 12 3263 3301
intro 3302
+ 0 179
= 3304 179
imp 3 3305
all 3306
+ 0 0
= 3308 0
ind 3
add0 0
law 3311
mp 3309 3310 3312
+ 0 6
= 3314 1
s 2
s 3236
= 3317 179
refl 3316
law 3319
subst 3318 2 1 434 3320
addS 0 1
law 3322
subst 3315 3316 179 3321 3323
intro 3324
gen 3325
mp 3307 3313 3326
mp 4 3303 3327"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n3) = n0))))) → (n1 = n2)))))) :=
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
