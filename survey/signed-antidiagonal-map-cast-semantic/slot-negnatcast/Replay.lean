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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
imp 9 9
all 10
all 11
z
= 0 13
imp 14 6
* 4 2
= 16 0
s 13
+ 18 2
= 19 0
imp 20 6
all 21
imp 22 6
+ 0 2
v n3
= 24 25
imp 26 6
all 27
imp 28 6
= 4 13
= 2 13
imp 30 31
s 4
+ 33 2
= 34 25
imp 35 6
all 36
imp 37 6
* 0 4
+ 39 2
= 40 25
imp 41 6
imp 38 42
imp 43 6
imp 44 6
all 45
imp 46 6
imp 23 47
imp 48 6
imp 32 49
imp 50 6
= 19 4
imp 52 6
all 53
imp 54 6
imp 55 6
imp 51 56
imp 57 6
imp 58 6
imp 29 59
imp 60 6
imp 61 6
imp 23 62
imp 63 6
imp 17 64
imp 15 65
all 66
all 67
all 68
+ 4 2
= 70 0
imp 71 6
all 72
imp 73 6
imp 30 6
imp 74 75
imp 55 76
all 77
all 78
v n4
= 80 13
imp 81 6
s 80
+ 83 2
= 84 0
imp 85 6
all 86
imp 87 6
* 25 0
= 89 80
= 16 80
imp 91 38
imp 90 92
imp 88 93
imp 82 94
all 95
all 96
all 97
all 98
all 99
* 2 4
= 101 0
imp 17 102
all 103
all 104
all 105
= 18 13
imp 107 107
= 19 18
imp 109 6
all 110
imp 111 6
= 34 18
imp 113 6
all 114
imp 115 6
* 18 18
+ 117 2
= 118 18
imp 119 6
imp 116 120
imp 121 6
imp 122 6
all 123
imp 124 6
imp 112 125
imp 126 6
imp 108 127
imp 128 6
= 117 18
imp 130 6
imp 129 131
imp 132 6
imp 133 6
imp 106 134
imp 135 6
imp 136 6
imp 100 137
imp 138 6
imp 139 6
imp 79 140
imp 141 6
imp 142 6
imp 69 143
imp 144 6
imp 145 6
imp 12 146
imp 147 6"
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
= 8 5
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
+ 116 17
+ 122 1
+ 101 5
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
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 7 5
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 5
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 1 0
imp 171 83
s 1
= 5 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 8 17
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 166 166
all 192
all 193
+ 51 1
= 195 5
imp 196 83
all 197
imp 198 83
= 25 69
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
= 70 5
imp 207 83
all 208
imp 209 83
imp 172 97
imp 210 211
all 212
all 213
= 7 101
imp 215 83
all 216
imp 217 83
+ 69 1
= 219 101
imp 220 83
imp 218 221
imp 222 83
= 17 0
= 5 0
imp 224 225
= 195 101
imp 227 83
all 228
imp 229 83
= 7 116
imp 231 83
all 232
imp 233 83
* 101 17
+ 235 1
= 236 116
imp 237 83
imp 234 238
imp 239 83
imp 240 83
all 241
imp 242 83
imp 230 243
imp 244 83
imp 226 245
imp 246 83
imp 223 247
all 248
all 249
all 250
all 251
imp 224 83
= 59 17
= 195 17
imp 255 83
all 256
imp 257 83
= 25 101
imp 259 83
all 260
imp 261 83
imp 225 171
imp 223 83
all 264
imp 265 83
imp 258 266
imp 267 83
imp 263 268
imp 269 83
imp 199 83
imp 270 271
imp 272 83
imp 273 83
imp 262 274
imp 275 83
imp 276 83
imp 258 277
imp 278 83
imp 254 279
imp 253 280
all 281
all 282
all 283
imp 225 83
imp 184 285
imp 199 286
all 287
all 288
= 7 17
imp 290 83
all 291
imp 292 83
imp 180 293
all 294
all 295
s 116
+ 297 1
= 298 101
imp 299 83
all 300
imp 301 83
s 135
+ 303 1
= 304 137
imp 305 83
all 306
imp 307 83
imp 97 308
imp 258 309
imp 302 310
all 311
all 312
all 313
all 314
= 116 0
imp 316 83
= 298 17
imp 318 83
all 319
imp 320 83
= 235 116
= 59 116
imp 323 218
imp 322 324
imp 321 325
imp 317 326
all 327
all 328
all 329
all 330
all 331
= 64 17
imp 254 333
all 334
all 335
all 336
= 51 0
imp 338 338
= 195 51
imp 340 83
all 341
imp 342 83
= 7 51
imp 344 83
all 345
imp 346 83
* 51 51
+ 348 1
= 349 51
imp 350 83
imp 347 351
imp 352 83
imp 353 83
all 354
imp 355 83
imp 343 356
imp 357 83
imp 339 358
imp 359 83
= 348 51
imp 361 83
imp 360 362
imp 363 83
imp 364 83
imp 337 365
imp 366 83
imp 367 83
imp 332 368
imp 369 83
imp 370 83
imp 289 371
imp 372 83
imp 373 83
imp 284 374
imp 375 83
hyp
mp 194 377 377
mp 284 377 377
mp 289 377 377
mp 332 377 377
mp 337 377 377
mp 364 382 377
intro 383
mp 367 381 384
intro 385
mp 370 380 386
intro 387
mp 373 379 388
intro 389
mp 376 378 390
intro 391
intro 392
+ 348 0
= 394 51
imp 395 83
imp 343 396
imp 397 83
imp 353 360
* 51 5
+ 400 1
= 401 51
imp 402 83
imp 347 403
imp 404 83
imp 338 225
* 51 17
+ 407 1
= 408 51
imp 409 83
imp 347 410
imp 411 83
imp 412 83
all 413
imp 414 83
imp 343 415
imp 416 83
imp 406 417
imp 418 83
imp 405 419
all 420
= 219 51
imp 422 83
imp 218 423
imp 424 83
= 236 51
imp 426 83
imp 234 427
imp 428 83
imp 429 83
all 430
imp 431 83
imp 230 432
imp 433 83
imp 226 434
imp 435 83
imp 425 436
all 437
all 438
spec 251 51 377
spec 439 51 440
spec 421 51 441
spec 399 0 442
spec 86 51 377
mp 343 377 444
= 394 1
+ 51 0
add0 51
law 448
+ 1 0
= 394 450
spec 56 51 377
refl 394
law 453
subst 451 348 51 452 454
subst 446 447 51 449 455
mp 395 445 456
intro 457
mp 398 443 458
mp 360 377 459
mp 361 460 452
intro 461
mp 364 393 462
intro 463
* 5 17
= 465 1
= 1 69
* 1 17
= 70 468
spec 66 5 377
spec 469 1 470
refl 59
law 472
subst 467 59 64 471 473
subst 466 59 17 377 474
intro 475
gen 476
gen 477
gen 478
mp 337 464 479
intro 480
imp 110 83
= 117 5
imp 483 83
all 484
imp 485 83
imp 486 83
imp 487 234
spec 295 17 377
spec 488 1 489
v n5
s 491
+ 492 1
= 493 491
imp 494 83
all 495
imp 496 83
spec 161 116 377
v n6
s 499
+ 500 1
= 501 5
imp 502 83
all 503
imp 504 83
= 7 235
imp 506 83
all 507
imp 508 83
= 493 101
imp 510 83
all 511
imp 512 83
= 195 116
imp 514 83
all 515
imp 516 83
* 491 116
s 518
+ 519 1
= 520 137
imp 521 83
all 522
imp 523 83
imp 486 524
imp 517 525
imp 513 526
= 501 116
imp 528 83
all 529
imp 530 83
* 499 17
s 532
+ 533 1
* 116 5
= 534 535
imp 536 83
all 537
imp 538 83
imp 97 539
imp 258 540
imp 531 541
all 542
v n7
s 544
+ 545 1
= 546 101
imp 547 83
all 548
imp 549 83
* 544 17
s 551
+ 552 1
= 553 137
imp 554 83
all 555
imp 556 83
imp 97 557
imp 258 558
imp 550 559
all 560
all 561
spec 314 101 377
spec 562 5 563
spec 543 17 564
spec 527 1 565
mp 321 566 377
= 0 17
imp 568 83
= 2 101
imp 570 83
all 571
imp 572 83
= 0 1
imp 574 83
imp 575 199
imp 91 576
spec 190 0 377
spec 577 17 578
spec 91 17 377
mp 573 579 580
= 491 1
* 116 101
= 583 1
* 101 0
mul0 101
law 586
* 116 1
* 116 0
= 588 589
= 1 101
refl 17
law 592
subst 591 17 0 377 593
refl 585
law 595
subst 590 0 17 594 596
subst 584 585 0 587 597
= 1 583
refl 235
law 600
subst 599 235 116 377 601
subst 582 235 0 598 602
mp 316 377 603
intro 604
refl 0
law 606
subst 171 0 17 377 607
mp 224 605 608
intro 609
mp 569 581 610
mp 230 567 611
mp 110 612 377
subst 509 235 116 377 613
subst 505 59 116 377 614
mp 497 498 615
intro 616
mp 482 490 617
intro 618
intro 619
intro 620
intro 621
gen 622
gen 623
gen 624
gen 625
gen 626
mp 332 481 627
intro 628
* 297 17
+ 630 1
= 631 137
imp 632 83
all 633
imp 634 83
= 304 630
imp 636 83
all 637
imp 638 83
* 491 101
s 640
+ 641 1
* 492 101
= 642 643
imp 644 83
all 645
imp 646 83
+ 643 1
= 648 5
imp 649 83
all 650
imp 651 83
= 642 5
imp 653 83
all 654
imp 655 83
imp 652 656
imp 647 657
* 499 116
s 659
+ 660 1
= 661 17
imp 662 83
all 663
imp 664 83
= 661 5
imp 666 83
all 667
imp 668 83
imp 97 669
imp 665 670
all 671
s 101
* 673 5
s 137
spec 114 675 377
spec 672 674 676
spec 658 70 677
+ 135 51
+ 679 1
= 680 630
imp 681 83
all 682
imp 683 83
= 304 679
imp 685 83
all 686
imp 687 83
+ 640 51
= 642 689
imp 690 83
all 691
imp 692 83
+ 689 1
= 694 5
imp 695 83
all 696
imp 697 83
imp 698 656
imp 693 699
+ 137 51
spec 672 701 676
spec 700 674 702
= 675 701
= 303 1
imp 705 656
spec 99 675 377
spec 706 701 707
* 5 101
+ 51 709
= 1 679
= 679 1
+ 709 51
* 17 116
+ 714 1
+ 1 714
= 715 716
spec 15 709 377
spec 717 51 718
+ 1 51
= 679 720
* 1 116
= 588 722
spec 66 101 377
spec 723 5 724
refl 701
law 726
subst 721 137 709 725 727
subst 712 713 710 719 728
subst 711 701 710 729 727
s 709
+ 714 51
= 1 732
= 732 1
+ 709 0
s 735
+ 714 0
s 737
= 738 173
add0 709
law 740
refl 736
law 742
subst 739 735 709 741 743
addS 709 0
law 745
subst 734 736 731 744 746
refl 713
law 748
subst 733 713 731 747 749
= 303 173
refl 675
law 752
subst 751 137 709 725 753
subst 705 731 713 750 754
subst 705 713 710 719 755
subst 705 710 701 730 756
mp 704 708 757
mp 688 703 758
+ 135 17
+ 760 1
= 761 630
imp 762 83
all 763
imp 764 83
= 680 760
imp 766 83
all 767
imp 768 83
+ 640 101
= 694 770
imp 771 83
all 772
imp 773 83
+ 770 1
= 775 5
imp 776 83
all 777
imp 778 83
imp 779 698
imp 774 780
+ 659 51
+ 782 1
= 783 17
imp 784 83
all 785
imp 786 83
= 783 5
imp 788 83
all 789
imp 790 83
imp 97 791
imp 787 792
all 793
+ 137 5
spec 114 701 377
spec 794 795 796
spec 781 674 797
= 136 135
imp 799 83
all 800
imp 801 83
+ 640 1
= 803 640
imp 804 83
all 805
imp 806 83
+ 640 5
= 694 808
imp 809 83
all 810
imp 811 83
imp 199 812
imp 807 813
+ 659 1
= 815 659
imp 816 83
all 817
imp 818 83
+ 659 17
+ 820 1
+ 659 5
= 821 822
imp 823 83
all 824
imp 825 83
imp 97 826
imp 819 827
all 828
* 544 491
+ 830 1
= 831 101
imp 832 83
all 833
imp 834 83
+ 830 17
+ 836 1
= 837 124
imp 838 83
all 839
imp 840 83
imp 97 841
imp 835 842
all 843
all 844
spec 133 137 377
spec 845 137 846
spec 829 51 847
spec 814 5 848
spec 86 137 377
mp 802 849 850
mp 258 851 377
mp 769 798 852
= 795 674
= 760 1
imp 855 779
spec 99 795 377
spec 856 674 857
+ 5 709
= 1 630
= 630 1
+ 51 101
* 862 5
+ 51 116
* 864 17
= 865 1
+ 400 137
+ 407 135
= 868 1
+ 5 137
+ 17 135
= 871 25
refl 870
law 873
subst 872 137 709 725 874
+ 1 135
= 868 876
spec 56 5 377
refl 867
law 879
subst 877 400 5 878 880
subst 869 870 859 875 881
* 864 1
+ 55 588
= 883 884
+ 51 5
* 886 1
+ 55 59
= 887 888
all 889
spec 80 51 377
spec 890 101 891
spec 885 5 892
subst 866 867 859 882 893
= 630 468
= 297 1
+ 101 51
+ 1 116
= 117 898
spec 15 101 377
spec 899 51 900
+ 116 51
= 1 902
= 902 1
+ 101 0
s 905
+ 116 0
s 907
= 908 173
add0 101
law 910
refl 906
law 912
subst 909 905 101 911 913
addS 101 0
law 915
subst 904 906 673 914 916
refl 897
law 918
subst 903 897 673 917 919
subst 896 897 862 901 920
refl 674
law 922
subst 895 673 862 921 923
subst 861 863 859 894 924
subst 860 674 859 925 923
+ 709 5
spec 717 5 718
= 760 42
refl 795
law 930
subst 929 137 709 725 931
subst 855 927 859 928 932
subst 855 859 674 926 933
mp 854 858 934
mp 765 853 935
mp 684 759 936
mp 639 678 937
= 493 116
imp 939 83
all 940
imp 941 83
= 648 535
imp 943 83
all 944
imp 945 83
imp 110 946
imp 942 947
= 501 491
imp 949 83
all 950
imp 951 83
* 500 17
+ 953 1
* 491 5
= 954 955
imp 956 83
all 957
imp 958 83
imp 97 959
imp 952 960
all 961
* 545 17
+ 963 1
= 964 137
imp 965 83
all 966
imp 967 83
imp 97 968
imp 550 969
all 970
all 971
spec 146 673 377
spec 972 17 973
spec 962 5 974
spec 948 1 975
mp 302 976 377
mp 97 977 377
mp 635 938 978
intro 979
intro 980
intro 981
gen 982
gen 983
gen 984
gen 985
mp 315 629 986
intro 987
= 1 5
imp 989 83
spec 190 1 377
spec 189 5 991
= 8 101
imp 993 83
all 994
imp 995 83
imp 482 996
spec 186 5 377
spec 997 1 998
mp 180 999 377
mp 184 992 1000
= 17 1
imp 1002 110
spec 99 5 377
spec 1003 1 1004
refl 1
law 1006
subst 989 1 5 377 1007
mp 93 1005 1008
mp 97 377 1009
intro 1010
mp 990 1001 1011
intro 1012
gen 1013
gen 1014
mp 296 988 1015
intro 1016
= 195 0
imp 1018 83
all 1019
imp 1020 83
spec 161 0 377
= 8 0
imp 1023 83
all 1024
imp 1025 83
imp 97 199
imp 258 1027
all 1028
spec 114 51 377
spec 1029 1 1030
spec 1028 0 1031
mp 199 1032 377
subst 97 5 0 377 377
mp 1026 1033 1034
mp 1021 1022 1035
intro 1036
intro 1037
intro 1038
gen 1039
gen 1040
mp 289 1017 1041
intro 1042
= 0 5
imp 1044 83
= 2 17
imp 1046 83
all 1047
imp 1048 83
spec 577 5 578
spec 91 5 377
mp 1049 1050 1051
= 101 1
= 69 1
spec 49 1 377
* 0 5
= 64 1056
= 1 17
refl 5
law 1059
subst 1058 5 0 377 1060
refl 48
law 1062
subst 1057 0 5 1061 1063
subst 1054 48 0 1055 1064
subst 467 59 17 377 473
subst 1053 59 0 1065 1066
mp 224 377 1067
intro 1068
subst 171 0 5 377 607
mp 225 1069 1070
intro 1071
mp 1045 1052 1072
mp 258 377 1073
= 70 101
imp 1075 83
all 1076
imp 1077 83
* 101 1
= 1079 5
imp 1080 83
all 1081
imp 1082 83
imp 172 110
imp 1083 1084
spec 213 5 377
spec 1085 17 1086
spec 1076 1 377
mp 254 1088 377
intro 1089
mp 1078 1087 1090
mp 253 1091 377
mp 262 377 1092
+ 59 0
= 1094 17
imp 1095 83
imp 258 1096
imp 1097 83
+ 137 1
= 1099 116
imp 1100 83
imp 234 1101
imp 1102 83
= 101 0
imp 1104 225
= 7 491
imp 1106 83
all 1107
imp 1108 83
= 136 491
imp 1110 83
imp 1109 1111
imp 1112 83
imp 1113 83
all 1114
imp 1115 83
imp 517 1116
imp 1117 83
imp 1105 1118
imp 1119 83
imp 1103 1120
all 1121
= 219 491
imp 1123 83
imp 218 1124
imp 1125 83
= 236 499
imp 1127 83
imp 234 1128
imp 1129 83
imp 1130 83
all 1131
imp 1132 83
imp 230 1133
imp 1134 83
imp 226 1135
imp 1136 83
imp 1126 1137
all 1138
all 1139
spec 251 17 377
spec 1140 5 1141
spec 1122 1 1142
spec 248 0 1143
+ 69 0
= 1145 1
+ 64 0
add0 64
law 1148
= 1145 450
refl 1094
law 1151
subst 1150 59 64 471 1152
subst 1146 1147 64 1149 1153
subst 1146 64 59 474 1154
subst 1146 59 17 377 1155
mp 1095 1074 1156
intro 1157
mp 1098 1144 1158
mp 270 377 1159
spec 577 1 578
spec 91 1 377
mp 91 1161 1162
* 5 0
mul0 5
law 1165
* 17 0
= 70 1167
subst 989 1 0 377 1007
refl 1164
law 1170
subst 1168 0 1 1169 1171
subst 1054 1164 0 1166 1172
subst 1053 59 0 1173 1066
mp 224 377 1174
intro 1175
subst 171 0 1 377 607
mp 171 1176 1177
intro 1178
mp 575 1163 1179
mp 199 1160 1180
intro 1181
mp 273 1093 1182
intro 1183
mp 276 1074 1184
intro 1185
intro 1186
intro 1187
gen 1188
gen 1189
gen 1190
mp 284 1043 1191
intro 1192
imp 199 575
spec 169 0 377
spec 1194 17 1195
= 195 6
imp 1197 83
all 1198
imp 1199 83
= 195 148
imp 1201 83
all 1202
imp 1203 83
imp 166 199
imp 1204 1205
spec 1029 173 1030
spec 1206 17 1207
imp 91 1200
spec 155 0 377
spec 1209 1 1210
mp 91 1211 1162
mp 1200 1208 1212
mp 218 377 377
intro 1214
intro 1215
mp 222 377 1216
intro 1217
dne 1218
mp 218 1213 1219
mp 230 1196 1220
mp 568 1221 594
intro 1222
dne 1223
intro 1224
mp 226 377 1225
spec 241 1 377
mp 223 1227 377
intro 1228
intro 1229
mp 244 1226 1230
intro 1231
intro 1232
gen 1233
gen 1234
gen 1235
gen 1236
mp 252 1193 1237
intro 1238
= 1099 17
imp 1240 83
all 1241
imp 1242 83
= 102 137
imp 1244 83
all 1245
imp 1246 83
= 117 135
imp 1248 83
all 1249
imp 1250 83
= 136 5
imp 1252 83
all 1253
imp 1254 83
imp 1255 486
imp 1251 1256
+ 491 1
= 1258 17
imp 1259 83
all 1260
imp 1261 83
= 1258 5
imp 1263 83
all 1264
imp 1265 83
imp 97 1266
imp 1262 1267
all 1268
spec 114 17 377
spec 1269 70 1270
spec 1257 5 1271
= 117 535
imp 1273 83
all 1274
imp 1275 83
imp 199 1276
spec 205 17 377
spec 1277 1 1278
mp 171 377 1177
intro 1280
mp 575 1163 1281
mp 199 1279 1282
mp 1247 1272 1283
= 137 1
imp 1285 1255
spec 99 70 377
spec 1286 5 1287
mp 207 1288 377
mp 1243 1284 1289
intro 1290
mul0 17
law 1292
= 137 1079
refl 70
law 1295
subst 1294 1 0 377 1296
subst 1285 1167 0 1293 1297
= 1 137
subst 1299 70 5 377 1296
subst 1002 70 0 1298 1300
mp 225 377 1301
intro 1302
mp 172 1291 1303
mp 106 377 1304
intro 1305
gen 1306
mp 209 377 1307
intro 1308
dne 1309
intro 1310
intro 1311
gen 1312
gen 1313
mp 214 1239 1314
intro 1315
* 17 51
+ 1317 1
= 1318 69
imp 1319 83
all 1320
imp 1321 83
= 25 1317
imp 1323 83
all 1324
imp 1325 83
* 101 51
= 102 1327
imp 1328 83
all 1329
imp 1330 83
+ 1327 1
= 1332 5
imp 1333 83
all 1334
imp 1335 83
imp 1336 110
imp 1331 1337
= 117 17
imp 1339 83
all 1340
imp 1341 83
imp 97 486
imp 1342 1343
all 1344
* 5 51
spec 114 5 377
spec 1345 1346 1347
spec 1338 59 1348
= 5 1346
spec 1003 1346 1004
= 1 1317
spec 53 5 377
refl 1346
law 1354
subst 1352 1346 5 1353 1355
mp 1350 1351 1356
mp 1326 1349 1357
= 25 17
imp 1359 83
all 1360
imp 1361 83
= 102 101
imp 1363 83
all 1364
imp 1365 83
= 1332 137
imp 1367 83
all 1368
imp 1369 83
imp 199 1370
imp 1366 1371
= 117 116
imp 1373 83
all 1374
imp 1375 83
= 136 535
imp 1377 83
all 1378
imp 1379 83
imp 97 1380
imp 1376 1381
all 1382
= 1258 101
imp 1384 83
all 1385
imp 1386 83
* 491 17
+ 1388 1
= 1389 137
imp 1390 83
all 1391
imp 1392 83
imp 97 1393
imp 1387 1394
all 1395
all 1396
spec 146 5 377
spec 1397 5 1398
spec 1383 51 1399
spec 1372 1 1400
spec 86 5 377
mp 1362 1401 1402
mp 199 1403 377
mp 1322 1358 1404
intro 1405
gen 1406
gen 1407
mp 206 1316 1408
intro 1409
intro 377
gen 1411
gen 1412
mp 194 1410 1413
intro 1414
+ 673 1
= 1416 17
imp 1417 83
all 1418
imp 1419 83
spec 178 1 377
mp 172 1421 377
spec 300 1 377
+ 297 5
= 1424 1
= 1 122
refl 124
law 1427
subst 1426 124 17 377 1428
subst 591 17 124 1429 593
= 1424 117
subst 1058 5 173 377 1060
+ 1 101
+ 51 1433
+ 101 173
+ 116 6
= 1 1436
= 1436 1
+ 101 195
+ 116 886
= 1440 1
+ 51 102
+ 116 5
+ 51 1443
= 1444 195
spec 899 1 900
refl 1442
law 1447
subst 1445 102 1433 1446 1448
+ 116 195
+ 51 117
= 1450 1451
+ 491 8
+ 5 1258
= 1453 1454
all 1455
spec 34 101 377
spec 1456 51 1457
spec 1452 1 1458
subst 1441 1442 1434 1449 1459
= 1436 117
= 6 1
spec 15 1 377
spec 14 51 1463
+ 5 51
= 1 1465
= 1465 1
s 450
+ 5 0
s 1469
= 1470 173
add0 1
law 1472
refl 1468
law 1474
subst 1471 450 1 1473 1475
addS 1 0
law 1477
subst 1467 1468 173 1476 1478
refl 720
law 1480
subst 1466 720 173 1479 1481
subst 1462 720 195 1464 1482
refl 1435
law 1484
subst 1461 173 195 1483 1485
subst 1438 1439 1434 1460 1486
subst 1437 1435 1434 1487 1485
+ 862 1
+ 864 5
= 1490 1
+ 864 1
= 1492 1451
+ 886 1
+ 51 8
= 1494 1495
all 1496
spec 23 51 377
spec 1497 101 1498
spec 1493 1 1499
subst 1491 1442 1434 1449 1500
= 1424 13
refl 1416
law 1503
subst 1502 673 862 921 1504
subst 1425 1489 1434 1501 1505
subst 1425 1434 1435 1488 1506
subst 1431 173 5 1432 1507
subst 1425 124 17 1430 1508
mp 1417 1423 1509
intro 1510
mp 302 377 1511
intro 1512
gen 1513
mp 176 1422 1514
intro 1515
dne 1516
mp 1420 377 1517
intro 1518
= 101 102
= 1 905
+ 17 0
add0 17
law 1523
refl 1522
law 1525
subst 1521 1522 17 1524 1526
subst 1520 0 1 1169 1527
subst 1053 25 5 377 1528
mp 37 377 1529
intro 1530
dne 1531
mp 1420 377 1532
intro 1533
mp 172 1519 1534
intro 1535
dne 1536
mp 1420 377 1537
intro 1538
gen 1539
mp 96 377 1540
intro 1541
dne 1542
intro 1543
intro 1544
gen 1545
gen 1546
mp 191 1415 1547
intro 1548
imp 166 83
= 8 148
imp 1551 83
all 1552
imp 1553 83
imp 1550 1554
all 1555
imp 186 1556
all 1557
imp 91 83
imp 1559 1026
all 1560
ind 186
mp 91 377 1162
intro 1563
dne 1564
intro 1565
gen 1566
mp 1561 1562 1567
= 25 673
imp 1569 83
all 1570
imp 1571 83
= 8 297
imp 1573 83
all 1574
imp 1575 83
spec 155 1 377
spec 154 17 1577
= 8 116
imp 1579 83
all 1580
imp 1581 83
imp 487 1582
spec 1583 1 377
= 298 5
imp 1585 83
all 1586
imp 1587 83
= 298 6
imp 1589 83
all 1590
imp 1591 83
imp 486 1592
spec 155 17 377
spec 1593 1 1594
mp 110 1595 377
subst 1588 173 5 1432 1596
mp 1420 377 1597
intro 1598
mp 482 1584 1599
mp 996 1578 1600
subst 1576 173 5 1432 1601
mp 1572 377 1602
intro 1603
gen 1604
mp 176 1422 1605
intro 1606
dne 1607
mp 1554 377 1608
intro 1609
= 8 673
imp 1611 83
all 1612
imp 1613 83
spec 91 6 377
subst 1614 0 1 1169 1615
mp 1554 377 1616
intro 1617
mp 172 1610 1618
intro 1619
dne 1620
intro 1621
gen 1622
intro 1623
gen 1624
mp 1558 1568 1625
mp 187 1549 1626
intro 1627
= 173 0
imp 1629 83
= 6 173
imp 1631 83
all 1632
imp 1633 83
imp 1630 1634
imp 178 1635
all 1636
= 0 0
imp 1638 83
= 0 173
imp 1640 83
all 1641
imp 1642 83
imp 1639 1643
ind 178
mp 1638 377 607
intro 1646
dne 1647
intro 1648
mp 1644 1645 1649
= 173 173
spec 1632 1 377
refl 173
law 1653
mp 1651 1652 1654
intro 1655
intro 1656
intro 1657
gen 1658
mp 1637 1650 1659
mp 179 1628 1660
intro 1661
= 149 17
imp 1663 83
all 1664
imp 1665 83
spec 161 5 377
= 1416 5
imp 1668 83
all 1669
imp 1670 83
imp 97 1671
imp 1420 1672
imp 97 1588
imp 321 1674
all 1675
spec 114 6 377
spec 1676 1 1677
spec 1673 5 1678
mp 166 1679 377
spec 99 1 377
spec 98 5 1681
subst 1058 5 1 377 1060
mp 989 1682 1683
mp 184 1680 1684
mp 1666 1667 1685
intro 1686
intro 1687
gen 1688
gen 1689
mp 170 1662 1690
intro 1691
nz 1
law 1693
+ 5 173
= 1695 1469
+ 1 6
= 1697 450
= 6 0
imp 1698 1699
+ 1 148
= 1701 13
= 148 5
imp 1702 1703
all 1704
spec 46 173 377
spec 1705 0 1706
spec 1700 5 1707
+ 17 6
= 1709 1
+ 148 5
= 1711 1
= 1 1522
add0 5
law 1714
refl 1469
law 1716
subst 1713 1469 5 1715 1717
subst 1712 5 1469 1718 377
+ 51 13
= 1 1711
+ 51 17
+ 1722 5
= 1723 1
+ 51 18
= 1725 195
= 25 42
spec 15 5 377
spec 1727 1 1728
refl 1495
law 1730
subst 1726 8 13 1729 1731
+ 1722 1
+ 51 25
= 1733 1734
spec 1497 5 1498
spec 1735 1 1736
subst 1724 1495 1720 1732 1737
= 1711 13
= 148 1
spec 1727 51 1728
+ 17 51
= 1 1742
= 1742 1
s 1522
= 1745 173
refl 1470
law 1747
subst 1746 1469 5 1715 1748
addS 5 0
law 1750
subst 1744 1470 6 1749 1751
refl 1465
law 1753
subst 1743 1465 6 1752 1754
subst 1740 1465 886 1741 1755
refl 7
law 1757
subst 1739 6 886 1756 1758
subst 1712 1494 1720 1738 1759
subst 1721 7 1720 1760 1758
+ 5 195
+ 17 886
= 1763 1
+ 17 195
= 1765 1734
+ 101 8
+ 5 102
= 1767 1768
all 1769
spec 34 5 377
spec 1770 51 1771
spec 1766 1 1772
subst 1764 1495 1720 1732 1773
= 1709 25
refl 1695
law 1776
subst 1775 173 195 1483 1777
subst 1710 1762 1720 1774 1778
subst 1710 1720 7 1761 1779
subst 1710 7 1469 1719 1780
mp 1696 1708 1781
mp 1629 1694 1782
mp 83 377 1783
intro 1784
gen 1785
mp 159 377 1786
intro 1787
dne 1788
intro 1789
gen 1790
mp 162 1692 1791
intro 1792
= 1416 148
imp 1794 83
all 1795
imp 1796 83
spec 1795 1 377
+ 673 5
= 1799 173
= 1 124
refl 25
law 1802
subst 1801 25 5 377 1803
subst 1058 5 25 1804 1060
= 1799 1
+ 51 42
s 25
s 124
= 1 1809
= 1809 1
+ 42 51
+ 5 101
+ 1813 51
= 1814 1
+ 1 1722
= 1762 1495
spec 34 1 377
spec 33 51 1818
spec 1817 17 1819
+ 1 1742
+ 5 897
= 1822 8
= 102 1433
spec 15 17 377
spec 1824 51 1825
refl 1821
law 1827
subst 1823 1742 1722 1826 1828
+ 1813 1
= 1830 1768
spec 23 1 377
spec 22 17 1832
spec 1831 51 1833
subst 1815 1821 1816 1829 1834
subst 1815 1816 1807 1820 1835
s 42
= 1 1814
+ 42 0
s 1839
+ 1813 0
s 1841
= 1842 173
add0 42
law 1844
refl 1840
law 1846
subst 1843 1839 42 1845 1847
addS 42 0
law 1849
subst 1815 1840 1837 1848 1850
refl 1812
law 1852
subst 1838 1812 1837 1851 1853
= 1809 173
spec 1824 1 1825
refl 1808
law 1857
subst 1855 25 42 1856 1858
subst 1811 1837 1812 1854 1859
subst 1811 1812 1807 1836 1860
subst 1810 1808 1807 1861 1858
+ 862 5
= 1863 1
+ 51 124
= 1865 195
refl 1734
law 1867
subst 1866 25 42 1856 1868
= 1489 1442
spec 1497 17 1498
spec 1870 1 1871
subst 1864 1734 1807 1869 1872
= 1799 13
= 673 1
= 1 897
= 897 1
= 906 173
refl 1745
law 1879
subst 1878 1522 17 1524 1880
addS 17 0
law 1882
subst 1877 1745 148 1881 1883
refl 1742
law 1885
subst 1876 1742 148 1884 1886
subst 1875 1742 1722 1826 1887
refl 149
law 1889
subst 1874 148 1722 1888 1890
subst 1806 1733 1807 1873 1891
subst 1806 1807 1808 1862 1892
subst 1800 25 5 1805 1893
mp 150 1798 1894
intro 1895
mp 1797 377 1896
intro 1897
gen 1898
mp 96 377 1899
intro 1900
dne 1901
intro 1902
gen 1903
gen 1904
mp 156 1793 1905
intro 1906
= 803 135
imp 1908 83
all 1909
imp 1910 83
= 815 640
imp 1912 83
all 1913
imp 1914 83
+ 709 588
+ 640 1916
= 1917 135
spec 1913 1916 377
+ 714 64
+ 659 1920
* 1 101
= 1921 1922
+ 491 5
= 1 491
+ 499 17
= 1 1926
refl 1924
law 1928
subst 1927 1924 116 377 1929
refl 116
law 1931
subst 1925 116 1924 1930 1932
* 1926 5
+ 714 1934
+ 659 1935
* 1926 1
= 1936 1937
= 1 1443
refl 102
law 1940
subst 1939 102 17 377 1941
subst 591 17 102 1942 593
= 1936 1
* 1 491
* 101 491
+ 709 1946
+ 1945 1947
+ 64 1948
* 1924 102
* 1926 1443
= 1 1951
= 1951 1
+ 5 491
* 1954 1433
+ 17 499
+ 5 116
* 1956 1957
= 1958 1
+ 64 709
+ 1945 1946
+ 1960 1961
+ 465 714
* 5 499
* 116 499
+ 1964 1965
+ 1963 1966
= 1967 1
+ 709 1961
+ 64 1969
+ 714 1966
+ 465 1971
+ 465 1
= 1972 1973
+ 1964 1
+ 714 1975
+ 1964 715
= 1976 1977
+ 1946 8
+ 1946 1
+ 5 1980
= 1979 1981
all 1982
spec 34 709 377
spec 1983 1945 1984
spec 1978 1946 1985
refl 1970
law 1987
subst 1974 1969 1948 1986 1988
+ 1963 1
+ 465 715
= 1990 1991
* 17 101
+ 1993 5
+ 1994 1
+ 1993 8
= 1995 1996
all 1997
spec 23 64 377
spec 1998 709 1999
spec 1992 1961 2000
subst 1968 1970 1949 1989 2001
* 5 1433
* 491 1433
+ 2003 2004
* 17 1957
* 499 1957
+ 2006 2007
= 2008 1
+ 1960 2004
+ 1963 2007
= 2011 1990
= 2007 1
* 491 1
+ 2014 640
* 499 5
+ 2016 659
= 2017 1
+ 1945 640
+ 1964 659
= 2020 1975
* 499 1
* 1 499
= 2022 2023
spec 66 491 377
spec 2024 101 2025
refl 2019
law 2027
subst 2021 640 1946 2026 2028
+ 1 659
= 2017 2030
spec 2024 1 2025
refl 2015
law 2033
subst 2031 2014 1945 2032 2034
subst 2018 2019 1961 2029 2035
* 499 8
+ 2016 2022
= 2037 2038
* 544 8
* 544 5
* 544 1
+ 2041 2042
= 2040 2043
all 2044
spec 74 491 377
spec 2045 1 2046
spec 2039 101 2047
subst 2013 2015 1961 2036 2048
refl 2010
law 2050
subst 2012 2004 1961 2049 2051
+ 1 2007
= 2008 2053
= 2006 1
+ 59 709
+ 69 714
= 2057 716
refl 2056
law 2059
subst 2058 59 64 471 2060
* 101 8
+ 137 1079
= 2062 2063
all 2064
spec 74 5 377
spec 2065 1 2066
spec 72 101 2067
subst 2055 2056 1960 2061 2068
refl 2005
law 2070
subst 2054 2003 1960 2069 2071
subst 2009 2010 1962 2052 2072
* 1956 1
+ 70 2022
= 2074 2075
* 124 1
+ 1079 59
= 2077 2078
all 2079
spec 80 5 377
spec 2080 491 2081
spec 2076 1433 2082
subst 1959 2005 1962 2073 2083
subst 1959 1962 1949 2002 2084
* 1954 102
* 1956 1443
= 2087 2074
refl 2086
law 2089
subst 2088 102 1433 1446 2090
* 1 1443
= 1951 2092
+ 499 1
+ 1 499
= 2094 2095
spec 15 491 377
spec 2096 5 2097
refl 1950
law 2099
subst 2093 1924 1954 2098 2100
subst 1953 2086 1955 2091 2101
subst 1953 1955 1949 2085 2102
subst 1952 1950 1949 2103 2100
+ 1945 709
+ 64 2105
+ 1946 2106
+ 1964 714
+ 465 2108
+ 1965 2109
= 2110 1
+ 1946 2105
+ 64 2112
+ 1965 2108
+ 465 2114
= 2115 1973
= 2114 1
+ 1946 709
+ 1945 2118
+ 1965 714
+ 1964 2120
= 2121 1975
+ 1965 1
+ 1 1965
= 2123 2124
spec 15 1946 377
spec 2125 709 2126
refl 2119
law 2128
subst 2122 2118 1947 2127 2129
+ 1965 1975
+ 1964 2123
= 2131 2132
* 491 544
+ 2134 8
+ 2134 1
+ 5 2136
= 2135 2137
all 2138
spec 34 1946 377
spec 2139 1945 2140
spec 2133 709 2141
subst 2117 2119 1948 2130 2142
refl 2113
law 2144
subst 2116 2112 1948 2143 2145
+ 1965 1973
+ 465 2123
= 2147 2148
spec 2139 64 2140
spec 2149 2105 2150
subst 2111 2113 1949 2146 2151
* 1924 1
+ 709 2153
+ 1946 2154
+ 1965 1935
= 2156 2123
= 1935 1
+ 64 1945
+ 709 2159
+ 465 1964
+ 714 2161
= 2162 1
+ 709 1945
+ 64 2164
+ 714 1964
+ 465 2166
= 2167 1973
spec 717 1945 718
refl 2165
law 2170
subst 2168 2164 2105 2169 2171
+ 714 1973
= 2173 1991
spec 1983 64 1984
spec 2174 1945 2175
subst 2163 2165 2106 2172 2176
= 1935 715
= 1934 1
* 1954 1
* 1956 5
= 2181 1
+ 59 2014
+ 69 2016
= 2184 1
+ 64 2014
+ 465 2016
= 2187 1973
refl 2186
law 2189
subst 2188 2014 1945 2032 2190
+ 1 2016
= 2184 2192
refl 2183
law 2194
subst 2193 59 64 471 2195
subst 2185 2186 2159 2191 2196
spec 2076 1 2082
subst 2182 2183 2159 2197 2198
= 1934 64
refl 2153
law 2201
subst 2200 1924 1954 2098 2202
subst 2179 2180 2159 2199 2203
refl 2154
law 2205
subst 2178 2153 2159 2204 2206
subst 2158 2160 2106 2177 2207
refl 2155
law 2209
subst 2157 2154 2106 2208 2210
+ 1 1935
= 1936 2212
+ 640 2154
refl 2214
law 2215
subst 2213 640 1946 2026 2216
subst 1944 2155 2107 2211 2217
subst 1944 2107 1949 2152 2218
subst 1944 1949 1950 2104 2219
subst 1938 102 17 1943 2220
subst 1923 1924 116 1933 2221
mp 1918 1919 2222
intro 2223
mp 1915 377 2224
intro 2225
gen 2226
mp 105 377 2227
intro 2228
dne 2229
mp 1911 377 2230
intro 2231
gen 2232
mp 120 377 2233
intro 2234
dne 2235
intro 2236
intro 2237
gen 2238
gen 2239
gen 2240
gen 2241
mp 147 1907 2242
intro 2243
+ 491 101
+ 2245 1
= 2246 122
imp 2247 83
all 2248
imp 2249 83
+ 499 116
+ 2251 1
= 2252 2245
imp 2253 83
all 2254
imp 2255 83
+ 2245 8
= 2257 122
spec 2254 8 377
+ 2251 18
= 2260 1433
+ 1926 1
= 2260 2262
= 2260 1
+ 101 491
+ 5 2265
+ 1 2266
+ 1924 102
+ 1926 1443
= 1 2269
= 2269 1
+ 1954 1433
+ 1956 1957
= 2273 1
+ 1 2265
+ 5 2275
spec 1770 1 1771
spec 32 2265 2277
+ 491 1433
+ 5 2279
+ 499 1957
+ 17 2281
= 2282 25
= 2281 1
+ 1 2245
+ 5 2251
= 2286 8
spec 2096 101 2097
refl 2285
law 2289
subst 2287 2245 2265 2288 2290
+ 499 8
+ 5 2094
= 2292 2293
+ 544 8
+ 544 1
+ 5 2296
= 2295 2297
all 2298
spec 34 491 377
spec 2299 1 2300
spec 2294 101 2301
subst 2284 2285 2275 2291 2302
refl 2280
law 2304
subst 2283 2279 2275 2303 2305
+ 1956 1
+ 17 2094
= 2307 2308
+ 124 1
= 2310 1767
all 2311
spec 23 5 377
spec 2312 491 2313
spec 2309 1433 2314
subst 2274 2280 2276 2306 2315
subst 2274 2276 2267 2278 2316
+ 1954 102
+ 1956 1443
= 2319 2307
refl 2318
law 2321
subst 2320 102 1433 1446 2322
+ 1 1443
= 2269 2324
refl 2268
law 2326
subst 2325 1924 1954 2098 2327
subst 2271 2318 2272 2323 2328
subst 2271 2272 2267 2317 2329
subst 2270 2268 2267 2330 2327
+ 2265 13
+ 116 499
+ 5 17
+ 2333 2334
= 2335 1
+ 1 1954
+ 101 2337
+ 5 1956
+ 116 2339
= 2340 1
+ 101 1954
+ 1 2342
+ 116 1956
+ 5 2344
= 2345 8
+ 116 25
+ 17 117
= 2347 2348
spec 1456 5 1457
spec 2349 491 2350
refl 2343
law 2352
subst 2346 2342 2266 2351 2353
+ 116 8
+ 5 117
= 2355 2356
spec 1456 1 1457
spec 2357 1954 2358
subst 2341 2343 2267 2354 2359
+ 491 13
+ 101 2361
+ 499 2334
+ 116 2363
= 2364 117
= 2363 1
+ 1 1924
+ 5 1926
= 2368 8
refl 2367
law 2370
subst 2369 1924 1954 2098 2371
spec 2294 5 2301
subst 2366 2367 2337 2372 2373
refl 2362
law 2375
subst 2365 2361 2337 2374 2376
+ 2333 1
+ 116 2094
= 2378 2379
+ 1924 1
= 2381 1453
all 2382
spec 23 101 377
spec 2383 491 2384
spec 2380 13 2385
subst 2336 2362 2338 2377 2386
subst 2336 2338 2267 2360 2387
+ 2265 8
+ 2333 18
= 2390 2378
refl 2389
law 2392
subst 2391 8 13 1729 2393
+ 1 18
= 2260 2395
refl 2257
law 2397
subst 2396 2245 2265 2288 2398
subst 2264 2389 2332 2394 2399
subst 2264 2332 2267 2388 2400
subst 2264 2267 2268 2331 2401
subst 2263 102 17 1943 2402
subst 2261 1924 116 1933 2403
mp 2258 2259 2404
intro 2405
mp 2256 377 2406
intro 2407
gen 2408
mp 105 377 2409
intro 2410
dne 2411
mp 2250 377 2412
intro 2413
gen 2414
mp 120 377 2415
intro 2416
dne 2417
intro 2418
intro 2419
gen 2420
gen 2421
gen 2422
gen 2423
mp 134 2244 2424
intro 2425
= 2355 17
spec 1385 8 377
+ 491 18
= 2429 1
= 2429 13
= 1 116
+ 491 17
= 1 2433
refl 1443
law 2435
subst 2434 1443 101 377 2436
refl 101
law 2438
subst 2432 101 1443 2437 2439
+ 1 1957
+ 1443 1
+ 2433 5
= 1 2443
= 2443 1
+ 1957 1
+ 17 491
+ 2447 5
= 2448 1
+ 5 898
spec 32 116 2277
+ 17 1924
= 2452 25
+ 1 491
= 1258 2454
spec 15 116 377
spec 2455 1 2456
refl 2356
law 2458
subst 2453 117 898 2457 2459
+ 2447 1
+ 17 1258
= 2461 2462
spec 2312 116 2313
spec 2463 1 2464
subst 2449 2356 2450 2460 2465
subst 2449 2450 2441 2451 2466
= 2443 13
spec 2455 5 2456
refl 2442
law 2470
subst 2468 1443 1957 2469 2471
subst 2445 2446 2441 2467 2472
subst 2444 2442 2441 2473 2471
+ 116 13
+ 491 2334
= 2476 1
+ 5 2433
= 2478 8
refl 2324
law 2480
subst 2479 1443 1957 2469 2481
all 2294
spec 34 116 377
spec 2483 1 2484
spec 1455 5 2485
subst 2477 2324 2441 2482 2486
= 2429 1258
refl 2355
law 2489
subst 2488 8 13 1729 2490
subst 2430 2475 2441 2487 2491
subst 2430 2441 2442 2474 2492
subst 2431 1443 101 2440 2493
subst 2430 102 17 1943 2494
mp 2427 2428 2495
intro 2496
mp 1387 377 2497
intro 2498
gen 2499
mp 105 377 2500
intro 2501
dne 2502
mp 1342 377 2503
intro 2504
gen 2505
mp 105 377 2506
intro 2507
dne 2508
intro 2509
intro 2510
gen 2511
gen 2512
gen 2513
mp 115 2426 2514
intro 2515
= 1469 1
spec 95 0 377
= 1522 1
subst 2519 5 1 377 1715
mp 2517 2518 2520
intro 2521
intro 2522
gen 2523
gen 2524
mp 100 2516 2525
intro 2526
spec 89 1 377
spec 3 1 377
mp 3 2528 2529
intro 2530
gen 2531
mp 92 2527 2532
intro 2533
= 450 1
spec 84 0 377
mp 2535 2536 1473
intro 2537
gen 2538
mp 87 2534 2539
intro 2540
+ 101 17
* 2542 5
= 2543 1
* 1 18
* 5 2542
= 2546 1
+ 468 64
+ 709 465
= 2549 1
+ 70 64
+ 137 465
= 2552 1099
spec 66 1 377
spec 65 5 2554
refl 2551
law 2556
subst 2553 64 59 2555 2557
+ 1 465
= 2549 2559
spec 65 17 2554
refl 2548
law 2562
subst 2560 468 70 2561 2563
subst 2550 2551 77 2558 2564
* 5 102
+ 709 59
= 2566 2567
spec 74 1 377
spec 73 17 2569
spec 2568 5 2570
subst 2547 2548 77 2565 2571
* 2542 1
* 1 2542
= 2573 2574
spec 66 18 377
spec 2575 1 2576
subst 2544 2545 77 2572 2577
gen 2578
gen 2579
gen 2580
mp 81 2541 2581
intro 2582
* 17 1695
* 17 173
+ 69 2585
= 2584 2586
imp 72 2587
all 2588
* 5 450
+ 59 1164
= 2590 2591
ind 72
* 17 1469
= 2594 1
= 1145 219
= 1 1167
subst 2597 1164 0 1166 1171
subst 2596 0 1164 2598 1152
= 1 1145
add0 59
law 2601
subst 2600 1094 59 2602 1152
subst 1054 1094 2591 2599 2603
= 2594 70
refl 2590
law 2606
subst 2605 450 1 1473 2607
subst 2595 59 2591 2604 2608
mp 2592 2593 2609
* 101 1709
= 2611 1
* 17 9
s 18
* 101 2614
= 2615 1
+ 68 17
* 101 18
+ 2618 101
= 2619 1
+ 71 17
+ 235 137
+ 2622 101
= 2623 1
+ 70 17
+ 69 2625
+ 137 101
+ 235 2627
= 2628 236
* 101 6
= 1 2630
mulS 17 1
law 2632
refl 2585
law 2634
subst 2631 2585 2625 2633 2635
refl 2626
law 2637
subst 2629 2625 2585 2636 2638
+ 2622 1
+ 235 1099
= 2640 2641
+ 583 5
+ 2643 1
+ 583 8
= 2644 2645
all 2646
spec 23 69 377
spec 2647 70 2648
spec 2642 17 2649
subst 2624 2626 2586 2639 2650
= 2619 1433
refl 2617
law 2653
subst 2652 68 71 377 2654
subst 2620 2621 2586 2651 2655
mulS 17 8
law 2657
subst 2616 2617 2586 2656 2658
= 2611 1079
addS 5 1
law 2661
refl 2584
law 2663
subst 2660 1695 9 2662 2664
subst 2612 2613 2586 2659 2665
intro 2666
gen 2667
mp 2589 2610 2668
gen 2669
gen 2670
mp 75 2583 2671
intro 2672
* 5 173
* 173 5
= 2674 2675
imp 65 2676
all 2677
* 1 0
= 2679 48
ind 65
= 1164 1
= 1 1056
subst 2683 48 0 1055 1063
mul0 1
law 2685
subst 2682 0 48 2684 2686
mp 2680 2681 2687
* 17 6
= 2689 1
+ 59 5
+ 69 17
= 2692 1
+ 64 5
* 6 17
= 1 2695
spec 62 1 377
spec 61 5 2697
refl 2675
law 2699
subst 2696 2675 2694 2698 2700
= 2692 42
refl 2691
law 2703
subst 2702 59 64 377 2704
subst 2693 2694 2675 2701 2705
mulS 5 1
law 2707
subst 2690 2691 2675 2706 2708
intro 2709
gen 2710
mp 2678 2688 2711
gen 2712
mp 67 2673 2713
intro 2714
* 6 173
+ 2674 173
= 2716 2717
imp 61 2718
all 2719
* 173 0
+ 2679 0
= 2721 2722
ind 61
* 6 0
= 2725 1
+ 1164 0
= 1 2727
add0 2679
law 2729
refl 2722
law 2731
subst 2728 2722 2679 2730 2732
= 1 1164
refl 2679
law 2735
subst 2734 2679 0 2686 2736
subst 574 2679 2722 2733 2737
mul0 173
law 2739
subst 2726 0 2722 2738 2740
mp 2723 2724 2741
* 148 6
= 2743 1
+ 58 6
* 148 5
+ 2746 148
= 2747 1
+ 60 6
+ 69 5
+ 2750 148
= 2751 1
+ 60 5
s 2753
+ 2750 17
s 2755
= 2756 1
+ 2691 1
s 2758
+ 2692 5
s 2760
= 2761 1
+ 2691 173
+ 2692 6
= 2764 1697
= 1 2689
refl 2674
law 2767
subst 2766 2674 2691 2708 2768
refl 2763
law 2770
subst 2765 2691 2674 2769 2771
= 1 2764
addS 2691 1
law 2774
subst 2773 2763 2759 2775 2771
subst 2762 2763 2717 2772 2776
= 2756 173
+ 2750 1
+ 219 5
= 2779 2780
+ 235 5
+ 2782 1
+ 236 5
= 2783 2784
all 2785
spec 29 59 377
spec 2786 1 2787
spec 2781 5 2788
refl 2754
law 2790
subst 2778 2753 2758 2789 2791
subst 2757 2759 2717 2777 2792
addS 60 5
law 2794
subst 2752 2754 2717 2793 2795
= 2747 1701
refl 2745
law 2798
subst 2797 58 60 377 2799
subst 2748 2749 2717 2796 2800
mulS 6 1
law 2802
subst 2744 2745 2717 2801 2803
intro 2804
gen 2805
mp 2720 2742 2806
gen 2807
mp 63 2715 2808
intro 2809
* 51 173
= 2811 173
imp 56 2812
all 2813
* 51 0
= 2815 0
ind 56
mul0 51
law 2818
mp 2816 2817 2819
* 51 6
= 2821 1
+ 55 51
+ 400 51
= 2824 1
+ 55 0
s 2826
+ 400 0
s 2828
= 2829 1
s 55
s 400
= 2832 173
refl 2831
law 2834
subst 2833 55 1 377 2835
= 2829 173
add0 55
law 2838
refl 2827
law 2840
subst 2837 2826 55 2839 2841
subst 2830 2831 173 2836 2842
addS 55 0
law 2844
subst 2825 2827 173 2843 2845
mulS 51 1
law 2847
subst 2822 2823 173 2846 2848
intro 2849
gen 2850
mp 2814 2820 2851
mp 57 2810 2852
intro 2853
= 1346 1
+ 2679 1
+ 1164 5
= 2857 1
= 2857 13
refl 2856
law 2860
subst 2859 2679 0 2686 2861
subst 2858 2 1 2529 2862
mulS 1 0
law 2864
subst 2855 2856 1 2863 2865
gen 2866
mp 54 2854 2867
intro 2868
* 0 173
= 2870 0
imp 49 2871
all 2872
* 0 0
= 2874 0
ind 49
mul0 0
law 2877
mp 2875 2876 2878
* 0 6
= 2880 1
+ 48 0
+ 1056 0
= 2883 1
add0 48
law 2885
subst 2884 48 0 377 2886
mulS 0 1
law 2888
subst 2881 2882 0 2887 2889
intro 2890
gen 2891
mp 2873 2879 2892
mp 50 2869 2893
intro 2894
= 102 25
= 101 17
imp 2896 2897
= 117 8
= 116 5
imp 2899 2900
all 2901
spec 40 17 377
spec 2902 5 2903
spec 2898 1 2904
= 124 1
= 1813 1
spec 14 5 1463
subst 2907 13 8 2908 377
subst 2906 42 8 2909 1856
mp 36 2905 2910
intro 2911
gen 2912
gen 2913
gen 2914
mp 47 2895 2915
intro 2916
+ 17 173
= 2918 1695
imp 2919 37
imp 38 2920
all 2921
= 1469 450
imp 2923 93
ind 38
subst 2519 450 1 1473 377
subst 1002 1469 1 2926 1718
intro 2927
mp 2924 2925 2928
= 1808 9
inj 25 8
law 2931
+ 101 6
= 2933 1
subst 2934 1695 9 2662 377
= 1 2933
addS 17 1
law 2937
refl 2918
law 2939
subst 2936 2918 1808 2938 2940
subst 1811 2918 9 2935 2941
mp 2930 2932 2942
mp 36 377 2943
intro 2944
intro 2945
gen 2946
mp 2922 2929 2947
gen 2948
gen 2949
mp 41 2917 2950
intro 2951
+ 101 18
= 2953 1
+ 2542 5
= 2955 1
+ 2334 1
+ 17 101
+ 2958 1
+ 17 102
= 2959 2960
spec 2312 17 2313
spec 2961 1 2962
= 2955 13
spec 1824 5 1825
refl 19
law 2966
subst 2964 18 2334 2965 2967
subst 2956 2957 31 2963 2968
= 1 2955
+ 2542 1
+ 101 25
= 2971 2972
= 2442 2355
all 2974
spec 23 17 377
spec 2975 5 2976
spec 2973 1 2977
subst 2970 19 20 2978 2967
subst 2954 19 31 2969 2979
gen 2980
gen 2981
gen 2982
mp 35 2952 2983
intro 2984
+ 17 13
+ 124 17
= 1 2987
spec 2975 1 2976
spec 2311 5 2989
refl 26
law 2991
subst 2988 26 2986 2990 2992
= 2953 102
refl 20
law 2995
subst 2994 8 13 1729 2996
subst 2954 2986 26 2993 2997
subst 2956 20 26 2998 2978
gen 2999
gen 3000
gen 3001
mp 30 2985 3002
intro 3003
+ 18 173
+ 17 1695
= 3005 3006
imp 21 3007
all 3008
+ 8 0
+ 5 450
= 3010 3011
ind 21
+ 18 0
= 3014 1
= 18 25
= 1 1469
refl 450
law 3018
subst 3017 450 1 1473 3019
refl 8
law 3021
subst 3016 1 450 3020 3022
add0 8
law 3024
subst 3015 8 3011 3023 3025
mp 3012 3013 3026
+ 2542 6
= 3028 1
s 19
s 2955
= 3031 1
s 20
s 2953
= 3034 1
+ 17 9
+ 101 2614
= 3037 102
= 1 1709
subst 3039 1695 9 2662 1777
refl 3036
law 3041
subst 3038 9 1695 3040 3042
= 1 3037
addS 17 8
law 3045
subst 3044 3036 3033 3046 3042
subst 3035 3036 3006 3043 3047
= 3031 173
refl 3030
law 3050
subst 3049 19 20 377 3051
subst 3032 3033 3006 3048 3052
addS 18 1
law 3054
subst 3029 3030 3006 3053 3055
intro 3056
gen 3057
mp 3009 3027 3058
gen 3059
gen 3060
mp 24 3004 3061
intro 3062
+ 173 5
= 1695 3064
imp 14 3065
all 3066
= 450 2
ind 14
+ 0 5
= 1 3070
refl 2
law 3072
subst 3071 2 1 2529 3073
subst 2517 1 2 3074 1473
mp 3068 3069 3075
= 2614 1
s 13
+ 6 17
= 1 3079
spec 11 1 377
spec 10 5 3081
refl 3064
law 3083
subst 3080 3064 3078 3082 3084
= 2614 173
refl 9
law 3087
subst 3086 8 13 377 3088
subst 3077 3078 3064 3085 3089
subst 1710 9 3064 3090 2662
intro 3091
gen 3092
mp 3067 3076 3093
gen 3094
mp 16 3063 3095
intro 3096
+ 6 173
s 1695
= 3098 3099
imp 10 3100
all 3101
+ 173 0
= 3103 1468
ind 10
+ 6 0
= 3106 1
subst 1631 1 450 3020 1654
add0 173
law 3109
subst 3107 173 1468 3108 3110
mp 3104 3105 3111
+ 148 6
= 3113 1
s 7
s 1711
= 3116 1
s 9
s 2614
= 3119 173
refl 3118
law 3121
subst 3120 9 1695 3040 3122
= 3116 173
refl 3115
law 3125
subst 3124 7 9 377 3126
subst 3117 3118 3099 3123 3127
addS 6 1
law 3129
subst 3114 3115 3099 3128 3130
intro 3131
gen 3132
mp 3102 3112 3133
gen 3134
mp 12 3097 3135
intro 3136
+ 0 173
= 3138 173
imp 3 3139
all 3140
+ 0 0
= 3142 0
ind 3
add0 0
law 3145
mp 3143 3144 3146
+ 0 6
= 3148 1
s 2
s 3070
= 3151 173
refl 3150
law 3153
subst 3152 2 1 377 3154
addS 0 1
law 3156
subst 3149 3150 173 3155 3157
intro 3158
gen 3159
mp 3141 3147 3160
mp 4 3137 3161"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 * n2) = n0) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n3) → False)) → False) → (((n1 * n2) = n0) → (((n3 * n4) = n0) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n2) = n0) → ((n2 * n1) = n0))))) → ((((((((Nat.succ 0) = 0) → ((Nat.succ 0) = 0)) → ((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (((((Nat.succ 0) * (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((Nat.succ 0) * (Nat.succ 0)) = (Nat.succ 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 * n2) = n0) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) ∧ (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n3)) → (((n1 * n2) = n0) → (((n3 * n4) = n0) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n2) = n0) → ((n2 * n1) = n0))))) ∧ (((((Nat.succ 0) = 0) → ((Nat.succ 0) = 0)) ∧ ((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) → (∃ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) ∧ ((((Nat.succ 0) * (Nat.succ 0)) + n0) = (Nat.succ 0)))))) ∧ (((Nat.succ 0) * (Nat.succ 0)) = (Nat.succ 0)))))))) :=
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
