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
  peanis_table% "v n6
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 10 3
imp 9 11
v n4
= 13 3
imp 14 11
s 4
+ 16 1
v n1
* 4 18
s 19
= 17 20
imp 21 6
all 22
imp 23 6
v n2
* 1 20
+ 26 4
= 25 27
imp 28 6
all 29
imp 30 6
imp 31 6
imp 24 32
imp 33 6
s 25
+ 35 1
v n9
= 36 37
imp 38 6
all 39
imp 40 6
s 18
+ 42 1
* 35 10
s 44
= 43 45
imp 46 6
all 47
imp 48 6
* 1 45
+ 50 18
= 13 51
imp 52 6
all 53
imp 54 6
imp 55 6
imp 49 56
imp 57 6
v n11
* 18 59
s 60
+ 61 1
s 35
* 63 10
s 64
= 62 65
imp 66 6
all 67
imp 68 6
* 1 65
+ 70 60
= 13 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
imp 58 78
imp 41 79
all 80
all 81
s 10
+ 83 1
v n7
s 85
* 86 18
s 87
= 84 88
imp 89 6
all 90
imp 91 6
* 1 88
+ 93 10
= 25 94
imp 95 6
all 96
imp 97 6
imp 98 6
imp 92 99
imp 100 6
imp 101 6
imp 82 102
imp 103 6
imp 104 6
imp 34 105
imp 106 6
imp 107 6
all 108
imp 109 6
imp 110 6
all 111
imp 112 6
* 1 10
v n5
= 114 115
imp 116 6
imp 113 117
imp 118 6
imp 119 6
all 120
imp 121 6
= 17 0
imp 123 6
all 124
imp 125 6
imp 14 6
* 0 1
= 128 10
imp 129 6
all 130
imp 131 6
imp 132 6
imp 127 133
imp 126 134
imp 135 6
imp 122 136
imp 137 6
imp 138 6
imp 15 139
imp 140 6
imp 141 6
imp 12 142
imp 143 6
= 18 3
imp 9 145
imp 14 145
= 36 85
imp 148 6
all 149
imp 150 6
imp 151 79
all 152
all 153
s 115
* 155 18
s 156
= 84 157
imp 158 6
all 159
imp 160 6
* 1 157
+ 162 10
= 25 163
imp 164 6
all 165
imp 166 6
imp 167 6
imp 161 168
imp 169 6
imp 170 6
imp 154 171
imp 172 6
imp 173 6
imp 34 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
all 180
imp 181 6
* 1 18
= 183 115
imp 184 6
imp 182 185
imp 186 6
imp 187 6
all 188
imp 189 6
= 128 18
imp 191 6
all 192
imp 193 6
imp 194 6
imp 127 195
imp 126 196
imp 197 6
imp 190 198
imp 199 6
imp 200 6
imp 147 201
imp 202 6
imp 203 6
imp 146 204
imp 205 6
= 10 18
imp 206 207
imp 144 208
all 209
all 210
all 211
all 212
all 213
all 214"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 267 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 232 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
imp 1209 569
all 1441
imp 1429 1442
all 1443
all 1444
all 1445
all 1446
= 113 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 1400
= 0 0
imp 1453 1400
= 64 0
imp 1455 89
imp 1042 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 232 112
imp 1462 89
all 1463
imp 1464 89
imp 1453 89
imp 916 89
imp 1466 1467
imp 1465 1468
imp 1469 89
imp 1461 1470
imp 1471 89
imp 1472 89
imp 1454 1473
imp 1474 89
imp 1475 89
imp 1452 1476
imp 1477 89
imp 1478 1400
all 1479
all 1480
all 1481
imp 1429 1401
all 1483
all 1484
all 1485
all 1486
+ 584 1
= 1488 51
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
= 112 5
hyp
= 127 0
imp 1496 89
= 25 127
imp 1498 89
all 1499
imp 1500 89
= 1329 5
imp 1502 89
all 1503
imp 1504 89
= 8 267
imp 1506 89
all 1507
imp 1508 89
= 127 1
imp 1509 1510
imp 1505 1511
spec 214 112 1495
spec 1512 5 1513
v n11
* 5 1515
s 1516
+ 1517 1
= 1518 273
imp 1519 89
all 1520
imp 1521 89
+ 278 1516
= 127 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1522 1528
imp 1529 89
imp 266 1530
imp 1277 1531
all 1532
all 1533
imp 1534 1297
imp 1535 89
imp 1536 89
imp 247 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 59 584
imp 1546 89
all 1547
imp 1548 89
imp 1545 1549
all 1550
imp 1551 1314
imp 1314 1551
imp 1553 89
imp 1552 1554
* 584 1
= 1556 5
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 996 1531
all 1562
all 1563
imp 1564 1031
imp 1565 89
imp 1566 89
imp 247 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
= 64 267
imp 1575 1576
all 1577
= 232 584
imp 1579 89
all 1580
imp 1581 89
= 232 591
imp 1583 89
all 1584
imp 1585 89
= 267 0
imp 1587 89
v n12
* 5 1589
s 1590
+ 1591 1
= 1592 273
imp 1593 89
all 1594
imp 1595 89
+ 278 1590
= 127 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 266 1604
imp 1165 1605
all 1606
all 1607
imp 1608 1352
imp 1609 89
imp 1610 89
imp 247 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
= 64 584
imp 1619 1620
all 1621
* 591 1
= 1623 5
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
= 169 1234
imp 1629 89
all 1630
imp 1631 89
imp 1632 1605
all 1633
all 1634
s 762
* 1636 5
s 1637
= 737 1638
imp 1639 89
all 1640
imp 1641 89
* 1 1638
+ 1643 112
= 17 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1642 1649
imp 1650 89
imp 1651 89
imp 1635 1652
imp 1653 89
imp 1654 89
imp 247 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
= 59 591
imp 1664 89
all 1665
imp 1666 89
imp 1663 1667
all 1668
= 1329 112
imp 1670 89
all 1671
imp 1672 89
imp 1669 1673
imp 1673 1669
imp 1675 89
imp 1674 1676
imp 1677 89
imp 1628 1678
imp 1622 1679
imp 1588 1680
imp 1586 1681
= 232 762
imp 1683 89
all 1684
imp 1685 89
= 584 0
imp 1687 89
v n13
* 5 1689
s 1690
+ 1691 1
= 1692 273
imp 1693 89
all 1694
imp 1695 89
+ 278 1690
= 127 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1696 1702
imp 1703 89
imp 266 1704
imp 996 1705
all 1706
all 1707
imp 1708 1031
imp 1709 89
imp 1710 89
imp 247 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
= 64 591
imp 1719 1720
all 1721
* 762 1
= 1723 5
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
= 169 1515
imp 1729 89
all 1730
imp 1731 89
imp 1732 1705
all 1733
all 1734
s 795
* 1736 5
s 1737
= 737 1738
imp 1739 89
all 1740
imp 1741 89
* 1 1738
+ 1743 112
= 17 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1742 1749
imp 1750 89
imp 1751 89
imp 1735 1752
imp 1753 89
imp 1754 89
imp 247 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
= 59 762
imp 1764 89
all 1765
imp 1766 89
imp 1763 1767
all 1768
= 1488 17
imp 1770 89
all 1771
imp 1772 89
imp 1769 1773
imp 1773 1769
imp 1775 89
imp 1774 1776
imp 1777 89
imp 1728 1778
imp 1722 1779
imp 1688 1780
imp 1686 1781
all 1782
= 232 795
imp 1784 89
all 1785
imp 1786 89
v n14
* 5 1788
s 1789
+ 1790 1
= 1791 273
imp 1792 89
all 1793
imp 1794 89
+ 278 1789
= 127 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 266 1803
imp 996 1804
all 1805
all 1806
imp 1807 1031
imp 1808 89
imp 1809 89
imp 247 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 1265
all 1819
* 795 1
= 1821 5
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
= 169 1589
imp 1827 89
all 1828
imp 1829 89
imp 1830 1804
all 1831
all 1832
s 1234
* 1834 5
s 1835
= 737 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 112
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
imp 1849 89
imp 1833 1850
imp 1851 89
imp 1852 89
imp 247 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 569
all 1862
+ 591 1
= 1864 17
imp 1865 89
all 1866
imp 1867 89
imp 1863 1868
imp 1868 1863
imp 1870 89
imp 1869 1871
imp 1872 89
imp 1826 1873
imp 1820 1874
imp 1219 1875
imp 1787 1876
all 1877
all 1878
= 232 1234
imp 1880 89
all 1881
imp 1882 89
v n15
* 5 1884
s 1885
+ 1886 1
= 1887 273
imp 1888 89
all 1889
imp 1890 89
+ 278 1885
= 127 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1891 1897
imp 1898 89
imp 266 1899
imp 996 1900
all 1901
all 1902
imp 1903 1031
imp 1904 89
imp 1905 89
imp 247 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 1265
all 1915
* 1234 1
= 1917 5
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1277 1900
all 1923
all 1924
imp 1925 1297
imp 1926 89
imp 1927 89
imp 247 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 569
all 1937
imp 1938 1314
imp 1314 1938
imp 1940 89
imp 1939 1941
imp 1942 89
imp 1922 1943
imp 1916 1944
imp 1219 1945
imp 1883 1946
all 1947
all 1948
all 1949
spec 1327 267 1495
spec 1950 112 1951
spec 1879 127 1952
spec 1783 5 1953
spec 1682 1 1954
= 1864 5
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
= 7 591
imp 1961 89
all 1962
imp 1963 89
imp 1960 1964
spec 631 267 1495
spec 1965 51 1966
mp 1493 1967 1495
mp 1582 1955 1968
mp 1497 1969 1495
imp 1492 1400
imp 1496 1400
imp 1576 89
imp 1575 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1497 1561
imp 1582 1979
imp 1980 89
imp 1978 1981
imp 1982 89
imp 1983 89
imp 1972 1984
imp 1985 89
imp 1986 89
imp 1971 1987
imp 1988 89
= 1864 51
imp 1990 89
all 1991
imp 1992 89
imp 1993 1218
imp 1587 1218
imp 1620 89
imp 1619 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1588 1628
imp 1586 2002
imp 2003 89
imp 2001 2004
imp 2005 89
imp 2006 89
imp 1995 2007
imp 2008 89
imp 2009 89
imp 1994 2010
imp 2011 89
imp 2012 1622
+ 762 1
= 2014 51
imp 2015 89
all 2016
imp 2017 89
imp 2018 1400
imp 1687 1400
imp 1720 89
imp 1719 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 1688 1728
imp 1686 2027
imp 2028 89
imp 2026 2029
imp 2030 89
imp 2031 89
imp 2020 2032
imp 2033 89
imp 2034 89
imp 2019 2035
imp 2036 89
imp 2037 1722
all 2038
+ 795 1
= 2040 51
imp 2041 89
all 2042
imp 2043 89
imp 2044 1400
imp 1818 1403
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 1219 1826
imp 1787 2051
imp 2052 89
imp 2050 2053
imp 2054 89
imp 2055 89
imp 1402 2056
imp 2057 89
imp 2058 89
imp 2045 2059
imp 2060 89
imp 2061 1820
all 2062
all 2063
spec 1434 267 1495
spec 2064 127 2065
spec 2039 5 2066
spec 2013 1 2067
mp 1989 2068 1495
mp 1578 1970 2069
imp 2012 2003
imp 2037 2028
all 2072
imp 2061 2052
all 2074
all 2075
spec 1439 267 1495
spec 2076 127 2077
spec 2073 5 2078
spec 2071 1 2079
mp 1989 2080 1495
mp 1582 2081 1968
mp 1497 2082 1495
mp 1561 2070 2083
mp 1552 1495 1495
intro 2085
intro 2086
mp 1555 2084 2087
intro 2088
dne 2089
imp 1492 1335
imp 1496 1335
= 1043 267
imp 2093 89
imp 1545 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
= 1556 112
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 1497 2104
imp 1582 2105
imp 2106 89
imp 2099 2107
imp 2108 89
imp 2109 89
imp 2092 2110
imp 2111 89
imp 2112 89
imp 2091 2113
imp 2114 89
imp 1993 1496
imp 1587 1496
imp 1663 1996
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 2004
imp 2123 89
imp 2124 89
imp 2117 2125
imp 2126 89
imp 2127 89
imp 2116 2128
imp 2129 89
imp 2130 1669
imp 1719 1767
all 2132
imp 2037 2133
all 2134
imp 1818 569
all 2136
imp 2061 2137
all 2138
all 2139
spec 1446 267 1495
spec 2140 127 2141
spec 2135 112 2142
spec 2131 17 2143
mp 2115 2144 1495
mp 1551 2090 2145
mp 1314 1514 2146
imp 1575 1549
all 2148
imp 2149 1501
imp 1501 2149
imp 2151 89
imp 2150 2152
imp 1545 2093
all 2154
imp 1663 1620
all 2156
imp 1619 1667
all 2158
= 113 267
imp 2160 89
all 2161
imp 2162 89
imp 2159 2163
imp 2163 2159
imp 2165 89
imp 2164 2166
imp 2167 89
imp 1628 2168
imp 2157 2169
imp 1588 2170
imp 1586 2171
imp 1277 1705
all 2173
all 2174
imp 2175 1297
imp 2176 89
imp 2177 89
imp 247 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 1767
all 2187
imp 2188 1314
imp 1314 2188
imp 2190 89
imp 2189 2191
imp 2192 89
imp 1728 2193
imp 1722 2194
imp 1688 2195
imp 1686 2196
all 2197
imp 1632 1804
all 2199
all 2200
imp 2201 1652
imp 2202 89
imp 2203 89
imp 247 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 569
all 2213
= 1329 17
imp 2215 89
all 2216
imp 2217 89
imp 2214 2218
imp 2218 2214
imp 2220 89
imp 2219 2221
imp 2222 89
imp 1826 2223
imp 1820 2224
imp 1219 2225
imp 1787 2226
all 2227
all 2228
spec 1950 5 1951
spec 2229 127 2230
spec 2198 112 2231
spec 2172 17 2232
mp 1582 2233 1968
mp 1497 2234 1495
imp 2130 2157
spec 2039 112 2066
spec 2236 17 2237
mp 2115 2238 1495
mp 2155 2235 2239
imp 2130 2003
spec 2073 112 2078
spec 2241 17 2242
mp 2115 2243 1495
mp 1582 2244 1968
mp 1497 2245 1495
mp 2104 2240 2246
mp 2150 1495 1495
intro 2248
intro 2249
mp 2153 2247 2250
intro 2251
dne 2252
imp 2012 2159
spec 2135 5 2142
spec 2254 1 2255
mp 1989 2256 1495
mp 2149 2253 2257
mp 1501 2147 2258
mp 1494 1495 2259
intro 2260
= 1 17
imp 1575 1456
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 1466 1561
imp 1582 2268
imp 2269 89
imp 2267 2270
imp 2271 89
imp 2272 89
imp 1454 2273
imp 2274 89
imp 2275 89
imp 1971 2276
imp 2277 89
imp 1453 1218
imp 1619 1456
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 1466 1628
imp 1586 2285
imp 2286 89
imp 2284 2287
imp 2288 89
imp 2289 89
imp 2279 2290
imp 2291 89
imp 2292 89
imp 1994 2293
imp 2294 89
imp 2295 1218
imp 1719 1456
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 1466 1728
imp 1686 2302
imp 2303 89
imp 2301 2304
imp 2305 89
imp 2306 89
imp 1454 2307
imp 2308 89
imp 2309 89
imp 2019 2310
imp 2311 89
imp 2312 1400
all 2313
spec 1481 267 1495
spec 2314 5 2315
spec 2296 1 2316
imp 191 1218
= 1364 5
imp 2319 89
imp 1619 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
= 1623 17
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 192 2330
imp 1586 2331
imp 2332 89
imp 2325 2333
imp 2334 89
imp 2335 89
imp 2318 2336
imp 2337 89
imp 2338 89
imp 1994 2339
imp 2340 89
subst 2341 127 0 1495 1495
mp 2278 2317 2342
refl 5
law 2344
subst 2262 5 0 2343 2345
imp 1453 1335
= 1043 0
imp 2348 89
imp 1545 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 1466 2104
imp 1582 2355
imp 2356 89
imp 2354 2357
imp 2358 89
imp 2359 89
imp 2347 2360
imp 2361 89
imp 2362 89
imp 2091 2363
imp 2364 89
imp 1453 1496
imp 1663 1456
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 2287
imp 2372 89
imp 2373 89
imp 2366 2374
imp 2375 89
imp 2376 89
imp 2116 2377
imp 2378 89
imp 2379 1496
spec 2314 112 2315
spec 2380 17 2381
imp 191 1496
* 1 127
= 2384 5
imp 2385 89
imp 1663 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
= 1623 127
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 192 2396
imp 1586 2397
imp 2398 89
imp 2391 2399
imp 2400 89
imp 2401 89
imp 2383 2402
imp 2403 89
imp 2404 89
imp 2116 2405
imp 2406 89
subst 2407 127 0 1495 1495
mp 2365 2382 2408
subst 1510 0 5 2346 2409
mp 1494 1495 2410
intro 2411
mp 1497 2261 2412
intro 2413
dne 2414
mp 1494 1495 2415
intro 2416
imp 2012 1994
imp 2037 2019
all 2419
imp 2061 2045
all 2421
all 2422
spec 1486 267 1495
spec 2423 127 2424
spec 2420 5 2425
spec 2418 1 2426
mp 1989 2427 1495
mp 1492 2428 1495
subst 2262 5 0 2429 2345
imp 2130 2116
spec 2420 112 2425
spec 2431 17 2432
mp 2115 2433 1495
mp 1492 2434 1495
subst 1510 0 5 2430 2435
mp 1494 1495 2436
intro 2437
mp 1493 2417 2438
intro 2439
dne 2440
intro 2441
intro 2442
gen 2443
gen 2444
gen 2445
gen 2446
gen 2447
gen 2448
intro 2449
mp 1399 1495 1495
intro 2451
mp 1420 1495 1495
intro 2453
intro 2454
mp 1422 1495 2455
intro 2456
dne 2457
mp 1420 2452 2458
intro 2459
mp 1408 1495 1495
intro 2461
intro 2462
mp 1422 1495 2463
intro 2464
dne 2465
mp 1408 2460 2466
intro 2467
mp 1423 1495 1495
intro 2469
intro 2470
mp 1425 1495 2471
intro 2472
dne 2473
mp 1423 2468 2474
intro 2475
mp 1402 1495 1495
intro 2477
intro 2478
mp 1425 1495 2479
intro 2480
dne 2481
mp 1402 2476 2482
intro 2483
mp 1426 1495 1495
intro 2485
intro 2486
mp 1428 1495 2487
intro 2488
dne 2489
mp 1426 2484 2490
intro 2491
mp 1401 1495 1495
intro 2493
intro 2494
mp 1428 1495 2495
intro 2496
dne 2497
mp 1401 2492 2498
intro 2499
mp 1429 2500 1495
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
gen 2506
mp 1487 2450 2507
intro 2508
refl 0
law 2510
mp 1453 1495 2511
intro 2512
mp 1469 1495 1495
intro 2514
intro 2515
mp 1471 1495 2516
intro 2517
dne 2518
mp 1469 2513 2519
intro 2520
mp 1461 1495 1495
intro 2522
intro 2523
mp 1471 1495 2524
intro 2525
dne 2526
mp 1461 2521 2527
intro 2528
mp 1472 1495 1495
intro 2530
intro 2531
mp 1474 1495 2532
intro 2533
dne 2534
mp 1472 2529 2535
intro 2536
mp 1454 1495 1495
intro 2538
intro 2539
mp 1474 1495 2540
intro 2541
dne 2542
mp 1454 2537 2543
intro 2544
mp 1475 1495 1495
intro 2546
intro 2547
mp 1477 1495 2548
intro 2549
dne 2550
mp 1475 2545 2551
intro 2552
mp 1452 1495 1495
intro 2554
intro 2555
mp 1477 1495 2556
intro 2557
dne 2558
mp 1452 2553 2559
intro 2560
mp 1478 2561 1495
intro 2562
gen 2563
gen 2564
gen 2565
mp 1482 2509 2566
intro 2567
spec 567 5 1495
imp 1363 1365
imp 2115 2570
= 1364 584
imp 2572 89
imp 1663 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 1588 2330
imp 1586 2579
imp 2580 89
imp 2578 2581
imp 2582 89
imp 2583 89
imp 2117 2584
imp 2585 89
imp 2586 89
imp 2116 2587
imp 2588 89
imp 1545 1576
imp 2589 2590
all 2591
imp 2018 1218
imp 1687 1218
imp 1165 1705
all 2595
all 2596
imp 2597 1352
imp 2598 89
imp 2599 89
imp 247 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
= 1364 591
imp 2609 89
imp 2608 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
= 1723 17
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 1688 2620
imp 1686 2621
imp 2622 89
imp 2615 2623
imp 2624 89
imp 2625 89
imp 2594 2626
imp 2627 89
imp 2628 89
imp 2593 2629
imp 2630 89
imp 996 1605
all 2632
all 2633
imp 2634 1031
imp 2635 89
imp 2636 89
imp 247 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 1620
imp 2631 2646
all 2647
all 2648
imp 2044 1218
imp 1165 1804
all 2651
all 2652
imp 2653 1352
imp 2654 89
imp 2655 89
imp 247 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 1366
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
= 1821 17
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 1372 2674
imp 1787 2675
imp 2676 89
imp 2669 2677
imp 2678 89
imp 2679 89
imp 1336 2680
imp 2681 89
imp 2682 89
imp 2650 2683
imp 2684 89
imp 1719 1265
imp 2685 2686
all 2687
all 2688
all 2689
spec 1394 127 1495
spec 2690 112 2691
spec 2649 17 2692
spec 2592 5 2693
spec 2571 1 2694
mp 1388 2695 1495
mp 1209 2696 1495
mp 1265 2569 2697
intro 2698
intro 2699
gen 2700
intro 2701
gen 2702
gen 2703
gen 2704
gen 2705
mp 1447 2568 2706
intro 2707
mp 1412 1495 1495
mp 1219 2709 1495
intro 2710
mp 1420 2711 2458
intro 2712
mp 1408 2713 2466
intro 2714
mp 1423 2715 2474
intro 2716
mp 1402 2717 2482
intro 2718
mp 1426 2719 2490
intro 2720
mp 1401 2721 2498
intro 2722
mp 1429 2723 1495
intro 2724
intro 2725
intro 2726
gen 2727
gen 2728
gen 2729
gen 2730
mp 1440 2708 2731
intro 2732
intro 2697
gen 2734
intro 2735
gen 2736
gen 2737
gen 2738
gen 2739
mp 1435 2733 2740
intro 2741
* 5 17
= 2743 127
imp 1339 1184
imp 2745 89
imp 2746 89
imp 247 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
= 634 1283
imp 2756 89
all 2757
imp 2758 89
+ 1288 127
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 2767 89
imp 1534 2768
imp 2769 89
imp 2770 89
imp 247 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 1545 104
imp 2779 2780
= 634 1638
imp 2782 89
all 2783
imp 2784 89
+ 1643 127
= 17 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2785 2791
imp 2792 89
imp 2793 89
imp 1635 2794
imp 2795 89
imp 2796 89
imp 247 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 1663 104
imp 2805 2806
all 2807
imp 1708 1067
imp 2809 89
imp 2810 89
imp 247 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 1719 104
imp 2819 2820
all 2821
all 2822
spec 1083 267 1495
spec 2823 112 2824
spec 2808 1 2825
spec 2781 5 2826
mp 1363 2827 1495
mp 2755 2828 1495
subst 2093 1 5 2829 1495
intro 2830
mp 1365 1495 1495
intro 2832
intro 2833
mp 1367 1495 2834
intro 2835
dne 2836
mp 1365 2831 2837
intro 2838
mp 1363 1495 1495
intro 2840
intro 2841
mp 1367 1495 2842
intro 2843
dne 2844
mp 1363 2839 2845
intro 2846
mp 1368 2847 1495
mp 2744 1495 2848
intro 2849
gen 2850
mp 1370 1495 2851
intro 2852
dne 2853
intro 2854
mp 1379 1495 1495
intro 2856
intro 2857
mp 1381 1495 2858
intro 2859
dne 2860
mp 1379 2855 2861
intro 2862
mp 1371 1495 1495
intro 2864
intro 2865
mp 1381 1495 2866
intro 2867
dne 2868
mp 1371 2863 2869
intro 2870
mp 1382 1495 1495
intro 2872
intro 2873
mp 1384 1495 2874
intro 2875
dne 2876
mp 1382 2871 2877
intro 2878
mp 1336 1495 1495
intro 2880
intro 2881
mp 1384 1495 2882
intro 2883
dne 2884
mp 1336 2879 2885
intro 2886
mp 1385 1495 1495
intro 2888
intro 2889
mp 1387 1495 2890
intro 2891
dne 2892
mp 1385 2887 2893
intro 2894
mp 1334 1495 1495
intro 2896
intro 2897
mp 1387 1495 2898
intro 2899
dne 2900
mp 1334 2895 2901
intro 2902
mp 1388 2903 1495
intro 2904
intro 2905
gen 2906
gen 2907
gen 2908
gen 2909
gen 2910
mp 1395 2742 2911
intro 2912
imp 1264 89
all 2914
imp 755 1531
all 2916
all 2917
imp 2918 849
imp 2919 89
imp 2920 89
imp 247 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
spec 907 127 1495
spec 2932 5 2933
imp 1632 1531
all 2935
all 2936
imp 2937 1652
imp 2938 89
imp 2939 89
imp 247 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 755 1605
all 2951
all 2952
imp 2953 849
imp 2954 89
imp 2955 89
imp 247 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
spec 907 267 1495
spec 2967 127 2968
* 17 591
* 2970 1
= 2971 267
imp 2972 89
all 2973
imp 2974 89
= 1623 112
imp 2976 89
all 2977
imp 2978 89
* 17 112
= 2971 2980
imp 2981 89
all 2982
imp 2983 89
imp 1400 89
* 112 762
* 2986 1
= 2987 148
imp 2988 89
all 2989
imp 2990 89
imp 2991 1727
imp 1219 2992
* 146 1
* 127 5
= 2994 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 912
imp 1372 3000
all 3001
spec 1228 5 1495
spec 3002 584 3003
spec 2993 17 3004
= 267 1
subst 2262 5 0 1495 2345
spec 49 17 1495
subst 2348 0 5 3007 3008
= 1 2980
refl 2743
law 3011
subst 3010 2743 127 1495 3012
subst 3006 2743 0 3009 3013
mp 1496 1495 3014
intro 3015
mp 2985 3005 3016
= 2987 5
imp 3018 89
all 3019
imp 3020 89
subst 3021 127 2743 3013 1495
mp 2984 3017 3022
mp 2979 1495 3023
intro 3024
= 2971 5
imp 3026 89
all 3027
imp 3028 89
= 2987 17
imp 3030 89
all 3031
imp 3032 89
imp 912 3021
imp 3033 3034
* 127 795
* 3036 1
= 3037 17
imp 3038 89
all 3039
imp 3040 89
= 3037 5
imp 3042 89
all 3043
imp 3044 89
imp 912 3045
imp 3041 3046
all 3047
spec 920 922 1495
spec 3048 1 3049
spec 3035 127 3050
= 169 1636
imp 3052 89
all 3053
imp 3054 89
imp 3055 1531
all 3056
all 3057
s 3036
+ 3059 1
s 861
* 3061 5
s 3062
= 3060 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 3036
= 17 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
imp 3076 89
imp 3058 3077
imp 3078 89
imp 3079 89
imp 247 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
= 634 584
imp 3089 89
all 3090
imp 3091 89
+ 635 1
= 3093 591
imp 3094 89
all 3095
imp 3096 89
= 169 1736
imp 3098 89
all 3099
imp 3100 89
imp 3101 1605
all 3102
all 3103
* 267 1234
s 3105
+ 3106 1
s 1281
* 3108 5
s 3109
= 3107 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 3105
= 17 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
imp 3123 89
imp 3104 3124
imp 3125 89
imp 3126 89
imp 247 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 1732 1605
all 3136
all 3137
imp 3138 1752
imp 3139 89
imp 3140 89
imp 247 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 3021
imp 3135 3150
imp 3097 3151
+ 861 1
= 3153 762
imp 3154 89
all 3155
imp 3156 89
= 169 1834
imp 3158 89
all 3159
imp 3160 89
imp 3161 1705
all 3162
all 3163
s 1636
* 3165 5
s 3166
= 634 3167
imp 3168 89
all 3169
imp 3170 89
* 1 3167
+ 3172 127
= 17 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3171 3178
imp 3179 89
imp 3180 89
imp 3164 3181
imp 3182 89
imp 3183 89
imp 247 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 1830 1705
all 3193
all 3194
imp 3195 1850
imp 3196 89
imp 3197 89
imp 247 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 912
imp 3192 3207
imp 3157 3208
all 3209
+ 1281 1
= 3211 112
imp 3212 89
all 3213
imp 3214 89
s 1515
= 169 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 1804
all 3221
all 3222
s 1736
* 3224 5
s 3225
= 634 3226
imp 3227 89
all 3228
imp 3229 89
* 1 3226
+ 3231 127
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3230 3237
imp 3238 89
imp 3239 89
imp 3223 3240
imp 3241 89
imp 3242 89
imp 247 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 1818 912
imp 3251 3252
imp 3215 3253
all 3254
all 3255
imp 1165 1900
all 3257
all 3258
imp 3259 1184
imp 3260 89
imp 3261 89
imp 247 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 1914 912
imp 3270 3271
imp 132 3272
all 3273
all 3274
all 3275
spec 1216 584 1495
spec 3276 371 3277
spec 3256 267 3278
spec 3210 922 3279
spec 3152 1 3280
= 1488 127
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
spec 1965 112 1966
mp 3286 3287 1495
mp 3092 3281 3288
imp 1165 1531
all 3290
all 3291
imp 3292 1184
imp 3293 89
imp 3294 89
imp 247 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 1277 1605
all 3304
all 3305
imp 3306 1297
imp 3307 89
imp 3308 89
imp 247 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
* 112 1234
s 3318
+ 3319 1
= 3320 3110
imp 3321 89
all 3322
imp 3323 89
+ 3115 3318
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
imp 3104 3333
imp 3334 89
imp 3335 89
imp 247 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3317 3344
imp 755 1705
all 3346
all 3347
imp 3348 849
imp 3349 89
imp 3350 89
imp 247 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 865 1705
all 3360
all 3361
* 112 1515
s 3363
+ 3364 1
= 3365 874
imp 3366 89
all 3367
imp 3368 89
+ 879 3363
= 17 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 3377 89
imp 3362 3378
imp 3379 89
imp 3380 89
imp 247 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3359 3389
all 3390
spec 902 584 1495
spec 3391 112 3392
spec 3345 5 3393
mp 3303 3394 1495
mp 3088 3289 3395
mp 2948 3396 1495
mp 3029 3051 3397
imp 3149 1549
spec 3399 1 1495
mp 2948 3400 1495
mp 440 3398 3401
mp 2975 3025 3402
intro 3403
imp 3317 2093
spec 3405 5 1495
mp 3303 3406 1495
mp 2744 3404 3407
mp 89 1495 3408
intro 3409
gen 3410
mp 2950 2969 3411
intro 3412
dne 3413
mp 89 1495 3414
intro 3415
gen 3416
mp 2915 2934 3417
intro 3418
dne 3419
intro 3420
dne 3421
intro 3422
mp 1315 1495 3423
imp 3292 1352
imp 3425 89
imp 3426 89
imp 247 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
spec 2967 17 2968
= 70 267
imp 3439 89
all 3440
imp 3441 89
= 1413 17
imp 3443 89
all 3444
imp 3445 89
imp 912 1417
imp 3446 3447
all 3448
spec 920 5 1495
spec 3449 1 3450
spec 918 127 3451
imp 2937 2794
imp 3453 89
imp 3454 89
imp 247 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
= 1864 267
imp 3464 89
all 3465
imp 3466 89
= 3093 1738
imp 3468 89
all 3469
imp 3470 89
+ 1743 267
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 89
imp 3138 3480
imp 3481 89
imp 3482 89
imp 247 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3317 916
imp 3491 3492
imp 3467 3493
= 2014 584
imp 3495 89
all 3496
imp 3497 89
= 634 1836
imp 3499 89
all 3500
imp 3501 89
+ 1841 127
= 17 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
imp 3510 89
imp 3195 3511
imp 3512 89
imp 3513 89
imp 247 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 1632 1705
all 3523
all 3524
imp 3525 1652
imp 3526 89
imp 3527 89
imp 247 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 912
imp 3522 3537
imp 3498 3538
all 3539
= 2040 112
imp 3541 89
all 3542
imp 3543 89
= 169 1689
imp 3545 89
all 3546
imp 3547 89
imp 3548 1804
all 3549
all 3550
* 3216 5
s 3552
= 634 3553
imp 3554 89
all 3555
imp 3556 89
* 1 3553
+ 3558 127
= 17 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3557 3564
imp 3565 89
imp 3566 89
imp 3551 3567
imp 3568 89
imp 3569 89
imp 247 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 3252
imp 3544 3579
all 3580
all 3581
spec 3276 267 3277
spec 3582 112 3583
spec 3540 5 3584
spec 3494 1 3585
mp 3285 3586 1495
mp 3463 3587 1495
mp 3435 3588 1495
mp 912 3452 3589
spec 438 17 1495
spec 3405 1 1495
mp 3435 3592 1495
mp 1365 3591 3593
intro 3594
mp 440 3590 3595
mp 3442 1495 3596
intro 3597
gen 3598
mp 3437 3438 3599
intro 3600
dne 3601
intro 3602
gen 3603
intro 3604
mp 1316 3424 3605
intro 3606
intro 3607
intro 3608
intro 3609
intro 3610
gen 3611
gen 3612
gen 3613
gen 3614
gen 3615
mp 1328 2913 3616
intro 3617
spec 328 1 1495
= 127 193
imp 3620 89
all 3621
spec 198 112 1495
mp 1372 3623 1495
= 148 17
* 148 193
= 3626 220
* 146 193
* 112 193
= 3628 3629
= 146 112
imp 3630 3631
* 1123 193
= 3633 221
= 1123 5
imp 3634 3635
all 3636
spec 229 148 1495
spec 3637 17 3638
spec 3632 1 3639
= 2994 326
* 146 267
= 3642 1
* 127 112
* 3644 5
* 17 127
* 267 127
* 3647 17
= 3648 1
* 1 267
= 1268 3650
spec 66 127 1495
spec 3651 17 3652
subst 3649 146 3646 3653 1495
* 112 127
* 5 3655
= 1 3648
* 3655 5
* 127 267
* 3659 17
= 3660 1
* 5 127
* 112 3662
* 17 267
* 127 3664
= 3665 1
* 5 112
* 3667 127
* 3646 1
* 17 1413
= 3669 3670
* 148 1
* 112 59
= 3672 3673
all 3674
spec 86 5 1495
spec 3675 112 3676
spec 3671 127 3677
* 148 127
= 3642 3650
= 1413 2384
spec 66 112 1495
spec 3681 5 3682
refl 3679
law 3684
subst 3680 148 3667 3683 3685
= 1 3642
* 127 70
= 2994 3688
* 267 5
* 3690 1
* 267 59
= 3691 3692
all 3693
spec 86 112 1495
spec 3694 5 3695
spec 3689 127 3696
subst 3687 3679 3663 3697 3685
subst 3666 3679 3668 3686 3698
subst 3666 3668 3656 3678 3699
* 112 2995
* 267 17
* 127 3702
= 3703 1413
spec 3651 5 3652
refl 3701
law 3706
subst 3704 2995 3662 3705 3707
* 3659 1
* 127 1268
= 3709 3710
spec 3694 127 3695
spec 3711 5 3712
subst 3661 3701 3663 3708 3713
subst 3661 3663 3656 3700 3714
= 3648 1364
spec 3651 112 3652
refl 3645
law 3718
subst 3716 3644 3655 3717 3719
subst 3649 3658 3656 3715 3720
subst 3657 3645 3656 3721 3719
subst 3643 3668 3656 3678 3686
subst 3643 3656 3645 3722 3723
subst 3643 3645 3646 3654 3724
subst 3641 127 193 1495 3725
mp 3627 3640 3726
mp 3625 1495 3727
intro 3728
gen 3729
mp 3622 3624 3730
intro 3731
dne 3732
mp 909 3619 3733
intro 3734
mp 330 1495 3735
intro 3736
gen 3737
mp 1223 1495 3738
intro 3739
dne 3740
intro 3741
intro 3742
gen 3743
gen 3744
gen 3745
mp 1229 3618 3746
intro 3747
spec 2967 1 2968
= 1413 112
imp 3750 89
all 3751
imp 3752 89
= 3093 1283
imp 3754 89
all 3755
imp 3756 89
+ 1288 267
= 17 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3757 3763
imp 3764 89
imp 3765 89
imp 1534 3766
imp 3767 89
imp 3768 89
imp 247 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
* 584 112
s 3778
+ 3779 1
= 3780 1283
imp 3781 89
all 3782
imp 3783 89
+ 1288 3778
= 17 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3784 3790
imp 3791 89
imp 3792 89
imp 1534 3793
imp 3794 89
imp 3795 89
imp 247 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
* 591 127
s 3805
+ 3806 1
= 3807 1638
imp 3808 89
all 3809
imp 3810 89
+ 1643 3805
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3811 3817
imp 3818 89
imp 3819 89
imp 1635 3820
imp 3821 89
imp 3822 89
imp 247 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
= 2995 1
imp 1663 3832
imp 3831 3833
= 634 1738
imp 3835 89
all 3836
imp 3837 89
+ 1743 127
= 17 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
imp 3846 89
imp 1735 3847
imp 3848 89
imp 3849 89
imp 247 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 1763 104
imp 3858 3859
all 3860
imp 1807 1067
imp 3862 89
imp 3863 89
imp 247 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 1818 104
imp 3872 3873
all 3874
all 3875
spec 1083 584 1495
spec 3876 127 3877
spec 3861 326 3878
spec 3834 17 3879
imp 583 1605
all 3881
all 3882
* 371 5
s 3884
= 3807 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 3805
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
imp 3898 89
imp 3883 3899
imp 3900 89
imp 3901 89
imp 247 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
+ 1515 591
= 169 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 1605
all 3916
all 3917
* 591 112
s 3919
+ 3920 1
+ 795 267
s 3922
* 3923 5
s 3924
= 3921 3925
imp 3926 89
all 3927
imp 3928 89
* 1 3925
+ 3930 3919
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
imp 3938 89
imp 3918 3939
imp 3940 89
imp 3941 89
imp 247 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 2645 3950
+ 1589 584
= 169 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 1705
all 3957
all 3958
* 762 112
s 3960
+ 3961 1
+ 1234 127
s 3963
* 3964 5
s 3965
= 3962 3966
imp 3967 89
all 3968
imp 3969 89
* 1 3966
+ 3971 3960
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3970 3977
imp 3978 89
imp 3979 89
imp 3959 3980
imp 3981 89
imp 3982 89
imp 247 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3359 3991
all 3992
= 3153 1638
imp 3994 89
all 3995
imp 3996 89
+ 1643 584
= 17 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3997 4003
imp 4004 89
imp 4005 89
imp 2937 4006
imp 4007 89
imp 4008 89
imp 247 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 755 1804
all 4018
all 4019
imp 4020 849
imp 4021 89
imp 4022 89
imp 247 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
+ 1689 584
= 169 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 1804
all 4037
all 4038
+ 1515 127
s 4040
* 4041 5
s 4042
= 1125 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 1123
= 17 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
imp 4056 89
imp 4039 4057
imp 4058 89
imp 4059 89
imp 247 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4031 4068
all 4069
all 4070
imp 3149 4071
imp 755 1900
all 4073
all 4074
imp 4075 849
imp 4076 89
imp 4077 89
imp 247 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 1119 1900
all 4087
all 4088
imp 4089 1143
imp 4090 89
imp 4091 89
imp 247 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4086 4100
all 4101
all 4102
imp 3359 4103
all 4104
spec 1160 584 1495
spec 4105 267 4106
spec 4072 112 4107
mp 4017 4108 1495
spec 3993 5 4109
spec 3951 1 4110
mp 2929 4111 1495
subst 3910 547 127 1495 4112
mp 3804 3880 4113
mp 3777 4114 1495
= 326 326
= 1413 2995
imp 4117 89
spec 4118 1 1495
refl 326
law 4120
mp 4116 4119 4121
intro 4122
subst 1272 326 17 4115 4123
mp 3753 1495 4124
intro 4125
gen 4126
mp 2931 3749 4127
intro 4128
dne 4129
mp 330 1495 4130
intro 4131
gen 4132
mp 131 1495 4133
intro 4134
dne 4135
intro 4136
intro 4137
intro 4138
gen 4139
gen 4140
gen 4141
gen 4142
gen 4143
mp 1217 3748 4144
intro 4145
imp 865 1100
all 4147
all 4148
imp 4149 981
imp 4150 89
imp 4151 89
imp 247 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
+ 762 861
= 169 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 1100
all 4166
all 4167
+ 584 633
s 4169
* 4170 5
s 4171
= 1125 4172
imp 4173 89
all 4174
imp 4175 89
* 1 4172
+ 4177 1123
= 17 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
imp 4185 89
imp 4168 4186
imp 4187 89
imp 4188 89
imp 247 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4160 4197
all 4198
imp 1156 4199
all 4200
imp 251 1012
all 4202
all 4203
imp 4204 953
imp 4205 89
imp 4206 89
imp 247 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
+ 591 0
= 169 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 1012
all 4221
all 4222
s 3644
+ 4224 1
+ 267 0
s 4226
* 4227 5
s 4228
= 4225 4229
imp 4230 89
all 4231
imp 4232 89
* 1 4229
+ 4234 3644
= 17 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4233 4240
imp 4241 89
imp 4242 89
imp 4223 4243
imp 4244 89
imp 4245 89
imp 247 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4215 4254
all 4255
ind 1156
+ 762 0
= 169 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 1100
all 4263
all 4264
+ 584 0
s 4266
* 4267 5
s 4268
= 737 4269
imp 4270 89
all 4271
imp 4272 89
* 1 4269
+ 4274 112
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4273 4280
imp 4281 89
imp 4282 89
imp 4265 4283
imp 4284 89
imp 4285 89
imp 247 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
= 1 69
= 70 17
= 1 5
imp 251 1100
all 4298
all 4299
imp 4300 953
imp 4301 89
imp 4302 89
imp 247 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 965
spec 967 112 1495
spec 4312 1 4313
mp 4215 4314 1495
refl 1
law 4316
subst 4297 1 51 4315 4317
spec 53 5 1495
subst 4296 51 1 4318 4319
refl 59
law 4321
subst 4295 59 5 4320 4322
imp 583 1100
all 4324
all 4325
= 3093 3885
imp 4327 89
all 4328
imp 4329 89
+ 3890 267
= 17 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4330 4336
imp 4337 89
imp 4338 89
imp 4326 4339
imp 4340 89
imp 4341 89
imp 247 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
+ 17 0
+ 112 0
= 1 4352
add0 17
law 4354
refl 4351
law 4356
subst 4353 4351 17 4355 4357
subst 4350 17 4351 4358 1495
subst 4294 5 59 4323 4359
intro 4360
gen 4361
mp 4256 4257 4362
= 5 3650
imp 4364 89
imp 1264 4365
imp 4366 89
imp 4367 89
all 4368
= 169 1281
imp 4370 89
all 4371
imp 4372 89
imp 4373 1250
all 4374
all 4375
s 635
* 4377 5
s 4378
= 737 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 112
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
imp 4392 89
imp 4376 4393
imp 4394 89
imp 4395 89
imp 247 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
* 1 584
= 5 4405
imp 4406 89
imp 3435 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4404 4412
imp 865 1531
all 4414
all 4415
imp 4416 981
imp 4417 89
imp 4418 89
imp 247 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
* 1 591
= 5 4428
imp 4429 89
imp 2645 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4427 4435
all 4436
spec 1053 127 1495
spec 4437 5 4438
spec 4413 1 4439
mp 4160 4440 1495
+ 795 1281
= 169 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 1250
all 4447
all 4448
* 584 127
s 4450
+ 4451 1
+ 591 635
s 4453
* 4454 5
s 4455
= 4452 4456
imp 4457 89
all 4458
imp 4459 89
* 1 4456
+ 4461 4450
= 17 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4460 4467
imp 4468 89
imp 4469 89
imp 4449 4470
imp 4471 89
imp 4472 89
imp 247 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
+ 1234 1636
= 169 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 1531
all 4487
all 4488
s 4161
* 4490 5
s 4491
= 737 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 112
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 4505 89
imp 4489 4506
imp 4507 89
imp 4508 89
imp 247 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
* 326 267
* 2995 584
= 4519 1
* 112 3650
* 127 922
= 4522 1413
subst 2262 5 3650 1495 2345
refl 4521
law 4525
subst 4523 3650 5 4524 4526
* 1 869
= 1 4522
= 4522 1
* 1043 267
* 3662 1
* 5 1413
= 4532 4533
spec 86 1 1495
spec 85 112 4535
spec 4534 267 4536
= 4519 4405
spec 3681 1 3682
refl 4518
law 4540
subst 4538 326 1043 4539 4541
= 1 4519
* 2995 1
* 127 59
= 4544 4545
spec 3694 1 3695
spec 4546 267 4547
subst 4543 4518 4521 4548 4541
subst 4530 4518 4531 4542 4549
subst 4530 4531 4528 4537 4550
subst 4529 4521 4528 4551 4526
subst 4520 4531 4528 4537 4542
subst 4520 4528 4521 4552 4553
subst 4520 4521 148 4527 4554
imp 583 1531
all 4556
all 4557
* 3805 795
s 4559
+ 4560 1
= 4561 3885
imp 4562 89
all 4563
imp 4564 89
+ 3890 4559
= 17 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 4573 89
imp 4558 4574
imp 4575 89
imp 4576 89
imp 247 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
s 133
+ 127 168
+ 267 112
s 4588
= 4589 1
+ 17 127
+ 51 4591
+ 267 371
= 1 4593
= 4593 1
+ 51 17
+ 127 4596
+ 51 112
+ 267 4598
= 4599 1
+ 51 133
+ 51 4588
= 4602 304
+ 1 267
= 1329 4604
spec 15 127 1495
spec 4605 17 4606
refl 4601
law 4608
subst 4603 133 4591 4607 4609
+ 267 304
+ 51 1329
= 4611 4612
+ 584 8
+ 5 1488
= 4614 4615
all 4616
spec 34 127 1495
spec 4617 51 4618
spec 4613 17 4619
subst 4600 4601 4592 4610 4620
= 4593 1329
= 371 1
+ 17 51
+ 1 112
= 113 4625
spec 15 17 1495
spec 4626 51 4627
+ 112 51
= 1 4629
= 4629 1
s 4351
s 4352
= 4633 193
refl 4632
law 4635
subst 4634 4351 17 4355 4636
addS 17 0
law 4638
subst 4631 4632 168 4637 4639
refl 4624
law 4641
subst 4630 4624 168 4640 4642
subst 4623 4624 4596 4628 4643
refl 4587
law 4645
subst 4622 168 4596 4644 4646
subst 4595 4597 4592 4621 4647
subst 4594 4587 4592 4648 4646
+ 4591 51
+ 112 267
+ 4651 51
= 4652 1
+ 51 127
+ 17 4654
+ 112 304
+ 51 113
= 4656 4657
+ 127 8
+ 5 128
= 4659 4660
all 4661
spec 34 17 1495
spec 4662 51 4663
spec 4658 127 4664
+ 127 51
+ 17 4666
+ 267 51
+ 112 4668
= 4669 113
spec 4605 51 4606
refl 4667
law 4672
subst 4670 4666 4654 4671 4673
+ 4651 1
+ 112 1329
= 4675 4676
+ 127 5
+ 4678 1
= 4679 4659
all 4680
spec 23 17 1495
spec 4681 127 4682
spec 4677 51 4683
subst 4653 4667 4655 4674 4684
subst 4653 4655 4592 4665 4685
s 4591
= 1 4652
+ 4591 0
s 4689
+ 4651 0
s 4691
= 4692 193
add0 4591
law 4694
refl 4690
law 4696
subst 4693 4689 4591 4695 4697
addS 4591 0
law 4699
subst 4653 4690 4687 4698 4700
refl 4650
law 4702
subst 4688 4650 4687 4701 4703
= 4589 193
refl 4586
law 4706
subst 4705 133 4591 4607 4707
subst 4590 4687 4650 4704 4708
subst 4590 4650 4592 4686 4709
subst 4590 4592 4587 4649 4710
+ 795 591
= 169 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 1250
all 4717
all 4718
+ 591 267
s 4720
* 4721 5
s 4722
= 3780 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 3778
= 17 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
imp 4736 89
imp 4719 4737
imp 4738 89
imp 4739 89
imp 247 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
+ 1234 762
= 169 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 1531
all 4754
all 4755
s 1115
* 4757 5
s 4758
= 737 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 112
= 17 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
imp 4772 89
imp 4756 4773
imp 4774 89
imp 4775 89
imp 247 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
s 4749
= 169 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 1531
all 4790
all 4791
* 112 795
s 4793
+ 4794 1
s 4757
* 4796 5
s 4797
= 4795 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 4793
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 89
imp 4792 4812
imp 4813 89
imp 4814 89
imp 247 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4784 4823
imp 865 1605
all 4825
all 4826
= 3320 874
imp 4828 89
all 4829
imp 4830 89
+ 879 3318
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 89
imp 4827 4840
imp 4841 89
imp 4842 89
imp 247 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 2964 4851
all 4852
spec 902 267 1495
spec 4853 133 4854
spec 4824 326 4855
= 3921 4759
imp 4857 89
all 4858
imp 4859 89
+ 4764 3919
= 17 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
imp 4868 89
imp 4756 4869
imp 4870 89
imp 4871 89
imp 247 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 3435 4880
spec 4881 1 1495
mp 1264 4882 1495
mp 4748 4856 4883
subst 4585 4586 4587 4711 4884
subst 4517 4518 148 4555 4885
intro 4886
mp 4364 1495 1495
intro 4888
intro 4889
mp 4366 1495 4890
intro 4891
dne 4892
mp 4364 4887 4893
intro 4894
mp 1264 1495 1495
intro 4896
intro 4897
mp 4366 1495 4898
intro 4899
dne 4900
mp 1264 4895 4901
intro 4902
mp 4367 4903 1495
mp 4481 1495 4904
intro 4905
gen 4906
mp 4369 4441 4907
intro 4908
dne 4909
intro 4910
gen 4911
intro 4912
gen 4913
mp 4201 4363 4914
intro 4915
gen 4916
gen 4917
gen 4918
mp 1161 4146 4919
intro 4920
imp 4373 1012
all 4922
all 4923
= 634 4379
imp 4925 89
all 4926
imp 4927 89
+ 4384 127
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4928 4934
imp 4935 89
imp 4936 89
imp 4924 4937
imp 4938 89
imp 4939 89
imp 247 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4924 4393
imp 4949 89
imp 4950 89
imp 247 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 104
imp 4948 4960
all 4961
all 4962
imp 1082 4963
all 4964
imp 251 845
all 4966
all 4967
= 634 234
imp 4969 89
all 4970
imp 4971 89
+ 239 127
= 17 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 4980 89
imp 4968 4981
imp 4982 89
imp 4983 89
imp 247 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4968 953
imp 4993 89
imp 4994 89
imp 247 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 104
imp 4992 5004
all 5005
all 5006
ind 1082
= 17 1
imp 4215 965
spec 967 17 1495
spec 5010 1 5011
mp 5003 5012 1495
subst 4297 1 51 5013 4317
spec 5010 5 5011
mp 4992 5015 1495
subst 5009 51 1 5014 5016
intro 5017
intro 5018
gen 5019
gen 5020
mp 5007 5008 5021
imp 1168 1352
imp 5023 89
imp 5024 89
imp 247 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
= 17 2384
imp 5034 89
imp 5033 5035
imp 5036 89
imp 5037 89
all 5038
imp 3055 1100
all 5040
all 5041
= 737 3063
imp 5043 89
all 5044
imp 5045 89
+ 3068 112
= 17 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5046 5052
imp 5053 89
imp 5054 89
imp 5042 5055
imp 5056 89
imp 5057 89
imp 247 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 1308 4365
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5066 5071
imp 865 1250
all 5073
all 5074
imp 5075 981
imp 5076 89
imp 5077 89
imp 247 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 1575 4407
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5086 5091
all 5092
spec 1053 112 1495
spec 5093 17 5094
spec 5072 5 5095
mp 4948 5096 1495
= 17 3650
imp 5098 89
imp 1308 5099
imp 5100 89
imp 5101 89
all 5102
= 634 3063
imp 5104 89
all 5105
imp 5106 89
+ 3068 127
= 17 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5107 5113
imp 5114 89
imp 5115 89
imp 5042 5116
imp 5117 89
imp 5118 89
imp 247 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 3101 1250
all 5128
all 5129
= 737 3110
imp 5131 89
all 5132
imp 5133 89
+ 3115 112
= 17 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5134 5140
imp 5141 89
imp 5142 89
imp 5130 5143
imp 5144 89
imp 5145 89
imp 247 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 2948 4407
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5154 5159
spec 4437 112 4438
spec 5160 5 5161
mp 5127 5162 1495
= 112 17
* 17 584
= 5165 1
= 1 112
mp 5098 1495 1495
intro 5168
intro 5169
mp 5100 1495 5170
intro 5171
dne 5172
refl 17
law 5174
subst 5167 17 3650 5173 5175
= 5165 4405
imp 1280 2768
imp 5178 89
imp 5179 89
imp 247 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
= 3093 1638
imp 5189 89
all 5190
imp 5191 89
+ 1643 267
= 17 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
imp 5200 89
imp 2937 5201
imp 5202 89
imp 5203 89
imp 247 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 2948 5009
imp 5212 5213
imp 3138 3847
imp 5215 89
imp 5216 89
imp 247 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 3149 104
imp 5225 5226
all 5227
spec 5228 5 1495
spec 5214 1 5229
= 112 268
imp 5231 89
imp 5188 5232
mp 5188 1495 1495
intro 5234
intro 5235
mp 5233 1495 5236
intro 5237
dne 5238
mp 5188 5230 5239
mp 1308 1495 1495
intro 5241
intro 5242
mp 5100 1495 5243
intro 5244
dne 5245
mp 1308 5240 5246
refl 268
law 5248
subst 5177 5 1 5247 5249
subst 5166 3650 17 5176 5250
mp 5231 1495 1495
intro 5252
intro 5253
mp 5233 1495 5254
intro 5255
dne 5256
subst 1510 268 17 5251 5257
mp 5164 1495 5258
intro 5259
gen 5260
mp 5103 5163 5261
intro 5262
dne 5263
mp 37 1495 5264
intro 5265
gen 5266
mp 5039 5097 5267
intro 5268
dne 5269
intro 5270
intro 5271
gen 5272
gen 5273
intro 5274
gen 5275
mp 4965 5022 5276
gen 5277
mp 1084 4921 5278
intro 5279
imp 5039 89
= 112 3650
imp 5282 89
imp 1308 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
* 635 17
s 5289
= 7 5290
imp 5291 89
all 5292
imp 5293 89
* 1 5290
+ 5295 5
= 112 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5294 5301
imp 5302 89
imp 5303 89
all 5304
= 267 259
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 257 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
all 5315
spec 408 5 1495
spec 5316 1 5317
spec 406 112 5318
= 127 4405
imp 5320 89
imp 2948 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
spec 5324 1 1495
= 127 240
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 238 5332
imp 5333 89
= 584 259
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 257 5339
imp 5340 89
= 584 1092
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 1091 5346
imp 5347 89
imp 5341 5348
imp 1165 5349
all 5350
all 5351
= 169 1170
imp 5353 89
all 5354
imp 5355 89
+ 1175 17
= 127 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 89
imp 5352 5365
imp 5366 89
imp 5367 89
imp 5334 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
spec 1306 17 1495
* 51 17
s 5375
= 232 5376
imp 5377 89
all 5378
imp 5379 89
* 1 5376
+ 5381 51
= 112 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5380 5387
imp 5388 89
* 271 127
s 5390
= 999 5391
imp 5392 89
all 5393
imp 5394 89
* 1 5391
+ 5396 997
= 267 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5395 5402
imp 5403 89
imp 819 5404
imp 996 5405
all 5406
all 5407
imp 5408 5304
imp 5409 89
imp 5410 89
imp 5389 5411
imp 5412 89
spec 5371 5 1495
mp 5389 1495 1495
= 737 1636
imp 5416 89
all 5417
imp 5418 89
= 7 456
imp 5420 89
all 5421
imp 5422 89
* 1 456
+ 5424 5
= 584 5425
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 5423 5430
imp 5431 89
s 371
* 5433 267
s 5434
= 1087 5435
imp 5436 89
all 5437
imp 5438 89
* 1 5435
+ 5440 1085
= 584 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5439 5446
imp 5447 89
imp 5432 5448
imp 5419 5449
* 271 584
s 5451
= 1237 5452
imp 5453 89
all 5454
imp 5455 89
* 1 5452
+ 5457 1235
= 591 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5456 5463
imp 5464 89
imp 600 5465
imp 3101 5466
all 5467
spec 5468 5 1495
spec 5450 1 5469
= 1864 1281
imp 5471 89
all 5472
imp 5473 89
= 737 762
imp 5475 89
all 5476
imp 5477 89
= 2014 5
imp 5479 89
all 5480
imp 5481 89
= 737 5
imp 5483 89
all 5484
imp 5485 89
imp 5482 5486
imp 5478 5487
= 634 17
imp 5489 89
all 5490
imp 5491 89
= 634 5
imp 5493 89
all 5494
imp 5495 89
imp 108 5496
imp 5492 5497
all 5498
spec 125 6 1495
spec 5499 584 5500
spec 5488 861 5501
mp 996 5502 1495
spec 102 584 1495
mp 5474 5503 5504
mp 4373 5470 5505
mp 819 5506 1495
intro 5507
intro 5508
gen 5509
gen 5510
mp 5408 1495 5511
mp 5303 5512 1495
intro 5513
mp 5410 5415 5514
intro 5515
mp 5413 5414 5516
intro 5517
mp 5373 5374 5518
intro 5519
mp 1308 1495 5520
* 4377 17
s 5522
= 924 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 922
= 112 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
= 634 5523
imp 5537 89
all 5538
imp 5539 89
+ 5528 127
= 112 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
* 3061 112
s 5549
= 3093 5550
imp 5551 89
all 5552
imp 5553 89
* 1 5550
+ 5555 267
= 127 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5554 5561
imp 5562 89
= 7 5550
imp 5564 89
all 5565
imp 5566 89
+ 5555 5
= 127 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5575 1510
imp 5563 5576
* 3108 127
s 5578
= 169 5579
imp 5580 89
all 5581
imp 5582 89
* 1 5579
+ 5584 17
= 267 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5583 5590
imp 5591 89
= 7 5579
imp 5593 89
all 5594
imp 5595 89
+ 5584 5
= 267 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5596 5602
imp 5603 89
imp 5604 104
imp 5592 5605
all 5606
= 169 456
imp 5608 89
all 5609
imp 5610 89
+ 5424 17
= 584 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5611 5617
imp 5618 89
imp 5432 104
imp 5619 5620
all 5621
all 5622
= 591 534
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 532 5628
imp 5629 89
= 591 689
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 688 5635
imp 5636 89
imp 5637 104
imp 5630 5638
all 5639
all 5640
all 5641
spec 702 17 1495
spec 5642 5 5643
spec 5623 633 5644
spec 5607 112 5645
spec 5577 3650 5646
mp 5548 5647 1495
= 3093 635
imp 5649 89
all 5650
imp 5651 89
= 3153 861
imp 5653 89
all 5654
imp 5655 89
* 861 112
s 5657
= 7 5658
imp 5659 89
all 5660
imp 5661 89
* 1 5658
+ 5663 5
= 127 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5662 5669
imp 5670 89
= 832 5550
imp 5672 89
all 5673
imp 5674 89
+ 5555 830
= 127 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5675 5681
imp 5682 89
imp 5671 5683
imp 5656 5684
imp 4373 5405
all 5686
spec 5687 127 1495
spec 5685 1 5688
spec 92 633 1495
mp 5652 5689 5690
mp 5303 5691 1495
mp 5536 5648 5692
mp 5282 5521 5693
intro 5694
mp 5285 5327 5695
intro 5696
mp 5326 1495 5697
intro 5698
gen 5699
mp 5305 5319 5700
intro 5701
dne 5702
intro 5703
mp 980 1495 1495
intro 5705
intro 5706
mp 982 1495 5707
intro 5708
dne 5709
mp 980 5704 5710
intro 5711
mp 868 1495 1495
intro 5713
intro 5714
mp 982 1495 5715
intro 5716
dne 5717
mp 868 5712 5718
intro 5719
mp 983 1495 1495
intro 5721
intro 5722
mp 985 1495 5723
intro 5724
dne 5725
mp 983 5720 5726
intro 5727
mp 247 1495 1495
intro 5729
intro 5730
mp 985 1495 5731
intro 5732
dne 5733
mp 247 5728 5734
intro 5735
mp 986 5736 1495
mp 5288 1495 5737
intro 5738
gen 5739
mp 988 1495 5740
intro 5741
dne 5742
mp 5281 1495 5743
intro 5744
gen 5745
mp 991 1495 5746
intro 5747
dne 5748
intro 5749
gen 5750
gen 5751
gen 5752
mp 1054 5280 5753
intro 5754
= 5 51
= 17 51
= 634 5376
imp 5758 89
all 5759
imp 5760 89
+ 5381 127
= 112 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5761 5767
imp 5768 89
= 7 5376
imp 5770 89
all 5771
imp 5772 89
+ 5381 5
= 112 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5773 5779
imp 5780 89
= 112 1
imp 5781 5782
imp 5769 5783
* 51 112
s 5785
= 169 5786
imp 5787 89
all 5788
imp 5789 89
* 1 5786
+ 5791 17
= 127 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5790 5797
imp 5798 89
= 7 5786
imp 5800 89
all 5801
imp 5802 89
+ 5791 5
= 127 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5803 5809
imp 5810 89
imp 5811 104
imp 5799 5812
all 5813
= 584 534
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 532 5819
imp 5820 89
= 584 689
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 688 5826
imp 5827 89
imp 5828 104
imp 5821 5829
all 5830
all 5831
all 5832
spec 702 5 1495
spec 5833 1 5834
spec 700 0 5835
spec 5814 17 5836
spec 5784 51 5837
mp 952 5838 1495
mp 247 5839 1495
intro 5840
mp 952 1495 1495
intro 5842
intro 5843
mp 954 1495 5844
intro 5845
dne 5846
mp 952 5841 5847
intro 5848
mp 940 1495 1495
intro 5850
intro 5851
mp 954 1495 5852
intro 5853
dne 5854
mp 940 5849 5855
intro 5856
mp 955 1495 1495
intro 5858
intro 5859
mp 957 1495 5860
intro 5861
dne 5862
mp 955 5857 5863
intro 5864
mp 957 1495 5731
intro 5866
dne 5867
mp 247 5865 5868
intro 5869
mp 958 5870 1495
mp 5757 1495 5871
intro 5872
gen 5873
mp 960 1495 5874
intro 5875
dne 5876
mp 5756 1495 5877
intro 5878
gen 5879
mp 963 1495 5880
intro 5881
dne 5882
intro 5883
gen 5884
gen 5885
mp 968 5755 5886
intro 5887
= 1268 112
imp 5889 89
all 5890
imp 5891 89
= 4545 17
spec 5890 59 1495
* 267 69
= 5895 1
* 3702 5
= 5897 1
= 5897 64
refl 4544
law 5900
subst 5899 2995 112 1495 5901
subst 5898 326 17 1495 5902
= 1 5897
* 3702 1
* 267 70
= 5905 5906
* 584 5
* 5908 1
* 584 59
= 5909 5910
all 5911
spec 86 127 1495
spec 5912 5 5913
spec 5907 1 5914
subst 5904 4544 4545 5915 5901
subst 5896 4544 17 5903 5916
mp 5893 5894 5917
intro 5918
mp 5892 1495 5919
intro 5920
gen 5921
mp 329 1495 5922
intro 5923
dne 5924
mp 3446 1495 5925
intro 5926
gen 5927
mp 329 1495 5928
intro 5929
dne 5930
intro 5931
intro 5932
gen 5933
gen 5934
gen 5935
mp 921 5888 5936
intro 5937
imp 992 89
all 5939
imp 5940 89
imp 906 5941
all 5942
imp 964 89
all 5944
imp 5945 89
ind 906
spec 5944 51 1495
spec 302 1 1495
mp 302 5948 5949
intro 5950
mp 5946 5947 5951
imp 4959 89
all 5953
imp 5954 89
spec 5953 1364 1495
* 112 584
s 5957
+ 5958 1
= 5959 4379
imp 5960 89
all 5961
imp 5962 89
+ 4384 5957
= 17 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
imp 5971 89
imp 4924 5972
imp 5973 89
imp 5974 89
imp 247 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 1042 5983
* 112 591
s 5985
+ 5986 1
= 5987 874
imp 5988 89
all 5989
imp 5990 89
+ 879 5985
= 17 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5991 5997
imp 5998 89
imp 5999 89
imp 4149 6000
imp 6001 89
imp 6002 89
imp 247 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 1114 6011
all 6012
spec 902 17 1495
spec 6013 5 6014
spec 5984 1 6015
mp 860 6016 1495
mp 899 5956 6017
intro 6018
mp 5955 1495 6019
intro 6020
gen 6021
mp 905 1495 6022
intro 6023
dne 6024
intro 6025
gen 6026
mp 5943 5952 6027
gen 6028
mp 908 5938 6029
intro 6030
* 127 584
s 6032
+ 6033 1
= 6034 4379
imp 6035 89
all 6036
imp 6037 89
+ 4384 6032
= 17 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6038 6044
imp 6045 89
imp 6046 89
imp 4924 6047
imp 6048 89
imp 6049 89
imp 247 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
* 267 591
s 6059
+ 6060 1
= 6061 3063
imp 6062 89
all 6063
imp 6064 89
+ 3068 6059
= 17 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
imp 6073 89
imp 5042 6074
imp 6075 89
imp 6076 89
imp 247 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
= 7 453
imp 6086 89
all 6087
imp 6088 89
* 1 453
+ 6090 5
= 584 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
imp 6098 266
imp 3055 6099
all 6100
all 6101
imp 6102 89
imp 6073 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 600 266
imp 3101 6111
all 6112
all 6113
imp 6114 89
imp 5142 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
= 795 764
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 761 6128
imp 6129 89
imp 6130 266
imp 755 6131
all 6132
all 6133
imp 6134 89
imp 751 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
all 6143
all 6144
spec 787 5 1495
spec 6145 1 6146
spec 785 371 6147
spec 6123 3646 6148
* 584 762
s 6150
+ 6151 1
= 6152 3110
imp 6153 89
all 6154
imp 6155 89
+ 3115 6150
= 17 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6156 6162
imp 6163 89
imp 6164 89
imp 5130 6165
imp 6166 89
imp 6167 89
imp 247 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 3161 1531
all 6177
all 6178
* 591 795
s 6180
+ 6181 1
= 6182 3167
imp 6183 89
all 6184
imp 6185 89
+ 3172 6180
= 17 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6186 6192
imp 6193 89
imp 6194 89
imp 6179 6195
imp 6196 89
imp 6197 89
imp 247 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
= 112 240
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 238 6211
imp 6212 89
= 267 1242
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 1241 6218
imp 6219 89
imp 5312 6220
imp 3101 6221
all 6222
all 6223
= 112 6157
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6156 6229
imp 6230 89
imp 6231 89
imp 6224 6232
imp 6233 89
imp 6234 89
imp 6213 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
spec 6204 5 1495
spec 6238 1 1495
= 232 5786
imp 6243 89
all 6244
imp 6245 89
+ 5791 51
= 127 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6246 6252
imp 6253 89
= 304 861
imp 6255 89
all 6256
imp 6257 89
= 304 1281
imp 6259 89
all 6260
imp 6261 89
* 51 127
s 6263
= 7 6264
imp 6265 89
all 6266
imp 6267 89
* 1 6264
+ 6269 5
= 267 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6268 6275
imp 6276 89
imp 6277 5781
imp 6262 6278
spec 6101 0 1495
spec 6279 51 6280
spec 308 267 1495
mp 6258 6281 6282
mp 6254 6283 1495
mp 247 1495 6284
= 5 591
imp 6286 89
* 271 267
s 6288
= 1087 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 1085
= 584 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
+ 271 1
= 6303 1636
imp 6304 89
all 6305
imp 6306 89
+ 5433 1
= 6308 1736
imp 6309 89
all 6310
imp 6311 89
* 5433 584
s 6313
= 7 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 5
= 591 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
* 5433 127
s 6328
= 7 6329
imp 6330 89
all 6331
imp 6332 89
* 1 6329
+ 6334 5
= 267 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
imp 6327 6342
imp 6312 6343
* 1 762
imp 771 6098
imp 3161 6346
all 6347
spec 6348 6 1495
spec 6344 6345 6349
= 6308 6
imp 6351 89
all 6352
imp 6353 89
imp 5486 6354
spec 175 6 1495
spec 6355 591 6356
mp 1165 6357 1495
mp 6307 6350 6358
= 737 795
imp 6360 89
all 6361
imp 6362 89
* 371 584
s 6364
= 7 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 5
= 591 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
= 1237 6314
imp 6379 89
all 6380
imp 6381 89
+ 6319 1235
= 591 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
imp 6378 6390
imp 6363 6391
* 271 591
s 6393
= 1518 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 1516
= 762 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
imp 771 6407
imp 1632 6408
all 6409
spec 6410 5 1495
spec 6392 1 6411
mp 1165 6412 1495
all 6348
imp 3220 805
all 6415
all 6416
= 737 1736
imp 6418 89
all 6419
imp 6420 89
imp 696 6378
imp 6421 6422
imp 6417 6423
s 1589
= 169 6425
imp 6426 89
all 6427
imp 6428 89
* 168 795
s 6430
= 7 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 5
= 1234 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
imp 6444 771
imp 6429 6445
all 6446
all 6447
imp 6098 771
imp 3161 6449
imp 6448 6450
all 6451
* 168 1234
s 6453
= 7 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 5
= 1515 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
imp 6467 804
imp 583 6468
all 6469
all 6470
imp 600 804
imp 812 6472
imp 6471 6473
all 6474
all 6475
* 168 1515
s 6477
= 7 6478
imp 6479 89
all 6480
imp 6481 89
* 1 6478
+ 6483 5
= 1589 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6482 6489
imp 6490 89
= 1234 593
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 590 6496
imp 6497 89
imp 6491 6498
imp 583 6499
all 6500
all 6501
= 762 715
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 713 6507
imp 6508 89
imp 6509 6444
imp 812 6510
imp 6502 6511
all 6512
all 6513
all 6514
* 168 1589
s 6516
= 7 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 5
= 1689 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
imp 6530 600
imp 583 6531
all 6532
all 6533
imp 819 6467
imp 812 6535
imp 6534 6536
all 6537
all 6538
all 6539
all 6540
= 1788 797
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 794 6546
imp 6547 89
imp 6548 600
imp 583 6549
all 6550
all 6551
= 1589 593
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 590 6557
imp 6558 89
imp 819 6559
imp 812 6560
imp 6552 6561
all 6562
all 6563
all 6564
all 6565
all 6566
spec 828 267 1495
spec 6567 127 6568
spec 6541 112 6569
spec 6515 17 6570
spec 6476 1281 6571
spec 6452 5 6572
spec 6424 1 6573
mp 6414 6574 1495
mp 3055 6575 1495
mp 266 6576 1495
mp 6098 6413 6577
mp 6302 6359 6578
intro 6579
= 25 762
imp 6581 89
all 6582
imp 6583 89
imp 5009 89
imp 6585 5486
imp 121 6586
spec 210 5 1495
spec 6587 591 6588
= 737 6
imp 6590 89
all 6591
imp 6592 89
imp 6593 121
spec 340 5 1495
spec 6594 591 6595
mp 3055 6596 1495
mp 6584 6589 6597
mp 6287 6598 1495
mp 1165 6580 6599
mp 1099 1495 6600
intro 6601
* 17 1234
s 6603
+ 6604 1
s 6
* 6606 127
s 6607
= 6605 6608
imp 6609 89
all 6610
imp 6611 89
* 1 6608
+ 6613 6603
= 267 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6612 6619
imp 6620 89
subst 2262 5 591 1495 2345
* 3224 127
s 6623
= 1237 6624
imp 6625 89
all 6626
imp 6627 89
* 1 6624
+ 6629 1235
= 267 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6628 6635
imp 6636 89
* 1636 112
s 6638
= 7 6639
imp 6640 89
all 6641
imp 6642 89
* 1 6639
+ 6644 5
= 127 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
= 3211 6639
imp 6653 89
all 6654
imp 6655 89
+ 6644 591
= 127 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6656 6662
imp 6663 89
+ 1636 1
* 1736 127
s 6666
= 6665 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 762
= 267 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
= 7 6667
imp 6681 89
all 6682
imp 6683 89
+ 6672 5
= 267 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
= 591 1
imp 6692 6693
imp 6680 6694
* 1834 267
s 6696
= 169 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 17
= 584 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
= 7 6697
imp 6711 89
all 6712
imp 6713 89
+ 6702 5
= 584 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6714 6720
imp 6721 89
imp 6722 104
imp 6710 6723
all 6724
= 169 6365
imp 6726 89
all 6727
imp 6728 89
+ 6370 17
= 591 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
imp 6378 104
imp 6737 6738
all 6739
all 6740
= 762 534
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 532 6746
imp 6747 89
= 762 689
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 688 6753
imp 6754 89
imp 6755 104
imp 6748 6756
all 6757
all 6758
all 6759
spec 702 112 1495
spec 6760 17 6761
spec 6741 591 6762
spec 6725 584 6763
spec 6695 1 6764
* 1636 267
s 6766
= 3211 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 591
= 584 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
= 6665 1636
imp 6781 89
all 6782
imp 6783 89
+ 1736 1
= 6785 1736
imp 6786 89
all 6787
imp 6788 89
* 1736 584
s 6790
= 7 6791
imp 6792 89
all 6793
imp 6794 89
* 1 6791
+ 6796 5
= 591 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6795 6802
imp 6803 89
imp 6804 6692
imp 6789 6805
spec 6348 591 1495
spec 6806 584 6807
spec 92 1281 1495
mp 6784 6808 6809
mp 6780 6810 1495
mp 6664 6765 6811
= 169 497
imp 6813 89
all 6814
imp 6815 89
* 1 497
+ 6817 17
= 267 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6816 6823
imp 6824 89
subst 6825 5 591 1495 1495
mp 6652 6812 6826
subst 6637 584 1 6827 1495
subst 6621 591 5 6622 6828
mp 1099 1495 6829
intro 6830
mp 6287 6602 6831
intro 6832
dne 6833
intro 6834
intro 6835
gen 6836
gen 6837
mp 5042 1495 6838
mp 6073 6839 1495
intro 6840
mp 6076 6285 6841
intro 6842
mp 6079 6242 6843
intro 6844
mp 6240 6241 6845
intro 6846
intro 6847
mp 6102 1495 1495
intro 6849
intro 6850
mp 6104 1495 6851
intro 6852
dne 6853
mp 6102 6848 6854
intro 6855
mp 6073 1495 1495
intro 6857
intro 6858
mp 6104 1495 6859
intro 6860
dne 6861
mp 6073 6856 6862
intro 6863
mp 6105 6864 1495
mp 6206 1495 6865
intro 6866
gen 6867
mp 6107 1495 6868
intro 6869
dne 6870
mp 6176 1495 6871
intro 6872
gen 6873
mp 6110 6149 6874
intro 6875
dne 6876
intro 6877
mp 751 1495 1495
intro 6879
intro 6880
mp 850 1495 6881
intro 6882
dne 6883
mp 751 6878 6884
intro 6885
mp 848 1495 1495
intro 6887
intro 6888
mp 850 1495 6889
intro 6890
dne 6891
mp 848 6886 6892
intro 6893
mp 851 1495 1495
intro 6895
intro 6896
mp 853 1495 6897
intro 6898
dne 6899
mp 851 6894 6900
intro 6901
mp 853 1495 5731
intro 6903
dne 6904
mp 247 6902 6905
intro 6906
mp 854 6907 1495
mp 6085 1495 6908
intro 6909
gen 6910
mp 856 1495 6911
intro 6912
dne 6913
mp 6058 1495 6914
intro 6915
gen 6916
mp 859 1495 6917
intro 6918
dne 6919
intro 6920
gen 6921
gen 6922
gen 6923
mp 903 6031 6924
intro 6925
* 371 591
s 6927
= 7 6928
imp 6929 89
all 6930
imp 6931 89
* 1 6928
+ 6933 5
= 762 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6932 6939
imp 6940 89
imp 6941 89
all 6942
imp 804 89
all 6944
imp 6945 89
= 1234 259
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 257 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
all 6956
spec 408 584 1495
spec 6957 267 6958
spec 6946 5 6959
= 169 6928
imp 6961 89
all 6962
imp 6963 89
+ 6933 17
= 762 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
* 633 762
s 6973
= 7 6974
imp 6975 89
all 6976
imp 6977 89
* 1 6974
+ 6979 5
= 795 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6978 6985
imp 6986 89
* 633 584
s 6988
= 169 6989
imp 6990 89
all 6991
imp 6992 89
* 1 6989
+ 6994 17
= 591 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6993 7000
imp 7001 89
= 7 6989
imp 7003 89
all 7004
imp 7005 89
+ 6994 5
= 591 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
imp 7014 104
imp 7002 7015
* 635 591
s 7017
= 169 7018
imp 7019 89
all 7020
imp 7021 89
* 1 7018
+ 7023 17
= 762 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7022 7029
imp 7030 89
= 7 7018
imp 7032 89
all 7033
imp 7034 89
+ 7023 5
= 762 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7035 7041
imp 7042 89
imp 7043 104
imp 7031 7044
all 7045
* 371 762
s 7047
= 169 7048
imp 7049 89
all 7050
imp 7051 89
* 1 7048
+ 7053 17
= 795 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 7052 7059
imp 7060 89
= 7 7048
imp 7062 89
all 7063
imp 7064 89
+ 7053 5
= 795 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
imp 7073 104
imp 7061 7074
all 7075
all 7076
= 1234 534
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 532 7082
imp 7083 89
= 1234 689
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 688 7089
imp 7090 89
imp 7091 104
imp 7084 7092
all 7093
all 7094
all 7095
spec 702 267 1495
spec 7096 127 7097
spec 7077 17 7098
spec 7046 1 7099
spec 7016 5 7100
= 737 127
imp 7102 89
all 7103
imp 7104 89
= 634 267
imp 7106 89
all 7107
imp 7108 89
imp 6987 7014
imp 7109 7110
imp 755 6445
all 7112
spec 7113 17 1495
spec 7111 1 7114
mp 7105 7115 1495
mp 6941 7116 1495
mp 5432 7101 7117
mp 5619 7118 1495
subst 6987 1 5 7119 1495
mp 6972 1495 7120
intro 7121
gen 7122
mp 6943 6960 7123
intro 7124
dne 7125
intro 7126
intro 7127
intro 7128
gen 7129
gen 7130
gen 7131
gen 7132
gen 7133
gen 7134
gen 7135
mp 829 6926 7136
intro 7137
imp 436 356
imp 317 7139
all 7140
+ 267 17
+ 7142 1
= 7143 5
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
imp 7150 89
imp 317 7151
imp 7152 89
imp 7153 89
all 7154
+ 584 112
+ 7156 1
= 7157 5
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 359 7162
imp 7163 89
imp 7164 89
imp 317 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
spec 369 113 1495
spec 7170 5 7171
imp 804 266
imp 996 7173
all 7174
all 7175
imp 7176 89
imp 1066 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 771 722
imp 755 7186
all 7187
all 7188
imp 7189 89
all 7190
imp 1509 356
imp 317 7192
all 7193
= 1488 5
imp 7195 89
all 7196
imp 7197 89
imp 804 722
imp 996 7199
all 7200
all 7201
imp 7202 89
all 7203
imp 7204 89
imp 7198 7205
imp 7194 7206
imp 317 7207
imp 6444 722
imp 583 7209
all 7210
all 7211
imp 7212 89
all 7213
imp 7214 89
imp 1959 7215
imp 359 7216
imp 317 7217
all 7218
= 1515 593
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 590 7224
imp 7225 89
imp 7226 722
imp 583 7227
all 7228
all 7229
imp 7230 89
all 7231
imp 7232 89
imp 5482 7233
imp 359 7234
imp 317 7235
all 7236
all 7237
spec 735 127 1495
spec 7238 112 7239
spec 7219 17 7240
spec 7208 1 7241
mp 317 7242 1495
mp 7141 7243 1495
= 1329 7142
imp 7245 89
all 7246
imp 7247 89
= 1488 7156
imp 7249 89
all 7250
imp 7251 89
imp 7161 7198
imp 7252 7253
imp 108 1959
imp 1868 7255
all 7256
spec 125 127 1495
spec 7257 4678 7258
spec 7254 1 7259
= 4678 4678
spec 7246 5 1495
refl 4678
law 7263
mp 7261 7262 7264
intro 7265
mp 7248 7260 7266
mp 7147 7267 1495
mp 1505 7244 7268
= 3093 1170
imp 7270 89
all 7271
imp 7272 89
+ 1175 267
= 17 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7273 7279
imp 7280 89
imp 6444 266
imp 1165 7282
all 7283
all 7284
imp 7285 89
imp 7281 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
* 635 112
s 7295
= 634 7296
imp 7297 89
all 7298
imp 7299 89
* 1 7296
+ 7301 127
= 5 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7300 7307
imp 7308 89
= 127 6091
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 6089 7314
imp 7315 89
= 112 6091
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 6089 7321
imp 7322 89
imp 7316 7323
imp 996 7324
all 7325
all 7326
imp 7327 89
imp 7309 7328
imp 7329 89
imp 7330 89
all 7331
imp 1509 488
imp 317 7333
all 7334
= 8 584
imp 7336 89
all 7337
imp 7338 89
imp 7339 569
imp 317 7340
all 7341
* 861 127
s 7343
= 169 7344
imp 7345 89
all 7346
imp 7347 89
* 1 7344
+ 7349 17
= 5 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7348 7355
imp 7356 89
= 267 593
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 590 7362
imp 7363 89
imp 7364 607
imp 1165 7365
all 7366
all 7367
imp 7368 89
imp 7357 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 352 7374
imp 7342 7375
imp 565 7376
imp 352 440
imp 317 7378
all 7379
= 5 5612
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 5611 7385
imp 7386 89
= 584 764
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 761 7392
imp 7393 89
= 112 764
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 761 7399
imp 7400 89
imp 7394 7401
imp 583 7402
all 7403
all 7404
imp 7405 89
imp 7387 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 436 7411
imp 7380 7412
imp 432 7413
all 7414
spec 623 1 1495
spec 622 5 7416
spec 7415 112 7417
spec 7377 17 7418
mp 313 7419 1495
mp 7335 7420 1495
= 7157 17
imp 7422 89
all 7423
imp 7424 89
= 113 7156
imp 7426 89
all 7427
imp 7428 89
+ 591 127
= 128 7430
imp 7431 89
all 7432
imp 7433 89
+ 7430 1
= 7435 5
imp 7436 89
all 7437
imp 7438 89
imp 7439 707
imp 7434 7440
imp 108 1505
imp 2218 7442
all 7443
spec 125 17 1495
spec 7444 7142 7445
spec 7441 5 7446
+ 17 267
= 7448 7142
spec 7427 267 1495
spec 4626 267 4627
mp 7449 7450 7451
intro 7452
mp 7429 7447 7453
mp 7425 7454 1495
mp 117 7421 7455
= 3153 1283
imp 7457 89
all 7458
imp 7459 89
+ 1288 584
= 17 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 7460 7466
imp 7467 89
imp 6467 266
imp 1277 7469
all 7470
all 7471
imp 7472 89
imp 7468 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
spec 7479 1 1495
imp 804 7323
imp 996 7483
all 7484
all 7485
imp 7486 89
imp 7309 7487
imp 7488 89
spec 7289 17 1495
mp 7309 1495 1495
= 267 6371
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 6369 7496
imp 7497 89
= 127 6371
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 6369 7503
imp 7504 89
imp 7498 7505
imp 5478 7506
= 267 764
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 761 7512
imp 7513 89
imp 7394 7514
imp 1277 7515
all 7516
spec 7517 5 1495
spec 7507 1 7518
mp 996 7519 1495
* 371 795
s 7521
= 7 7522
imp 7523 89
all 7524
imp 7525 89
* 1 7522
+ 7527 5
= 1234 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7526 7533
imp 7534 89
imp 7535 7498
imp 5478 7536
imp 6467 7394
imp 1277 7538
all 7539
spec 7540 5 1495
spec 7537 1 7541
mp 996 7542 1495
mp 804 7543 1495
mp 7316 7520 7544
intro 7545
intro 7546
gen 7547
gen 7548
mp 7486 7491 7549
intro 7550
mp 7489 7490 7551
intro 7552
mp 7291 7482 7553
intro 7554
intro 7555
mp 7327 1495 1495
intro 7557
intro 7558
mp 7329 1495 7559
intro 7560
dne 7561
mp 7327 7556 7562
intro 7563
intro 7491
intro 7565
mp 7329 1495 7566
intro 7567
dne 7568
mp 7309 7564 7569
intro 7570
mp 7330 7571 1495
mp 7481 1495 7572
intro 7573
gen 7574
mp 7332 7456 7575
intro 7576
dne 7577
mp 7294 1495 7578
intro 7579
gen 7580
mp 7191 7269 7581
intro 7582
dne 7583
intro 7584
mp 7147 1495 1495
intro 7586
intro 7587
mp 7149 1495 7588
intro 7589
dne 7590
mp 7147 7585 7591
intro 7592
mp 7141 1495 1495
intro 7594
intro 7595
mp 7149 1495 7596
intro 7597
dne 7598
mp 7141 7593 7599
intro 7600
mp 7150 1495 1495
intro 7602
intro 7603
mp 7152 1495 7604
intro 7605
dne 7606
mp 7150 7601 7607
intro 7608
mp 317 1495 1495
intro 7610
intro 7611
mp 7152 1495 7612
intro 7613
dne 7614
mp 317 7609 7615
intro 7616
mp 7153 7617 1495
mp 7185 1495 7618
intro 7619
gen 7620
mp 7155 7172 7621
intro 7622
dne 7623
gen 7624
gen 7625
gen 7626
gen 7627
mp 788 7138 7628
intro 7629
= 169 127
imp 7631 89
all 7632
imp 7633 89
imp 771 7323
imp 7634 7635
all 7636
all 7637
imp 7638 89
all 7639
imp 7640 89
imp 352 7641
all 7642
= 25 17
imp 7644 89
all 7645
imp 7646 89
spec 7642 5 1495
spec 92 5 1495
mp 7647 7648 7649
intro 7650
= 169 633
imp 7652 89
all 7653
imp 7654 89
imp 7655 7635
all 7656
all 7657
imp 7658 89
all 7659
imp 7660 89
imp 495 7661
imp 7642 7662
all 7663
= 2 17
imp 7665 89
all 7666
imp 7667 89
imp 251 723
all 7669
all 7670
imp 7671 89
all 7672
imp 7673 89
imp 7668 7674
ind 7642
= 0 259
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 257 7681
imp 7682 89
imp 6098 7683
imp 251 7684
all 7685
all 7686
spec 7672 0 1495
= 169 17
imp 7689 89
all 7690
imp 7691 89
spec 181 5 1495
= 737 0
imp 7694 89
all 7695
imp 7696 89
imp 97 5486
imp 7697 7698
spec 5499 0 5500
spec 7699 5 7700
mp 251 7701 1495
spec 97 5 1495
mp 7668 7702 7703
mp 7692 7693 7704
intro 7705
dne 7706
intro 7707
intro 7708
gen 7709
gen 7710
mp 7687 7688 7711
intro 7712
intro 7713
mp 7675 7676 7714
mp 352 1495 1495
= 169 635
imp 7717 89
all 7718
imp 7719 89
imp 804 607
imp 7720 7721
all 7722
all 7723
imp 7724 89
all 7725
imp 7726 89
imp 6378 89
all 7728
imp 771 89
all 7730
imp 7731 89
= 795 259
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 257 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
all 7742
spec 408 267 1495
spec 7743 127 7744
spec 7732 5 7745
imp 6444 7401
imp 865 7747
all 7748
all 7749
imp 7750 89
all 7751
imp 7752 89
* 633 267
s 7754
= 169 7755
imp 7756 89
all 7757
imp 7758 89
* 1 7755
+ 7760 17
= 5 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7759 7766
imp 7767 89
imp 7514 7401
imp 755 7769
all 7770
all 7771
imp 7772 89
imp 7768 7773
imp 7774 89
imp 7775 89
all 7776
= 304 267
imp 7778 89
all 7779
imp 7780 89
imp 1509 1549
imp 317 7782
all 7783
* 635 584
s 7785
= 169 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 17
= 5 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
= 584 797
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 794 7804
imp 7805 89
= 112 797
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 794 7811
imp 7812 89
imp 7806 7813
imp 996 7814
all 7815
all 7816
imp 7817 89
imp 7799 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 1509 7823
imp 7784 7824
imp 7781 7825
= 304 584
imp 7827 89
all 7828
imp 7829 89
imp 352 1667
imp 317 7831
all 7832
= 5 6965
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 6964 7838
imp 7839 89
= 591 6437
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 6435 7845
imp 7846 89
= 112 6437
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 6435 7852
imp 7853 89
imp 7847 7854
imp 583 7855
all 7856
all 7857
imp 7858 89
imp 7840 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7339 7864
imp 7833 7865
imp 7830 7866
all 7867
= 762 593
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 590 7873
imp 7874 89
imp 7875 607
imp 583 7876
all 7877
all 7878
imp 7879 89
imp 579 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 352 7885
imp 572 7886
imp 565 7887
all 7888
all 7889
spec 623 5 1495
spec 7890 112 7891
spec 7868 17 7892
spec 7826 1 7893
mp 432 7894 1495
= 8 591
imp 7896 89
all 7897
imp 7898 89
imp 7899 1549
imp 317 7900
spec 7901 1 1495
mp 317 7902 1495
= 128 584
imp 7904 89
all 7905
imp 7906 89
= 25 267
imp 7908 89
all 7909
imp 7910 89
imp 1505 108
imp 7911 7912
spec 125 1 1495
spec 124 112 7914
spec 7913 267 7915
mp 436 7916 1495
mp 7907 7917 1495
mp 7339 7903 7918
intro 7919
intro 7920
gen 7921
mp 443 7895 7922
= 1864 127
imp 7924 89
all 7925
imp 7926 89
imp 5482 108
imp 6584 7928
spec 124 584 7914
spec 7929 112 7930
* 633 591
s 7932
= 7 7933
imp 7934 89
all 7935
imp 7936 89
* 1 7933
+ 7938 5
= 762 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7937 7944
imp 7945 89
= 8 762
imp 7947 89
all 7948
imp 7949 89
imp 7946 7950
= 8 795
imp 7952 89
all 7953
imp 7954 89
imp 804 7955
all 7956
= 8 1234
imp 7958 89
all 7959
imp 7960 89
imp 6953 7961
all 7962
all 7963
spec 628 584 1495
spec 7964 267 7965
spec 7957 17 7966
spec 7951 1 7967
mp 6378 7968 1495
mp 7899 7931 7969
mp 7927 7970 1495
mp 436 7923 7971
imp 6467 7813
imp 4373 7973
all 7974
all 7975
imp 7976 89
all 7977
imp 7978 89
spec 7977 1 1495
= 5 267
imp 7981 89
= 737 591
imp 7983 89
all 7984
imp 7985 89
= 584 7066
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7065 7991
imp 7992 89
= 127 7066
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7065 7998
imp 7999 89
imp 7993 8000
imp 7986 8001
= 267 6437
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 6435 8007
imp 8008 89
imp 7847 8009
imp 1165 8010
all 8011
spec 8012 5 1495
spec 8002 1 8013
mp 755 8014 1495
* 371 1234
s 8016
= 7 8017
imp 8018 89
all 8019
imp 8020 89
* 1 8017
+ 8022 5
= 1515 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8021 8028
imp 8029 89
imp 8030 7993
imp 7986 8031
imp 6491 7847
imp 1165 8033
all 8034
spec 8035 5 1495
spec 8032 1 8036
mp 755 8037 1495
mp 6444 8038 1495
mp 7514 8015 8039
intro 8040
= 25 584
imp 8042 89
all 8043
imp 8044 89
spec 6587 267 6588
spec 6594 267 6595
mp 865 8047 1495
mp 8045 8046 8048
mp 7982 8049 1495
mp 755 8041 8050
mp 7401 1495 8051
intro 8052
* 6 762
s 8054
= 169 8055
imp 8056 89
all 8057
imp 8058 89
* 1 8055
+ 8060 17
= 127 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8059 8066
imp 8067 89
subst 2262 5 267 1495 2345
* 861 795
s 8070
= 7 8071
imp 8072 89
all 8073
imp 8074 89
* 1 8071
+ 8076 5
= 1234 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8075 8082
imp 8083 89
* 1281 762
s 8085
= 7 8086
imp 8087 89
all 8088
imp 8089 89
* 1 8086
+ 8091 5
= 127 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8090 8097
imp 8098 89
= 634 8071
imp 8100 89
all 8101
imp 8102 89
+ 8076 127
= 1234 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8103 8109
imp 8110 89
* 1281 1234
s 8112
= 3093 8113
imp 8114 89
all 8115
imp 8116 89
* 1 8113
+ 8118 267
= 1515 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8117 8124
imp 8125 89
= 7 8113
imp 8127 89
all 8128
imp 8129 89
+ 8118 5
= 1515 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 8130 8136
imp 8137 89
imp 8138 1510
imp 8126 8139
* 1636 1515
s 8141
= 169 8142
imp 8143 89
all 8144
imp 8145 89
* 1 8142
+ 8147 17
= 1589 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8146 8153
imp 8154 89
= 7 8142
imp 8156 89
all 8157
imp 8158 89
+ 8147 5
= 1589 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8159 8165
imp 8166 89
imp 8167 104
imp 8155 8168
all 8169
* 371 1589
s 8171
= 169 8172
imp 8173 89
all 8174
imp 8175 89
* 1 8172
+ 8177 17
= 1689 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8176 8183
imp 8184 89
= 7 8172
imp 8186 89
all 8187
imp 8188 89
+ 8177 5
= 1689 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
imp 8197 104
imp 8185 8198
all 8199
all 8200
= 1788 534
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 532 8206
imp 8207 89
= 1788 689
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 688 8213
imp 8214 89
imp 8215 104
imp 8208 8216
all 8217
all 8218
all 8219
spec 702 795 1495
spec 8220 762 8221
spec 8201 267 8222
spec 8170 112 8223
spec 8140 1 8224
mp 8111 8225 1495
mp 8084 8226 1495
subst 8099 112 1 8227 1495
intro 8228
* 6 1234
s 8230
= 169 8231
imp 8232 89
all 8233
imp 8234 89
* 1 8231
+ 8236 17
= 1515 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8235 8242
imp 8243 89
= 1 584
refl 267
law 8246
subst 8245 267 5 8069 8247
subst 8244 5 267 8248 1495
mp 8084 8229 8249
subst 8068 267 5 8069 8250
mp 7401 1495 8251
intro 8252
mp 7982 8053 8253
intro 8254
dne 8255
intro 8256
intro 8257
gen 8258
gen 8259
mp 7750 7980 8260
intro 8261
intro 8262
mp 7772 1495 1495
intro 8264
intro 8265
mp 7774 1495 8266
intro 8267
dne 8268
mp 7772 8263 8269
intro 8270
mp 7768 1495 1495
intro 8272
intro 8273
mp 7774 1495 8274
intro 8275
dne 8276
mp 7768 8271 8277
intro 8278
mp 7775 8279 1495
mp 7979 1495 8280
intro 8281
gen 8282
mp 7777 7972 8283
intro 8284
dne 8285
mp 7753 1495 8286
intro 8287
gen 8288
mp 7729 7746 8289
intro 8290
dne 8291
mp 7727 1495 8292
intro 8293
gen 8294
mp 7640 7716 8295
intro 8296
dne 8297
intro 8298
= 25 168
imp 8300 89
all 8301
imp 8302 89
imp 186 108
imp 8303 8304
spec 124 193 7914
spec 8305 17 8306
spec 102 1 1495
mp 102 8307 8308
mp 495 8309 1495
mp 352 8299 8310
intro 8311
intro 8312
gen 8313
mp 7664 7715 8314
mp 7643 7651 8315
intro 8316
intro 8317
intro 8318
gen 8319
gen 8320
gen 8321
gen 8322
mp 736 7630 8323
intro 8324
+ 542 5
= 8326 267
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 688 8331
imp 8332 89
+ 542 17
= 8334 267
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 532 8339
imp 8340 89
= 737 7755
imp 8342 89
all 8343
imp 8344 89
* 7755 1
+ 8346 112
= 8347 584
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
= 7 7755
imp 8355 89
all 8356
imp 8357 89
+ 8346 5
= 8359 584
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8358 8364
imp 8365 89
imp 8366 5009
imp 8354 8367
* 7786 1
+ 8369 17
= 8370 591
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 7790 8375
imp 8376 89
= 7 7786
imp 8378 89
all 8379
imp 8380 89
+ 8369 5
= 8382 591
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
imp 8389 104
imp 8377 8390
all 8391
= 659 762
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 658 8397
imp 8398 89
= 377 762
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 375 8404
imp 8405 89
imp 8406 104
imp 8399 8407
all 8408
all 8409
spec 678 127 1495
spec 8410 252 8411
spec 8392 5 8412
spec 8368 1 8413
+ 7760 5
= 584 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8358 8420
imp 8421 89
imp 8422 8366
* 586 1
+ 8424 5
= 8425 591
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 590 8430
imp 8431 89
imp 600 8432
all 8433
= 762 259
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 257 8439
imp 8440 89
= 391 762
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 257 8446
imp 8447 89
imp 8441 8448
all 8449
all 8450
spec 683 127 1495
spec 8451 112 8452
spec 8434 17 8453
spec 8423 5 8454
mp 541 8455 1495
mp 8341 8414 8456
spec 8423 1 8454
mp 696 8458 1495
mp 8333 8457 8459
intro 8460
intro 8461
gen 8462
gen 8463
gen 8464
gen 8465
gen 8466
mp 703 8325 8467
intro 8468
mp 257 1495 1495
intro 8470
intro 8471
mp 265 1495 8472
intro 8473
dne 8474
mp 257 1495 8475
mp 263 1495 1495
intro 8477
intro 8478
mp 265 1495 8479
intro 8480
dne 8481
spec 8336 1 1495
* 500 5
+ 8484 17
= 8485 1
= 1 267
refl 127
law 8488
subst 8487 127 259 1495 8489
= 8485 42
= 542 533
spec 66 253 1495
spec 8492 1 8493
refl 391
law 8495
subst 8491 390 258 8494 8496
subst 8486 259 127 8490 8497
mp 392 8483 8498
intro 8499
mp 8338 1495 8500
intro 8501
gen 8502
mp 262 8482 8503
intro 8504
dne 8505
mp 395 8476 8506
intro 8507
intro 8508
gen 8509
gen 8510
gen 8511
gen 8512
mp 684 8469 8513
intro 8514
imp 645 89
all 8516
+ 640 17
= 641 8518
+ 1 127
= 8520 4625
= 127 112
imp 8521 8522
= 4604 13
= 267 5
imp 8524 8525
all 8526
spec 46 112 1495
spec 8527 17 8528
spec 8523 640 8529
+ 5289 127
= 8531 1
= 584 1
* 635 1
+ 8534 112
+ 5289 112
= 8535 8536
imp 352 5009
imp 121 8538
spec 214 5 1495
spec 8539 1 8540
= 737 635
imp 8542 89
all 8543
imp 8544 89
= 634 861
imp 8546 89
all 8547
imp 8548 89
+ 1016 112
= 8550 584
+ 8534 127
= 8552 584
imp 8553 204
imp 8551 8554
imp 8549 8555
= 3093 1281
imp 8557 89
all 8558
imp 8559 89
+ 1169 127
= 8561 591
* 861 1
+ 8563 267
= 8564 591
imp 8565 204
imp 8562 8566
imp 8560 8567
all 8568
= 3153 1636
imp 8570 89
all 8571
imp 8572 89
+ 1282 267
= 8574 762
* 1281 1
+ 8576 17
= 8577 762
imp 8578 204
imp 8575 8579
imp 8573 8580
all 8581
all 8582
= 634 1736
imp 8584 89
all 8585
imp 8586 89
+ 1637 112
= 8588 795
* 1636 1
+ 8590 17
= 8591 795
imp 8592 204
imp 8589 8593
imp 8587 8594
all 8595
all 8596
all 8597
= 641 1234
= 644 1234
imp 8600 204
imp 8599 8601
imp 639 8602
all 8603
all 8604
all 8605
all 8606
spec 653 267 1495
spec 8607 127 8608
spec 8598 17 8609
spec 8583 112 8610
spec 8569 1 8611
spec 8556 5 8612
mp 8545 8613 1495
mp 645 8614 1495
mp 642 8615 1495
mp 108 8541 8616
= 3093 861
imp 8618 89
all 8619
imp 8620 89
= 8531 584
= 8535 584
imp 8623 352
imp 8622 8624
imp 8621 8625
= 3153 1281
imp 8627 89
all 8628
imp 8629 89
+ 1169 267
= 8631 591
+ 8563 127
= 8633 591
imp 8634 204
imp 8632 8635
imp 8630 8636
all 8637
= 3211 1636
imp 8639 89
all 8640
imp 8641 89
+ 1282 584
= 8643 762
imp 8644 8579
imp 8642 8645
all 8646
all 8647
spec 8598 112 8609
spec 8648 17 8649
spec 8638 5 8650
spec 8626 1 8651
mp 639 8652 1495
mp 642 8653 1495
mp 645 8654 1495
mp 204 8617 8655
subst 2262 5 1 8656 2345
subst 4297 1 5 8657 4317
refl 8518
law 8659
subst 8537 5 1 8658 8660
= 1 8550
refl 644
law 8663
subst 8662 644 267 1495 8664
subst 8533 644 8518 8661 8665
subst 8532 267 8518 8666 1495
mp 8519 8530 8667
mp 5164 1495 8668
intro 8669
gen 8670
mp 8517 1495 8671
intro 8672
dne 8673
mp 37 1495 8674
intro 8675
gen 8676
mp 662 1495 8677
intro 8678
dne 8679
intro 8680
mp 670 1495 1495
intro 8682
intro 8683
mp 672 1495 8684
intro 8685
dne 8686
mp 670 8681 8687
intro 8688
mp 375 1495 1495
intro 8690
intro 8691
mp 672 1495 8692
intro 8693
dne 8694
mp 375 8689 8695
intro 8696
mp 673 8697 1495
intro 8698
mp 663 1495 1495
intro 8700
intro 8701
mp 665 1495 8702
intro 8703
dne 8704
mp 663 8699 8705
intro 8706
mp 658 1495 1495
intro 8708
intro 8709
mp 665 1495 8710
intro 8711
dne 8712
mp 658 8707 8713
intro 8714
mp 666 8715 1495
intro 8716
intro 8717
gen 8718
gen 8719
gen 8720
gen 8721
mp 679 8515 8722
intro 8723
s 8531
+ 8725 1
= 8726 8531
imp 8727 89
all 8728
imp 8729 89
spec 181 641 1495
+ 8550 1
= 8732 8531
imp 8733 89
all 8734
imp 8735 89
= 8726 8550
imp 8737 89
all 8738
imp 8739 89
+ 5657 267
s 8741
+ 8742 1
* 861 17
+ 8744 127
= 8743 8745
imp 8746 89
all 8747
imp 8748 89
+ 8745 1
= 8750 5
imp 8751 89
all 8752
imp 8753 89
= 8743 5
imp 8755 89
all 8756
imp 8757 89
imp 8754 8758
imp 8749 8759
* 1281 127
+ 8761 584
s 8762
+ 8763 1
= 8764 17
imp 8765 89
all 8766
imp 8767 89
= 8764 5
imp 8769 89
all 8770
imp 8771 89
imp 108 8772
imp 8768 8773
all 8774
s 641
spec 125 8776 1495
spec 8775 644 8777
spec 8760 641 8778
+ 5289 635
+ 8780 1
= 8781 8550
imp 8782 89
all 8783
imp 8784 89
= 8726 8780
imp 8786 89
all 8787
imp 8788 89
+ 5657 861
= 8743 8790
imp 8791 89
all 8792
imp 8793 89
+ 8790 1
= 8795 5
imp 8796 89
all 8797
imp 8798 89
imp 8799 8758
imp 8794 8800
+ 640 633
spec 8775 8802 8777
spec 8801 644 8803
+ 5289 633
+ 8805 1
= 8806 8780
imp 8807 89
all 8808
imp 8809 89
= 8726 8805
imp 8811 89
all 8812
imp 8813 89
+ 5657 635
= 8743 8815
imp 8816 89
all 8817
imp 8818 89
+ 8815 1
= 8820 5
imp 8821 89
all 8822
imp 8823 89
imp 8824 8758
imp 8819 8825
+ 640 371
spec 8775 8827 8777
spec 8826 8802 8828
= 8776 8827
= 8725 1
imp 8831 8758
spec 110 8776 1495
spec 8832 8827 8833
= 1 8805
addS 640 112
law 8836
refl 8827
law 8838
subst 8835 8827 8776 8837 8839
mp 8830 8834 8840
mp 8814 8829 8841
+ 5289 1
= 8843 5289
imp 8844 89
all 8845
imp 8846 89
+ 5657 1
= 8848 5657
imp 8849 89
all 8850
imp 8851 89
= 3093 5
imp 8853 89
all 8854
imp 8855 89
+ 5657 5
= 8820 8857
imp 8858 89
all 8859
imp 8860 89
imp 8856 8861
imp 8852 8862
+ 8761 1
= 8864 8761
imp 8865 89
all 8866
imp 8867 89
+ 8761 17
+ 8869 1
+ 8761 5
= 8870 8871
imp 8872 89
all 8873
imp 8874 89
imp 108 8875
imp 8868 8876
all 8877
+ 6766 1
= 8879 112
imp 8880 89
all 8881
imp 8882 89
+ 6766 17
+ 8884 1
= 8885 135
imp 8886 89
all 8887
imp 8888 89
imp 108 8889
imp 8883 8890
all 8891
all 8892
spec 144 640 1495
spec 8893 640 8894
spec 8878 371 8895
spec 8863 633 8896
spec 92 640 1495
mp 8847 8897 8898
mp 639 8899 1495
mp 8810 8842 8900
mp 8789 8804 8901
+ 1016 1
= 8903 8550
imp 8904 89
all 8905
imp 8906 89
= 8781 1016
imp 8908 89
all 8909
imp 8910 89
= 8795 8744
imp 8912 89
all 8913
imp 8914 89
+ 8744 1
= 8916 5
imp 8917 89
all 8918
imp 8919 89
imp 8920 8799
imp 8915 8921
+ 8761 1281
+ 8923 1
= 8924 17
imp 8925 89
all 8926
imp 8927 89
= 8924 5
imp 8929 89
all 8930
imp 8931 89
imp 108 8932
imp 8928 8933
all 8934
spec 125 8802 1495
spec 8935 643 8936
spec 8922 644 8937
* 635 168
+ 8939 1
= 8940 1016
imp 8941 89
all 8942
imp 8943 89
= 8781 8939
imp 8945 89
all 8946
imp 8947 89
* 861 371
= 8795 8949
imp 8950 89
all 8951
imp 8952 89
+ 8949 1
= 8954 5
imp 8955 89
all 8956
imp 8957 89
imp 8958 8799
imp 8953 8959
* 633 6
spec 8935 8961 8936
spec 8960 643 8962
= 8802 8961
= 8780 1
imp 8965 8799
spec 110 8802 1495
spec 8966 8961 8967
= 1 8939
mulS 633 5
law 8970
refl 8961
law 8972
subst 8969 8961 8802 8971 8973
mp 8964 8968 8974
mp 8948 8963 8975
= 8954 1169
imp 8977 89
all 8978
imp 8979 89
imp 5486 8980
imp 5656 8981
= 3211 1281
imp 8983 89
all 8984
imp 8985 89
* 1281 17
+ 8987 1
= 8988 1282
imp 8989 89
all 8990
imp 8991 89
imp 108 8992
imp 8986 8993
all 8994
= 6665 112
imp 8996 89
all 8997
imp 8998 89
* 1636 17
+ 9000 1
= 9001 148
imp 9002 89
all 9003
imp 9004 89
imp 108 9005
imp 8999 9006
all 9007
all 9008
spec 157 633 1495
spec 9009 633 9010
spec 8995 6 9011
spec 8982 1 9012
mp 5652 9013 5690
mp 186 9014 1495
mp 8944 8976 9015
mp 8911 8938 9016
= 644 644
spec 8905 17 1495
mp 9018 9019 8664
intro 9020
mp 8907 9017 9021
mp 8785 8902 9022
mp 8740 8779 9023
= 644 641
= 8550 1
imp 9026 8754
spec 110 644 1495
spec 9027 641 9028
= 1 8531
refl 641
law 9031
subst 9030 641 267 1495 9032
subst 9026 267 641 9033 1495
mp 9025 9029 9034
mp 8736 9024 9035
mp 8730 8731 9036
intro 9037
imp 204 89
spec 631 1 1495
spec 630 5 9040
mp 9039 9041 1495
mp 186 9038 9042
intro 9043
dne 9044
intro 9045
intro 9046
intro 9047
gen 9048
gen 9049
gen 9050
gen 9051
gen 9052
gen 9053
mp 654 8724 9054
intro 9055
imp 4297 89
spec 210 1 1495
spec 209 5 9058
imp 360 352
spec 206 5 1495
spec 9060 1 9061
mp 200 9062 1495
mp 204 9059 9063
imp 5009 121
spec 110 5 1495
spec 9065 1 9066
subst 4297 1 5 1495 4317
mp 104 9067 9068
mp 108 1495 9069
intro 9070
mp 9057 9064 9071
intro 9072
gen 9073
gen 9074
mp 632 9056 9075
intro 9076
+ 5 258
= 9078 127
spec 7909 258 1495
* 5 500
+ 17 9081
= 9082 1
= 25 42
spec 15 5 1495
spec 9084 258 9085
subst 9083 259 127 8490 9086
mp 9079 9080 9087
intro 9088
mp 7911 1495 9089
intro 9090
gen 9091
mp 262 8482 9092
intro 9093
dne 9094
intro 9095
gen 9096
gen 9097
gen 9098
gen 9099
mp 629 9077 9100
intro 9101
= 7 127
imp 9103 89
all 9104
imp 9105 89
* 6 267
s 9107
* 9108 1
* 7755 17
s 9110
= 9109 9111
imp 9112 89
all 9113
imp 9114 89
imp 9106 9115
all 9116
imp 9117 89
all 9118
imp 204 440
imp 317 9120
all 9121
* 6 584
s 9123
* 9124 1
* 6365 17
s 9126
= 9125 9127
imp 9128 89
all 9129
imp 9130 89
imp 495 9131
all 9132
imp 9133 89
all 9134
imp 9135 89
imp 9122 9136
imp 432 9137
spec 514 17 1495
spec 9138 5 9139
mp 565 9140 1495
mp 572 9141 1495
+ 7760 112
= 5 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 8345 9148
imp 9149 89
imp 771 7401
imp 755 9151
all 9152
all 9153
imp 9154 89
imp 9150 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
s 8484
* 499 267
+ 9162 17
* 9161 9163
+ 267 9164
= 9165 534
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 532 9170
imp 9171 89
* 7786 112
s 9173
* 7785 591
+ 9175 127
* 9174 9176
+ 591 9177
= 9178 593
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 590 9183
imp 9184 89
imp 600 9185
imp 583 9186
all 9187
all 9188
imp 9189 89
imp 9172 9190
imp 9191 89
s 390
* 252 127
+ 9194 5
* 9193 9195
+ 127 9196
spec 9158 9197 1495
= 25 499
imp 9199 89
all 9200
imp 9201 89
imp 121 6593
spec 175 5 1495
spec 9203 252 9204
= 128 499
imp 9206 89
all 9207
imp 9208 89
imp 1505 121
imp 2163 9210
imp 108 707
imp 1314 9212
all 9213
spec 125 5 1495
spec 9214 112 9215
spec 9211 252 9216
mp 1501 9217 1495
+ 6263 1
= 9219 499
imp 9220 89
all 9221
imp 9222 89
= 128 6263
imp 9224 89
all 9225
imp 9226 89
* 51 267
= 1329 9228
imp 9229 89
all 9230
imp 9231 89
+ 9228 1
= 9233 5
imp 9234 89
all 9235
imp 9236 89
imp 9237 1505
imp 9232 9238
imp 108 7198
imp 1773 9240
all 9241
spec 125 112 1495
spec 9242 5785 9243
spec 9239 252 9244
= 112 5785
imp 1510 1505
spec 110 112 1495
spec 9247 5785 9248
= 1 6263
spec 56 112 1495
refl 5785
law 9252
subst 9250 5785 112 9251 9253
mp 9246 9249 9254
mp 9227 9245 9255
= 128 127
imp 9257 89
all 9258
imp 9259 89
= 304 371
imp 9261 89
all 9262
imp 9263 89
= 304 633
imp 9265 89
all 9266
imp 9267 89
= 9233 640
imp 9269 89
all 9270
imp 9271 89
imp 1505 9272
imp 9268 9273
= 304 635
imp 9275 89
all 9276
imp 9277 89
+ 5375 1
= 9279 1016
imp 9280 89
all 9281
imp 9282 89
imp 108 9283
imp 9278 9284
all 9285
= 9279 148
imp 9287 89
all 9288
imp 9289 89
imp 108 9290
imp 565 9291
all 9292
all 9293
spec 157 51 1495
spec 9294 168 9295
spec 9286 112 9296
spec 9274 112 9297
spec 308 17 1495
mp 9264 9298 9299
spec 92 112 1495
mp 9260 9300 9301
mp 9223 9256 9302
mp 9209 9218 9303
mp 9202 9205 9304
mp 532 1495 9305
* 1 9195
+ 9307 127
* 9308 253
+ 9309 5
= 9197 9310
spec 9167 9308 1495
s 542
* 9313 9163
+ 267 9314
* 1 9163
+ 9316 267
* 9317 500
+ 9318 17
= 9315 9319
s 8346
* 7754 584
+ 9322 5
* 9321 9323
+ 584 9324
* 1 9323
+ 9326 584
* 9327 7755
+ 9328 5
= 9325 9329
all 9330
s 8369
* 7785 17
+ 9333 5
* 9332 9334
+ 17 9335
* 1 9334
+ 9337 17
* 9338 7786
+ 9339 5
= 9336 9340
all 9341
all 9342
spec 527 252 1495
spec 9343 127 9344
spec 9331 5 9345
spec 9320 1 9346
mp 9311 9312 9347
intro 9348
mp 9169 9306 9349
intro 9350
mp 9172 1495 9351
= 8424 9177
imp 9353 89
all 9354
imp 9355 89
* 6928 1
= 9357 5
imp 9358 89
all 9359
imp 9360 89
+ 762 5
= 9362 6965
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 6964 9367
imp 9368 89
imp 9361 9369
imp 6972 9370
+ 9322 112
* 9111 9372
= 169 6974
imp 9374 89
all 9375
imp 9376 89
+ 6979 17
= 795 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 9377 9383
imp 9384 89
* 6974 1
= 9386 5
imp 9387 89
all 9388
imp 9389 89
+ 795 5
= 9391 9378
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 9377 9396
imp 9397 89
imp 9390 9398
imp 9385 9399
all 9400
= 169 7522
imp 9402 89
all 9403
imp 9404 89
+ 7527 17
= 1234 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9405 9411
imp 9412 89
* 7522 1
= 9414 5
imp 9415 89
all 9416
imp 9417 89
+ 1234 5
= 9419 9406
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 9405 9424
imp 9425 89
imp 9418 9426
imp 9413 9427
all 9428
all 9429
= 1515 534
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 532 9435
imp 9436 89
+ 1515 5
= 9438 534
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 532 9443
imp 9444 89
imp 546 9445
imp 9437 9446
all 9447
all 9448
all 9449
spec 560 584 1495
spec 9450 267 9451
spec 9430 5 9452
spec 9401 1 9453
spec 9371 9373 9454
mp 600 9455 1495
= 8424 9174
imp 9457 89
all 9458
imp 9459 89
* 861 591
s 9461
* 9462 127
s 9463
= 9357 9464
imp 9465 89
all 9466
imp 9467 89
* 9464 5
= 9357 9469
imp 9470 89
all 9471
imp 9472 89
imp 9468 9473
= 9386 17
imp 9475 89
all 9476
imp 9477 89
= 9386 69
imp 9479 89
all 9480
imp 9481 89
imp 9478 9482
all 9483
spec 337 9108 1495
spec 9484 9111 9485
spec 9474 9372 9486
= 7 584
imp 9488 89
all 9489
imp 9490 89
* 6 591
s 9492
* 9493 1
= 9494 9464
imp 9495 89
all 9496
imp 9497 89
imp 9491 9498
spec 9499 5 1495
mp 583 9500 1495
mp 9460 9487 9501
mp 9356 9456 9502
intro 9503
intro 9504
gen 9505
gen 9506
mp 9189 9352 9507
intro 9508
mp 9192 9198 9509
intro 9510
mp 9160 1495 9511
intro 9512
gen 9513
mp 9119 9142 9514
intro 9515
dne 9516
intro 9517
intro 9518
intro 9519
gen 9520
gen 9521
gen 9522
gen 9523
mp 624 9102 9524
intro 9525
mp 532 1495 1495
intro 9527
intro 9528
mp 540 1495 9529
intro 9530
dne 9531
mp 532 1495 9532
mp 538 1495 1495
intro 9534
intro 9535
mp 540 1495 9536
intro 9537
dne 9538
+ 584 17
= 9540 9143
imp 9541 89
all 9542
imp 9543 89
= 8346 17
imp 9545 89
all 9546
+ 591 112
+ 7791 127
= 9548 9549
imp 9550 89
all 9551
imp 9552 89
* 8 7755
+ 9554 112
= 9540 9555
spec 9551 8 1495
* 18 7786
+ 9558 127
= 4625 9559
* 5 7755
+ 9561 112
= 1 591
refl 584
law 9564
subst 9563 584 9562 1495 9565
* 17 7786
+ 9567 127
+ 9568 1
= 9569 9559
* 7786 5
= 1 9571
refl 8346
law 9573
subst 9572 8346 17 1495 9574
subst 5167 17 8346 9575 5175
+ 9568 9571
= 9577 1
* 1 3659
* 5 3659
+ 268 112
+ 9580 9581
+ 5 9582
+ 3650 9583
+ 9579 9584
+ 1 9585
= 1 9559
= 9559 1
+ 9580 268
+ 5 9589
+ 3650 9590
+ 9579 9591
+ 1 9592
+ 9593 112
* 267 584
* 5 9595
* 17 9595
+ 9597 5165
+ 17 9598
+ 922 9599
+ 9596 9600
+ 5 9601
+ 9602 127
= 9603 1
+ 9592 112
+ 1 9605
+ 9601 127
+ 5 9607
= 9608 8
= 9607 1
+ 9591 112
+ 9579 9611
+ 9600 127
+ 9596 9613
+ 9596 1
= 9614 9615
= 9613 1
+ 9590 112
+ 3650 9618
+ 9599 127
+ 922 9620
+ 922 1
= 9621 9622
= 9620 1
+ 9589 112
+ 5 9625
+ 9598 127
+ 17 9627
= 9628 25
+ 9598 1
+ 5165 1
+ 9597 9631
= 9630 9632
* 584 591
* 112 9634
+ 9635 5
+ 9636 1
+ 9635 8
= 9637 9638
all 9639
spec 23 9580 1495
spec 9640 268 9641
spec 9633 112 9642
refl 9626
law 9644
subst 9629 9625 9582 9643 9645
+ 9599 1
+ 17 9630
= 9647 9648
+ 112 8
= 159 9650
all 9651
spec 23 5 1495
spec 9652 9589 9653
spec 9649 112 9654
subst 9624 9626 9583 9646 9655
refl 9619
law 9657
subst 9623 9618 9583 9656 9658
+ 9600 1
+ 922 9647
= 9660 9661
+ 2970 5
+ 9663 1
+ 2970 8
= 9664 9665
all 9666
spec 23 3650 1495
spec 9667 9590 9668
spec 9662 112 9669
subst 9617 9619 9584 9659 9670
refl 9612
law 9672
subst 9616 9611 9584 9671 9673
+ 9601 1
+ 9596 9660
= 9675 9676
* 17 9634
+ 9678 5
+ 9679 1
+ 9678 8
= 9680 9681
all 9682
spec 23 9579 1495
spec 9683 9591 9684
spec 9677 112 9685
subst 9610 9612 9585 9674 9686
refl 9606
law 9688
subst 9609 9605 9585 9687 9689
+ 9602 1
+ 5 9675
= 9691 9692
spec 23 1 1495
spec 22 9592 9694
spec 9693 112 9695
subst 9604 9606 9586 9690 9696
= 9559 8520
= 9558 1
+ 3659 267
+ 51 9700
* 13 9701
+ 5 17
+ 9595 584
+ 51 9704
* 9703 9705
= 9706 1
+ 9579 3650
+ 1 9708
+ 9709 9590
+ 9596 922
+ 5 9711
+ 9712 9599
= 9713 1
+ 9708 9590
+ 1 9715
+ 9711 9599
+ 5 9717
= 9718 8
+ 9711 1
+ 9596 9622
= 9720 9721
spec 9683 3650 9684
spec 9722 9590 9723
refl 9716
law 9725
subst 9719 9715 9592 9724 9726
+ 9712 1
+ 5 9720
= 9728 9729
spec 22 9708 9694
spec 9730 9590 9731
subst 9714 9716 9593 9727 9732
* 1 9701
* 5 9701
+ 9734 9735
* 5 9705
* 17 9705
+ 9737 9738
= 9739 1
+ 9709 9735
+ 9712 9738
= 9742 9728
= 9738 1
* 5 51
* 5 9700
+ 9745 9746
* 17 51
* 17 9704
+ 9748 9749
= 9750 1
+ 5 9746
+ 17 9749
= 9753 25
+ 9595 1
* 17 9755
+ 9597 70
= 9756 9757
* 112 8
+ 148 326
= 9759 9760
all 9761
spec 74 5 1495
spec 9762 3659 9763
spec 9758 267 9764
refl 9752
law 9766
subst 9754 9746 9589 9765 9767
+ 1 9749
= 9750 9769
refl 9747
law 9771
subst 9770 9745 5 4319 9772
subst 9751 9752 9590 9768 9773
* 17 304
+ 9748 70
= 9775 9776
spec 9762 51 9763
spec 9777 9700 9778
subst 9744 9747 9590 9774 9779
refl 9741
law 9781
subst 9743 9735 9590 9780 9782
+ 1 9738
= 9739 9784
= 9737 1
* 1 9700
+ 52 9787
* 5 9704
+ 9745 9789
= 9790 1
+ 1 9787
+ 5 9789
= 9793 8
* 5 9755
+ 9596 59
= 9795 9796
spec 74 1 1495
spec 73 3659 9798
spec 9797 267 9799
refl 9792
law 9801
subst 9794 9787 9708 9800 9802
+ 1 9789
= 9790 9804
spec 53 1 1495
refl 9788
law 9807
subst 9805 52 1 9806 9808
subst 9791 9792 9709 9803 9809
* 5 304
+ 9745 59
= 9811 9812
spec 73 51 9798
spec 9813 9700 9814
subst 9786 9788 9709 9810 9815
refl 9736
law 9817
subst 9785 9734 9709 9816 9818
subst 9740 9741 9710 9783 9819
* 9703 1
+ 59 70
= 9821 9822
spec 80 1 1495
spec 79 5 9824
spec 9823 9701 9825
subst 9707 9736 9710 9820 9826
subst 9707 9710 9593 9733 9827
* 13 7755
* 9703 7786
= 9830 9821
= 7786 1
+ 9700 51
+ 9704 51
= 9834 1
+ 51 267
+ 3659 9836
+ 9595 304
+ 51 9755
= 9838 9839
+ 9634 8
+ 9634 1
+ 5 9842
= 9841 9843
all 9844
spec 34 3659 1495
spec 9845 51 9846
spec 9840 267 9847
+ 3659 4668
+ 584 51
+ 9595 9850
= 9851 9755
+ 1 584
= 1488 9853
spec 15 267 1495
spec 9854 51 9855
refl 9849
law 9857
subst 9852 4668 9836 9856 9858
+ 9704 1
+ 9595 1488
= 9860 9861
+ 9634 5
+ 9863 1
= 9864 9841
all 9865
spec 23 3659 1495
spec 9866 267 9867
spec 9862 51 9868
subst 9835 9849 9837 9859 9869
subst 9835 9837 9701 9848 9870
s 9700
= 1 9834
+ 9700 0
s 9874
+ 9704 0
s 9876
= 9877 193
add0 9700
law 9879
refl 9875
law 9881
subst 9878 9874 9700 9880 9882
addS 9700 0
law 9884
subst 9835 9875 9872 9883 9885
refl 9833
law 9887
subst 9873 9833 9872 9886 9888
= 7786 193
= 7785 1
* 4654 267
* 9836 584
= 9893 1
+ 267 3659
spec 9854 3659 9855
+ 9228 3659
* 51 584
+ 9898 9595
+ 1 9595
= 9899 9900
spec 56 267 1495
refl 9897
law 9903
subst 9901 9228 267 9902 9904
* 9836 1
+ 55 1268
= 9906 9907
+ 51 5
* 9909 1
+ 55 59
= 9910 9911
all 9912
spec 80 51 1495
spec 9913 127 9914
spec 9908 267 9915
subst 9894 9897 9895 9905 9916
subst 9894 9895 9700 9896 9917
= 7785 4405
= 635 1
= 1 4668
= 4668 1
+ 127 0
s 9923
= 4227 193
add0 127
law 9926
refl 9924
law 9928
subst 9925 9923 127 9927 9929
addS 127 0
law 9931
subst 9922 9924 633 9930 9932
refl 4666
law 9934
subst 9921 4666 633 9933 9935
subst 9920 4666 4654 4671 9936
refl 7754
law 9938
subst 9919 633 4654 9937 9939
subst 9891 9892 9700 9918 9940
refl 7755
law 9942
subst 9890 7754 9700 9941 9943
subst 9832 9872 9833 9889 9944
subst 9832 9833 9701 9871 9945
refl 9829
law 9947
subst 9831 7755 9701 9946 9948
= 9558 7791
spec 9084 1 9085
refl 9554
law 9952
subst 9950 8 13 9951 9953
subst 9699 9829 9702 9949 9954
subst 9699 9702 9593 9828 9955
refl 9555
law 9957
subst 9698 9554 9593 9956 9958
subst 9588 9594 9586 9697 9959
subst 9587 9555 9586 9960 9958
+ 9583 9709
+ 5165 127
+ 9597 9963
+ 17 9964
+ 9965 9712
= 9966 1
+ 3650 9582
+ 9579 9968
+ 1 9969
+ 5 9970
+ 922 9964
+ 9596 9972
+ 5 9973
+ 17 9974
= 9975 1
+ 5 9969
+ 1 9977
+ 17 9973
+ 5 9979
= 9980 8
= 9979 1
+ 5 9968
+ 9579 9983
+ 17 9972
+ 9596 9985
= 9986 9615
+ 17 9622
+ 922 25
= 9988 9989
+ 5 113
= 9650 9991
all 9992
spec 34 5 1495
spec 9993 3650 9994
spec 9990 9582 9995
refl 9984
law 9997
subst 9987 9983 9584 9996 9998
+ 17 9615
+ 9596 25
= 10000 10001
spec 9993 9579 9994
spec 10002 9968 10003
subst 9982 9984 9585 9999 10004
refl 9978
law 10006
subst 9981 9977 9585 10005 10007
spec 9993 1 9994
spec 32 9969 10009
subst 9976 9978 9586 10008 10010
+ 9582 9709
+ 5 10012
+ 9964 9712
+ 17 10014
= 10015 25
= 10014 1
+ 3650 9581
+ 9579 10018
+ 1 10019
+ 9580 10020
+ 922 9963
+ 9596 10022
+ 5 10023
+ 9597 10024
= 10025 1
+ 9580 10019
+ 1 10027
+ 9597 10023
+ 5 10029
= 10030 8
= 10029 1
+ 9580 10018
+ 9579 10033
+ 9597 10022
+ 9596 10035
= 10036 9615
+ 9597 9622
+ 9597 1
+ 922 10039
= 10038 10040
+ 9635 1
+ 5 10042
= 9638 10043
all 10044
spec 34 9580 1495
spec 10045 3650 10046
spec 10041 9581 10047
refl 10034
law 10049
subst 10037 10033 9968 10048 10050
+ 9597 9615
+ 9596 10039
= 10052 10053
spec 10045 9579 10046
spec 10054 10018 10055
subst 10032 10034 9969 10051 10056
refl 10028
law 10058
subst 10031 10027 9969 10057 10059
+ 9597 8
+ 5 10039
= 10061 10062
spec 10045 1 10046
spec 10063 10019 10064
subst 10026 10028 9970 10060 10065
+ 9581 9709
+ 9580 10067
+ 9963 9712
+ 9597 10069
= 10070 10039
= 10069 1
+ 3650 112
+ 9579 10073
+ 1 10074
+ 268 10075
+ 922 127
+ 9596 10077
+ 5 10078
+ 5165 10079
= 10080 1
+ 268 10074
+ 1 10082
+ 5165 10078
+ 5 10084
= 10085 8
= 10084 1
+ 268 10073
+ 9579 10088
+ 5165 10077
+ 9596 10090
= 10091 9615
+ 5165 9622
+ 922 9631
= 10093 10094
+ 5985 8
+ 5985 1
+ 5 10097
= 10096 10098
all 10099
spec 34 268 1495
spec 10100 3650 10101
spec 10095 112 10102
refl 10089
law 10104
subst 10092 10088 10018 10103 10105
+ 5165 9615
+ 9596 9631
= 10107 10108
spec 10100 9579 10101
spec 10109 10073 10110
subst 10087 10089 10019 10106 10111
refl 10083
law 10113
subst 10086 10082 10019 10112 10114
+ 5165 8
+ 5 9631
= 10116 10117
spec 10100 1 10101
spec 10118 10074 10119
subst 10081 10083 10020 10115 10120
+ 112 9709
+ 268 10122
+ 127 9712
+ 5165 10124
= 10125 9631
= 10124 1
+ 112 9708
+ 1 10128
+ 127 9711
+ 5 10130
= 10131 8
= 10130 1
+ 112 3650
+ 9579 10134
+ 127 922
+ 9596 10136
= 10137 9615
= 128 8520
spec 15 112 1495
spec 10139 3650 10140
refl 10135
law 10142
subst 10138 10134 10073 10141 10143
+ 127 9615
+ 9596 128
= 10145 10146
+ 267 8
+ 5 1329
= 10148 10149
all 10150
spec 34 112 1495
spec 10151 9579 10152
spec 10147 3650 10153
subst 10133 10135 10074 10144 10154
refl 10129
law 10156
subst 10132 10128 10074 10155 10157
spec 10151 1 10152
spec 4661 9708 10159
subst 10127 10129 10075 10158 10160
refl 10123
law 10162
subst 10126 10122 10075 10161 10163
+ 9963 1
+ 5165 128
= 10165 10166
+ 5985 5
+ 10168 1
= 10169 10096
all 10170
spec 23 268 1495
spec 10171 112 10172
spec 10167 9709 10173
subst 10072 10123 10076 10164 10174
subst 10072 10076 10020 10121 10175
refl 10068
law 10177
subst 10071 10067 10020 10176 10178
+ 9964 1
+ 9597 10165
= 10180 10181
spec 9640 9581 9641
spec 10182 9709 10183
subst 10017 10068 10021 10179 10184
subst 10017 10021 9970 10066 10185
refl 10013
law 10187
subst 10016 10012 9970 10186 10188
+ 9965 1
+ 17 10180
= 10190 10191
spec 9652 9582 9653
spec 10192 9709 10193
subst 9967 10013 9971 10189 10194
subst 9967 9971 9586 10011 10195
+ 9583 8346
+ 9965 9571
= 10198 10190
= 9571 1
* 9701 1
* 9705 5
= 10202 1
* 9700 1
+ 55 10204
* 9704 5
+ 233 10206
= 10207 1
+ 1 10204
+ 5 10206
= 10210 8
= 10206 1
+ 3709 1268
* 9595 5
+ 10214 5908
= 10215 1
+ 9579 1268
+ 9596 5908
= 10218 9615
= 1556 4405
spec 66 267 1495
spec 10220 1 10221
refl 10217
law 10223
subst 10219 1268 3650 10222 10224
+ 1 5908
= 10215 10226
= 10214 1
* 127 3650
* 267 922
= 10230 1
* 2384 267
* 268 1
* 5 1268
= 10233 10234
spec 85 127 4535
spec 10235 267 10236
* 1413 267
* 3690 584
= 10239 4405
spec 3651 1 3652
refl 10238
law 10242
subst 10240 1413 2384 10241 10243
= 1 10239
spec 5912 1 5913
spec 3693 267 10246
subst 10245 10238 10229 10247 10243
subst 10231 10238 10232 10244 10248
subst 10231 10232 9579 10237 10249
* 267 5908
= 10251 1268
refl 3710
law 10253
subst 10252 1268 3650 10222 10254
* 9595 1
* 267 1556
= 10256 10257
spec 5912 267 5913
spec 10258 1 10259
subst 10228 3710 10229 10255 10260
subst 10228 10229 9579 10250 10261
refl 10213
law 10263
subst 10227 3709 9579 10262 10264
subst 10216 10217 9708 10225 10265
* 9704 1
+ 10256 1556
= 10267 10268
* 9863 1
* 9634 1
+ 10271 59
= 10270 10272
all 10273
spec 80 3659 1495
spec 10274 267 10275
spec 10269 1 10276
subst 10212 10213 9708 10266 10277
refl 10209
law 10279
subst 10211 10204 9708 10278 10280
+ 1 10206
= 10207 10282
spec 56 1 1495
refl 10205
law 10285
subst 10283 55 1 10284 10286
subst 10208 10209 9709 10281 10287
* 9705 1
+ 55 10267
= 10289 10290
spec 9913 9700 9914
spec 10291 1 10292
subst 10203 10205 9709 10288 10293
= 9571 64
subst 10295 7755 9701 9946 9574
subst 10200 10201 9709 10294 10296
refl 10197
law 10298
subst 10199 8346 9709 10297 10299
+ 1 9571
= 9577 10301
= 9568 1
= 9568 8520
= 9567 1
= 9567 70
refl 9561
law 10307
subst 10306 7755 9701 9946 10308
subst 10305 9735 9590 9780 10309
refl 9562
law 10311
subst 10304 9561 9590 10310 10312
subst 10303 9618 9583 9656 10313
+ 9562 8346
refl 10315
law 10316
subst 10302 9562 9583 10314 10317
subst 9578 10197 9962 10300 10318
subst 9578 9962 9586 10196 10319
subst 9578 9586 9555 9961 10320
subst 9570 8346 17 9576 10321
subst 9560 9562 584 9566 10322
mp 9556 9557 10323
intro 10324
mp 9553 1495 10325
intro 10326
gen 10327
mp 9547 1495 10328
intro 10329
dne 10330
mp 9544 1495 10331
intro 10332
gen 10333
mp 537 9539 10334
intro 10335
dne 10336
mp 551 9533 10337
intro 10338
intro 10339
intro 10340
gen 10341
gen 10342
gen 10343
gen 10344
gen 10345
mp 561 9526 10346
intro 10347
+ 3644 17
* 738 10349
+ 112 10350
= 10351 1
* 1 3667
* 1 2980
* 112 112
* 17 10355
* 1 10356
+ 17 2980
+ 5 10358
+ 10357 10359
+ 10354 10360
+ 10353 10361
+ 64 10362
* 5 10349
+ 10364 112
* 10365 633
+ 10366 17
= 1 10367
= 10367 1
+ 10357 10358
+ 10354 10370
+ 10353 10371
+ 64 10372
+ 10373 5
* 5 3646
* 127 127
* 112 10376
* 5 10377
+ 112 3655
+ 10378 10379
+ 3656 10380
+ 10375 10381
+ 2743 10382
+ 10383 17
= 10384 1
+ 10372 5
+ 64 10386
+ 10382 17
+ 2743 10388
+ 2743 1
= 10389 10390
= 10388 1
+ 10371 5
+ 10353 10393
+ 10381 17
+ 10375 10395
+ 10375 1
= 10396 10397
= 10395 1
+ 10370 5
+ 10354 10400
+ 10380 17
+ 3656 10402
+ 3656 1
= 10403 10404
= 10402 1
+ 10358 5
+ 10357 10407
+ 10379 17
+ 10378 10409
+ 10378 1
= 10410 10411
= 10409 1
+ 5 2980
+ 17 10414
+ 112 25
+ 17 113
= 10416 10417
spec 4662 5 4663
spec 10418 2980 10419
+ 2980 5
+ 17 10421
+ 3655 17
+ 112 10423
= 10424 113
+ 3655 1
+ 1 3655
= 10426 10427
spec 15 2980 1495
spec 10428 5 10429
refl 10422
law 10431
subst 10425 10421 10414 10430 10432
+ 10379 1
+ 112 10426
= 10434 10435
spec 4681 2980 4682
spec 10436 5 10437
subst 10413 10422 10415 10433 10438
subst 10413 10415 10359 10420 10439
refl 10408
law 10441
subst 10412 10407 10359 10440 10442
+ 10380 1
+ 10378 10434
= 10444 10445
* 267 267
* 127 10447
* 17 10448
+ 10449 5
+ 10450 1
+ 10449 8
= 10451 10452
all 10453
spec 23 10357 1495
spec 10454 10358 10455
spec 10446 5 10456
subst 10406 10408 10360 10443 10457
refl 10401
law 10459
subst 10405 10400 10360 10458 10460
+ 10381 1
+ 3656 10444
= 10462 10463
* 17 3659
+ 10465 5
+ 10466 1
+ 10465 8
= 10467 10468
all 10469
spec 23 10354 1495
spec 10470 10370 10471
spec 10464 5 10472
subst 10399 10401 10361 10461 10473
refl 10394
law 10475
subst 10398 10393 10361 10474 10476
+ 10382 1
+ 10375 10462
= 10478 10479
* 17 869
+ 10481 5
+ 10482 1
+ 10481 8
= 10483 10484
all 10485
spec 23 10353 1495
spec 10486 10371 10487
spec 10480 5 10488
subst 10392 10394 10362 10477 10489
refl 10387
law 10491
subst 10391 10386 10362 10490 10492
+ 10383 1
+ 2743 10478
= 10494 10495
+ 10421 1
+ 2980 8
= 10497 10498
all 10499
spec 23 64 1495
spec 10500 10372 10501
spec 10496 5 10502
subst 10385 10387 10363 10493 10503
= 10367 42
= 10366 1
+ 10354 17
+ 64 10507
* 10508 4598
+ 3656 112
+ 2743 10510
* 10511 4654
= 10512 1
+ 64 10353
+ 10514 10371
+ 2743 10375
+ 10516 1
+ 2743 10397
= 10517 10518
spec 10500 10353 10501
spec 10519 10371 10520
* 64 4598
* 10507 4598
+ 10522 10523
* 2743 4654
* 10510 4654
+ 10525 10526
= 10527 1
+ 10514 10523
+ 10516 10526
= 10530 10517
= 10526 1
+ 10354 10357
+ 10533 10358
+ 3656 10378
+ 10535 1
+ 3656 10411
= 10536 10537
spec 10470 10357 10471
spec 10538 10358 10539
* 10354 4598
* 17 4598
+ 10541 10542
* 3656 4654
* 112 4654
+ 10544 10545
= 10546 1
+ 10533 10542
+ 10535 10545
= 10549 10536
= 10545 1
+ 9748 2980
* 112 51
+ 10553 3655
= 10554 10427
spec 53 17 1495
refl 10552
law 10557
subst 10555 9748 17 10556 10558
* 112 304
+ 10553 326
= 10560 10561
* 127 8
+ 2995 1413
= 10563 10564
all 10565
spec 74 17 1495
spec 10566 51 10567
spec 10562 112 10568
subst 10551 10552 10358 10559 10569
refl 10548
law 10571
subst 10550 10542 10358 10570 10572
+ 1 10545
= 10546 10574
= 10544 1
* 10354 51
* 10354 112
+ 10577 10578
* 3656 51
* 3656 127
+ 10580 10581
= 10582 1
+ 10354 10578
+ 3656 10581
= 10585 10404
= 10581 1
* 2980 112
* 1 10588
* 3655 127
* 5 10590
= 10591 59
* 3655 1
* 112 1413
= 10593 10594
all 4546
spec 86 17 1495
spec 10596 112 10597
spec 10595 112 10598
refl 10589
law 10600
subst 10592 10588 10356 10599 10601
* 3656 1
* 5 10593
= 10603 10604
spec 85 2980 4535
spec 10605 112 10606
subst 10587 10589 10357 10602 10607
refl 10584
law 10609
subst 10586 10578 10357 10608 10610
+ 1 10581
= 10582 10612
spec 53 10354 1495
refl 10579
law 10615
subst 10613 10577 10354 10614 10616
subst 10583 10584 10533 10611 10617
* 3656 304
+ 10580 10603
= 10619 10620
* 10465 8
* 10465 5
* 10465 1
+ 10623 10624
= 10622 10625
all 10626
spec 74 10354 1495
spec 10627 51 10628
spec 10621 112 10629
subst 10576 10579 10533 10618 10630
refl 10543
law 10632
subst 10575 10541 10533 10631 10633
subst 10547 10548 10534 10573 10634
* 10510 1
+ 10603 326
= 10636 10637
* 10466 1
+ 10624 59
= 10639 10640
all 10641
spec 80 10354 1495
spec 10642 17 10643
spec 10638 4598 10644
subst 10532 10543 10534 10635 10645
subst 10532 10534 10371 10540 10646
refl 10529
law 10648
subst 10531 10523 10371 10647 10649
+ 1 10526
= 10527 10651
= 10525 1
* 64 51
* 64 112
+ 10654 10655
* 2743 51
* 2743 127
+ 10657 10658
= 10659 1
+ 64 10655
+ 2743 10658
= 10662 10390
* 2743 1
* 5 70
= 10664 10665
spec 85 5 4535
spec 10666 112 10667
refl 10661
law 10669
subst 10663 10655 10353 10668 10670
+ 1 10658
= 10659 10672
spec 53 64 1495
refl 10656
law 10675
subst 10673 10654 64 10674 10676
subst 10660 10661 10514 10671 10677
* 2743 304
+ 10657 10664
= 10679 10680
* 2980 8
* 2980 5
* 2980 1
+ 10683 10684
= 10682 10685
all 10686
spec 74 64 1495
spec 10687 51 10688
spec 10681 112 10689
subst 10653 10656 10514 10678 10690
refl 10524
law 10692
subst 10652 10522 10514 10691 10693
subst 10528 10529 10515 10650 10694
* 10511 1
+ 10664 10636
= 10696 10697
* 10421 1
+ 10684 59
= 10699 10700
all 10701
spec 80 64 1495
spec 10702 10507 10703
spec 10698 4598 10704
subst 10513 10524 10515 10695 10705
subst 10513 10515 10373 10521 10706
* 10508 371
* 10511 633
= 10709 10696
= 633 1
spec 10139 51 10140
= 1 4666
= 4666 1
= 9924 193
add0 112
law 10716
refl 4633
law 10718
subst 10715 4352 112 10717 10719
addS 112 0
law 10721
subst 10714 4633 371 10720 10722
refl 4629
law 10724
subst 10713 4629 371 10723 10725
subst 10711 4629 4598 10712 10726
refl 10708
law 10728
subst 10710 371 4598 10727 10729
* 1 633
= 10366 10731
= 10365 1
+ 64 10354
+ 10734 17
+ 2743 3656
+ 10736 1
+ 2743 10404
= 10737 10738
spec 10500 10354 10501
spec 10739 17 10740
= 10365 4625
= 10364 1
* 1 10414
* 5 25
+ 2743 59
= 10745 10746
spec 73 5 9798
spec 10747 2980 10748
= 10364 59
= 10349 1
= 10349 42
spec 3681 17 3682
refl 517
law 10754
subst 10752 421 2980 10753 10755
subst 10751 10421 10414 10430 10756
refl 520
law 10758
subst 10750 517 10414 10757 10759
subst 10743 10744 10734 10749 10760
refl 521
law 10762
subst 10742 520 10734 10761 10763
subst 10733 10735 10508 10741 10764
refl 522
law 10766
subst 10732 521 10508 10765 10767
subst 10506 10708 10509 10730 10768
subst 10506 10509 10373 10707 10769
refl 523
law 10771
subst 10505 522 10373 10770 10772
subst 10369 10374 10363 10504 10773
subst 10368 523 10363 10774 10772
+ 10357 10414
+ 10354 10776
+ 10353 10777
+ 64 10778
+ 17 10779
+ 17 3655
+ 10378 10781
+ 3656 10782
+ 10375 10783
+ 2743 10784
+ 112 10785
= 10786 1
+ 17 10778
+ 64 10788
+ 112 10784
+ 2743 10790
= 10791 10390
= 10790 1
+ 17 10777
+ 10353 10794
+ 112 10783
+ 10375 10796
= 10797 10397
= 10796 1
+ 17 10776
+ 10354 10800
+ 112 10782
+ 3656 10802
= 10803 10404
= 10802 1
+ 10357 10415
+ 112 10781
+ 10378 10807
= 10808 10411
refl 10806
law 10810
subst 10809 10415 10359 10420 10811
+ 112 10411
+ 10378 113
= 10813 10814
spec 4662 10357 4663
spec 10815 10414 10816
subst 10805 10806 10360 10812 10817
refl 10801
law 10819
subst 10804 10800 10360 10818 10820
+ 112 10404
+ 3656 113
= 10822 10823
spec 4662 10354 4663
spec 10824 10776 10825
subst 10799 10801 10361 10821 10826
refl 10795
law 10828
subst 10798 10794 10361 10827 10829
+ 112 10397
+ 10375 113
= 10831 10832
spec 4662 10353 4663
spec 10833 10777 10834
subst 10793 10795 10362 10830 10835
refl 10789
law 10837
subst 10792 10788 10362 10836 10838
+ 112 10390
+ 2743 113
= 10840 10841
spec 4662 64 4663
spec 10842 10778 10843
subst 10787 10789 10363 10839 10844
= 10351 113
= 10350 1
+ 1 1043
+ 51 10848
* 10849 10414
+ 5 3662
+ 51 10851
* 10852 10781
= 10853 1
+ 10353 10533
+ 64 10855
+ 10414 10856
+ 10375 10535
+ 2743 10858
+ 10781 10859
= 10860 1
+ 10357 2980
+ 10354 10862
+ 10353 10863
+ 64 10864
+ 5 10865
+ 10378 3655
+ 3656 10867
+ 10375 10868
+ 2743 10869
+ 17 10870
= 10871 1
+ 5 10864
+ 64 10873
+ 17 10869
+ 2743 10875
= 10876 10390
= 10875 1
+ 5 10863
+ 10353 10879
+ 17 10868
+ 10375 10881
= 10882 10397
= 10881 1
+ 5 10862
+ 10354 10885
+ 17 10867
+ 3656 10887
= 10888 10404
+ 17 10411
+ 10378 25
= 10890 10891
spec 9993 10357 9994
spec 10892 2980 10893
refl 10886
law 10895
subst 10889 10885 10776 10894 10896
+ 17 10404
+ 3656 25
= 10898 10899
spec 9993 10354 9994
spec 10900 10862 10901
subst 10884 10886 10777 10897 10902
refl 10880
law 10904
subst 10883 10879 10777 10903 10905
+ 17 10397
+ 10375 25
= 10907 10908
spec 9993 10353 9994
spec 10909 10863 10910
subst 10878 10880 10778 10906 10911
refl 10874
law 10913
subst 10877 10873 10778 10912 10914
+ 17 10390
+ 2743 25
= 10916 10917
spec 9993 64 9994
spec 10918 10864 10919
subst 10872 10874 10779 10915 10920
+ 2980 10856
+ 5 10922
+ 3655 10859
+ 17 10924
= 10925 25
= 10924 1
+ 2980 10855
+ 64 10928
+ 3655 10858
+ 2743 10930
= 10931 10390
= 10930 1
+ 2980 10533
+ 10353 10934
+ 3655 10535
+ 10375 10936
= 10937 10397
= 10936 1
+ 2980 10357
+ 10354 10940
+ 3655 10378
+ 3656 10942
= 10943 10404
spec 10428 10357 10429
refl 10941
law 10946
subst 10944 10940 10862 10945 10947
+ 3655 10404
+ 3656 10426
= 10949 10950
+ 3659 8
+ 3659 1
+ 5 10953
= 10952 10954
all 10955
spec 34 2980 1495
spec 10956 10354 10957
spec 10951 10357 10958
subst 10939 10941 10863 10948 10959
refl 10935
law 10961
subst 10938 10934 10863 10960 10962
+ 3655 10397
+ 10375 10426
= 10964 10965
spec 10956 10353 10957
spec 10966 10533 10967
subst 10933 10935 10864 10963 10968
refl 10929
law 10970
subst 10932 10928 10864 10969 10971
+ 3655 10390
+ 2743 10426
= 10973 10974
spec 10956 64 10957
spec 10975 10855 10976
subst 10927 10929 10865 10972 10977
refl 10923
law 10979
subst 10926 10922 10865 10978 10980
+ 10781 1
+ 17 10426
= 10982 10983
spec 9652 2980 9653
spec 10984 10856 10985
subst 10861 10923 10866 10981 10986
subst 10861 10866 10779 10921 10987
* 51 10414
* 10848 10414
+ 10989 10990
* 51 10781
* 10851 10781
+ 10992 10993
= 10994 1
+ 10414 10990
+ 10781 10993
= 10997 10982
= 10993 1
+ 10353 10357
+ 10734 11000
+ 10375 10378
+ 10736 11002
= 11003 1
+ 10354 11000
+ 64 11005
+ 3656 11002
+ 2743 11007
= 11008 10390
+ 3656 10397
+ 10375 10404
= 11010 11011
+ 10465 1
+ 5 11013
= 10468 11014
all 11015
spec 34 10354 1495
spec 11016 10353 11017
spec 11012 10357 11018
refl 11006
law 11020
subst 11009 11005 10855 11019 11021
spec 10739 11000 10740
subst 11004 11006 10856 11022 11023
* 1043 10414
+ 10744 11025
* 5 10781
* 3662 10781
+ 11027 11028
= 11029 1
+ 10734 11025
+ 10736 11028
= 11032 10737
= 11028 1
* 1043 5
* 1043 2980
+ 11035 11036
* 3662 17
* 3662 3655
+ 11038 11039
= 11040 1
+ 10353 11036
+ 10375 11039
= 11043 10397
= 11039 1
* 112 2980
* 1 11046
* 127 3655
* 5 11048
= 11049 59
= 11048 1
* 421 112
* 3644 127
= 11053 2384
refl 11052
law 11055
subst 11054 421 2980 10753 11056
= 1 11053
* 3644 1
* 127 326
= 11059 11060
spec 3694 17 3695
spec 11061 112 11062
subst 11058 11052 11046 11063 11056
subst 11051 11052 10588 11057 11064
subst 11051 10588 10356 10599 11065
refl 11047
law 11067
subst 11050 11046 10356 11066 11068
spec 4534 2980 4536
subst 11045 11047 10357 11069 11070
refl 11042
law 11072
subst 11044 11036 10357 11071 11073
+ 1 11039
= 11040 11075
= 11038 1
* 1 148
* 5 146
= 11079 59
refl 11078
law 11081
subst 11080 148 3667 3683 11082
spec 4534 5 4536
subst 11077 11078 10353 11083 11084
refl 11037
law 11086
subst 11076 11035 10353 11085 11087
subst 11041 11042 11000 11074 11088
* 3662 25
+ 11038 4532
= 11090 11091
* 3664 8
* 3664 5
* 3664 1
+ 11094 11095
= 11093 11096
all 11097
spec 74 1043 1495
spec 11098 5 11099
spec 11092 2980 11100
subst 11034 11037 11000 11089 11101
refl 11031
law 11103
subst 11033 11025 11000 11102 11104
+ 1 11028
= 11029 11106
refl 11026
law 11108
subst 11107 10744 10734 10749 11109
subst 11030 11031 11001 11105 11110
* 10851 1
+ 59 4532
= 11112 11113
spec 79 1043 9824
spec 11114 10414 11115
subst 10999 11026 11001 11111 11116
subst 10999 11001 10856 11024 11117
refl 10996
law 11119
subst 10998 10990 10856 11118 11120
+ 1 10993
= 10994 11122
= 10992 1
* 51 2980
+ 233 11125
* 51 3655
+ 5375 11127
= 11128 1
+ 5 11125
+ 17 11127
= 11131 25
spec 56 2980 1495
refl 11130
law 11134
subst 11132 11125 2980 11133 11135
+ 1 11127
= 11128 11137
spec 56 5 1495
refl 11126
law 11140
subst 11138 233 5 11139 11141
subst 11129 11130 10414 11136 11142
* 51 25
+ 5375 55
= 11144 11145
* 51 8
+ 233 55
= 11147 11148
all 11149
spec 74 51 1495
spec 11150 5 11151
spec 11146 2980 11152
subst 11124 11126 10414 11143 11153
refl 10991
law 11155
subst 11123 10989 10414 11154 11156
subst 10995 10996 10857 11121 11157
* 10852 1
+ 55 11112
= 11159 11160
spec 9913 10848 9914
spec 11161 10414 11162
subst 10854 10991 10857 11158 11163
subst 10854 10857 10779 10988 11164
* 10849 517
* 10852 10349
= 11167 11159
refl 11166
law 11169
subst 11168 517 10414 10757 11170
* 1 10349
= 10350 11172
= 738 1
+ 10848 51
+ 10851 51
= 11176 1
+ 51 1043
+ 1 11178
+ 5 304
+ 51 8
= 11180 11181
spec 34 1 1495
spec 33 51 11183
spec 11182 1043 11184
+ 1043 51
+ 1 11186
+ 3662 51
+ 5 11188
= 11189 8
+ 3662 1
+ 1 3662
= 11191 11192
spec 15 1043 1495
spec 11193 51 11194
refl 11187
law 11196
subst 11190 11186 11178 11195 11197
+ 10851 1
+ 5 11191
= 11199 11200
spec 22 1043 9694
spec 11201 51 11202
subst 11177 11187 11179 11198 11203
subst 11177 11179 10849 11185 11204
s 10848
= 1 11176
+ 10848 0
s 11208
+ 10851 0
s 11210
= 11211 193
add0 10848
law 11213
refl 11209
law 11215
subst 11212 11208 10848 11214 11216
addS 10848 0
law 11218
subst 11177 11209 11206 11217 11219
refl 11175
law 11221
subst 11207 11175 11206 11220 11222
= 738 193
= 640 1
* 4598 1
* 4654 5
= 11227 1
+ 55 326
+ 233 2995
= 11230 1
+ 1 326
+ 5 2995
= 11233 8
refl 11232
law 11235
subst 11234 326 1043 4539 11236
+ 1 2995
= 11230 11238
refl 11229
law 11240
subst 11239 55 1 10284 11241
subst 11231 11232 10848 11237 11242
* 4654 1
+ 55 1413
= 11244 11245
spec 9913 112 9914
spec 11246 1 11247
subst 11228 11229 10848 11243 11248
= 640 64
refl 376
law 11251
subst 11250 371 4598 10727 11252
subst 11225 11226 10848 11249 11253
refl 516
law 11255
subst 11224 376 10848 11254 11256
subst 11174 11206 11175 11223 11257
subst 11174 11175 10849 11205 11258
refl 518
law 11260
subst 11173 516 10849 11259 11261
subst 10847 11166 10850 11171 11262
subst 10847 10850 10779 11165 11263
refl 519
law 11265
subst 10846 518 10779 11264 11266
subst 10352 10780 10363 10845 11267
subst 10352 10363 523 10775 11268
gen 11269
gen 11270
gen 11271
gen 11272
mp 528 10348 11273
intro 11274
imp 495 9115
all 11276
imp 11277 89
all 11278
imp 11279 89
imp 204 11280
all 11281
spec 11281 1 1495
spec 92 1 1495
mp 92 11283 11284
intro 11285
imp 375 9115
all 11287
imp 11288 89
all 11289
imp 11290 89
imp 451 11291
imp 11281 11292
all 11293
= 7 0
imp 11295 89
all 11296
imp 11297 89
imp 11298 506
all 11299
imp 11300 89
all 11301
imp 11302 89
imp 97 11303
ind 11281
* 6 112
s 11306
* 11307 1
* 253 0
s 11309
= 11308 11310
imp 11311 89
all 11312
imp 11313 89
imp 11298 11314
all 11315
spec 11301 0 1495
spec 181 1 1495
imp 97 186
imp 251 11319
= 737 17
imp 11321 89
all 11322
imp 11323 89
imp 108 5486
imp 11324 11325
all 11326
spec 125 193 1495
spec 11327 0 11328
spec 11320 1 11329
mp 11298 11330 1495
spec 97 1 1495
mp 97 11331 11332
mp 180 11318 11333
intro 11334
dne 11335
intro 11336
gen 11337
mp 11316 11317 11338
intro 11339
intro 11340
mp 11304 11305 11341
spec 8305 5 8306
mp 102 11343 8308
mp 451 11344 1495
mp 204 1495 11345
= 7 633
imp 11347 89
all 11348
imp 11349 89
* 7786 17
s 11351
= 9125 11352
imp 11353 89
all 11354
imp 11355 89
imp 11350 11356
all 11357
imp 11358 89
all 11359
imp 11360 89
* 456 5
= 11362 9321
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
= 113 112
imp 11369 89
all 11370
imp 11371 89
* 586 5
= 11373 9332
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 9106 11380
imp 9260 11381
imp 7784 11382
imp 7781 11383
imp 7339 1667
imp 317 11385
all 11386
* 757 5
s 9357
= 11388 11389
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 451 11396
imp 7911 11397
imp 11387 11398
imp 7830 11399
all 11400
= 304 591
imp 11402 89
all 11403
imp 11404 89
imp 436 1767
imp 317 11406
all 11407
* 790 5
* 7048 1
s 11410
= 11409 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 451 11418
imp 447 11419
imp 11408 11420
imp 11405 11421
all 11422
all 11423
spec 472 112 1495
spec 11424 17 11425
spec 11401 17 11426
spec 11384 5 11427
mp 432 11428 1495
mp 443 11429 1495
spec 92 17 1495
mp 11372 11430 11431
mp 812 11432 1495
= 7 635
imp 11434 89
all 11435
imp 11436 89
* 9462 17
s 11438
= 9494 11439
imp 11440 89
all 11441
imp 11442 89
imp 11437 11443
all 11444
imp 11445 89
all 11446
imp 11447 89
= 7 861
imp 11449 89
all 11450
imp 11451 89
* 8055 1
* 8086 17
s 11454
= 11453 11455
imp 11456 89
all 11457
imp 11458 89
imp 11452 11459
all 11460
imp 11461 89
all 11462
imp 11463 89
* 127 11439
+ 11465 17
* 9462 11466
s 11467
= 9494 11468
imp 11469 89
all 11470
imp 11471 89
imp 11437 11472
all 11473
* 17 9321
+ 11475 1
spec 11462 11476 1495
* 790 1
= 11478 5
imp 11479 89
all 11480
imp 11481 89
s 9571
* 9174 11483
* 112 11483
+ 11485 5
* 7786 11486
s 11487
= 1 11468
* 9462 1
s 11490
* 127 11491
+ 11492 1
* 9462 11493
s 11494
* 9464 11491
= 11495 11496
* 8086 1
s 11498
* 5 11499
+ 11500 1
* 8086 11501
s 11502
* 8086 5
s 11504
* 11505 11499
= 11503 11506
all 11507
spec 483 7786 1495
spec 11508 112 11509
spec 11497 5 11510
refl 11488
law 11512
subst 11489 11488 11484 11511 11513
= 1 127
imp 11515 89
* 9464 11439
= 9494 11517
imp 11518 89
all 11519
imp 11520 89
* 8086 267
s 11522
= 11478 11523
imp 11524 89
all 11525
imp 11526 89
* 11523 5
= 11478 11528
imp 11529 89
all 11530
imp 11531 89
imp 11527 11532
= 9414 17
imp 11534 89
all 11535
imp 11536 89
= 9414 69
imp 11538 89
all 11539
imp 11540 89
imp 11537 11541
all 11542
* 193 584
s 11544
spec 337 11545 1495
spec 11543 9174 11546
spec 11533 11483 11547
= 7 267
imp 11549 89
all 11550
imp 11551 89
= 11453 11523
imp 11553 89
all 11554
imp 11555 89
imp 9491 11556
spec 11557 1 1495
spec 209 127 9058
spec 340 1 1495
spec 339 127 11560
mp 11437 11561 1495
mp 1509 11559 11562
mp 11516 11563 1495
mp 11552 11558 11564
mp 9498 11548 11565
mp 11521 1495 11566
intro 11567
* 8086 112
s 11569
* 11523 11570
= 11453 11571
imp 11572 89
all 11573
imp 11574 89
subst 4297 1 127 1495 4317
* 861 762
s 11577
* 11578 1
= 11579 5
imp 11580 89
all 11581
imp 11582 89
* 11483 9174
= 1 11517
* 9464 1
* 1 9464
= 11586 11587
spec 66 9174 1495
spec 11588 11483 11589
refl 11484
law 11591
subst 11585 11484 11584 11590 11592
* 7018 1
= 11594 11439
imp 11595 89
all 11596
imp 11597 89
= 11579 11570
imp 11599 89
all 11600
imp 11601 89
* 11570 5
= 11579 11603
imp 11604 89
all 11605
imp 11606 89
imp 11602 11607
* 1281 795
s 11609
* 11610 1
= 11611 17
imp 11612 89
all 11613
imp 11614 89
= 11611 69
imp 11616 89
all 11617
imp 11618 89
imp 11615 11619
all 11620
spec 337 6989 1495
spec 11621 11483 11622
spec 11608 9174 11623
* 6989 17
= 11625 11483
spec 11596 17 1495
mp 11626 11627 1495
intro 11628
mp 11598 11624 11629
subst 11583 11584 11484 11593 11630
subst 11575 127 1 11576 11631
mp 11521 1495 11632
intro 11633
mp 11516 11568 11634
intro 11635
dne 11636
subst 11482 11484 11488 11514 11637
intro 11638
gen 11639
mp 11474 11477 11640
intro 11641
mp 11464 1495 11642
intro 11643
gen 11644
mp 11365 1495 11645
intro 11646
dne 11647
mp 11448 1495 11648
intro 11649
gen 11650
mp 11368 11433 11651
intro 11652
dne 11653
mp 11361 1495 11654
intro 11655
gen 11656
mp 11279 11346 11657
intro 11658
dne 11659
intro 11660
intro 11661
gen 11662
mp 11294 11342 11663
mp 11282 11286 11664
intro 11665
intro 11666
gen 11667
gen 11668
mp 515 11275 11669
intro 11670
s 148
* 17 11672
+ 11673 5
* 112 11674
s 11675
= 11676 1
* 17 17
* 5 11678
* 1 11679
+ 1364 2743
+ 11680 11681
+ 51 11682
s 421
* 11684 11672
= 1 11685
= 11685 1
+ 51 2743
+ 51 1364
* 11688 11689
+ 51 2980
+ 51 3667
* 11691 11692
= 11693 1
+ 11680 2743
+ 11689 11695
* 5 10356
+ 11697 2980
+ 11692 11698
= 11699 1
+ 1364 11695
+ 51 11701
+ 3667 11698
+ 51 11703
= 11704 304
+ 11697 1
+ 3667 11706
+ 3667 1
+ 11697 11708
= 11707 11709
+ 3646 8
+ 3646 1
+ 5 11712
= 11711 11713
all 11714
spec 34 1364 1495
spec 11715 11680 11716
spec 11710 2743 11717
refl 11702
law 11719
subst 11705 11701 11682 11718 11720
+ 11692 1
+ 51 11708
= 11722 11723
+ 9909 1
= 11725 11181
all 11726
spec 23 51 1495
spec 11727 1364 11728
spec 11724 11695 11729
subst 11700 11702 11683 11721 11730
* 51 11689
* 2743 11689
+ 11732 11733
* 51 11692
* 2980 11692
+ 11735 11736
= 11737 1
+ 11689 11733
+ 11692 11736
= 11740 11722
= 11736 1
+ 2743 11680
+ 2980 1
+ 1 2980
= 11744 11745
spec 15 2743 1495
spec 11746 11680 11747
* 2743 1364
+ 10657 11749
* 2980 51
* 2980 3667
+ 11751 11752
= 11753 1
+ 2743 11749
+ 2980 11752
= 11756 11744
= 11752 1
* 1 11678
* 5 11759
* 5 10355
* 17 11761
= 11762 1
* 64 11678
spec 10666 11678 10667
* 59 11678
* 69 10355
* 1 10355
= 11767 11768
= 70 1364
spec 66 5 1495
spec 11770 1 11771
refl 11766
law 11773
subst 11769 59 64 11772 11774
= 1 11767
spec 3675 1 3676
spec 84 11678 11777
subst 11776 11766 11760 11778 11774
subst 11763 11766 11764 11775 11779
subst 11763 11764 11680 11765 11780
* 17 1364
* 5 11782
* 112 3667
* 17 11784
= 11785 70
= 11784 1
* 1364 17
* 3667 1
* 5 326
= 11789 11790
spec 85 17 4535
spec 11791 17 11792
* 70 17
* 148 112
= 11795 1043
= 326 1043
spec 66 17 1495
spec 11797 1 11798
refl 11794
law 11800
subst 11796 70 1364 11799 11801
= 1 11795
spec 10596 1 10597
spec 3674 17 11804
subst 11803 11794 11782 11805 11801
subst 11787 11794 11788 11802 11806
subst 11787 11788 11759 11793 11807
refl 11783
law 11809
subst 11786 11782 11759 11808 11810
* 17 326
= 10684 11812
spec 3675 17 3676
spec 11813 1364 11814
subst 11758 11783 11760 11811 11815
subst 11758 11760 11680 11781 11816
refl 11755
law 11818
subst 11757 11749 11680 11817 11819
+ 1 11752
= 11753 11821
spec 53 2743 1495
refl 11750
law 11824
subst 11822 10657 2743 11823 11825
subst 11754 11755 11743 11820 11826
* 2980 304
+ 11751 10684
= 11828 11829
* 3655 8
+ 3658 10593
= 11831 11832
all 11833
spec 74 2743 1495
spec 11834 51 11835
spec 11830 1364 11836
subst 11742 11750 11743 11827 11837
subst 11742 11743 11695 11748 11838
refl 11739
law 11840
subst 11741 11733 11695 11839 11841
+ 1 11736
= 11737 11843
= 11735 1
* 51 51
* 51 1364
+ 11846 11847
* 51 3667
+ 11846 11849
= 11850 1
+ 51 11847
+ 51 11849
= 11853 304
spec 56 1364 1495
refl 11852
law 11856
subst 11854 11847 1364 11855 11857
+ 1 11849
= 11850 11859
spec 56 51 1495
refl 11848
law 11862
subst 11860 11846 51 11861 11863
subst 11851 11852 11689 11858 11864
* 51 304
+ 11846 55
= 11866 11867
spec 11150 51 11151
spec 11868 1364 11869
subst 11845 11848 11689 11865 11870
refl 11734
law 11872
subst 11844 11732 11689 11871 11873
subst 11738 11739 11696 11842 11874
* 11691 1
+ 55 10684
= 11876 11877
spec 9913 2743 9914
spec 11878 11689 11879
subst 11694 11734 11696 11875 11880
subst 11694 11696 11683 11731 11881
* 11688 474
* 11691 11672
= 11884 11876
= 11672 1
+ 1364 51
+ 1 3667
= 11708 11888
spec 15 1364 1495
spec 11889 51 11890
s 1364
+ 3667 51
= 1 11893
= 11893 1
+ 1364 0
s 11896
+ 3667 0
s 11898
= 11899 193
add0 1364
law 11901
refl 11897
law 11903
subst 11900 11896 1364 11902 11904
addS 1364 0
law 11906
subst 11895 11897 11892 11905 11907
refl 11887
law 11909
subst 11894 11887 11892 11908 11910
= 11672 193
refl 474
law 11913
subst 11912 70 1364 11799 11914
subst 11886 11892 11887 11911 11915
subst 11886 11887 11689 11891 11916
refl 11883
law 11918
subst 11885 474 11689 11917 11919
* 1 11672
= 11685 11921
= 11684 1
+ 2743 51
spec 11746 51 11747
s 2743
+ 2980 51
= 1 11927
= 11927 1
+ 2743 0
s 11930
+ 2980 0
s 11932
= 11933 193
add0 2743
law 11935
refl 11931
law 11937
subst 11934 11930 2743 11936 11938
addS 2743 0
law 11940
subst 11929 11931 11926 11939 11941
refl 11924
law 11943
subst 11928 11924 11926 11942 11944
= 11684 193
spec 11797 5 11798
refl 479
law 11948
subst 11946 69 2743 11947 11949
subst 11923 11926 11924 11945 11950
subst 11923 11924 11688 11925 11951
refl 480
law 11953
subst 11922 479 11688 11952 11954
subst 11687 11883 11690 11920 11955
subst 11687 11690 11683 11882 11956
subst 11686 480 11683 11957 11954
+ 11682 51
+ 3667 2980
+ 11697 11960
+ 11961 51
= 11962 1
+ 51 11681
+ 11680 11964
+ 11697 304
+ 51 11706
= 11966 11967
* 17 10377
+ 11969 8
+ 11969 1
+ 5 11971
= 11970 11972
all 11973
spec 34 11680 1495
spec 11974 51 11975
spec 11968 11681 11976
+ 11681 51
+ 11680 11978
+ 11960 51
+ 11697 11980
= 11981 11706
= 11980 1
+ 1364 11688
+ 3667 304
= 11985 11723
spec 11715 51 11716
spec 11986 2743 11987
+ 1364 11924
+ 3667 11927
= 11990 11708
refl 11989
law 11992
subst 11991 11924 11688 11925 11993
+ 11960 1
+ 3667 11744
= 11995 11996
+ 3646 5
+ 11998 1
= 11999 11711
all 12000
spec 23 1364 1495
spec 12001 2743 12002
spec 11997 51 12003
subst 11983 11989 11984 11994 12004
subst 11983 11984 11964 11988 12005
refl 11979
law 12007
subst 11982 11978 11964 12006 12008
+ 11961 1
+ 11697 11995
= 12010 12011
+ 11969 5
+ 12013 1
= 12014 11970
all 12015
spec 23 11680 1495
spec 12016 11681 12017
spec 12012 51 12018
subst 11963 11979 11965 12009 12019
subst 11963 11965 11683 11977 12020
s 11682
= 1 11962
+ 11682 0
s 12024
+ 11961 0
s 12026
= 12027 193
add0 11682
law 12029
refl 12025
law 12031
subst 12028 12024 11682 12030 12032
addS 11682 0
law 12034
subst 11963 12025 12022 12033 12035
refl 11959
law 12037
subst 12023 11959 12022 12036 12038
= 11676 193
= 11675 1
* 1 2743
+ 12042 5
+ 1 12043
* 17 12044
* 5 2980
+ 12046 17
+ 5 12047
* 112 12048
= 12049 1
* 17 12043
+ 70 12051
* 112 12047
+ 148 12053
= 12054 1
+ 1364 12051
+ 3667 12053
= 12057 11708
= 12053 1
* 17 12042
+ 12060 69
* 112 12046
+ 12062 421
= 12063 1
+ 11680 69
+ 11697 421
= 12066 11706
refl 12065
law 12068
subst 12067 69 2743 11947 12069
+ 1 421
= 12063 12071
= 12062 1
* 17 2743
* 1 12074
* 5 11046
= 12076 59
= 11046 1
* 2743 17
spec 11813 17 11814
* 69 17
= 11052 1043
refl 12081
law 12083
subst 12082 69 2743 11947 12084
= 1 11052
* 112 70
= 1220 12087
spec 10596 5 10597
spec 12088 17 12089
subst 12086 12081 12074 12090 12084
subst 12078 12081 12079 12085 12091
subst 12078 12079 11679 12080 12092
refl 12075
law 12094
subst 12077 12074 11679 12093 12095
* 1364 2743
spec 11791 2743 11792
* 70 2743
* 148 2980
= 12100 10354
refl 12099
law 12102
subst 12101 70 1364 11799 12103
= 1 12100
spec 3674 2743 11804
subst 12105 12099 12060 12106 12103
subst 12073 12099 12097 12104 12107
subst 12073 12097 12075 12098 12108
subst 12073 12075 11680 12096 12109
refl 12061
law 12111
subst 12072 12060 11680 12110 12112
subst 12064 12065 11695 12070 12113
+ 12046 1
* 112 12115
+ 12062 326
= 12116 12117
spec 10566 12042 10567
spec 12118 5 12119
subst 12059 12061 11695 12114 12120
refl 12056
law 12122
subst 12058 12051 11695 12121 12123
+ 1 12053
= 12054 12125
refl 12052
law 12127
subst 12126 70 1364 11799 12128
subst 12055 12056 11701 12124 12129
spec 10566 1 10567
spec 9761 12043 12131
subst 12050 12052 11701 12130 12132
subst 12050 11701 11682 11718 12133
= 11675 326
= 11674 1
+ 12043 1
+ 12047 5
= 12138 1
+ 12042 13
+ 12046 8
+ 5 12115
= 12141 12142
* 17 3655
+ 12144 8
+ 12144 1
+ 5 12146
= 12145 12147
all 12148
spec 34 12042 1495
spec 12149 1 12150
spec 12143 5 12151
+ 12042 8
+ 12046 18
= 12154 12115
refl 12153
law 12156
subst 12155 8 13 9951 12157
+ 12047 1
+ 12046 25
= 12159 12160
+ 12144 5
+ 12162 1
= 12163 12145
all 12164
spec 23 12042 1495
spec 12165 5 12166
spec 12161 1 12167
subst 12139 12153 12140 12158 12168
subst 12139 12140 12044 12152 12169
= 11674 13
= 11673 1
* 5 11689
* 17 11692
= 12174 1
+ 5 12042
spec 9084 12042 9085
* 5 1364
+ 9745 12178
* 17 3667
+ 9748 12180
= 12181 1
+ 5 12178
+ 17 12180
= 12184 25
= 12180 1
* 64 17
spec 10666 17 10667
* 59 17
* 69 112
= 12190 1043
refl 12189
law 12192
subst 12191 59 64 11772 12193
= 1 12190
spec 84 17 11777
subst 12195 12189 12178 12196 12193
subst 12186 12189 12187 12194 12197
subst 12186 12187 12042 12188 12198
refl 12183
law 12200
subst 12185 12178 12042 12199 12201
+ 1 12180
= 12181 12203
refl 12179
law 12205
subst 12204 9745 5 4319 12206
subst 12182 12183 12176 12202 12207
spec 9777 1364 9778
subst 12175 12179 12176 12208 12209
subst 12175 12176 12043 12177 12210
= 11673 70
refl 475
law 12213
subst 12212 474 11689 11917 12214
subst 12172 12173 12043 12211 12215
refl 476
law 12217
subst 12171 475 12043 12216 12218
subst 12136 12137 12044 12170 12219
refl 477
law 12221
subst 12135 476 12044 12220 12222
subst 12041 12045 11682 12134 12223
refl 478
law 12225
subst 12040 477 11682 12224 12226
subst 11677 12022 11959 12039 12227
subst 11677 11959 11683 12021 12228
subst 11677 11683 480 11958 12229
gen 12230
gen 12231
gen 12232
mp 484 11671 12233
intro 12234
* 6365 5
* 6989 1
s 12237
= 12236 12238
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
= 58 267
imp 12246 89
all 12247
spec 7783 193 1495
spec 308 1 1495
mp 308 12249 12250
= 113 127
imp 12252 89
all 12253
imp 12254 89
imp 707 186
imp 7634 12256
spec 11327 17 11328
spec 12257 112 12258
+ 193 5
= 12260 17
spec 493 5 1495
+ 6 17
= 12263 1
+ 51 13
+ 168 5
= 1 12266
= 12266 1
+ 4596 5
= 12269 1
+ 51 18
= 12271 304
refl 11181
law 12273
subst 12272 8 13 9951 12274
+ 4596 1
+ 51 25
= 12276 12277
spec 11727 5 11728
spec 12278 1 12279
subst 12270 11181 12265 12275 12280
= 12266 13
= 168 1
+ 5 51
spec 9084 51 9085
= 1 4624
= 4624 1
+ 5 0
s 12288
= 4632 193
add0 5
law 12291
refl 12289
law 12293
subst 12290 12288 5 12292 12294
addS 5 0
law 12296
subst 12287 12289 6 12295 12297
refl 12284
law 12299
subst 12286 12284 6 12298 12300
subst 12283 12284 9909 12285 12301
refl 7
law 12303
subst 12282 6 9909 12302 12304
subst 12268 11725 12265 12281 12305
subst 12267 7 12265 12306 12304
+ 304 5
spec 11727 1 11728
spec 11726 5 12309
= 12263 42
= 6 1
+ 1 51
spec 15 1 1495
spec 14 51 12314
= 1 12284
= 12284 1
+ 1 0
s 12318
= 12289 193
add0 1
law 12321
refl 12319
law 12323
subst 12320 12318 1 12322 12324
addS 1 0
law 12326
subst 12317 12319 193 12325 12327
refl 12313
law 12329
subst 12316 12313 193 12328 12330
subst 12312 12313 304 12315 12331
refl 12260
law 12333
subst 12311 193 304 12332 12334
subst 12264 12308 12265 12310 12335
subst 12264 12265 7 12307 12336
subst 12264 7 17 1495 12337
mp 12261 12262 12338
intro 12339
mp 495 12259 12340
mp 12255 12341 1495
mp 9106 12251 12342
* 7933 5
s 11594
= 12344 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
* 6365 1
* 6364 6364
* 6364 12354
s 12355
= 12353 12356
imp 12357 89
all 12358
= 304 6364
imp 12360 89
all 12361
imp 12362 89
spec 419 452 1495
= 304 640
imp 12365 89
all 12366
imp 12367 89
imp 317 12368
imp 9268 12369
spec 324 168 1495
spec 12370 267 12371
mp 9264 12372 9299
mp 7830 12373 1495
mp 12363 12364 12374
* 635 762
s 12376
* 12377 5
s 11579
= 12378 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
* 633 17
* 633 7932
* 12387 12388
+ 12389 5
* 7933 12390
= 12391 12345
imp 12392 89
all 12393
imp 12394 89
* 371 6364
* 3884 12396
+ 12397 1
spec 12384 12398 1495
* 6365 12398
* 6989 12397
s 12401
= 12400 12402
spec 12393 12397 1495
= 12391 1
* 6365 12397
+ 12406 12353
* 7933 12389
+ 12408 12344
= 12409 1
+ 12406 12356
* 7932 7932
* 7932 12412
s 12413
+ 12408 12414
= 12415 1
* 585 12397
s 12417
+ 12406 12418
* 6927 12389
s 12420
+ 12408 12421
= 12422 1
+ 6365 585
* 12424 12397
s 12425
+ 7933 6927
* 12427 12389
s 12428
* 1 12389
s 12430
= 12429 12431
= 1 7018
= 7018 1
+ 371 168
* 12435 584
s 12436
+ 633 371
* 12438 591
s 12439
= 12440 1
+ 6364 585
s 12442
= 1 12427
+ 7933 1
+ 7932 1
s 12446
= 12445 12447
spec 11 6364 1495
spec 12448 585 12449
refl 12424
law 12451
subst 12444 12424 12443 12450 12452
= 12440 193
* 12438 1
+ 643 376
= 12455 12456
+ 635 5
* 12458 1
+ 8534 59
= 12459 12460
all 12461
spec 80 371 1495
spec 12462 168 12463
spec 12457 584 12464
refl 12437
law 12466
subst 12454 12436 12442 12465 12467
subst 12441 12443 12424 12453 12468
s 4428
= 7018 12470
+ 371 17
s 12472
= 1 12438
addS 371 17
law 12475
refl 12435
law 12477
subst 12474 12435 12473 12476 12478
= 635 193
+ 633 112
= 1 12481
refl 12472
law 12483
subst 12482 12472 127 1495 12484
refl 633
law 12486
subst 12480 127 12472 12485 12487
subst 9920 12473 12435 12479 12488
refl 6989
law 12490
subst 12471 633 12435 12489 12491
subst 12434 12437 12424 12469 12492
subst 12433 6989 12424 12493 12491
refl 12426
law 12495
subst 12432 12424 6989 12494 12496
+ 12406 12417
s 12498
+ 12408 12420
s 12500
= 12501 193
= 1 12428
* 12427 1
* 7933 1
* 6927 1
+ 12505 12506
= 12504 12507
+ 12377 5
* 12509 1
* 12377 1
+ 12511 59
= 12510 12512
all 12513
spec 80 6365 1495
spec 12514 585 12515
spec 12508 12397 12516
refl 12425
law 12518
subst 12503 12425 12498 12517 12519
refl 12499
law 12521
subst 12502 12498 12425 12520 12522
addS 12406 12417
law 12524
subst 12423 12499 12426 12523 12525
subst 12423 12426 12402 12497 12526
+ 12408 193
= 12415 12528
= 1 12420
= 12420 1
* 168 3884
* 584 12396
* 12532 12533
* 591 12388
* 1 12535
= 12536 12413
* 371 12387
= 1 12538
= 12538 1
* 168 5
* 371 12541
* 371 17
* 633 12543
= 12544 643
refl 12542
law 12546
subst 12545 12541 584 1495 12547
+ 12046 3667
+ 2743 12549
+ 5 12550
= 1 12544
= 12544 1
+ 5 2743
* 4598 12554
* 4654 10358
= 12556 1
+ 12554 12549
+ 10358 1
+ 17 11744
= 12559 12560
spec 9652 2743 9653
spec 12561 12549 12562
* 51 12554
* 112 12554
+ 12564 12565
* 51 10358
* 127 10358
+ 12567 12568
= 12569 1
+ 12554 12565
+ 10358 12568
= 12572 12559
= 12568 1
+ 3667 12046
+ 1 3646
= 11712 12576
spec 15 3667 1495
spec 12577 12046 12578
* 112 2743
+ 148 12580
* 127 2980
+ 146 12582
= 12583 1
+ 3667 12580
+ 3646 12582
= 12586 11712
= 12582 1
* 5 421
* 17 3644
= 12590 70
refl 12589
law 12592
subst 12591 421 2980 10753 12593
* 3667 17
spec 3671 17 3677
* 148 17
* 146 112
= 12598 1043
refl 12597
law 12600
subst 12599 148 3667 3683 12601
= 1 12598
spec 3689 17 3696
subst 12603 12597 12580 12604 12601
subst 12588 12597 12595 12602 12605
subst 12588 12595 12589 12596 12606
subst 12588 12589 12046 12594 12607
refl 12585
law 12609
subst 12587 12580 12046 12608 12610
+ 1 12582
= 12583 12612
refl 12581
law 12614
subst 12613 148 3667 3683 12615
subst 12584 12585 12575 12611 12616
* 127 25
+ 146 1413
= 12618 12619
* 267 8
+ 3690 1268
= 12621 12622
all 12623
spec 74 112 1495
spec 12624 5 12625
spec 12620 2743 12626
subst 12574 12581 12575 12617 12627
subst 12574 12575 12549 12579 12628
refl 12571
law 12630
subst 12573 12565 12549 12629 12631
+ 1 12568
= 12569 12633
= 12567 1
* 51 2743
+ 233 12636
+ 5375 11125
= 12638 1
+ 5 12636
+ 17 11125
= 12641 25
spec 56 2743 1495
refl 12640
law 12644
subst 12642 12636 2743 12643 12645
+ 1 11125
= 12638 12647
refl 12637
law 12649
subst 12648 233 5 11139 12650
subst 12639 12640 12554 12646 12651
spec 11146 2743 11152
subst 12635 12637 12554 12652 12653
refl 12566
law 12655
subst 12634 12564 12554 12654 12656
subst 12570 12571 12558 12632 12657
spec 11246 12554 11247
subst 12557 12566 12558 12658 12659
subst 12557 12558 12551 12563 12660
* 4598 12541
* 4654 12543
= 12663 11244
= 12543 1
* 4596 5
* 4598 17
= 12667 1
+ 233 69
+ 5375 421
= 12670 1
+ 5 69
+ 17 421
= 12673 25
refl 12672
law 12675
subst 12674 69 2743 11947 12676
= 12670 12071
refl 12669
law 12679
subst 12678 233 5 11139 12680
subst 12671 12672 12554 12677 12681
= 11226 11229
spec 9913 17 9914
spec 12683 5 12684
subst 12668 12669 12554 12682 12685
= 12543 1364
refl 12541
law 12688
subst 12687 168 4596 4644 12689
subst 12665 12666 12554 12686 12690
refl 12662
law 12692
subst 12664 12541 12554 12691 12693
* 1 12543
= 12544 12695
subst 12696 371 4598 10727 12547
subst 12553 12662 12555 12694 12697
subst 12553 12555 12551 12661 12698
subst 12552 12542 12551 12699 12547
+ 5 3667
* 4596 12701
+ 17 3646
* 4598 12703
= 12704 1
+ 2743 12046
+ 12701 12706
+ 2980 12144
+ 12703 12708
= 12709 1
+ 3667 12706
+ 5 12711
+ 3646 12708
+ 17 12713
= 12714 25
= 12713 1
+ 2743 12575
+ 3646 12144
+ 2980 12718
= 12719 11744
refl 12717
law 12721
subst 12720 12575 12549 12579 12722
+ 3646 11744
+ 2980 11712
= 12724 12725
+ 869 8
+ 869 1
+ 5 12728
= 12727 12729
all 12730
spec 34 3667 1495
spec 12731 2743 12732
spec 12726 12046 12733
subst 12716 12717 12550 12723 12734
refl 12712
law 12736
subst 12715 12711 12550 12735 12737
+ 12703 1
+ 17 11712
= 12739 12740
spec 9652 3667 9653
spec 12741 12706 12742
subst 12710 12712 12551 12738 12743
* 51 12701
* 17 12701
+ 12745 12746
* 51 12703
* 112 12703
+ 12748 12749
= 12750 1
+ 12701 12746
+ 12703 12749
= 12753 12739
= 12749 1
+ 69 12180
* 112 3646
+ 421 12757
= 12758 1
+ 2743 12180
+ 2980 12757
= 12761 11744
= 12757 1
* 2743 112
spec 11813 112 11814
* 421 127
= 12766 2384
refl 12190
law 12768
subst 12767 69 2743 11947 12769
= 1 12766
spec 12088 112 12089
subst 12771 12190 12180 12772 12769
subst 12763 12190 12764 12770 12773
subst 12763 12764 12046 12765 12774
refl 12760
law 12776
subst 12762 12180 12046 12775 12777
+ 1 12757
= 12758 12779
refl 12756
law 12781
subst 12780 69 2743 11947 12782
subst 12759 12760 12706 12778 12783
* 112 25
+ 421 326
= 12785 12786
spec 10566 5 10567
spec 12787 3667 12788
subst 12755 12756 12706 12784 12789
refl 12752
law 12791
subst 12754 12746 12706 12790 12792
+ 1 12749
= 12750 12794
= 12748 1
+ 233 11849
* 51 3646
+ 5375 12798
= 12799 1
+ 5 11849
+ 17 12798
= 12802 25
spec 56 3667 1495
refl 12801
law 12805
subst 12803 11849 3667 12804 12806
+ 1 12798
= 12799 12808
refl 12797
law 12810
subst 12809 233 5 11139 12811
subst 12800 12801 12701 12807 12812
spec 11146 3667 11152
subst 12796 12797 12701 12813 12814
refl 12747
law 12816
subst 12795 12745 12701 12815 12817
subst 12751 12752 12707 12793 12818
spec 12683 12701 12684
subst 12705 12747 12707 12819 12820
subst 12705 12707 12551 12744 12821
* 4596 3884
* 4598 12387
= 12824 11226
= 12387 1
* 4598 5
* 4654 17
= 12828 1
+ 233 148
+ 5375 146
= 12831 1
+ 5 148
+ 17 146
= 12834 25
refl 12833
law 12836
subst 12835 148 3667 3683 12837
+ 1 146
= 12831 12839
refl 12830
law 12841
subst 12840 233 5 11139 12842
subst 12832 12833 12701 12838 12843
spec 11246 5 11247
subst 12829 12830 12701 12844 12845
= 12387 1364
refl 3884
law 12848
subst 12847 371 4598 10727 12849
subst 12826 12827 12701 12846 12850
refl 12823
law 12852
subst 12825 3884 12701 12851 12853
* 1 12387
= 12538 12855
refl 12532
law 12857
subst 12856 168 4596 4644 12858
subst 12540 12823 12702 12854 12859
subst 12540 12702 12551 12822 12860
subst 12540 12551 12542 12700 12861
subst 12540 12542 6364 12548 12862
subst 12539 12532 6364 12863 12858
* 7932 1
= 12865 12413
= 1 12535
= 12535 1
* 584 371
* 12869 6364
* 591 633
* 12871 7932
* 1 7932
= 12872 12873
= 1623 4428
spec 66 584 1495
spec 12875 371 12876
refl 12870
law 12878
subst 12874 12869 6364 12877 12879
= 1 12872
* 12871 1
* 591 643
= 12882 12883
* 762 5
* 12885 1
* 762 59
= 12886 12887
all 12888
spec 86 584 1495
spec 12889 371 12890
spec 12884 6364 12891
subst 12881 12870 12533 12892 12879
subst 12868 12870 12354 12880 12893
refl 12533
law 12895
subst 12867 12533 12354 12894 12896
refl 12355
law 12898
subst 12866 12354 12533 12897 12899
subst 12537 6364 12532 12864 12900
* 12387 1
* 6927 12902
* 12538 1623
= 12903 12904
* 6973 59
* 640 1723
= 12906 12907
all 12908
* 5289 59
* 1016 70
= 12910 12911
all 12912
all 12913
spec 427 168 1495
spec 12914 584 12915
spec 12909 3884 12916
spec 12905 12396 12917
subst 12531 12534 12355 12901 12918
refl 12417
law 12920
subst 12530 12417 12355 12919 12921
refl 12411
law 12923
subst 12529 12355 12417 12922 12924
subst 12416 12419 12402 12527 12925
+ 12408 1
= 12409 12927
refl 12407
law 12929
subst 12928 12353 12356 1495 12930
subst 12410 12411 12402 12926 12931
+ 12389 1
* 7933 12933
+ 12408 12505
= 12934 12935
* 12377 8
+ 12378 12511
= 12937 12938
all 12939
spec 74 6365 1495
spec 12940 12397 12941
spec 12936 1 12942
subst 12405 12407 12402 12932 12943
mp 12403 12404 12944
intro 12945
mp 12395 12399 12946
intro 12947
mp 12386 1495 12948
intro 12949
gen 12950
mp 12359 12375 12951
intro 12952
dne 12953
mp 12352 1495 12954
intro 12955
gen 12956
mp 12248 12343 12957
intro 12958
dne 12959
mp 12245 1495 12960
intro 12961
gen 12962
mp 450 1495 12963
intro 12964
dne 12965
intro 12966
intro 12967
intro 12968
intro 12969
gen 12970
gen 12971
gen 12972
gen 12973
mp 473 12235 12974
intro 12975
* 3644 69
= 12977 1
* 112 83
* 112 69
* 127 12980
= 12981 1
* 112 10665
* 146 148
= 1 12984
spec 3689 70 3696
refl 423
law 12987
subst 12985 423 12983 12986 12988
= 12981 1413
= 12980 1
* 17 148
= 1 12992
= 12992 1
= 12992 70
refl 10665
law 12996
subst 12995 70 1364 11799 12997
subst 12994 12178 12042 12199 12998
subst 12993 10665 12042 12999 12997
* 17 64
= 12580 1
* 1 69
= 12589 59
refl 13003
law 13005
subst 13004 69 2743 11947 13006
* 1364 5
spec 11791 5 11792
* 70 5
= 12597 1364
refl 13010
law 13012
subst 13011 70 1364 11799 13013
= 1 12597
spec 3674 5 11804
subst 13015 13010 13001 13016 13013
subst 13002 13010 13008 13014 13017
subst 13002 13008 13003 13009 13018
subst 13002 13003 12042 13007 13019
= 12980 326
refl 83
law 13022
subst 13021 59 64 11772 13023
subst 12991 13001 12042 13020 13024
subst 12991 12042 10665 13000 13025
refl 12979
law 13027
subst 12990 83 10665 13026 13028
subst 12982 12983 423 12989 13029
spec 11061 59 11062
subst 12978 12979 423 13030 13031
gen 13032
gen 13033
gen 13034
gen 13035
mp 428 12976 13036
intro 13037
spec 410 1 1495
mp 317 13039 1495
* 168 1
* 17 11678
s 13042
= 13041 13043
imp 13044 89
all 13045
imp 13046 89
s 59
* 6 13048
= 13049 414
spec 13045 13048 1495
s 64
* 193 13052
* 1 1
* 1 13054
s 13055
= 13053 13056
subst 2262 5 193 1495 2345
* 6 5
s 13059
* 6606 13060
= 13061 1
+ 13054 13055
+ 13054 13063
+ 13054 13064
+ 1 13065
+ 1 13066
+ 1 13067
+ 51 13068
+ 51 13069
* 193 193
* 193 13071
s 13072
* 6 6
* 6 13074
s 13075
= 1 13076
= 13076 1
+ 13069 51
+ 412 413
+ 412 13080
+ 412 13081
+ 5 13082
+ 5 13083
+ 5 13084
+ 51 13085
+ 13086 51
= 13087 1
+ 13068 51
+ 51 13089
+ 13085 51
+ 51 13091
= 13092 304
= 13091 1
+ 51 13067
+ 1 13095
spec 11182 13067 11184
+ 13067 51
+ 1 13098
+ 13084 51
+ 5 13100
= 13101 8
= 13100 1
+ 51 13066
+ 1 13104
spec 11182 13066 11184
+ 13066 51
+ 1 13107
+ 13083 51
+ 5 13109
= 13110 8
= 13109 1
+ 51 13065
+ 1 13113
spec 11182 13065 11184
+ 13065 51
+ 1 13116
+ 13082 51
+ 5 13118
= 13119 8
= 13118 1
+ 51 13064
+ 13054 13122
+ 412 304
+ 412 1
+ 51 13125
= 13124 13126
+ 11678 8
+ 11678 1
+ 5 13129
= 13128 13130
all 13131
spec 34 13054 1495
spec 13132 51 13133
spec 13127 13064 13134
+ 13064 51
+ 13054 13136
+ 13081 51
+ 412 13138
= 13139 13125
= 13138 1
+ 51 13063
+ 13054 13142
spec 13127 13063 13134
+ 13063 51
+ 13054 13145
+ 13080 51
+ 412 13147
= 13148 13125
= 13147 1
+ 51 13055
+ 13054 13151
spec 13127 13055 13134
+ 13055 51
+ 13054 13154
+ 413 51
+ 412 13156
= 13157 13125
+ 413 1
+ 1 413
= 13159 13160
spec 15 13055 1495
spec 13161 51 13162
refl 13155
law 13164
subst 13158 13154 13151 13163 13165
+ 13080 1
+ 412 13159
= 13167 13168
+ 11678 5
+ 13170 1
= 13171 13128
all 13172
spec 23 13054 1495
spec 13173 13055 13174
spec 13169 51 13175
subst 13150 13155 13152 13166 13176
subst 13150 13152 13142 13153 13177
refl 13146
law 13179
subst 13149 13145 13142 13178 13180
+ 13081 1
+ 412 13167
= 13182 13183
spec 13173 13063 13174
spec 13184 51 13185
subst 13141 13146 13143 13181 13186
subst 13141 13143 13122 13144 13187
refl 13137
law 13189
subst 13140 13136 13122 13188 13190
+ 13082 1
+ 412 13182
= 13192 13193
spec 13173 13064 13174
spec 13194 51 13195
subst 13121 13137 13123 13191 13196
subst 13121 13123 13113 13135 13197
refl 13117
law 13199
subst 13120 13116 13113 13198 13200
+ 13083 1
+ 5 13192
= 13202 13203
spec 22 13065 9694
spec 13204 51 13205
subst 13112 13117 13114 13201 13206
subst 13112 13114 13104 13115 13207
refl 13108
law 13209
subst 13111 13107 13104 13208 13210
+ 13084 1
+ 5 13202
= 13212 13213
spec 22 13066 9694
spec 13214 51 13215
subst 13103 13108 13105 13211 13216
subst 13103 13105 13095 13106 13217
refl 13099
law 13219
subst 13102 13098 13095 13218 13220
+ 13085 1
+ 5 13212
= 13222 13223
spec 22 13067 9694
spec 13224 51 13225
subst 13094 13099 13096 13221 13226
subst 13094 13096 13069 13097 13227
refl 13090
law 13229
subst 13093 13089 13069 13228 13230
+ 13086 1
+ 51 13222
= 13232 13233
spec 11727 13068 11728
spec 13234 51 13235
subst 13088 13090 13070 13231 13236
s 13069
= 1 13087
+ 13069 0
s 13240
+ 13086 0
s 13242
= 13243 193
add0 13069
law 13245
refl 13241
law 13247
subst 13244 13240 13069 13246 13248
addS 13069 0
law 13250
subst 13088 13241 13238 13249 13251
refl 13079
law 13253
subst 13239 13079 13238 13252 13254
= 13076 193
= 13075 1
+ 1 13054
+ 1 13258
+ 51 13259
* 304 13260
+ 5 412
+ 5 13262
+ 51 13263
* 9909 13264
= 13265 1
+ 1 13064
+ 13260 13267
+ 5 13081
+ 13264 13269
= 13270 1
+ 13259 13267
+ 51 13272
+ 13263 13269
+ 51 13274
= 13275 304
= 13274 1
+ 13258 13267
+ 1 13278
+ 13262 13269
+ 5 13280
= 13281 8
= 13280 1
+ 13054 13267
+ 1 13284
+ 412 13269
+ 5 13286
= 13287 8
+ 412 8
+ 5 13125
= 13289 13290
spec 13132 1 13133
spec 13291 13064 13292
refl 13285
law 13294
subst 13288 13284 13066 13293 13295
+ 13262 1
= 13297 13290
spec 22 13054 9694
spec 13298 13267 13299
subst 13283 13285 13067 13296 13300
refl 13279
law 13302
subst 13282 13278 13067 13301 13303
+ 13263 1
+ 5 13297
= 13305 13306
spec 22 13258 9694
spec 13307 13267 13308
subst 13277 13279 13068 13304 13309
refl 13273
law 13311
subst 13276 13272 13068 13310 13312
+ 13264 1
+ 51 13305
= 13314 13315
spec 11727 13259 11728
spec 13316 13267 13317
subst 13271 13273 13069 13313 13318
* 51 13260
* 1 13260
+ 13320 13321
* 51 13264
* 5 13264
+ 13323 13324
= 13325 1
+ 13260 13321
+ 13264 13324
= 13328 13314
= 13324 1
* 1 13259
+ 52 13331
* 5 13263
+ 9745 13333
= 13334 1
+ 1 13331
+ 5 13333
= 13337 8
= 13333 1
* 1 13258
+ 13054 13340
* 5 13262
+ 412 13342
= 13343 13125
* 5 8
+ 412 59
= 13345 13346
spec 73 1 9798
spec 13347 13054 13348
refl 13341
law 13350
subst 13344 13340 13063 13349 13351
spec 13347 13258 13348
subst 13339 13341 13064 13352 13353
refl 13336
law 13355
subst 13338 13331 13064 13354 13356
+ 1 13333
= 13334 13358
refl 13332
law 13360
subst 13359 52 1 9806 13361
subst 13335 13336 13267 13357 13362
spec 9813 13259 9814
subst 13330 13332 13267 13363 13364
refl 13327
law 13366
subst 13329 13321 13267 13365 13367
+ 1 13324
= 13325 13369
= 13323 1
* 51 13259
+ 11846 13372
* 51 13263
+ 11846 13374
= 13375 1
+ 51 13372
+ 51 13374
= 13378 304
= 13374 1
* 51 13258
+ 55 13381
* 51 13262
+ 233 13383
= 13384 1
+ 1 13381
+ 5 13383
= 13387 8
= 13383 1
* 51 13054
+ 55 13390
* 51 412
+ 233 13392
= 13393 1
+ 1 13390
+ 5 13392
= 13396 8
spec 56 13054 1495
refl 13395
law 13399
subst 13397 13390 13054 13398 13400
+ 1 13392
= 13393 13402
refl 13391
law 13404
subst 13403 55 1 10284 13405
subst 13394 13395 13258 13401 13406
spec 11150 1 11151
spec 11149 13054 13408
subst 13389 13391 13258 13407 13409
refl 13386
law 13411
subst 13388 13381 13258 13410 13412
+ 1 13383
= 13384 13414
refl 13382
law 13416
subst 13415 55 1 10284 13417
subst 13385 13386 13259 13413 13418
spec 11149 13258 13408
subst 13380 13382 13259 13419 13420
refl 13377
law 13422
subst 13379 13372 13259 13421 13423
+ 1 13374
= 13375 13425
refl 13373
law 13427
subst 13426 11846 51 11861 13428
subst 13376 13377 13260 13424 13429
spec 11868 13259 11869
subst 13371 13373 13260 13430 13431
refl 13322
law 13433
subst 13370 13320 13260 13432 13434
subst 13326 13327 13268 13368 13435
spec 9913 1 9914
spec 9912 13260 13437
subst 13266 13322 13268 13436 13438
subst 13266 13268 13069 13319 13439
* 304 13071
* 9909 13074
= 13442 9910
= 13074 1
* 304 304
* 9909 9909
= 13446 1
+ 304 13258
spec 11726 13258 12309
* 1 304
+ 11866 13450
* 51 9909
* 5 9909
+ 13452 13453
= 13454 1
+ 304 13450
+ 9909 13453
= 13457 11725
= 13453 1
+ 52 13054
+ 9745 412
+ 1 412
= 13461 13462
refl 13460
law 13464
subst 13463 52 1 9806 13465
spec 9813 1 9814
subst 13459 13460 13258 13466 13467
refl 13456
law 13469
subst 13458 13450 13258 13468 13470
+ 1 13453
= 13454 13472
= 13452 1
+ 11846 233
= 13475 1
+ 51 55
+ 51 233
= 13478 304
refl 13477
law 13480
subst 13479 55 1 10284 13481
+ 1 233
= 13475 13483
refl 11867
law 13485
subst 13484 11846 51 11861 13486
subst 13476 13477 304 13482 13487
spec 11868 1 11869
subst 13474 11867 304 13488 13489
refl 13451
law 13491
subst 13473 11866 304 13490 13492
subst 13455 13456 13448 13471 13493
spec 9912 304 13437
subst 13447 13451 13448 13494 13495
subst 13447 13448 13260 13449 13496
* 304 193
* 9909 6
= 13499 9910
refl 13498
law 13501
subst 13500 193 304 12332 13502
* 1 6
= 13074 13504
refl 13071
law 13506
subst 13505 193 304 12332 13507
subst 13444 13498 13445 13503 13508
subst 13444 13445 13260 13497 13509
refl 13441
law 13511
subst 13443 13071 13260 13510 13512
* 1 13074
= 13075 13514
refl 13072
law 13516
subst 13515 193 304 12332 13517
subst 13257 13441 13261 13513 13518
subst 13257 13261 13069 13440 13519
refl 13073
law 13521
subst 13256 13072 13069 13520 13522
subst 13078 13238 13079 13255 13523
subst 13078 13079 13070 13237 13524
subst 13077 13073 13070 13525 13522
+ 51 304
+ 51 13258
* 13527 13528
+ 51 9909
+ 51 13262
* 13530 13531
= 13532 1
+ 1 13267
+ 51 13534
+ 13528 13535
+ 5 13269
+ 51 13537
+ 13531 13538
= 13539 1
+ 13258 13535
+ 51 13541
+ 13262 13538
+ 51 13543
= 13544 304
= 13543 1
+ 13054 13535
+ 1 13547
+ 412 13538
+ 5 13549
= 13550 8
= 13549 1
+ 13054 13534
+ 51 13553
+ 412 13537
+ 51 13555
= 13556 304
= 13555 1
spec 13291 13267 13292
subst 13558 13285 13067 13296 13559
refl 13554
law 13561
subst 13557 13553 13067 13560 13562
spec 13127 13534 13134
subst 13552 13554 13095 13563 13564
refl 13548
law 13566
subst 13551 13547 13095 13565 13567
spec 13298 13535 13299
subst 13546 13548 13096 13568 13569
subst 13546 13096 13069 13097 13570
refl 13542
law 13572
subst 13545 13541 13069 13571 13573
+ 13531 1
+ 51 13297
= 13575 13576
spec 11727 13258 11728
spec 13577 13535 13578
subst 13540 13542 13070 13574 13579
* 51 13528
* 304 13528
+ 13581 13582
* 51 13531
* 9909 13531
+ 13584 13585
= 13586 1
+ 13528 13582
+ 13531 13585
= 13589 13575
= 13585 1
+ 1 13063
+ 13528 13592
+ 5 13080
+ 13531 13594
= 13595 1
+ 13258 13592
+ 51 13597
+ 13262 13594
+ 51 13599
= 13600 304
= 13599 1
+ 13054 13592
+ 1 13603
+ 412 13594
+ 5 13605
= 13606 8
spec 13291 13063 13292
refl 13604
law 13609
subst 13607 13603 13267 13608 13610
spec 13298 13592 13299
subst 13602 13604 13534 13611 13612
refl 13598
law 13614
subst 13601 13597 13534 13613 13615
spec 13577 13592 13578
subst 13596 13598 13535 13616 13617
* 1 13528
+ 13581 13619
* 5 13531
+ 13584 13621
= 13622 1
+ 13528 13619
+ 13531 13621
= 13625 13575
= 13621 1
+ 52 13340
+ 9745 13342
= 13629 1
+ 1 13340
+ 5 13342
= 13632 8
refl 13631
law 13634
subst 13633 13340 13063 13349 13635
+ 1 13342
= 13629 13637
refl 13628
law 13639
subst 13638 52 1 9806 13640
subst 13630 13631 13592 13636 13641
spec 9813 13258 9814
subst 13627 13628 13592 13642 13643
refl 13624
law 13645
subst 13626 13619 13592 13644 13646
+ 1 13621
= 13622 13648
= 13584 1
+ 11846 13381
+ 11846 13383
= 13652 1
+ 51 13381
+ 51 13383
= 13655 304
refl 13654
law 13657
subst 13656 13381 13258 13410 13658
= 13652 13414
refl 13651
law 13661
subst 13660 11846 51 11861 13662
subst 13653 13654 13528 13659 13663
spec 11868 13258 11869
subst 13650 13651 13528 13664 13665
refl 13620
law 13667
subst 13649 13581 13528 13666 13668
subst 13623 13624 13593 13647 13669
spec 9912 13528 13437
subst 13591 13620 13593 13670 13671
subst 13591 13593 13535 13618 13672
refl 13588
law 13674
subst 13590 13582 13535 13673 13675
+ 1 13585
= 13586 13677
refl 13583
law 13679
subst 13678 13581 13528 13666 13680
subst 13587 13588 13536 13676 13681
* 13530 1
+ 55 9910
= 13683 13684
spec 9913 304 9914
spec 13685 13528 13686
subst 13533 13583 13536 13682 13687
subst 13533 13536 13070 13580 13688
* 193 1
s 13690
* 13527 13691
* 13530 13060
= 13693 13683
= 13060 1
+ 13258 51
+ 13262 51
= 13697 1
+ 51 13054
+ 1 13699
spec 11182 13054 11184
+ 13054 51
+ 1 13702
+ 412 51
+ 5 13704
= 13705 8
= 13125 13462
spec 15 13054 1495
spec 13707 51 13708
refl 13703
law 13710
subst 13706 13702 13699 13709 13711
spec 13298 51 13299
subst 13698 13703 13700 13712 13713
subst 13698 13700 13528 13701 13714
s 13258
= 1 13697
+ 13258 0
s 13718
+ 13262 0
s 13720
= 13721 193
add0 13258
law 13723
refl 13719
law 13725
subst 13722 13718 13258 13724 13726
addS 13258 0
law 13728
subst 13698 13719 13716 13727 13729
refl 13696
law 13731
subst 13717 13696 13716 13730 13732
= 13060 193
= 13059 1
* 304 1
* 9909 5
= 13737 1
+ 55 13054
+ 233 412
= 13740 13462
refl 13739
law 13742
subst 13741 55 1 10284 13743
spec 9912 1 13437
subst 13738 13739 13258 13744 13745
= 13059 64
refl 13690
law 13748
subst 13747 193 304 12332 13749
subst 13735 13736 13258 13746 13750
refl 13691
law 13752
subst 13734 13690 13258 13751 13753
subst 13695 13716 13696 13733 13754
subst 13695 13696 13528 13715 13755
refl 13692
law 13757
subst 13694 13691 13528 13756 13758
* 1 13060
= 13061 13760
s 193
= 6606 1
+ 304 51
+ 9909 51
= 13765 1
+ 51 12313
+ 51 12284
= 13768 304
refl 13767
law 13770
subst 13769 12313 304 12315 13771
spec 11726 51 12309
subst 13766 13767 13527 13772 13773
s 304
= 1 13765
+ 304 0
s 13777
+ 9909 0
s 13779
= 13780 193
add0 304
law 13782
refl 13778
law 13784
subst 13781 13777 304 13783 13785
addS 304 0
law 13787
subst 13766 13778 13775 13786 13788
refl 13764
law 13790
subst 13776 13764 13775 13789 13791
= 6606 193
refl 13762
law 13794
subst 13793 193 304 12332 13795
subst 13763 13775 13764 13792 13796
subst 13763 13764 13527 13774 13797
* 13762 13691
refl 13799
law 13800
subst 13761 13762 13527 13798 13801
subst 13062 13692 13529 13759 13802
subst 13062 13529 13070 13689 13803
subst 13062 13070 13073 13526 13804
subst 13057 193 5 13058 13805
mp 13050 13051 13806
intro 13807
mp 13047 1495 13808
intro 13809
gen 13810
mp 196 13040 13811
intro 13812
dne 13813
intro 13814
gen 13815
mp 420 13038 13816
intro 13817
spec 198 1 1495
= 0 1
imp 13820 89
imp 317 13821
spec 189 0 1495
spec 13822 1 13823
mp 317 13824 1495
subst 4297 1 0 1495 4317
mp 13820 13825 13826
intro 13827
mp 192 13819 13828
intro 13829
gen 13830
mp 411 13818 13831
intro 13832
imp 398 89
all 13834
= 8326 17
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
imp 688 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
* 193 5
spec 388 13846 1495
spec 13845 17 13847
imp 696 89
all 13849
imp 13850 89
spec 13849 1 1495
imp 8333 696
* 453 1
+ 13854 5
= 13855 584
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 6089 13860
imp 13861 89
imp 13862 6098
all 13863
= 391 591
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
imp 257 13869
imp 13870 89
= 591 259
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 257 13876
imp 13877 89
imp 13871 13878
all 13879
all 13880
spec 402 112 1495
spec 13881 17 13882
spec 13864 5 13883
spec 13853 1 13884
mp 398 13885 1495
mp 266 13852 13886
intro 13887
mp 13851 1495 13888
intro 13889
gen 13890
mp 13835 13848 13891
intro 13892
dne 13893
gen 13894
gen 13895
gen 13896
mp 409 13833 13897
intro 13898
mp 397 1495 8472
intro 13900
dne 13901
mp 257 1495 13902
mp 395 1495 1495
intro 13904
intro 13905
mp 397 1495 13906
intro 13907
dne 13908
spec 536 1 1495
= 1 8485
subst 13911 391 127 1495 8496
subst 3006 391 259 8497 13912
mp 260 13910 13913
intro 13914
mp 538 1495 13915
intro 13916
gen 13917
mp 394 13909 13918
intro 13919
dne 13920
mp 263 13903 13921
intro 13922
intro 13923
gen 13924
gen 13925
gen 13926
gen 13927
mp 403 13899 13928
intro 13929
= 377 168
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 375 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 387 13940
all 13941
= 7 168
imp 13943 89
all 13944
imp 13945 89
+ 13041 5
= 13947 0
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13946 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
ind 387
+ 58 0
= 13959 0
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 308 13964
imp 13965 89
spec 13955 0 1495
mp 308 1495 12250
* 193 0
+ 13969 0
= 13970 0
spec 13961 0 1495
* 6 0
+ 13973 0
= 13974 1
mul0 193
law 13976
add0 13969
law 13978
subst 13975 13969 0 13977 13979
mp 13971 13972 13980
intro 13981
mp 13963 13968 13982
intro 13983
mp 13966 13967 13984
intro 13985
mp 13957 13958 13986
+ 643 5
= 13988 371
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 11350 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
mp 381 1495 1495
intro 13999
intro 14000
mp 383 1495 14001
intro 14002
dne 14003
+ 8534 5
= 14005 633
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 11437 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
= 6 371
imp 14016 89
= 6303 633
imp 14018 89
all 14019
imp 14020 89
+ 643 168
= 14022 371
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 14021 14027
imp 14028 89
spec 14013 6 1495
imp 12283 89
= 6308 5
imp 14032 89
all 14033
imp 14034 89
imp 14031 14035
imp 5486 14036
spec 210 6 1495
spec 14037 371 14038
mp 7655 14039 1495
mp 14017 14040 1495
mp 14021 1495 14041
+ 376 6
= 14043 168
spec 14024 1 1495
+ 640 168
= 14046 1
s 377
s 8518
= 14049 193
refl 14048
law 14051
subst 14050 377 17 1495 14052
addS 376 5
law 14054
subst 14047 14048 168 14053 14055
mp 14044 14045 14056
intro 14057
mp 14026 14042 14058
intro 14059
mp 14029 14030 14060
intro 14061
mp 14015 1495 14062
intro 14063
+ 643 0
= 14065 371
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 9268 14070
imp 14071 89
spec 14013 0 1495
spec 308 112 1495
mp 9268 1495 14074
* 371 193
+ 14076 0
= 14077 168
spec 14067 193 1495
+ 8961 0
= 14080 1
+ 376 371
= 8802 1
+ 64 1
+ 64 168
= 14084 14085
= 1 633
= 1 168
refl 6
law 14089
subst 14088 6 371 1495 14090
refl 371
law 14092
subst 14087 371 6 14091 14093
+ 58 6
refl 14095
law 14096
subst 14086 6 371 14094 14097
subst 14083 14043 168 14056 14098
mulS 371 1
law 14100
add0 14076
law 14102
subst 14081 14076 14082 14101 14103
subst 14081 14082 168 14099 14104
mp 14078 14079 14105
intro 14106
mp 14069 14075 14107
intro 14108
mp 14072 14073 14109
intro 14110
mp 14015 1495 14111
intro 14112
mp 14017 14064 14113
intro 14114
dne 14115
mp 14015 1495 14116
intro 14117
gen 14118
mp 380 14004 14119
intro 14120
dne 14121
intro 14122
mp 383 1495 8692
intro 14124
dne 14125
mp 375 14123 14126
mp 13998 1495 14127
intro 14128
gen 14129
mp 386 1495 14130
intro 14131
dne 14132
intro 14133
gen 14134
mp 13942 13987 14135
gen 14136
mp 389 13930 14137
intro 14138
= 8 371
imp 14140 89
all 14141
imp 14142 89
imp 14143 356
imp 317 14144
all 14145
imp 14146 360
imp 14147 89
imp 14148 89
imp 317 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
imp 368 14154
all 14155
imp 216 89
all 14157
imp 14158 89
imp 14159 356
imp 317 14160
all 14161
imp 14162 200
imp 14163 89
imp 14164 89
imp 317 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
ind 368
= 59 168
imp 14172 89
all 14173
imp 14174 89
imp 14159 14175
imp 317 14176
all 14177
imp 102 89
imp 14178 14179
imp 14180 89
imp 14181 89
imp 308 14182
imp 14183 89
spec 14168 193 1495
= 304 0
imp 14186 89
all 14187
imp 14188 89
spec 181 0 1495
imp 108 317
imp 313 14191
all 14192
spec 125 51 1495
spec 14193 1 14194
spec 14192 0 14195
mp 317 14196 1495
mp 14159 14197 1495
mp 14189 14190 14198
intro 14199
dne 14200
intro 14201
intro 14202
gen 14203
mp 14178 1495 14204
mp 102 14205 8308
intro 14206
mp 14181 13968 14207
intro 14208
mp 14184 14185 14209
intro 14210
mp 14170 14171 14211
= 8 633
imp 14213 89
all 14214
imp 14215 89
imp 14216 356
imp 317 14217
all 14218
imp 707 89
imp 14219 14220
imp 14221 89
imp 14222 89
imp 317 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
* 5 168
= 304 14229
imp 14230 89
all 14231
imp 14232 89
* 17 371
= 59 14234
imp 14235 89
all 14236
imp 14237 89
imp 14143 14238
imp 317 14239
all 14240
= 113 14229
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 14241 14246
imp 14247 89
imp 14248 89
imp 14233 14249
imp 14250 89
spec 14226 13504 1495
= 304 168
imp 14253 89
all 14254
imp 14255 89
spec 324 1 1495
spec 323 6 14257
mp 317 14258 1495
spec 308 5 1495
mp 14256 14259 14260
mp 14233 1495 14261
imp 14088 89
= 70 112
imp 14264 89
all 14265
imp 14266 89
= 70 148
imp 14268 89
all 14269
imp 14270 89
imp 14267 14271
spec 337 1 1495
spec 336 5 14273
spec 14272 168 14274
imp 436 488
imp 317 14276
spec 14277 1 1495
mp 317 14278 1495
spec 339 17 11560
spec 209 168 9058
mp 14143 14281 1495
mp 14263 14282 1495
mp 375 14280 14283
mp 352 14279 14284
mp 356 14275 14285
mp 14238 1495 14286
intro 14287
= 64 14229
spec 14236 5 1495
= 1364 14234
subst 4297 1 168 1495 4317
* 1 371
= 376 14293
spec 66 168 1495
spec 14294 5 14295
subst 14291 168 1 14292 14296
mp 14289 14290 14297
intro 14298
mp 14238 1495 14299
intro 14300
mp 14263 14288 14301
intro 14302
dne 14303
intro 14304
intro 14305
gen 14306
mp 14241 1495 14307
= 8 14229
imp 14309 89
all 14310
imp 14311 89
spec 7444 1 7445
spec 9213 13504 14313
mp 121 14314 1495
spec 347 1 1495
spec 346 6 14316
mp 14256 14317 14260
mp 14312 14315 14318
mp 14245 14308 14319
intro 14320
mp 14248 14262 14321
intro 14322
mp 14251 14252 14323
intro 14324
intro 14325
mp 121 1495 1495
intro 14327
intro 14328
mp 361 1495 14329
intro 14330
dne 14331
mp 121 14326 14332
intro 14333
mp 359 1495 1495
intro 14335
intro 14336
mp 361 1495 14337
intro 14338
dne 14339
mp 359 14334 14340
intro 14341
mp 362 1495 1495
intro 14343
intro 14344
mp 364 1495 14345
intro 14346
dne 14347
mp 362 14342 14348
intro 14349
mp 364 1495 7612
intro 14351
dne 14352
mp 317 14350 14353
intro 14354
mp 365 14355 1495
mp 14228 1495 14356
intro 14357
gen 14358
mp 367 1495 14359
intro 14360
dne 14361
intro 14362
gen 14363
mp 14156 14212 14364
gen 14365
mp 370 14139 14366
intro 14367
+ 9748 1
= 14369 69
imp 14370 89
all 14371
imp 14372 89
= 25 9748
imp 14374 89
all 14375
imp 14376 89
= 113 10553
imp 14378 89
all 14379
imp 14380 89
+ 10553 1
= 14382 5
imp 14383 89
all 14384
imp 14385 89
imp 14386 121
imp 14381 14387
spec 9214 9745 9215
spec 14388 59 14389
= 5 9745
spec 9065 9745 9066
= 1 9748
refl 9745
law 14394
subst 14393 9745 5 4319 14395
mp 14391 14392 14396
mp 14377 14390 14397
= 14382 148
imp 14399 89
all 14400
imp 14401 89
imp 317 14402
imp 11372 14403
= 147 2995
imp 14405 89
all 14406
imp 14407 89
imp 108 14408
imp 9260 14409
all 14410
+ 3702 1
= 14412 148
imp 14413 89
all 14414
imp 14415 89
imp 108 14416
imp 1673 14417
all 14418
all 14419
spec 157 5 1495
spec 14420 5 14421
spec 14411 51 14422
spec 14404 1 14423
mp 7647 14424 7649
mp 317 14425 1495
mp 14373 14398 14426
intro 14427
gen 14428
gen 14429
mp 348 14368 14430
intro 14431
+ 4624 1
= 14433 12284
imp 14434 89
all 14435
imp 14436 89
= 4679 18
imp 14438 89
all 14439
imp 14440 89
imp 14441 1314
all 14442
spec 166 5 1495
spec 14443 1 14444
spec 164 51 14445
= 169 12284
imp 14447 89
all 14448
imp 14449 89
= 14433 168
imp 14451 89
all 14452
imp 14453 89
+ 4629 1
= 14455 371
imp 14456 89
all 14457
imp 14458 89
= 14455 5
imp 14460 89
all 14461
imp 14462 89
imp 5486 14463
imp 14459 14464
+ 4666 1
= 14466 17
imp 14467 89
all 14468
imp 14469 89
= 14466 5
imp 14471 89
all 14472
imp 14473 89
imp 108 14474
imp 14470 14475
all 14476
spec 125 12284 1495
spec 14477 6 14478
spec 14465 12313 14479
= 12284 6
imp 12287 14463
spec 110 12284 1495
spec 14482 6 14483
subst 14088 6 9909 12302 14090
subst 12287 9909 6 14485 12285
mp 14481 14484 14486
mp 14454 14480 14487
= 7 12284
imp 14489 89
all 14490
imp 14491 89
= 737 168
imp 14493 89
all 14494
imp 14495 89
imp 186 5486
imp 14496 14497
spec 5499 193 5500
spec 14498 12313 14499
mp 173 14500 1495
= 193 12313
imp 12312 186
spec 110 193 1495
spec 14503 12313 14504
subst 12316 12313 304 12315 12330
subst 12312 304 12313 14506 12332
mp 14502 14505 14507
mp 14492 14501 14508
mp 14450 14488 14509
mp 14437 14446 14510
intro 14511
gen 14512
gen 14513
mp 341 14432 14514
intro 14515
= 1413 421
imp 14517 89
all 14518
imp 14519 89
* 112 64
= 14521 69
spec 14518 64 1495
* 127 2743
= 14524 1
* 326 5
* 2995 17
= 14527 1364
refl 14526
law 14529
subst 14528 326 17 1495 14530
= 1 14527
spec 4546 5 4547
subst 14532 14526 14521 14533 14530
subst 14525 14526 69 14531 14534
mp 14522 14523 14535
intro 14536
mp 14520 1495 14537
intro 14538
gen 14539
mp 329 1495 14540
intro 14541
dne 14542
intro 14543
gen 14544
gen 14545
gen 14546
mp 338 14516 14547
intro 14548
+ 11846 1
= 14550 69
imp 14551 89
all 14552
imp 14553 89
= 304 11846
imp 14555 89
all 14556
imp 14557 89
= 14550 5
imp 14559 89
all 14560
imp 14561 89
imp 14562 317
imp 14558 14563
spec 14193 11846 14194
spec 14564 59 14565
= 51 11846
= 51 1
imp 14568 317
spec 110 51 1495
spec 14569 11846 14570
= 1 11846
refl 11846
law 14573
subst 14572 11846 51 11861 14574
mp 14567 14571 14575
mp 14558 14566 14576
= 14550 148
imp 14578 89
all 14579
imp 14580 89
imp 317 14581
imp 565 14582
= 9279 2995
imp 14584 89
all 14585
imp 14586 89
imp 108 14587
imp 432 14588
all 14589
spec 9294 5 9295
spec 14590 51 14591
spec 14583 1 14592
mp 313 14593 1495
mp 317 14594 1495
mp 14554 14577 14595
intro 14596
intro 14597
gen 14598
gen 14599
mp 325 14549 14600
intro 14601
imp 97 308
spec 175 0 1495
spec 14603 1 14604
mp 97 14605 11332
gen 14606
mp 309 14602 14607
intro 14608
= 51 240
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 238 14614
imp 14615 89
= 51 259
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 257 14621
imp 14622 89
s 3662
+ 14624 1
= 14625 273
imp 14626 89
all 14627
imp 14628 89
+ 278 3662
= 51 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 14629 14635
imp 14636 89
imp 14623 14637
imp 251 14638
all 14639
all 14640
imp 14616 89
imp 14641 14642
imp 14643 89
imp 14644 89
imp 14616 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
spec 300 51 1495
s 11846
= 232 14652
imp 14653 89
all 14654
imp 14655 89
* 1 14652
+ 14657 51
= 51 14658
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 14656 14663
imp 14664 89
* 168 51
s 14666
= 7 14667
imp 14668 89
all 14669
imp 14670 89
* 1 14667
+ 14672 5
= 51 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 14671 14678
imp 14679 89
s 3667
+ 14681 1
* 271 51
s 14683
= 14682 14684
imp 14685 89
all 14686
imp 14687 89
* 1 14684
+ 14689 3667
= 51 14690
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 14688 14695
imp 14696 89
imp 14680 14697
imp 251 14698
all 14699
all 14700
imp 14665 89
imp 14701 14702
imp 14703 89
imp 14704 89
imp 14665 14705
imp 14706 89
spec 14648 51 1495
+ 231 0
= 14709 14652
spec 14654 0 1495
= 14709 1
+ 51 51
= 1 14652
= 14652 1
= 1 14713
= 14713 1
+ 51 0
s 14718
= 14719 193
add0 51
law 14721
refl 14719
law 14723
subst 14720 14718 51 14722 14724
addS 51 0
law 14726
subst 14717 14719 231 14725 14727
refl 14713
law 14729
subst 14716 14713 231 14728 14730
= 14652 193
refl 14652
law 14733
subst 14732 11846 51 11861 14734
subst 14715 231 14713 14731 14735
subst 14714 14652 14713 14736 14734
+ 14713 0
add0 14713
law 14739
= 14709 12318
refl 14709
law 14742
subst 14741 231 14713 14731 14743
subst 14712 14738 14713 14740 14744
subst 14712 14713 14652 14737 14745
mp 14710 14711 14746
intro 14747
mp 14656 1495 14748
* 0 14652
+ 14750 51
= 51 14751
spec 14660 0 1495
= 1 14751
= 14751 1
+ 0 51
spec 3 51 1495
= 14751 12313
= 14750 1
* 0 14713
spec 49 14713 1495
= 14750 48
refl 14750
law 14763
subst 14762 14652 14713 14736 14764
subst 14759 14760 0 14761 14765
refl 14751
law 14767
subst 14758 14750 0 14766 14768
subst 14755 14756 51 14757 14769
subst 14754 14751 51 14770 14768
mp 14752 14753 14771
intro 14772
mp 14662 14749 14773
intro 14774
mp 14665 1495 14775
mp 14701 1495 7711
mp 14665 14777 14775
intro 14778
mp 14704 14776 14779
intro 14780
mp 14707 14708 14781
intro 14782
mp 14650 14651 14783
intro 14784
gen 14785
mp 303 14609 14786
intro 14787
imp 117 89
= 221 220
= 220 3629
= 17 112
imp 14791 14792
imp 12255 14793
= 3629 221
imp 14795 1494
imp 1314 14796
all 14797
spec 226 5 1495
spec 14798 17 14799
spec 14794 1 14800
imp 14220 436
spec 206 17 1495
spec 14802 5 14803
mp 14789 14804 1495
mp 447 14801 14805
* 112 6
= 1 14807
refl 220
law 14809
subst 14808 220 221 1495 14810
mp 14790 14806 14811
subst 2262 5 17 14812 2345
mp 37 1495 14813
intro 14814
= 3629 220
imp 14816 5164
imp 132 14817
* 127 193
= 14819 221
= 127 5
imp 14820 14821
imp 2218 14822
all 14823
spec 226 17 1495
spec 14824 5 14825
spec 14818 1 14826
mp 117 14827 1495
mp 222 14828 1495
mp 37 1495 14829
intro 14830
mp 14789 14815 14831
intro 14832
dne 14833
intro 14834
gen 14835
gen 14836
gen 14837
mp 230 14788 14838
intro 14839
= 13504 0
= 127 128
= 1 9923
refl 4352
law 14844
subst 14843 4352 112 10717 14845
subst 14842 0 1 13826 14846
subst 1510 113 17 1495 14847
intro 14848
= 14084 0
= 10390 0
imp 14851 191
spec 218 64 1495
spec 14852 1 14853
+ 2743 5
= 14855 1
= 1 14229
mulS 1 5
law 14858
refl 13504
law 14860
subst 14857 13504 14084 14859 14861
subst 14856 13504 0 1495 14862
mp 14850 14854 14863
mp 191 14849 14864
intro 14865
+ 14807 13504
+ 14807 0
= 14867 14868
+ 1 14229
= 14870 12318
= 14229 0
imp 14871 14872
+ 1 14234
= 14874 13
= 14234 5
imp 14875 14876
all 14877
spec 46 13504 1495
spec 14878 0 14879
spec 14873 14807 14880
* 127 168
+ 14882 14229
= 14883 1
* 113 6
* 4678 168
= 14886 1
* 17 6
* 112 168
= 14889 1
+ 14882 0
= 1 14891
add0 14807
law 14893
refl 14868
law 14895
subst 14892 14868 14807 14894 14896
= 1 14882
refl 14807
law 14899
subst 14898 14807 14888 1495 14900
subst 14890 14807 14868 14897 14901
* 1 168
= 14886 14903
refl 14885
law 14905
subst 14904 113 17 1495 14906
subst 14887 14888 14868 14902 14907
+ 3667 112
+ 64 14909
+ 1 14910
= 1 14886
* 4625 9909
+ 5 127
* 14914 4596
= 14915 1
+ 1 64
+ 14917 14909
+ 12554 1
+ 5 10390
= 14919 14920
spec 22 64 9694
spec 14921 14909 14922
* 1 9909
* 112 9909
+ 14924 14925
* 5 4596
* 127 4596
+ 14927 14928
= 14929 1
+ 14917 14925
+ 12554 14928
= 14932 14919
= 14928 1
+ 112 3667
spec 10139 3667 10140
+ 10553 148
* 127 51
+ 14938 146
= 14939 1
+ 112 148
+ 127 146
= 14942 128
refl 14941
law 14944
subst 14943 148 3667 3683 14945
= 14939 12839
spec 53 112 1495
refl 14937
law 14949
subst 14947 10553 112 14948 14950
subst 14940 14941 14935 14946 14951
* 127 304
+ 14938 1413
= 14953 14954
spec 12624 51 12625
spec 14955 5 14956
subst 14934 14937 14935 14952 14957
subst 14934 14935 14909 14936 14958
refl 14931
law 14960
subst 14933 14925 14909 14959 14961
+ 1 14928
= 14929 14963
= 14927 1
+ 52 64
+ 9745 2743
+ 1 2743
= 14967 14968
refl 14966
law 14970
subst 14969 52 1 9806 14971
spec 9813 5 9814
subst 14965 14966 14917 14972 14973
refl 14926
law 14975
subst 14964 14924 14917 14974 14976
subst 14930 14931 14918 14962 14977
* 14914 1
+ 59 1413
= 14979 14980
spec 79 112 9824
spec 14981 9909 14982
subst 14916 14926 14918 14978 14983
subst 14916 14918 14911 14923 14984
* 4625 6
* 14914 168
= 14987 14979
refl 14986
law 14989
subst 14988 6 9909 12302 14990
spec 10139 1 10140
subst 14904 113 4625 14992 14906
subst 14887 14986 14913 14991 14993
subst 14887 14913 14911 14985 14994
subst 14912 14885 14911 14995 14906
+ 14909 14917
+ 3646 127
+ 14998 12554
= 14999 1
+ 64 112
+ 1 15001
+ 3667 15002
+ 2743 127
+ 5 15004
+ 3646 15005
= 15006 1
+ 3667 15001
+ 1 15008
+ 3646 15004
+ 5 15010
= 15011 8
+ 3646 10390
+ 2743 11712
= 15013 15014
spec 12731 64 12732
spec 15015 112 15016
refl 15009
law 15018
subst 15012 15008 14910 15017 15019
spec 12731 1 12732
spec 11714 15001 15021
subst 15007 15009 14911 15020 15022
+ 112 14917
+ 3667 15024
+ 127 12554
+ 3646 15026
= 15027 11712
= 15026 1
+ 112 64
+ 1 15030
+ 127 2743
+ 5 15032
= 15033 8
spec 10139 64 10140
refl 15031
law 15036
subst 15034 15030 15001 15035 15037
spec 4661 64 10159
subst 15029 15031 15002 15038 15039
refl 15025
law 15041
subst 15028 15024 15002 15040 15042
+ 14998 1
+ 3646 128
= 15044 15045
+ 869 5
+ 15047 1
= 15048 12727
all 15049
spec 23 3667 1495
spec 15050 112 15051
spec 15046 14917 15052
subst 15000 15025 15003 15043 15053
subst 15000 15003 14911 15023 15054
+ 14909 13504
+ 14998 14229
= 15057 15044
= 14229 1
= 14229 59
subst 15060 6 9909 12302 14861
subst 15059 14924 14917 14974 15061
refl 15056
law 15063
subst 15058 13504 14917 15062 15064
= 14883 14870
= 14882 1
= 14882 1413
subst 15068 6 9909 12302 14900
subst 15067 14925 14909 14959 15069
refl 14867
law 15071
subst 15066 14807 14909 15070 15072
subst 14884 15056 14997 15065 15073
subst 14884 14997 14911 15055 15074
subst 14884 14911 14885 14996 15075
subst 14884 14885 14868 14908 15076
mp 14869 14881 15077
mp 14841 14866 15078
mp 5164 1495 15079
intro 15080
gen 15081
mp 116 1495 15082
intro 15083
dne 15084
intro 15085
intro 15086
gen 15087
gen 15088
gen 15089
mp 227 14840 15090
intro 15091
+ 5 193
= 15093 0
= 193 0
imp 15094 15095
imp 217 15096
all 15097
= 12318 0
imp 15099 1453
ind 217
intro 2511
mp 15100 15101 15102
= 9 0
nz 8
law 15105
s 18
= 15107 1
+ 17 6
= 1 15109
addS 5 1
law 15111
refl 15093
law 15113
subst 15110 15093 9 15112 15114
subst 15108 15093 0 1495 15115
mp 15104 15106 15116
intro 15117
dne 15118
intro 15119
intro 15120
gen 15121
mp 15098 15103 15122
gen 15123
mp 219 15092 15124
intro 15125
spec 5499 1 5500
spec 11326 5 15127
spec 6587 1 6588
mp 108 15129 1495
mp 187 15130 1495
mp 186 15128 15131
mp 204 15132 1495
mp 7692 7693 15133
intro 15134
dne 15135
intro 15136
intro 15137
gen 15138
gen 15139
mp 215 15126 15140
intro 15141
mp 192 13819 1495
= 634 112
imp 15144 89
all 15145
imp 15146 89
spec 15145 1 1495
+ 633 5
= 15149 1
= 1 133
refl 135
law 15152
subst 15151 135 17 1495 15153
subst 5167 17 135 15154 5175
= 15149 128
+ 51 4625
+ 112 193
+ 127 6
= 1 15159
= 15159 1
+ 127 9909
= 15162 1
+ 51 4678
= 15164 304
refl 4657
law 15166
subst 15165 113 4625 14992 15167
+ 127 304
+ 51 128
= 15169 15170
spec 10151 51 10152
spec 15171 1 15172
subst 15163 4657 15157 15168 15173
= 15159 128
refl 15158
law 15176
subst 15175 193 304 12332 15177
subst 15161 4656 15157 15174 15178
subst 15160 15158 15157 15179 15177
+ 4598 1
+ 4654 5
= 15182 1
+ 4654 1
= 15184 15170
spec 11727 112 11728
spec 15185 1 15186
subst 15183 4657 15157 15168 15187
= 15149 13
refl 737
law 15190
subst 15189 371 4598 10727 15191
subst 15150 15181 15157 15188 15192
subst 15150 15157 15158 15180 15193
subst 15156 193 5 13058 15194
subst 15150 135 17 15155 15195
mp 11321 15148 15196
intro 15197
mp 15147 1495 15198
intro 15199
gen 15200
mp 196 15143 15201
intro 15202
dne 15203
mp 11324 1495 15204
intro 15205
= 112 113
subst 15207 0 1 13826 4358
subst 5782 25 5 1495 15208
mp 37 1495 15209
intro 15210
dne 15211
mp 11324 1495 15212
intro 15213
mp 192 15206 15214
intro 15215
dne 15216
mp 11324 1495 15217
intro 15218
gen 15219
mp 107 1495 15220
intro 15221
dne 15222
intro 15223
intro 15224
gen 15225
gen 15226
mp 211 15142 15227
intro 15228
imp 186 89
= 8 168
imp 15231 89
all 15232
imp 15233 89
imp 15230 15234
all 15235
imp 206 15236
all 15237
imp 97 89
imp 15239 14159
all 15240
ind 206
mp 97 1495 11332
intro 15243
dne 15244
intro 15245
gen 15246
mp 15241 15242 15247
= 25 371
imp 15249 89
all 15250
imp 15251 89
spec 175 1 1495
spec 174 17 15253
spec 14802 1 1495
= 634 6
imp 15256 89
all 15257
imp 15258 89
imp 707 15259
spec 175 17 1495
spec 15260 1 15261
mp 121 15262 1495
subst 5496 193 5 13058 15263
mp 11324 1495 15264
intro 15265
mp 360 15255 15266
mp 352 15254 15267
subst 14216 193 5 13058 15268
mp 15252 1495 15269
intro 15270
gen 15271
mp 196 15143 15272
intro 15273
dne 15274
mp 15234 1495 15275
intro 15276
spec 97 6 1495
subst 14143 0 1 13826 15278
mp 15234 1495 15279
intro 15280
mp 192 15277 15281
intro 15282
dne 15283
intro 15284
gen 15285
intro 15286
gen 15287
mp 15238 15248 15288
mp 207 15229 15289
intro 15290
imp 15095 89
= 6 193
imp 15293 89
all 15294
imp 15295 89
imp 15292 15296
imp 198 15297
all 15298
= 0 193
imp 15300 89
all 15301
imp 15302 89
imp 1466 15303
ind 198
dne 2513
intro 15306
mp 15304 15305 15307
= 193 193
spec 15294 1 1495
refl 193
law 15311
mp 15309 15310 15312
intro 15313
intro 15314
intro 15315
gen 15316
mp 15299 15308 15317
mp 199 15291 15318
intro 15319
mp 186 15128 1495
spec 110 1 1495
spec 109 5 15322
subst 2262 5 1 1495 2345
mp 4297 15323 15324
mp 204 15321 15325
mp 7692 7693 15326
intro 15327
intro 15328
gen 15329
gen 15330
mp 190 15320 15331
intro 15332
nz 1
law 15334
= 15093 12288
+ 1 6
= 15337 12318
= 6 0
imp 15338 15339
+ 1 168
= 15341 13
= 168 5
imp 15342 15343
all 15344
spec 46 193 1495
spec 15345 0 15346
spec 15340 5 15347
= 15109 1
= 1 4351
refl 12288
law 15351
subst 15350 12288 5 12292 15352
subst 12268 5 12288 15353 1495
+ 17 9909
= 15355 1
+ 17 304
= 15357 12277
spec 9993 51 9994
spec 15358 1 15359
subst 15356 11181 12265 12275 15360
= 15109 25
subst 15362 193 304 12332 15114
subst 15349 11180 12265 15361 15363
subst 15349 12265 7 12307 15364
subst 15349 7 12288 15354 15365
mp 15336 15348 15366
mp 15095 15335 15367
mp 89 1495 15368
intro 15369
gen 15370
mp 179 1495 15371
intro 15372
dne 15373
intro 15374
gen 15375
mp 182 15333 15376
intro 15377
spec 14494 1 1495
+ 371 5
= 15380 193
= 1 135
refl 25
law 15383
subst 15382 25 5 1495 15384
subst 2262 5 25 15385 2345
= 15380 1
+ 51 42
s 25
s 135
= 1 15390
= 15390 1
+ 42 51
+ 5 112
+ 15394 51
= 15395 1
+ 1 4596
spec 11182 17 11184
+ 1 4624
+ 5 4629
= 15400 8
refl 15399
law 15402
subst 15401 4624 4596 4628 15403
+ 15394 1
= 15405 9991
spec 22 17 9694
spec 15406 51 15407
subst 15396 15399 15397 15404 15408
subst 15396 15397 15388 15398 15409
s 42
= 1 15395
+ 42 0
s 15413
+ 15394 0
s 15415
= 15416 193
add0 42
law 15418
refl 15414
law 15420
subst 15417 15413 42 15419 15421
addS 42 0
law 15423
subst 15396 15414 15411 15422 15424
refl 15393
law 15426
subst 15412 15393 15411 15425 15427
= 15390 193
spec 4626 1 4627
refl 15389
law 15431
subst 15429 25 42 15430 15432
subst 15392 15411 15393 15428 15433
subst 15392 15393 15388 15410 15434
subst 15391 15389 15388 15435 15432
+ 4598 5
= 15437 1
+ 51 135
= 15439 304
refl 12277
law 15441
subst 15440 25 42 15430 15442
= 15181 4657
spec 11727 17 11728
spec 15444 1 15445
subst 15438 12277 15388 15443 15446
= 15380 13
refl 169
law 15449
subst 15448 168 4596 4644 15450
subst 15387 12276 15388 15447 15451
subst 15387 15388 15389 15436 15452
subst 15381 25 5 15386 15453
mp 170 15379 15454
intro 15455
mp 14496 1495 15456
intro 15457
gen 15458
mp 107 1495 15459
intro 15460
dne 15461
intro 15462
gen 15463
gen 15464
mp 176 15378 15465
intro 15466
spec 130 1 1495
+ 113 5
= 15469 18
= 4679 113
= 4678 112
imp 15471 15472
= 7143 8
= 7142 5
imp 15474 15475
all 15476
spec 40 113 1495
spec 15477 17 15478
spec 15473 5 15479
+ 4678 17
= 15481 1
+ 1 15394
+ 133 5
= 1 15484
= 15484 1
+ 4591 5
= 15487 1
+ 5 4625
spec 32 112 10009
+ 17 4678
= 15491 25
refl 9991
law 15493
subst 15492 113 4625 14992 15494
+ 4591 1
+ 17 128
= 15496 15497
spec 9652 112 9653
spec 15498 1 15499
subst 15488 9991 15489 15495 15500
subst 15488 15489 15483 15490 15501
= 15484 13
spec 10139 5 10140
refl 159
law 15505
subst 15503 135 15394 15504 15506
subst 15486 15405 15483 15502 15507
subst 15485 159 15483 15508 15506
+ 4625 5
+ 14914 17
= 15511 1
+ 1 135
+ 5 133
= 15514 8
refl 15513
law 15516
subst 15515 135 15394 15504 15517
+ 14914 1
= 15519 4660
spec 22 112 9694
spec 15520 5 15521
subst 15512 15513 15483 15518 15522
= 15481 42
refl 15469
law 15525
subst 15524 113 4625 14992 15526
subst 15482 15510 15483 15523 15527
subst 15482 15483 159 15509 15528
subst 15482 159 18 1495 15529
mp 15470 15480 15530
mp 114 15468 15531
intro 15532
mp 132 1495 15533
intro 15534
gen 15535
mp 162 1495 15536
intro 15537
dne 15538
intro 15539
gen 15540
gen 15541
gen 15542
mp 167 15467 15543
intro 15544
+ 1123 1
= 15546 146
imp 15547 89
all 15548
imp 15549 89
+ 4450 1
= 15551 1123
imp 15552 89
all 15553
imp 15554 89
+ 3667 1413
+ 1123 15556
= 15557 146
spec 15553 15556 1495
+ 3646 64
+ 4450 15560
= 15561 1043
= 1 9540
refl 547
law 15564
subst 15563 547 127 1495 15565
subst 8487 127 547 15566 8489
* 9540 5
+ 3646 15568
+ 4450 15569
* 9540 1
= 15570 15571
= 1 4678
refl 113
law 15574
subst 15573 113 17 1495 15575
subst 5167 17 113 15576 5175
= 15570 1
+ 3667 869
+ 3650 15579
+ 64 15580
* 547 113
* 9540 4678
= 1 15583
= 15583 1
+ 5 267
* 15586 4625
+ 17 584
* 15588 14914
= 15589 1
+ 64 3667
+ 3650 869
+ 15591 15592
+ 2743 3646
+ 922 6032
+ 15594 15595
= 15596 1
+ 3667 15592
+ 64 15598
+ 3646 15595
+ 2743 15600
= 15601 10390
+ 3646 9622
+ 922 11712
= 15603 15604
spec 12731 3650 12732
spec 15605 869 15606
refl 15599
law 15608
subst 15602 15598 15580 15607 15609
+ 15594 1
= 15611 15014
spec 10500 3667 10501
spec 15612 15592 15613
subst 15597 15599 15581 15610 15614
* 5 4625
* 267 4625
+ 15616 15617
* 17 14914
* 584 14914
+ 15619 15620
= 15621 1
+ 15591 15617
+ 15594 15620
= 15624 15611
= 15620 1
+ 1268 1123
+ 5908 4450
= 15628 1
+ 3650 1123
+ 922 4450
= 15631 9622
spec 10220 112 10221
refl 15630
law 15634
subst 15632 1123 869 15633 15635
+ 1 4450
= 15628 15637
refl 15627
law 15639
subst 15638 1268 3650 10222 15640
subst 15629 15630 15592 15636 15641
* 584 8
+ 5908 1556
= 15643 15644
* 591 8
* 591 5
+ 15647 1623
= 15646 15648
all 15649
spec 74 267 1495
spec 15650 1 15651
spec 15645 112 15652
subst 15626 15627 15592 15642 15653
refl 15623
law 15655
subst 15625 15617 15592 15654 15656
+ 1 15620
= 15621 15658
= 15619 1
+ 59 3667
+ 69 3646
= 15662 12576
refl 15661
law 15664
subst 15663 59 64 11772 15665
spec 9762 1 9763
spec 72 112 15667
subst 15660 15661 15591 15666 15668
refl 15618
law 15670
subst 15659 15616 15591 15669 15671
subst 15622 15623 15593 15657 15672
* 15588 1
+ 70 1556
= 15674 15675
* 135 1
+ 326 59
= 15677 15678
all 15679
spec 80 5 1495
spec 15680 267 15681
spec 15676 4625 15682
subst 15590 15618 15593 15673 15683
subst 15590 15593 15581 15615 15684
* 15586 113
* 15588 4678
= 15687 15674
refl 15686
law 15689
subst 15688 113 4625 14992 15690
* 1 4678
= 15583 15692
spec 9854 5 9855
refl 15582
law 15695
subst 15693 547 15586 15694 15696
subst 15585 15686 15587 15691 15697
subst 15585 15587 15581 15685 15698
subst 15584 15582 15581 15699 15696
+ 3650 3667
+ 64 15701
+ 869 15702
+ 922 3646
+ 2743 15704
+ 6032 15705
= 15706 1
+ 869 15701
+ 64 15708
+ 6032 15704
+ 2743 15710
= 15711 10390
= 15710 1
+ 869 3667
+ 3650 15714
+ 6032 3646
+ 922 15716
= 15717 9622
+ 6032 1
+ 1 6032
= 15719 15720
spec 15 869 1495
spec 15721 3667 15722
refl 15715
law 15724
subst 15718 15714 15579 15723 15725
+ 6032 9622
+ 922 15719
= 15727 15728
+ 6059 8
+ 6059 1
+ 5 15731
= 15730 15732
all 15733
spec 34 869 1495
spec 15734 3650 15735
spec 15729 3667 15736
subst 15713 15715 15580 15726 15737
refl 15709
law 15739
subst 15712 15708 15580 15738 15740
+ 6032 10390
+ 2743 15719
= 15742 15743
spec 15734 64 15735
spec 15744 15701 15745
subst 15707 15709 15581 15741 15746
* 547 1
+ 3667 15748
+ 869 15749
+ 6032 15569
= 15751 15719
= 15569 1
+ 64 3650
+ 3667 15754
+ 2743 922
+ 3646 15756
= 15757 1
+ 3667 3650
+ 64 15759
+ 3646 922
+ 2743 15761
= 15762 10390
spec 12577 3650 12578
refl 15760
law 15765
subst 15763 15759 15701 15764 15766
spec 15015 3650 15016
subst 15758 15760 15702 15767 15768
= 15569 11712
= 15568 1
* 15586 1
* 15588 5
= 15773 1
+ 59 1268
+ 69 5908
= 15776 1
+ 64 1268
+ 2743 5908
= 15779 10390
refl 15778
law 15781
subst 15780 1268 3650 10222 15782
= 15776 10226
refl 15775
law 15785
subst 15784 59 64 11772 15786
subst 15777 15778 15754 15783 15787
spec 15676 1 15682
subst 15774 15775 15754 15788 15789
= 15568 64
refl 15748
law 15792
subst 15791 547 15586 15694 15793
subst 15771 15772 15754 15790 15794
refl 15749
law 15796
subst 15770 15748 15754 15795 15797
subst 15753 15755 15702 15769 15798
refl 15750
law 15800
subst 15752 15749 15702 15799 15801
+ 1 15569
= 15570 15803
+ 1123 15749
refl 15805
law 15806
subst 15804 1123 869 15633 15807
subst 15578 15750 15703 15802 15808
subst 15578 15703 15581 15747 15809
subst 15578 15581 15582 15700 15810
subst 15572 113 17 15577 15811
subst 15562 547 127 15567 15812
mp 15558 15559 15813
intro 15814
mp 15555 1495 15815
intro 15816
gen 15817
mp 116 1495 15818
intro 15819
dne 15820
mp 15550 1495 15821
intro 15822
gen 15823
mp 131 1495 15824
intro 15825
dne 15826
intro 15827
intro 15828
gen 15829
gen 15830
gen 15831
gen 15832
mp 158 15545 15833
intro 15834
+ 4588 1
= 15836 133
imp 15837 89
all 15838
imp 15839 89
+ 1126 1
= 15841 4588
imp 15842 89
all 15843
imp 15844 89
+ 4588 8
= 15846 133
spec 15843 8 1495
+ 1126 18
= 15849 4625
+ 9540 1
= 15849 15851
= 15849 1
+ 5 4651
+ 1 15854
+ 547 113
+ 9540 4678
= 1 15857
= 15857 1
+ 15586 4625
+ 15588 14914
= 15861 1
+ 1 4651
+ 5 15863
spec 32 4651 10009
+ 267 4625
+ 5 15866
+ 584 14914
+ 17 15868
= 15869 25
= 15868 1
+ 1 4588
+ 5 1126
= 15873 8
spec 9854 112 9855
refl 15872
law 15876
subst 15874 4588 4651 15875 15877
+ 591 8
+ 5 1864
= 15879 15880
all 15881
spec 34 267 1495
spec 15882 1 15883
spec 4616 112 15884
subst 15871 15872 15863 15878 15885
refl 15867
law 15887
subst 15870 15866 15863 15886 15888
+ 15588 1
+ 17 1488
= 15890 15891
spec 9652 267 9653
spec 15892 4625 15893
subst 15862 15867 15864 15889 15894
subst 15862 15864 15855 15865 15895
+ 15586 113
+ 15588 4678
= 15898 15890
refl 15897
law 15900
subst 15899 113 4625 14992 15901
+ 1 4678
= 15857 15903
refl 15856
law 15905
subst 15904 547 15586 15694 15906
subst 15859 15897 15860 15902 15907
subst 15859 15860 15855 15896 15908
subst 15858 15856 15855 15909 15906
+ 4651 13
+ 127 584
+ 15912 9703
= 15913 1
+ 1 15586
+ 112 15915
+ 5 15588
+ 127 15917
= 15918 1
+ 112 15586
+ 1 15920
+ 127 15588
+ 5 15922
= 15923 8
+ 127 25
= 15925 15497
spec 10151 5 10152
spec 15926 267 15927
refl 15921
law 15929
subst 15924 15920 15854 15928 15930
spec 4661 15586 10159
subst 15919 15921 15855 15931 15932
+ 267 13
+ 112 15934
+ 584 9703
+ 127 15936
= 15937 128
= 15936 1
+ 1 547
+ 5 9540
= 15941 8
refl 15940
law 15943
subst 15942 547 15586 15694 15944
spec 4616 5 15884
subst 15939 15940 15915 15945 15946
refl 15935
law 15948
subst 15938 15934 15915 15947 15949
+ 15912 1
+ 127 1488
= 15951 15952
+ 547 1
= 15954 10148
all 15955
spec 23 112 1495
spec 15956 267 15957
spec 15953 13 15958
subst 15914 15935 15916 15950 15959
subst 15914 15916 15855 15933 15960
+ 4651 8
+ 15912 18
= 15963 15951
refl 15962
law 15965
subst 15964 8 13 9951 15966
+ 1 18
= 15849 15968
refl 15846
law 15970
subst 15969 4588 4651 15875 15971
subst 15853 15962 15911 15967 15972
subst 15853 15911 15855 15961 15973
subst 15853 15855 15856 15910 15974
subst 15852 113 17 15577 15975
subst 15850 547 127 15567 15976
mp 15847 15848 15977
intro 15978
mp 15845 1495 15979
intro 15980
gen 15981
mp 116 1495 15982
intro 15983
dne 15984
mp 15840 1495 15985
intro 15986
gen 15987
mp 131 1495 15988
intro 15989
dne 15990
intro 15991
intro 15992
gen 15993
gen 15994
gen 15995
gen 15996
mp 145 15835 15997
intro 15998
= 4659 17
spec 1671 8 1495
+ 267 18
= 16002 1
= 16002 13
= 1 7142
subst 16005 4678 112 1495 7264
refl 112
law 16007
subst 11515 112 4678 16006 16008
+ 1 14914
+ 7142 5
= 1 16011
= 16011 1
+ 7448 5
= 16014 1
+ 5 8520
spec 32 127 10009
+ 17 547
= 16018 25
spec 4605 1 4606
refl 4660
law 16021
subst 16019 128 8520 16020 16022
+ 7448 1
+ 17 1329
= 16024 16025
spec 9652 127 9653
spec 16026 1 16027
subst 16015 4660 16016 16023 16028
subst 16015 16016 16010 16017 16029
= 16011 13
spec 4605 5 4606
refl 4679
law 16033
subst 16031 4678 14914 16032 16034
subst 16013 15519 16010 16030 16035
subst 16012 4679 16010 16036 16034
+ 127 13
+ 267 9703
= 16039 1
+ 5 7142
= 16041 8
refl 15903
law 16043
subst 16042 4678 14914 16032 16044
spec 4617 1 4618
spec 10150 5 16046
subst 16040 15903 16010 16045 16047
= 16002 1329
refl 4659
law 16050
subst 16049 8 13 9951 16051
subst 16003 16038 16010 16048 16052
subst 16003 16010 4679 16037 16053
subst 16004 4678 112 16009 16054
subst 16003 113 17 15577 16055
mp 16000 16001 16056
intro 16057
mp 1673 1495 16058
intro 16059
gen 16060
mp 116 1495 16061
intro 16062
dne 16063
mp 1314 1495 16064
intro 16065
gen 16066
mp 116 1495 16067
intro 16068
dne 16069
intro 16070
intro 16071
gen 16072
gen 16073
gen 16074
mp 126 15999 16075
intro 16076
= 12288 1
spec 106 0 1495
= 4351 1
subst 16080 5 1 1495 12292
mp 16078 16079 16081
intro 16082
intro 16083
gen 16084
gen 16085
mp 111 16077 16086
intro 16087
= 12313 193
spec 100 51 1495
= 1 6
subst 16091 193 304 12332 15312
subst 12317 304 193 16092 12315
mp 16089 16090 16093
intro 16094
gen 16095
mp 103 16088 16096
intro 16097
spec 95 1 1495
spec 3 1 1495
mp 3 16099 16100
intro 16101
gen 16102
mp 98 16098 16103
intro 16104
= 12318 1
spec 90 0 1495
mp 16106 16107 12322
intro 16108
gen 16109
mp 93 16105 16110
intro 16111
* 69 193
* 17 221
= 16113 16114
imp 84 16115
all 16116
* 59 0
* 1 0
* 5 16119
= 16118 16120
ind 84
* 69 0
= 16123 1
* 5 0
* 17 0
= 16126 70
= 1 16125
mul0 1
law 16129
refl 16119
law 16131
subst 16128 16119 0 16130 16132
refl 16125
law 16134
subst 16127 0 16119 16133 16135
= 1 16126
mul0 5
law 16138
subst 16137 16125 0 16139 16135
subst 13820 16125 16120 16136 16140
mul0 59
law 16142
subst 16124 0 16120 16141 16143
mp 16121 16122 16144
* 421 6
= 16146 1
+ 82 69
* 421 5
+ 16149 421
= 16150 1
+ 83 69
+ 12980 421
= 16153 1
+ 59 5
* 17 16155
+ 69 17
* 112 16157
= 16158 326
= 1 14888
mulS 5 1
law 16161
refl 221
law 16163
subst 16160 221 16155 16162 16164
refl 16156
law 16166
subst 16159 16155 221 16165 16167
= 1 16158
+ 69 1
* 112 16170
+ 12980 326
= 16171 16172
spec 10566 59 10567
spec 16173 5 16174
subst 16169 16156 16152 16175 16167
subst 16154 16156 16114 16168 16176
= 16150 12071
refl 16148
law 16179
subst 16178 82 83 1495 16180
subst 16151 16152 16114 16177 16181
mulS 69 1
law 16183
subst 16147 16148 16114 16182 16184
intro 16185
gen 16186
mp 16117 16145 16187
gen 16188
gen 16189
mp 87 16112 16190
intro 16191
+ 112 17
* 16193 5
= 16194 1
* 1 18
* 5 16193
= 16197 1
+ 1364 64
+ 3667 2743
= 16200 1
+ 70 64
+ 148 2743
+ 148 1
= 16203 16204
spec 66 1 1495
spec 65 5 16206
refl 16202
law 16208
subst 16205 64 59 16207 16209
= 16200 14968
spec 65 17 16206
refl 16199
law 16213
subst 16211 1364 70 16212 16214
subst 16201 16202 77 16210 16215
* 5 113
+ 3667 59
= 16217 16218
spec 73 17 9798
spec 16219 5 16220
subst 16198 16199 77 16216 16221
* 16193 1
* 1 16193
= 16223 16224
spec 66 18 1495
spec 16225 1 16226
subst 16195 16196 77 16222 16227
gen 16228
gen 16229
gen 16230
mp 81 16192 16231
intro 16232
* 17 15093
+ 69 220
= 16234 16235
imp 72 16236
all 16237
* 5 12318
+ 59 16125
= 16239 16240
ind 72
* 17 12288
= 16243 1
= 69 1
+ 59 0
+ 69 0
= 16247 16170
refl 16246
law 16249
subst 16248 0 16125 16140 16250
= 1 16247
add0 59
law 16253
subst 16252 16246 59 16254 16250
subst 16245 16246 16240 16251 16255
= 16243 70
refl 16239
law 16258
subst 16257 12318 1 12322 16259
subst 16244 59 16240 16256 16260
mp 16241 16242 16261
* 112 15109
= 16263 1
* 17 9
* 112 15107
= 16266 1
+ 68 17
* 112 18
+ 16269 112
= 16270 1
+ 71 17
+ 421 148
+ 16273 112
= 16274 1
+ 70 17
+ 69 16276
+ 148 112
+ 421 16278
+ 421 1
= 16279 16280
mulS 17 1
law 16282
subst 14808 220 16276 16283 14810
refl 16277
law 16285
subst 16281 16276 220 16284 16286
+ 16273 1
+ 421 16204
= 16288 16289
+ 3644 5
+ 16291 1
+ 3644 8
= 16292 16293
all 16294
spec 23 69 1495
spec 16295 70 16296
spec 16290 17 16297
subst 16275 16277 16235 16287 16298
= 16270 4625
refl 16268
law 16301
subst 16300 68 71 1495 16302
subst 16271 16272 16235 16299 16303
mulS 17 8
law 16305
subst 16267 16268 16235 16304 16306
= 16263 326
refl 16234
law 16309
subst 16308 15093 9 15112 16310
subst 16264 16265 16235 16307 16311
intro 16312
gen 16313
mp 16238 16262 16314
gen 16315
gen 16316
mp 75 16233 16317
intro 16318
= 221 13846
imp 65 16320
all 16321
= 16119 48
ind 65
= 16125 1
* 0 5
= 1 16326
spec 49 1 1495
refl 48
law 16329
subst 16327 48 0 16328 16330
subst 16325 0 48 16331 16130
mp 16323 16324 16332
= 14888 1
= 16157 1
+ 64 5
* 6 17
= 1 16337
spec 62 1 1495
spec 61 5 16339
refl 13846
law 16341
subst 16338 13846 16336 16340 16342
= 16157 42
refl 16155
law 16345
subst 16344 59 64 1495 16346
subst 16335 16336 13846 16343 16347
subst 16334 16155 13846 16348 16162
intro 16349
gen 16350
mp 16322 16333 16351
gen 16352
mp 67 16319 16353
intro 16354
* 6 193
+ 221 193
= 16356 16357
imp 61 16358
all 16359
+ 16119 0
= 13969 16361
ind 61
= 13973 1
+ 16125 0
= 1 16365
add0 16119
law 16367
refl 16361
law 16369
subst 16366 16361 16119 16368 16370
subst 13820 16119 16361 16371 16133
subst 16364 0 16361 16372 13977
mp 16362 16363 16373
* 168 6
= 16375 1
+ 12541 168
= 16377 1
+ 60 6
+ 69 5
+ 16380 168
= 16381 1
+ 60 5
s 16383
+ 16380 17
s 16385
= 16386 1
+ 16155 1
s 16388
+ 16157 5
s 16390
= 16391 1
+ 16155 193
+ 16157 6
= 16394 15337
refl 16393
law 16396
subst 16395 16155 221 16165 16397
= 1 16394
addS 16155 1
law 16400
subst 16399 16393 16389 16401 16397
subst 16392 16393 16357 16398 16402
= 16386 193
+ 16380 1
+ 16170 5
= 16405 16406
+ 517 1
+ 16280 5
= 16408 16409
all 16410
spec 29 59 1495
spec 16411 1 16412
spec 16407 5 16413
refl 16384
law 16415
subst 16404 16383 16388 16414 16416
subst 16387 16389 16357 16403 16417
addS 60 5
law 16419
subst 16382 16384 16357 16418 16420
= 16377 15341
subst 16422 58 60 1495 14097
subst 16378 16379 16357 16421 16423
mulS 6 1
law 16425
subst 16376 14095 16357 16424 16426
intro 16427
gen 16428
mp 16360 16374 16429
gen 16430
mp 63 16355 16431
intro 16432
* 51 193
= 16434 193
imp 56 16435
all 16436
* 51 0
= 16438 0
ind 56
mul0 51
law 16441
mp 16439 16440 16442
* 51 6
= 16444 1
+ 55 51
+ 233 51
= 16447 1
+ 55 0
s 16449
+ 233 0
s 16451
= 16452 1
s 55
= 234 193
refl 16454
law 16456
subst 16455 55 1 1495 16457
= 16452 193
add0 55
law 16460
refl 16450
law 16462
subst 16459 16449 55 16461 16463
subst 16453 16454 193 16458 16464
addS 55 0
law 16466
subst 16448 16450 193 16465 16467
mulS 51 1
law 16469
subst 16445 16446 193 16468 16470
intro 16471
gen 16472
mp 16437 16443 16473
mp 57 16433 16474
intro 16475
= 9745 1
+ 16119 1
+ 16125 5
= 16479 1
= 16479 13
refl 16478
law 16482
subst 16481 16119 0 16130 16483
subst 16480 2 1 16100 16484
mulS 1 0
law 16486
subst 16477 16478 1 16485 16487
gen 16488
mp 54 16476 16489
intro 16490
* 0 193
= 16492 0
imp 49 16493
all 16494
* 0 0
= 16496 0
ind 49
mul0 0
law 16499
mp 16497 16498 16500
* 0 6
= 16502 1
+ 48 0
+ 16326 0
= 16505 1
add0 48
law 16507
subst 16506 48 0 1495 16508
mulS 0 1
law 16510
subst 16503 16504 0 16509 16511
intro 16512
gen 16513
mp 16495 16501 16514
mp 50 16491 16515
intro 16516
= 113 25
imp 16518 5164
= 128 8
imp 16520 14821
all 16521
spec 40 17 1495
spec 16522 5 16523
spec 16519 1 16524
= 135 1
= 15394 1
spec 14 5 12314
subst 16527 13 8 16528 1495
subst 16526 42 8 16529 15430
mp 36 16525 16530
intro 16531
gen 16532
gen 16533
gen 16534
mp 47 16517 16535
intro 16536
+ 17 193
= 16538 15093
imp 16539 37
imp 38 16540
all 16541
= 12288 12318
imp 16543 104
ind 38
subst 16080 12318 1 12322 1495
subst 5009 12288 1 16546 15353
intro 16547
mp 16544 16545 16548
= 15389 9
inj 25 8
law 16551
+ 112 6
= 16553 1
subst 16554 15093 9 15112 1495
= 1 16553
addS 17 1
law 16557
refl 16538
law 16559
subst 16556 16538 15389 16558 16560
subst 15392 16538 9 16555 16561
mp 16550 16552 16562
mp 36 1495 16563
intro 16564
intro 16565
gen 16566
mp 16542 16549 16567
gen 16568
gen 16569
mp 41 16537 16570
intro 16571
+ 112 18
= 16573 1
+ 16193 5
= 16575 1
+ 9703 1
+ 17 112
+ 16578 1
= 16579 10417
spec 9652 17 9653
spec 16580 1 16581
= 16575 13
spec 4626 5 4627
refl 19
law 16585
subst 16583 18 9703 16584 16586
subst 16576 16577 31 16582 16587
= 1 16575
+ 16193 1
= 16590 10416
spec 4681 5 4682
spec 16591 1 16592
subst 16589 19 20 16593 16586
subst 16574 19 31 16588 16594
gen 16595
gen 16596
gen 16597
mp 35 16572 16598
intro 16599
+ 17 13
+ 135 17
= 1 16602
spec 4681 1 4682
spec 9651 5 16604
refl 26
law 16606
subst 16603 26 16601 16605 16607
= 16573 113
refl 20
law 16610
subst 16609 8 13 9951 16611
subst 16574 16601 26 16608 16612
subst 16576 20 26 16613 16593
gen 16614
gen 16615
gen 16616
mp 30 16600 16617
intro 16618
+ 18 193
+ 17 15093
= 16620 16621
imp 21 16622
all 16623
+ 8 0
+ 5 12318
= 16625 16626
ind 21
+ 18 0
= 16629 1
= 18 25
= 1 12288
refl 12318
law 16633
subst 16632 12318 1 12322 16634
refl 8
law 16636
subst 16631 1 12318 16635 16637
add0 8
law 16639
subst 16630 8 16626 16638 16640
mp 16627 16628 16641
+ 16193 6
= 16643 1
s 19
s 16575
= 16646 1
s 20
s 16573
= 16649 1
+ 17 9
+ 112 15107
= 16652 113
refl 16651
law 16654
subst 16653 9 15093 15115 16655
= 1 16652
addS 17 8
law 16658
subst 16657 16651 16648 16659 16655
subst 16650 16651 16621 16656 16660
= 16646 193
refl 16645
law 16663
subst 16662 19 20 1495 16664
subst 16647 16648 16621 16661 16665
addS 18 1
law 16667
subst 16644 16645 16621 16666 16668
intro 16669
gen 16670
mp 16624 16642 16671
gen 16672
gen 16673
mp 24 16619 16674
intro 16675
= 15093 12260
imp 14 16677
all 16678
= 12318 2
ind 14
+ 0 5
= 1 16682
refl 2
law 16684
subst 16683 2 1 16100 16685
subst 16078 1 2 16686 12322
mp 16680 16681 16687
s 13
= 1 12263
spec 11 1 1495
spec 10 5 16691
subst 16690 12260 16689 16692 12334
= 15107 193
refl 9
law 16695
subst 16694 8 13 1495 16696
subst 15108 16689 12260 16693 16697
subst 15349 9 12260 16698 15112
intro 16699
gen 16700
mp 16679 16688 16701
gen 16702
mp 16 16676 16703
intro 16704
+ 6 193
s 15093
= 16706 16707
imp 10 16708
all 16709
+ 193 0
= 16711 12319
ind 10
+ 6 0
= 16714 1
subst 15293 1 12318 16635 15312
add0 193
law 16717
subst 16715 193 12319 16716 16718
mp 16712 16713 16719
+ 168 6
= 16721 1
s 7
s 12266
= 16724 1
s 9
s 15107
= 16727 193
refl 16726
law 16729
subst 16728 9 15093 15115 16730
= 16724 193
refl 16723
law 16733
subst 16732 7 9 1495 16734
subst 16725 16726 16707 16731 16735
addS 6 1
law 16737
subst 16722 16723 16707 16736 16738
intro 16739
gen 16740
mp 16710 16720 16741
gen 16742
mp 12 16705 16743
intro 16744
+ 0 193
= 16746 193
imp 3 16747
all 16748
+ 0 0
= 16750 0
ind 3
add0 0
law 16753
mp 16751 16752 16754
+ 0 6
= 16756 1
s 2
s 16682
= 16759 193
refl 16758
law 16761
subst 16760 2 1 1495 16762
addS 0 1
law 16764
subst 16757 16758 193 16763 16765
intro 16766
gen 16767
mp 16749 16755 16768
mp 4 16745 16769"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4))))))))) :=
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
