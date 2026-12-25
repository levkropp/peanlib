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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
= 0 3
imp 12 10
s 4
+ 14 1
v n1
* 4 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
v n2
* 1 18
+ 24 4
= 23 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 22 30
imp 31 6
s 23
+ 33 1
v n6
= 34 35
imp 36 6
all 37
imp 38 6
s 16
+ 40 1
v n3
* 33 42
s 43
= 41 44
imp 45 6
all 46
imp 47 6
* 1 44
+ 49 16
= 0 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 48 55
imp 56 6
v n9
* 16 58
s 59
+ 60 1
s 33
* 62 42
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 0 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 39 78
all 79
all 80
s 42
+ 82 1
s 0
* 84 16
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 1 86
+ 91 42
= 23 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 81 100
imp 101 6
imp 102 6
imp 32 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
* 1 42
v n5
= 112 113
imp 114 6
imp 111 115
imp 116 6
imp 117 6
all 118
imp 119 6
= 15 0
imp 121 6
all 122
imp 123 6
imp 12 6
* 0 1
= 126 42
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 124 132
imp 133 6
imp 120 134
imp 135 6
imp 136 6
imp 13 137
imp 138 6
imp 139 6
imp 11 140
imp 141 6
imp 142 6
all 143
imp 144 6
* 1 23
= 146 113
imp 147 6
imp 111 148
imp 149 6
imp 150 6
all 151
imp 152 6
= 126 23
imp 154 6
all 155
imp 156 6
imp 157 6
imp 125 158
imp 124 159
imp 160 6
imp 153 161
imp 162 6
imp 163 6
imp 13 164
imp 165 6
imp 166 6
imp 11 167
imp 168 6
imp 169 6
all 170
imp 171 6
= 16 1
imp 172 173
imp 145 174
all 175
all 176
all 177
all 178"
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
* 5 584
s 909
+ 910 1
= 911 273
imp 912 89
all 913
imp 914 89
+ 278 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 266 923
imp 251 924
all 925
all 926
= 737 234
imp 928 89
all 929
imp 930 89
+ 239 112
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 927 940
imp 941 89
imp 942 89
imp 247 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 1 51
imp 951 952
all 953
all 954
= 737 874
imp 956 89
all 957
imp 958 89
+ 879 112
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 868 968
imp 969 89
imp 970 89
imp 247 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 169 591
imp 980 89
all 981
imp 982 89
* 5 762
s 984
+ 985 1
= 986 273
imp 987 89
all 988
imp 989 89
+ 278 984
= 127 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 266 998
imp 983 999
all 1000
all 1001
* 635 5
s 1003
= 737 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 112
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1002 1018
imp 1019 89
imp 1020 89
imp 247 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
* 1 112
= 5 1030
imp 1031 89
imp 1029 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 979 1037
all 1038
all 1039
all 1040
imp 860 317
all 1042
all 1043
imp 317 1044
all 1045
= 128 51
imp 1047 89
all 1048
imp 1049 89
= 5 0
imp 1050 1051
= 17 0
imp 1053 1051
* 5 795
s 1055
+ 1056 1
= 1057 273
imp 1058 89
all 1059
imp 1060 89
+ 278 1055
= 127 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1061 1067
imp 1068 89
imp 266 1069
imp 983 1070
all 1071
all 1072
imp 1073 1018
imp 1074 89
imp 1075 89
imp 247 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
= 64 112
imp 1085 89
imp 1084 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 232 127
imp 1092 89
all 1093
imp 1094 89
imp 1053 89
* 127 1
= 1097 5
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1095 1103
imp 1104 89
imp 1091 1105
imp 1106 89
imp 1107 89
imp 1054 1108
imp 1109 89
imp 1110 89
imp 1052 1111
imp 1112 89
imp 1113 1052
all 1114
all 1115
all 1116
all 1117
+ 267 1
= 1119 51
imp 1120 89
all 1121
imp 1122 89
imp 1123 1053
= 112 0
imp 1125 1053
= 169 762
imp 1127 89
all 1128
imp 1129 89
v n10
* 5 1131
s 1132
+ 1133 1
= 1134 273
imp 1135 89
all 1136
imp 1137 89
+ 278 1132
= 127 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 266 1146
imp 1130 1147
all 1148
all 1149
* 861 5
s 1151
= 737 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 112
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
imp 1165 89
imp 1150 1166
imp 1167 89
imp 1168 89
imp 247 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
* 1 17
= 1178 127
imp 1179 89
imp 1177 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
= 232 267
imp 1186 89
all 1187
imp 1188 89
imp 1125 89
* 267 1
= 1191 17
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1190 1196
imp 1189 1197
imp 1198 89
imp 1185 1199
imp 1200 89
imp 1201 89
imp 1126 1202
imp 1203 89
imp 1204 89
imp 1124 1205
imp 1206 89
imp 1084 317
imp 1207 1208
all 1209
all 1210
all 1211
all 1212
all 1213
= 634 1004
imp 1215 89
all 1216
imp 1217 89
+ 1009 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 1226 89
imp 1002 1227
imp 1228 89
imp 1229 89
imp 247 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1029 104
imp 1238 1239
all 1240
all 1241
all 1242
all 1243
imp 1084 1085
imp 1207 1245
all 1246
all 1247
all 1248
all 1249
all 1250
= 70 5
imp 1252 89
all 1253
imp 1254 89
= 326 5
imp 1256 89
all 1257
imp 1258 89
imp 1255 1259
imp 330 1260
all 1261
all 1262
all 1263
imp 755 1070
all 1265
all 1266
imp 1267 849
imp 1268 89
imp 1269 89
imp 247 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
+ 762 584
= 169 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 1070
all 1284
all 1285
* 267 112
s 1287
+ 1288 1
+ 584 127
s 1290
* 1291 5
s 1292
= 1289 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 1287
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1306 89
imp 1286 1307
imp 1308 89
imp 1309 89
imp 247 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1278 1318
all 1319
all 1320
imp 860 1321
all 1322
all 1323
all 1324
imp 1130 1070
all 1326
all 1327
= 634 1152
imp 1329 89
all 1330
imp 1331 89
+ 1157 127
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 89
imp 1328 1341
imp 1342 89
imp 1343 89
imp 247 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1084 1255
imp 1352 1353
imp 132 1354
all 1355
all 1356
all 1357
all 1358
all 1359
* 421 1
= 1361 148
imp 1362 89
all 1363
imp 1364 89
imp 1365 1255
imp 1096 1366
all 1367
all 1368
all 1369
imp 983 1147
all 1371
all 1372
imp 1373 1018
imp 1374 89
imp 1375 89
imp 247 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 1085
all 1385
= 1191 5
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
= 169 795
imp 1392 89
all 1393
imp 1394 89
imp 1395 1147
all 1396
all 1397
s 591
* 1399 5
s 1400
= 737 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 112
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1414 89
imp 1398 1415
imp 1416 89
imp 1417 89
imp 247 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 569
all 1427
= 128 17
imp 1429 89
all 1430
imp 1431 89
imp 1428 1432
imp 1432 1428
imp 1434 89
imp 1433 1435
imp 1436 89
imp 1391 1437
imp 1386 1438
imp 1096 1439
imp 1189 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1245
imp 1113 1447
all 1448
all 1449
all 1450
all 1451
imp 1113 1104
all 1453
all 1454
all 1455
all 1456
imp 1084 569
all 1458
imp 1113 1459
all 1460
all 1461
all 1462
all 1463
= 113 51
imp 1465 89
all 1466
imp 1467 89
imp 1468 1051
= 0 0
imp 1470 1051
= 64 0
imp 1472 89
imp 1029 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 232 112
imp 1479 89
all 1480
imp 1481 89
imp 1470 89
imp 1259 89
imp 1483 1484
imp 1482 1485
imp 1486 89
imp 1478 1487
imp 1488 89
imp 1489 89
imp 1471 1490
imp 1491 89
imp 1492 89
imp 1469 1493
imp 1494 89
imp 1495 1051
all 1496
all 1497
all 1498
+ 584 1
= 1500 51
imp 1501 89
all 1502
imp 1503 89
imp 1504 1125
= 127 0
imp 1506 1125
v n11
* 5 1508
s 1509
+ 1510 1
= 1511 273
imp 1512 89
all 1513
imp 1514 89
+ 278 1509
= 127 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1515 1521
imp 1522 89
imp 266 1523
imp 1395 1524
all 1525
all 1526
imp 1527 1415
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 1030 267
imp 1539 89
imp 1538 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 232 584
imp 1546 89
all 1547
imp 1548 89
imp 1506 89
* 584 1
= 1551 112
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1549 1557
imp 1558 89
imp 1545 1559
imp 1560 89
imp 1561 89
imp 1507 1562
imp 1563 89
imp 1564 89
imp 1505 1565
imp 1566 89
imp 1504 1051
imp 1506 1051
imp 983 1524
all 1570
all 1571
imp 1572 1018
imp 1573 89
imp 1574 89
imp 247 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 64 267
imp 1584 89
imp 1583 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
= 1551 5
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1550 1595
imp 1549 1596
imp 1597 89
imp 1590 1598
imp 1599 89
imp 1600 89
imp 1569 1601
imp 1602 89
imp 1603 89
imp 1568 1604
imp 1605 89
= 112 5
imp 1606 1607
imp 1567 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
= 17 1
imp 1606 1616
imp 1567 1617
all 1618
all 1619
all 1620
all 1621
all 1622
all 1623
imp 1050 191
imp 1506 191
imp 1278 1540
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
= 1097 112
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1550 1636
imp 1095 1637
imp 1638 89
imp 1631 1639
imp 1640 89
imp 1641 89
imp 1626 1642
imp 1643 89
imp 1644 89
imp 1625 1645
imp 1646 89
imp 1647 89
all 1648
hyp
imp 1123 191
= 267 0
imp 1652 191
imp 755 1147
all 1654
all 1655
imp 1656 849
imp 1657 89
imp 1658 89
imp 247 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
= 1030 584
imp 1668 89
imp 1667 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1652 89
= 1191 112
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1675 1680
imp 1189 1681
imp 1682 89
imp 1674 1683
imp 1684 89
imp 1685 89
imp 1653 1686
imp 1687 89
imp 1688 89
imp 1651 1689
imp 1690 89
imp 1691 89
all 1692
= 112 17
imp 1123 1051
imp 1652 1051
* 1 127
= 1697 584
imp 1698 89
imp 1384 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
= 1191 127
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1675 1709
imp 1189 1710
imp 1711 89
imp 1704 1712
imp 1713 89
imp 1714 89
imp 1696 1715
imp 1716 89
imp 1717 89
imp 1695 1718
imp 1719 89
imp 1504 1053
= 584 0
imp 1722 1053
imp 1130 1524
all 1724
all 1725
imp 1726 1166
imp 1727 89
imp 1728 89
imp 247 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
* 1 267
= 1738 591
imp 1739 89
imp 1737 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1722 89
= 1551 267
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1746 1751
imp 1549 1752
imp 1753 89
imp 1745 1754
imp 1755 89
imp 1756 89
imp 1723 1757
imp 1758 89
imp 1759 89
imp 1721 1760
imp 1761 89
imp 1722 1051
= 64 591
imp 1764 89
imp 1583 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1746 1595
imp 1549 1771
imp 1772 89
imp 1770 1773
imp 1774 89
imp 1775 89
imp 1763 1776
imp 1777 89
imp 1778 89
imp 1568 1779
imp 1780 89
= 127 1
imp 1781 1782
imp 1762 1783
+ 591 1
= 1785 51
imp 1786 89
all 1787
imp 1788 89
imp 1789 1125
= 591 0
imp 1791 1125
v n12
* 5 1793
s 1794
+ 1795 1
= 1796 273
imp 1797 89
all 1798
imp 1799 89
+ 278 1794
= 127 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 266 1808
imp 1395 1809
all 1810
all 1811
imp 1812 1415
imp 1813 89
imp 1814 89
imp 247 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
* 1 584
= 1824 762
imp 1825 89
imp 1823 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 232 591
imp 1832 89
all 1833
imp 1834 89
imp 1791 89
* 591 1
= 1837 584
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1836 1842
imp 1835 1843
imp 1844 89
imp 1831 1845
imp 1846 89
imp 1847 89
imp 1792 1848
imp 1849 89
imp 1850 89
imp 1790 1851
imp 1852 89
imp 1789 1051
imp 1791 1051
imp 983 1809
all 1856
all 1857
imp 1858 1018
imp 1859 89
imp 1860 89
imp 247 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
= 64 762
imp 1870 89
imp 1869 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
= 1837 5
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1836 1881
imp 1835 1882
imp 1883 89
imp 1876 1884
imp 1885 89
imp 1886 89
imp 1855 1887
imp 1888 89
imp 1889 89
imp 1854 1890
imp 1891 89
= 267 1
imp 1892 1893
imp 1853 1894
all 1895
+ 762 1
= 1897 51
imp 1898 89
all 1899
imp 1900 89
imp 1901 1506
= 762 0
imp 1903 1506
= 169 1131
imp 1905 89
all 1906
imp 1907 89
v n13
* 5 1909
s 1910
+ 1911 1
= 1912 273
imp 1913 89
all 1914
imp 1915 89
+ 278 1910
= 127 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 266 1924
imp 1908 1925
all 1926
all 1927
s 762
* 1929 5
s 1930
= 737 1931
imp 1932 89
all 1933
imp 1934 89
* 1 1931
+ 1936 112
= 17 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1935 1942
imp 1943 89
imp 1944 89
imp 1928 1945
imp 1946 89
imp 1947 89
imp 247 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
= 1030 795
imp 1957 89
imp 1956 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
= 232 762
imp 1964 89
all 1965
imp 1966 89
imp 1903 89
* 762 1
= 1969 112
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1967 1975
imp 1976 89
imp 1963 1977
imp 1978 89
imp 1979 89
imp 1904 1980
imp 1981 89
imp 1982 89
imp 1902 1983
imp 1984 89
imp 1901 1051
imp 1903 1051
imp 983 1925
all 1988
all 1989
imp 1990 1018
imp 1991 89
imp 1992 89
imp 247 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
= 64 795
imp 2002 89
imp 2001 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
= 1969 5
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 1968 2013
imp 1967 2014
imp 2015 89
imp 2008 2016
imp 2017 89
imp 2018 89
imp 1987 2019
imp 2020 89
imp 2021 89
imp 1986 2022
imp 2023 89
imp 2024 1616
imp 1985 2025
all 2026
all 2027
+ 795 1
= 2029 51
imp 2030 89
all 2031
imp 2032 89
imp 2033 1125
= 795 0
imp 2035 1125
v n14
* 5 2037
s 2038
+ 2039 1
= 2040 273
imp 2041 89
all 2042
imp 2043 89
+ 278 2038
= 127 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 266 2052
imp 1395 2053
all 2054
all 2055
imp 2056 1415
imp 2057 89
imp 2058 89
imp 247 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
= 1030 1131
imp 2068 89
imp 2067 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
= 232 795
imp 2075 89
all 2076
imp 2077 89
imp 2035 89
* 795 1
= 2080 112
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2079 2085
imp 2078 2086
imp 2087 89
imp 2074 2088
imp 2089 89
imp 2090 89
imp 2036 2091
imp 2092 89
imp 2093 89
imp 2034 2094
imp 2095 89
imp 2033 1051
imp 2035 1051
imp 983 2053
all 2099
all 2100
imp 2101 1018
imp 2102 89
imp 2103 89
imp 247 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
= 64 1131
imp 2113 89
imp 2112 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
= 2080 5
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2079 2124
imp 2078 2125
imp 2126 89
imp 2119 2127
imp 2128 89
imp 2129 89
imp 2098 2130
imp 2131 89
imp 2132 89
imp 2097 2133
imp 2134 89
imp 2135 1616
imp 2096 2136
all 2137
all 2138
all 2139
+ 1131 1
= 2141 51
imp 2142 89
all 2143
imp 2144 89
imp 2145 1125
v n15
* 5 2147
s 2148
+ 2149 1
= 2150 273
imp 2151 89
all 2152
imp 2153 89
+ 278 2148
= 127 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 266 2162
imp 1395 2163
all 2164
all 2165
imp 2166 1415
imp 2167 89
imp 2168 89
imp 247 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 1540
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
= 232 1131
imp 2183 89
all 2184
imp 2185 89
* 1131 1
= 2187 112
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 1550 2192
imp 2186 2193
imp 2194 89
imp 2182 2195
imp 2196 89
imp 2197 89
imp 1507 2198
imp 2199 89
imp 2200 89
imp 2146 2201
imp 2202 89
imp 2145 1051
imp 983 2163
all 2205
all 2206
imp 2207 1018
imp 2208 89
imp 2209 89
imp 247 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 1585
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
= 2187 5
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 1550 2228
imp 2186 2229
imp 2230 89
imp 2223 2231
imp 2232 89
imp 2233 89
imp 1569 2234
imp 2235 89
imp 2236 89
imp 2204 2237
imp 2238 89
imp 2239 1616
imp 2203 2240
all 2241
all 2242
all 2243
all 2244
spec 1623 127 1650
spec 2245 267 2246
spec 2140 5 2247
spec 2028 112 2248
spec 1896 1 2249
spec 1784 17 2250
mp 1720 2251 1650
mp 1691 2252 1650
mp 1694 1650 2253
intro 2254
gen 2255
mp 1693 1650 2256
intro 2257
dne 2258
mp 37 1650 2259
intro 2260
gen 2261
mp 1649 1650 2262
intro 2263
dne 2264
intro 2265
intro 2266
gen 2267
gen 2268
gen 2269
gen 2270
intro 2271
imp 1538 89
all 2273
imp 755 1809
all 2275
all 2276
imp 2277 849
imp 2278 89
imp 2279 89
imp 247 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
spec 907 267 1650
spec 2291 112 2292
spec 198 1 1650
= 0 1
imp 2295 89
imp 317 2296
spec 189 0 1650
spec 2297 1 2298
imp 1789 1506
imp 1652 1506
imp 1908 1809
all 2302
all 2303
imp 2304 1945
imp 2305 89
imp 2306 89
imp 247 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 1699
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
= 1837 127
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 1675 2325
imp 1835 2326
imp 2327 89
imp 2320 2328
imp 2329 89
imp 2330 89
imp 2301 2331
imp 2332 89
imp 2333 89
imp 2300 2334
imp 2335 89
imp 1901 1652
imp 1722 1652
= 169 1508
imp 2339 89
all 2340
imp 2341 89
imp 2342 1925
all 2343
all 2344
s 795
* 2346 5
s 2347
= 737 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 112
= 17 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
imp 2361 89
imp 2345 2362
imp 2363 89
imp 2364 89
imp 247 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 1740
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
= 1969 267
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 1746 2383
imp 1967 2384
imp 2385 89
imp 2378 2386
imp 2387 89
imp 2388 89
imp 2338 2389
imp 2390 89
imp 2391 89
imp 2337 2392
imp 2393 89
imp 2315 317
imp 2394 2395
imp 2033 1722
imp 1791 1722
= 169 1793
imp 2399 89
all 2400
imp 2401 89
imp 2402 2053
all 2403
all 2404
s 1131
* 2406 5
s 2407
= 737 2408
imp 2409 89
all 2410
imp 2411 89
* 1 2408
+ 2413 112
= 17 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2412 2419
imp 2420 89
imp 2421 89
imp 2405 2422
imp 2423 89
imp 2424 89
imp 247 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
= 1178 762
imp 2434 89
imp 2433 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
= 2080 17
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 1836 2445
imp 2078 2446
imp 2447 89
imp 2440 2448
imp 2449 89
imp 2450 89
imp 2398 2451
imp 2452 89
imp 2453 89
imp 2397 2454
imp 2455 89
imp 2373 317
imp 2456 2457
all 2458
imp 2145 1053
imp 1903 1053
imp 1130 2163
all 2462
all 2463
imp 2464 1166
imp 2465 89
imp 2466 89
imp 247 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
= 1178 795
imp 2476 89
imp 2475 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
= 2187 17
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 1968 2487
imp 2186 2488
imp 2489 89
imp 2482 2490
imp 2491 89
imp 2492 89
imp 2461 2493
imp 2494 89
imp 2495 89
imp 2460 2496
imp 2497 89
imp 2112 317
imp 2498 2499
all 2500
all 2501
+ 1508 1
= 2503 51
imp 2504 89
all 2505
imp 2506 89
imp 2507 1053
v n16
* 5 2509
s 2510
+ 2511 1
= 2512 273
imp 2513 89
all 2514
imp 2515 89
+ 278 2510
= 127 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2516 2522
imp 2523 89
imp 266 2524
imp 1130 2525
all 2526
all 2527
imp 2528 1166
imp 2529 89
imp 2530 89
imp 247 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 1180
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
= 232 1508
imp 2545 89
all 2546
imp 2547 89
* 1508 1
= 2549 17
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 1190 2554
imp 2548 2555
imp 2556 89
imp 2544 2557
imp 2558 89
imp 2559 89
imp 1126 2560
imp 2561 89
imp 2562 89
imp 2508 2563
imp 2564 89
imp 2218 317
imp 2565 2566
all 2567
all 2568
all 2569
spec 1213 584 1650
spec 2570 267 2571
spec 2502 127 2572
spec 2459 112 2573
spec 2396 1 2574
mp 2336 2575 1650
mp 1538 2576 1650
mp 317 2299 2577
= 1 5
refl 1
law 2580
subst 2579 1 0 1650 2581
mp 2295 2578 2582
intro 2583
mp 192 2294 2584
= 127 17
* 127 193
= 2587 220
* 267 193
* 112 193
= 2589 2590
= 267 112
imp 2591 2592
* 584 193
= 2594 221
= 584 5
imp 2595 2596
all 2597
spec 229 127 1650
spec 2598 17 2599
spec 2593 1 2600
= 1191 326
* 267 17
= 2603 1
* 5 127
* 17 267
= 2606 1
= 591 1
* 5 17
= 1 421
= 326 1030
spec 66 17 1650
spec 2611 5 2612
refl 69
law 2614
subst 2610 69 2609 2613 2615
* 17 112
= 1 2617
imp 1130 1809
all 2619
all 2620
imp 2621 1341
imp 2622 89
imp 2623 89
imp 247 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 1901 1125
imp 1722 1125
imp 1395 1925
all 2635
all 2636
imp 2637 1415
imp 2638 89
imp 2639 89
imp 247 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
= 1030 591
imp 2649 89
imp 2648 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 1746 1974
imp 1967 2656
imp 2657 89
imp 2655 2658
imp 2659 89
imp 2660 89
imp 2634 2661
imp 2662 89
imp 2663 89
imp 2633 2664
imp 2665 89
imp 2033 1506
imp 1791 1506
imp 1908 2053
all 2669
all 2670
imp 2671 1945
imp 2672 89
imp 2673 89
imp 247 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
= 1697 762
imp 2683 89
imp 2682 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
= 2080 127
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 1836 2694
imp 2078 2695
imp 2696 89
imp 2689 2697
imp 2698 89
imp 2699 89
imp 2668 2700
imp 2701 89
imp 2702 89
imp 2667 2703
imp 2704 89
imp 2648 2649
imp 2705 2706
imp 2145 1652
imp 1903 1652
imp 2342 2163
all 2710
all 2711
imp 2712 2362
imp 2713 89
imp 2714 89
imp 247 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 2477
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 2490
imp 2729 89
imp 2730 89
imp 2709 2731
imp 2732 89
imp 2733 89
imp 2708 2734
imp 2735 89
imp 2682 1870
imp 2736 2737
all 2738
imp 2035 1053
= 1178 1131
imp 2741 89
imp 2539 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2079 2554
imp 2548 2748
imp 2749 89
imp 2747 2750
imp 2751 89
imp 2752 89
imp 2740 2753
imp 2754 89
imp 2755 89
imp 2508 2756
imp 2757 89
imp 2218 2002
imp 2758 2759
all 2760
all 2761
+ 1793 1
= 2763 51
imp 2764 89
all 2765
imp 2766 89
imp 2767 1053
v n17
* 5 2769
s 2770
+ 2771 1
= 2772 273
imp 2773 89
all 2774
imp 2775 89
+ 278 2770
= 127 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2776 2782
imp 2783 89
imp 266 2784
imp 1130 2785
all 2786
all 2787
imp 2788 1166
imp 2789 89
imp 2790 89
imp 247 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 1180
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
= 232 1793
imp 2805 89
all 2806
imp 2807 89
* 1793 1
= 2809 17
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 1190 2814
imp 2808 2815
imp 2816 89
imp 2804 2817
imp 2818 89
imp 2819 89
imp 1126 2820
imp 2821 89
imp 2822 89
imp 2768 2823
imp 2824 89
imp 983 2525
all 2826
all 2827
imp 2828 1018
imp 2829 89
imp 2830 89
imp 247 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 1085
imp 2825 2840
all 2841
all 2842
all 2843
spec 1250 591 1650
spec 2844 584 2845
spec 2762 112 2846
spec 2739 17 2847
spec 2707 5 2848
mp 2666 2849 1650
imp 583 1925
all 2851
all 2852
+ 635 1
* 371 5
s 2855
= 2854 2856
imp 2857 89
all 2858
imp 2859 89
* 1 2856
+ 2861 267
= 17 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2860 2867
imp 2868 89
imp 2869 89
imp 2853 2870
imp 2871 89
imp 2872 89
imp 247 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2433 1826
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
= 2080 584
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 1836 2891
imp 2078 2892
imp 2893 89
imp 2886 2894
imp 2895 89
imp 2896 89
imp 2398 2897
imp 2898 89
imp 2899 89
imp 2397 2900
imp 2901 89
imp 2682 1871
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 1836 2124
imp 2078 2908
imp 2909 89
imp 2907 2910
imp 2911 89
imp 2912 89
imp 2668 2913
imp 2914 89
imp 2915 89
imp 2667 2916
imp 2917 89
= 584 127
imp 2918 2919
imp 2902 2920
imp 2145 1791
imp 1903 1791
= 169 1909
imp 2924 89
all 2925
imp 2926 89
imp 2927 2163
all 2928
all 2929
s 1508
* 2931 5
s 2932
= 737 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 112
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
imp 2946 89
imp 2930 2947
imp 2948 89
imp 2949 89
imp 247 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
* 1 591
= 2959 795
imp 2960 89
imp 2958 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
= 2187 591
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 1968 2971
imp 2186 2972
imp 2973 89
imp 2966 2974
imp 2975 89
imp 2976 89
imp 2923 2977
imp 2978 89
imp 2979 89
imp 2922 2980
imp 2981 89
imp 2218 2003
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 1968 2228
imp 2186 2988
imp 2989 89
imp 2987 2990
imp 2991 89
imp 2992 89
imp 1987 2993
imp 2994 89
imp 2995 89
imp 2204 2996
imp 2997 89
= 591 5
imp 2998 2999
imp 2982 3000
all 3001
imp 2507 1903
imp 2035 1903
= 169 2037
imp 3005 89
all 3006
imp 3007 89
imp 3008 2525
all 3009
all 3010
s 1793
* 3012 5
s 3013
= 737 3014
imp 3015 89
all 3016
imp 3017 89
* 1 3014
+ 3019 112
= 17 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3018 3025
imp 3026 89
imp 3027 89
imp 3011 3028
imp 3029 89
imp 3030 89
imp 247 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 2069
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
= 2549 112
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 2079 3049
imp 2548 3050
imp 3051 89
imp 3044 3052
imp 3053 89
imp 3054 89
imp 3004 3055
imp 3056 89
imp 3057 89
imp 3003 3058
imp 3059 89
imp 2507 1051
imp 2839 2114
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 2549 5
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 2079 3071
imp 2548 3072
imp 3073 89
imp 3066 3074
imp 3075 89
imp 3076 89
imp 2098 3077
imp 3078 89
imp 3079 89
imp 3061 3080
imp 3081 89
= 762 5
imp 3082 3083
imp 3060 3084
all 3085
all 3086
imp 2767 1125
= 1131 0
imp 3089 1125
imp 1395 2785
all 3091
all 3092
imp 3093 1415
imp 3094 89
imp 3095 89
imp 247 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
= 1030 1508
imp 3105 89
imp 3104 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3089 89
= 2809 112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3112 3117
imp 2808 3118
imp 3119 89
imp 3111 3120
imp 3121 89
imp 3122 89
imp 3090 3123
imp 3124 89
imp 3125 89
imp 3088 3126
imp 3127 89
imp 2767 1051
imp 3089 1051
imp 983 2785
all 3131
all 3132
imp 3133 1018
imp 3134 89
imp 3135 89
imp 247 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
= 64 1508
imp 3145 89
imp 3144 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
= 2809 5
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3112 3156
imp 2808 3157
imp 3158 89
imp 3151 3159
imp 3160 89
imp 3161 89
imp 3130 3162
imp 3163 89
imp 3164 89
imp 3129 3165
imp 3166 89
imp 3167 1607
imp 3128 3168
all 3169
all 3170
all 3171
+ 1909 1
= 3173 51
imp 3174 89
all 3175
imp 3176 89
imp 3177 1125
v n18
* 5 3179
s 3180
+ 3181 1
= 3182 273
imp 3183 89
all 3184
imp 3185 89
+ 278 3180
= 127 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 266 3194
imp 1395 3195
all 3196
all 3197
imp 3198 1415
imp 3199 89
imp 3200 89
imp 247 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 1540
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
= 232 1909
imp 3215 89
all 3216
imp 3217 89
* 1909 1
= 3219 112
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 1550 3224
imp 3218 3225
imp 3226 89
imp 3214 3227
imp 3228 89
imp 3229 89
imp 1507 3230
imp 3231 89
imp 3232 89
imp 3178 3233
imp 3234 89
imp 3177 1051
imp 983 3195
all 3237
all 3238
imp 3239 1018
imp 3240 89
imp 3241 89
imp 247 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 1585
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
= 3219 5
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 1550 3260
imp 3218 3261
imp 3262 89
imp 3255 3263
imp 3264 89
imp 3265 89
imp 1569 3266
imp 3267 89
imp 3268 89
imp 3236 3269
imp 3270 89
imp 3271 1607
imp 3235 3272
all 3273
all 3274
all 3275
all 3276
spec 1614 591 1650
spec 3277 584 3278
spec 3172 267 3279
spec 3087 127 3280
spec 3002 112 3281
spec 2921 17 3282
mp 2394 3283 1650
mp 2666 3284 1650
subst 2881 267 112 3285 1650
mp 2632 2850 3286
refl 2609
law 3288
subst 2618 2609 584 3287 3289
subst 2608 2609 69 2616 3290
= 634 1931
imp 3292 89
all 3293
imp 3294 89
+ 1936 127
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
imp 3303 89
imp 2304 3304
imp 3305 89
imp 3306 89
imp 247 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 2373 1739
imp 2902 3316
imp 2958 2477
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 2490
imp 3323 89
imp 3324 89
imp 2923 3325
imp 3326 89
imp 3327 89
imp 2922 3328
imp 3329 89
imp 2433 1870
imp 3330 3331
all 3332
spec 2762 267 2846
spec 3333 127 3334
spec 3317 5 3335
mp 2394 3336 1650
mp 3315 3337 1650
subst 2607 584 69 3291 3338
= 1191 1738
spec 66 127 1650
spec 3340 5 3341
subst 2604 2605 69 3339 3342
subst 2602 5 193 1650 3343
mp 2588 2601 3344
mp 2586 1650 3345
intro 3346
gen 3347
mp 196 2585 3348
intro 3349
dne 3350
mp 1607 1650 3351
intro 3352
gen 3353
mp 2274 2293 3354
intro 3355
dne 3356
intro 3357
intro 3358
gen 3359
gen 3360
gen 3361
gen 3362
gen 3363
gen 3364
mp 1624 2272 3365
intro 3366
imp 1504 89
= 25 127
imp 3369 89
all 3370
imp 3371 89
= 1119 5
imp 3373 89
all 3374
imp 3375 89
= 8 267
imp 3377 89
all 3378
imp 3379 89
imp 3380 1782
imp 3376 3381
spec 214 112 1650
spec 3382 5 3383
= 59 584
imp 3385 89
all 3386
imp 3387 89
imp 1538 3388
all 3389
imp 3390 1432
imp 1432 3390
imp 3392 89
imp 3391 3393
imp 1583 1584
all 3395
imp 2621 1166
imp 3397 89
imp 3398 89
imp 247 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
= 64 584
imp 3407 3408
all 3409
= 59 591
imp 3411 89
all 3412
imp 3413 89
imp 2315 3414
all 3415
= 1119 112
imp 3417 89
all 3418
imp 3419 89
imp 3416 3420
imp 3420 3416
imp 3422 89
imp 3421 3423
imp 3424 89
imp 1881 3425
imp 3410 3426
imp 1675 3427
imp 1835 3428
imp 2001 1764
all 3430
= 59 762
imp 3432 89
all 3433
imp 3434 89
imp 2373 3435
all 3436
= 1500 17
imp 3438 89
all 3439
imp 3440 89
imp 3437 3441
imp 3441 3437
imp 3443 89
imp 3442 3444
imp 3445 89
imp 2013 3446
imp 3431 3447
imp 1746 3448
imp 1967 3449
all 3450
imp 2112 1085
all 3452
imp 2433 569
all 3454
= 1785 17
imp 3456 89
all 3457
imp 3458 89
imp 3455 3459
imp 3459 3455
imp 3461 89
imp 3460 3462
imp 3463 89
imp 2124 3464
imp 3453 3465
imp 1096 3466
imp 2078 3467
all 3468
all 3469
imp 2218 1085
all 3471
imp 2177 569
all 3473
imp 3474 1432
imp 1432 3474
imp 3476 89
imp 3475 3477
imp 3478 89
imp 2228 3479
imp 3472 3480
imp 1096 3481
imp 2186 3482
all 3483
all 3484
all 3485
spec 1445 267 1650
spec 3486 112 3487
spec 3470 127 3488
spec 3451 5 3489
spec 3429 1 3490
= 1785 5
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
= 7 591
imp 3497 89
all 3498
imp 3499 89
imp 3496 3500
spec 631 267 1650
spec 3501 51 3502
mp 3368 3503 1650
mp 1549 3491 3504
mp 1550 3505 1650
imp 1789 1053
imp 1652 1053
imp 3408 89
imp 3407 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 1675 1881
imp 1835 3515
imp 3516 89
imp 3514 3517
imp 3518 89
imp 3519 89
imp 3508 3520
imp 3521 89
imp 3522 89
imp 3507 3523
imp 3524 89
imp 3525 3410
imp 2001 1765
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 1746 2013
imp 1967 3532
imp 3533 89
imp 3531 3534
imp 3535 89
imp 3536 89
imp 1763 3537
imp 3538 89
imp 3539 89
imp 1986 3540
imp 3541 89
imp 3542 3431
all 3543
imp 2112 1086
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 1096 2124
imp 2078 3550
imp 3551 89
imp 3549 3552
imp 3553 89
imp 3554 89
imp 1054 3555
imp 3556 89
imp 3557 89
imp 2097 3558
imp 3559 89
imp 3560 3453
all 3561
all 3562
spec 1451 267 1650
spec 3563 127 3564
spec 3544 5 3565
spec 3526 1 3566
mp 1606 3567 1650
mp 3396 3506 3568
imp 3525 3516
imp 3542 3533
all 3571
imp 3560 3551
all 3573
all 3574
spec 1456 267 1650
spec 3575 127 3576
spec 3572 5 3577
spec 3570 1 3578
mp 1606 3579 1650
mp 1549 3580 3504
mp 1550 3581 1650
mp 1595 3569 3582
mp 3391 1650 1650
intro 3584
intro 3585
mp 3394 3583 3586
intro 3587
dne 3588
imp 2315 3509
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 3517
imp 3595 89
imp 3596 89
imp 2301 3597
imp 3598 89
imp 3599 89
imp 2300 3600
imp 3601 89
imp 3602 3416
imp 2001 3435
all 3604
imp 3542 3605
all 3606
imp 2112 569
all 3608
imp 3560 3609
all 3610
all 3611
spec 1463 267 1650
spec 3612 127 3613
spec 3607 112 3614
spec 3603 17 3615
mp 1567 3616 1650
mp 3390 3589 3617
mp 1432 3384 3618
imp 1583 3388
all 3620
imp 3621 3372
imp 3372 3621
imp 3623 89
imp 3622 3624
imp 1538 1539
all 3626
imp 2315 3408
all 3628
imp 3407 3414
all 3630
= 113 267
imp 3632 89
all 3633
imp 3634 89
imp 3631 3635
imp 3635 3631
imp 3637 89
imp 3636 3638
imp 3639 89
imp 1881 3640
imp 3629 3641
imp 1675 3642
imp 1835 3643
imp 2648 3435
all 3645
imp 3646 1432
imp 1432 3646
imp 3648 89
imp 3647 3649
imp 3650 89
imp 2013 3651
imp 3431 3652
imp 1746 3653
imp 1967 3654
all 3655
imp 2682 569
all 3657
= 1119 17
imp 3659 89
all 3660
imp 3661 89
imp 3658 3662
imp 3662 3658
imp 3664 89
imp 3663 3665
imp 3666 89
imp 2124 3667
imp 3453 3668
imp 1096 3669
imp 2078 3670
all 3671
all 3672
spec 3486 5 3487
spec 3673 127 3674
spec 3656 112 3675
spec 3644 17 3676
mp 1549 3677 3504
mp 1550 3678 1650
imp 3602 3629
spec 3544 112 3565
spec 3680 17 3681
mp 1567 3682 1650
mp 3627 3679 3683
imp 3602 3516
spec 3572 112 3577
spec 3685 17 3686
mp 1567 3687 1650
mp 1549 3688 3504
mp 1550 3689 1650
mp 1556 3684 3690
mp 3622 1650 1650
intro 3692
intro 3693
mp 3625 3691 3694
intro 3695
dne 3696
imp 3525 3631
spec 3607 5 3614
spec 3698 1 3699
mp 1606 3700 1650
mp 3621 3697 3701
mp 3372 3619 3702
mp 1607 1650 3703
intro 3704
= 1 17
imp 1583 1473
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 1483 1595
imp 1549 3712
imp 3713 89
imp 3711 3714
imp 3715 89
imp 3716 89
imp 1471 3717
imp 3718 89
imp 3719 89
imp 1568 3720
imp 3721 89
imp 1470 1053
imp 3407 1473
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 1483 1881
imp 1835 3729
imp 3730 89
imp 3728 3731
imp 3732 89
imp 3733 89
imp 3723 3734
imp 3735 89
imp 3736 89
imp 3507 3737
imp 3738 89
imp 3739 1053
imp 2001 1473
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 1483 2013
imp 1967 3746
imp 3747 89
imp 3745 3748
imp 3749 89
imp 3750 89
imp 1471 3751
imp 3752 89
imp 3753 89
imp 1986 3754
imp 3755 89
imp 3756 1051
all 3757
spec 1498 267 1650
spec 3758 5 3759
spec 3740 1 3760
imp 191 1053
= 1178 5
imp 3763 89
imp 3407 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
= 1837 17
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 192 3774
imp 1835 3775
imp 3776 89
imp 3769 3777
imp 3778 89
imp 3779 89
imp 3762 3780
imp 3781 89
imp 3782 89
imp 3507 3783
imp 3784 89
subst 3785 127 0 1650 1650
mp 3722 3761 3786
refl 5
law 3788
subst 3706 5 0 3787 3789
imp 1470 1125
= 1030 0
imp 3792 89
imp 1538 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 1483 1556
imp 1549 3799
imp 3800 89
imp 3798 3801
imp 3802 89
imp 3803 89
imp 3791 3804
imp 3805 89
imp 3806 89
imp 1505 3807
imp 3808 89
imp 1470 1506
imp 2315 1473
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 3731
imp 3816 89
imp 3817 89
imp 3810 3818
imp 3819 89
imp 3820 89
imp 2300 3821
imp 3822 89
imp 3823 1506
spec 3758 112 3759
spec 3824 17 3825
imp 191 1506
= 1697 5
imp 3828 89
imp 2315 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 192 2325
imp 1835 3835
imp 3836 89
imp 3834 3837
imp 3838 89
imp 3839 89
imp 3827 3840
imp 3841 89
imp 3842 89
imp 2300 3843
imp 3844 89
subst 3845 127 0 1650 1650
mp 3809 3826 3846
subst 1782 0 5 3790 3847
mp 1607 1650 3848
intro 3849
mp 1550 3705 3850
intro 3851
dne 3852
mp 1607 1650 3853
intro 3854
imp 3525 3507
imp 3542 1986
all 3857
imp 3560 2097
all 3859
all 3860
spec 1117 267 1650
spec 3861 127 3862
spec 3858 5 3863
spec 3856 1 3864
mp 1606 3865 1650
mp 1504 3866 1650
subst 3706 5 0 3867 3789
imp 3602 2300
spec 3858 112 3863
spec 3869 17 3870
mp 1567 3871 1650
mp 1504 3872 1650
subst 1782 0 5 3868 3873
mp 1607 1650 3874
intro 3875
mp 3368 3855 3876
intro 3877
dne 3878
intro 3879
intro 3880
gen 3881
gen 3882
gen 3883
gen 3884
gen 3885
gen 3886
mp 1615 3367 3887
intro 3888
refl 0
law 3890
mp 1470 1650 3891
intro 3892
mp 1486 1650 1650
intro 3894
intro 3895
mp 1488 1650 3896
intro 3897
dne 3898
mp 1486 3893 3899
intro 3900
mp 1478 1650 1650
intro 3902
intro 3903
mp 1488 1650 3904
intro 3905
dne 3906
mp 1478 3901 3907
intro 3908
mp 1489 1650 1650
intro 3910
intro 3911
mp 1491 1650 3912
intro 3913
dne 3914
mp 1489 3909 3915
intro 3916
mp 1471 1650 1650
intro 3918
intro 3919
mp 1491 1650 3920
intro 3921
dne 3922
mp 1471 3917 3923
intro 3924
mp 1492 1650 1650
intro 3926
intro 3927
mp 1494 1650 3928
intro 3929
dne 3930
mp 1492 3925 3931
intro 3932
mp 1469 1650 1650
intro 3934
intro 3935
mp 1494 1650 3936
intro 3937
dne 3938
mp 1469 3933 3939
intro 3940
mp 1495 3941 1650
intro 3942
gen 3943
gen 3944
gen 3945
mp 1499 3889 3946
intro 3947
spec 567 5 1650
imp 1177 1179
imp 1567 3950
= 1178 584
imp 3952 89
imp 2315 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 1675 3774
imp 1835 3959
imp 3960 89
imp 3958 3961
imp 3962 89
imp 3963 89
imp 2301 3964
imp 3965 89
imp 3966 89
imp 2300 3967
imp 3968 89
imp 1538 1584
imp 3969 3970
all 3971
imp 1901 1053
imp 1130 1925
all 3974
all 3975
imp 3976 1166
imp 3977 89
imp 3978 89
imp 247 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
= 1178 591
imp 3988 89
imp 3987 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
= 1969 17
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 1746 3999
imp 1967 4000
imp 4001 89
imp 3994 4002
imp 4003 89
imp 4004 89
imp 1723 4005
imp 4006 89
imp 4007 89
imp 3973 4008
imp 4009 89
imp 1869 3408
imp 4010 4011
all 4012
all 4013
imp 2033 1053
imp 1130 2053
all 4016
all 4017
imp 4018 1166
imp 4019 89
imp 4020 89
imp 247 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 1180
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 1190 2445
imp 2078 4035
imp 4036 89
imp 4034 4037
imp 4038 89
imp 4039 89
imp 1126 4040
imp 4041 89
imp 4042 89
imp 4015 4043
imp 4044 89
imp 2001 1085
imp 4045 4046
all 4047
all 4048
all 4049
spec 1250 127 1650
spec 4050 112 4051
spec 4014 17 4052
spec 3972 5 4053
spec 3951 1 4054
mp 1207 4055 1650
mp 1084 4056 1650
mp 1085 3949 4057
intro 4058
intro 4059
gen 4060
intro 4061
gen 4062
gen 4063
gen 4064
gen 4065
mp 1464 3948 4066
intro 4067
mp 1095 1650 1650
mp 1096 4069 1650
intro 4070
mp 1104 1650 1650
intro 4072
intro 4073
mp 1106 1650 4074
intro 4075
dne 4076
mp 1104 4071 4077
intro 4078
mp 1091 1650 1650
intro 4080
intro 4081
mp 1106 1650 4082
intro 4083
dne 4084
mp 1091 4079 4085
intro 4086
mp 1107 1650 1650
intro 4088
intro 4089
mp 1109 1650 4090
intro 4091
dne 4092
mp 1107 4087 4093
intro 4094
mp 1054 1650 1650
intro 4096
intro 4097
mp 1109 1650 4098
intro 4099
dne 4100
mp 1054 4095 4101
intro 4102
mp 1110 1650 1650
intro 4104
intro 4105
mp 1112 1650 4106
intro 4107
dne 4108
mp 1110 4103 4109
intro 4110
mp 1052 1650 1650
intro 4112
intro 4113
mp 1112 1650 4114
intro 4115
dne 4116
mp 1052 4111 4117
intro 4118
mp 1113 4119 1650
intro 4120
intro 4121
intro 4122
gen 4123
gen 4124
gen 4125
gen 4126
mp 1457 4068 4127
intro 4128
intro 4057
gen 4130
intro 4131
gen 4132
gen 4133
gen 4134
gen 4135
mp 1452 4129 4136
intro 4137
imp 1384 89
all 4139
imp 755 1524
all 4141
all 4142
imp 4143 849
imp 4144 89
imp 4145 89
imp 247 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
spec 907 127 1650
spec 4157 5 4158
imp 1908 1524
all 4160
all 4161
imp 4162 1945
imp 4163 89
imp 4164 89
imp 247 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
spec 2291 127 2292
= 2609 127
* 17 591
* 4178 1
= 4179 267
imp 4180 89
all 4181
imp 4182 89
= 1837 112
imp 4184 89
all 4185
imp 4186 89
= 4179 2617
imp 4188 89
all 4189
imp 4190 89
imp 1051 89
* 112 762
* 4193 1
= 4194 148
imp 4195 89
all 4196
imp 4197 89
imp 4198 2012
imp 1096 4199
* 146 1
* 127 5
= 4201 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 1255
imp 1190 4207
all 4208
spec 1369 5 1650
spec 4209 584 4210
spec 4200 17 4211
subst 3706 5 0 1650 3789
spec 49 17 1650
subst 3792 0 5 4213 4214
subst 2618 2609 127 1650 3289
subst 1893 2609 0 4215 4216
mp 1506 1650 4217
intro 4218
mp 4192 4212 4219
= 4194 5
imp 4221 89
all 4222
imp 4223 89
subst 4224 127 2609 4216 1650
mp 4191 4220 4225
mp 4187 1650 4226
intro 4227
= 4179 5
imp 4229 89
all 4230
imp 4231 89
= 4194 17
imp 4233 89
all 4234
imp 4235 89
imp 1255 4224
imp 4236 4237
* 127 795
* 4239 1
= 4240 17
imp 4241 89
all 4242
imp 4243 89
= 4240 5
imp 4245 89
all 4246
imp 4247 89
imp 1255 4248
imp 4244 4249
all 4250
spec 1263 909 1650
spec 4251 1 4252
spec 4238 127 4253
= 169 1929
imp 4255 89
all 4256
imp 4257 89
imp 4258 1524
all 4259
all 4260
s 4239
+ 4262 1
s 861
* 4264 5
s 4265
= 4263 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 4239
= 17 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
imp 4279 89
imp 4261 4280
imp 4281 89
imp 4282 89
imp 247 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
= 634 584
imp 4292 89
all 4293
imp 4294 89
= 2854 591
imp 4296 89
all 4297
imp 4298 89
= 169 2346
imp 4300 89
all 4301
imp 4302 89
imp 4303 1809
all 4304
all 4305
* 267 1131
s 4307
+ 4308 1
s 1399
* 4310 5
s 4311
= 4309 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 4307
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
imp 4325 89
imp 4306 4326
imp 4327 89
imp 4328 89
imp 247 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 2342 1809
all 4338
all 4339
imp 4340 2362
imp 4341 89
imp 4342 89
imp 247 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 4224
imp 4337 4352
imp 4299 4353
+ 861 1
= 4355 762
imp 4356 89
all 4357
imp 4358 89
= 169 2406
imp 4360 89
all 4361
imp 4362 89
imp 4363 1925
all 4364
all 4365
s 1929
* 4367 5
s 4368
= 634 4369
imp 4370 89
all 4371
imp 4372 89
* 1 4369
+ 4374 127
= 17 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4373 4380
imp 4381 89
imp 4382 89
imp 4366 4383
imp 4384 89
imp 4385 89
imp 247 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 2402 1925
all 4395
all 4396
imp 4397 2422
imp 4398 89
imp 4399 89
imp 247 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 1255
imp 4394 4409
imp 4359 4410
all 4411
+ 1399 1
= 4413 112
imp 4414 89
all 4415
imp 4416 89
= 169 2931
imp 4418 89
all 4419
imp 4420 89
imp 4421 2053
all 4422
all 4423
s 2346
* 4425 5
s 4426
= 634 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 127
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 89
imp 4424 4441
imp 4442 89
imp 4443 89
imp 247 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 2112 1255
imp 4452 4453
imp 4417 4454
all 4455
all 4456
imp 2464 1341
imp 4458 89
imp 4459 89
imp 247 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 2218 1255
imp 4468 4469
imp 132 4470
all 4471
all 4472
all 4473
spec 1359 584 1650
spec 4474 371 4475
spec 4457 267 4476
spec 4412 909 4477
spec 4354 1 4478
= 1500 127
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
spec 3501 112 3502
mp 4484 4485 1650
mp 4295 4479 4486
imp 1726 1341
imp 4488 89
imp 4489 89
imp 247 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
* 112 1131
s 4499
+ 4500 1
= 4501 4312
imp 4502 89
all 4503
imp 4504 89
+ 4317 4499
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 4306 4514
imp 4515 89
imp 4516 89
imp 247 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 1823 4525
imp 755 1925
all 4527
all 4528
imp 4529 849
imp 4530 89
imp 4531 89
imp 247 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 865 1925
all 4541
all 4542
* 112 1508
s 4544
+ 4545 1
= 4546 874
imp 4547 89
all 4548
imp 4549 89
+ 879 4544
= 17 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4550 4556
imp 4557 89
imp 4558 89
imp 4543 4559
imp 4560 89
imp 4561 89
imp 247 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4540 4570
all 4571
spec 902 584 1650
spec 4572 112 4573
spec 4526 5 4574
mp 4498 4575 1650
mp 4291 4487 4576
mp 4173 4577 1650
mp 4232 4254 4578
imp 4351 3388
spec 4580 1 1650
mp 4173 4581 1650
mp 440 4579 4582
mp 4183 4228 4583
intro 4584
imp 1823 1539
spec 4586 5 1650
mp 4498 4587 1650
mp 4177 4585 4588
mp 89 1650 4589
intro 4590
gen 4591
mp 4175 4176 4592
intro 4593
dne 4594
mp 89 1650 4595
intro 4596
gen 4597
mp 4140 4159 4598
intro 4599
dne 4600
intro 4601
dne 4602
intro 4603
mp 1433 1650 4604
imp 1737 89
all 4606
spec 2291 17 2292
= 70 267
imp 4609 89
all 4610
imp 4611 89
= 1097 17
imp 4613 89
all 4614
imp 4615 89
imp 1255 1101
imp 4616 4617
all 4618
spec 1263 5 1650
spec 4619 1 4620
spec 1261 127 4621
imp 4162 3304
imp 4623 89
imp 4624 89
imp 247 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
= 1785 267
imp 4634 89
all 4635
imp 4636 89
= 2854 2348
imp 4638 89
all 4639
imp 4640 89
+ 2353 267
= 17 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4641 4647
imp 4648 89
imp 4649 89
imp 4340 4650
imp 4651 89
imp 4652 89
imp 247 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 1823 1259
imp 4661 4662
imp 4637 4663
= 1897 584
imp 4665 89
all 4666
imp 4667 89
= 634 2408
imp 4669 89
all 4670
imp 4671 89
+ 2413 127
= 17 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4672 4678
imp 4679 89
imp 4680 89
imp 4397 4681
imp 4682 89
imp 4683 89
imp 247 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 1956 1255
imp 4692 4693
imp 4668 4694
all 4695
= 2029 112
imp 4697 89
all 4698
imp 4699 89
imp 2927 2053
all 4701
all 4702
= 634 2933
imp 4704 89
all 4705
imp 4706 89
+ 2938 127
= 17 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4707 4713
imp 4714 89
imp 4715 89
imp 4703 4716
imp 4717 89
imp 4718 89
imp 247 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 4453
imp 4700 4728
all 4729
all 4730
spec 4474 267 4475
spec 4731 112 4732
spec 4696 5 4733
spec 4664 1 4734
mp 4483 4735 1650
mp 4633 4736 1650
mp 1737 4737 1650
mp 1255 4622 4738
spec 438 17 1650
spec 4586 1 1650
mp 1737 4741 1650
mp 1179 4740 4742
intro 4743
mp 440 4739 4744
mp 4612 1650 4745
intro 4746
gen 4747
mp 4607 4608 4748
intro 4749
dne 4750
intro 4751
gen 4752
intro 4753
mp 1434 4605 4754
intro 4755
intro 4756
intro 4757
intro 4758
intro 4759
gen 4760
gen 4761
gen 4762
gen 4763
gen 4764
mp 1446 4138 4765
intro 4766
spec 328 1 1650
= 127 193
imp 4769 89
all 4770
spec 198 112 1650
mp 1190 4772 1650
= 148 17
* 148 193
= 4775 220
* 146 193
= 4777 2590
= 146 112
imp 4778 4779
* 1287 193
= 4781 221
= 1287 5
imp 4782 4783
all 4784
spec 229 148 1650
spec 4785 17 4786
spec 4780 1 4787
= 4201 326
* 146 267
= 4790 1
* 127 112
* 4792 5
* 17 127
* 267 127
* 4795 17
= 4796 1
spec 3340 17 3341
subst 4797 146 4794 4798 1650
* 112 127
* 5 4800
= 1 4796
* 4800 5
* 127 267
* 4804 17
= 4805 1
* 112 2605
* 127 2606
= 4808 1
* 5 112
* 4810 127
* 4794 1
* 17 1097
= 4812 4813
* 148 1
* 112 59
= 4815 4816
all 4817
spec 86 5 1650
spec 4818 112 4819
spec 4814 127 4820
* 148 127
= 4790 1738
= 1097 1697
spec 66 112 1650
spec 4824 5 4825
refl 4822
law 4827
subst 4823 148 4810 4826 4828
= 1 4790
* 127 70
= 4201 4831
* 267 5
* 4833 1
* 267 59
= 4834 4835
all 4836
spec 86 112 1650
spec 4837 5 4838
spec 4832 127 4839
subst 4830 4822 4807 4840 4828
subst 4809 4822 4811 4829 4841
subst 4809 4811 4801 4821 4842
* 112 4202
* 127 2603
= 4845 1097
refl 4844
law 4847
subst 4846 4202 2605 3342 4848
* 4804 1
* 127 1191
= 4850 4851
spec 4837 127 4838
spec 4852 5 4853
subst 4806 4844 4807 4849 4854
subst 4806 4807 4801 4843 4855
= 4796 1178
spec 3340 112 3341
refl 4793
law 4859
subst 4857 4792 4800 4858 4860
subst 4797 4803 4801 4856 4861
subst 4802 4793 4801 4862 4860
subst 4791 4811 4801 4821 4829
subst 4791 4801 4793 4863 4864
subst 4791 4793 4794 4799 4865
subst 4789 127 193 1650 4866
mp 4776 4788 4867
mp 4774 1650 4868
intro 4869
gen 4870
mp 4771 4773 4871
intro 4872
dne 4873
mp 1252 4768 4874
intro 4875
mp 330 1650 4876
intro 4877
gen 4878
mp 1364 1650 4879
intro 4880
dne 4881
intro 4882
intro 4883
gen 4884
gen 4885
gen 4886
mp 1370 4767 4887
intro 4888
spec 2291 1 2292
= 2854 1401
imp 4891 89
all 4892
imp 4893 89
+ 1406 267
= 17 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4894 4900
imp 4901 89
imp 4902 89
imp 1527 4903
imp 4904 89
imp 4905 89
imp 247 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
* 584 112
s 4915
+ 4916 1
= 4917 1401
imp 4918 89
all 4919
imp 4920 89
+ 1406 4915
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 4929 89
imp 1527 4930
imp 4931 89
imp 4932 89
imp 247 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
* 591 127
s 4942
+ 4943 1
= 4944 1931
imp 4945 89
all 4946
imp 4947 89
+ 1936 4942
= 17 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4948 4954
imp 4955 89
imp 4956 89
imp 2304 4957
imp 4958 89
imp 4959 89
imp 247 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
= 4202 1
imp 2315 4969
imp 4968 4970
= 634 2348
imp 4972 89
all 4973
imp 4974 89
+ 2353 127
= 17 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4975 4981
imp 4982 89
imp 4983 89
imp 2345 4984
imp 4985 89
imp 4986 89
imp 247 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 2373 104
imp 4995 4996
all 4997
imp 2101 1227
imp 4999 89
imp 5000 89
imp 247 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 2112 104
imp 5009 5010
all 5011
all 5012
spec 1243 584 1650
spec 5013 127 5014
spec 4998 326 5015
spec 4971 17 5016
imp 583 1809
all 5018
all 5019
= 4944 2856
imp 5021 89
all 5022
imp 5023 89
+ 2861 4942
= 17 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
imp 5032 89
imp 5020 5033
imp 5034 89
imp 5035 89
imp 247 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
+ 1508 591
= 169 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 1809
all 5050
all 5051
* 591 112
s 5053
+ 5054 1
+ 795 267
s 5056
* 5057 5
s 5058
= 5055 5059
imp 5060 89
all 5061
imp 5062 89
* 1 5059
+ 5064 5053
= 17 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
imp 5072 89
imp 5052 5073
imp 5074 89
imp 5075 89
imp 247 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 1869 5084
+ 1793 584
= 169 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 1925
all 5091
all 5092
* 762 112
s 5094
+ 5095 1
+ 1131 127
s 5097
* 5098 5
s 5099
= 5096 5100
imp 5101 89
all 5102
imp 5103 89
* 1 5100
+ 5105 5094
= 17 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5104 5111
imp 5112 89
imp 5113 89
imp 5093 5114
imp 5115 89
imp 5116 89
imp 247 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 4540 5125
all 5126
= 4355 1931
imp 5128 89
all 5129
imp 5130 89
+ 1936 584
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 5139 89
imp 4162 5140
imp 5141 89
imp 5142 89
imp 247 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 755 2053
all 5152
all 5153
imp 5154 849
imp 5155 89
imp 5156 89
imp 247 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
+ 1909 584
= 169 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 2053
all 5171
all 5172
+ 1508 127
s 5174
* 5175 5
s 5176
= 1289 5177
imp 5178 89
all 5179
imp 5180 89
* 1 5177
+ 5182 1287
= 17 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5181 5188
imp 5189 89
imp 5190 89
imp 5173 5191
imp 5192 89
imp 5193 89
imp 247 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5165 5202
all 5203
all 5204
imp 4351 5205
imp 755 2163
all 5207
all 5208
imp 5209 849
imp 5210 89
imp 5211 89
imp 247 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 1283 2163
all 5221
all 5222
imp 5223 1307
imp 5224 89
imp 5225 89
imp 247 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5220 5234
all 5235
all 5236
imp 4540 5237
all 5238
spec 1324 584 1650
spec 5239 267 5240
spec 5206 112 5241
mp 5151 5242 1650
spec 5127 5 5243
spec 5085 1 5244
mp 4154 5245 1650
subst 5044 547 127 1650 5246
mp 4941 5017 5247
mp 4914 5248 1650
= 326 326
= 1097 4202
imp 5251 89
spec 5252 1 1650
refl 326
law 5254
mp 5250 5253 5255
intro 5256
subst 1390 326 17 5249 5257
mp 1635 1650 5258
intro 5259
gen 5260
mp 4156 4890 5261
intro 5262
dne 5263
mp 330 1650 5264
intro 5265
gen 5266
mp 131 1650 5267
intro 5268
dne 5269
intro 5270
intro 5271
intro 5272
gen 5273
gen 5274
gen 5275
gen 5276
gen 5277
mp 1360 4889 5278
intro 5279
imp 865 1070
all 5281
all 5282
imp 5283 968
imp 5284 89
imp 5285 89
imp 247 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
+ 762 861
= 169 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 1070
all 5300
all 5301
+ 584 633
s 5303
* 5304 5
s 5305
= 1289 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 1287
= 17 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
imp 5319 89
imp 5302 5320
imp 5321 89
imp 5322 89
imp 247 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5294 5331
all 5332
imp 1320 5333
all 5334
imp 251 999
all 5336
all 5337
imp 5338 940
imp 5339 89
imp 5340 89
imp 247 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
+ 591 0
= 169 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 999
all 5355
all 5356
s 4792
+ 5358 1
+ 267 0
s 5360
* 5361 5
s 5362
= 5359 5363
imp 5364 89
all 5365
imp 5366 89
* 1 5363
+ 5368 4792
= 17 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5367 5374
imp 5375 89
imp 5376 89
imp 5357 5377
imp 5378 89
imp 5379 89
imp 247 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5349 5388
all 5389
ind 1320
+ 762 0
= 169 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 1070
all 5397
all 5398
+ 584 0
s 5400
* 5401 5
s 5402
= 737 5403
imp 5404 89
all 5405
imp 5406 89
* 1 5403
+ 5408 112
= 17 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5407 5414
imp 5415 89
imp 5416 89
imp 5399 5417
imp 5418 89
imp 5419 89
imp 247 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
= 1 69
= 70 17
imp 251 1070
all 5431
all 5432
imp 5433 940
imp 5434 89
imp 5435 89
imp 247 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 952
spec 954 112 1650
spec 5445 1 5446
mp 5349 5447 1650
subst 2579 1 51 5448 2581
spec 53 5 1650
subst 5430 51 1 5449 5450
refl 59
law 5452
subst 5429 59 5 5451 5453
imp 583 1070
all 5455
all 5456
imp 5457 2870
imp 5458 89
imp 5459 89
imp 247 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
+ 17 0
+ 112 0
= 1 5470
add0 17
law 5472
refl 5469
law 5474
subst 5471 5469 17 5473 5475
subst 5468 17 5469 5476 1650
subst 5428 5 59 5454 5477
intro 5478
gen 5479
mp 5390 5391 5480
= 5 1738
imp 5482 89
imp 1384 5483
imp 5484 89
imp 5485 89
all 5486
= 169 1399
imp 5488 89
all 5489
imp 5490 89
imp 5491 1147
all 5492
all 5493
s 635
* 5495 5
s 5496
= 737 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 112
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
imp 5510 89
imp 5494 5511
imp 5512 89
imp 5513 89
imp 247 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
= 5 1824
imp 5523 89
imp 1737 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5522 5529
imp 865 1524
all 5531
all 5532
imp 5533 968
imp 5534 89
imp 5535 89
imp 247 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
= 5 2959
imp 5545 89
imp 1869 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5544 5551
all 5552
spec 1040 127 1650
spec 5553 5 5554
spec 5530 1 5555
mp 5294 5556 1650
+ 795 1399
= 169 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 1147
all 5563
all 5564
* 584 127
s 5566
+ 5567 1
+ 591 635
s 5569
* 5570 5
s 5571
= 5568 5572
imp 5573 89
all 5574
imp 5575 89
* 1 5572
+ 5577 5566
= 17 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
imp 5585 89
imp 5565 5586
imp 5587 89
imp 5588 89
imp 247 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
+ 1131 1929
= 169 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 1524
all 5603
all 5604
s 5295
* 5606 5
s 5607
= 737 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 112
= 17 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
imp 5621 89
imp 5605 5622
imp 5623 89
imp 5624 89
imp 247 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
* 326 267
* 4202 584
= 5635 1
* 112 1738
* 127 909
= 5638 1097
subst 3706 5 1738 1650 3789
refl 5637
law 5641
subst 5639 1738 5 5640 5642
* 1 869
= 1 5638
= 5638 1
* 1030 267
* 2605 1
* 5 1097
= 5648 5649
spec 86 1 1650
spec 85 112 5651
spec 5650 267 5652
= 5635 1824
spec 4824 1 4825
refl 5634
law 5656
subst 5654 326 1030 5655 5657
= 1 5635
* 4202 1
* 127 59
= 5660 5661
spec 4837 1 4838
spec 5662 267 5663
subst 5659 5634 5637 5664 5657
subst 5646 5634 5647 5658 5665
subst 5646 5647 5644 5653 5666
subst 5645 5637 5644 5667 5642
subst 5636 5647 5644 5653 5658
subst 5636 5644 5637 5668 5669
subst 5636 5637 148 5643 5670
imp 583 1524
all 5672
all 5673
* 4942 795
s 5675
+ 5676 1
= 5677 2856
imp 5678 89
all 5679
imp 5680 89
+ 2861 5675
= 17 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5681 5687
imp 5688 89
imp 5689 89
imp 5674 5690
imp 5691 89
imp 5692 89
imp 247 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
s 133
+ 127 168
+ 267 112
s 5704
= 5705 1
+ 17 127
+ 51 5707
+ 267 371
= 1 5709
= 5709 1
+ 51 17
+ 127 5712
+ 51 112
+ 267 5714
= 5715 1
+ 51 133
+ 51 5704
= 5718 304
+ 1 267
= 1119 5720
spec 15 127 1650
spec 5721 17 5722
refl 5717
law 5724
subst 5719 133 5707 5723 5725
+ 267 304
+ 51 1119
= 5727 5728
+ 584 8
+ 5 1500
= 5730 5731
all 5732
spec 34 127 1650
spec 5733 51 5734
spec 5729 17 5735
subst 5716 5717 5708 5726 5736
= 5709 1119
= 371 1
+ 17 51
+ 1 112
= 113 5741
spec 15 17 1650
spec 5742 51 5743
+ 112 51
= 1 5745
= 5745 1
s 5469
s 5470
= 5749 193
refl 5748
law 5751
subst 5750 5469 17 5473 5752
addS 17 0
law 5754
subst 5747 5748 168 5753 5755
refl 5740
law 5757
subst 5746 5740 168 5756 5758
subst 5739 5740 5712 5744 5759
refl 5703
law 5761
subst 5738 168 5712 5760 5762
subst 5711 5713 5708 5737 5763
subst 5710 5703 5708 5764 5762
+ 5707 51
+ 112 267
+ 5767 51
= 5768 1
+ 51 127
+ 17 5770
+ 112 304
+ 51 113
= 5772 5773
+ 127 8
+ 5 128
= 5775 5776
all 5777
spec 34 17 1650
spec 5778 51 5779
spec 5774 127 5780
+ 127 51
+ 17 5782
+ 267 51
+ 112 5784
= 5785 113
spec 5721 51 5722
refl 5783
law 5788
subst 5786 5782 5770 5787 5789
+ 5767 1
+ 112 1119
= 5791 5792
+ 127 5
+ 5794 1
= 5795 5775
all 5796
spec 23 17 1650
spec 5797 127 5798
spec 5793 51 5799
subst 5769 5783 5771 5790 5800
subst 5769 5771 5708 5781 5801
s 5707
= 1 5768
+ 5707 0
s 5805
+ 5767 0
s 5807
= 5808 193
add0 5707
law 5810
refl 5806
law 5812
subst 5809 5805 5707 5811 5813
addS 5707 0
law 5815
subst 5769 5806 5803 5814 5816
refl 5766
law 5818
subst 5804 5766 5803 5817 5819
= 5705 193
refl 5702
law 5822
subst 5821 133 5707 5723 5823
subst 5706 5803 5766 5820 5824
subst 5706 5766 5708 5802 5825
subst 5706 5708 5703 5765 5826
+ 795 591
= 169 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 1147
all 5833
all 5834
+ 591 267
s 5836
* 5837 5
s 5838
= 4917 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 4915
= 17 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
imp 5852 89
imp 5835 5853
imp 5854 89
imp 5855 89
imp 247 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
+ 1131 762
= 169 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 1524
all 5870
all 5871
s 1279
* 5873 5
s 5874
= 737 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 112
= 17 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
imp 5888 89
imp 5872 5889
imp 5890 89
imp 5891 89
imp 247 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
s 5865
= 169 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 1524
all 5906
all 5907
* 112 795
s 5909
+ 5910 1
s 5873
* 5912 5
s 5913
= 5911 5914
imp 5915 89
all 5916
imp 5917 89
* 1 5914
+ 5919 5909
= 17 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5918 5925
imp 5926 89
imp 5927 89
imp 5908 5928
imp 5929 89
imp 5930 89
imp 247 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5900 5939
imp 865 1809
all 5941
all 5942
= 4501 874
imp 5944 89
all 5945
imp 5946 89
+ 879 4499
= 17 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5947 5953
imp 5954 89
imp 5955 89
imp 5943 5956
imp 5957 89
imp 5958 89
imp 247 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 2288 5967
all 5968
spec 902 267 1650
spec 5969 133 5970
spec 5940 326 5971
= 5055 5875
imp 5973 89
all 5974
imp 5975 89
+ 5880 5053
= 17 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
imp 5984 89
imp 5872 5985
imp 5986 89
imp 5987 89
imp 247 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 1737 5996
spec 5997 1 1650
mp 1384 5998 1650
mp 5864 5972 5999
subst 5701 5702 5703 5827 6000
subst 5633 5634 148 5671 6001
intro 6002
mp 5482 1650 1650
intro 6004
intro 6005
mp 5484 1650 6006
intro 6007
dne 6008
mp 5482 6003 6009
intro 6010
mp 1384 1650 1650
intro 6012
intro 6013
mp 5484 1650 6014
intro 6015
dne 6016
mp 1384 6011 6017
intro 6018
mp 5485 6019 1650
mp 5597 1650 6020
intro 6021
gen 6022
mp 5487 5557 6023
intro 6024
dne 6025
intro 6026
gen 6027
intro 6028
gen 6029
mp 5335 5481 6030
intro 6031
gen 6032
gen 6033
gen 6034
mp 1325 5280 6035
intro 6036
= 5661 17
spec 1677 59 1650
* 267 69
= 6040 1
* 2603 5
= 6042 1
= 6042 64
refl 5660
law 6045
subst 6044 4202 112 1650 6046
subst 6043 326 17 1650 6047
= 1 6042
* 2603 1
* 267 70
= 6050 6051
* 584 5
* 6053 1
* 584 59
= 6054 6055
all 6056
spec 86 127 1650
spec 6057 5 6058
spec 6052 1 6059
subst 6049 5660 5661 6060 6046
subst 6041 5660 17 6048 6061
mp 6038 6039 6062
intro 6063
mp 1679 1650 6064
intro 6065
gen 6066
mp 329 1650 6067
intro 6068
dne 6069
mp 4616 1650 6070
intro 6071
gen 6072
mp 329 1650 6073
intro 6074
dne 6075
intro 6076
intro 6077
gen 6078
gen 6079
gen 6080
mp 1264 6037 6081
intro 6082
imp 1150 1341
imp 6084 89
imp 6085 89
imp 247 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
= 634 1401
imp 6095 89
all 6096
imp 6097 89
+ 1406 127
= 17 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6098 6104
imp 6105 89
imp 6106 89
imp 1527 6107
imp 6108 89
imp 6109 89
imp 247 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 1538 104
imp 6118 6119
imp 2315 104
imp 3315 6121
all 6122
imp 1990 1227
imp 6124 89
imp 6125 89
imp 247 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 2001 104
imp 6134 6135
all 6136
all 6137
spec 1243 267 1650
spec 6138 112 6139
spec 6123 1 6140
spec 6120 5 6141
mp 1177 6142 1650
mp 6094 6143 1650
subst 1539 1 5 6144 1650
intro 6145
mp 1179 1650 1650
intro 6147
intro 6148
mp 1181 1650 6149
intro 6150
dne 6151
mp 1179 6146 6152
intro 6153
mp 1177 1650 1650
intro 6155
intro 6156
mp 1181 1650 6157
intro 6158
dne 6159
mp 1177 6154 6160
intro 6161
mp 1182 6162 1650
mp 4177 1650 6163
intro 6164
gen 6165
mp 1184 1650 6166
intro 6167
dne 6168
intro 6169
mp 1198 1650 1650
intro 6171
intro 6172
mp 1200 1650 6173
intro 6174
dne 6175
mp 1198 6170 6176
intro 6177
mp 1185 1650 1650
intro 6179
intro 6180
mp 1200 1650 6181
intro 6182
dne 6183
mp 1185 6178 6184
intro 6185
mp 1201 1650 1650
intro 6187
intro 6188
mp 1203 1650 6189
intro 6190
dne 6191
mp 1201 6186 6192
intro 6193
mp 1126 1650 1650
intro 6195
intro 6196
mp 1203 1650 6197
intro 6198
dne 6199
mp 1126 6194 6200
intro 6201
mp 1204 1650 1650
intro 6203
intro 6204
mp 1206 1650 6205
intro 6206
dne 6207
mp 1204 6202 6208
intro 6209
mp 1124 1650 1650
intro 6211
intro 6212
mp 1206 1650 6213
intro 6214
dne 6215
mp 1124 6210 6216
intro 6217
mp 1207 6218 1650
intro 6219
intro 6220
gen 6221
gen 6222
gen 6223
gen 6224
gen 6225
mp 1251 6083 6226
intro 6227
imp 5491 999
all 6229
all 6230
= 634 5497
imp 6232 89
all 6233
imp 6234 89
+ 5502 127
= 17 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6235 6241
imp 6242 89
imp 6243 89
imp 6231 6244
imp 6245 89
imp 6246 89
imp 247 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6231 5511
imp 6256 89
imp 6257 89
imp 247 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 104
imp 6255 6267
all 6268
all 6269
imp 1242 6270
all 6271
imp 251 845
all 6273
all 6274
= 634 234
imp 6276 89
all 6277
imp 6278 89
+ 239 127
= 17 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6279 6285
imp 6286 89
imp 6287 89
imp 6275 6288
imp 6289 89
imp 6290 89
imp 247 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6275 940
imp 6300 89
imp 6301 89
imp 247 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 104
imp 6299 6311
all 6312
all 6313
ind 1242
imp 5349 952
spec 954 17 1650
spec 6316 1 6317
mp 6310 6318 1650
subst 2579 1 51 6319 2581
spec 6316 5 6317
mp 6299 6321 1650
subst 1616 51 1 6320 6322
intro 6323
intro 6324
gen 6325
gen 6326
mp 6314 6315 6327
imp 1328 1166
imp 6329 89
imp 6330 89
imp 247 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
= 17 1697
imp 6340 89
imp 6339 6341
imp 6342 89
imp 6343 89
all 6344
imp 4258 1070
all 6346
all 6347
= 737 4266
imp 6349 89
all 6350
imp 6351 89
+ 4271 112
= 17 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6352 6358
imp 6359 89
imp 6360 89
imp 6348 6361
imp 6362 89
imp 6363 89
imp 247 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 1426 5483
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6372 6377
imp 865 1147
all 6379
all 6380
imp 6381 968
imp 6382 89
imp 6383 89
imp 247 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 1583 5524
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6392 6397
all 6398
spec 1040 112 1650
spec 6399 17 6400
spec 6378 5 6401
mp 6255 6402 1650
= 17 1738
imp 6404 89
imp 1426 6405
imp 6406 89
imp 6407 89
all 6408
= 634 4266
imp 6410 89
all 6411
imp 6412 89
+ 4271 127
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 89
imp 6348 6422
imp 6423 89
imp 6424 89
imp 247 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 4303 1147
all 6434
all 6435
= 737 4312
imp 6437 89
all 6438
imp 6439 89
+ 4317 112
= 17 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
imp 6448 89
imp 6436 6449
imp 6450 89
imp 6451 89
imp 247 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 4173 5524
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6460 6465
spec 5553 112 5554
spec 6466 5 6467
mp 6433 6468 1650
* 17 584
= 6470 1
= 1 112
mp 6404 1650 1650
intro 6473
intro 6474
mp 6406 1650 6475
intro 6476
dne 6477
refl 17
law 6479
subst 6472 17 1738 6478 6480
= 6470 1824
imp 1398 6107
imp 6483 89
imp 6484 89
imp 247 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
= 2854 1931
imp 6494 89
all 6495
imp 6496 89
+ 1936 267
= 17 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6497 6503
imp 6504 89
imp 6505 89
imp 4162 6506
imp 6507 89
imp 6508 89
imp 247 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 4173 1616
imp 6517 6518
imp 4340 4984
imp 6520 89
imp 6521 89
imp 247 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 4351 104
imp 6530 6531
all 6532
spec 6533 5 1650
spec 6519 1 6534
= 112 268
imp 6536 89
imp 6493 6537
mp 6493 1650 1650
intro 6539
intro 6540
mp 6538 1650 6541
intro 6542
dne 6543
mp 6493 6535 6544
mp 1426 1650 1650
intro 6546
intro 6547
mp 6406 1650 6548
intro 6549
dne 6550
mp 1426 6545 6551
refl 268
law 6553
subst 6482 5 1 6552 6554
subst 6471 1738 17 6481 6555
mp 6536 1650 1650
intro 6557
intro 6558
mp 6538 1650 6559
intro 6560
dne 6561
subst 1782 268 17 6556 6562
mp 1694 1650 6563
intro 6564
gen 6565
mp 6409 6469 6566
intro 6567
dne 6568
mp 37 1650 6569
intro 6570
gen 6571
mp 6345 6403 6572
intro 6573
dne 6574
intro 6575
intro 6576
gen 6577
gen 6578
intro 6579
gen 6580
mp 6272 6328 6581
gen 6582
mp 1244 6228 6583
intro 6584
imp 1177 317
imp 4154 317
all 6587
= 304 267
imp 6589 89
all 6590
imp 6591 89
spec 1045 127 1650
= 0 127
imp 6594 89
= 2 267
imp 6596 89
all 6597
imp 6598 89
imp 2296 317
imp 97 6600
spec 210 0 1650
spec 6601 127 6602
spec 97 127 1650
mp 6599 6603 6604
subst 191 0 127 1650 3891
mp 1506 1650 6606
intro 6607
mp 6595 6605 6608
mp 6592 6593 6609
spec 6588 17 6610
spec 6586 1 6611
mp 1084 6612 1650
mp 317 1650 6613
intro 6614
imp 251 1147
all 6616
all 6617
imp 6618 940
imp 6619 89
imp 6620 89
imp 247 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 952
spec 954 127 1650
spec 6630 1 6631
imp 583 1147
all 6633
all 6634
= 634 2856
imp 6636 89
all 6637
imp 6638 89
+ 2861 127
= 17 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6639 6645
imp 6646 89
imp 6647 89
imp 6635 6648
imp 6649 89
imp 6650 89
imp 247 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 1538 1585
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 1598
imp 6665 89
imp 6666 89
imp 1507 6667
imp 6668 89
imp 6669 89
imp 1505 6670
imp 6671 89
imp 6672 1505
imp 1869 3509
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 3517
imp 6679 89
imp 6680 89
imp 1696 6681
imp 6682 89
imp 6683 89
imp 1854 6684
imp 6685 89
imp 6686 1854
all 6687
imp 2001 1086
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 1096 2013
imp 1967 6694
imp 6695 89
imp 6693 6696
imp 6697 89
imp 6698 89
imp 1054 6699
imp 6700 89
imp 6701 89
imp 1986 6702
imp 6703 89
imp 6704 1986
all 6705
all 6706
spec 1117 127 1650
spec 6707 112 6708
spec 6688 17 6709
spec 6673 5 6710
mp 1207 6711 1650
= 8 51
imp 6713 89
all 6714
imp 6715 89
= 1 267
refl 127
law 6718
subst 6717 127 0 1650 6719
spec 97 51 1650
subst 6716 0 127 6720 6721
mp 1123 6712 6722
subst 6659 17 0 6723 1650
mp 5444 6632 6724
subst 2579 1 51 6725 2581
spec 308 0 1650
subst 317 51 1 6726 6727
mp 317 1650 6728
intro 6729
mp 1550 6615 6730
intro 6731
dne 6732
intro 6733
intro 6734
gen 6735
gen 6736
gen 6737
gen 6738
gen 6739
mp 1214 6585 6740
intro 6741
mp 1050 1650 1650
intro 6743
mp 1104 6744 4077
intro 6745
mp 1091 6746 4085
intro 6747
mp 1107 6748 4093
intro 6749
mp 1054 6750 4101
intro 6751
mp 1110 6752 4109
intro 6753
mp 1052 6754 4117
intro 6755
mp 1113 6756 1650
intro 6757
intro 6758
gen 6759
gen 6760
gen 6761
gen 6762
mp 1118 6742 6763
intro 6764
imp 979 317
all 6766
imp 1043 6767
all 6768
imp 951 317
all 6770
ind 1043
imp 6310 952
spec 954 5 1650
spec 6773 1 6774
mp 951 6775 1650
subst 2579 1 51 6776 2581
spec 92 51 1650
subst 317 51 1 6777 6778
intro 6779
gen 6780
mp 6771 6772 6781
= 5 1697
imp 6783 89
imp 6339 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6266 6789
imp 5487 89
imp 5294 6791
all 6792
spec 1040 17 1650
spec 6793 5 6794
spec 6790 1 6795
mp 979 6796 1650
mp 1031 1650 1650
intro 6798
intro 6799
mp 1033 1650 6800
intro 6801
dne 6802
subst 3706 5 1030 6803 3789
spec 324 1 1650
spec 323 112 6805
imp 6339 317
spec 6807 1 1650
mp 1029 1650 1650
intro 6809
intro 6810
mp 1033 1650 6811
intro 6812
dne 6813
mp 1029 6808 6814
mp 317 6806 6815
mp 432 6816 1650
subst 317 1030 5 6804 6817
mp 313 1650 6818
intro 6819
gen 6820
mp 1036 6797 6821
intro 6822
dne 6823
intro 6824
gen 6825
intro 6826
gen 6827
mp 6769 6782 6828
intro 6829
gen 6830
mp 1046 6765 6831
intro 6832
imp 6345 89
= 112 1738
imp 6835 89
imp 1426 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
* 635 17
s 6842
= 7 6843
imp 6844 89
all 6845
imp 6846 89
* 1 6843
+ 6848 5
= 112 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6847 6854
imp 6855 89
imp 6856 89
all 6857
= 267 259
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 257 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
all 6868
spec 408 5 1650
spec 6869 1 6870
spec 406 112 6871
= 127 1824
imp 6873 89
imp 4173 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
spec 6877 1 1650
= 127 240
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 238 6885
imp 6886 89
= 584 259
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 257 6892
imp 6893 89
= 584 1062
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 1061 6899
imp 6900 89
imp 6894 6901
imp 1130 6902
all 6903
all 6904
= 169 1152
imp 6906 89
all 6907
imp 6908 89
+ 1157 17
= 127 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6909 6915
imp 6916 89
imp 6917 89
imp 6905 6918
imp 6919 89
imp 6920 89
imp 6887 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
spec 1424 17 1650
* 51 17
s 6928
= 232 6929
imp 6930 89
all 6931
imp 6932 89
* 1 6929
+ 6934 51
= 112 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6933 6940
imp 6941 89
* 271 127
s 6943
= 986 6944
imp 6945 89
all 6946
imp 6947 89
* 1 6944
+ 6949 984
= 267 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6948 6955
imp 6956 89
imp 819 6957
imp 983 6958
all 6959
all 6960
imp 6961 6857
imp 6962 89
imp 6963 89
imp 6942 6964
imp 6965 89
spec 6924 5 1650
mp 6942 1650 1650
= 737 1929
imp 6969 89
all 6970
imp 6971 89
= 7 456
imp 6973 89
all 6974
imp 6975 89
* 1 456
+ 6977 5
= 584 6978
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6976 6983
imp 6984 89
s 371
* 6986 267
s 6987
= 1057 6988
imp 6989 89
all 6990
imp 6991 89
* 1 6988
+ 6993 1055
= 584 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6992 6999
imp 7000 89
imp 6985 7001
imp 6972 7002
* 271 584
s 7004
= 1134 7005
imp 7006 89
all 7007
imp 7008 89
* 1 7005
+ 7010 1132
= 591 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7009 7016
imp 7017 89
imp 600 7018
imp 4303 7019
all 7020
spec 7021 5 1650
spec 7003 1 7022
= 1785 1399
imp 7024 89
all 7025
imp 7026 89
= 737 762
imp 7028 89
all 7029
imp 7030 89
= 1897 5
imp 7032 89
all 7033
imp 7034 89
= 737 5
imp 7036 89
all 7037
imp 7038 89
imp 7035 7039
imp 7031 7040
= 634 17
imp 7042 89
all 7043
imp 7044 89
= 634 5
imp 7046 89
all 7047
imp 7048 89
imp 108 7049
imp 7045 7050
all 7051
spec 125 6 1650
spec 7052 584 7053
spec 7041 861 7054
mp 983 7055 1650
spec 102 584 1650
mp 7027 7056 7057
mp 5491 7023 7058
mp 819 7059 1650
intro 7060
intro 7061
gen 7062
gen 7063
mp 6961 1650 7064
mp 6856 7065 1650
intro 7066
mp 6963 6968 7067
intro 7068
mp 6966 6967 7069
intro 7070
mp 6926 6927 7071
intro 7072
mp 1426 1650 7073
* 5495 17
s 7075
= 911 7076
imp 7077 89
all 7078
imp 7079 89
* 1 7076
+ 7081 909
= 112 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7080 7087
imp 7088 89
= 634 7076
imp 7090 89
all 7091
imp 7092 89
+ 7081 127
= 112 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7093 7099
imp 7100 89
* 4264 112
s 7102
= 2854 7103
imp 7104 89
all 7105
imp 7106 89
* 1 7103
+ 7108 267
= 127 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7107 7114
imp 7115 89
= 7 7103
imp 7117 89
all 7118
imp 7119 89
+ 7108 5
= 127 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7120 7126
imp 7127 89
imp 7128 1782
imp 7116 7129
* 4310 127
s 7131
= 169 7132
imp 7133 89
all 7134
imp 7135 89
* 1 7132
+ 7137 17
= 267 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7136 7143
imp 7144 89
= 7 7132
imp 7146 89
all 7147
imp 7148 89
+ 7137 5
= 267 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7149 7155
imp 7156 89
imp 7157 104
imp 7145 7158
all 7159
= 169 456
imp 7161 89
all 7162
imp 7163 89
+ 6977 17
= 584 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7164 7170
imp 7171 89
imp 6985 104
imp 7172 7173
all 7174
all 7175
= 591 534
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 532 7181
imp 7182 89
= 591 689
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 688 7188
imp 7189 89
imp 7190 104
imp 7183 7191
all 7192
all 7193
all 7194
spec 702 17 1650
spec 7195 5 7196
spec 7176 633 7197
spec 7160 112 7198
spec 7130 1738 7199
mp 7101 7200 1650
= 2854 635
imp 7202 89
all 7203
imp 7204 89
= 4355 861
imp 7206 89
all 7207
imp 7208 89
* 861 112
s 7210
= 7 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 5
= 127 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
= 832 7103
imp 7225 89
all 7226
imp 7227 89
+ 7108 830
= 127 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7224 7236
imp 7209 7237
imp 5491 6958
all 7239
spec 7240 127 1650
spec 7238 1 7241
spec 92 633 1650
mp 7205 7242 7243
mp 6856 7244 1650
mp 7089 7201 7245
mp 6835 7074 7246
intro 7247
mp 6838 6880 7248
intro 7249
mp 6879 1650 7250
intro 7251
gen 7252
mp 6858 6872 7253
intro 7254
dne 7255
intro 7256
mp 967 1650 1650
intro 7258
intro 7259
mp 969 1650 7260
intro 7261
dne 7262
mp 967 7257 7263
intro 7264
mp 868 1650 1650
intro 7266
intro 7267
mp 969 1650 7268
intro 7269
dne 7270
mp 868 7265 7271
intro 7272
mp 970 1650 1650
intro 7274
intro 7275
mp 972 1650 7276
intro 7277
dne 7278
mp 970 7273 7279
intro 7280
mp 247 1650 1650
intro 7282
intro 7283
mp 972 1650 7284
intro 7285
dne 7286
mp 247 7281 7287
intro 7288
mp 973 7289 1650
mp 6841 1650 7290
intro 7291
gen 7292
mp 975 1650 7293
intro 7294
dne 7295
mp 6834 1650 7296
intro 7297
gen 7298
mp 978 1650 7299
intro 7300
dne 7301
intro 7302
gen 7303
gen 7304
gen 7305
mp 1041 6833 7306
intro 7307
= 5 51
= 17 51
= 634 6929
imp 7311 89
all 7312
imp 7313 89
+ 6934 127
= 112 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7314 7320
imp 7321 89
= 7 6929
imp 7323 89
all 7324
imp 7325 89
+ 6934 5
= 112 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
= 112 1
imp 7334 7335
imp 7322 7336
* 51 112
s 7338
= 169 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 17
= 127 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
= 7 7339
imp 7353 89
all 7354
imp 7355 89
+ 7344 5
= 127 7357
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 7356 7362
imp 7363 89
imp 7364 104
imp 7352 7365
all 7366
= 584 534
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 532 7372
imp 7373 89
= 584 689
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 688 7379
imp 7380 89
imp 7381 104
imp 7374 7382
all 7383
all 7384
all 7385
spec 702 5 1650
spec 7386 1 7387
spec 700 0 7388
spec 7367 17 7389
spec 7337 51 7390
mp 939 7391 1650
mp 247 7392 1650
intro 7393
mp 939 1650 1650
intro 7395
intro 7396
mp 941 1650 7397
intro 7398
dne 7399
mp 939 7394 7400
intro 7401
mp 927 1650 1650
intro 7403
intro 7404
mp 941 1650 7405
intro 7406
dne 7407
mp 927 7402 7408
intro 7409
mp 942 1650 1650
intro 7411
intro 7412
mp 944 1650 7413
intro 7414
dne 7415
mp 942 7410 7416
intro 7417
mp 944 1650 7284
intro 7419
dne 7420
mp 247 7418 7421
intro 7422
mp 945 7423 1650
mp 7310 1650 7424
intro 7425
gen 7426
mp 947 1650 7427
intro 7428
dne 7429
mp 7309 1650 7430
intro 7431
gen 7432
mp 950 1650 7433
intro 7434
dne 7435
intro 7436
gen 7437
gen 7438
mp 955 7308 7439
intro 7440
imp 979 89
all 7442
imp 7443 89
imp 906 7444
all 7445
imp 951 89
all 7447
imp 7448 89
ind 906
spec 7447 51 1650
spec 302 1 1650
mp 302 7451 7452
intro 7453
mp 7449 7450 7454
imp 6266 89
all 7456
imp 7457 89
spec 7456 1178 1650
* 112 584
s 7460
+ 7461 1
= 7462 5497
imp 7463 89
all 7464
imp 7465 89
+ 5502 7460
= 17 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 7466 7472
imp 7473 89
imp 7474 89
imp 6231 7475
imp 7476 89
imp 7477 89
imp 247 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 1029 7486
* 112 591
s 7488
+ 7489 1
= 7490 874
imp 7491 89
all 7492
imp 7493 89
+ 879 7488
= 17 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7494 7500
imp 7501 89
imp 7502 89
imp 5283 7503
imp 7504 89
imp 7505 89
imp 247 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 1278 7514
all 7515
spec 902 17 1650
spec 7516 5 7517
spec 7487 1 7518
mp 860 7519 1650
mp 899 7459 7520
intro 7521
mp 7458 1650 7522
intro 7523
gen 7524
mp 905 1650 7525
intro 7526
dne 7527
intro 7528
gen 7529
mp 7446 7455 7530
gen 7531
mp 908 7441 7532
intro 7533
* 127 584
s 7535
+ 7536 1
= 7537 5497
imp 7538 89
all 7539
imp 7540 89
+ 5502 7535
= 17 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 89
imp 6231 7550
imp 7551 89
imp 7552 89
imp 247 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
* 267 591
s 7562
+ 7563 1
= 7564 4266
imp 7565 89
all 7566
imp 7567 89
+ 4271 7562
= 17 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7568 7574
imp 7575 89
imp 7576 89
imp 6348 7577
imp 7578 89
imp 7579 89
imp 247 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
= 7 453
imp 7589 89
all 7590
imp 7591 89
* 1 453
+ 7593 5
= 584 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
imp 7601 266
imp 4258 7602
all 7603
all 7604
imp 7605 89
imp 7576 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 600 266
imp 4303 7614
all 7615
all 7616
imp 7617 89
imp 6448 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
= 795 764
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 761 7631
imp 7632 89
imp 7633 266
imp 755 7634
all 7635
all 7636
imp 7637 89
imp 751 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
all 7646
all 7647
spec 787 5 1650
spec 7648 1 7649
spec 785 371 7650
spec 7626 4794 7651
* 584 762
s 7653
+ 7654 1
= 7655 4312
imp 7656 89
all 7657
imp 7658 89
+ 4317 7653
= 17 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
imp 7659 7665
imp 7666 89
imp 7667 89
imp 6436 7668
imp 7669 89
imp 7670 89
imp 247 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 4363 1524
all 7680
all 7681
* 591 795
s 7683
+ 7684 1
= 7685 4369
imp 7686 89
all 7687
imp 7688 89
+ 4374 7683
= 17 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7689 7695
imp 7696 89
imp 7697 89
imp 7682 7698
imp 7699 89
imp 7700 89
imp 247 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
= 112 240
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 238 7714
imp 7715 89
= 267 1139
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 1138 7721
imp 7722 89
imp 6865 7723
imp 4303 7724
all 7725
all 7726
= 112 7660
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7659 7732
imp 7733 89
imp 7734 89
imp 7727 7735
imp 7736 89
imp 7737 89
imp 7716 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
spec 7707 5 1650
spec 7741 1 1650
= 232 7339
imp 7746 89
all 7747
imp 7748 89
+ 7344 51
= 127 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7749 7755
imp 7756 89
= 304 861
imp 7758 89
all 7759
imp 7760 89
= 304 1399
imp 7762 89
all 7763
imp 7764 89
* 51 127
s 7766
= 7 7767
imp 7768 89
all 7769
imp 7770 89
* 1 7767
+ 7772 5
= 267 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7771 7778
imp 7779 89
imp 7780 7334
imp 7765 7781
spec 7604 0 1650
spec 7782 51 7783
spec 308 267 1650
mp 7761 7784 7785
mp 7757 7786 1650
mp 247 1650 7787
= 5 591
imp 7789 89
* 271 267
s 7791
= 1057 7792
imp 7793 89
all 7794
imp 7795 89
* 1 7792
+ 7797 1055
= 584 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7796 7803
imp 7804 89
+ 271 1
= 7806 1929
imp 7807 89
all 7808
imp 7809 89
+ 6986 1
= 7811 2346
imp 7812 89
all 7813
imp 7814 89
* 6986 584
s 7816
= 7 7817
imp 7818 89
all 7819
imp 7820 89
* 1 7817
+ 7822 5
= 591 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7821 7828
imp 7829 89
* 6986 127
s 7831
= 7 7832
imp 7833 89
all 7834
imp 7835 89
* 1 7832
+ 7837 5
= 267 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7836 7843
imp 7844 89
imp 7830 7845
imp 7815 7846
* 1 762
imp 771 7601
imp 4363 7849
all 7850
spec 7851 6 1650
spec 7847 7848 7852
= 7811 6
imp 7854 89
all 7855
imp 7856 89
imp 7039 7857
spec 175 6 1650
spec 7858 591 7859
mp 1130 7860 1650
mp 7810 7853 7861
= 737 795
imp 7863 89
all 7864
imp 7865 89
* 371 584
s 7867
= 7 7868
imp 7869 89
all 7870
imp 7871 89
* 1 7868
+ 7873 5
= 591 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
= 1134 7817
imp 7882 89
all 7883
imp 7884 89
+ 7822 1132
= 591 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7885 7891
imp 7892 89
imp 7881 7893
imp 7866 7894
* 271 591
s 7896
= 1511 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 1509
= 762 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
imp 771 7910
imp 1908 7911
all 7912
spec 7913 5 1650
spec 7895 1 7914
mp 1130 7915 1650
all 7851
imp 4421 805
all 7918
all 7919
= 737 2346
imp 7921 89
all 7922
imp 7923 89
imp 696 7881
imp 7924 7925
imp 7920 7926
= 169 3012
imp 7928 89
all 7929
imp 7930 89
* 168 795
s 7932
= 7 7933
imp 7934 89
all 7935
imp 7936 89
* 1 7933
+ 7938 5
= 1131 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7937 7944
imp 7945 89
imp 7946 771
imp 7931 7947
all 7948
all 7949
imp 7601 771
imp 4363 7951
imp 7950 7952
all 7953
* 168 1131
s 7955
= 7 7956
imp 7957 89
all 7958
imp 7959 89
* 1 7956
+ 7961 5
= 1508 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7960 7967
imp 7968 89
imp 7969 804
imp 583 7970
all 7971
all 7972
imp 600 804
imp 812 7974
imp 7973 7975
all 7976
all 7977
* 168 1508
s 7979
= 7 7980
imp 7981 89
all 7982
imp 7983 89
* 1 7980
+ 7985 5
= 1793 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7984 7991
imp 7992 89
= 1131 593
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 590 7998
imp 7999 89
imp 7993 8000
imp 583 8001
all 8002
all 8003
= 762 715
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 713 8009
imp 8010 89
imp 8011 7946
imp 812 8012
imp 8004 8013
all 8014
all 8015
all 8016
* 168 1793
s 8018
= 7 8019
imp 8020 89
all 8021
imp 8022 89
* 1 8019
+ 8024 5
= 1909 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8023 8030
imp 8031 89
imp 8032 600
imp 583 8033
all 8034
all 8035
imp 819 7969
imp 812 8037
imp 8036 8038
all 8039
all 8040
all 8041
all 8042
= 2037 797
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 794 8048
imp 8049 89
imp 8050 600
imp 583 8051
all 8052
all 8053
= 1793 593
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 590 8059
imp 8060 89
imp 819 8061
imp 812 8062
imp 8054 8063
all 8064
all 8065
all 8066
all 8067
all 8068
spec 828 267 1650
spec 8069 127 8070
spec 8043 112 8071
spec 8017 17 8072
spec 7978 1399 8073
spec 7954 5 8074
spec 7927 1 8075
mp 7917 8076 1650
mp 4258 8077 1650
mp 266 8078 1650
mp 7601 7916 8079
mp 7805 7862 8080
intro 8081
= 25 762
imp 8083 89
all 8084
imp 8085 89
imp 1616 89
imp 8087 7039
imp 121 8088
spec 210 5 1650
spec 8089 591 8090
= 737 6
imp 8092 89
all 8093
imp 8094 89
imp 8095 121
spec 340 5 1650
spec 8096 591 8097
mp 4258 8098 1650
mp 8086 8091 8099
mp 7790 8100 1650
mp 1130 8082 8101
mp 1069 1650 8102
intro 8103
* 17 1131
s 8105
+ 8106 1
s 6
* 8108 127
s 8109
= 8107 8110
imp 8111 89
all 8112
imp 8113 89
* 1 8110
+ 8115 8105
= 267 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8114 8121
imp 8122 89
subst 3706 5 591 1650 3789
* 4425 127
s 8125
= 1134 8126
imp 8127 89
all 8128
imp 8129 89
* 1 8126
+ 8131 1132
= 267 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8130 8137
imp 8138 89
* 1929 112
s 8140
= 7 8141
imp 8142 89
all 8143
imp 8144 89
* 1 8141
+ 8146 5
= 127 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8145 8152
imp 8153 89
= 4413 8141
imp 8155 89
all 8156
imp 8157 89
+ 8146 591
= 127 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8158 8164
imp 8165 89
+ 1929 1
* 2346 127
s 8168
= 8167 8169
imp 8170 89
all 8171
imp 8172 89
* 1 8169
+ 8174 762
= 267 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8173 8180
imp 8181 89
= 7 8169
imp 8183 89
all 8184
imp 8185 89
+ 8174 5
= 267 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8186 8192
imp 8193 89
imp 8194 2608
imp 8182 8195
* 2406 267
s 8197
= 169 8198
imp 8199 89
all 8200
imp 8201 89
* 1 8198
+ 8203 17
= 584 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8202 8209
imp 8210 89
= 7 8198
imp 8212 89
all 8213
imp 8214 89
+ 8203 5
= 584 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8215 8221
imp 8222 89
imp 8223 104
imp 8211 8224
all 8225
= 169 7868
imp 8227 89
all 8228
imp 8229 89
+ 7873 17
= 591 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8230 8236
imp 8237 89
imp 7881 104
imp 8238 8239
all 8240
all 8241
= 762 534
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 532 8247
imp 8248 89
= 762 689
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 688 8254
imp 8255 89
imp 8256 104
imp 8249 8257
all 8258
all 8259
all 8260
spec 702 112 1650
spec 8261 17 8262
spec 8242 591 8263
spec 8226 584 8264
spec 8196 1 8265
* 1929 267
s 8267
= 4413 8268
imp 8269 89
all 8270
imp 8271 89
* 1 8268
+ 8273 591
= 584 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8272 8279
imp 8280 89
= 8167 1929
imp 8282 89
all 8283
imp 8284 89
+ 2346 1
= 8286 2346
imp 8287 89
all 8288
imp 8289 89
* 2346 584
s 8291
= 7 8292
imp 8293 89
all 8294
imp 8295 89
* 1 8292
+ 8297 5
= 591 8298
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 8296 8303
imp 8304 89
imp 8305 8194
imp 8290 8306
spec 7851 591 1650
spec 8307 584 8308
spec 92 1399 1650
mp 8285 8309 8310
mp 8281 8311 1650
mp 8166 8266 8312
= 169 497
imp 8314 89
all 8315
imp 8316 89
* 1 497
+ 8318 17
= 267 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8317 8324
imp 8325 89
subst 8326 5 591 1650 1650
mp 8154 8313 8327
subst 8139 584 1 8328 1650
subst 8123 591 5 8124 8329
mp 1069 1650 8330
intro 8331
mp 7790 8104 8332
intro 8333
dne 8334
intro 8335
intro 8336
gen 8337
gen 8338
mp 6348 1650 8339
mp 7576 8340 1650
intro 8341
mp 7579 7788 8342
intro 8343
mp 7582 7745 8344
intro 8345
mp 7743 7744 8346
intro 8347
intro 8348
mp 7605 1650 1650
intro 8350
intro 8351
mp 7607 1650 8352
intro 8353
dne 8354
mp 7605 8349 8355
intro 8356
mp 7576 1650 1650
intro 8358
intro 8359
mp 7607 1650 8360
intro 8361
dne 8362
mp 7576 8357 8363
intro 8364
mp 7608 8365 1650
mp 7709 1650 8366
intro 8367
gen 8368
mp 7610 1650 8369
intro 8370
dne 8371
mp 7679 1650 8372
intro 8373
gen 8374
mp 7613 7652 8375
intro 8376
dne 8377
intro 8378
mp 751 1650 1650
intro 8380
intro 8381
mp 850 1650 8382
intro 8383
dne 8384
mp 751 8379 8385
intro 8386
mp 848 1650 1650
intro 8388
intro 8389
mp 850 1650 8390
intro 8391
dne 8392
mp 848 8387 8393
intro 8394
mp 851 1650 1650
intro 8396
intro 8397
mp 853 1650 8398
intro 8399
dne 8400
mp 851 8395 8401
intro 8402
mp 853 1650 7284
intro 8404
dne 8405
mp 247 8403 8406
intro 8407
mp 854 8408 1650
mp 7588 1650 8409
intro 8410
gen 8411
mp 856 1650 8412
intro 8413
dne 8414
mp 7561 1650 8415
intro 8416
gen 8417
mp 859 1650 8418
intro 8419
dne 8420
intro 8421
gen 8422
gen 8423
gen 8424
mp 903 7534 8425
intro 8426
* 371 591
s 8428
= 7 8429
imp 8430 89
all 8431
imp 8432 89
* 1 8429
+ 8434 5
= 762 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8433 8440
imp 8441 89
imp 8442 89
all 8443
imp 804 89
all 8445
imp 8446 89
= 1131 259
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 257 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
all 8457
spec 408 584 1650
spec 8458 267 8459
spec 8447 5 8460
= 169 8429
imp 8462 89
all 8463
imp 8464 89
+ 8434 17
= 762 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8465 8471
imp 8472 89
* 633 762
s 8474
= 7 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 5
= 795 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8479 8486
imp 8487 89
* 633 584
s 8489
= 169 8490
imp 8491 89
all 8492
imp 8493 89
* 1 8490
+ 8495 17
= 591 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
= 7 8490
imp 8504 89
all 8505
imp 8506 89
+ 8495 5
= 591 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
imp 8515 104
imp 8503 8516
* 635 591
s 8518
= 169 8519
imp 8520 89
all 8521
imp 8522 89
* 1 8519
+ 8524 17
= 762 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8523 8530
imp 8531 89
= 7 8519
imp 8533 89
all 8534
imp 8535 89
+ 8524 5
= 762 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8536 8542
imp 8543 89
imp 8544 104
imp 8532 8545
all 8546
* 371 762
s 8548
= 169 8549
imp 8550 89
all 8551
imp 8552 89
* 1 8549
+ 8554 17
= 795 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8553 8560
imp 8561 89
= 7 8549
imp 8563 89
all 8564
imp 8565 89
+ 8554 5
= 795 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8566 8572
imp 8573 89
imp 8574 104
imp 8562 8575
all 8576
all 8577
= 1131 534
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 532 8583
imp 8584 89
= 1131 689
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 688 8590
imp 8591 89
imp 8592 104
imp 8585 8593
all 8594
all 8595
all 8596
spec 702 267 1650
spec 8597 127 8598
spec 8578 17 8599
spec 8547 1 8600
spec 8517 5 8601
= 737 127
imp 8603 89
all 8604
imp 8605 89
= 634 267
imp 8607 89
all 8608
imp 8609 89
imp 8488 8515
imp 8610 8611
imp 755 7947
all 8613
spec 8614 17 1650
spec 8612 1 8615
mp 8606 8616 1650
mp 8442 8617 1650
mp 6985 8602 8618
mp 7172 8619 1650
subst 8488 1 5 8620 1650
mp 8473 1650 8621
intro 8622
gen 8623
mp 8444 8461 8624
intro 8625
dne 8626
intro 8627
intro 8628
intro 8629
gen 8630
gen 8631
gen 8632
gen 8633
gen 8634
gen 8635
gen 8636
mp 829 8427 8637
intro 8638
imp 436 356
imp 317 8640
all 8641
+ 267 17
+ 8643 1
= 8644 5
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 8642 8649
imp 8650 89
imp 8651 89
imp 317 8652
imp 8653 89
imp 8654 89
all 8655
+ 584 112
+ 8657 1
= 8658 5
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 359 8663
imp 8664 89
imp 8665 89
imp 317 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
spec 369 113 1650
spec 8671 5 8672
imp 804 266
imp 983 8674
all 8675
all 8676
imp 8677 89
imp 1226 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 771 722
imp 755 8687
all 8688
all 8689
imp 8690 89
all 8691
imp 3380 356
imp 317 8693
all 8694
= 1500 5
imp 8696 89
all 8697
imp 8698 89
imp 804 722
imp 983 8700
all 8701
all 8702
imp 8703 89
all 8704
imp 8705 89
imp 8699 8706
imp 8695 8707
imp 317 8708
imp 7946 722
imp 583 8710
all 8711
all 8712
imp 8713 89
all 8714
imp 8715 89
imp 3495 8716
imp 359 8717
imp 317 8718
all 8719
= 1508 593
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 590 8725
imp 8726 89
imp 8727 722
imp 583 8728
all 8729
all 8730
imp 8731 89
all 8732
imp 8733 89
imp 7035 8734
imp 359 8735
imp 317 8736
all 8737
all 8738
spec 735 127 1650
spec 8739 112 8740
spec 8720 17 8741
spec 8709 1 8742
mp 317 8743 1650
mp 8642 8744 1650
= 1119 8643
imp 8746 89
all 8747
imp 8748 89
= 1500 8657
imp 8750 89
all 8751
imp 8752 89
imp 8662 8699
imp 8753 8754
imp 108 3495
imp 3459 8756
all 8757
spec 125 127 1650
spec 8758 5794 8759
spec 8755 1 8760
= 5794 5794
spec 8747 5 1650
refl 5794
law 8764
mp 8762 8763 8765
intro 8766
mp 8749 8761 8767
mp 8648 8768 1650
mp 3376 8745 8769
= 2854 1152
imp 8771 89
all 8772
imp 8773 89
+ 1157 267
= 17 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8774 8780
imp 8781 89
imp 7946 266
imp 1130 8783
all 8784
all 8785
imp 8786 89
imp 8782 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
* 635 112
s 8796
= 634 8797
imp 8798 89
all 8799
imp 8800 89
* 1 8797
+ 8802 127
= 5 8803
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8801 8808
imp 8809 89
= 127 7594
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 7592 8815
imp 8816 89
= 112 7594
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 7592 8822
imp 8823 89
imp 8817 8824
imp 983 8825
all 8826
all 8827
imp 8828 89
imp 8810 8829
imp 8830 89
imp 8831 89
all 8832
imp 3380 488
imp 317 8834
all 8835
= 8 584
imp 8837 89
all 8838
imp 8839 89
imp 8840 569
imp 317 8841
all 8842
* 861 127
s 8844
= 169 8845
imp 8846 89
all 8847
imp 8848 89
* 1 8845
+ 8850 17
= 5 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8849 8856
imp 8857 89
= 267 593
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 590 8863
imp 8864 89
imp 8865 607
imp 1130 8866
all 8867
all 8868
imp 8869 89
imp 8858 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 352 8875
imp 8843 8876
imp 565 8877
imp 352 440
imp 317 8879
all 8880
= 5 7165
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 7164 8886
imp 8887 89
= 584 764
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 761 8893
imp 8894 89
= 112 764
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 761 8900
imp 8901 89
imp 8895 8902
imp 583 8903
all 8904
all 8905
imp 8906 89
imp 8888 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 436 8912
imp 8881 8913
imp 432 8914
all 8915
spec 623 1 1650
spec 622 5 8917
spec 8916 112 8918
spec 8878 17 8919
mp 313 8920 1650
mp 8836 8921 1650
= 8658 17
imp 8923 89
all 8924
imp 8925 89
= 113 8657
imp 8927 89
all 8928
imp 8929 89
+ 591 127
= 128 8931
imp 8932 89
all 8933
imp 8934 89
+ 8931 1
= 8936 5
imp 8937 89
all 8938
imp 8939 89
imp 8940 707
imp 8935 8941
imp 108 3376
imp 3662 8943
all 8944
spec 125 17 1650
spec 8945 8643 8946
spec 8942 5 8947
+ 17 267
= 8949 8643
spec 8928 267 1650
spec 5742 267 5743
mp 8950 8951 8952
intro 8953
mp 8930 8948 8954
mp 8926 8955 1650
mp 117 8922 8956
= 4355 1401
imp 8958 89
all 8959
imp 8960 89
+ 1406 584
= 17 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8961 8967
imp 8968 89
imp 7969 266
imp 1395 8970
all 8971
all 8972
imp 8973 89
imp 8969 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
spec 8980 1 1650
imp 804 8824
imp 983 8984
all 8985
all 8986
imp 8987 89
imp 8810 8988
imp 8989 89
spec 8790 17 1650
mp 8810 1650 1650
= 267 7874
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 7872 8997
imp 8998 89
= 127 7874
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 7872 9004
imp 9005 89
imp 8999 9006
imp 7031 9007
= 267 764
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 761 9013
imp 9014 89
imp 8895 9015
imp 1395 9016
all 9017
spec 9018 5 1650
spec 9008 1 9019
mp 983 9020 1650
* 371 795
s 9022
= 7 9023
imp 9024 89
all 9025
imp 9026 89
* 1 9023
+ 9028 5
= 1131 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9027 9034
imp 9035 89
imp 9036 8999
imp 7031 9037
imp 7969 8895
imp 1395 9039
all 9040
spec 9041 5 1650
spec 9038 1 9042
mp 983 9043 1650
mp 804 9044 1650
mp 8817 9021 9045
intro 9046
intro 9047
gen 9048
gen 9049
mp 8987 8992 9050
intro 9051
mp 8990 8991 9052
intro 9053
mp 8792 8983 9054
intro 9055
intro 9056
mp 8828 1650 1650
intro 9058
intro 9059
mp 8830 1650 9060
intro 9061
dne 9062
mp 8828 9057 9063
intro 9064
intro 8992
intro 9066
mp 8830 1650 9067
intro 9068
dne 9069
mp 8810 9065 9070
intro 9071
mp 8831 9072 1650
mp 8982 1650 9073
intro 9074
gen 9075
mp 8833 8957 9076
intro 9077
dne 9078
mp 8795 1650 9079
intro 9080
gen 9081
mp 8692 8770 9082
intro 9083
dne 9084
intro 9085
mp 8648 1650 1650
intro 9087
intro 9088
mp 8650 1650 9089
intro 9090
dne 9091
mp 8648 9086 9092
intro 9093
mp 8642 1650 1650
intro 9095
intro 9096
mp 8650 1650 9097
intro 9098
dne 9099
mp 8642 9094 9100
intro 9101
mp 8651 1650 1650
intro 9103
intro 9104
mp 8653 1650 9105
intro 9106
dne 9107
mp 8651 9102 9108
intro 9109
mp 317 1650 1650
intro 9111
intro 9112
mp 8653 1650 9113
intro 9114
dne 9115
mp 317 9110 9116
intro 9117
mp 8654 9118 1650
mp 8686 1650 9119
intro 9120
gen 9121
mp 8656 8673 9122
intro 9123
dne 9124
gen 9125
gen 9126
gen 9127
gen 9128
mp 788 8639 9129
intro 9130
= 169 127
imp 9132 89
all 9133
imp 9134 89
imp 771 8824
imp 9135 9136
all 9137
all 9138
imp 9139 89
all 9140
imp 9141 89
imp 352 9142
all 9143
= 25 17
imp 9145 89
all 9146
imp 9147 89
spec 9143 5 1650
spec 92 5 1650
mp 9148 9149 9150
intro 9151
= 169 633
imp 9153 89
all 9154
imp 9155 89
imp 9156 9136
all 9157
all 9158
imp 9159 89
all 9160
imp 9161 89
imp 495 9162
imp 9143 9163
all 9164
= 2 17
imp 9166 89
all 9167
imp 9168 89
imp 251 723
all 9170
all 9171
imp 9172 89
all 9173
imp 9174 89
imp 9169 9175
ind 9143
= 0 259
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 257 9182
imp 9183 89
imp 7601 9184
imp 251 9185
all 9186
all 9187
spec 9173 0 1650
= 169 17
imp 9190 89
all 9191
imp 9192 89
spec 181 5 1650
= 737 0
imp 9195 89
all 9196
imp 9197 89
imp 97 7039
imp 9198 9199
spec 7052 0 7053
spec 9200 5 9201
mp 251 9202 1650
spec 97 5 1650
mp 9169 9203 9204
mp 9193 9194 9205
intro 9206
dne 9207
intro 9208
intro 9209
gen 9210
gen 9211
mp 9188 9189 9212
intro 9213
intro 9214
mp 9176 9177 9215
mp 352 1650 1650
= 169 635
imp 9218 89
all 9219
imp 9220 89
imp 804 607
imp 9221 9222
all 9223
all 9224
imp 9225 89
all 9226
imp 9227 89
imp 7881 89
all 9229
imp 771 89
all 9231
imp 9232 89
= 795 259
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 257 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
all 9243
spec 408 267 1650
spec 9244 127 9245
spec 9233 5 9246
imp 7946 8902
imp 865 9248
all 9249
all 9250
imp 9251 89
all 9252
imp 9253 89
* 633 267
s 9255
= 169 9256
imp 9257 89
all 9258
imp 9259 89
* 1 9256
+ 9261 17
= 5 9262
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 9260 9267
imp 9268 89
imp 9015 8902
imp 755 9270
all 9271
all 9272
imp 9273 89
imp 9269 9274
imp 9275 89
imp 9276 89
all 9277
imp 3380 3388
imp 317 9279
all 9280
* 635 584
s 9282
= 169 9283
imp 9284 89
all 9285
imp 9286 89
* 1 9283
+ 9288 17
= 5 9289
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 9287 9294
imp 9295 89
= 584 797
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
imp 794 9301
imp 9302 89
= 112 797
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
imp 794 9308
imp 9309 89
imp 9303 9310
imp 983 9311
all 9312
all 9313
imp 9314 89
imp 9296 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 3380 9320
imp 9281 9321
imp 6592 9322
= 304 584
imp 9324 89
all 9325
imp 9326 89
imp 352 3414
imp 317 9328
all 9329
= 5 8466
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 8465 9335
imp 9336 89
= 591 7939
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 7937 9342
imp 9343 89
= 112 7939
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 7937 9349
imp 9350 89
imp 9344 9351
imp 583 9352
all 9353
all 9354
imp 9355 89
imp 9337 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 8840 9361
imp 9330 9362
imp 9327 9363
all 9364
= 762 593
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 590 9370
imp 9371 89
imp 9372 607
imp 583 9373
all 9374
all 9375
imp 9376 89
imp 579 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 352 9382
imp 572 9383
imp 565 9384
all 9385
all 9386
spec 623 5 1650
spec 9387 112 9388
spec 9365 17 9389
spec 9323 1 9390
mp 432 9391 1650
= 8 591
imp 9393 89
all 9394
imp 9395 89
imp 9396 3388
imp 317 9397
spec 9398 1 1650
mp 317 9399 1650
= 128 584
imp 9401 89
all 9402
imp 9403 89
= 25 267
imp 9405 89
all 9406
imp 9407 89
imp 3376 108
imp 9408 9409
spec 125 1 1650
spec 124 112 9411
spec 9410 267 9412
mp 436 9413 1650
mp 9404 9414 1650
mp 8840 9400 9415
intro 9416
intro 9417
gen 9418
mp 443 9392 9419
= 1785 127
imp 9421 89
all 9422
imp 9423 89
imp 7035 108
imp 8086 9425
spec 124 584 9411
spec 9426 112 9427
* 633 591
s 9429
= 7 9430
imp 9431 89
all 9432
imp 9433 89
* 1 9430
+ 9435 5
= 762 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9434 9441
imp 9442 89
= 8 762
imp 9444 89
all 9445
imp 9446 89
imp 9443 9447
= 8 795
imp 9449 89
all 9450
imp 9451 89
imp 804 9452
all 9453
= 8 1131
imp 9455 89
all 9456
imp 9457 89
imp 8454 9458
all 9459
all 9460
spec 628 584 1650
spec 9461 267 9462
spec 9454 17 9463
spec 9448 1 9464
mp 7881 9465 1650
mp 9396 9428 9466
mp 9424 9467 1650
mp 436 9420 9468
imp 7969 9310
imp 5491 9470
all 9471
all 9472
imp 9473 89
all 9474
imp 9475 89
spec 9474 1 1650
= 5 267
imp 9478 89
= 737 591
imp 9480 89
all 9481
imp 9482 89
= 584 8567
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 8566 9488
imp 9489 89
= 127 8567
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 8566 9495
imp 9496 89
imp 9490 9497
imp 9483 9498
= 267 7939
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 7937 9504
imp 9505 89
imp 9344 9506
imp 1130 9507
all 9508
spec 9509 5 1650
spec 9499 1 9510
mp 755 9511 1650
* 371 1131
s 9513
= 7 9514
imp 9515 89
all 9516
imp 9517 89
* 1 9514
+ 9519 5
= 1508 9520
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 9518 9525
imp 9526 89
imp 9527 9490
imp 9483 9528
imp 7993 9344
imp 1130 9530
all 9531
spec 9532 5 1650
spec 9529 1 9533
mp 755 9534 1650
mp 7946 9535 1650
mp 9015 9512 9536
intro 9537
= 25 584
imp 9539 89
all 9540
imp 9541 89
spec 8089 267 8090
spec 8096 267 8097
mp 865 9544 1650
mp 9542 9543 9545
mp 9479 9546 1650
mp 755 9538 9547
mp 8902 1650 9548
intro 9549
* 6 762
s 9551
= 169 9552
imp 9553 89
all 9554
imp 9555 89
* 1 9552
+ 9557 17
= 127 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9556 9563
imp 9564 89
subst 3706 5 267 1650 3789
* 861 795
s 9567
= 7 9568
imp 9569 89
all 9570
imp 9571 89
* 1 9568
+ 9573 5
= 1131 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9572 9579
imp 9580 89
* 1399 762
s 9582
= 7 9583
imp 9584 89
all 9585
imp 9586 89
* 1 9583
+ 9588 5
= 127 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 9587 9594
imp 9595 89
= 634 9568
imp 9597 89
all 9598
imp 9599 89
+ 9573 127
= 1131 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
* 1399 1131
s 9609
= 2854 9610
imp 9611 89
all 9612
imp 9613 89
* 1 9610
+ 9615 267
= 1508 9616
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
imp 9614 9621
imp 9622 89
= 7 9610
imp 9624 89
all 9625
imp 9626 89
+ 9615 5
= 1508 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9627 9633
imp 9634 89
imp 9635 1782
imp 9623 9636
* 1929 1508
s 9638
= 169 9639
imp 9640 89
all 9641
imp 9642 89
* 1 9639
+ 9644 17
= 1793 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9643 9650
imp 9651 89
= 7 9639
imp 9653 89
all 9654
imp 9655 89
+ 9644 5
= 1793 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9656 9662
imp 9663 89
imp 9664 104
imp 9652 9665
all 9666
* 371 1793
s 9668
= 169 9669
imp 9670 89
all 9671
imp 9672 89
* 1 9669
+ 9674 17
= 1909 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9673 9680
imp 9681 89
= 7 9669
imp 9683 89
all 9684
imp 9685 89
+ 9674 5
= 1909 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9686 9692
imp 9693 89
imp 9694 104
imp 9682 9695
all 9696
all 9697
= 2037 534
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 532 9703
imp 9704 89
= 2037 689
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
imp 688 9710
imp 9711 89
imp 9712 104
imp 9705 9713
all 9714
all 9715
all 9716
spec 702 795 1650
spec 9717 762 9718
spec 9698 267 9719
spec 9667 112 9720
spec 9637 1 9721
mp 9608 9722 1650
mp 9581 9723 1650
subst 9596 112 1 9724 1650
intro 9725
* 6 1131
s 9727
= 169 9728
imp 9729 89
all 9730
imp 9731 89
* 1 9728
+ 9733 17
= 1508 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9732 9739
imp 9740 89
= 1 584
refl 267
law 9743
subst 9742 267 5 9566 9744
subst 9741 5 267 9745 1650
mp 9581 9726 9746
subst 9565 267 5 9566 9747
mp 8902 1650 9748
intro 9749
mp 9479 9550 9750
intro 9751
dne 9752
intro 9753
intro 9754
gen 9755
gen 9756
mp 9251 9477 9757
intro 9758
intro 9759
mp 9273 1650 1650
intro 9761
intro 9762
mp 9275 1650 9763
intro 9764
dne 9765
mp 9273 9760 9766
intro 9767
mp 9269 1650 1650
intro 9769
intro 9770
mp 9275 1650 9771
intro 9772
dne 9773
mp 9269 9768 9774
intro 9775
mp 9276 9776 1650
mp 9476 1650 9777
intro 9778
gen 9779
mp 9278 9469 9780
intro 9781
dne 9782
mp 9254 1650 9783
intro 9784
gen 9785
mp 9230 9247 9786
intro 9787
dne 9788
mp 9228 1650 9789
intro 9790
gen 9791
mp 9141 9217 9792
intro 9793
dne 9794
intro 9795
= 25 168
imp 9797 89
all 9798
imp 9799 89
imp 186 108
imp 9800 9801
spec 124 193 9411
spec 9802 17 9803
spec 102 1 1650
mp 102 9804 9805
mp 495 9806 1650
mp 352 9796 9807
intro 9808
intro 9809
gen 9810
mp 9165 9216 9811
mp 9144 9152 9812
intro 9813
intro 9814
intro 9815
gen 9816
gen 9817
gen 9818
gen 9819
mp 736 9131 9820
intro 9821
+ 542 5
= 9823 267
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 688 9828
imp 9829 89
+ 542 17
= 9831 267
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 532 9836
imp 9837 89
= 737 9256
imp 9839 89
all 9840
imp 9841 89
* 9256 1
+ 9843 112
= 9844 584
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9842 9849
imp 9850 89
= 7 9256
imp 9852 89
all 9853
imp 9854 89
+ 9843 5
= 9856 584
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 9855 9861
imp 9862 89
imp 9863 1616
imp 9851 9864
* 9283 1
+ 9866 17
= 9867 591
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9287 9872
imp 9873 89
= 7 9283
imp 9875 89
all 9876
imp 9877 89
+ 9866 5
= 9879 591
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
imp 9878 9884
imp 9885 89
imp 9886 104
imp 9874 9887
all 9888
= 659 762
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 658 9894
imp 9895 89
= 377 762
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 375 9901
imp 9902 89
imp 9903 104
imp 9896 9904
all 9905
all 9906
spec 678 127 1650
spec 9907 252 9908
spec 9889 5 9909
spec 9865 1 9910
+ 9261 5
= 584 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9855 9917
imp 9918 89
imp 9919 9863
* 586 1
+ 9921 5
= 9922 591
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 590 9927
imp 9928 89
imp 600 9929
all 9930
= 762 259
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 257 9936
imp 9937 89
= 391 762
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 257 9943
imp 9944 89
imp 9938 9945
all 9946
all 9947
spec 683 127 1650
spec 9948 112 9949
spec 9931 17 9950
spec 9920 5 9951
mp 541 9952 1650
mp 9838 9911 9953
spec 9920 1 9951
mp 696 9955 1650
mp 9830 9954 9956
intro 9957
intro 9958
gen 9959
gen 9960
gen 9961
gen 9962
gen 9963
mp 703 9822 9964
intro 9965
mp 257 1650 1650
intro 9967
intro 9968
mp 265 1650 9969
intro 9970
dne 9971
mp 257 1650 9972
mp 263 1650 1650
intro 9974
intro 9975
mp 265 1650 9976
intro 9977
dne 9978
spec 9833 1 1650
* 500 5
+ 9981 17
= 9982 1
subst 6717 127 259 1650 6719
= 9982 42
= 542 533
spec 66 253 1650
spec 9986 1 9987
refl 391
law 9989
subst 9985 390 258 9988 9990
subst 9983 259 127 9984 9991
mp 392 9980 9992
intro 9993
mp 9835 1650 9994
intro 9995
gen 9996
mp 262 9979 9997
intro 9998
dne 9999
mp 395 9973 10000
intro 10001
intro 10002
gen 10003
gen 10004
gen 10005
gen 10006
mp 684 9966 10007
intro 10008
imp 645 89
all 10010
+ 640 17
= 641 10012
+ 1 127
= 10014 5741
= 127 112
imp 10015 10016
= 5720 13
= 267 5
imp 10018 10019
all 10020
spec 46 112 1650
spec 10021 17 10022
spec 10017 640 10023
+ 6842 127
= 10025 1
= 584 1
* 635 1
+ 10028 112
+ 6842 112
= 10029 10030
imp 352 1616
imp 121 10032
spec 214 5 1650
spec 10033 1 10034
= 737 635
imp 10036 89
all 10037
imp 10038 89
= 634 861
imp 10040 89
all 10041
imp 10042 89
+ 1003 112
= 10044 584
+ 10028 127
= 10046 584
imp 10047 204
imp 10045 10048
imp 10043 10049
= 2854 1399
imp 10051 89
all 10052
imp 10053 89
+ 1151 127
= 10055 591
* 861 1
+ 10057 267
= 10058 591
imp 10059 204
imp 10056 10060
imp 10054 10061
all 10062
= 4355 1929
imp 10064 89
all 10065
imp 10066 89
+ 1400 267
= 10068 762
* 1399 1
+ 10070 17
= 10071 762
imp 10072 204
imp 10069 10073
imp 10067 10074
all 10075
all 10076
= 634 2346
imp 10078 89
all 10079
imp 10080 89
+ 1930 112
= 10082 795
* 1929 1
+ 10084 17
= 10085 795
imp 10086 204
imp 10083 10087
imp 10081 10088
all 10089
all 10090
all 10091
= 641 1131
= 644 1131
imp 10094 204
imp 10093 10095
imp 639 10096
all 10097
all 10098
all 10099
all 10100
spec 653 267 1650
spec 10101 127 10102
spec 10092 17 10103
spec 10077 112 10104
spec 10063 1 10105
spec 10050 5 10106
mp 10039 10107 1650
mp 645 10108 1650
mp 642 10109 1650
mp 108 10035 10110
= 2854 861
imp 10112 89
all 10113
imp 10114 89
= 10025 584
= 10029 584
imp 10117 352
imp 10116 10118
imp 10115 10119
= 4355 1399
imp 10121 89
all 10122
imp 10123 89
+ 1151 267
= 10125 591
+ 10057 127
= 10127 591
imp 10128 204
imp 10126 10129
imp 10124 10130
all 10131
= 4413 1929
imp 10133 89
all 10134
imp 10135 89
+ 1400 584
= 10137 762
imp 10138 10073
imp 10136 10139
all 10140
all 10141
spec 10092 112 10103
spec 10142 17 10143
spec 10132 5 10144
spec 10120 1 10145
mp 639 10146 1650
mp 642 10147 1650
mp 645 10148 1650
mp 204 10111 10149
subst 3706 5 1 10150 3789
subst 2579 1 5 10151 2581
refl 10012
law 10153
subst 10031 5 1 10152 10154
= 1 10044
refl 644
law 10157
subst 10156 644 267 1650 10158
subst 10027 644 10012 10155 10159
subst 10026 267 10012 10160 1650
mp 10013 10024 10161
mp 1694 1650 10162
intro 10163
gen 10164
mp 10011 1650 10165
intro 10166
dne 10167
mp 37 1650 10168
intro 10169
gen 10170
mp 662 1650 10171
intro 10172
dne 10173
intro 10174
mp 670 1650 1650
intro 10176
intro 10177
mp 672 1650 10178
intro 10179
dne 10180
mp 670 10175 10181
intro 10182
mp 375 1650 1650
intro 10184
intro 10185
mp 672 1650 10186
intro 10187
dne 10188
mp 375 10183 10189
intro 10190
mp 673 10191 1650
intro 10192
mp 663 1650 1650
intro 10194
intro 10195
mp 665 1650 10196
intro 10197
dne 10198
mp 663 10193 10199
intro 10200
mp 658 1650 1650
intro 10202
intro 10203
mp 665 1650 10204
intro 10205
dne 10206
mp 658 10201 10207
intro 10208
mp 666 10209 1650
intro 10210
intro 10211
gen 10212
gen 10213
gen 10214
gen 10215
mp 679 10009 10216
intro 10217
s 10025
+ 10219 1
= 10220 10025
imp 10221 89
all 10222
imp 10223 89
spec 181 641 1650
+ 10044 1
= 10226 10025
imp 10227 89
all 10228
imp 10229 89
= 10220 10044
imp 10231 89
all 10232
imp 10233 89
+ 7210 267
s 10235
+ 10236 1
* 861 17
+ 10238 127
= 10237 10239
imp 10240 89
all 10241
imp 10242 89
+ 10239 1
= 10244 5
imp 10245 89
all 10246
imp 10247 89
= 10237 5
imp 10249 89
all 10250
imp 10251 89
imp 10248 10252
imp 10243 10253
* 1399 127
+ 10255 584
s 10256
+ 10257 1
= 10258 17
imp 10259 89
all 10260
imp 10261 89
= 10258 5
imp 10263 89
all 10264
imp 10265 89
imp 108 10266
imp 10262 10267
all 10268
s 641
spec 125 10270 1650
spec 10269 644 10271
spec 10254 641 10272
+ 6842 635
+ 10274 1
= 10275 10044
imp 10276 89
all 10277
imp 10278 89
= 10220 10274
imp 10280 89
all 10281
imp 10282 89
+ 7210 861
= 10237 10284
imp 10285 89
all 10286
imp 10287 89
+ 10284 1
= 10289 5
imp 10290 89
all 10291
imp 10292 89
imp 10293 10252
imp 10288 10294
+ 640 633
spec 10269 10296 10271
spec 10295 644 10297
+ 6842 633
+ 10299 1
= 10300 10274
imp 10301 89
all 10302
imp 10303 89
= 10220 10299
imp 10305 89
all 10306
imp 10307 89
+ 7210 635
= 10237 10309
imp 10310 89
all 10311
imp 10312 89
+ 10309 1
= 10314 5
imp 10315 89
all 10316
imp 10317 89
imp 10318 10252
imp 10313 10319
+ 640 371
spec 10269 10321 10271
spec 10320 10296 10322
= 10270 10321
= 10219 1
imp 10325 10252
spec 110 10270 1650
spec 10326 10321 10327
= 1 10299
addS 640 112
law 10330
refl 10321
law 10332
subst 10329 10321 10270 10331 10333
mp 10324 10328 10334
mp 10308 10323 10335
+ 6842 1
= 10337 6842
imp 10338 89
all 10339
imp 10340 89
+ 7210 1
= 10342 7210
imp 10343 89
all 10344
imp 10345 89
= 2854 5
imp 10347 89
all 10348
imp 10349 89
+ 7210 5
= 10314 10351
imp 10352 89
all 10353
imp 10354 89
imp 10350 10355
imp 10346 10356
+ 10255 1
= 10358 10255
imp 10359 89
all 10360
imp 10361 89
+ 10255 17
+ 10363 1
+ 10255 5
= 10364 10365
imp 10366 89
all 10367
imp 10368 89
imp 108 10369
imp 10362 10370
all 10371
+ 8267 1
= 10373 112
imp 10374 89
all 10375
imp 10376 89
+ 8267 17
+ 10378 1
= 10379 135
imp 10380 89
all 10381
imp 10382 89
imp 108 10383
imp 10377 10384
all 10385
all 10386
spec 144 640 1650
spec 10387 640 10388
spec 10372 371 10389
spec 10357 633 10390
spec 92 640 1650
mp 10341 10391 10392
mp 639 10393 1650
mp 10304 10336 10394
mp 10283 10298 10395
+ 1003 1
= 10397 10044
imp 10398 89
all 10399
imp 10400 89
= 10275 1003
imp 10402 89
all 10403
imp 10404 89
= 10289 10238
imp 10406 89
all 10407
imp 10408 89
+ 10238 1
= 10410 5
imp 10411 89
all 10412
imp 10413 89
imp 10414 10293
imp 10409 10415
+ 10255 1399
+ 10417 1
= 10418 17
imp 10419 89
all 10420
imp 10421 89
= 10418 5
imp 10423 89
all 10424
imp 10425 89
imp 108 10426
imp 10422 10427
all 10428
spec 125 10296 1650
spec 10429 643 10430
spec 10416 644 10431
* 635 168
+ 10433 1
= 10434 1003
imp 10435 89
all 10436
imp 10437 89
= 10275 10433
imp 10439 89
all 10440
imp 10441 89
* 861 371
= 10289 10443
imp 10444 89
all 10445
imp 10446 89
+ 10443 1
= 10448 5
imp 10449 89
all 10450
imp 10451 89
imp 10452 10293
imp 10447 10453
* 633 6
spec 10429 10455 10430
spec 10454 643 10456
= 10296 10455
= 10274 1
imp 10459 10293
spec 110 10296 1650
spec 10460 10455 10461
= 1 10433
mulS 633 5
law 10464
refl 10455
law 10466
subst 10463 10455 10296 10465 10467
mp 10458 10462 10468
mp 10442 10457 10469
= 10448 1151
imp 10471 89
all 10472
imp 10473 89
imp 7039 10474
imp 7209 10475
= 4413 1399
imp 10477 89
all 10478
imp 10479 89
* 1399 17
+ 10481 1
= 10482 1400
imp 10483 89
all 10484
imp 10485 89
imp 108 10486
imp 10480 10487
all 10488
= 8167 112
imp 10490 89
all 10491
imp 10492 89
* 1929 17
+ 10494 1
= 10495 148
imp 10496 89
all 10497
imp 10498 89
imp 108 10499
imp 10493 10500
all 10501
all 10502
spec 157 633 1650
spec 10503 633 10504
spec 10489 6 10505
spec 10476 1 10506
mp 7205 10507 7243
mp 186 10508 1650
mp 10438 10470 10509
mp 10405 10432 10510
= 644 644
spec 10399 17 1650
mp 10512 10513 10158
intro 10514
mp 10401 10511 10515
mp 10279 10396 10516
mp 10234 10273 10517
= 644 641
= 10044 1
imp 10520 10248
spec 110 644 1650
spec 10521 641 10522
= 1 10025
refl 641
law 10525
subst 10524 641 267 1650 10526
subst 10520 267 641 10527 1650
mp 10519 10523 10528
mp 10230 10518 10529
mp 10224 10225 10530
intro 10531
imp 204 89
spec 631 1 1650
spec 630 5 10534
mp 10533 10535 1650
mp 186 10532 10536
intro 10537
dne 10538
intro 10539
intro 10540
intro 10541
gen 10542
gen 10543
gen 10544
gen 10545
gen 10546
gen 10547
mp 654 10218 10548
intro 10549
imp 2579 89
spec 210 1 1650
spec 209 5 10552
imp 360 352
spec 206 5 1650
spec 10554 1 10555
mp 200 10556 1650
mp 204 10553 10557
imp 1616 121
spec 110 5 1650
spec 10559 1 10560
subst 2579 1 5 1650 2581
mp 104 10561 10562
mp 108 1650 10563
intro 10564
mp 10551 10558 10565
intro 10566
gen 10567
gen 10568
mp 632 10550 10569
intro 10570
+ 5 258
= 10572 127
spec 9406 258 1650
* 5 500
+ 17 10575
= 10576 1
= 25 42
spec 15 5 1650
spec 10578 258 10579
subst 10577 259 127 9984 10580
mp 10573 10574 10581
intro 10582
mp 9408 1650 10583
intro 10584
gen 10585
mp 262 9979 10586
intro 10587
dne 10588
intro 10589
gen 10590
gen 10591
gen 10592
gen 10593
mp 629 10571 10594
intro 10595
= 7 127
imp 10597 89
all 10598
imp 10599 89
* 6 267
s 10601
* 10602 1
* 9256 17
s 10604
= 10603 10605
imp 10606 89
all 10607
imp 10608 89
imp 10600 10609
all 10610
imp 10611 89
all 10612
imp 204 440
imp 317 10614
all 10615
* 6 584
s 10617
* 10618 1
* 7868 17
s 10620
= 10619 10621
imp 10622 89
all 10623
imp 10624 89
imp 495 10625
all 10626
imp 10627 89
all 10628
imp 10629 89
imp 10616 10630
imp 432 10631
spec 514 17 1650
spec 10632 5 10633
mp 565 10634 1650
mp 572 10635 1650
+ 9261 112
= 5 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 9842 10642
imp 10643 89
imp 771 8902
imp 755 10645
all 10646
all 10647
imp 10648 89
imp 10644 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
s 9981
* 499 267
+ 10656 17
* 10655 10657
+ 267 10658
= 10659 534
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
imp 532 10664
imp 10665 89
* 9283 112
s 10667
* 9282 591
+ 10669 127
* 10668 10670
+ 591 10671
= 10672 593
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 590 10677
imp 10678 89
imp 600 10679
imp 583 10680
all 10681
all 10682
imp 10683 89
imp 10666 10684
imp 10685 89
s 390
* 252 127
+ 10688 5
* 10687 10689
+ 127 10690
spec 10652 10691 1650
= 25 499
imp 10693 89
all 10694
imp 10695 89
imp 121 8095
spec 175 5 1650
spec 10697 252 10698
= 128 499
imp 10700 89
all 10701
imp 10702 89
imp 3376 121
imp 3635 10704
imp 108 707
imp 1432 10706
all 10707
spec 125 5 1650
spec 10708 112 10709
spec 10705 252 10710
mp 3372 10711 1650
+ 7766 1
= 10713 499
imp 10714 89
all 10715
imp 10716 89
= 128 7766
imp 10718 89
all 10719
imp 10720 89
* 51 267
= 1119 10722
imp 10723 89
all 10724
imp 10725 89
+ 10722 1
= 10727 5
imp 10728 89
all 10729
imp 10730 89
imp 10731 3376
imp 10726 10732
imp 108 8699
imp 3441 10734
all 10735
spec 125 112 1650
spec 10736 7338 10737
spec 10733 252 10738
= 112 7338
imp 1782 3376
spec 110 112 1650
spec 10741 7338 10742
= 1 7766
spec 56 112 1650
refl 7338
law 10746
subst 10744 7338 112 10745 10747
mp 10740 10743 10748
mp 10721 10739 10749
= 128 127
imp 10751 89
all 10752
imp 10753 89
= 304 371
imp 10755 89
all 10756
imp 10757 89
= 304 633
imp 10759 89
all 10760
imp 10761 89
= 10727 640
imp 10763 89
all 10764
imp 10765 89
imp 3376 10766
imp 10762 10767
= 304 635
imp 10769 89
all 10770
imp 10771 89
+ 6928 1
= 10773 1003
imp 10774 89
all 10775
imp 10776 89
imp 108 10777
imp 10772 10778
all 10779
= 10773 148
imp 10781 89
all 10782
imp 10783 89
imp 108 10784
imp 565 10785
all 10786
all 10787
spec 157 51 1650
spec 10788 168 10789
spec 10780 112 10790
spec 10768 112 10791
spec 308 17 1650
mp 10758 10792 10793
spec 92 112 1650
mp 10754 10794 10795
mp 10717 10750 10796
mp 10703 10712 10797
mp 10696 10699 10798
mp 532 1650 10799
* 1 10689
+ 10801 127
* 10802 253
+ 10803 5
= 10691 10804
spec 10661 10802 1650
s 542
* 10807 10657
+ 267 10808
* 1 10657
+ 10810 267
* 10811 500
+ 10812 17
= 10809 10813
s 9843
* 9255 584
+ 10816 5
* 10815 10817
+ 584 10818
* 1 10817
+ 10820 584
* 10821 9256
+ 10822 5
= 10819 10823
all 10824
s 9866
* 9282 17
+ 10827 5
* 10826 10828
+ 17 10829
* 1 10828
+ 10831 17
* 10832 9283
+ 10833 5
= 10830 10834
all 10835
all 10836
spec 527 252 1650
spec 10837 127 10838
spec 10825 5 10839
spec 10814 1 10840
mp 10805 10806 10841
intro 10842
mp 10663 10800 10843
intro 10844
mp 10666 1650 10845
= 9921 10671
imp 10847 89
all 10848
imp 10849 89
* 8429 1
= 10851 5
imp 10852 89
all 10853
imp 10854 89
+ 762 5
= 10856 8466
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
imp 8465 10861
imp 10862 89
imp 10855 10863
imp 8473 10864
+ 10816 112
* 10605 10866
= 169 8475
imp 10868 89
all 10869
imp 10870 89
+ 8480 17
= 795 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10871 10877
imp 10878 89
* 8475 1
= 10880 5
imp 10881 89
all 10882
imp 10883 89
+ 795 5
= 10885 10872
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
imp 10871 10890
imp 10891 89
imp 10884 10892
imp 10879 10893
all 10894
= 169 9023
imp 10896 89
all 10897
imp 10898 89
+ 9028 17
= 1131 10900
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 10899 10905
imp 10906 89
* 9023 1
= 10908 5
imp 10909 89
all 10910
imp 10911 89
+ 1131 5
= 10913 10900
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 10899 10918
imp 10919 89
imp 10912 10920
imp 10907 10921
all 10922
all 10923
= 1508 534
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 532 10929
imp 10930 89
+ 1508 5
= 10932 534
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
imp 532 10937
imp 10938 89
imp 546 10939
imp 10931 10940
all 10941
all 10942
all 10943
spec 560 584 1650
spec 10944 267 10945
spec 10924 5 10946
spec 10895 1 10947
spec 10865 10867 10948
mp 600 10949 1650
= 9921 10668
imp 10951 89
all 10952
imp 10953 89
* 861 591
s 10955
* 10956 127
s 10957
= 10851 10958
imp 10959 89
all 10960
imp 10961 89
* 10958 5
= 10851 10963
imp 10964 89
all 10965
imp 10966 89
imp 10962 10967
= 10880 17
imp 10969 89
all 10970
imp 10971 89
= 10880 69
imp 10973 89
all 10974
imp 10975 89
imp 10972 10976
all 10977
spec 337 10602 1650
spec 10978 10605 10979
spec 10968 10866 10980
= 7 584
imp 10982 89
all 10983
imp 10984 89
* 6 591
s 10986
* 10987 1
= 10988 10958
imp 10989 89
all 10990
imp 10991 89
imp 10985 10992
spec 10993 5 1650
mp 583 10994 1650
mp 10954 10981 10995
mp 10850 10950 10996
intro 10997
intro 10998
gen 10999
gen 11000
mp 10683 10846 11001
intro 11002
mp 10686 10692 11003
intro 11004
mp 10654 1650 11005
intro 11006
gen 11007
mp 10613 10636 11008
intro 11009
dne 11010
intro 11011
intro 11012
intro 11013
gen 11014
gen 11015
gen 11016
gen 11017
mp 624 10596 11018
intro 11019
mp 532 1650 1650
intro 11021
intro 11022
mp 540 1650 11023
intro 11024
dne 11025
mp 532 1650 11026
mp 538 1650 1650
intro 11028
intro 11029
mp 540 1650 11030
intro 11031
dne 11032
+ 584 17
= 11034 10637
imp 11035 89
all 11036
imp 11037 89
= 9843 17
imp 11039 89
all 11040
+ 591 112
+ 9288 127
= 11042 11043
imp 11044 89
all 11045
imp 11046 89
* 8 9256
+ 11048 112
= 11034 11049
spec 11045 8 1650
* 18 9283
+ 11052 127
= 5741 11053
* 5 9256
+ 11055 112
= 1 591
refl 584
law 11058
subst 11057 584 11056 1650 11059
* 17 9283
+ 11061 127
+ 11062 1
= 11063 11053
* 9283 5
= 1 11065
refl 9843
law 11067
subst 11066 9843 17 1650 11068
subst 6472 17 9843 11069 6480
+ 11062 11065
= 11071 1
* 1 4804
* 5 4804
+ 268 112
+ 11074 11075
+ 5 11076
+ 1738 11077
+ 11073 11078
+ 1 11079
= 1 11053
= 11053 1
+ 11074 268
+ 5 11083
+ 1738 11084
+ 11073 11085
+ 1 11086
+ 11087 112
* 267 584
* 5 11089
* 17 11089
+ 11091 6470
+ 17 11092
+ 909 11093
+ 11090 11094
+ 5 11095
+ 11096 127
= 11097 1
+ 11086 112
+ 1 11099
+ 11095 127
+ 5 11101
= 11102 8
= 11101 1
+ 11085 112
+ 11073 11105
+ 11094 127
+ 11090 11107
+ 11090 1
= 11108 11109
= 11107 1
+ 11084 112
+ 1738 11112
+ 11093 127
+ 909 11114
+ 909 1
= 11115 11116
= 11114 1
+ 11083 112
+ 5 11119
+ 11092 127
+ 17 11121
= 11122 25
+ 11092 1
+ 6470 1
+ 11091 11125
= 11124 11126
* 584 591
* 112 11128
+ 11129 5
+ 11130 1
+ 11129 8
= 11131 11132
all 11133
spec 23 11074 1650
spec 11134 268 11135
spec 11127 112 11136
refl 11120
law 11138
subst 11123 11119 11076 11137 11139
+ 11093 1
+ 17 11124
= 11141 11142
+ 112 8
= 159 11144
all 11145
spec 23 5 1650
spec 11146 11083 11147
spec 11143 112 11148
subst 11118 11120 11077 11140 11149
refl 11113
law 11151
subst 11117 11112 11077 11150 11152
+ 11094 1
+ 909 11141
= 11154 11155
+ 4178 5
+ 11157 1
+ 4178 8
= 11158 11159
all 11160
spec 23 1738 1650
spec 11161 11084 11162
spec 11156 112 11163
subst 11111 11113 11078 11153 11164
refl 11106
law 11166
subst 11110 11105 11078 11165 11167
+ 11095 1
+ 11090 11154
= 11169 11170
* 17 11128
+ 11172 5
+ 11173 1
+ 11172 8
= 11174 11175
all 11176
spec 23 11073 1650
spec 11177 11085 11178
spec 11171 112 11179
subst 11104 11106 11079 11168 11180
refl 11100
law 11182
subst 11103 11099 11079 11181 11183
+ 11096 1
+ 5 11169
= 11185 11186
spec 23 1 1650
spec 22 11086 11188
spec 11187 112 11189
subst 11098 11100 11080 11184 11190
= 11053 10014
= 11052 1
+ 4804 267
+ 51 11194
* 13 11195
+ 5 17
+ 11089 584
+ 51 11198
* 11197 11199
= 11200 1
+ 11073 1738
+ 1 11202
+ 11203 11084
+ 11090 909
+ 5 11205
+ 11206 11093
= 11207 1
+ 11202 11084
+ 1 11209
+ 11205 11093
+ 5 11211
= 11212 8
+ 11205 1
+ 11090 11116
= 11214 11215
spec 11177 1738 11178
spec 11216 11084 11217
refl 11210
law 11219
subst 11213 11209 11086 11218 11220
+ 11206 1
+ 5 11214
= 11222 11223
spec 22 11202 11188
spec 11224 11084 11225
subst 11208 11210 11087 11221 11226
* 1 11195
* 5 11195
+ 11228 11229
* 5 11199
* 17 11199
+ 11231 11232
= 11233 1
+ 11203 11229
+ 11206 11232
= 11236 11222
= 11232 1
* 5 51
* 5 11194
+ 11239 11240
* 17 51
* 17 11198
+ 11242 11243
= 11244 1
+ 5 11240
+ 17 11243
= 11247 25
+ 11089 1
* 17 11249
+ 11091 70
= 11250 11251
* 112 8
+ 148 326
= 11253 11254
all 11255
spec 74 5 1650
spec 11256 4804 11257
spec 11252 267 11258
refl 11246
law 11260
subst 11248 11240 11083 11259 11261
+ 1 11243
= 11244 11263
refl 11241
law 11265
subst 11264 11239 5 5450 11266
subst 11245 11246 11084 11262 11267
* 17 304
+ 11242 70
= 11269 11270
spec 11256 51 11257
spec 11271 11194 11272
subst 11238 11241 11084 11268 11273
refl 11235
law 11275
subst 11237 11229 11084 11274 11276
+ 1 11232
= 11233 11278
= 11231 1
* 1 11194
+ 52 11281
* 5 11198
+ 11239 11283
= 11284 1
+ 1 11281
+ 5 11283
= 11287 8
* 5 11249
+ 11090 59
= 11289 11290
spec 74 1 1650
spec 73 4804 11292
spec 11291 267 11293
refl 11286
law 11295
subst 11288 11281 11202 11294 11296
+ 1 11283
= 11284 11298
spec 53 1 1650
refl 11282
law 11301
subst 11299 52 1 11300 11302
subst 11285 11286 11203 11297 11303
* 5 304
+ 11239 59
= 11305 11306
spec 73 51 11292
spec 11307 11194 11308
subst 11280 11282 11203 11304 11309
refl 11230
law 11311
subst 11279 11228 11203 11310 11312
subst 11234 11235 11204 11277 11313
* 11197 1
+ 59 70
= 11315 11316
spec 80 1 1650
spec 79 5 11318
spec 11317 11195 11319
subst 11201 11230 11204 11314 11320
subst 11201 11204 11087 11227 11321
* 13 9256
* 11197 9283
= 11324 11315
= 9283 1
+ 11194 51
+ 11198 51
= 11328 1
+ 51 267
+ 4804 11330
+ 11089 304
+ 51 11249
= 11332 11333
+ 11128 8
+ 11128 1
+ 5 11336
= 11335 11337
all 11338
spec 34 4804 1650
spec 11339 51 11340
spec 11334 267 11341
+ 4804 5784
+ 584 51
+ 11089 11344
= 11345 11249
+ 1 584
= 1500 11347
spec 15 267 1650
spec 11348 51 11349
refl 11343
law 11351
subst 11346 5784 11330 11350 11352
+ 11198 1
+ 11089 1500
= 11354 11355
+ 11128 5
+ 11357 1
= 11358 11335
all 11359
spec 23 4804 1650
spec 11360 267 11361
spec 11356 51 11362
subst 11329 11343 11331 11353 11363
subst 11329 11331 11195 11342 11364
s 11194
= 1 11328
+ 11194 0
s 11368
+ 11198 0
s 11370
= 11371 193
add0 11194
law 11373
refl 11369
law 11375
subst 11372 11368 11194 11374 11376
addS 11194 0
law 11378
subst 11329 11369 11366 11377 11379
refl 11327
law 11381
subst 11367 11327 11366 11380 11382
= 9283 193
= 9282 1
* 5770 267
* 11330 584
= 11387 1
+ 267 4804
spec 11348 4804 11349
+ 10722 4804
* 51 584
+ 11392 11089
+ 1 11089
= 11393 11394
spec 56 267 1650
refl 11391
law 11397
subst 11395 10722 267 11396 11398
* 11330 1
+ 55 1191
= 11400 11401
+ 51 5
* 11403 1
+ 55 59
= 11404 11405
all 11406
spec 80 51 1650
spec 11407 127 11408
spec 11402 267 11409
subst 11388 11391 11389 11399 11410
subst 11388 11389 11194 11390 11411
= 9282 1824
= 635 1
= 1 5784
= 5784 1
+ 127 0
s 11417
= 5361 193
add0 127
law 11420
refl 11418
law 11422
subst 11419 11417 127 11421 11423
addS 127 0
law 11425
subst 11416 11418 633 11424 11426
refl 5782
law 11428
subst 11415 5782 633 11427 11429
subst 11414 5782 5770 5787 11430
refl 9255
law 11432
subst 11413 633 5770 11431 11433
subst 11385 11386 11194 11412 11434
refl 9256
law 11436
subst 11384 9255 11194 11435 11437
subst 11326 11366 11327 11383 11438
subst 11326 11327 11195 11365 11439
refl 11323
law 11441
subst 11325 9256 11195 11440 11442
= 11052 9288
spec 10578 1 10579
refl 11048
law 11446
subst 11444 8 13 11445 11447
subst 11193 11323 11196 11443 11448
subst 11193 11196 11087 11322 11449
refl 11049
law 11451
subst 11192 11048 11087 11450 11452
subst 11082 11088 11080 11191 11453
subst 11081 11049 11080 11454 11452
+ 11077 11203
+ 6470 127
+ 11091 11457
+ 17 11458
+ 11459 11206
= 11460 1
+ 1738 11076
+ 11073 11462
+ 1 11463
+ 5 11464
+ 909 11458
+ 11090 11466
+ 5 11467
+ 17 11468
= 11469 1
+ 5 11463
+ 1 11471
+ 17 11467
+ 5 11473
= 11474 8
= 11473 1
+ 5 11462
+ 11073 11477
+ 17 11466
+ 11090 11479
= 11480 11109
+ 17 11116
+ 909 25
= 11482 11483
+ 5 113
= 11144 11485
all 11486
spec 34 5 1650
spec 11487 1738 11488
spec 11484 11076 11489
refl 11478
law 11491
subst 11481 11477 11078 11490 11492
+ 17 11109
+ 11090 25
= 11494 11495
spec 11487 11073 11488
spec 11496 11462 11497
subst 11476 11478 11079 11493 11498
refl 11472
law 11500
subst 11475 11471 11079 11499 11501
spec 11487 1 11488
spec 32 11463 11503
subst 11470 11472 11080 11502 11504
+ 11076 11203
+ 5 11506
+ 11458 11206
+ 17 11508
= 11509 25
= 11508 1
+ 1738 11075
+ 11073 11512
+ 1 11513
+ 11074 11514
+ 909 11457
+ 11090 11516
+ 5 11517
+ 11091 11518
= 11519 1
+ 11074 11513
+ 1 11521
+ 11091 11517
+ 5 11523
= 11524 8
= 11523 1
+ 11074 11512
+ 11073 11527
+ 11091 11516
+ 11090 11529
= 11530 11109
+ 11091 11116
+ 11091 1
+ 909 11533
= 11532 11534
+ 11129 1
+ 5 11536
= 11132 11537
all 11538
spec 34 11074 1650
spec 11539 1738 11540
spec 11535 11075 11541
refl 11528
law 11543
subst 11531 11527 11462 11542 11544
+ 11091 11109
+ 11090 11533
= 11546 11547
spec 11539 11073 11540
spec 11548 11512 11549
subst 11526 11528 11463 11545 11550
refl 11522
law 11552
subst 11525 11521 11463 11551 11553
+ 11091 8
+ 5 11533
= 11555 11556
spec 11539 1 11540
spec 11557 11513 11558
subst 11520 11522 11464 11554 11559
+ 11075 11203
+ 11074 11561
+ 11457 11206
+ 11091 11563
= 11564 11533
= 11563 1
+ 1738 112
+ 11073 11567
+ 1 11568
+ 268 11569
+ 909 127
+ 11090 11571
+ 5 11572
+ 6470 11573
= 11574 1
+ 268 11568
+ 1 11576
+ 6470 11572
+ 5 11578
= 11579 8
= 11578 1
+ 268 11567
+ 11073 11582
+ 6470 11571
+ 11090 11584
= 11585 11109
+ 6470 11116
+ 909 11125
= 11587 11588
+ 7488 8
+ 7488 1
+ 5 11591
= 11590 11592
all 11593
spec 34 268 1650
spec 11594 1738 11595
spec 11589 112 11596
refl 11583
law 11598
subst 11586 11582 11512 11597 11599
+ 6470 11109
+ 11090 11125
= 11601 11602
spec 11594 11073 11595
spec 11603 11567 11604
subst 11581 11583 11513 11600 11605
refl 11577
law 11607
subst 11580 11576 11513 11606 11608
+ 6470 8
+ 5 11125
= 11610 11611
spec 11594 1 11595
spec 11612 11568 11613
subst 11575 11577 11514 11609 11614
+ 112 11203
+ 268 11616
+ 127 11206
+ 6470 11618
= 11619 11125
= 11618 1
+ 112 11202
+ 1 11622
+ 127 11205
+ 5 11624
= 11625 8
= 11624 1
+ 112 1738
+ 11073 11628
+ 127 909
+ 11090 11630
= 11631 11109
= 128 10014
spec 15 112 1650
spec 11633 1738 11634
refl 11629
law 11636
subst 11632 11628 11567 11635 11637
+ 127 11109
+ 11090 128
= 11639 11640
+ 267 8
+ 5 1119
= 11642 11643
all 11644
spec 34 112 1650
spec 11645 11073 11646
spec 11641 1738 11647
subst 11627 11629 11568 11638 11648
refl 11623
law 11650
subst 11626 11622 11568 11649 11651
spec 11645 1 11646
spec 5777 11202 11653
subst 11621 11623 11569 11652 11654
refl 11617
law 11656
subst 11620 11616 11569 11655 11657
+ 11457 1
+ 6470 128
= 11659 11660
+ 7488 5
+ 11662 1
= 11663 11590
all 11664
spec 23 268 1650
spec 11665 112 11666
spec 11661 11203 11667
subst 11566 11617 11570 11658 11668
subst 11566 11570 11514 11615 11669
refl 11562
law 11671
subst 11565 11561 11514 11670 11672
+ 11458 1
+ 11091 11659
= 11674 11675
spec 11134 11075 11135
spec 11676 11203 11677
subst 11511 11562 11515 11673 11678
subst 11511 11515 11464 11560 11679
refl 11507
law 11681
subst 11510 11506 11464 11680 11682
+ 11459 1
+ 17 11674
= 11684 11685
spec 11146 11076 11147
spec 11686 11203 11687
subst 11461 11507 11465 11683 11688
subst 11461 11465 11080 11505 11689
+ 11077 9843
+ 11459 11065
= 11692 11684
= 11065 1
* 11195 1
* 11199 5
= 11696 1
* 11194 1
+ 55 11698
* 11198 5
+ 233 11700
= 11701 1
+ 1 11698
+ 5 11700
= 11704 8
= 11700 1
+ 4850 1191
* 11089 5
+ 11708 6053
= 11709 1
+ 11073 1191
+ 11090 6053
= 11712 11109
= 1551 1824
spec 66 267 1650
spec 11714 1 11715
refl 11711
law 11717
subst 11713 1191 1738 11716 11718
+ 1 6053
= 11709 11720
= 11708 1
* 127 1738
* 267 909
= 11724 1
* 1697 267
* 268 1
* 5 1191
= 11727 11728
spec 85 127 5651
spec 11729 267 11730
* 1097 267
* 4833 584
= 11733 1824
spec 3340 1 3341
refl 11732
law 11736
subst 11734 1097 1697 11735 11737
= 1 11733
spec 6057 1 6058
spec 4836 267 11740
subst 11739 11732 11723 11741 11737
subst 11725 11732 11726 11738 11742
subst 11725 11726 11073 11731 11743
* 267 6053
= 11745 1191
refl 4851
law 11747
subst 11746 1191 1738 11716 11748
* 11089 1
* 267 1551
= 11750 11751
spec 6057 267 6058
spec 11752 1 11753
subst 11722 4851 11723 11749 11754
subst 11722 11723 11073 11744 11755
refl 11707
law 11757
subst 11721 4850 11073 11756 11758
subst 11710 11711 11202 11719 11759
* 11198 1
+ 11750 1551
= 11761 11762
* 11357 1
* 11128 1
+ 11765 59
= 11764 11766
all 11767
spec 80 4804 1650
spec 11768 267 11769
spec 11763 1 11770
subst 11706 11707 11202 11760 11771
refl 11703
law 11773
subst 11705 11698 11202 11772 11774
+ 1 11700
= 11701 11776
spec 56 1 1650
refl 11699
law 11779
subst 11777 55 1 11778 11780
subst 11702 11703 11203 11775 11781
* 11199 1
+ 55 11761
= 11783 11784
spec 11407 11194 11408
spec 11785 1 11786
subst 11697 11699 11203 11782 11787
= 11065 64
subst 11789 9256 11195 11440 11068
subst 11694 11695 11203 11788 11790
refl 11691
law 11792
subst 11693 9843 11203 11791 11793
+ 1 11065
= 11071 11795
= 11062 1
= 11062 10014
= 11061 1
= 11061 70
refl 11055
law 11801
subst 11800 9256 11195 11440 11802
subst 11799 11229 11084 11274 11803
refl 11056
law 11805
subst 11798 11055 11084 11804 11806
subst 11797 11112 11077 11150 11807
+ 11056 9843
refl 11809
law 11810
subst 11796 11056 11077 11808 11811
subst 11072 11691 11456 11794 11812
subst 11072 11456 11080 11690 11813
subst 11072 11080 11049 11455 11814
subst 11064 9843 17 11070 11815
subst 11054 11056 584 11060 11816
mp 11050 11051 11817
intro 11818
mp 11047 1650 11819
intro 11820
gen 11821
mp 11041 1650 11822
intro 11823
dne 11824
mp 11038 1650 11825
intro 11826
gen 11827
mp 537 11033 11828
intro 11829
dne 11830
mp 551 11027 11831
intro 11832
intro 11833
intro 11834
gen 11835
gen 11836
gen 11837
gen 11838
gen 11839
mp 561 11020 11840
intro 11841
+ 4792 17
* 738 11843
+ 112 11844
= 11845 1
* 1 4810
* 1 2617
* 112 112
* 17 11849
* 1 11850
+ 17 2617
+ 5 11852
+ 11851 11853
+ 11848 11854
+ 11847 11855
+ 64 11856
* 5 11843
+ 11858 112
* 11859 633
+ 11860 17
= 1 11861
= 11861 1
+ 11851 11852
+ 11848 11864
+ 11847 11865
+ 64 11866
+ 11867 5
* 5 4794
* 127 127
* 112 11870
* 5 11871
+ 112 4800
+ 11872 11873
+ 4801 11874
+ 11869 11875
+ 2609 11876
+ 11877 17
= 11878 1
+ 11866 5
+ 64 11880
+ 11876 17
+ 2609 11882
+ 2609 1
= 11883 11884
= 11882 1
+ 11865 5
+ 11847 11887
+ 11875 17
+ 11869 11889
+ 11869 1
= 11890 11891
= 11889 1
+ 11864 5
+ 11848 11894
+ 11874 17
+ 4801 11896
+ 4801 1
= 11897 11898
= 11896 1
+ 11852 5
+ 11851 11901
+ 11873 17
+ 11872 11903
+ 11872 1
= 11904 11905
= 11903 1
+ 5 2617
+ 17 11908
+ 112 25
+ 17 113
= 11910 11911
spec 5778 5 5779
spec 11912 2617 11913
+ 2617 5
+ 17 11915
+ 4800 17
+ 112 11917
= 11918 113
+ 4800 1
+ 1 4800
= 11920 11921
spec 15 2617 1650
spec 11922 5 11923
refl 11916
law 11925
subst 11919 11915 11908 11924 11926
+ 11873 1
+ 112 11920
= 11928 11929
spec 5797 2617 5798
spec 11930 5 11931
subst 11907 11916 11909 11927 11932
subst 11907 11909 11853 11914 11933
refl 11902
law 11935
subst 11906 11901 11853 11934 11936
+ 11874 1
+ 11872 11928
= 11938 11939
* 267 267
* 127 11941
* 17 11942
+ 11943 5
+ 11944 1
+ 11943 8
= 11945 11946
all 11947
spec 23 11851 1650
spec 11948 11852 11949
spec 11940 5 11950
subst 11900 11902 11854 11937 11951
refl 11895
law 11953
subst 11899 11894 11854 11952 11954
+ 11875 1
+ 4801 11938
= 11956 11957
* 17 4804
+ 11959 5
+ 11960 1
+ 11959 8
= 11961 11962
all 11963
spec 23 11848 1650
spec 11964 11864 11965
spec 11958 5 11966
subst 11893 11895 11855 11955 11967
refl 11888
law 11969
subst 11892 11887 11855 11968 11970
+ 11876 1
+ 11869 11956
= 11972 11973
* 17 869
+ 11975 5
+ 11976 1
+ 11975 8
= 11977 11978
all 11979
spec 23 11847 1650
spec 11980 11865 11981
spec 11974 5 11982
subst 11886 11888 11856 11971 11983
refl 11881
law 11985
subst 11885 11880 11856 11984 11986
+ 11877 1
+ 2609 11972
= 11988 11989
+ 11915 1
+ 2617 8
= 11991 11992
all 11993
spec 23 64 1650
spec 11994 11866 11995
spec 11990 5 11996
subst 11879 11881 11857 11987 11997
= 11861 42
= 11860 1
+ 11848 17
+ 64 12001
* 12002 5714
+ 4801 112
+ 2609 12004
* 12005 5770
= 12006 1
+ 64 11847
+ 12008 11865
+ 2609 11869
+ 12010 1
+ 2609 11891
= 12011 12012
spec 11994 11847 11995
spec 12013 11865 12014
* 64 5714
* 12001 5714
+ 12016 12017
* 2609 5770
* 12004 5770
+ 12019 12020
= 12021 1
+ 12008 12017
+ 12010 12020
= 12024 12011
= 12020 1
+ 11848 11851
+ 12027 11852
+ 4801 11872
+ 12029 1
+ 4801 11905
= 12030 12031
spec 11964 11851 11965
spec 12032 11852 12033
* 11848 5714
* 17 5714
+ 12035 12036
* 4801 5770
* 112 5770
+ 12038 12039
= 12040 1
+ 12027 12036
+ 12029 12039
= 12043 12030
= 12039 1
+ 11242 2617
* 112 51
+ 12047 4800
= 12048 11921
spec 53 17 1650
refl 12046
law 12051
subst 12049 11242 17 12050 12052
* 112 304
+ 12047 326
= 12054 12055
* 127 8
+ 4202 1097
= 12057 12058
all 12059
spec 74 17 1650
spec 12060 51 12061
spec 12056 112 12062
subst 12045 12046 11852 12053 12063
refl 12042
law 12065
subst 12044 12036 11852 12064 12066
+ 1 12039
= 12040 12068
= 12038 1
* 11848 51
* 11848 112
+ 12071 12072
* 4801 51
* 4801 127
+ 12074 12075
= 12076 1
+ 11848 12072
+ 4801 12075
= 12079 11898
= 12075 1
* 2617 112
* 1 12082
* 4800 127
* 5 12084
= 12085 59
* 4800 1
* 112 1097
= 12087 12088
all 5662
spec 86 17 1650
spec 12090 112 12091
spec 12089 112 12092
refl 12083
law 12094
subst 12086 12082 11850 12093 12095
* 4801 1
* 5 12087
= 12097 12098
spec 85 2617 5651
spec 12099 112 12100
subst 12081 12083 11851 12096 12101
refl 12078
law 12103
subst 12080 12072 11851 12102 12104
+ 1 12075
= 12076 12106
spec 53 11848 1650
refl 12073
law 12109
subst 12107 12071 11848 12108 12110
subst 12077 12078 12027 12105 12111
* 4801 304
+ 12074 12097
= 12113 12114
* 11959 8
* 11959 5
* 11959 1
+ 12117 12118
= 12116 12119
all 12120
spec 74 11848 1650
spec 12121 51 12122
spec 12115 112 12123
subst 12070 12073 12027 12112 12124
refl 12037
law 12126
subst 12069 12035 12027 12125 12127
subst 12041 12042 12028 12067 12128
* 12004 1
+ 12097 326
= 12130 12131
* 11960 1
+ 12118 59
= 12133 12134
all 12135
spec 80 11848 1650
spec 12136 17 12137
spec 12132 5714 12138
subst 12026 12037 12028 12129 12139
subst 12026 12028 11865 12034 12140
refl 12023
law 12142
subst 12025 12017 11865 12141 12143
+ 1 12020
= 12021 12145
= 12019 1
* 64 51
* 64 112
+ 12148 12149
* 2609 51
* 2609 127
+ 12151 12152
= 12153 1
+ 64 12149
+ 2609 12152
= 12156 11884
* 2609 1
* 5 70
= 12158 12159
spec 85 5 5651
spec 12160 112 12161
refl 12155
law 12163
subst 12157 12149 11847 12162 12164
+ 1 12152
= 12153 12166
spec 53 64 1650
refl 12150
law 12169
subst 12167 12148 64 12168 12170
subst 12154 12155 12008 12165 12171
* 2609 304
+ 12151 12158
= 12173 12174
* 2617 8
* 2617 5
* 2617 1
+ 12177 12178
= 12176 12179
all 12180
spec 74 64 1650
spec 12181 51 12182
spec 12175 112 12183
subst 12147 12150 12008 12172 12184
refl 12018
law 12186
subst 12146 12016 12008 12185 12187
subst 12022 12023 12009 12144 12188
* 12005 1
+ 12158 12130
= 12190 12191
* 11915 1
+ 12178 59
= 12193 12194
all 12195
spec 80 64 1650
spec 12196 12001 12197
spec 12192 5714 12198
subst 12007 12018 12009 12189 12199
subst 12007 12009 11867 12015 12200
* 12002 371
* 12005 633
= 12203 12190
= 633 1
spec 11633 51 11634
= 1 5782
= 5782 1
= 11418 193
add0 112
law 12210
refl 5749
law 12212
subst 12209 5470 112 12211 12213
addS 112 0
law 12215
subst 12208 5749 371 12214 12216
refl 5745
law 12218
subst 12207 5745 371 12217 12219
subst 12205 5745 5714 12206 12220
refl 12202
law 12222
subst 12204 371 5714 12221 12223
* 1 633
= 11860 12225
= 11859 1
+ 64 11848
+ 12228 17
+ 2609 4801
+ 12230 1
+ 2609 11898
= 12231 12232
spec 11994 11848 11995
spec 12233 17 12234
= 11859 5741
= 11858 1
* 1 11908
* 5 25
+ 2609 59
= 12239 12240
spec 73 5 11292
spec 12241 2617 12242
= 11858 59
= 11843 1
= 11843 42
spec 4824 17 4825
refl 517
law 12248
subst 12246 421 2617 12247 12249
subst 12245 11915 11908 11924 12250
refl 520
law 12252
subst 12244 517 11908 12251 12253
subst 12237 12238 12228 12243 12254
refl 521
law 12256
subst 12236 520 12228 12255 12257
subst 12227 12229 12002 12235 12258
refl 522
law 12260
subst 12226 521 12002 12259 12261
subst 12000 12202 12003 12224 12262
subst 12000 12003 11867 12201 12263
refl 523
law 12265
subst 11999 522 11867 12264 12266
subst 11863 11868 11857 11998 12267
subst 11862 523 11857 12268 12266
+ 11851 11908
+ 11848 12270
+ 11847 12271
+ 64 12272
+ 17 12273
+ 17 4800
+ 11872 12275
+ 4801 12276
+ 11869 12277
+ 2609 12278
+ 112 12279
= 12280 1
+ 17 12272
+ 64 12282
+ 112 12278
+ 2609 12284
= 12285 11884
= 12284 1
+ 17 12271
+ 11847 12288
+ 112 12277
+ 11869 12290
= 12291 11891
= 12290 1
+ 17 12270
+ 11848 12294
+ 112 12276
+ 4801 12296
= 12297 11898
= 12296 1
+ 11851 11909
+ 112 12275
+ 11872 12301
= 12302 11905
refl 12300
law 12304
subst 12303 11909 11853 11914 12305
+ 112 11905
+ 11872 113
= 12307 12308
spec 5778 11851 5779
spec 12309 11908 12310
subst 12299 12300 11854 12306 12311
refl 12295
law 12313
subst 12298 12294 11854 12312 12314
+ 112 11898
+ 4801 113
= 12316 12317
spec 5778 11848 5779
spec 12318 12270 12319
subst 12293 12295 11855 12315 12320
refl 12289
law 12322
subst 12292 12288 11855 12321 12323
+ 112 11891
+ 11869 113
= 12325 12326
spec 5778 11847 5779
spec 12327 12271 12328
subst 12287 12289 11856 12324 12329
refl 12283
law 12331
subst 12286 12282 11856 12330 12332
+ 112 11884
+ 2609 113
= 12334 12335
spec 5778 64 5779
spec 12336 12272 12337
subst 12281 12283 11857 12333 12338
= 11845 113
= 11844 1
+ 1 1030
+ 51 12342
* 12343 11908
+ 5 2605
+ 51 12345
* 12346 12275
= 12347 1
+ 11847 12027
+ 64 12349
+ 11908 12350
+ 11869 12029
+ 2609 12352
+ 12275 12353
= 12354 1
+ 11851 2617
+ 11848 12356
+ 11847 12357
+ 64 12358
+ 5 12359
+ 11872 4800
+ 4801 12361
+ 11869 12362
+ 2609 12363
+ 17 12364
= 12365 1
+ 5 12358
+ 64 12367
+ 17 12363
+ 2609 12369
= 12370 11884
= 12369 1
+ 5 12357
+ 11847 12373
+ 17 12362
+ 11869 12375
= 12376 11891
= 12375 1
+ 5 12356
+ 11848 12379
+ 17 12361
+ 4801 12381
= 12382 11898
+ 17 11905
+ 11872 25
= 12384 12385
spec 11487 11851 11488
spec 12386 2617 12387
refl 12380
law 12389
subst 12383 12379 12270 12388 12390
+ 17 11898
+ 4801 25
= 12392 12393
spec 11487 11848 11488
spec 12394 12356 12395
subst 12378 12380 12271 12391 12396
refl 12374
law 12398
subst 12377 12373 12271 12397 12399
+ 17 11891
+ 11869 25
= 12401 12402
spec 11487 11847 11488
spec 12403 12357 12404
subst 12372 12374 12272 12400 12405
refl 12368
law 12407
subst 12371 12367 12272 12406 12408
+ 17 11884
+ 2609 25
= 12410 12411
spec 11487 64 11488
spec 12412 12358 12413
subst 12366 12368 12273 12409 12414
+ 2617 12350
+ 5 12416
+ 4800 12353
+ 17 12418
= 12419 25
= 12418 1
+ 2617 12349
+ 64 12422
+ 4800 12352
+ 2609 12424
= 12425 11884
= 12424 1
+ 2617 12027
+ 11847 12428
+ 4800 12029
+ 11869 12430
= 12431 11891
= 12430 1
+ 2617 11851
+ 11848 12434
+ 4800 11872
+ 4801 12436
= 12437 11898
spec 11922 11851 11923
refl 12435
law 12440
subst 12438 12434 12356 12439 12441
+ 4800 11898
+ 4801 11920
= 12443 12444
+ 4804 8
+ 4804 1
+ 5 12447
= 12446 12448
all 12449
spec 34 2617 1650
spec 12450 11848 12451
spec 12445 11851 12452
subst 12433 12435 12357 12442 12453
refl 12429
law 12455
subst 12432 12428 12357 12454 12456
+ 4800 11891
+ 11869 11920
= 12458 12459
spec 12450 11847 12451
spec 12460 12027 12461
subst 12427 12429 12358 12457 12462
refl 12423
law 12464
subst 12426 12422 12358 12463 12465
+ 4800 11884
+ 2609 11920
= 12467 12468
spec 12450 64 12451
spec 12469 12349 12470
subst 12421 12423 12359 12466 12471
refl 12417
law 12473
subst 12420 12416 12359 12472 12474
+ 12275 1
+ 17 11920
= 12476 12477
spec 11146 2617 11147
spec 12478 12350 12479
subst 12355 12417 12360 12475 12480
subst 12355 12360 12273 12415 12481
* 51 11908
* 12342 11908
+ 12483 12484
* 51 12275
* 12345 12275
+ 12486 12487
= 12488 1
+ 11908 12484
+ 12275 12487
= 12491 12476
= 12487 1
+ 11847 11851
+ 12228 12494
+ 11869 11872
+ 12230 12496
= 12497 1
+ 11848 12494
+ 64 12499
+ 4801 12496
+ 2609 12501
= 12502 11884
+ 4801 11891
+ 11869 11898
= 12504 12505
+ 11959 1
+ 5 12507
= 11962 12508
all 12509
spec 34 11848 1650
spec 12510 11847 12511
spec 12506 11851 12512
refl 12500
law 12514
subst 12503 12499 12349 12513 12515
spec 12233 12494 12234
subst 12498 12500 12350 12516 12517
* 1030 11908
+ 12238 12519
* 5 12275
* 2605 12275
+ 12521 12522
= 12523 1
+ 12228 12519
+ 12230 12522
= 12526 12231
= 12522 1
* 1030 5
* 1030 2617
+ 12529 12530
* 2605 17
* 2605 4800
+ 12532 12533
= 12534 1
+ 11847 12530
+ 11869 12533
= 12537 11891
= 12533 1
* 112 2617
* 1 12540
* 127 4800
* 5 12542
= 12543 59
= 12542 1
* 421 112
* 4792 127
= 12547 1697
refl 12546
law 12549
subst 12548 421 2617 12247 12550
= 1 12547
* 4792 1
* 127 326
= 12553 12554
spec 4837 17 4838
spec 12555 112 12556
subst 12552 12546 12540 12557 12550
subst 12545 12546 12082 12551 12558
subst 12545 12082 11850 12093 12559
refl 12541
law 12561
subst 12544 12540 11850 12560 12562
spec 5650 2617 5652
subst 12539 12541 11851 12563 12564
refl 12536
law 12566
subst 12538 12530 11851 12565 12567
+ 1 12533
= 12534 12569
= 12532 1
* 1 148
* 5 146
= 12573 59
refl 12572
law 12575
subst 12574 148 4810 4826 12576
spec 5650 5 5652
subst 12571 12572 11847 12577 12578
refl 12531
law 12580
subst 12570 12529 11847 12579 12581
subst 12535 12536 12494 12568 12582
* 2605 25
+ 12532 5648
= 12584 12585
* 2606 8
* 2606 5
* 2606 1
+ 12588 12589
= 12587 12590
all 12591
spec 74 1030 1650
spec 12592 5 12593
spec 12586 2617 12594
subst 12528 12531 12494 12583 12595
refl 12525
law 12597
subst 12527 12519 12494 12596 12598
+ 1 12522
= 12523 12600
refl 12520
law 12602
subst 12601 12238 12228 12243 12603
subst 12524 12525 12495 12599 12604
* 12345 1
+ 59 5648
= 12606 12607
spec 79 1030 11318
spec 12608 11908 12609
subst 12493 12520 12495 12605 12610
subst 12493 12495 12350 12518 12611
refl 12490
law 12613
subst 12492 12484 12350 12612 12614
+ 1 12487
= 12488 12616
= 12486 1
* 51 2617
+ 233 12619
* 51 4800
+ 6928 12621
= 12622 1
+ 5 12619
+ 17 12621
= 12625 25
spec 56 2617 1650
refl 12624
law 12628
subst 12626 12619 2617 12627 12629
+ 1 12621
= 12622 12631
spec 56 5 1650
refl 12620
law 12634
subst 12632 233 5 12633 12635
subst 12623 12624 11908 12630 12636
* 51 25
+ 6928 55
= 12638 12639
* 51 8
+ 233 55
= 12641 12642
all 12643
spec 74 51 1650
spec 12644 5 12645
spec 12640 2617 12646
subst 12618 12620 11908 12637 12647
refl 12485
law 12649
subst 12617 12483 11908 12648 12650
subst 12489 12490 12351 12615 12651
* 12346 1
+ 55 12606
= 12653 12654
spec 11407 12342 11408
spec 12655 11908 12656
subst 12348 12485 12351 12652 12657
subst 12348 12351 12273 12482 12658
* 12343 517
* 12346 11843
= 12661 12653
refl 12660
law 12663
subst 12662 517 11908 12251 12664
* 1 11843
= 11844 12666
= 738 1
+ 12342 51
+ 12345 51
= 12670 1
+ 51 1030
+ 1 12672
+ 5 304
+ 51 8
= 12674 12675
spec 34 1 1650
spec 33 51 12677
spec 12676 1030 12678
+ 1030 51
+ 1 12680
+ 2605 51
+ 5 12682
= 12683 8
+ 2605 1
+ 1 2605
= 12685 12686
spec 15 1030 1650
spec 12687 51 12688
refl 12681
law 12690
subst 12684 12680 12672 12689 12691
+ 12345 1
+ 5 12685
= 12693 12694
spec 22 1030 11188
spec 12695 51 12696
subst 12671 12681 12673 12692 12697
subst 12671 12673 12343 12679 12698
s 12342
= 1 12670
+ 12342 0
s 12702
+ 12345 0
s 12704
= 12705 193
add0 12342
law 12707
refl 12703
law 12709
subst 12706 12702 12342 12708 12710
addS 12342 0
law 12712
subst 12671 12703 12700 12711 12713
refl 12669
law 12715
subst 12701 12669 12700 12714 12716
= 738 193
= 640 1
* 5714 1
* 5770 5
= 12721 1
+ 55 326
+ 233 4202
= 12724 1
+ 1 326
+ 5 4202
= 12727 8
refl 12726
law 12729
subst 12728 326 1030 5655 12730
+ 1 4202
= 12724 12732
refl 12723
law 12734
subst 12733 55 1 11778 12735
subst 12725 12726 12342 12731 12736
* 5770 1
+ 55 1097
= 12738 12739
spec 11407 112 11408
spec 12740 1 12741
subst 12722 12723 12342 12737 12742
= 640 64
refl 376
law 12745
subst 12744 371 5714 12221 12746
subst 12719 12720 12342 12743 12747
refl 516
law 12749
subst 12718 376 12342 12748 12750
subst 12668 12700 12669 12717 12751
subst 12668 12669 12343 12699 12752
refl 518
law 12754
subst 12667 516 12343 12753 12755
subst 12341 12660 12344 12665 12756
subst 12341 12344 12273 12659 12757
refl 519
law 12759
subst 12340 518 12273 12758 12760
subst 11846 12274 11857 12339 12761
subst 11846 11857 523 12269 12762
gen 12763
gen 12764
gen 12765
gen 12766
mp 528 11842 12767
intro 12768
imp 495 10609
all 12770
imp 12771 89
all 12772
imp 12773 89
imp 204 12774
all 12775
spec 12775 1 1650
spec 92 1 1650
mp 92 12777 12778
intro 12779
imp 375 10609
all 12781
imp 12782 89
all 12783
imp 12784 89
imp 451 12785
imp 12775 12786
all 12787
= 7 0
imp 12789 89
all 12790
imp 12791 89
imp 12792 506
all 12793
imp 12794 89
all 12795
imp 12796 89
imp 97 12797
ind 12775
* 6 112
s 12800
* 12801 1
* 253 0
s 12803
= 12802 12804
imp 12805 89
all 12806
imp 12807 89
imp 12792 12808
all 12809
spec 12795 0 1650
spec 181 1 1650
imp 97 186
imp 251 12813
= 737 17
imp 12815 89
all 12816
imp 12817 89
imp 108 7039
imp 12818 12819
all 12820
spec 125 193 1650
spec 12821 0 12822
spec 12814 1 12823
mp 12792 12824 1650
spec 97 1 1650
mp 97 12825 12826
mp 180 12812 12827
intro 12828
dne 12829
intro 12830
gen 12831
mp 12810 12811 12832
intro 12833
intro 12834
mp 12798 12799 12835
spec 9802 5 9803
mp 102 12837 9805
mp 451 12838 1650
mp 204 1650 12839
= 7 633
imp 12841 89
all 12842
imp 12843 89
* 9283 17
s 12845
= 10619 12846
imp 12847 89
all 12848
imp 12849 89
imp 12844 12850
all 12851
imp 12852 89
all 12853
imp 12854 89
* 456 5
= 12856 10815
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
all 12861
= 113 112
imp 12863 89
all 12864
imp 12865 89
* 586 5
= 12867 10826
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 10600 12874
imp 10754 12875
imp 9281 12876
imp 6592 12877
imp 8840 3414
imp 317 12879
all 12880
* 757 5
s 10851
= 12882 12883
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 451 12890
imp 9408 12891
imp 12881 12892
imp 9327 12893
all 12894
= 304 591
imp 12896 89
all 12897
imp 12898 89
imp 436 3435
imp 317 12900
all 12901
* 790 5
* 8549 1
s 12904
= 12903 12905
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 451 12912
imp 447 12913
imp 12902 12914
imp 12899 12915
all 12916
all 12917
spec 472 112 1650
spec 12918 17 12919
spec 12895 17 12920
spec 12878 5 12921
mp 432 12922 1650
mp 443 12923 1650
spec 92 17 1650
mp 12866 12924 12925
mp 812 12926 1650
= 7 635
imp 12928 89
all 12929
imp 12930 89
* 10956 17
s 12932
= 10988 12933
imp 12934 89
all 12935
imp 12936 89
imp 12931 12937
all 12938
imp 12939 89
all 12940
imp 12941 89
= 7 861
imp 12943 89
all 12944
imp 12945 89
* 9552 1
* 9583 17
s 12948
= 12947 12949
imp 12950 89
all 12951
imp 12952 89
imp 12946 12953
all 12954
imp 12955 89
all 12956
imp 12957 89
* 127 12933
+ 12959 17
* 10956 12960
s 12961
= 10988 12962
imp 12963 89
all 12964
imp 12965 89
imp 12931 12966
all 12967
* 17 10815
+ 12969 1
spec 12956 12970 1650
* 790 1
= 12972 5
imp 12973 89
all 12974
imp 12975 89
s 11065
* 10668 12977
* 112 12977
+ 12979 5
* 9283 12980
s 12981
= 1 12962
* 10956 1
s 12984
* 127 12985
+ 12986 1
* 10956 12987
s 12988
* 10958 12985
= 12989 12990
* 9583 1
s 12992
* 5 12993
+ 12994 1
* 9583 12995
s 12996
* 9583 5
s 12998
* 12999 12993
= 12997 13000
all 13001
spec 483 9283 1650
spec 13002 112 13003
spec 12991 5 13004
refl 12982
law 13006
subst 12983 12982 12978 13005 13007
= 1 127
imp 13009 89
* 10958 12933
= 10988 13011
imp 13012 89
all 13013
imp 13014 89
* 9583 267
s 13016
= 12972 13017
imp 13018 89
all 13019
imp 13020 89
* 13017 5
= 12972 13022
imp 13023 89
all 13024
imp 13025 89
imp 13021 13026
= 10908 17
imp 13028 89
all 13029
imp 13030 89
= 10908 69
imp 13032 89
all 13033
imp 13034 89
imp 13031 13035
all 13036
* 193 584
s 13038
spec 337 13039 1650
spec 13037 10668 13040
spec 13027 12977 13041
= 7 267
imp 13043 89
all 13044
imp 13045 89
= 12947 13017
imp 13047 89
all 13048
imp 13049 89
imp 10985 13050
spec 13051 1 1650
spec 209 127 10552
spec 340 1 1650
spec 339 127 13054
mp 12931 13055 1650
mp 3380 13053 13056
mp 13010 13057 1650
mp 13046 13052 13058
mp 10992 13042 13059
mp 13015 1650 13060
intro 13061
* 9583 112
s 13063
* 13017 13064
= 12947 13065
imp 13066 89
all 13067
imp 13068 89
subst 2579 1 127 1650 2581
* 861 762
s 13071
* 13072 1
= 13073 5
imp 13074 89
all 13075
imp 13076 89
* 12977 10668
= 1 13011
* 10958 1
* 1 10958
= 13080 13081
spec 66 10668 1650
spec 13082 12977 13083
refl 12978
law 13085
subst 13079 12978 13078 13084 13086
* 8519 1
= 13088 12933
imp 13089 89
all 13090
imp 13091 89
= 13073 13064
imp 13093 89
all 13094
imp 13095 89
* 13064 5
= 13073 13097
imp 13098 89
all 13099
imp 13100 89
imp 13096 13101
* 1399 795
s 13103
* 13104 1
= 13105 17
imp 13106 89
all 13107
imp 13108 89
= 13105 69
imp 13110 89
all 13111
imp 13112 89
imp 13109 13113
all 13114
spec 337 8490 1650
spec 13115 12977 13116
spec 13102 10668 13117
* 8490 17
= 13119 12977
spec 13090 17 1650
mp 13120 13121 1650
intro 13122
mp 13092 13118 13123
subst 13077 13078 12978 13087 13124
subst 13069 127 1 13070 13125
mp 13015 1650 13126
intro 13127
mp 13010 13062 13128
intro 13129
dne 13130
subst 12976 12978 12982 13008 13131
intro 13132
gen 13133
mp 12968 12971 13134
intro 13135
mp 12958 1650 13136
intro 13137
gen 13138
mp 12859 1650 13139
intro 13140
dne 13141
mp 12942 1650 13142
intro 13143
gen 13144
mp 12862 12927 13145
intro 13146
dne 13147
mp 12855 1650 13148
intro 13149
gen 13150
mp 12773 12840 13151
intro 13152
dne 13153
intro 13154
intro 13155
gen 13156
mp 12788 12836 13157
mp 12776 12780 13158
intro 13159
intro 13160
gen 13161
gen 13162
mp 515 12769 13163
intro 13164
s 148
* 17 13166
+ 13167 5
* 112 13168
s 13169
= 13170 1
* 17 17
* 5 13172
* 1 13173
+ 1178 2609
+ 13174 13175
+ 51 13176
s 421
* 13178 13166
= 1 13179
= 13179 1
+ 51 2609
+ 51 1178
* 13182 13183
+ 51 2617
+ 51 4810
* 13185 13186
= 13187 1
+ 13174 2609
+ 13183 13189
* 5 11850
+ 13191 2617
+ 13186 13192
= 13193 1
+ 1178 13189
+ 51 13195
+ 4810 13192
+ 51 13197
= 13198 304
+ 13191 1
+ 4810 13200
+ 4810 1
+ 13191 13202
= 13201 13203
+ 4794 8
+ 4794 1
+ 5 13206
= 13205 13207
all 13208
spec 34 1178 1650
spec 13209 13174 13210
spec 13204 2609 13211
refl 13196
law 13213
subst 13199 13195 13176 13212 13214
+ 13186 1
+ 51 13202
= 13216 13217
+ 11403 1
= 13219 12675
all 13220
spec 23 51 1650
spec 13221 1178 13222
spec 13218 13189 13223
subst 13194 13196 13177 13215 13224
* 51 13183
* 2609 13183
+ 13226 13227
* 51 13186
* 2617 13186
+ 13229 13230
= 13231 1
+ 13183 13227
+ 13186 13230
= 13234 13216
= 13230 1
+ 2609 13174
+ 2617 1
+ 1 2617
= 13238 13239
spec 15 2609 1650
spec 13240 13174 13241
* 2609 1178
+ 12151 13243
* 2617 51
* 2617 4810
+ 13245 13246
= 13247 1
+ 2609 13243
+ 2617 13246
= 13250 13238
= 13246 1
* 1 13172
* 5 13253
* 5 11849
* 17 13255
= 13256 1
* 64 13172
spec 12160 13172 12161
* 59 13172
* 69 11849
* 1 11849
= 13261 13262
= 70 1178
spec 66 5 1650
spec 13264 1 13265
refl 13260
law 13267
subst 13263 59 64 13266 13268
= 1 13261
spec 4818 1 4819
spec 84 13172 13271
subst 13270 13260 13254 13272 13268
subst 13257 13260 13258 13269 13273
subst 13257 13258 13174 13259 13274
* 17 1178
* 5 13276
* 112 4810
* 17 13278
= 13279 70
= 13278 1
* 1178 17
* 4810 1
* 5 326
= 13283 13284
spec 85 17 5651
spec 13285 17 13286
* 70 17
* 148 112
= 13289 1030
spec 2611 1 2612
refl 13288
law 13292
subst 13290 70 1178 13291 13293
= 1 13289
spec 12090 1 12091
spec 4817 17 13296
subst 13295 13288 13276 13297 13293
subst 13281 13288 13282 13294 13298
subst 13281 13282 13253 13287 13299
refl 13277
law 13301
subst 13280 13276 13253 13300 13302
* 17 326
= 12178 13304
spec 4818 17 4819
spec 13305 1178 13306
subst 13252 13277 13254 13303 13307
subst 13252 13254 13174 13275 13308
refl 13249
law 13310
subst 13251 13243 13174 13309 13311
+ 1 13246
= 13247 13313
spec 53 2609 1650
refl 13244
law 13316
subst 13314 12151 2609 13315 13317
subst 13248 13249 13237 13312 13318
* 2617 304
+ 13245 12178
= 13320 13321
* 4800 8
+ 4803 12087
= 13323 13324
all 13325
spec 74 2609 1650
spec 13326 51 13327
spec 13322 1178 13328
subst 13236 13244 13237 13319 13329
subst 13236 13237 13189 13242 13330
refl 13233
law 13332
subst 13235 13227 13189 13331 13333
+ 1 13230
= 13231 13335
= 13229 1
* 51 51
* 51 1178
+ 13338 13339
* 51 4810
+ 13338 13341
= 13342 1
+ 51 13339
+ 51 13341
= 13345 304
spec 56 1178 1650
refl 13344
law 13348
subst 13346 13339 1178 13347 13349
+ 1 13341
= 13342 13351
spec 56 51 1650
refl 13340
law 13354
subst 13352 13338 51 13353 13355
subst 13343 13344 13183 13350 13356
* 51 304
+ 13338 55
= 13358 13359
spec 12644 51 12645
spec 13360 1178 13361
subst 13337 13340 13183 13357 13362
refl 13228
law 13364
subst 13336 13226 13183 13363 13365
subst 13232 13233 13190 13334 13366
* 13185 1
+ 55 12178
= 13368 13369
spec 11407 2609 11408
spec 13370 13183 13371
subst 13188 13228 13190 13367 13372
subst 13188 13190 13177 13225 13373
* 13182 474
* 13185 13166
= 13376 13368
= 13166 1
+ 1178 51
+ 1 4810
= 13202 13380
spec 15 1178 1650
spec 13381 51 13382
s 1178
+ 4810 51
= 1 13385
= 13385 1
+ 1178 0
s 13388
+ 4810 0
s 13390
= 13391 193
add0 1178
law 13393
refl 13389
law 13395
subst 13392 13388 1178 13394 13396
addS 1178 0
law 13398
subst 13387 13389 13384 13397 13399
refl 13379
law 13401
subst 13386 13379 13384 13400 13402
= 13166 193
refl 474
law 13405
subst 13404 70 1178 13291 13406
subst 13378 13384 13379 13403 13407
subst 13378 13379 13183 13383 13408
refl 13375
law 13410
subst 13377 474 13183 13409 13411
* 1 13166
= 13179 13413
= 13178 1
+ 2609 51
spec 13240 51 13241
s 2609
+ 2617 51
= 1 13419
= 13419 1
+ 2609 0
s 13422
+ 2617 0
s 13424
= 13425 193
add0 2609
law 13427
refl 13423
law 13429
subst 13426 13422 2609 13428 13430
addS 2609 0
law 13432
subst 13421 13423 13418 13431 13433
refl 13416
law 13435
subst 13420 13416 13418 13434 13436
= 13178 193
refl 479
law 13439
subst 13438 69 2609 2613 13440
subst 13415 13418 13416 13437 13441
subst 13415 13416 13182 13417 13442
refl 480
law 13444
subst 13414 479 13182 13443 13445
subst 13181 13375 13184 13412 13446
subst 13181 13184 13177 13374 13447
subst 13180 480 13177 13448 13445
+ 13176 51
+ 4810 2617
+ 13191 13451
+ 13452 51
= 13453 1
+ 51 13175
+ 13174 13455
+ 13191 304
+ 51 13200
= 13457 13458
* 17 11871
+ 13460 8
+ 13460 1
+ 5 13462
= 13461 13463
all 13464
spec 34 13174 1650
spec 13465 51 13466
spec 13459 13175 13467
+ 13175 51
+ 13174 13469
+ 13451 51
+ 13191 13471
= 13472 13200
= 13471 1
+ 1178 13182
+ 4810 304
= 13476 13217
spec 13209 51 13210
spec 13477 2609 13478
+ 1178 13416
+ 4810 13419
= 13481 13202
refl 13480
law 13483
subst 13482 13416 13182 13417 13484
+ 13451 1
+ 4810 13238
= 13486 13487
+ 4794 5
+ 13489 1
= 13490 13205
all 13491
spec 23 1178 1650
spec 13492 2609 13493
spec 13488 51 13494
subst 13474 13480 13475 13485 13495
subst 13474 13475 13455 13479 13496
refl 13470
law 13498
subst 13473 13469 13455 13497 13499
+ 13452 1
+ 13191 13486
= 13501 13502
+ 13460 5
+ 13504 1
= 13505 13461
all 13506
spec 23 13174 1650
spec 13507 13175 13508
spec 13503 51 13509
subst 13454 13470 13456 13500 13510
subst 13454 13456 13177 13468 13511
s 13176
= 1 13453
+ 13176 0
s 13515
+ 13452 0
s 13517
= 13518 193
add0 13176
law 13520
refl 13516
law 13522
subst 13519 13515 13176 13521 13523
addS 13176 0
law 13525
subst 13454 13516 13513 13524 13526
refl 13450
law 13528
subst 13514 13450 13513 13527 13529
= 13170 193
= 13169 1
* 1 2609
+ 13533 5
+ 1 13534
* 17 13535
* 5 2617
+ 13537 17
+ 5 13538
* 112 13539
= 13540 1
* 17 13534
+ 70 13542
* 112 13538
+ 148 13544
= 13545 1
+ 1178 13542
+ 4810 13544
= 13548 13202
= 13544 1
* 17 13533
+ 13551 69
* 112 13537
+ 13553 421
= 13554 1
+ 13174 69
+ 13191 421
= 13557 13200
refl 13556
law 13559
subst 13558 69 2609 2613 13560
+ 1 421
= 13554 13562
= 13553 1
* 17 2609
* 1 13565
* 5 12540
= 13567 59
= 12540 1
* 2609 17
spec 13305 17 13306
* 69 17
= 12546 1030
refl 13572
law 13574
subst 13573 69 2609 2613 13575
= 1 12546
* 112 70
= 1361 13578
spec 12090 5 12091
spec 13579 17 13580
subst 13577 13572 13565 13581 13575
subst 13569 13572 13570 13576 13582
subst 13569 13570 13173 13571 13583
refl 13566
law 13585
subst 13568 13565 13173 13584 13586
* 1178 2609
spec 13285 2609 13286
* 70 2609
* 148 2617
= 13591 11848
refl 13590
law 13593
subst 13592 70 1178 13291 13594
= 1 13591
spec 4817 2609 13296
subst 13596 13590 13551 13597 13594
subst 13564 13590 13588 13595 13598
subst 13564 13588 13566 13589 13599
subst 13564 13566 13174 13587 13600
refl 13552
law 13602
subst 13563 13551 13174 13601 13603
subst 13555 13556 13189 13561 13604
+ 13537 1
* 112 13606
+ 13553 326
= 13607 13608
spec 12060 13533 12061
spec 13609 5 13610
subst 13550 13552 13189 13605 13611
refl 13547
law 13613
subst 13549 13542 13189 13612 13614
+ 1 13544
= 13545 13616
refl 13543
law 13618
subst 13617 70 1178 13291 13619
subst 13546 13547 13195 13615 13620
spec 12060 1 12061
spec 11255 13534 13622
subst 13541 13543 13195 13621 13623
subst 13541 13195 13176 13212 13624
= 13169 326
= 13168 1
+ 13534 1
+ 13538 5
= 13629 1
+ 13533 13
+ 13537 8
+ 5 13606
= 13632 13633
* 17 4800
+ 13635 8
+ 13635 1
+ 5 13637
= 13636 13638
all 13639
spec 34 13533 1650
spec 13640 1 13641
spec 13634 5 13642
+ 13533 8
+ 13537 18
= 13645 13606
refl 13644
law 13647
subst 13646 8 13 11445 13648
+ 13538 1
+ 13537 25
= 13650 13651
+ 13635 5
+ 13653 1
= 13654 13636
all 13655
spec 23 13533 1650
spec 13656 5 13657
spec 13652 1 13658
subst 13630 13644 13631 13649 13659
subst 13630 13631 13535 13643 13660
= 13168 13
= 13167 1
* 5 13183
* 17 13186
= 13665 1
+ 5 13533
spec 10578 13533 10579
* 5 1178
+ 11239 13669
* 17 4810
+ 11242 13671
= 13672 1
+ 5 13669
+ 17 13671
= 13675 25
= 13671 1
* 64 17
spec 12160 17 12161
* 59 17
* 69 112
= 13681 1030
refl 13680
law 13683
subst 13682 59 64 13266 13684
= 1 13681
spec 84 17 13271
subst 13686 13680 13669 13687 13684
subst 13677 13680 13678 13685 13688
subst 13677 13678 13533 13679 13689
refl 13674
law 13691
subst 13676 13669 13533 13690 13692
+ 1 13671
= 13672 13694
refl 13670
law 13696
subst 13695 11239 5 5450 13697
subst 13673 13674 13667 13693 13698
spec 11271 1178 11272
subst 13666 13670 13667 13699 13700
subst 13666 13667 13534 13668 13701
= 13167 70
refl 475
law 13704
subst 13703 474 13183 13409 13705
subst 13663 13664 13534 13702 13706
refl 476
law 13708
subst 13662 475 13534 13707 13709
subst 13627 13628 13535 13661 13710
refl 477
law 13712
subst 13626 476 13535 13711 13713
subst 13532 13536 13176 13625 13714
refl 478
law 13716
subst 13531 477 13176 13715 13717
subst 13171 13513 13450 13530 13718
subst 13171 13450 13177 13512 13719
subst 13171 13177 480 13449 13720
gen 13721
gen 13722
gen 13723
mp 484 13165 13724
intro 13725
* 7868 5
* 8490 1
s 13728
= 13727 13729
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
= 58 267
imp 13737 89
all 13738
spec 9280 193 1650
spec 308 1 1650
mp 308 13740 13741
= 113 127
imp 13743 89
all 13744
imp 13745 89
imp 707 186
imp 9135 13747
spec 12821 17 12822
spec 13748 112 13749
+ 193 5
= 13751 17
spec 493 5 1650
+ 6 17
= 13754 1
+ 51 13
+ 168 5
= 1 13757
= 13757 1
+ 5712 5
= 13760 1
+ 51 18
= 13762 304
refl 12675
law 13764
subst 13763 8 13 11445 13765
+ 5712 1
+ 51 25
= 13767 13768
spec 13221 5 13222
spec 13769 1 13770
subst 13761 12675 13756 13766 13771
= 13757 13
= 168 1
+ 5 51
spec 10578 51 10579
= 1 5740
= 5740 1
+ 5 0
s 13779
= 5748 193
add0 5
law 13782
refl 13780
law 13784
subst 13781 13779 5 13783 13785
addS 5 0
law 13787
subst 13778 13780 6 13786 13788
refl 13775
law 13790
subst 13777 13775 6 13789 13791
subst 13774 13775 11403 13776 13792
refl 7
law 13794
subst 13773 6 11403 13793 13795
subst 13759 13219 13756 13772 13796
subst 13758 7 13756 13797 13795
+ 304 5
spec 13221 1 13222
spec 13220 5 13800
= 13754 42
= 6 1
+ 1 51
spec 15 1 1650
spec 14 51 13805
= 1 13775
= 13775 1
+ 1 0
s 13809
= 13780 193
add0 1
law 13812
refl 13810
law 13814
subst 13811 13809 1 13813 13815
addS 1 0
law 13817
subst 13808 13810 193 13816 13818
refl 13804
law 13820
subst 13807 13804 193 13819 13821
subst 13803 13804 304 13806 13822
refl 13751
law 13824
subst 13802 193 304 13823 13825
subst 13755 13799 13756 13801 13826
subst 13755 13756 7 13798 13827
subst 13755 7 17 1650 13828
mp 13752 13753 13829
intro 13830
mp 495 13750 13831
mp 13746 13832 1650
mp 10600 13742 13833
* 9430 5
s 13088
= 13835 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
* 7868 1
* 7867 7867
* 7867 13845
s 13846
= 13844 13847
imp 13848 89
all 13849
= 304 7867
imp 13851 89
all 13852
imp 13853 89
spec 419 452 1650
= 304 640
imp 13856 89
all 13857
imp 13858 89
imp 317 13859
imp 10762 13860
spec 324 168 1650
spec 13861 267 13862
mp 10758 13863 10793
mp 9327 13864 1650
mp 13854 13855 13865
* 635 762
s 13867
* 13868 5
s 13073
= 13869 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
* 633 17
* 633 9429
* 13878 13879
+ 13880 5
* 9430 13881
= 13882 13836
imp 13883 89
all 13884
imp 13885 89
* 371 7867
* 2855 13887
+ 13888 1
spec 13875 13889 1650
* 7868 13889
* 8490 13888
s 13892
= 13891 13893
spec 13884 13888 1650
= 13882 1
* 7868 13888
+ 13897 13844
* 9430 13880
+ 13899 13835
= 13900 1
+ 13897 13847
* 9429 9429
* 9429 13903
s 13904
+ 13899 13905
= 13906 1
* 585 13888
s 13908
+ 13897 13909
* 8428 13880
s 13911
+ 13899 13912
= 13913 1
+ 7868 585
* 13915 13888
s 13916
+ 9430 8428
* 13918 13880
s 13919
* 1 13880
s 13921
= 13920 13922
= 1 8519
= 8519 1
+ 371 168
* 13926 584
s 13927
+ 633 371
* 13929 591
s 13930
= 13931 1
+ 7867 585
s 13933
= 1 13918
+ 9430 1
+ 9429 1
s 13937
= 13936 13938
spec 11 7867 1650
spec 13939 585 13940
refl 13915
law 13942
subst 13935 13915 13934 13941 13943
= 13931 193
* 13929 1
+ 643 376
= 13946 13947
+ 635 5
* 13949 1
+ 10028 59
= 13950 13951
all 13952
spec 80 371 1650
spec 13953 168 13954
spec 13948 584 13955
refl 13928
law 13957
subst 13945 13927 13933 13956 13958
subst 13932 13934 13915 13944 13959
s 2959
= 8519 13961
+ 371 17
s 13963
= 1 13929
addS 371 17
law 13966
refl 13926
law 13968
subst 13965 13926 13964 13967 13969
= 635 193
+ 633 112
= 1 13972
refl 13963
law 13974
subst 13973 13963 127 1650 13975
refl 633
law 13977
subst 13971 127 13963 13976 13978
subst 11414 13964 13926 13970 13979
refl 8490
law 13981
subst 13962 633 13926 13980 13982
subst 13925 13928 13915 13960 13983
subst 13924 8490 13915 13984 13982
refl 13917
law 13986
subst 13923 13915 8490 13985 13987
+ 13897 13908
s 13989
+ 13899 13911
s 13991
= 13992 193
= 1 13919
* 13918 1
* 9430 1
* 8428 1
+ 13996 13997
= 13995 13998
+ 13868 5
* 14000 1
* 13868 1
+ 14002 59
= 14001 14003
all 14004
spec 80 7868 1650
spec 14005 585 14006
spec 13999 13888 14007
refl 13916
law 14009
subst 13994 13916 13989 14008 14010
refl 13990
law 14012
subst 13993 13989 13916 14011 14013
addS 13897 13908
law 14015
subst 13914 13990 13917 14014 14016
subst 13914 13917 13893 13988 14017
+ 13899 193
= 13906 14019
= 1 13911
= 13911 1
* 168 2855
* 584 13887
* 14023 14024
* 591 13879
* 1 14026
= 14027 13904
* 371 13878
= 1 14029
= 14029 1
* 168 5
* 371 14032
* 371 17
* 633 14034
= 14035 643
refl 14033
law 14037
subst 14036 14032 584 1650 14038
+ 13537 4810
+ 2609 14040
+ 5 14041
= 1 14035
= 14035 1
+ 5 2609
* 5714 14045
* 5770 11852
= 14047 1
+ 14045 14040
+ 11852 1
+ 17 13238
= 14050 14051
spec 11146 2609 11147
spec 14052 14040 14053
* 51 14045
* 112 14045
+ 14055 14056
* 51 11852
* 127 11852
+ 14058 14059
= 14060 1
+ 14045 14056
+ 11852 14059
= 14063 14050
= 14059 1
+ 4810 13537
+ 1 4794
= 13206 14067
spec 15 4810 1650
spec 14068 13537 14069
* 112 2609
+ 148 14071
* 127 2617
+ 146 14073
= 14074 1
+ 4810 14071
+ 4794 14073
= 14077 13206
= 14073 1
* 5 421
* 17 4792
= 14081 70
refl 14080
law 14083
subst 14082 421 2617 12247 14084
* 4810 17
spec 4814 17 4820
* 148 17
* 146 112
= 14089 1030
refl 14088
law 14091
subst 14090 148 4810 4826 14092
= 1 14089
spec 4832 17 4839
subst 14094 14088 14071 14095 14092
subst 14079 14088 14086 14093 14096
subst 14079 14086 14080 14087 14097
subst 14079 14080 13537 14085 14098
refl 14076
law 14100
subst 14078 14071 13537 14099 14101
+ 1 14073
= 14074 14103
refl 14072
law 14105
subst 14104 148 4810 4826 14106
subst 14075 14076 14066 14102 14107
* 127 25
+ 146 1097
= 14109 14110
* 267 8
+ 4833 1191
= 14112 14113
all 14114
spec 74 112 1650
spec 14115 5 14116
spec 14111 2609 14117
subst 14065 14072 14066 14108 14118
subst 14065 14066 14040 14070 14119
refl 14062
law 14121
subst 14064 14056 14040 14120 14122
+ 1 14059
= 14060 14124
= 14058 1
* 51 2609
+ 233 14127
+ 6928 12619
= 14129 1
+ 5 14127
+ 17 12619
= 14132 25
spec 56 2609 1650
refl 14131
law 14135
subst 14133 14127 2609 14134 14136
+ 1 12619
= 14129 14138
refl 14128
law 14140
subst 14139 233 5 12633 14141
subst 14130 14131 14045 14137 14142
spec 12640 2609 12646
subst 14126 14128 14045 14143 14144
refl 14057
law 14146
subst 14125 14055 14045 14145 14147
subst 14061 14062 14049 14123 14148
spec 12740 14045 12741
subst 14048 14057 14049 14149 14150
subst 14048 14049 14042 14054 14151
* 5714 14032
* 5770 14034
= 14154 12738
= 14034 1
* 5712 5
* 5714 17
= 14158 1
+ 233 69
+ 6928 421
= 14161 1
+ 5 69
+ 17 421
= 14164 25
refl 14163
law 14166
subst 14165 69 2609 2613 14167
= 14161 13562
refl 14160
law 14170
subst 14169 233 5 12633 14171
subst 14162 14163 14045 14168 14172
= 12720 12723
spec 11407 17 11408
spec 14174 5 14175
subst 14159 14160 14045 14173 14176
= 14034 1178
refl 14032
law 14179
subst 14178 168 5712 5760 14180
subst 14156 14157 14045 14177 14181
refl 14153
law 14183
subst 14155 14032 14045 14182 14184
* 1 14034
= 14035 14186
subst 14187 371 5714 12221 14038
subst 14044 14153 14046 14185 14188
subst 14044 14046 14042 14152 14189
subst 14043 14033 14042 14190 14038
+ 5 4810
* 5712 14192
+ 17 4794
* 5714 14194
= 14195 1
+ 2609 13537
+ 14192 14197
+ 2617 13635
+ 14194 14199
= 14200 1
+ 4810 14197
+ 5 14202
+ 4794 14199
+ 17 14204
= 14205 25
= 14204 1
+ 2609 14066
+ 4794 13635
+ 2617 14209
= 14210 13238
refl 14208
law 14212
subst 14211 14066 14040 14070 14213
+ 4794 13238
+ 2617 13206
= 14215 14216
+ 869 8
+ 869 1
+ 5 14219
= 14218 14220
all 14221
spec 34 4810 1650
spec 14222 2609 14223
spec 14217 13537 14224
subst 14207 14208 14041 14214 14225
refl 14203
law 14227
subst 14206 14202 14041 14226 14228
+ 14194 1
+ 17 13206
= 14230 14231
spec 11146 4810 11147
spec 14232 14197 14233
subst 14201 14203 14042 14229 14234
* 51 14192
* 17 14192
+ 14236 14237
* 51 14194
* 112 14194
+ 14239 14240
= 14241 1
+ 14192 14237
+ 14194 14240
= 14244 14230
= 14240 1
+ 69 13671
* 112 4794
+ 421 14248
= 14249 1
+ 2609 13671
+ 2617 14248
= 14252 13238
= 14248 1
* 2609 112
spec 13305 112 13306
* 421 127
= 14257 1697
refl 13681
law 14259
subst 14258 69 2609 2613 14260
= 1 14257
spec 13579 112 13580
subst 14262 13681 13671 14263 14260
subst 14254 13681 14255 14261 14264
subst 14254 14255 13537 14256 14265
refl 14251
law 14267
subst 14253 13671 13537 14266 14268
+ 1 14248
= 14249 14270
refl 14247
law 14272
subst 14271 69 2609 2613 14273
subst 14250 14251 14197 14269 14274
* 112 25
+ 421 326
= 14276 14277
spec 12060 5 12061
spec 14278 4810 14279
subst 14246 14247 14197 14275 14280
refl 14243
law 14282
subst 14245 14237 14197 14281 14283
+ 1 14240
= 14241 14285
= 14239 1
+ 233 13341
* 51 4794
+ 6928 14289
= 14290 1
+ 5 13341
+ 17 14289
= 14293 25
spec 56 4810 1650
refl 14292
law 14296
subst 14294 13341 4810 14295 14297
+ 1 14289
= 14290 14299
refl 14288
law 14301
subst 14300 233 5 12633 14302
subst 14291 14292 14192 14298 14303
spec 12640 4810 12646
subst 14287 14288 14192 14304 14305
refl 14238
law 14307
subst 14286 14236 14192 14306 14308
subst 14242 14243 14198 14284 14309
spec 14174 14192 14175
subst 14196 14238 14198 14310 14311
subst 14196 14198 14042 14235 14312
* 5712 2855
* 5714 13878
= 14315 12720
= 13878 1
* 5714 5
* 5770 17
= 14319 1
+ 233 148
+ 6928 146
= 14322 1
+ 5 148
+ 17 146
= 14325 25
refl 14324
law 14327
subst 14326 148 4810 4826 14328
+ 1 146
= 14322 14330
refl 14321
law 14332
subst 14331 233 5 12633 14333
subst 14323 14324 14192 14329 14334
spec 12740 5 12741
subst 14320 14321 14192 14335 14336
= 13878 1178
refl 2855
law 14339
subst 14338 371 5714 12221 14340
subst 14317 14318 14192 14337 14341
refl 14314
law 14343
subst 14316 2855 14192 14342 14344
* 1 13878
= 14029 14346
refl 14023
law 14348
subst 14347 168 5712 5760 14349
subst 14031 14314 14193 14345 14350
subst 14031 14193 14042 14313 14351
subst 14031 14042 14033 14191 14352
subst 14031 14033 7867 14039 14353
subst 14030 14023 7867 14354 14349
* 9429 1
= 14356 13904
= 1 14026
= 14026 1
* 584 371
* 14360 7867
* 591 633
* 14362 9429
* 1 9429
= 14363 14364
= 1837 2959
spec 66 584 1650
spec 14366 371 14367
refl 14361
law 14369
subst 14365 14360 7867 14368 14370
= 1 14363
* 14362 1
* 591 643
= 14373 14374
* 762 5
* 14376 1
* 762 59
= 14377 14378
all 14379
spec 86 584 1650
spec 14380 371 14381
spec 14375 7867 14382
subst 14372 14361 14024 14383 14370
subst 14359 14361 13845 14371 14384
refl 14024
law 14386
subst 14358 14024 13845 14385 14387
refl 13846
law 14389
subst 14357 13845 14024 14388 14390
subst 14028 7867 14023 14355 14391
* 13878 1
* 8428 14393
* 14029 1837
= 14394 14395
* 8474 59
* 640 1969
= 14397 14398
all 14399
* 6842 59
* 1003 70
= 14401 14402
all 14403
all 14404
spec 427 168 1650
spec 14405 584 14406
spec 14400 2855 14407
spec 14396 13887 14408
subst 14022 14025 13846 14392 14409
refl 13908
law 14411
subst 14021 13908 13846 14410 14412
refl 13902
law 14414
subst 14020 13846 13908 14413 14415
subst 13907 13910 13893 14018 14416
+ 13899 1
= 13900 14418
refl 13898
law 14420
subst 14419 13844 13847 1650 14421
subst 13901 13902 13893 14417 14422
+ 13880 1
* 9430 14424
+ 13899 13996
= 14425 14426
* 13868 8
+ 13869 14002
= 14428 14429
all 14430
spec 74 7868 1650
spec 14431 13888 14432
spec 14427 1 14433
subst 13896 13898 13893 14423 14434
mp 13894 13895 14435
intro 14436
mp 13886 13890 14437
intro 14438
mp 13877 1650 14439
intro 14440
gen 14441
mp 13850 13866 14442
intro 14443
dne 14444
mp 13843 1650 14445
intro 14446
gen 14447
mp 13739 13834 14448
intro 14449
dne 14450
mp 13736 1650 14451
intro 14452
gen 14453
mp 450 1650 14454
intro 14455
dne 14456
intro 14457
intro 14458
intro 14459
intro 14460
gen 14461
gen 14462
gen 14463
gen 14464
mp 473 13726 14465
intro 14466
* 4792 69
= 14468 1
* 112 83
* 112 69
* 127 14471
= 14472 1
* 112 12159
* 146 148
= 1 14475
spec 4832 70 4839
refl 423
law 14478
subst 14476 423 14474 14477 14479
= 14472 1097
= 14471 1
* 17 148
= 1 14483
= 14483 1
= 14483 70
refl 12159
law 14487
subst 14486 70 1178 13291 14488
subst 14485 13669 13533 13690 14489
subst 14484 12159 13533 14490 14488
* 17 64
= 14071 1
* 1 69
= 14080 59
refl 14494
law 14496
subst 14495 69 2609 2613 14497
* 1178 5
spec 13285 5 13286
* 70 5
= 14088 1178
refl 14501
law 14503
subst 14502 70 1178 13291 14504
= 1 14088
spec 4817 5 13296
subst 14506 14501 14492 14507 14504
subst 14493 14501 14499 14505 14508
subst 14493 14499 14494 14500 14509
subst 14493 14494 13533 14498 14510
= 14471 326
refl 83
law 14513
subst 14512 59 64 13266 14514
subst 14482 14492 13533 14511 14515
subst 14482 13533 12159 14491 14516
refl 14470
law 14518
subst 14481 83 12159 14517 14519
subst 14473 14474 423 14480 14520
spec 12555 59 12556
subst 14469 14470 423 14521 14522
gen 14523
gen 14524
gen 14525
gen 14526
mp 428 14467 14527
intro 14528
spec 410 1 1650
mp 317 14530 1650
* 168 1
* 17 13172
s 14533
= 14532 14534
imp 14535 89
all 14536
imp 14537 89
s 59
* 6 14539
= 14540 414
spec 14536 14539 1650
s 64
* 193 14543
* 1 1
* 1 14545
s 14546
= 14544 14547
subst 3706 5 193 1650 3789
* 6 5
s 14550
* 8108 14551
= 14552 1
+ 14545 14546
+ 14545 14554
+ 14545 14555
+ 1 14556
+ 1 14557
+ 1 14558
+ 51 14559
+ 51 14560
* 193 193
* 193 14562
s 14563
* 6 6
* 6 14565
s 14566
= 1 14567
= 14567 1
+ 14560 51
+ 412 413
+ 412 14571
+ 412 14572
+ 5 14573
+ 5 14574
+ 5 14575
+ 51 14576
+ 14577 51
= 14578 1
+ 14559 51
+ 51 14580
+ 14576 51
+ 51 14582
= 14583 304
= 14582 1
+ 51 14558
+ 1 14586
spec 12676 14558 12678
+ 14558 51
+ 1 14589
+ 14575 51
+ 5 14591
= 14592 8
= 14591 1
+ 51 14557
+ 1 14595
spec 12676 14557 12678
+ 14557 51
+ 1 14598
+ 14574 51
+ 5 14600
= 14601 8
= 14600 1
+ 51 14556
+ 1 14604
spec 12676 14556 12678
+ 14556 51
+ 1 14607
+ 14573 51
+ 5 14609
= 14610 8
= 14609 1
+ 51 14555
+ 14545 14613
+ 412 304
+ 412 1
+ 51 14616
= 14615 14617
+ 13172 8
+ 13172 1
+ 5 14620
= 14619 14621
all 14622
spec 34 14545 1650
spec 14623 51 14624
spec 14618 14555 14625
+ 14555 51
+ 14545 14627
+ 14572 51
+ 412 14629
= 14630 14616
= 14629 1
+ 51 14554
+ 14545 14633
spec 14618 14554 14625
+ 14554 51
+ 14545 14636
+ 14571 51
+ 412 14638
= 14639 14616
= 14638 1
+ 51 14546
+ 14545 14642
spec 14618 14546 14625
+ 14546 51
+ 14545 14645
+ 413 51
+ 412 14647
= 14648 14616
+ 413 1
+ 1 413
= 14650 14651
spec 15 14546 1650
spec 14652 51 14653
refl 14646
law 14655
subst 14649 14645 14642 14654 14656
+ 14571 1
+ 412 14650
= 14658 14659
+ 13172 5
+ 14661 1
= 14662 14619
all 14663
spec 23 14545 1650
spec 14664 14546 14665
spec 14660 51 14666
subst 14641 14646 14643 14657 14667
subst 14641 14643 14633 14644 14668
refl 14637
law 14670
subst 14640 14636 14633 14669 14671
+ 14572 1
+ 412 14658
= 14673 14674
spec 14664 14554 14665
spec 14675 51 14676
subst 14632 14637 14634 14672 14677
subst 14632 14634 14613 14635 14678
refl 14628
law 14680
subst 14631 14627 14613 14679 14681
+ 14573 1
+ 412 14673
= 14683 14684
spec 14664 14555 14665
spec 14685 51 14686
subst 14612 14628 14614 14682 14687
subst 14612 14614 14604 14626 14688
refl 14608
law 14690
subst 14611 14607 14604 14689 14691
+ 14574 1
+ 5 14683
= 14693 14694
spec 22 14556 11188
spec 14695 51 14696
subst 14603 14608 14605 14692 14697
subst 14603 14605 14595 14606 14698
refl 14599
law 14700
subst 14602 14598 14595 14699 14701
+ 14575 1
+ 5 14693
= 14703 14704
spec 22 14557 11188
spec 14705 51 14706
subst 14594 14599 14596 14702 14707
subst 14594 14596 14586 14597 14708
refl 14590
law 14710
subst 14593 14589 14586 14709 14711
+ 14576 1
+ 5 14703
= 14713 14714
spec 22 14558 11188
spec 14715 51 14716
subst 14585 14590 14587 14712 14717
subst 14585 14587 14560 14588 14718
refl 14581
law 14720
subst 14584 14580 14560 14719 14721
+ 14577 1
+ 51 14713
= 14723 14724
spec 13221 14559 13222
spec 14725 51 14726
subst 14579 14581 14561 14722 14727
s 14560
= 1 14578
+ 14560 0
s 14731
+ 14577 0
s 14733
= 14734 193
add0 14560
law 14736
refl 14732
law 14738
subst 14735 14731 14560 14737 14739
addS 14560 0
law 14741
subst 14579 14732 14729 14740 14742
refl 14570
law 14744
subst 14730 14570 14729 14743 14745
= 14567 193
= 14566 1
+ 1 14545
+ 1 14749
+ 51 14750
* 304 14751
+ 5 412
+ 5 14753
+ 51 14754
* 11403 14755
= 14756 1
+ 1 14555
+ 14751 14758
+ 5 14572
+ 14755 14760
= 14761 1
+ 14750 14758
+ 51 14763
+ 14754 14760
+ 51 14765
= 14766 304
= 14765 1
+ 14749 14758
+ 1 14769
+ 14753 14760
+ 5 14771
= 14772 8
= 14771 1
+ 14545 14758
+ 1 14775
+ 412 14760
+ 5 14777
= 14778 8
+ 412 8
+ 5 14616
= 14780 14781
spec 14623 1 14624
spec 14782 14555 14783
refl 14776
law 14785
subst 14779 14775 14557 14784 14786
+ 14753 1
= 14788 14781
spec 22 14545 11188
spec 14789 14758 14790
subst 14774 14776 14558 14787 14791
refl 14770
law 14793
subst 14773 14769 14558 14792 14794
+ 14754 1
+ 5 14788
= 14796 14797
spec 22 14749 11188
spec 14798 14758 14799
subst 14768 14770 14559 14795 14800
refl 14764
law 14802
subst 14767 14763 14559 14801 14803
+ 14755 1
+ 51 14796
= 14805 14806
spec 13221 14750 13222
spec 14807 14758 14808
subst 14762 14764 14560 14804 14809
* 51 14751
* 1 14751
+ 14811 14812
* 51 14755
* 5 14755
+ 14814 14815
= 14816 1
+ 14751 14812
+ 14755 14815
= 14819 14805
= 14815 1
* 1 14750
+ 52 14822
* 5 14754
+ 11239 14824
= 14825 1
+ 1 14822
+ 5 14824
= 14828 8
= 14824 1
* 1 14749
+ 14545 14831
* 5 14753
+ 412 14833
= 14834 14616
* 5 8
+ 412 59
= 14836 14837
spec 73 1 11292
spec 14838 14545 14839
refl 14832
law 14841
subst 14835 14831 14554 14840 14842
spec 14838 14749 14839
subst 14830 14832 14555 14843 14844
refl 14827
law 14846
subst 14829 14822 14555 14845 14847
+ 1 14824
= 14825 14849
refl 14823
law 14851
subst 14850 52 1 11300 14852
subst 14826 14827 14758 14848 14853
spec 11307 14750 11308
subst 14821 14823 14758 14854 14855
refl 14818
law 14857
subst 14820 14812 14758 14856 14858
+ 1 14815
= 14816 14860
= 14814 1
* 51 14750
+ 13338 14863
* 51 14754
+ 13338 14865
= 14866 1
+ 51 14863
+ 51 14865
= 14869 304
= 14865 1
* 51 14749
+ 55 14872
* 51 14753
+ 233 14874
= 14875 1
+ 1 14872
+ 5 14874
= 14878 8
= 14874 1
* 51 14545
+ 55 14881
* 51 412
+ 233 14883
= 14884 1
+ 1 14881
+ 5 14883
= 14887 8
spec 56 14545 1650
refl 14886
law 14890
subst 14888 14881 14545 14889 14891
+ 1 14883
= 14884 14893
refl 14882
law 14895
subst 14894 55 1 11778 14896
subst 14885 14886 14749 14892 14897
spec 12644 1 12645
spec 12643 14545 14899
subst 14880 14882 14749 14898 14900
refl 14877
law 14902
subst 14879 14872 14749 14901 14903
+ 1 14874
= 14875 14905
refl 14873
law 14907
subst 14906 55 1 11778 14908
subst 14876 14877 14750 14904 14909
spec 12643 14749 14899
subst 14871 14873 14750 14910 14911
refl 14868
law 14913
subst 14870 14863 14750 14912 14914
+ 1 14865
= 14866 14916
refl 14864
law 14918
subst 14917 13338 51 13353 14919
subst 14867 14868 14751 14915 14920
spec 13360 14750 13361
subst 14862 14864 14751 14921 14922
refl 14813
law 14924
subst 14861 14811 14751 14923 14925
subst 14817 14818 14759 14859 14926
spec 11407 1 11408
spec 11406 14751 14928
subst 14757 14813 14759 14927 14929
subst 14757 14759 14560 14810 14930
* 304 14562
* 11403 14565
= 14933 11404
= 14565 1
* 304 304
* 11403 11403
= 14937 1
+ 304 14749
spec 13220 14749 13800
* 1 304
+ 13358 14941
* 51 11403
* 5 11403
+ 14943 14944
= 14945 1
+ 304 14941
+ 11403 14944
= 14948 13219
= 14944 1
+ 52 14545
+ 11239 412
+ 1 412
= 14952 14953
refl 14951
law 14955
subst 14954 52 1 11300 14956
spec 11307 1 11308
subst 14950 14951 14749 14957 14958
refl 14947
law 14960
subst 14949 14941 14749 14959 14961
+ 1 14944
= 14945 14963
= 14943 1
+ 13338 233
= 14966 1
+ 51 55
+ 51 233
= 14969 304
refl 14968
law 14971
subst 14970 55 1 11778 14972
+ 1 233
= 14966 14974
refl 13359
law 14976
subst 14975 13338 51 13353 14977
subst 14967 14968 304 14973 14978
spec 13360 1 13361
subst 14965 13359 304 14979 14980
refl 14942
law 14982
subst 14964 13358 304 14981 14983
subst 14946 14947 14939 14962 14984
spec 11406 304 14928
subst 14938 14942 14939 14985 14986
subst 14938 14939 14751 14940 14987
* 304 193
* 11403 6
= 14990 11404
refl 14989
law 14992
subst 14991 193 304 13823 14993
* 1 6
= 14565 14995
refl 14562
law 14997
subst 14996 193 304 13823 14998
subst 14935 14989 14936 14994 14999
subst 14935 14936 14751 14988 15000
refl 14932
law 15002
subst 14934 14562 14751 15001 15003
* 1 14565
= 14566 15005
refl 14563
law 15007
subst 15006 193 304 13823 15008
subst 14748 14932 14752 15004 15009
subst 14748 14752 14560 14931 15010
refl 14564
law 15012
subst 14747 14563 14560 15011 15013
subst 14569 14729 14570 14746 15014
subst 14569 14570 14561 14728 15015
subst 14568 14564 14561 15016 15013
+ 51 304
+ 51 14749
* 15018 15019
+ 51 11403
+ 51 14753
* 15021 15022
= 15023 1
+ 1 14758
+ 51 15025
+ 15019 15026
+ 5 14760
+ 51 15028
+ 15022 15029
= 15030 1
+ 14749 15026
+ 51 15032
+ 14753 15029
+ 51 15034
= 15035 304
= 15034 1
+ 14545 15026
+ 1 15038
+ 412 15029
+ 5 15040
= 15041 8
= 15040 1
+ 14545 15025
+ 51 15044
+ 412 15028
+ 51 15046
= 15047 304
= 15046 1
spec 14782 14758 14783
subst 15049 14776 14558 14787 15050
refl 15045
law 15052
subst 15048 15044 14558 15051 15053
spec 14618 15025 14625
subst 15043 15045 14586 15054 15055
refl 15039
law 15057
subst 15042 15038 14586 15056 15058
spec 14789 15026 14790
subst 15037 15039 14587 15059 15060
subst 15037 14587 14560 14588 15061
refl 15033
law 15063
subst 15036 15032 14560 15062 15064
+ 15022 1
+ 51 14788
= 15066 15067
spec 13221 14749 13222
spec 15068 15026 15069
subst 15031 15033 14561 15065 15070
* 51 15019
* 304 15019
+ 15072 15073
* 51 15022
* 11403 15022
+ 15075 15076
= 15077 1
+ 15019 15073
+ 15022 15076
= 15080 15066
= 15076 1
+ 1 14554
+ 15019 15083
+ 5 14571
+ 15022 15085
= 15086 1
+ 14749 15083
+ 51 15088
+ 14753 15085
+ 51 15090
= 15091 304
= 15090 1
+ 14545 15083
+ 1 15094
+ 412 15085
+ 5 15096
= 15097 8
spec 14782 14554 14783
refl 15095
law 15100
subst 15098 15094 14758 15099 15101
spec 14789 15083 14790
subst 15093 15095 15025 15102 15103
refl 15089
law 15105
subst 15092 15088 15025 15104 15106
spec 15068 15083 15069
subst 15087 15089 15026 15107 15108
* 1 15019
+ 15072 15110
* 5 15022
+ 15075 15112
= 15113 1
+ 15019 15110
+ 15022 15112
= 15116 15066
= 15112 1
+ 52 14831
+ 11239 14833
= 15120 1
+ 1 14831
+ 5 14833
= 15123 8
refl 15122
law 15125
subst 15124 14831 14554 14840 15126
+ 1 14833
= 15120 15128
refl 15119
law 15130
subst 15129 52 1 11300 15131
subst 15121 15122 15083 15127 15132
spec 11307 14749 11308
subst 15118 15119 15083 15133 15134
refl 15115
law 15136
subst 15117 15110 15083 15135 15137
+ 1 15112
= 15113 15139
= 15075 1
+ 13338 14872
+ 13338 14874
= 15143 1
+ 51 14872
+ 51 14874
= 15146 304
refl 15145
law 15148
subst 15147 14872 14749 14901 15149
= 15143 14905
refl 15142
law 15152
subst 15151 13338 51 13353 15153
subst 15144 15145 15019 15150 15154
spec 13360 14749 13361
subst 15141 15142 15019 15155 15156
refl 15111
law 15158
subst 15140 15072 15019 15157 15159
subst 15114 15115 15084 15138 15160
spec 11406 15019 14928
subst 15082 15111 15084 15161 15162
subst 15082 15084 15026 15109 15163
refl 15079
law 15165
subst 15081 15073 15026 15164 15166
+ 1 15076
= 15077 15168
refl 15074
law 15170
subst 15169 15072 15019 15157 15171
subst 15078 15079 15027 15167 15172
* 15021 1
+ 55 11404
= 15174 15175
spec 11407 304 11408
spec 15176 15019 15177
subst 15024 15074 15027 15173 15178
subst 15024 15027 14561 15071 15179
* 193 1
s 15181
* 15018 15182
* 15021 14551
= 15184 15174
= 14551 1
+ 14749 51
+ 14753 51
= 15188 1
+ 51 14545
+ 1 15190
spec 12676 14545 12678
+ 14545 51
+ 1 15193
+ 412 51
+ 5 15195
= 15196 8
= 14616 14953
spec 15 14545 1650
spec 15198 51 15199
refl 15194
law 15201
subst 15197 15193 15190 15200 15202
spec 14789 51 14790
subst 15189 15194 15191 15203 15204
subst 15189 15191 15019 15192 15205
s 14749
= 1 15188
+ 14749 0
s 15209
+ 14753 0
s 15211
= 15212 193
add0 14749
law 15214
refl 15210
law 15216
subst 15213 15209 14749 15215 15217
addS 14749 0
law 15219
subst 15189 15210 15207 15218 15220
refl 15187
law 15222
subst 15208 15187 15207 15221 15223
= 14551 193
= 14550 1
* 304 1
* 11403 5
= 15228 1
+ 55 14545
+ 233 412
= 15231 14953
refl 15230
law 15233
subst 15232 55 1 11778 15234
spec 11406 1 14928
subst 15229 15230 14749 15235 15236
= 14550 64
refl 15181
law 15239
subst 15238 193 304 13823 15240
subst 15226 15227 14749 15237 15241
refl 15182
law 15243
subst 15225 15181 14749 15242 15244
subst 15186 15207 15187 15224 15245
subst 15186 15187 15019 15206 15246
refl 15183
law 15248
subst 15185 15182 15019 15247 15249
* 1 14551
= 14552 15251
s 193
= 8108 1
+ 304 51
+ 11403 51
= 15256 1
+ 51 13804
+ 51 13775
= 15259 304
refl 15258
law 15261
subst 15260 13804 304 13806 15262
spec 13220 51 13800
subst 15257 15258 15018 15263 15264
s 304
= 1 15256
+ 304 0
s 15268
+ 11403 0
s 15270
= 15271 193
add0 304
law 15273
refl 15269
law 15275
subst 15272 15268 304 15274 15276
addS 304 0
law 15278
subst 15257 15269 15266 15277 15279
refl 15255
law 15281
subst 15267 15255 15266 15280 15282
= 8108 193
refl 15253
law 15285
subst 15284 193 304 13823 15286
subst 15254 15266 15255 15283 15287
subst 15254 15255 15018 15265 15288
* 15253 15182
refl 15290
law 15291
subst 15252 15253 15018 15289 15292
subst 14553 15183 15020 15250 15293
subst 14553 15020 14561 15180 15294
subst 14553 14561 14564 15017 15295
subst 14548 193 5 14549 15296
mp 14541 14542 15297
intro 15298
mp 14538 1650 15299
intro 15300
gen 15301
mp 196 14531 15302
intro 15303
dne 15304
intro 15305
gen 15306
mp 420 14529 15307
intro 15308
mp 317 2299 1650
mp 2295 15310 2582
intro 15311
mp 192 2294 15312
intro 15313
gen 15314
mp 411 15309 15315
intro 15316
imp 398 89
all 15318
= 9823 17
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
imp 688 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
* 193 5
spec 388 15330 1650
spec 15329 17 15331
imp 696 89
all 15333
imp 15334 89
spec 15333 1 1650
imp 9830 696
* 453 1
+ 15338 5
= 15339 584
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
imp 7592 15344
imp 15345 89
imp 15346 7601
all 15347
= 391 591
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
imp 257 15353
imp 15354 89
= 591 259
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 257 15360
imp 15361 89
imp 15355 15362
all 15363
all 15364
spec 402 112 1650
spec 15365 17 15366
spec 15348 5 15367
spec 15337 1 15368
mp 398 15369 1650
mp 266 15336 15370
intro 15371
mp 15335 1650 15372
intro 15373
gen 15374
mp 15319 15332 15375
intro 15376
dne 15377
gen 15378
gen 15379
gen 15380
mp 409 15317 15381
intro 15382
mp 397 1650 9969
intro 15384
dne 15385
mp 257 1650 15386
mp 395 1650 1650
intro 15388
intro 15389
mp 397 1650 15390
intro 15391
dne 15392
spec 536 1 1650
= 1 9982
subst 15395 391 127 1650 9990
subst 1893 391 259 9991 15396
mp 260 15394 15397
intro 15398
mp 538 1650 15399
intro 15400
gen 15401
mp 394 15393 15402
intro 15403
dne 15404
mp 263 15387 15405
intro 15406
intro 15407
gen 15408
gen 15409
gen 15410
gen 15411
mp 403 15383 15412
intro 15413
= 377 168
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 375 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
imp 387 15424
all 15425
= 7 168
imp 15427 89
all 15428
imp 15429 89
+ 14532 5
= 15431 0
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 15430 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
ind 387
+ 58 0
= 15443 0
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 308 15448
imp 15449 89
spec 15439 0 1650
mp 308 1650 13741
* 193 0
+ 15453 0
= 15454 0
spec 15445 0 1650
* 6 0
+ 15457 0
= 15458 1
mul0 193
law 15460
add0 15453
law 15462
subst 15459 15453 0 15461 15463
mp 15455 15456 15464
intro 15465
mp 15447 15452 15466
intro 15467
mp 15450 15451 15468
intro 15469
mp 15441 15442 15470
+ 643 5
= 15472 371
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 12844 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
mp 381 1650 1650
intro 15483
intro 15484
mp 383 1650 15485
intro 15486
dne 15487
+ 10028 5
= 15489 633
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
imp 12931 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
= 6 371
imp 15500 89
= 7806 633
imp 15502 89
all 15503
imp 15504 89
+ 643 168
= 15506 371
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 15505 15511
imp 15512 89
spec 15497 6 1650
imp 13774 89
= 7811 5
imp 15516 89
all 15517
imp 15518 89
imp 15515 15519
imp 7039 15520
spec 210 6 1650
spec 15521 371 15522
mp 9156 15523 1650
mp 15501 15524 1650
mp 15505 1650 15525
+ 376 6
= 15527 168
spec 15508 1 1650
+ 640 168
= 15530 1
s 377
s 10012
= 15533 193
refl 15532
law 15535
subst 15534 377 17 1650 15536
addS 376 5
law 15538
subst 15531 15532 168 15537 15539
mp 15528 15529 15540
intro 15541
mp 15510 15526 15542
intro 15543
mp 15513 15514 15544
intro 15545
mp 15499 1650 15546
intro 15547
+ 643 0
= 15549 371
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
imp 10762 15554
imp 15555 89
spec 15497 0 1650
spec 308 112 1650
mp 10762 1650 15558
* 371 193
+ 15560 0
= 15561 168
spec 15551 193 1650
+ 10455 0
= 15564 1
+ 376 371
= 10296 1
+ 64 1
+ 64 168
= 15568 15569
= 1 633
= 1 168
refl 6
law 15573
subst 15572 6 371 1650 15574
refl 371
law 15576
subst 15571 371 6 15575 15577
+ 58 6
refl 15579
law 15580
subst 15570 6 371 15578 15581
subst 15567 15527 168 15540 15582
mulS 371 1
law 15584
add0 15560
law 15586
subst 15565 15560 15566 15585 15587
subst 15565 15566 168 15583 15588
mp 15562 15563 15589
intro 15590
mp 15553 15559 15591
intro 15592
mp 15556 15557 15593
intro 15594
mp 15499 1650 15595
intro 15596
mp 15501 15548 15597
intro 15598
dne 15599
mp 15499 1650 15600
intro 15601
gen 15602
mp 380 15488 15603
intro 15604
dne 15605
intro 15606
mp 383 1650 10186
intro 15608
dne 15609
mp 375 15607 15610
mp 15482 1650 15611
intro 15612
gen 15613
mp 386 1650 15614
intro 15615
dne 15616
intro 15617
gen 15618
mp 15426 15471 15619
gen 15620
mp 389 15414 15621
intro 15622
= 8 371
imp 15624 89
all 15625
imp 15626 89
imp 15627 356
imp 317 15628
all 15629
imp 15630 360
imp 15631 89
imp 15632 89
imp 317 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 368 15638
all 15639
imp 216 89
all 15641
imp 15642 89
imp 15643 356
imp 317 15644
all 15645
imp 15646 200
imp 15647 89
imp 15648 89
imp 317 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
ind 368
= 59 168
imp 15656 89
all 15657
imp 15658 89
imp 15643 15659
imp 317 15660
all 15661
imp 102 89
imp 15662 15663
imp 15664 89
imp 15665 89
imp 308 15666
imp 15667 89
spec 15652 193 1650
= 304 0
imp 15670 89
all 15671
imp 15672 89
spec 181 0 1650
imp 108 317
imp 313 15675
all 15676
spec 125 51 1650
spec 15677 1 15678
spec 15676 0 15679
mp 317 15680 1650
mp 15643 15681 1650
mp 15673 15674 15682
intro 15683
dne 15684
intro 15685
intro 15686
gen 15687
mp 15662 1650 15688
mp 102 15689 9805
intro 15690
mp 15665 15452 15691
intro 15692
mp 15668 15669 15693
intro 15694
mp 15654 15655 15695
= 8 633
imp 15697 89
all 15698
imp 15699 89
imp 15700 356
imp 317 15701
all 15702
imp 707 89
imp 15703 15704
imp 15705 89
imp 15706 89
imp 317 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
* 5 168
= 304 15713
imp 15714 89
all 15715
imp 15716 89
* 17 371
= 59 15718
imp 15719 89
all 15720
imp 15721 89
imp 15627 15722
imp 317 15723
all 15724
= 113 15713
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15725 15730
imp 15731 89
imp 15732 89
imp 15717 15733
imp 15734 89
spec 15710 14995 1650
= 304 168
imp 15737 89
all 15738
imp 15739 89
spec 323 6 6805
mp 317 15741 1650
spec 308 5 1650
mp 15740 15742 15743
mp 15717 1650 15744
imp 15572 89
= 70 112
imp 15747 89
all 15748
imp 15749 89
= 70 148
imp 15751 89
all 15752
imp 15753 89
imp 15750 15754
spec 337 1 1650
spec 336 5 15756
spec 15755 168 15757
imp 436 488
imp 317 15759
spec 15760 1 1650
mp 317 15761 1650
spec 339 17 13054
spec 209 168 10552
mp 15627 15764 1650
mp 15746 15765 1650
mp 375 15763 15766
mp 352 15762 15767
mp 356 15758 15768
mp 15722 1650 15769
intro 15770
= 64 15713
spec 15720 5 1650
= 1178 15718
subst 2579 1 168 1650 2581
* 1 371
= 376 15776
spec 66 168 1650
spec 15777 5 15778
subst 15774 168 1 15775 15779
mp 15772 15773 15780
intro 15781
mp 15722 1650 15782
intro 15783
mp 15746 15771 15784
intro 15785
dne 15786
intro 15787
intro 15788
gen 15789
mp 15725 1650 15790
= 8 15713
imp 15792 89
all 15793
imp 15794 89
spec 8945 1 8946
spec 10707 14995 15796
mp 121 15797 1650
spec 347 1 1650
spec 346 6 15799
mp 15740 15800 15743
mp 15795 15798 15801
mp 15729 15791 15802
intro 15803
mp 15732 15745 15804
intro 15805
mp 15735 15736 15806
intro 15807
intro 15808
mp 121 1650 1650
intro 15810
intro 15811
mp 361 1650 15812
intro 15813
dne 15814
mp 121 15809 15815
intro 15816
mp 359 1650 1650
intro 15818
intro 15819
mp 361 1650 15820
intro 15821
dne 15822
mp 359 15817 15823
intro 15824
mp 362 1650 1650
intro 15826
intro 15827
mp 364 1650 15828
intro 15829
dne 15830
mp 362 15825 15831
intro 15832
mp 364 1650 9113
intro 15834
dne 15835
mp 317 15833 15836
intro 15837
mp 365 15838 1650
mp 15712 1650 15839
intro 15840
gen 15841
mp 367 1650 15842
intro 15843
dne 15844
intro 15845
gen 15846
mp 15640 15696 15847
gen 15848
mp 370 15623 15849
intro 15850
+ 11242 1
= 15852 69
imp 15853 89
all 15854
imp 15855 89
= 25 11242
imp 15857 89
all 15858
imp 15859 89
= 113 12047
imp 15861 89
all 15862
imp 15863 89
+ 12047 1
= 15865 5
imp 15866 89
all 15867
imp 15868 89
imp 15869 121
imp 15864 15870
spec 10708 11239 10709
spec 15871 59 15872
= 5 11239
spec 10559 11239 10560
= 1 11242
refl 11239
law 15877
subst 15876 11239 5 5450 15878
mp 15874 15875 15879
mp 15860 15873 15880
= 15865 148
imp 15882 89
all 15883
imp 15884 89
imp 317 15885
imp 12866 15886
= 147 4202
imp 15888 89
all 15889
imp 15890 89
imp 108 15891
imp 10754 15892
all 15893
+ 2603 1
= 15895 148
imp 15896 89
all 15897
imp 15898 89
imp 108 15899
imp 3420 15900
all 15901
all 15902
spec 157 5 1650
spec 15903 5 15904
spec 15894 51 15905
spec 15887 1 15906
mp 9148 15907 9150
mp 317 15908 1650
mp 15856 15881 15909
intro 15910
gen 15911
gen 15912
mp 348 15851 15913
intro 15914
+ 5740 1
= 15916 13775
imp 15917 89
all 15918
imp 15919 89
= 5795 18
imp 15921 89
all 15922
imp 15923 89
imp 15924 1432
all 15925
spec 166 5 1650
spec 15926 1 15927
spec 164 51 15928
= 169 13775
imp 15930 89
all 15931
imp 15932 89
= 15916 168
imp 15934 89
all 15935
imp 15936 89
+ 5745 1
= 15938 371
imp 15939 89
all 15940
imp 15941 89
= 15938 5
imp 15943 89
all 15944
imp 15945 89
imp 7039 15946
imp 15942 15947
+ 5782 1
= 15949 17
imp 15950 89
all 15951
imp 15952 89
= 15949 5
imp 15954 89
all 15955
imp 15956 89
imp 108 15957
imp 15953 15958
all 15959
spec 125 13775 1650
spec 15960 6 15961
spec 15948 13804 15962
= 13775 6
imp 13778 15946
spec 110 13775 1650
spec 15965 6 15966
subst 15572 6 11403 13793 15574
subst 13778 11403 6 15968 13776
mp 15964 15967 15969
mp 15937 15963 15970
= 7 13775
imp 15972 89
all 15973
imp 15974 89
= 737 168
imp 15976 89
all 15977
imp 15978 89
imp 186 7039
imp 15979 15980
spec 7052 193 7053
spec 15981 13804 15982
mp 173 15983 1650
= 193 13804
imp 13803 186
spec 110 193 1650
spec 15986 13804 15987
subst 13807 13804 304 13806 13821
subst 13803 304 13804 15989 13823
mp 15985 15988 15990
mp 15975 15984 15991
mp 15933 15971 15992
mp 15920 15929 15993
intro 15994
gen 15995
gen 15996
mp 341 15915 15997
intro 15998
= 1097 421
imp 16000 89
all 16001
imp 16002 89
* 112 64
= 16004 69
spec 16001 64 1650
* 127 2609
= 16007 1
* 326 5
* 4202 17
= 16010 1178
refl 16009
law 16012
subst 16011 326 17 1650 16013
= 1 16010
spec 5662 5 5663
subst 16015 16009 16004 16016 16013
subst 16008 16009 69 16014 16017
mp 16005 16006 16018
intro 16019
mp 16003 1650 16020
intro 16021
gen 16022
mp 329 1650 16023
intro 16024
dne 16025
intro 16026
gen 16027
gen 16028
gen 16029
mp 338 15999 16030
intro 16031
+ 13338 1
= 16033 69
imp 16034 89
all 16035
imp 16036 89
= 304 13338
imp 16038 89
all 16039
imp 16040 89
= 16033 5
imp 16042 89
all 16043
imp 16044 89
imp 16045 317
imp 16041 16046
spec 15677 13338 15678
spec 16047 59 16048
= 51 13338
= 51 1
imp 16051 317
spec 110 51 1650
spec 16052 13338 16053
= 1 13338
refl 13338
law 16056
subst 16055 13338 51 13353 16057
mp 16050 16054 16058
mp 16041 16049 16059
= 16033 148
imp 16061 89
all 16062
imp 16063 89
imp 317 16064
imp 565 16065
= 10773 4202
imp 16067 89
all 16068
imp 16069 89
imp 108 16070
imp 432 16071
all 16072
spec 10788 5 10789
spec 16073 51 16074
spec 16066 1 16075
mp 313 16076 1650
mp 317 16077 1650
mp 16037 16060 16078
intro 16079
intro 16080
gen 16081
gen 16082
mp 325 16032 16083
intro 16084
imp 97 308
spec 175 0 1650
spec 16086 1 16087
mp 97 16088 12826
gen 16089
mp 309 16085 16090
intro 16091
= 51 240
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
imp 238 16097
imp 16098 89
= 51 259
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 257 16104
imp 16105 89
s 2605
+ 16107 1
= 16108 273
imp 16109 89
all 16110
imp 16111 89
+ 278 2605
= 51 16113
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 16112 16118
imp 16119 89
imp 16106 16120
imp 251 16121
all 16122
all 16123
imp 16099 89
imp 16124 16125
imp 16126 89
imp 16127 89
imp 16099 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
spec 300 51 1650
s 13338
= 232 16135
imp 16136 89
all 16137
imp 16138 89
* 1 16135
+ 16140 51
= 51 16141
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 16139 16146
imp 16147 89
* 168 51
s 16149
= 7 16150
imp 16151 89
all 16152
imp 16153 89
* 1 16150
+ 16155 5
= 51 16156
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
imp 16154 16161
imp 16162 89
s 4810
+ 16164 1
* 271 51
s 16166
= 16165 16167
imp 16168 89
all 16169
imp 16170 89
* 1 16167
+ 16172 4810
= 51 16173
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 16171 16178
imp 16179 89
imp 16163 16180
imp 251 16181
all 16182
all 16183
imp 16148 89
imp 16184 16185
imp 16186 89
imp 16187 89
imp 16148 16188
imp 16189 89
spec 16131 51 1650
+ 231 0
= 16192 16135
spec 16137 0 1650
= 16192 1
+ 51 51
= 1 16135
= 16135 1
= 1 16196
= 16196 1
+ 51 0
s 16201
= 16202 193
add0 51
law 16204
refl 16202
law 16206
subst 16203 16201 51 16205 16207
addS 51 0
law 16209
subst 16200 16202 231 16208 16210
refl 16196
law 16212
subst 16199 16196 231 16211 16213
= 16135 193
refl 16135
law 16216
subst 16215 13338 51 13353 16217
subst 16198 231 16196 16214 16218
subst 16197 16135 16196 16219 16217
+ 16196 0
add0 16196
law 16222
= 16192 13809
refl 16192
law 16225
subst 16224 231 16196 16214 16226
subst 16195 16221 16196 16223 16227
subst 16195 16196 16135 16220 16228
mp 16193 16194 16229
intro 16230
mp 16139 1650 16231
* 0 16135
+ 16233 51
= 51 16234
spec 16143 0 1650
= 1 16234
= 16234 1
+ 0 51
spec 3 51 1650
= 16234 13804
= 16233 1
* 0 16196
spec 49 16196 1650
= 16233 48
refl 16233
law 16246
subst 16245 16135 16196 16219 16247
subst 16242 16243 0 16244 16248
refl 16234
law 16250
subst 16241 16233 0 16249 16251
subst 16238 16239 51 16240 16252
subst 16237 16234 51 16253 16251
mp 16235 16236 16254
intro 16255
mp 16145 16232 16256
intro 16257
mp 16148 1650 16258
mp 16184 1650 9212
mp 16148 16260 16258
intro 16261
mp 16187 16259 16262
intro 16263
mp 16190 16191 16264
intro 16265
mp 16133 16134 16266
intro 16267
gen 16268
mp 303 16092 16269
intro 16270
imp 117 89
= 221 220
= 220 2590
= 17 112
imp 16274 16275
imp 13746 16276
= 2590 221
imp 16278 1607
imp 1432 16279
all 16280
spec 226 5 1650
spec 16281 17 16282
spec 16277 1 16283
imp 15704 436
spec 206 17 1650
spec 16285 5 16286
mp 16272 16287 1650
mp 447 16284 16288
* 112 6
= 1 16290
refl 220
law 16292
subst 16291 220 221 1650 16293
mp 16273 16289 16294
subst 3706 5 17 16295 3789
mp 37 1650 16296
intro 16297
= 2590 220
imp 16299 1694
imp 132 16300
= 2587 221
= 127 5
imp 16302 16303
imp 3662 16304
all 16305
spec 226 17 1650
spec 16306 5 16307
spec 16301 1 16308
mp 117 16309 1650
mp 222 16310 1650
mp 37 1650 16311
intro 16312
mp 16272 16298 16313
intro 16314
dne 16315
intro 16316
gen 16317
gen 16318
gen 16319
mp 230 16271 16320
intro 16321
= 14995 0
= 127 128
= 1 11417
refl 5470
law 16326
subst 16325 5470 112 12211 16327
subst 16324 0 1 2582 16328
subst 1782 113 17 1650 16329
intro 16330
= 15568 0
= 11884 0
imp 16333 191
spec 218 64 1650
spec 16334 1 16335
+ 2609 5
= 16337 1
= 1 15713
mulS 1 5
law 16340
refl 14995
law 16342
subst 16339 14995 15568 16341 16343
subst 16338 14995 0 1650 16344
mp 16332 16336 16345
mp 191 16331 16346
intro 16347
+ 16290 14995
+ 16290 0
= 16349 16350
+ 1 15713
= 16352 13809
= 15713 0
imp 16353 16354
+ 1 15718
= 16356 13
= 15718 5
imp 16357 16358
all 16359
spec 46 14995 1650
spec 16360 0 16361
spec 16355 16290 16362
* 127 168
+ 16364 15713
= 16365 1
* 113 6
* 5794 168
= 16368 1
* 17 6
* 112 168
= 16371 1
+ 16364 0
= 1 16373
add0 16290
law 16375
refl 16350
law 16377
subst 16374 16350 16290 16376 16378
= 1 16364
refl 16290
law 16381
subst 16380 16290 16370 1650 16382
subst 16372 16290 16350 16379 16383
* 1 168
= 16368 16385
refl 16367
law 16387
subst 16386 113 17 1650 16388
subst 16369 16370 16350 16384 16389
+ 4810 112
+ 64 16391
+ 1 16392
= 1 16368
* 5741 11403
+ 5 127
* 16396 5712
= 16397 1
+ 1 64
+ 16399 16391
+ 14045 1
+ 5 11884
= 16401 16402
spec 22 64 11188
spec 16403 16391 16404
* 1 11403
* 112 11403
+ 16406 16407
* 5 5712
* 127 5712
+ 16409 16410
= 16411 1
+ 16399 16407
+ 14045 16410
= 16414 16401
= 16410 1
+ 112 4810
spec 11633 4810 11634
+ 12047 148
* 127 51
+ 16420 146
= 16421 1
+ 112 148
+ 127 146
= 16424 128
refl 16423
law 16426
subst 16425 148 4810 4826 16427
= 16421 14330
spec 53 112 1650
refl 16419
law 16431
subst 16429 12047 112 16430 16432
subst 16422 16423 16417 16428 16433
* 127 304
+ 16420 1097
= 16435 16436
spec 14115 51 14116
spec 16437 5 16438
subst 16416 16419 16417 16434 16439
subst 16416 16417 16391 16418 16440
refl 16413
law 16442
subst 16415 16407 16391 16441 16443
+ 1 16410
= 16411 16445
= 16409 1
+ 52 64
+ 11239 2609
+ 1 2609
= 16449 16450
refl 16448
law 16452
subst 16451 52 1 11300 16453
spec 11307 5 11308
subst 16447 16448 16399 16454 16455
refl 16408
law 16457
subst 16446 16406 16399 16456 16458
subst 16412 16413 16400 16444 16459
* 16396 1
+ 59 1097
= 16461 16462
spec 79 112 11318
spec 16463 11403 16464
subst 16398 16408 16400 16460 16465
subst 16398 16400 16393 16405 16466
* 5741 6
* 16396 168
= 16469 16461
refl 16468
law 16471
subst 16470 6 11403 13793 16472
spec 11633 1 11634
subst 16386 113 5741 16474 16388
subst 16369 16468 16395 16473 16475
subst 16369 16395 16393 16467 16476
subst 16394 16367 16393 16477 16388
+ 16391 16399
+ 4794 127
+ 16480 14045
= 16481 1
+ 64 112
+ 1 16483
+ 4810 16484
+ 2609 127
+ 5 16486
+ 4794 16487
= 16488 1
+ 4810 16483
+ 1 16490
+ 4794 16486
+ 5 16492
= 16493 8
+ 4794 11884
+ 2609 13206
= 16495 16496
spec 14222 64 14223
spec 16497 112 16498
refl 16491
law 16500
subst 16494 16490 16392 16499 16501
spec 14222 1 14223
spec 13208 16483 16503
subst 16489 16491 16393 16502 16504
+ 112 16399
+ 4810 16506
+ 127 14045
+ 4794 16508
= 16509 13206
= 16508 1
+ 112 64
+ 1 16512
+ 127 2609
+ 5 16514
= 16515 8
spec 11633 64 11634
refl 16513
law 16518
subst 16516 16512 16483 16517 16519
spec 5777 64 11653
subst 16511 16513 16484 16520 16521
refl 16507
law 16523
subst 16510 16506 16484 16522 16524
+ 16480 1
+ 4794 128
= 16526 16527
+ 869 5
+ 16529 1
= 16530 14218
all 16531
spec 23 4810 1650
spec 16532 112 16533
spec 16528 16399 16534
subst 16482 16507 16485 16525 16535
subst 16482 16485 16393 16505 16536
+ 16391 14995
+ 16480 15713
= 16539 16526
= 15713 1
= 15713 59
subst 16542 6 11403 13793 16343
subst 16541 16406 16399 16456 16543
refl 16538
law 16545
subst 16540 14995 16399 16544 16546
= 16365 16352
= 16364 1
= 16364 1097
subst 16550 6 11403 13793 16382
subst 16549 16407 16391 16441 16551
refl 16349
law 16553
subst 16548 16290 16391 16552 16554
subst 16366 16538 16479 16547 16555
subst 16366 16479 16393 16537 16556
subst 16366 16393 16367 16478 16557
subst 16366 16367 16350 16390 16558
mp 16351 16363 16559
mp 16323 16348 16560
mp 1694 1650 16561
intro 16562
gen 16563
mp 116 1650 16564
intro 16565
dne 16566
intro 16567
intro 16568
gen 16569
gen 16570
gen 16571
mp 227 16322 16572
intro 16573
+ 5 193
= 16575 0
= 193 0
imp 16576 16577
imp 217 16578
all 16579
= 13809 0
imp 16581 1470
ind 217
intro 3891
mp 16582 16583 16584
= 9 0
nz 8
law 16587
s 18
= 16589 1
+ 17 6
= 1 16591
addS 5 1
law 16593
refl 16575
law 16595
subst 16592 16575 9 16594 16596
subst 16590 16575 0 1650 16597
mp 16586 16588 16598
intro 16599
dne 16600
intro 16601
intro 16602
gen 16603
mp 16580 16585 16604
gen 16605
mp 219 16574 16606
intro 16607
spec 7052 1 7053
spec 12820 5 16609
spec 8089 1 8090
mp 108 16611 1650
mp 187 16612 1650
mp 186 16610 16613
mp 204 16614 1650
mp 9193 9194 16615
intro 16616
dne 16617
intro 16618
intro 16619
gen 16620
gen 16621
mp 215 16608 16622
intro 16623
mp 192 2294 1650
= 634 112
imp 16626 89
all 16627
imp 16628 89
spec 16627 1 1650
+ 633 5
= 16631 1
= 1 133
refl 135
law 16634
subst 16633 135 17 1650 16635
subst 6472 17 135 16636 6480
= 16631 128
+ 51 5741
+ 112 193
+ 127 6
= 1 16641
= 16641 1
+ 127 11403
= 16644 1
+ 51 5794
= 16646 304
refl 5773
law 16648
subst 16647 113 5741 16474 16649
+ 127 304
+ 51 128
= 16651 16652
spec 11645 51 11646
spec 16653 1 16654
subst 16645 5773 16639 16650 16655
= 16641 128
refl 16640
law 16658
subst 16657 193 304 13823 16659
subst 16643 5772 16639 16656 16660
subst 16642 16640 16639 16661 16659
+ 5714 1
+ 5770 5
= 16664 1
+ 5770 1
= 16666 16652
spec 13221 112 13222
spec 16667 1 16668
subst 16665 5773 16639 16650 16669
= 16631 13
refl 737
law 16672
subst 16671 371 5714 12221 16673
subst 16632 16663 16639 16670 16674
subst 16632 16639 16640 16662 16675
subst 16638 193 5 14549 16676
subst 16632 135 17 16637 16677
mp 12815 16630 16678
intro 16679
mp 16629 1650 16680
intro 16681
gen 16682
mp 196 16625 16683
intro 16684
dne 16685
mp 12818 1650 16686
intro 16687
= 112 113
subst 16689 0 1 2582 5476
subst 7335 25 5 1650 16690
mp 37 1650 16691
intro 16692
dne 16693
mp 12818 1650 16694
intro 16695
mp 192 16688 16696
intro 16697
dne 16698
mp 12818 1650 16699
intro 16700
gen 16701
mp 107 1650 16702
intro 16703
dne 16704
intro 16705
intro 16706
gen 16707
gen 16708
mp 211 16624 16709
intro 16710
imp 186 89
= 8 168
imp 16713 89
all 16714
imp 16715 89
imp 16712 16716
all 16717
imp 206 16718
all 16719
imp 97 89
imp 16721 15643
all 16722
ind 206
mp 97 1650 12826
intro 16725
dne 16726
intro 16727
gen 16728
mp 16723 16724 16729
= 25 371
imp 16731 89
all 16732
imp 16733 89
spec 175 1 1650
spec 174 17 16735
spec 16285 1 1650
= 634 6
imp 16738 89
all 16739
imp 16740 89
imp 707 16741
spec 175 17 1650
spec 16742 1 16743
mp 121 16744 1650
subst 7049 193 5 14549 16745
mp 12818 1650 16746
intro 16747
mp 360 16737 16748
mp 352 16736 16749
subst 15700 193 5 14549 16750
mp 16734 1650 16751
intro 16752
gen 16753
mp 196 16625 16754
intro 16755
dne 16756
mp 16716 1650 16757
intro 16758
spec 97 6 1650
subst 15627 0 1 2582 16760
mp 16716 1650 16761
intro 16762
mp 192 16759 16763
intro 16764
dne 16765
intro 16766
gen 16767
intro 16768
gen 16769
mp 16720 16730 16770
mp 207 16711 16771
intro 16772
imp 16577 89
= 6 193
imp 16775 89
all 16776
imp 16777 89
imp 16774 16778
imp 198 16779
all 16780
= 0 193
imp 16782 89
all 16783
imp 16784 89
imp 1483 16785
ind 198
dne 3893
intro 16788
mp 16786 16787 16789
= 193 193
spec 16776 1 1650
refl 193
law 16793
mp 16791 16792 16794
intro 16795
intro 16796
intro 16797
gen 16798
mp 16781 16790 16799
mp 199 16773 16800
intro 16801
mp 186 16610 1650
spec 110 1 1650
spec 109 5 16804
subst 3706 5 1 1650 3789
mp 2579 16805 16806
mp 204 16803 16807
mp 9193 9194 16808
intro 16809
intro 16810
gen 16811
gen 16812
mp 190 16802 16813
intro 16814
nz 1
law 16816
= 16575 13779
+ 1 6
= 16819 13809
= 6 0
imp 16820 16821
+ 1 168
= 16823 13
= 168 5
imp 16824 16825
all 16826
spec 46 193 1650
spec 16827 0 16828
spec 16822 5 16829
= 16591 1
= 1 5469
refl 13779
law 16833
subst 16832 13779 5 13783 16834
subst 13759 5 13779 16835 1650
+ 17 11403
= 16837 1
+ 17 304
= 16839 13768
spec 11487 51 11488
spec 16840 1 16841
subst 16838 12675 13756 13766 16842
= 16591 25
subst 16844 193 304 13823 16596
subst 16831 12674 13756 16843 16845
subst 16831 13756 7 13798 16846
subst 16831 7 13779 16836 16847
mp 16818 16830 16848
mp 16577 16817 16849
mp 89 1650 16850
intro 16851
gen 16852
mp 179 1650 16853
intro 16854
dne 16855
intro 16856
gen 16857
mp 182 16815 16858
intro 16859
spec 15977 1 1650
+ 371 5
= 16862 193
= 1 135
refl 25
law 16865
subst 16864 25 5 1650 16866
subst 3706 5 25 16867 3789
= 16862 1
+ 51 42
s 25
s 135
= 1 16872
= 16872 1
+ 42 51
+ 5 112
+ 16876 51
= 16877 1
+ 1 5712
spec 12676 17 12678
+ 1 5740
+ 5 5745
= 16882 8
refl 16881
law 16884
subst 16883 5740 5712 5744 16885
+ 16876 1
= 16887 11485
spec 22 17 11188
spec 16888 51 16889
subst 16878 16881 16879 16886 16890
subst 16878 16879 16870 16880 16891
s 42
= 1 16877
+ 42 0
s 16895
+ 16876 0
s 16897
= 16898 193
add0 42
law 16900
refl 16896
law 16902
subst 16899 16895 42 16901 16903
addS 42 0
law 16905
subst 16878 16896 16893 16904 16906
refl 16875
law 16908
subst 16894 16875 16893 16907 16909
= 16872 193
spec 5742 1 5743
refl 16871
law 16913
subst 16911 25 42 16912 16914
subst 16874 16893 16875 16910 16915
subst 16874 16875 16870 16892 16916
subst 16873 16871 16870 16917 16914
+ 5714 5
= 16919 1
+ 51 135
= 16921 304
refl 13768
law 16923
subst 16922 25 42 16912 16924
= 16663 5773
spec 13221 17 13222
spec 16926 1 16927
subst 16920 13768 16870 16925 16928
= 16862 13
refl 169
law 16931
subst 16930 168 5712 5760 16932
subst 16869 13767 16870 16929 16933
subst 16869 16870 16871 16918 16934
subst 16863 25 5 16868 16935
mp 170 16861 16936
intro 16937
mp 15979 1650 16938
intro 16939
gen 16940
mp 107 1650 16941
intro 16942
dne 16943
intro 16944
gen 16945
gen 16946
mp 176 16860 16947
intro 16948
spec 130 1 1650
+ 113 5
= 16951 18
= 5795 113
= 5794 112
imp 16953 16954
= 8644 8
= 8643 5
imp 16956 16957
all 16958
spec 40 113 1650
spec 16959 17 16960
spec 16955 5 16961
+ 5794 17
= 16963 1
+ 1 16876
+ 133 5
= 1 16966
= 16966 1
+ 5707 5
= 16969 1
+ 5 5741
spec 32 112 11503
+ 17 5794
= 16973 25
refl 11485
law 16975
subst 16974 113 5741 16474 16976
+ 5707 1
+ 17 128
= 16978 16979
spec 11146 112 11147
spec 16980 1 16981
subst 16970 11485 16971 16977 16982
subst 16970 16971 16965 16972 16983
= 16966 13
spec 11633 5 11634
refl 159
law 16987
subst 16985 135 16876 16986 16988
subst 16968 16887 16965 16984 16989
subst 16967 159 16965 16990 16988
+ 5741 5
+ 16396 17
= 16993 1
+ 1 135
+ 5 133
= 16996 8
refl 16995
law 16998
subst 16997 135 16876 16986 16999
+ 16396 1
= 17001 5776
spec 22 112 11188
spec 17002 5 17003
subst 16994 16995 16965 17000 17004
= 16963 42
refl 16951
law 17007
subst 17006 113 5741 16474 17008
subst 16964 16992 16965 17005 17009
subst 16964 16965 159 16991 17010
subst 16964 159 18 1650 17011
mp 16952 16962 17012
mp 114 16950 17013
intro 17014
mp 132 1650 17015
intro 17016
gen 17017
mp 162 1650 17018
intro 17019
dne 17020
intro 17021
gen 17022
gen 17023
gen 17024
mp 167 16949 17025
intro 17026
+ 1287 1
= 17028 146
imp 17029 89
all 17030
imp 17031 89
+ 5566 1
= 17033 1287
imp 17034 89
all 17035
imp 17036 89
+ 4810 1097
+ 1287 17038
= 17039 146
spec 17035 17038 1650
+ 4794 64
+ 5566 17042
= 17043 1030
= 1 11034
refl 547
law 17046
subst 17045 547 127 1650 17047
subst 6717 127 547 17048 6719
* 11034 5
+ 4794 17050
+ 5566 17051
* 11034 1
= 17052 17053
= 1 5794
refl 113
law 17056
subst 17055 113 17 1650 17057
subst 6472 17 113 17058 6480
= 17052 1
+ 4810 869
+ 1738 17061
+ 64 17062
* 547 113
* 11034 5794
= 1 17065
= 17065 1
+ 5 267
* 17068 5741
+ 17 584
* 17070 16396
= 17071 1
+ 64 4810
+ 1738 869
+ 17073 17074
+ 2609 4794
+ 909 7535
+ 17076 17077
= 17078 1
+ 4810 17074
+ 64 17080
+ 4794 17077
+ 2609 17082
= 17083 11884
+ 4794 11116
+ 909 13206
= 17085 17086
spec 14222 1738 14223
spec 17087 869 17088
refl 17081
law 17090
subst 17084 17080 17062 17089 17091
+ 17076 1
= 17093 16496
spec 11994 4810 11995
spec 17094 17074 17095
subst 17079 17081 17063 17092 17096
* 5 5741
* 267 5741
+ 17098 17099
* 17 16396
* 584 16396
+ 17101 17102
= 17103 1
+ 17073 17099
+ 17076 17102
= 17106 17093
= 17102 1
+ 1191 1287
+ 6053 5566
= 17110 1
+ 1738 1287
+ 909 5566
= 17113 11116
spec 11714 112 11715
refl 17112
law 17116
subst 17114 1287 869 17115 17117
+ 1 5566
= 17110 17119
refl 17109
law 17121
subst 17120 1191 1738 11716 17122
subst 17111 17112 17074 17118 17123
* 584 8
+ 6053 1551
= 17125 17126
* 591 8
* 591 5
+ 17129 1837
= 17128 17130
all 17131
spec 74 267 1650
spec 17132 1 17133
spec 17127 112 17134
subst 17108 17109 17074 17124 17135
refl 17105
law 17137
subst 17107 17099 17074 17136 17138
+ 1 17102
= 17103 17140
= 17101 1
+ 59 4810
+ 69 4794
= 17144 14067
refl 17143
law 17146
subst 17145 59 64 13266 17147
spec 11256 1 11257
spec 72 112 17149
subst 17142 17143 17073 17148 17150
refl 17100
law 17152
subst 17141 17098 17073 17151 17153
subst 17104 17105 17075 17139 17154
* 17070 1
+ 70 1551
= 17156 17157
* 135 1
+ 326 59
= 17159 17160
all 17161
spec 80 5 1650
spec 17162 267 17163
spec 17158 5741 17164
subst 17072 17100 17075 17155 17165
subst 17072 17075 17063 17097 17166
* 17068 113
* 17070 5794
= 17169 17156
refl 17168
law 17171
subst 17170 113 5741 16474 17172
* 1 5794
= 17065 17174
spec 11348 5 11349
refl 17064
law 17177
subst 17175 547 17068 17176 17178
subst 17067 17168 17069 17173 17179
subst 17067 17069 17063 17167 17180
subst 17066 17064 17063 17181 17178
+ 1738 4810
+ 64 17183
+ 869 17184
+ 909 4794
+ 2609 17186
+ 7535 17187
= 17188 1
+ 869 17183
+ 64 17190
+ 7535 17186
+ 2609 17192
= 17193 11884
= 17192 1
+ 869 4810
+ 1738 17196
+ 7535 4794
+ 909 17198
= 17199 11116
+ 7535 1
+ 1 7535
= 17201 17202
spec 15 869 1650
spec 17203 4810 17204
refl 17197
law 17206
subst 17200 17196 17061 17205 17207
+ 7535 11116
+ 909 17201
= 17209 17210
+ 7562 8
+ 7562 1
+ 5 17213
= 17212 17214
all 17215
spec 34 869 1650
spec 17216 1738 17217
spec 17211 4810 17218
subst 17195 17197 17062 17208 17219
refl 17191
law 17221
subst 17194 17190 17062 17220 17222
+ 7535 11884
+ 2609 17201
= 17224 17225
spec 17216 64 17217
spec 17226 17183 17227
subst 17189 17191 17063 17223 17228
* 547 1
+ 4810 17230
+ 869 17231
+ 7535 17051
= 17233 17201
= 17051 1
+ 64 1738
+ 4810 17236
+ 2609 909
+ 4794 17238
= 17239 1
+ 4810 1738
+ 64 17241
+ 4794 909
+ 2609 17243
= 17244 11884
spec 14068 1738 14069
refl 17242
law 17247
subst 17245 17241 17183 17246 17248
spec 16497 1738 16498
subst 17240 17242 17184 17249 17250
= 17051 13206
= 17050 1
* 17068 1
* 17070 5
= 17255 1
+ 59 1191
+ 69 6053
= 17258 1
+ 64 1191
+ 2609 6053
= 17261 11884
refl 17260
law 17263
subst 17262 1191 1738 11716 17264
= 17258 11720
refl 17257
law 17267
subst 17266 59 64 13266 17268
subst 17259 17260 17236 17265 17269
spec 17158 1 17164
subst 17256 17257 17236 17270 17271
= 17050 64
refl 17230
law 17274
subst 17273 547 17068 17176 17275
subst 17253 17254 17236 17272 17276
refl 17231
law 17278
subst 17252 17230 17236 17277 17279
subst 17235 17237 17184 17251 17280
refl 17232
law 17282
subst 17234 17231 17184 17281 17283
+ 1 17051
= 17052 17285
+ 1287 17231
refl 17287
law 17288
subst 17286 1287 869 17115 17289
subst 17060 17232 17185 17284 17290
subst 17060 17185 17063 17229 17291
subst 17060 17063 17064 17182 17292
subst 17054 113 17 17059 17293
subst 17044 547 127 17049 17294
mp 17040 17041 17295
intro 17296
mp 17037 1650 17297
intro 17298
gen 17299
mp 116 1650 17300
intro 17301
dne 17302
mp 17032 1650 17303
intro 17304
gen 17305
mp 131 1650 17306
intro 17307
dne 17308
intro 17309
intro 17310
gen 17311
gen 17312
gen 17313
gen 17314
mp 158 17027 17315
intro 17316
+ 5704 1
= 17318 133
imp 17319 89
all 17320
imp 17321 89
+ 1290 1
= 17323 5704
imp 17324 89
all 17325
imp 17326 89
+ 5704 8
= 17328 133
spec 17325 8 1650
+ 1290 18
= 17331 5741
+ 11034 1
= 17331 17333
= 17331 1
+ 5 5767
+ 1 17336
+ 547 113
+ 11034 5794
= 1 17339
= 17339 1
+ 17068 5741
+ 17070 16396
= 17343 1
+ 1 5767
+ 5 17345
spec 32 5767 11503
+ 267 5741
+ 5 17348
+ 584 16396
+ 17 17350
= 17351 25
= 17350 1
+ 1 5704
+ 5 1290
= 17355 8
spec 11348 112 11349
refl 17354
law 17358
subst 17356 5704 5767 17357 17359
+ 591 8
+ 5 1785
= 17361 17362
all 17363
spec 34 267 1650
spec 17364 1 17365
spec 5732 112 17366
subst 17353 17354 17345 17360 17367
refl 17349
law 17369
subst 17352 17348 17345 17368 17370
+ 17070 1
+ 17 1500
= 17372 17373
spec 11146 267 11147
spec 17374 5741 17375
subst 17344 17349 17346 17371 17376
subst 17344 17346 17337 17347 17377
+ 17068 113
+ 17070 5794
= 17380 17372
refl 17379
law 17382
subst 17381 113 5741 16474 17383
+ 1 5794
= 17339 17385
refl 17338
law 17387
subst 17386 547 17068 17176 17388
subst 17341 17379 17342 17384 17389
subst 17341 17342 17337 17378 17390
subst 17340 17338 17337 17391 17388
+ 5767 13
+ 127 584
+ 17394 11197
= 17395 1
+ 1 17068
+ 112 17397
+ 5 17070
+ 127 17399
= 17400 1
+ 112 17068
+ 1 17402
+ 127 17070
+ 5 17404
= 17405 8
+ 127 25
= 17407 16979
spec 11645 5 11646
spec 17408 267 17409
refl 17403
law 17411
subst 17406 17402 17336 17410 17412
spec 5777 17068 11653
subst 17401 17403 17337 17413 17414
+ 267 13
+ 112 17416
+ 584 11197
+ 127 17418
= 17419 128
= 17418 1
+ 1 547
+ 5 11034
= 17423 8
refl 17422
law 17425
subst 17424 547 17068 17176 17426
spec 5732 5 17366
subst 17421 17422 17397 17427 17428
refl 17417
law 17430
subst 17420 17416 17397 17429 17431
+ 17394 1
+ 127 1500
= 17433 17434
+ 547 1
= 17436 11642
all 17437
spec 23 112 1650
spec 17438 267 17439
spec 17435 13 17440
subst 17396 17417 17398 17432 17441
subst 17396 17398 17337 17415 17442
+ 5767 8
+ 17394 18
= 17445 17433
refl 17444
law 17447
subst 17446 8 13 11445 17448
+ 1 18
= 17331 17450
refl 17328
law 17452
subst 17451 5704 5767 17357 17453
subst 17335 17444 17393 17449 17454
subst 17335 17393 17337 17443 17455
subst 17335 17337 17338 17392 17456
subst 17334 113 17 17059 17457
subst 17332 547 127 17049 17458
mp 17329 17330 17459
intro 17460
mp 17327 1650 17461
intro 17462
gen 17463
mp 116 1650 17464
intro 17465
dne 17466
mp 17322 1650 17467
intro 17468
gen 17469
mp 131 1650 17470
intro 17471
dne 17472
intro 17473
intro 17474
gen 17475
gen 17476
gen 17477
gen 17478
mp 145 17317 17479
intro 17480
= 5775 17
spec 3418 8 1650
+ 267 18
= 17484 1
= 17484 13
= 1 8643
subst 17487 5794 112 1650 8765
refl 112
law 17489
subst 13009 112 5794 17488 17490
+ 1 16396
+ 8643 5
= 1 17493
= 17493 1
+ 8949 5
= 17496 1
+ 5 10014
spec 32 127 11503
+ 17 547
= 17500 25
spec 5721 1 5722
refl 5776
law 17503
subst 17501 128 10014 17502 17504
+ 8949 1
+ 17 1119
= 17506 17507
spec 11146 127 11147
spec 17508 1 17509
subst 17497 5776 17498 17505 17510
subst 17497 17498 17492 17499 17511
= 17493 13
spec 5721 5 5722
refl 5795
law 17515
subst 17513 5794 16396 17514 17516
subst 17495 17001 17492 17512 17517
subst 17494 5795 17492 17518 17516
+ 127 13
+ 267 11197
= 17521 1
+ 5 8643
= 17523 8
refl 17385
law 17525
subst 17524 5794 16396 17514 17526
spec 5733 1 5734
spec 11644 5 17528
subst 17522 17385 17492 17527 17529
= 17484 1119
refl 5775
law 17532
subst 17531 8 13 11445 17533
subst 17485 17520 17492 17530 17534
subst 17485 17492 5795 17519 17535
subst 17486 5794 112 17491 17536
subst 17485 113 17 17059 17537
mp 17482 17483 17538
intro 17539
mp 3420 1650 17540
intro 17541
gen 17542
mp 116 1650 17543
intro 17544
dne 17545
mp 1432 1650 17546
intro 17547
gen 17548
mp 116 1650 17549
intro 17550
dne 17551
intro 17552
intro 17553
gen 17554
gen 17555
gen 17556
mp 126 17481 17557
intro 17558
= 13779 1
spec 106 0 1650
= 5469 1
subst 17562 5 1 1650 13783
mp 17560 17561 17563
intro 17564
intro 17565
gen 17566
gen 17567
mp 111 17559 17568
intro 17569
= 13804 193
spec 100 51 1650
= 1 6
subst 17573 193 304 13823 16794
subst 13808 304 193 17574 13806
mp 17571 17572 17575
intro 17576
gen 17577
mp 103 17570 17578
intro 17579
spec 95 1 1650
spec 3 1 1650
mp 3 17581 17582
intro 17583
gen 17584
mp 98 17580 17585
intro 17586
= 13809 1
spec 90 0 1650
mp 17588 17589 13813
intro 17590
gen 17591
mp 93 17587 17592
intro 17593
* 69 193
* 17 221
= 17595 17596
imp 84 17597
all 17598
* 59 0
* 1 0
* 5 17601
= 17600 17602
ind 84
* 69 0
= 17605 1
* 5 0
* 17 0
= 17608 70
= 1 17607
mul0 1
law 17611
refl 17601
law 17613
subst 17610 17601 0 17612 17614
refl 17607
law 17616
subst 17609 0 17601 17615 17617
= 1 17608
mul0 5
law 17620
subst 17619 17607 0 17621 17617
subst 2295 17607 17602 17618 17622
mul0 59
law 17624
subst 17606 0 17602 17623 17625
mp 17603 17604 17626
* 421 6
= 17628 1
+ 82 69
* 421 5
+ 17631 421
= 17632 1
+ 83 69
+ 14471 421
= 17635 1
+ 59 5
* 17 17637
+ 69 17
* 112 17639
= 17640 326
= 1 16370
mulS 5 1
law 17643
refl 221
law 17645
subst 17642 221 17637 17644 17646
refl 17638
law 17648
subst 17641 17637 221 17647 17649
= 1 17640
+ 69 1
* 112 17652
+ 14471 326
= 17653 17654
spec 12060 59 12061
spec 17655 5 17656
subst 17651 17638 17634 17657 17649
subst 17636 17638 17596 17650 17658
= 17632 13562
refl 17630
law 17661
subst 17660 82 83 1650 17662
subst 17633 17634 17596 17659 17663
mulS 69 1
law 17665
subst 17629 17630 17596 17664 17666
intro 17667
gen 17668
mp 17599 17627 17669
gen 17670
gen 17671
mp 87 17594 17672
intro 17673
+ 112 17
* 17675 5
= 17676 1
* 1 18
* 5 17675
= 17679 1
+ 1178 64
+ 4810 2609
= 17682 1
+ 70 64
+ 148 2609
+ 148 1
= 17685 17686
spec 66 1 1650
spec 65 5 17688
refl 17684
law 17690
subst 17687 64 59 17689 17691
= 17682 16450
spec 65 17 17688
refl 17681
law 17695
subst 17693 1178 70 17694 17696
subst 17683 17684 77 17692 17697
* 5 113
+ 4810 59
= 17699 17700
spec 73 17 11292
spec 17701 5 17702
subst 17680 17681 77 17698 17703
* 17675 1
* 1 17675
= 17705 17706
spec 66 18 1650
spec 17707 1 17708
subst 17677 17678 77 17704 17709
gen 17710
gen 17711
gen 17712
mp 81 17674 17713
intro 17714
* 17 16575
+ 69 220
= 17716 17717
imp 72 17718
all 17719
* 5 13809
+ 59 17607
= 17721 17722
ind 72
* 17 13779
= 17725 1
= 69 1
+ 59 0
+ 69 0
= 17729 17652
refl 17728
law 17731
subst 17730 0 17607 17622 17732
= 1 17729
add0 59
law 17735
subst 17734 17728 59 17736 17732
subst 17727 17728 17722 17733 17737
= 17725 70
refl 17721
law 17740
subst 17739 13809 1 13813 17741
subst 17726 59 17722 17738 17742
mp 17723 17724 17743
* 112 16591
= 17745 1
* 17 9
* 112 16589
= 17748 1
+ 68 17
* 112 18
+ 17751 112
= 17752 1
+ 71 17
+ 421 148
+ 17755 112
= 17756 1
+ 70 17
+ 69 17758
+ 148 112
+ 421 17760
+ 421 1
= 17761 17762
mulS 17 1
law 17764
subst 16291 220 17758 17765 16293
refl 17759
law 17767
subst 17763 17758 220 17766 17768
+ 17755 1
+ 421 17686
= 17770 17771
+ 4792 5
+ 17773 1
+ 4792 8
= 17774 17775
all 17776
spec 23 69 1650
spec 17777 70 17778
spec 17772 17 17779
subst 17757 17759 17717 17769 17780
= 17752 5741
refl 17750
law 17783
subst 17782 68 71 1650 17784
subst 17753 17754 17717 17781 17785
mulS 17 8
law 17787
subst 17749 17750 17717 17786 17788
= 17745 326
refl 17716
law 17791
subst 17790 16575 9 16594 17792
subst 17746 17747 17717 17789 17793
intro 17794
gen 17795
mp 17720 17744 17796
gen 17797
gen 17798
mp 75 17715 17799
intro 17800
= 221 15330
imp 65 17802
all 17803
= 17601 48
ind 65
= 17607 1
* 0 5
= 1 17808
spec 49 1 1650
refl 48
law 17811
subst 17809 48 0 17810 17812
subst 17807 0 48 17813 17612
mp 17805 17806 17814
= 16370 1
= 17639 1
+ 64 5
* 6 17
= 1 17819
spec 62 1 1650
spec 61 5 17821
refl 15330
law 17823
subst 17820 15330 17818 17822 17824
= 17639 42
refl 17637
law 17827
subst 17826 59 64 1650 17828
subst 17817 17818 15330 17825 17829
subst 17816 17637 15330 17830 17644
intro 17831
gen 17832
mp 17804 17815 17833
gen 17834
mp 67 17801 17835
intro 17836
* 6 193
+ 221 193
= 17838 17839
imp 61 17840
all 17841
+ 17601 0
= 15453 17843
ind 61
= 15457 1
+ 17607 0
= 1 17847
add0 17601
law 17849
refl 17843
law 17851
subst 17848 17843 17601 17850 17852
subst 2295 17601 17843 17853 17615
subst 17846 0 17843 17854 15461
mp 17844 17845 17855
* 168 6
= 17857 1
+ 14032 168
= 17859 1
+ 60 6
+ 69 5
+ 17862 168
= 17863 1
+ 60 5
s 17865
+ 17862 17
s 17867
= 17868 1
+ 17637 1
s 17870
+ 17639 5
s 17872
= 17873 1
+ 17637 193
+ 17639 6
= 17876 16819
refl 17875
law 17878
subst 17877 17637 221 17647 17879
= 1 17876
addS 17637 1
law 17882
subst 17881 17875 17871 17883 17879
subst 17874 17875 17839 17880 17884
= 17868 193
+ 17862 1
+ 17652 5
= 17887 17888
+ 517 1
+ 17762 5
= 17890 17891
all 17892
spec 29 59 1650
spec 17893 1 17894
spec 17889 5 17895
refl 17866
law 17897
subst 17886 17865 17870 17896 17898
subst 17869 17871 17839 17885 17899
addS 60 5
law 17901
subst 17864 17866 17839 17900 17902
= 17859 16823
subst 17904 58 60 1650 15581
subst 17860 17861 17839 17903 17905
mulS 6 1
law 17907
subst 17858 15579 17839 17906 17908
intro 17909
gen 17910
mp 17842 17856 17911
gen 17912
mp 63 17837 17913
intro 17914
* 51 193
= 17916 193
imp 56 17917
all 17918
* 51 0
= 17920 0
ind 56
mul0 51
law 17923
mp 17921 17922 17924
* 51 6
= 17926 1
+ 55 51
+ 233 51
= 17929 1
+ 55 0
s 17931
+ 233 0
s 17933
= 17934 1
s 55
= 234 193
refl 17936
law 17938
subst 17937 55 1 1650 17939
= 17934 193
add0 55
law 17942
refl 17932
law 17944
subst 17941 17931 55 17943 17945
subst 17935 17936 193 17940 17946
addS 55 0
law 17948
subst 17930 17932 193 17947 17949
mulS 51 1
law 17951
subst 17927 17928 193 17950 17952
intro 17953
gen 17954
mp 17919 17925 17955
mp 57 17915 17956
intro 17957
= 11239 1
+ 17601 1
+ 17607 5
= 17961 1
= 17961 13
refl 17960
law 17964
subst 17963 17601 0 17612 17965
subst 17962 2 1 17582 17966
mulS 1 0
law 17968
subst 17959 17960 1 17967 17969
gen 17970
mp 54 17958 17971
intro 17972
* 0 193
= 17974 0
imp 49 17975
all 17976
* 0 0
= 17978 0
ind 49
mul0 0
law 17981
mp 17979 17980 17982
* 0 6
= 17984 1
+ 48 0
+ 17808 0
= 17987 1
add0 48
law 17989
subst 17988 48 0 1650 17990
mulS 0 1
law 17992
subst 17985 17986 0 17991 17993
intro 17994
gen 17995
mp 17977 17983 17996
mp 50 17973 17997
intro 17998
= 113 25
imp 18000 1694
= 128 8
imp 18002 16303
all 18003
spec 40 17 1650
spec 18004 5 18005
spec 18001 1 18006
= 135 1
= 16876 1
spec 14 5 13805
subst 18009 13 8 18010 1650
subst 18008 42 8 18011 16912
mp 36 18007 18012
intro 18013
gen 18014
gen 18015
gen 18016
mp 47 17999 18017
intro 18018
+ 17 193
= 18020 16575
imp 18021 37
imp 38 18022
all 18023
= 13779 13809
imp 18025 104
ind 38
subst 17562 13809 1 13813 1650
subst 1616 13779 1 18028 16835
intro 18029
mp 18026 18027 18030
= 16871 9
inj 25 8
law 18033
+ 112 6
= 18035 1
subst 18036 16575 9 16594 1650
= 1 18035
addS 17 1
law 18039
refl 18020
law 18041
subst 18038 18020 16871 18040 18042
subst 16874 18020 9 18037 18043
mp 18032 18034 18044
mp 36 1650 18045
intro 18046
intro 18047
gen 18048
mp 18024 18031 18049
gen 18050
gen 18051
mp 41 18019 18052
intro 18053
+ 112 18
= 18055 1
+ 17675 5
= 18057 1
+ 11197 1
+ 17 112
+ 18060 1
= 18061 11911
spec 11146 17 11147
spec 18062 1 18063
= 18057 13
spec 5742 5 5743
refl 19
law 18067
subst 18065 18 11197 18066 18068
subst 18058 18059 31 18064 18069
= 1 18057
+ 17675 1
= 18072 11910
spec 5797 5 5798
spec 18073 1 18074
subst 18071 19 20 18075 18068
subst 18056 19 31 18070 18076
gen 18077
gen 18078
gen 18079
mp 35 18054 18080
intro 18081
+ 17 13
+ 135 17
= 1 18084
spec 5797 1 5798
spec 11145 5 18086
refl 26
law 18088
subst 18085 26 18083 18087 18089
= 18055 113
refl 20
law 18092
subst 18091 8 13 11445 18093
subst 18056 18083 26 18090 18094
subst 18058 20 26 18095 18075
gen 18096
gen 18097
gen 18098
mp 30 18082 18099
intro 18100
+ 18 193
+ 17 16575
= 18102 18103
imp 21 18104
all 18105
+ 8 0
+ 5 13809
= 18107 18108
ind 21
+ 18 0
= 18111 1
= 18 25
= 1 13779
refl 13809
law 18115
subst 18114 13809 1 13813 18116
refl 8
law 18118
subst 18113 1 13809 18117 18119
add0 8
law 18121
subst 18112 8 18108 18120 18122
mp 18109 18110 18123
+ 17675 6
= 18125 1
s 19
s 18057
= 18128 1
s 20
s 18055
= 18131 1
+ 17 9
+ 112 16589
= 18134 113
refl 18133
law 18136
subst 18135 9 16575 16597 18137
= 1 18134
addS 17 8
law 18140
subst 18139 18133 18130 18141 18137
subst 18132 18133 18103 18138 18142
= 18128 193
refl 18127
law 18145
subst 18144 19 20 1650 18146
subst 18129 18130 18103 18143 18147
addS 18 1
law 18149
subst 18126 18127 18103 18148 18150
intro 18151
gen 18152
mp 18106 18124 18153
gen 18154
gen 18155
mp 24 18101 18156
intro 18157
= 16575 13751
imp 14 18159
all 18160
= 13809 2
ind 14
+ 0 5
= 1 18164
refl 2
law 18166
subst 18165 2 1 17582 18167
subst 17560 1 2 18168 13813
mp 18162 18163 18169
s 13
= 1 13754
spec 11 1 1650
spec 10 5 18173
subst 18172 13751 18171 18174 13825
= 16589 193
refl 9
law 18177
subst 18176 8 13 1650 18178
subst 16590 18171 13751 18175 18179
subst 16831 9 13751 18180 16594
intro 18181
gen 18182
mp 18161 18170 18183
gen 18184
mp 16 18158 18185
intro 18186
+ 6 193
s 16575
= 18188 18189
imp 10 18190
all 18191
+ 193 0
= 18193 13810
ind 10
+ 6 0
= 18196 1
subst 16775 1 13809 18117 16794
add0 193
law 18199
subst 18197 193 13810 18198 18200
mp 18194 18195 18201
+ 168 6
= 18203 1
s 7
s 13757
= 18206 1
s 9
s 16589
= 18209 193
refl 18208
law 18211
subst 18210 9 16575 16597 18212
= 18206 193
refl 18205
law 18215
subst 18214 7 9 1650 18216
subst 18207 18208 18189 18213 18217
addS 6 1
law 18219
subst 18204 18205 18189 18218 18220
intro 18221
gen 18222
mp 18192 18202 18223
gen 18224
mp 12 18187 18225
intro 18226
+ 0 193
= 18228 193
imp 3 18229
all 18230
+ 0 0
= 18232 0
ind 3
add0 0
law 18235
mp 18233 18234 18236
+ 0 6
= 18238 1
s 2
s 18164
= 18241 193
refl 18240
law 18243
subst 18242 2 1 1650 18244
addS 0 1
law 18246
subst 18239 18240 193 18245 18247
intro 18248
gen 18249
mp 18231 18237 18250
mp 4 18227 18251"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n2) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n2)) → False))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n3) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n3)) → False))))))) → (n2 = n3))))))) :=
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
