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
  peanis_table% "v n5
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 10 3
imp 9 11
v n3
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
* 1 20
+ 25 4
= 10 26
imp 27 6
all 28
imp 29 6
imp 30 6
imp 24 31
imp 32 6
s 10
+ 34 1
v n8
= 35 36
imp 37 6
all 38
imp 39 6
s 18
+ 41 1
* 34 13
s 43
= 42 44
imp 45 6
all 46
imp 47 6
v n4
* 1 44
+ 50 18
= 49 51
imp 52 6
all 53
imp 54 6
imp 55 6
imp 48 56
imp 57 6
v n10
* 18 59
s 60
+ 61 1
s 34
* 63 13
s 64
= 62 65
imp 66 6
all 67
imp 68 6
* 1 65
+ 70 60
= 49 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
imp 58 78
imp 40 79
all 80
all 81
s 13
+ 83 1
v n6
s 85
* 86 18
s 87
= 84 88
imp 89 6
all 90
imp 91 6
* 1 88
+ 93 13
= 10 94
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
imp 33 105
imp 106 6
imp 107 6
all 108
imp 109 6
imp 110 6
all 111
imp 112 6
* 1 18
= 114 49
imp 115 6
imp 113 116
imp 117 6
imp 118 6
all 119
imp 120 6
= 17 0
imp 122 6
all 123
imp 124 6
imp 14 6
* 0 1
= 127 18
imp 128 6
all 129
imp 130 6
imp 131 6
imp 126 132
imp 125 133
imp 134 6
imp 121 135
imp 136 6
imp 137 6
imp 15 138
imp 139 6
imp 140 6
imp 12 141
imp 142 6
imp 143 6
all 144
imp 145 6
= 18 3
imp 9 147
imp 14 147
v n7
= 35 150
imp 151 6
all 152
imp 153 6
imp 154 79
all 155
all 156
s 0
* 158 18
s 159
= 84 160
imp 161 6
all 162
imp 163 6
* 1 160
+ 165 13
= 10 166
imp 167 6
all 168
imp 169 6
imp 170 6
imp 164 171
imp 172 6
imp 173 6
imp 157 174
imp 175 6
imp 176 6
imp 33 177
imp 178 6
imp 179 6
all 180
imp 181 6
imp 182 6
all 183
imp 184 6
imp 185 116
imp 186 6
imp 187 6
all 188
imp 189 6
imp 190 135
imp 191 6
imp 192 6
imp 149 193
imp 194 6
imp 195 6
imp 148 196
imp 197 6
imp 198 6
all 199
imp 200 6
= 18 1
imp 201 202
imp 146 203
all 204
all 205
all 206
all 207"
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
imp 1492 1335
= 127 0
imp 1494 1335
v n11
* 5 1496
s 1497
+ 1498 1
= 1499 273
imp 1500 89
all 1501
imp 1502 89
+ 278 1497
= 127 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 266 1511
imp 1277 1512
all 1513
all 1514
imp 1515 1297
imp 1516 89
imp 1517 89
imp 247 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 1043 267
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
= 232 584
imp 1534 89
all 1535
imp 1536 89
imp 1494 89
* 584 1
= 1539 112
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1537 1545
imp 1546 89
imp 1533 1547
imp 1548 89
imp 1549 89
imp 1495 1550
imp 1551 89
imp 1552 89
imp 1493 1553
imp 1554 89
imp 1492 1400
imp 1494 1400
imp 996 1512
all 1558
all 1559
imp 1560 1031
imp 1561 89
imp 1562 89
imp 247 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 64 267
imp 1572 89
imp 1571 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 1539 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1538 1583
imp 1537 1584
imp 1585 89
imp 1578 1586
imp 1587 89
imp 1588 89
imp 1557 1589
imp 1590 89
imp 1591 89
imp 1556 1592
imp 1593 89
= 112 5
imp 1594 1595
imp 1555 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
= 64 127
imp 1604 89
imp 1363 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1372 1273
imp 1233 1611
imp 1612 89
imp 1610 1613
imp 1614 89
imp 1615 89
imp 1336 1616
imp 1617 89
imp 1618 89
imp 1334 1619
imp 1620 89
imp 1621 89
all 1622
hyp
imp 1492 1218
imp 1494 1218
imp 1165 1512
all 1627
all 1628
imp 1629 1352
imp 1630 89
imp 1631 89
imp 247 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 1573
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 1586
imp 1646 89
imp 1647 89
imp 1626 1648
imp 1649 89
imp 1650 89
imp 1625 1651
imp 1652 89
imp 1653 89
all 1654
= 112 17
= 1364 267
imp 1657 89
imp 1526 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
= 1539 17
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1538 1668
imp 1537 1669
imp 1670 89
imp 1663 1671
imp 1672 89
imp 1673 89
imp 1495 1674
imp 1675 89
imp 1676 89
imp 1493 1677
imp 1678 89
+ 591 1
= 1680 51
imp 1681 89
all 1682
imp 1683 89
imp 1684 1494
= 267 0
imp 1686 1494
= 169 1234
imp 1688 89
all 1689
imp 1690 89
v n12
* 5 1692
s 1693
+ 1694 1
= 1695 273
imp 1696 89
all 1697
imp 1698 89
+ 278 1693
= 127 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1699 1705
imp 1706 89
imp 266 1707
imp 1691 1708
all 1709
all 1710
s 762
* 1712 5
s 1713
= 737 1714
imp 1715 89
all 1716
imp 1717 89
* 1 1714
+ 1719 112
= 17 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1718 1725
imp 1726 89
imp 1727 89
imp 1711 1728
imp 1729 89
imp 1730 89
imp 247 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
= 1043 584
imp 1740 89
imp 1739 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
= 232 591
imp 1747 89
all 1748
imp 1749 89
imp 1686 89
* 591 1
= 1752 112
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1751 1757
imp 1750 1758
imp 1759 89
imp 1746 1760
imp 1761 89
imp 1762 89
imp 1687 1763
imp 1764 89
imp 1765 89
imp 1685 1766
imp 1767 89
imp 1684 1335
imp 1686 1335
imp 1277 1708
all 1771
all 1772
imp 1773 1297
imp 1774 89
imp 1775 89
imp 247 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
= 64 584
imp 1785 89
imp 1784 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
= 1752 5
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1751 1796
imp 1750 1797
imp 1798 89
imp 1791 1799
imp 1800 89
imp 1801 89
imp 1770 1802
imp 1803 89
imp 1804 89
imp 1769 1805
imp 1806 89
= 127 112
imp 1807 1808
imp 1768 1809
+ 762 1
= 1811 51
imp 1812 89
all 1813
imp 1814 89
imp 1815 1686
= 584 0
imp 1817 1686
= 169 1496
imp 1819 89
all 1820
imp 1821 89
v n13
* 5 1823
s 1824
+ 1825 1
= 1826 273
imp 1827 89
all 1828
imp 1829 89
+ 278 1824
= 127 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1830 1836
imp 1837 89
imp 266 1838
imp 1822 1839
all 1840
all 1841
s 795
* 1843 5
s 1844
= 737 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 112
= 17 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
imp 1858 89
imp 1842 1859
imp 1860 89
imp 1861 89
imp 247 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
* 1 127
= 1871 591
imp 1872 89
imp 1870 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
= 232 762
imp 1879 89
all 1880
imp 1881 89
imp 1817 89
* 762 1
= 1884 127
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1883 1889
imp 1882 1890
imp 1891 89
imp 1878 1892
imp 1893 89
imp 1894 89
imp 1818 1895
imp 1896 89
imp 1897 89
imp 1816 1898
imp 1899 89
imp 1815 1400
imp 1817 1400
imp 996 1839
all 1903
all 1904
imp 1905 1031
imp 1906 89
imp 1907 89
imp 247 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
= 64 591
imp 1917 89
imp 1916 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
= 1884 5
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1883 1928
imp 1882 1929
imp 1930 89
imp 1923 1931
imp 1932 89
imp 1933 89
imp 1902 1934
imp 1935 89
imp 1936 89
imp 1901 1937
imp 1938 89
= 267 5
imp 1939 1940
imp 1900 1941
all 1942
+ 795 1
= 1944 51
imp 1945 89
all 1946
imp 1947 89
imp 1948 1817
= 591 0
imp 1950 1817
= 169 1692
imp 1952 89
all 1953
imp 1954 89
v n14
* 5 1956
s 1957
+ 1958 1
= 1959 273
imp 1960 89
all 1961
imp 1962 89
+ 278 1957
= 127 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
imp 266 1971
imp 1955 1972
all 1973
all 1974
s 1234
* 1976 5
s 1977
= 737 1978
imp 1979 89
all 1980
imp 1981 89
* 1 1978
+ 1983 112
= 17 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1982 1989
imp 1990 89
imp 1991 89
imp 1975 1992
imp 1993 89
imp 1994 89
imp 247 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
= 1043 762
imp 2004 89
imp 2003 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
= 232 795
imp 2011 89
all 2012
imp 2013 89
imp 1950 89
* 795 1
= 2016 112
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2015 2021
imp 2014 2022
imp 2023 89
imp 2010 2024
imp 2025 89
imp 2026 89
imp 1951 2027
imp 2028 89
imp 2029 89
imp 1949 2030
imp 2031 89
imp 1948 1400
imp 1950 1400
imp 996 1972
all 2035
all 2036
imp 2037 1031
imp 2038 89
imp 2039 89
imp 247 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
= 64 762
imp 2049 89
imp 2048 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
= 2016 5
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2015 2060
imp 2014 2061
imp 2062 89
imp 2055 2063
imp 2064 89
imp 2065 89
imp 2034 2066
imp 2067 89
imp 2068 89
imp 2033 2069
imp 2070 89
= 584 5
imp 2071 2072
imp 2032 2073
all 2074
all 2075
+ 1234 1
= 2077 51
imp 2078 89
all 2079
imp 2080 89
imp 2081 1335
= 762 0
imp 2083 1335
v n15
* 5 2085
s 2086
+ 2087 1
= 2088 273
imp 2089 89
all 2090
imp 2091 89
+ 278 2086
= 127 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 266 2100
imp 1277 2101
all 2102
all 2103
imp 2104 1297
imp 2105 89
imp 2106 89
imp 247 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
= 1043 795
imp 2116 89
imp 2115 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
= 232 1234
imp 2123 89
all 2124
imp 2125 89
imp 2083 89
* 1234 1
= 2128 112
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2126 2134
imp 2135 89
imp 2122 2136
imp 2137 89
imp 2138 89
imp 2084 2139
imp 2140 89
imp 2141 89
imp 2082 2142
imp 2143 89
imp 2081 1400
imp 2083 1400
imp 996 2101
all 2147
all 2148
imp 2149 1031
imp 2150 89
imp 2151 89
imp 247 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
= 64 795
imp 2161 89
imp 2160 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
= 2128 5
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2127 2172
imp 2126 2173
imp 2174 89
imp 2167 2175
imp 2176 89
imp 2177 89
imp 2146 2178
imp 2179 89
imp 2180 89
imp 2145 2181
imp 2182 89
imp 2183 1595
imp 2144 2184
all 2185
all 2186
all 2187
+ 1496 1
= 2189 51
imp 2190 89
all 2191
imp 2192 89
imp 2193 1335
v n16
* 5 2195
s 2196
+ 2197 1
= 2198 273
imp 2199 89
all 2200
imp 2201 89
+ 278 2196
= 127 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2202 2208
imp 2209 89
imp 266 2210
imp 1277 2211
all 2212
all 2213
imp 2214 1297
imp 2215 89
imp 2216 89
imp 247 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 1528
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
= 232 1496
imp 2231 89
all 2232
imp 2233 89
* 1496 1
= 2235 112
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 1538 2240
imp 2234 2241
imp 2242 89
imp 2230 2243
imp 2244 89
imp 2245 89
imp 1495 2246
imp 2247 89
imp 2248 89
imp 2194 2249
imp 2250 89
imp 2193 1400
imp 996 2211
all 2253
all 2254
imp 2255 1031
imp 2256 89
imp 2257 89
imp 247 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 1573
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
= 2235 5
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 1538 2276
imp 2234 2277
imp 2278 89
imp 2271 2279
imp 2280 89
imp 2281 89
imp 1557 2282
imp 2283 89
imp 2284 89
imp 2252 2285
imp 2286 89
imp 2287 1595
imp 2251 2288
all 2289
all 2290
all 2291
all 2292
spec 1602 267 1624
spec 2293 127 2294
spec 2188 112 2295
spec 2076 5 2296
spec 1943 17 2297
spec 1810 1 2298
mp 1679 2299 1624
mp 1653 2300 1624
mp 1656 1624 2301
intro 2302
gen 2303
mp 1655 1624 2304
intro 2305
dne 2306
mp 37 1624 2307
intro 2308
gen 2309
mp 1623 1624 2310
intro 2311
dne 2312
intro 2313
intro 2314
gen 2315
gen 2316
gen 2317
gen 2318
intro 2319
imp 1492 89
= 25 127
imp 2322 89
all 2323
imp 2324 89
= 1329 5
imp 2326 89
all 2327
imp 2328 89
= 8 267
imp 2330 89
all 2331
imp 2332 89
= 127 1
imp 2333 2334
imp 2329 2335
spec 214 112 1624
spec 2336 5 2337
= 59 584
imp 2339 89
all 2340
imp 2341 89
imp 1526 2342
all 2343
imp 2344 1314
imp 1314 2344
imp 2346 89
imp 2345 2347
imp 1571 1572
all 2349
imp 1165 1708
all 2351
all 2352
imp 2353 1352
imp 2354 89
imp 2355 89
imp 247 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 1785
all 2365
= 59 591
imp 2367 89
all 2368
imp 2369 89
imp 1739 2370
all 2371
= 1329 112
imp 2373 89
all 2374
imp 2375 89
imp 2372 2376
imp 2376 2372
imp 2378 89
imp 2377 2379
imp 2380 89
imp 1796 2381
imp 2366 2382
imp 1751 2383
imp 1750 2384
imp 1916 1917
all 2386
= 59 762
imp 2388 89
all 2389
imp 2390 89
imp 1870 2391
all 2392
= 1488 17
imp 2394 89
all 2395
imp 2396 89
imp 2393 2397
imp 2397 2393
imp 2399 89
imp 2398 2400
imp 2401 89
imp 1928 2402
imp 2387 2403
imp 1883 2404
imp 1882 2405
all 2406
imp 2048 1265
all 2408
imp 2003 569
all 2410
= 1680 17
imp 2412 89
all 2413
imp 2414 89
imp 2411 2415
imp 2415 2411
imp 2417 89
imp 2416 2418
imp 2419 89
imp 2060 2420
imp 2409 2421
imp 1219 2422
imp 2014 2423
all 2424
all 2425
imp 2160 1265
all 2427
imp 2115 569
all 2429
imp 2430 1314
imp 1314 2430
imp 2432 89
imp 2431 2433
imp 2434 89
imp 2172 2435
imp 2428 2436
imp 1219 2437
imp 2126 2438
all 2439
all 2440
all 2441
spec 1327 267 1624
spec 2442 112 2443
spec 2426 127 2444
spec 2407 5 2445
spec 2385 1 2446
= 1680 5
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
= 7 591
imp 2453 89
all 2454
imp 2455 89
imp 2452 2456
spec 631 267 1624
spec 2457 51 2458
mp 2321 2459 1624
mp 1537 2447 2460
mp 1538 2461 1624
imp 1684 1218
imp 1686 1218
imp 2364 1786
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 1799
imp 2470 89
imp 2471 89
imp 2464 2472
imp 2473 89
imp 2474 89
imp 2463 2475
imp 2476 89
imp 2477 2366
imp 1939 2387
all 2479
imp 2048 1403
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 1219 2060
imp 2014 2486
imp 2487 89
imp 2485 2488
imp 2489 89
imp 2490 89
imp 1402 2491
imp 2492 89
imp 2493 89
imp 2033 2494
imp 2495 89
imp 2496 2409
all 2497
all 2498
spec 1434 267 1624
spec 2499 127 2500
spec 2480 5 2501
spec 2478 1 2502
mp 1594 2503 1624
mp 2350 2462 2504
imp 2477 1798
imp 1939 1930
all 2507
imp 2496 2487
all 2509
all 2510
spec 1439 267 1624
spec 2511 127 2512
spec 2508 5 2513
spec 2506 1 2514
mp 1594 2515 1624
mp 1537 2516 2460
mp 1538 2517 1624
mp 1583 2505 2518
mp 2345 1624 1624
intro 2520
intro 2521
mp 2348 2519 2522
intro 2523
dne 2524
imp 1739 1786
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 1799
imp 2531 89
imp 2532 89
imp 1687 2533
imp 2534 89
imp 2535 89
imp 1685 2536
imp 2537 89
imp 2538 2372
imp 1916 2391
all 2540
imp 1939 2541
all 2542
imp 2048 569
all 2544
imp 2496 2545
all 2546
all 2547
spec 1446 267 1624
spec 2548 127 2549
spec 2543 112 2550
spec 2539 17 2551
mp 1555 2552 1624
mp 2344 2525 2553
mp 1314 2338 2554
imp 1571 2342
all 2556
imp 2557 2325
imp 2325 2557
imp 2559 89
imp 2558 2560
imp 1526 1527
all 2562
imp 1739 1785
all 2564
imp 2364 2370
all 2566
= 113 267
imp 2568 89
all 2569
imp 2570 89
imp 2567 2571
imp 2571 2567
imp 2573 89
imp 2572 2574
imp 2575 89
imp 1796 2576
imp 2565 2577
imp 1751 2578
imp 1750 2579
imp 1277 1839
all 2581
all 2582
imp 2583 1297
imp 2584 89
imp 2585 89
imp 247 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 2391
all 2595
imp 2596 1314
imp 1314 2596
imp 2598 89
imp 2597 2599
imp 2600 89
imp 1928 2601
imp 2387 2602
imp 1883 2603
imp 1882 2604
all 2605
imp 1691 1972
all 2607
all 2608
imp 2609 1728
imp 2610 89
imp 2611 89
imp 247 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 569
all 2621
= 1329 17
imp 2623 89
all 2624
imp 2625 89
imp 2622 2626
imp 2626 2622
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2060 2631
imp 2409 2632
imp 1219 2633
imp 2014 2634
all 2635
all 2636
spec 2442 5 2443
spec 2637 127 2638
spec 2606 112 2639
spec 2580 17 2640
mp 1537 2641 2460
mp 1538 2642 1624
imp 2538 2565
spec 2480 112 2501
spec 2644 17 2645
mp 1555 2646 1624
mp 2563 2643 2647
imp 2538 1798
spec 2508 112 2513
spec 2649 17 2650
mp 1555 2651 1624
mp 1537 2652 2460
mp 1538 2653 1624
mp 1544 2648 2654
mp 2558 1624 1624
intro 2656
intro 2657
mp 2561 2655 2658
intro 2659
dne 2660
imp 2477 2567
spec 2543 5 2550
spec 2662 1 2663
mp 1594 2664 1624
mp 2557 2661 2665
mp 2325 2555 2666
mp 1595 1624 2667
intro 2668
= 1 17
imp 1571 1456
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 1466 1583
imp 1537 2676
imp 2677 89
imp 2675 2678
imp 2679 89
imp 2680 89
imp 1454 2681
imp 2682 89
imp 2683 89
imp 1556 2684
imp 2685 89
imp 1453 1218
imp 2364 1456
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 1466 1796
imp 1750 2693
imp 2694 89
imp 2692 2695
imp 2696 89
imp 2697 89
imp 2687 2698
imp 2699 89
imp 2700 89
imp 2463 2701
imp 2702 89
imp 2703 1218
imp 1916 1456
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 1466 1928
imp 1882 2710
imp 2711 89
imp 2709 2712
imp 2713 89
imp 2714 89
imp 1454 2715
imp 2716 89
imp 2717 89
imp 1901 2718
imp 2719 89
imp 2720 1400
all 2721
spec 1481 267 1624
spec 2722 5 2723
spec 2704 1 2724
imp 191 1218
= 1364 5
imp 2727 89
imp 2364 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
= 1752 17
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 192 2738
imp 1750 2739
imp 2740 89
imp 2733 2741
imp 2742 89
imp 2743 89
imp 2726 2744
imp 2745 89
imp 2746 89
imp 2463 2747
imp 2748 89
subst 2749 127 0 1624 1624
mp 2686 2725 2750
refl 5
law 2752
subst 2670 5 0 2751 2753
imp 1453 1335
= 1043 0
imp 2756 89
imp 1526 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 1466 1544
imp 1537 2763
imp 2764 89
imp 2762 2765
imp 2766 89
imp 2767 89
imp 2755 2768
imp 2769 89
imp 2770 89
imp 1493 2771
imp 2772 89
imp 1453 1494
imp 1739 1456
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 2695
imp 2780 89
imp 2781 89
imp 2774 2782
imp 2783 89
imp 2784 89
imp 1685 2785
imp 2786 89
imp 2787 1494
spec 2722 112 2723
spec 2788 17 2789
imp 191 1494
= 1871 5
imp 2792 89
imp 1739 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
= 1752 127
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 192 2803
imp 1750 2804
imp 2805 89
imp 2798 2806
imp 2807 89
imp 2808 89
imp 2791 2809
imp 2810 89
imp 2811 89
imp 1685 2812
imp 2813 89
subst 2814 127 0 1624 1624
mp 2773 2790 2815
subst 2334 0 5 2754 2816
mp 1595 1624 2817
intro 2818
mp 1538 2669 2819
intro 2820
dne 2821
mp 1595 1624 2822
intro 2823
imp 2477 2463
imp 1939 1901
all 2826
imp 2496 2033
all 2828
all 2829
spec 1486 267 1624
spec 2830 127 2831
spec 2827 5 2832
spec 2825 1 2833
mp 1594 2834 1624
mp 1492 2835 1624
subst 2670 5 0 2836 2753
imp 2538 1685
spec 2827 112 2832
spec 2838 17 2839
mp 1555 2840 1624
mp 1492 2841 1624
subst 2334 0 5 2837 2842
mp 1595 1624 2843
intro 2844
mp 2321 2824 2845
intro 2846
dne 2847
intro 2848
intro 2849
gen 2850
gen 2851
gen 2852
gen 2853
gen 2854
gen 2855
mp 1603 2320 2856
intro 2857
mp 1399 1624 1624
intro 2859
mp 1420 1624 1624
intro 2861
intro 2862
mp 1422 1624 2863
intro 2864
dne 2865
mp 1420 2860 2866
intro 2867
mp 1408 1624 1624
intro 2869
intro 2870
mp 1422 1624 2871
intro 2872
dne 2873
mp 1408 2868 2874
intro 2875
mp 1423 1624 1624
intro 2877
intro 2878
mp 1425 1624 2879
intro 2880
dne 2881
mp 1423 2876 2882
intro 2883
mp 1402 1624 1624
intro 2885
intro 2886
mp 1425 1624 2887
intro 2888
dne 2889
mp 1402 2884 2890
intro 2891
mp 1426 1624 1624
intro 2893
intro 2894
mp 1428 1624 2895
intro 2896
dne 2897
mp 1426 2892 2898
intro 2899
mp 1401 1624 1624
intro 2901
intro 2902
mp 1428 1624 2903
intro 2904
dne 2905
mp 1401 2900 2906
intro 2907
mp 1429 2908 1624
intro 2909
intro 2910
gen 2911
gen 2912
gen 2913
gen 2914
mp 1487 2858 2915
intro 2916
refl 0
law 2918
mp 1453 1624 2919
intro 2920
mp 1469 1624 1624
intro 2922
intro 2923
mp 1471 1624 2924
intro 2925
dne 2926
mp 1469 2921 2927
intro 2928
mp 1461 1624 1624
intro 2930
intro 2931
mp 1471 1624 2932
intro 2933
dne 2934
mp 1461 2929 2935
intro 2936
mp 1472 1624 1624
intro 2938
intro 2939
mp 1474 1624 2940
intro 2941
dne 2942
mp 1472 2937 2943
intro 2944
mp 1454 1624 1624
intro 2946
intro 2947
mp 1474 1624 2948
intro 2949
dne 2950
mp 1454 2945 2951
intro 2952
mp 1475 1624 1624
intro 2954
intro 2955
mp 1477 1624 2956
intro 2957
dne 2958
mp 1475 2953 2959
intro 2960
mp 1452 1624 1624
intro 2962
intro 2963
mp 1477 1624 2964
intro 2965
dne 2966
mp 1452 2961 2967
intro 2968
mp 1478 2969 1624
intro 2970
gen 2971
gen 2972
gen 2973
mp 1482 2917 2974
intro 2975
spec 567 5 1624
imp 1363 1365
imp 1555 2978
= 1364 584
imp 2980 89
imp 1739 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 1751 2738
imp 1750 2987
imp 2988 89
imp 2986 2989
imp 2990 89
imp 2991 89
imp 1687 2992
imp 2993 89
imp 2994 89
imp 1685 2995
imp 2996 89
imp 1526 1572
imp 2997 2998
all 2999
imp 1815 1218
imp 1817 1218
imp 1165 1839
all 3003
all 3004
imp 3005 1352
imp 3006 89
imp 3007 89
imp 247 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
= 1364 591
imp 3017 89
imp 3016 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
= 1884 17
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 1883 3028
imp 1882 3029
imp 3030 89
imp 3023 3031
imp 3032 89
imp 3033 89
imp 3002 3034
imp 3035 89
imp 3036 89
imp 3001 3037
imp 3038 89
imp 996 1708
all 3040
all 3041
imp 3042 1031
imp 3043 89
imp 3044 89
imp 247 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 1785
imp 3039 3054
all 3055
all 3056
imp 1948 1218
imp 1165 1972
all 3059
all 3060
imp 3061 1352
imp 3062 89
imp 3063 89
imp 247 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 1366
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
= 2016 17
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 1372 3082
imp 2014 3083
imp 3084 89
imp 3077 3085
imp 3086 89
imp 3087 89
imp 1336 3088
imp 3089 89
imp 3090 89
imp 3058 3091
imp 3092 89
imp 1916 1265
imp 3093 3094
all 3095
all 3096
all 3097
spec 1394 127 1624
spec 3098 112 3099
spec 3057 17 3100
spec 3000 5 3101
spec 2979 1 3102
mp 1388 3103 1624
mp 1209 3104 1624
mp 1265 2977 3105
intro 3106
intro 3107
gen 3108
intro 3109
gen 3110
gen 3111
gen 3112
gen 3113
mp 1447 2976 3114
intro 3115
mp 1412 1624 1624
mp 1219 3117 1624
intro 3118
mp 1420 3119 2866
intro 3120
mp 1408 3121 2874
intro 3122
mp 1423 3123 2882
intro 3124
mp 1402 3125 2890
intro 3126
mp 1426 3127 2898
intro 3128
mp 1401 3129 2906
intro 3130
mp 1429 3131 1624
intro 3132
intro 3133
intro 3134
gen 3135
gen 3136
gen 3137
gen 3138
mp 1440 3116 3139
intro 3140
intro 3105
gen 3142
intro 3143
gen 3144
gen 3145
gen 3146
gen 3147
mp 1435 3141 3148
intro 3149
* 5 17
= 3151 127
imp 1339 1184
imp 3153 89
imp 3154 89
imp 247 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
= 634 1283
imp 3164 89
all 3165
imp 3166 89
+ 1288 127
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
imp 3175 89
imp 1515 3176
imp 3177 89
imp 3178 89
imp 247 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 1526 104
imp 3187 3188
= 634 1714
imp 3190 89
all 3191
imp 3192 89
+ 1719 127
= 17 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
imp 3201 89
imp 1711 3202
imp 3203 89
imp 3204 89
imp 247 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 1739 104
imp 3213 3214
all 3215
imp 1905 1067
imp 3217 89
imp 3218 89
imp 247 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 1916 104
imp 3227 3228
all 3229
all 3230
spec 1083 267 1624
spec 3231 112 3232
spec 3216 1 3233
spec 3189 5 3234
mp 1363 3235 1624
mp 3163 3236 1624
subst 1527 1 5 3237 1624
intro 3238
mp 1365 1624 1624
intro 3240
intro 3241
mp 1367 1624 3242
intro 3243
dne 3244
mp 1365 3239 3245
intro 3246
mp 1363 1624 1624
intro 3248
intro 3249
mp 1367 1624 3250
intro 3251
dne 3252
mp 1363 3247 3253
intro 3254
mp 1368 3255 1624
mp 3152 1624 3256
intro 3257
gen 3258
mp 1370 1624 3259
intro 3260
dne 3261
intro 3262
mp 1379 1624 1624
intro 3264
intro 3265
mp 1381 1624 3266
intro 3267
dne 3268
mp 1379 3263 3269
intro 3270
mp 1371 1624 1624
intro 3272
intro 3273
mp 1381 1624 3274
intro 3275
dne 3276
mp 1371 3271 3277
intro 3278
mp 1382 1624 1624
intro 3280
intro 3281
mp 1384 1624 3282
intro 3283
dne 3284
mp 1382 3279 3285
intro 3286
mp 1336 1624 1624
intro 3288
intro 3289
mp 1384 1624 3290
intro 3291
dne 3292
mp 1336 3287 3293
intro 3294
mp 1385 1624 1624
intro 3296
intro 3297
mp 1387 1624 3298
intro 3299
dne 3300
mp 1385 3295 3301
intro 3302
mp 1334 1624 1624
intro 3304
intro 3305
mp 1387 1624 3306
intro 3307
dne 3308
mp 1334 3303 3309
intro 3310
mp 1388 3311 1624
intro 3312
intro 3313
gen 3314
gen 3315
gen 3316
gen 3317
gen 3318
mp 1395 3150 3319
intro 3320
imp 1264 89
all 3322
imp 755 1512
all 3324
all 3325
imp 3326 849
imp 3327 89
imp 3328 89
imp 247 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
spec 907 127 1624
spec 3340 5 3341
imp 1691 1512
all 3343
all 3344
imp 3345 1728
imp 3346 89
imp 3347 89
imp 247 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 755 1708
all 3359
all 3360
imp 3361 849
imp 3362 89
imp 3363 89
imp 247 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
spec 907 267 1624
spec 3375 127 3376
* 17 591
* 3378 1
= 3379 267
imp 3380 89
all 3381
imp 3382 89
* 17 112
= 3379 3384
imp 3385 89
all 3386
imp 3387 89
imp 1400 89
* 112 762
* 3390 1
= 3391 148
imp 3392 89
all 3393
imp 3394 89
imp 3395 1927
imp 1219 3396
* 146 1
* 127 5
= 3398 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 912
imp 1372 3404
all 3405
spec 1228 5 1624
spec 3406 584 3407
spec 3397 17 3408
= 267 1
subst 2670 5 0 1624 2753
spec 49 17 1624
subst 2756 0 5 3411 3412
= 1 3384
refl 3151
law 3415
subst 3414 3151 127 1624 3416
subst 3410 3151 0 3413 3417
mp 1494 1624 3418
intro 3419
mp 3389 3409 3420
= 3391 5
imp 3422 89
all 3423
imp 3424 89
subst 3425 127 3151 3417 1624
mp 3388 3421 3426
mp 1756 1624 3427
intro 3428
= 3379 5
imp 3430 89
all 3431
imp 3432 89
= 3391 17
imp 3434 89
all 3435
imp 3436 89
imp 912 3425
imp 3437 3438
* 127 795
* 3440 1
= 3441 17
imp 3442 89
all 3443
imp 3444 89
= 3441 5
imp 3446 89
all 3447
imp 3448 89
imp 912 3449
imp 3445 3450
all 3451
spec 920 922 1624
spec 3452 1 3453
spec 3439 127 3454
= 169 1712
imp 3456 89
all 3457
imp 3458 89
imp 3459 1512
all 3460
all 3461
s 3440
+ 3463 1
s 861
* 3465 5
s 3466
= 3464 3467
imp 3468 89
all 3469
imp 3470 89
* 1 3467
+ 3472 3440
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
imp 3480 89
imp 3462 3481
imp 3482 89
imp 3483 89
imp 247 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
= 634 584
imp 3493 89
all 3494
imp 3495 89
+ 635 1
= 3497 591
imp 3498 89
all 3499
imp 3500 89
= 169 1843
imp 3502 89
all 3503
imp 3504 89
imp 3505 1708
all 3506
all 3507
* 267 1234
s 3509
+ 3510 1
s 1281
* 3512 5
s 3513
= 3511 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 3509
= 17 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
imp 3527 89
imp 3508 3528
imp 3529 89
imp 3530 89
imp 247 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 1822 1708
all 3540
all 3541
imp 3542 1859
imp 3543 89
imp 3544 89
imp 247 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 3425
imp 3539 3554
imp 3501 3555
+ 861 1
= 3557 762
imp 3558 89
all 3559
imp 3560 89
= 169 1976
imp 3562 89
all 3563
imp 3564 89
imp 3565 1839
all 3566
all 3567
s 1712
* 3569 5
s 3570
= 634 3571
imp 3572 89
all 3573
imp 3574 89
* 1 3571
+ 3576 127
= 17 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
imp 3584 89
imp 3568 3585
imp 3586 89
imp 3587 89
imp 247 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 1955 1839
all 3597
all 3598
imp 3599 1992
imp 3600 89
imp 3601 89
imp 247 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 912
imp 3596 3611
imp 3561 3612
all 3613
+ 1281 1
= 3615 112
imp 3616 89
all 3617
imp 3618 89
s 1496
= 169 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 1972
all 3625
all 3626
s 1843
* 3628 5
s 3629
= 634 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 127
= 17 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
imp 3643 89
imp 3627 3644
imp 3645 89
imp 3646 89
imp 247 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 2048 912
imp 3655 3656
imp 3619 3657
all 3658
all 3659
imp 1165 2101
all 3661
all 3662
imp 3663 1184
imp 3664 89
imp 3665 89
imp 247 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 2160 912
imp 3674 3675
imp 132 3676
all 3677
all 3678
all 3679
spec 1216 584 1624
spec 3680 371 3681
spec 3660 267 3682
spec 3614 922 3683
spec 3556 1 3684
= 1488 127
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
spec 2457 112 2458
mp 3690 3691 1624
mp 3496 3685 3692
imp 1629 1184
imp 3694 89
imp 3695 89
imp 247 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
* 112 1234
s 3705
+ 3706 1
= 3707 3514
imp 3708 89
all 3709
imp 3710 89
+ 3519 3705
= 17 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
imp 3719 89
imp 3508 3720
imp 3721 89
imp 3722 89
imp 247 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 1784 3731
imp 755 1839
all 3733
all 3734
imp 3735 849
imp 3736 89
imp 3737 89
imp 247 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 865 1839
all 3747
all 3748
* 112 1496
s 3750
+ 3751 1
= 3752 874
imp 3753 89
all 3754
imp 3755 89
+ 879 3750
= 17 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3756 3762
imp 3763 89
imp 3764 89
imp 3749 3765
imp 3766 89
imp 3767 89
imp 247 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3746 3776
all 3777
spec 902 584 1624
spec 3778 112 3779
spec 3732 5 3780
mp 3704 3781 1624
mp 3492 3693 3782
mp 3356 3783 1624
mp 3433 3455 3784
imp 3553 2342
spec 3786 1 1624
mp 3356 3787 1624
mp 440 3785 3788
mp 3383 3429 3789
intro 3790
imp 1784 1527
spec 3792 5 1624
mp 3704 3793 1624
mp 3152 3791 3794
mp 89 1624 3795
intro 3796
gen 3797
mp 3358 3377 3798
intro 3799
dne 3800
mp 89 1624 3801
intro 3802
gen 3803
mp 3323 3342 3804
intro 3805
dne 3806
intro 3807
dne 3808
intro 3809
mp 1315 1624 3810
imp 1640 89
all 3812
spec 3375 17 3376
= 70 267
imp 3815 89
all 3816
imp 3817 89
= 1413 17
imp 3819 89
all 3820
imp 3821 89
imp 912 1417
imp 3822 3823
all 3824
spec 920 5 1624
spec 3825 1 3826
spec 918 127 3827
imp 3345 3202
imp 3829 89
imp 3830 89
imp 247 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
= 1680 267
imp 3840 89
all 3841
imp 3842 89
= 3497 1845
imp 3844 89
all 3845
imp 3846 89
+ 1850 267
= 17 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3847 3853
imp 3854 89
imp 3855 89
imp 3542 3856
imp 3857 89
imp 3858 89
imp 247 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 1784 916
imp 3867 3868
imp 3843 3869
= 1811 584
imp 3871 89
all 3872
imp 3873 89
= 634 1978
imp 3875 89
all 3876
imp 3877 89
+ 1983 127
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3878 3884
imp 3885 89
imp 3886 89
imp 3599 3887
imp 3888 89
imp 3889 89
imp 247 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 1691 1839
all 3899
all 3900
imp 3901 1728
imp 3902 89
imp 3903 89
imp 247 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 912
imp 3898 3913
imp 3874 3914
all 3915
= 1944 112
imp 3917 89
all 3918
imp 3919 89
= 169 1823
imp 3921 89
all 3922
imp 3923 89
imp 3924 1972
all 3925
all 3926
* 3620 5
s 3928
= 634 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 127
= 17 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
imp 3942 89
imp 3927 3943
imp 3944 89
imp 3945 89
imp 247 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 3656
imp 3920 3955
all 3956
all 3957
spec 3680 267 3681
spec 3958 112 3959
spec 3916 5 3960
spec 3870 1 3961
mp 3689 3962 1624
mp 3839 3963 1624
mp 1640 3964 1624
mp 912 3828 3965
spec 438 17 1624
spec 3792 1 1624
mp 1640 3968 1624
mp 1365 3967 3969
intro 3970
mp 440 3966 3971
mp 3818 1624 3972
intro 3973
gen 3974
mp 3813 3814 3975
intro 3976
dne 3977
intro 3978
gen 3979
intro 3980
mp 1316 3811 3981
intro 3982
intro 3983
intro 3984
intro 3985
intro 3986
gen 3987
gen 3988
gen 3989
gen 3990
gen 3991
mp 1328 3321 3992
intro 3993
spec 328 1 1624
= 127 193
imp 3996 89
all 3997
spec 198 112 1624
mp 1372 3999 1624
= 148 17
* 148 193
= 4002 220
* 146 193
* 112 193
= 4004 4005
= 146 112
imp 4006 4007
* 1123 193
= 4009 221
= 1123 5
imp 4010 4011
all 4012
spec 229 148 1624
spec 4013 17 4014
spec 4008 1 4015
= 3398 326
* 146 267
= 4018 1
* 127 112
* 4020 5
* 17 127
* 267 127
* 4023 17
= 4024 1
* 1 267
= 1268 4026
spec 66 127 1624
spec 4027 17 4028
subst 4025 146 4022 4029 1624
* 112 127
* 5 4031
= 1 4024
* 4031 5
* 127 267
* 4035 17
= 4036 1
* 5 127
* 112 4038
* 17 267
* 127 4040
= 4041 1
* 5 112
* 4043 127
* 4022 1
* 17 1413
= 4045 4046
* 148 1
* 112 59
= 4048 4049
all 4050
spec 86 5 1624
spec 4051 112 4052
spec 4047 127 4053
* 148 127
= 4018 4026
= 1413 1871
spec 66 112 1624
spec 4057 5 4058
refl 4055
law 4060
subst 4056 148 4043 4059 4061
= 1 4018
* 127 70
= 3398 4064
* 267 5
* 4066 1
* 267 59
= 4067 4068
all 4069
spec 86 112 1624
spec 4070 5 4071
spec 4065 127 4072
subst 4063 4055 4039 4073 4061
subst 4042 4055 4044 4062 4074
subst 4042 4044 4032 4054 4075
* 112 3399
* 267 17
* 127 4078
= 4079 1413
spec 4027 5 4028
refl 4077
law 4082
subst 4080 3399 4038 4081 4083
* 4035 1
* 127 1268
= 4085 4086
spec 4070 127 4071
spec 4087 5 4088
subst 4037 4077 4039 4084 4089
subst 4037 4039 4032 4076 4090
= 4024 1364
spec 4027 112 4028
refl 4021
law 4094
subst 4092 4020 4031 4093 4095
subst 4025 4034 4032 4091 4096
subst 4033 4021 4032 4097 4095
subst 4019 4044 4032 4054 4062
subst 4019 4032 4021 4098 4099
subst 4019 4021 4022 4030 4100
subst 4017 127 193 1624 4101
mp 4003 4016 4102
mp 4001 1624 4103
intro 4104
gen 4105
mp 3998 4000 4106
intro 4107
dne 4108
mp 909 3995 4109
intro 4110
mp 330 1624 4111
intro 4112
gen 4113
mp 1223 1624 4114
intro 4115
dne 4116
intro 4117
intro 4118
gen 4119
gen 4120
gen 4121
mp 1229 3994 4122
intro 4123
spec 3375 1 3376
= 1413 112
imp 4126 89
all 4127
imp 4128 89
= 3497 1283
imp 4130 89
all 4131
imp 4132 89
+ 1288 267
= 17 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
imp 4141 89
imp 1515 4142
imp 4143 89
imp 4144 89
imp 247 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
* 584 112
s 4154
+ 4155 1
= 4156 1283
imp 4157 89
all 4158
imp 4159 89
+ 1288 4154
= 17 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4160 4166
imp 4167 89
imp 4168 89
imp 1515 4169
imp 4170 89
imp 4171 89
imp 247 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
* 591 127
s 4181
+ 4182 1
= 4183 1714
imp 4184 89
all 4185
imp 4186 89
+ 1719 4181
= 17 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 4187 4193
imp 4194 89
imp 4195 89
imp 1711 4196
imp 4197 89
imp 4198 89
imp 247 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
= 3399 1
imp 1739 4208
imp 4207 4209
= 634 1845
imp 4211 89
all 4212
imp 4213 89
+ 1850 127
= 17 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
imp 4222 89
imp 1842 4223
imp 4224 89
imp 4225 89
imp 247 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 1870 104
imp 4234 4235
all 4236
imp 2037 1067
imp 4238 89
imp 4239 89
imp 247 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 2048 104
imp 4248 4249
all 4250
all 4251
spec 1083 584 1624
spec 4252 127 4253
spec 4237 326 4254
spec 4210 17 4255
imp 583 1708
all 4257
all 4258
* 371 5
s 4260
= 4183 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 4181
= 17 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
imp 4274 89
imp 4259 4275
imp 4276 89
imp 4277 89
imp 247 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
+ 1496 591
= 169 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 1708
all 4292
all 4293
* 591 112
s 4295
+ 4296 1
+ 795 267
s 4298
* 4299 5
s 4300
= 4297 4301
imp 4302 89
all 4303
imp 4304 89
* 1 4301
+ 4306 4295
= 17 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4305 4312
imp 4313 89
imp 4314 89
imp 4294 4315
imp 4316 89
imp 4317 89
imp 247 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 3053 4326
+ 1692 584
= 169 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 1839
all 4333
all 4334
* 762 112
s 4336
+ 4337 1
+ 1234 127
s 4339
* 4340 5
s 4341
= 4338 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 4336
= 17 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4355 89
imp 4335 4356
imp 4357 89
imp 4358 89
imp 247 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 3746 4367
all 4368
= 3557 1714
imp 4370 89
all 4371
imp 4372 89
+ 1719 584
= 17 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4373 4379
imp 4380 89
imp 4381 89
imp 3345 4382
imp 4383 89
imp 4384 89
imp 247 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 755 1972
all 4394
all 4395
imp 4396 849
imp 4397 89
imp 4398 89
imp 247 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
+ 1823 584
= 169 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 1972
all 4413
all 4414
+ 1496 127
s 4416
* 4417 5
s 4418
= 1125 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 1123
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
imp 4432 89
imp 4415 4433
imp 4434 89
imp 4435 89
imp 247 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4407 4444
all 4445
all 4446
imp 3553 4447
imp 755 2101
all 4449
all 4450
imp 4451 849
imp 4452 89
imp 4453 89
imp 247 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 1119 2101
all 4463
all 4464
imp 4465 1143
imp 4466 89
imp 4467 89
imp 247 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4462 4476
all 4477
all 4478
imp 3746 4479
all 4480
spec 1160 584 1624
spec 4481 267 4482
spec 4448 112 4483
mp 4393 4484 1624
spec 4369 5 4485
spec 4327 1 4486
mp 3337 4487 1624
subst 4286 547 127 1624 4488
mp 4180 4256 4489
mp 4153 4490 1624
= 326 326
= 1413 3399
imp 4493 89
spec 4494 1 1624
refl 326
law 4496
mp 4492 4495 4497
intro 4498
subst 1272 326 17 4491 4499
mp 4129 1624 4500
intro 4501
gen 4502
mp 3339 4125 4503
intro 4504
dne 4505
mp 330 1624 4506
intro 4507
gen 4508
mp 131 1624 4509
intro 4510
dne 4511
intro 4512
intro 4513
intro 4514
gen 4515
gen 4516
gen 4517
gen 4518
gen 4519
mp 1217 4124 4520
intro 4521
imp 865 1100
all 4523
all 4524
imp 4525 981
imp 4526 89
imp 4527 89
imp 247 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
+ 762 861
= 169 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 1100
all 4542
all 4543
+ 584 633
s 4545
* 4546 5
s 4547
= 1125 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 1123
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 4561 89
imp 4544 4562
imp 4563 89
imp 4564 89
imp 247 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4536 4573
all 4574
imp 1156 4575
all 4576
imp 251 1012
all 4578
all 4579
imp 4580 953
imp 4581 89
imp 4582 89
imp 247 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
+ 591 0
= 169 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 1012
all 4597
all 4598
s 4020
+ 4600 1
+ 267 0
s 4602
* 4603 5
s 4604
= 4601 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 4020
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
imp 4618 89
imp 4599 4619
imp 4620 89
imp 4621 89
imp 247 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4591 4630
all 4631
ind 1156
+ 762 0
= 169 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 1100
all 4639
all 4640
+ 584 0
s 4642
* 4643 5
s 4644
= 737 4645
imp 4646 89
all 4647
imp 4648 89
* 1 4645
+ 4650 112
= 17 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4649 4656
imp 4657 89
imp 4658 89
imp 4641 4659
imp 4660 89
imp 4661 89
imp 247 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
= 1 69
= 70 17
= 1 5
imp 251 1100
all 4674
all 4675
imp 4676 953
imp 4677 89
imp 4678 89
imp 247 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 965
spec 967 112 1624
spec 4688 1 4689
mp 4591 4690 1624
refl 1
law 4692
subst 4673 1 51 4691 4693
spec 53 5 1624
subst 4672 51 1 4694 4695
refl 59
law 4697
subst 4671 59 5 4696 4698
imp 583 1100
all 4700
all 4701
= 3497 4261
imp 4703 89
all 4704
imp 4705 89
+ 4266 267
= 17 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
imp 4714 89
imp 4702 4715
imp 4716 89
imp 4717 89
imp 247 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
+ 17 0
+ 112 0
= 1 4728
add0 17
law 4730
refl 4727
law 4732
subst 4729 4727 17 4731 4733
subst 4726 17 4727 4734 1624
subst 4670 5 59 4699 4735
intro 4736
gen 4737
mp 4632 4633 4738
= 5 4026
imp 4740 89
imp 1264 4741
imp 4742 89
imp 4743 89
all 4744
= 169 1281
imp 4746 89
all 4747
imp 4748 89
imp 4749 1250
all 4750
all 4751
s 635
* 4753 5
s 4754
= 737 4755
imp 4756 89
all 4757
imp 4758 89
* 1 4755
+ 4760 112
= 17 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
imp 4768 89
imp 4752 4769
imp 4770 89
imp 4771 89
imp 247 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
* 1 584
= 5 4781
imp 4782 89
imp 1640 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4780 4788
imp 865 1512
all 4790
all 4791
imp 4792 981
imp 4793 89
imp 4794 89
imp 247 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
* 1 591
= 5 4804
imp 4805 89
imp 3053 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4803 4811
all 4812
spec 1053 127 1624
spec 4813 5 4814
spec 4789 1 4815
mp 4536 4816 1624
+ 795 1281
= 169 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 1250
all 4823
all 4824
* 584 127
s 4826
+ 4827 1
+ 591 635
s 4829
* 4830 5
s 4831
= 4828 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 4826
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4845 89
imp 4825 4846
imp 4847 89
imp 4848 89
imp 247 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
+ 1234 1712
= 169 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 1512
all 4863
all 4864
s 4537
* 4866 5
s 4867
= 737 4868
imp 4869 89
all 4870
imp 4871 89
* 1 4868
+ 4873 112
= 17 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4872 4879
imp 4880 89
imp 4881 89
imp 4865 4882
imp 4883 89
imp 4884 89
imp 247 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
* 326 267
* 3399 584
= 4895 1
* 112 4026
* 127 922
= 4898 1413
subst 2670 5 4026 1624 2753
refl 4897
law 4901
subst 4899 4026 5 4900 4902
* 1 869
= 1 4898
= 4898 1
* 1043 267
* 4038 1
* 5 1413
= 4908 4909
spec 86 1 1624
spec 85 112 4911
spec 4910 267 4912
= 4895 4781
spec 4057 1 4058
refl 4894
law 4916
subst 4914 326 1043 4915 4917
= 1 4895
* 3399 1
* 127 59
= 4920 4921
spec 4070 1 4071
spec 4922 267 4923
subst 4919 4894 4897 4924 4917
subst 4906 4894 4907 4918 4925
subst 4906 4907 4904 4913 4926
subst 4905 4897 4904 4927 4902
subst 4896 4907 4904 4913 4918
subst 4896 4904 4897 4928 4929
subst 4896 4897 148 4903 4930
imp 583 1512
all 4932
all 4933
* 4181 795
s 4935
+ 4936 1
= 4937 4261
imp 4938 89
all 4939
imp 4940 89
+ 4266 4935
= 17 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4941 4947
imp 4948 89
imp 4949 89
imp 4934 4950
imp 4951 89
imp 4952 89
imp 247 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
s 133
+ 127 168
+ 267 112
s 4964
= 4965 1
+ 17 127
+ 51 4967
+ 267 371
= 1 4969
= 4969 1
+ 51 17
+ 127 4972
+ 51 112
+ 267 4974
= 4975 1
+ 51 133
+ 51 4964
= 4978 304
+ 1 267
= 1329 4980
spec 15 127 1624
spec 4981 17 4982
refl 4977
law 4984
subst 4979 133 4967 4983 4985
+ 267 304
+ 51 1329
= 4987 4988
+ 584 8
+ 5 1488
= 4990 4991
all 4992
spec 34 127 1624
spec 4993 51 4994
spec 4989 17 4995
subst 4976 4977 4968 4986 4996
= 4969 1329
= 371 1
+ 17 51
+ 1 112
= 113 5001
spec 15 17 1624
spec 5002 51 5003
+ 112 51
= 1 5005
= 5005 1
s 4727
s 4728
= 5009 193
refl 5008
law 5011
subst 5010 4727 17 4731 5012
addS 17 0
law 5014
subst 5007 5008 168 5013 5015
refl 5000
law 5017
subst 5006 5000 168 5016 5018
subst 4999 5000 4972 5004 5019
refl 4963
law 5021
subst 4998 168 4972 5020 5022
subst 4971 4973 4968 4997 5023
subst 4970 4963 4968 5024 5022
+ 4967 51
+ 112 267
+ 5027 51
= 5028 1
+ 51 127
+ 17 5030
+ 112 304
+ 51 113
= 5032 5033
+ 127 8
+ 5 128
= 5035 5036
all 5037
spec 34 17 1624
spec 5038 51 5039
spec 5034 127 5040
+ 127 51
+ 17 5042
+ 267 51
+ 112 5044
= 5045 113
spec 4981 51 4982
refl 5043
law 5048
subst 5046 5042 5030 5047 5049
+ 5027 1
+ 112 1329
= 5051 5052
+ 127 5
+ 5054 1
= 5055 5035
all 5056
spec 23 17 1624
spec 5057 127 5058
spec 5053 51 5059
subst 5029 5043 5031 5050 5060
subst 5029 5031 4968 5041 5061
s 4967
= 1 5028
+ 4967 0
s 5065
+ 5027 0
s 5067
= 5068 193
add0 4967
law 5070
refl 5066
law 5072
subst 5069 5065 4967 5071 5073
addS 4967 0
law 5075
subst 5029 5066 5063 5074 5076
refl 5026
law 5078
subst 5064 5026 5063 5077 5079
= 4965 193
refl 4962
law 5082
subst 5081 133 4967 4983 5083
subst 4966 5063 5026 5080 5084
subst 4966 5026 4968 5062 5085
subst 4966 4968 4963 5025 5086
+ 795 591
= 169 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 1250
all 5093
all 5094
+ 591 267
s 5096
* 5097 5
s 5098
= 4156 5099
imp 5100 89
all 5101
imp 5102 89
* 1 5099
+ 5104 4154
= 17 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5103 5110
imp 5111 89
imp 5112 89
imp 5095 5113
imp 5114 89
imp 5115 89
imp 247 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
+ 1234 762
= 169 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 1512
all 5130
all 5131
s 1115
* 5133 5
s 5134
= 737 5135
imp 5136 89
all 5137
imp 5138 89
* 1 5135
+ 5140 112
= 17 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5139 5146
imp 5147 89
imp 5148 89
imp 5132 5149
imp 5150 89
imp 5151 89
imp 247 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
s 5125
= 169 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 1512
all 5166
all 5167
* 112 795
s 5169
+ 5170 1
s 5133
* 5172 5
s 5173
= 5171 5174
imp 5175 89
all 5176
imp 5177 89
* 1 5174
+ 5179 5169
= 17 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5178 5185
imp 5186 89
imp 5187 89
imp 5168 5188
imp 5189 89
imp 5190 89
imp 247 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5160 5199
imp 865 1708
all 5201
all 5202
= 3707 874
imp 5204 89
all 5205
imp 5206 89
+ 879 3705
= 17 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5207 5213
imp 5214 89
imp 5215 89
imp 5203 5216
imp 5217 89
imp 5218 89
imp 247 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 3372 5227
all 5228
spec 902 267 1624
spec 5229 133 5230
spec 5200 326 5231
= 4297 5135
imp 5233 89
all 5234
imp 5235 89
+ 5140 4295
= 17 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
imp 5244 89
imp 5132 5245
imp 5246 89
imp 5247 89
imp 247 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 1640 5256
spec 5257 1 1624
mp 1264 5258 1624
mp 5124 5232 5259
subst 4961 4962 4963 5087 5260
subst 4893 4894 148 4931 5261
intro 5262
mp 4740 1624 1624
intro 5264
intro 5265
mp 4742 1624 5266
intro 5267
dne 5268
mp 4740 5263 5269
intro 5270
mp 1264 1624 1624
intro 5272
intro 5273
mp 4742 1624 5274
intro 5275
dne 5276
mp 1264 5271 5277
intro 5278
mp 4743 5279 1624
mp 4857 1624 5280
intro 5281
gen 5282
mp 4745 4817 5283
intro 5284
dne 5285
intro 5286
gen 5287
intro 5288
gen 5289
mp 4577 4739 5290
intro 5291
gen 5292
gen 5293
gen 5294
mp 1161 4522 5295
intro 5296
imp 4749 1012
all 5298
all 5299
= 634 4755
imp 5301 89
all 5302
imp 5303 89
+ 4760 127
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
imp 5312 89
imp 5300 5313
imp 5314 89
imp 5315 89
imp 247 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5300 4769
imp 5325 89
imp 5326 89
imp 247 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 104
imp 5324 5336
all 5337
all 5338
imp 1082 5339
all 5340
imp 251 845
all 5342
all 5343
= 634 234
imp 5345 89
all 5346
imp 5347 89
+ 239 127
= 17 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5348 5354
imp 5355 89
imp 5356 89
imp 5344 5357
imp 5358 89
imp 5359 89
imp 247 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5344 953
imp 5369 89
imp 5370 89
imp 247 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 104
imp 5368 5380
all 5381
all 5382
ind 1082
= 17 1
imp 4591 965
spec 967 17 1624
spec 5386 1 5387
mp 5379 5388 1624
subst 4673 1 51 5389 4693
spec 5386 5 5387
mp 5368 5391 1624
subst 5385 51 1 5390 5392
intro 5393
intro 5394
gen 5395
gen 5396
mp 5383 5384 5397
imp 1168 1352
imp 5399 89
imp 5400 89
imp 247 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
= 17 1871
imp 5410 89
imp 5409 5411
imp 5412 89
imp 5413 89
all 5414
imp 3459 1100
all 5416
all 5417
= 737 3467
imp 5419 89
all 5420
imp 5421 89
+ 3472 112
= 17 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5422 5428
imp 5429 89
imp 5430 89
imp 5418 5431
imp 5432 89
imp 5433 89
imp 247 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 1308 4741
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5442 5447
imp 865 1250
all 5449
all 5450
imp 5451 981
imp 5452 89
imp 5453 89
imp 247 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 1571 4783
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5462 5467
all 5468
spec 1053 112 1624
spec 5469 17 5470
spec 5448 5 5471
mp 5324 5472 1624
= 17 4026
imp 5474 89
imp 1308 5475
imp 5476 89
imp 5477 89
all 5478
= 634 3467
imp 5480 89
all 5481
imp 5482 89
+ 3472 127
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5483 5489
imp 5490 89
imp 5491 89
imp 5418 5492
imp 5493 89
imp 5494 89
imp 247 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 3505 1250
all 5504
all 5505
= 737 3514
imp 5507 89
all 5508
imp 5509 89
+ 3519 112
= 17 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 5510 5516
imp 5517 89
imp 5518 89
imp 5506 5519
imp 5520 89
imp 5521 89
imp 247 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 3356 4783
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5530 5535
spec 4813 112 4814
spec 5536 5 5537
mp 5503 5538 1624
* 17 584
= 5540 1
= 1 112
mp 5474 1624 1624
intro 5543
intro 5544
mp 5476 1624 5545
intro 5546
dne 5547
refl 17
law 5549
subst 5542 17 4026 5548 5550
= 5540 4781
imp 1280 3176
imp 5553 89
imp 5554 89
imp 247 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
= 3497 1714
imp 5564 89
all 5565
imp 5566 89
+ 1719 267
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5575 89
imp 3345 5576
imp 5577 89
imp 5578 89
imp 247 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 3356 5385
imp 5587 5588
imp 3542 4223
imp 5590 89
imp 5591 89
imp 247 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 3553 104
imp 5600 5601
all 5602
spec 5603 5 1624
spec 5589 1 5604
= 112 268
imp 5606 89
imp 5563 5607
mp 5563 1624 1624
intro 5609
intro 5610
mp 5608 1624 5611
intro 5612
dne 5613
mp 5563 5605 5614
mp 1308 1624 1624
intro 5616
intro 5617
mp 5476 1624 5618
intro 5619
dne 5620
mp 1308 5615 5621
refl 268
law 5623
subst 5552 5 1 5622 5624
subst 5541 4026 17 5551 5625
mp 5606 1624 1624
intro 5627
intro 5628
mp 5608 1624 5629
intro 5630
dne 5631
subst 2334 268 17 5626 5632
mp 1656 1624 5633
intro 5634
gen 5635
mp 5479 5539 5636
intro 5637
dne 5638
mp 37 1624 5639
intro 5640
gen 5641
mp 5415 5473 5642
intro 5643
dne 5644
intro 5645
intro 5646
gen 5647
gen 5648
intro 5649
gen 5650
mp 5341 5398 5651
gen 5652
mp 1084 5297 5653
intro 5654
imp 5415 89
= 112 4026
imp 5657 89
imp 1308 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
* 635 17
s 5664
= 7 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 5
= 112 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5678 89
all 5679
= 267 259
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 257 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
all 5690
spec 408 5 1624
spec 5691 1 5692
spec 406 112 5693
= 127 4781
imp 5695 89
imp 3356 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
spec 5699 1 1624
= 127 240
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 238 5707
imp 5708 89
= 584 259
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 257 5714
imp 5715 89
= 584 1092
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 1091 5721
imp 5722 89
imp 5716 5723
imp 1165 5724
all 5725
all 5726
= 169 1170
imp 5728 89
all 5729
imp 5730 89
+ 1175 17
= 127 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5731 5737
imp 5738 89
imp 5739 89
imp 5727 5740
imp 5741 89
imp 5742 89
imp 5709 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
spec 1306 17 1624
* 51 17
s 5750
= 232 5751
imp 5752 89
all 5753
imp 5754 89
* 1 5751
+ 5756 51
= 112 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5755 5762
imp 5763 89
* 271 127
s 5765
= 999 5766
imp 5767 89
all 5768
imp 5769 89
* 1 5766
+ 5771 997
= 267 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5770 5777
imp 5778 89
imp 819 5779
imp 996 5780
all 5781
all 5782
imp 5783 5679
imp 5784 89
imp 5785 89
imp 5764 5786
imp 5787 89
spec 5746 5 1624
mp 5764 1624 1624
= 737 1712
imp 5791 89
all 5792
imp 5793 89
= 7 456
imp 5795 89
all 5796
imp 5797 89
* 1 456
+ 5799 5
= 584 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
s 371
* 5808 267
s 5809
= 1087 5810
imp 5811 89
all 5812
imp 5813 89
* 1 5810
+ 5815 1085
= 584 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
imp 5807 5823
imp 5794 5824
* 271 584
s 5826
= 1237 5827
imp 5828 89
all 5829
imp 5830 89
* 1 5827
+ 5832 1235
= 591 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
imp 600 5840
imp 3505 5841
all 5842
spec 5843 5 1624
spec 5825 1 5844
= 1680 1281
imp 5846 89
all 5847
imp 5848 89
= 737 762
imp 5850 89
all 5851
imp 5852 89
= 1811 5
imp 5854 89
all 5855
imp 5856 89
= 737 5
imp 5858 89
all 5859
imp 5860 89
imp 5857 5861
imp 5853 5862
= 634 17
imp 5864 89
all 5865
imp 5866 89
= 634 5
imp 5868 89
all 5869
imp 5870 89
imp 108 5871
imp 5867 5872
all 5873
spec 125 6 1624
spec 5874 584 5875
spec 5863 861 5876
mp 996 5877 1624
spec 102 584 1624
mp 5849 5878 5879
mp 4749 5845 5880
mp 819 5881 1624
intro 5882
intro 5883
gen 5884
gen 5885
mp 5783 1624 5886
mp 5678 5887 1624
intro 5888
mp 5785 5790 5889
intro 5890
mp 5788 5789 5891
intro 5892
mp 5748 5749 5893
intro 5894
mp 1308 1624 5895
* 4753 17
s 5897
= 924 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 922
= 112 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
= 634 5898
imp 5912 89
all 5913
imp 5914 89
+ 5903 127
= 112 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
* 3465 112
s 5924
= 3497 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 267
= 127 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
= 7 5925
imp 5939 89
all 5940
imp 5941 89
+ 5930 5
= 127 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
imp 5950 2334
imp 5938 5951
* 3512 127
s 5953
= 169 5954
imp 5955 89
all 5956
imp 5957 89
* 1 5954
+ 5959 17
= 267 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5958 5965
imp 5966 89
= 7 5954
imp 5968 89
all 5969
imp 5970 89
+ 5959 5
= 267 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5971 5977
imp 5978 89
imp 5979 104
imp 5967 5980
all 5981
= 169 456
imp 5983 89
all 5984
imp 5985 89
+ 5799 17
= 584 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5986 5992
imp 5993 89
imp 5807 104
imp 5994 5995
all 5996
all 5997
= 591 534
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 532 6003
imp 6004 89
= 591 689
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 688 6010
imp 6011 89
imp 6012 104
imp 6005 6013
all 6014
all 6015
all 6016
spec 702 17 1624
spec 6017 5 6018
spec 5998 633 6019
spec 5982 112 6020
spec 5952 4026 6021
mp 5923 6022 1624
= 3497 635
imp 6024 89
all 6025
imp 6026 89
= 3557 861
imp 6028 89
all 6029
imp 6030 89
* 861 112
s 6032
= 7 6033
imp 6034 89
all 6035
imp 6036 89
* 1 6033
+ 6038 5
= 127 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6037 6044
imp 6045 89
= 832 5925
imp 6047 89
all 6048
imp 6049 89
+ 5930 830
= 127 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6046 6058
imp 6031 6059
imp 4749 5780
all 6061
spec 6062 127 1624
spec 6060 1 6063
spec 92 633 1624
mp 6027 6064 6065
mp 5678 6066 1624
mp 5911 6023 6067
mp 5657 5896 6068
intro 6069
mp 5660 5702 6070
intro 6071
mp 5701 1624 6072
intro 6073
gen 6074
mp 5680 5694 6075
intro 6076
dne 6077
intro 6078
mp 980 1624 1624
intro 6080
intro 6081
mp 982 1624 6082
intro 6083
dne 6084
mp 980 6079 6085
intro 6086
mp 868 1624 1624
intro 6088
intro 6089
mp 982 1624 6090
intro 6091
dne 6092
mp 868 6087 6093
intro 6094
mp 983 1624 1624
intro 6096
intro 6097
mp 985 1624 6098
intro 6099
dne 6100
mp 983 6095 6101
intro 6102
mp 247 1624 1624
intro 6104
intro 6105
mp 985 1624 6106
intro 6107
dne 6108
mp 247 6103 6109
intro 6110
mp 986 6111 1624
mp 5663 1624 6112
intro 6113
gen 6114
mp 988 1624 6115
intro 6116
dne 6117
mp 5656 1624 6118
intro 6119
gen 6120
mp 991 1624 6121
intro 6122
dne 6123
intro 6124
gen 6125
gen 6126
gen 6127
mp 1054 5655 6128
intro 6129
= 5 51
= 17 51
= 634 5751
imp 6133 89
all 6134
imp 6135 89
+ 5756 127
= 112 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6136 6142
imp 6143 89
= 7 5751
imp 6145 89
all 6146
imp 6147 89
+ 5756 5
= 112 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6148 6154
imp 6155 89
= 112 1
imp 6156 6157
imp 6144 6158
* 51 112
s 6160
= 169 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 17
= 127 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
= 7 6161
imp 6175 89
all 6176
imp 6177 89
+ 6166 5
= 127 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6178 6184
imp 6185 89
imp 6186 104
imp 6174 6187
all 6188
= 584 534
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 532 6194
imp 6195 89
= 584 689
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 688 6201
imp 6202 89
imp 6203 104
imp 6196 6204
all 6205
all 6206
all 6207
spec 702 5 1624
spec 6208 1 6209
spec 700 0 6210
spec 6189 17 6211
spec 6159 51 6212
mp 952 6213 1624
mp 247 6214 1624
intro 6215
mp 952 1624 1624
intro 6217
intro 6218
mp 954 1624 6219
intro 6220
dne 6221
mp 952 6216 6222
intro 6223
mp 940 1624 1624
intro 6225
intro 6226
mp 954 1624 6227
intro 6228
dne 6229
mp 940 6224 6230
intro 6231
mp 955 1624 1624
intro 6233
intro 6234
mp 957 1624 6235
intro 6236
dne 6237
mp 955 6232 6238
intro 6239
mp 957 1624 6106
intro 6241
dne 6242
mp 247 6240 6243
intro 6244
mp 958 6245 1624
mp 6132 1624 6246
intro 6247
gen 6248
mp 960 1624 6249
intro 6250
dne 6251
mp 6131 1624 6252
intro 6253
gen 6254
mp 963 1624 6255
intro 6256
dne 6257
intro 6258
gen 6259
gen 6260
mp 968 6130 6261
intro 6262
= 1268 112
imp 6264 89
all 6265
imp 6266 89
= 4921 17
spec 6265 59 1624
* 267 69
= 6270 1
* 4078 5
= 6272 1
= 6272 64
refl 4920
law 6275
subst 6274 3399 112 1624 6276
subst 6273 326 17 1624 6277
= 1 6272
* 4078 1
* 267 70
= 6280 6281
* 584 5
* 6283 1
* 584 59
= 6284 6285
all 6286
spec 86 127 1624
spec 6287 5 6288
spec 6282 1 6289
subst 6279 4920 4921 6290 6276
subst 6271 4920 17 6278 6291
mp 6268 6269 6292
intro 6293
mp 6267 1624 6294
intro 6295
gen 6296
mp 329 1624 6297
intro 6298
dne 6299
mp 3822 1624 6300
intro 6301
gen 6302
mp 329 1624 6303
intro 6304
dne 6305
intro 6306
intro 6307
gen 6308
gen 6309
gen 6310
mp 921 6263 6311
intro 6312
imp 992 89
all 6314
imp 6315 89
imp 906 6316
all 6317
imp 964 89
all 6319
imp 6320 89
ind 906
spec 6319 51 1624
spec 302 1 1624
mp 302 6323 6324
intro 6325
mp 6321 6322 6326
imp 5335 89
all 6328
imp 6329 89
spec 6328 1364 1624
* 112 584
s 6332
+ 6333 1
= 6334 4755
imp 6335 89
all 6336
imp 6337 89
+ 4760 6332
= 17 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6338 6344
imp 6345 89
imp 6346 89
imp 5300 6347
imp 6348 89
imp 6349 89
imp 247 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 1042 6358
* 112 591
s 6360
+ 6361 1
= 6362 874
imp 6363 89
all 6364
imp 6365 89
+ 879 6360
= 17 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6374 89
imp 4525 6375
imp 6376 89
imp 6377 89
imp 247 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 1114 6386
all 6387
spec 902 17 1624
spec 6388 5 6389
spec 6359 1 6390
mp 860 6391 1624
mp 899 6331 6392
intro 6393
mp 6330 1624 6394
intro 6395
gen 6396
mp 905 1624 6397
intro 6398
dne 6399
intro 6400
gen 6401
mp 6318 6327 6402
gen 6403
mp 908 6313 6404
intro 6405
* 127 584
s 6407
+ 6408 1
= 6409 4755
imp 6410 89
all 6411
imp 6412 89
+ 4760 6407
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 89
imp 5300 6422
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
* 267 591
s 6434
+ 6435 1
= 6436 3467
imp 6437 89
all 6438
imp 6439 89
+ 3472 6434
= 17 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
imp 6448 89
imp 5418 6449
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
= 7 453
imp 6461 89
all 6462
imp 6463 89
* 1 453
+ 6465 5
= 584 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6464 6471
imp 6472 89
imp 6473 266
imp 3459 6474
all 6475
all 6476
imp 6477 89
imp 6448 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 600 266
imp 3505 6486
all 6487
all 6488
imp 6489 89
imp 5518 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
= 795 764
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 761 6503
imp 6504 89
imp 6505 266
imp 755 6506
all 6507
all 6508
imp 6509 89
imp 751 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
all 6518
all 6519
spec 787 5 1624
spec 6520 1 6521
spec 785 371 6522
spec 6498 4022 6523
* 584 762
s 6525
+ 6526 1
= 6527 3514
imp 6528 89
all 6529
imp 6530 89
+ 3519 6525
= 17 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6531 6537
imp 6538 89
imp 6539 89
imp 5506 6540
imp 6541 89
imp 6542 89
imp 247 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 3565 1512
all 6552
all 6553
* 591 795
s 6555
+ 6556 1
= 6557 3571
imp 6558 89
all 6559
imp 6560 89
+ 3576 6555
= 17 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6561 6567
imp 6568 89
imp 6569 89
imp 6554 6570
imp 6571 89
imp 6572 89
imp 247 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
= 112 240
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 238 6586
imp 6587 89
= 267 1242
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 1241 6593
imp 6594 89
imp 5687 6595
imp 3505 6596
all 6597
all 6598
= 112 6532
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6531 6604
imp 6605 89
imp 6606 89
imp 6599 6607
imp 6608 89
imp 6609 89
imp 6588 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
spec 6579 5 1624
spec 6613 1 1624
= 232 6161
imp 6618 89
all 6619
imp 6620 89
+ 6166 51
= 127 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6621 6627
imp 6628 89
= 304 861
imp 6630 89
all 6631
imp 6632 89
= 304 1281
imp 6634 89
all 6635
imp 6636 89
* 51 127
s 6638
= 7 6639
imp 6640 89
all 6641
imp 6642 89
* 1 6639
+ 6644 5
= 267 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
imp 6652 6156
imp 6637 6653
spec 6476 0 1624
spec 6654 51 6655
spec 308 267 1624
mp 6633 6656 6657
mp 6629 6658 1624
mp 247 1624 6659
= 5 591
imp 6661 89
* 271 267
s 6663
= 1087 6664
imp 6665 89
all 6666
imp 6667 89
* 1 6664
+ 6669 1085
= 584 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6668 6675
imp 6676 89
+ 271 1
= 6678 1712
imp 6679 89
all 6680
imp 6681 89
+ 5808 1
= 6683 1843
imp 6684 89
all 6685
imp 6686 89
* 5808 584
s 6688
= 7 6689
imp 6690 89
all 6691
imp 6692 89
* 1 6689
+ 6694 5
= 591 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6693 6700
imp 6701 89
* 5808 127
s 6703
= 7 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 5
= 267 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
imp 6702 6717
imp 6687 6718
* 1 762
imp 771 6473
imp 3565 6721
all 6722
spec 6723 6 1624
spec 6719 6720 6724
= 6683 6
imp 6726 89
all 6727
imp 6728 89
imp 5861 6729
spec 175 6 1624
spec 6730 591 6731
mp 1165 6732 1624
mp 6682 6725 6733
= 737 795
imp 6735 89
all 6736
imp 6737 89
* 371 584
s 6739
= 7 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 5
= 591 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
= 1237 6689
imp 6754 89
all 6755
imp 6756 89
+ 6694 1235
= 591 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6757 6763
imp 6764 89
imp 6753 6765
imp 6738 6766
* 271 591
s 6768
= 1499 6769
imp 6770 89
all 6771
imp 6772 89
* 1 6769
+ 6774 1497
= 762 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6773 6780
imp 6781 89
imp 771 6782
imp 1691 6783
all 6784
spec 6785 5 1624
spec 6767 1 6786
mp 1165 6787 1624
all 6723
imp 3624 805
all 6790
all 6791
= 737 1843
imp 6793 89
all 6794
imp 6795 89
imp 696 6753
imp 6796 6797
imp 6792 6798
s 1692
= 169 6800
imp 6801 89
all 6802
imp 6803 89
* 168 795
s 6805
= 7 6806
imp 6807 89
all 6808
imp 6809 89
* 1 6806
+ 6811 5
= 1234 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6810 6817
imp 6818 89
imp 6819 771
imp 6804 6820
all 6821
all 6822
imp 6473 771
imp 3565 6824
imp 6823 6825
all 6826
* 168 1234
s 6828
= 7 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 5
= 1496 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
imp 6842 804
imp 583 6843
all 6844
all 6845
imp 600 804
imp 812 6847
imp 6846 6848
all 6849
all 6850
* 168 1496
s 6852
= 7 6853
imp 6854 89
all 6855
imp 6856 89
* 1 6853
+ 6858 5
= 1692 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6857 6864
imp 6865 89
= 1234 593
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 590 6871
imp 6872 89
imp 6866 6873
imp 583 6874
all 6875
all 6876
= 762 715
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 713 6882
imp 6883 89
imp 6884 6819
imp 812 6885
imp 6877 6886
all 6887
all 6888
all 6889
* 168 1692
s 6891
= 7 6892
imp 6893 89
all 6894
imp 6895 89
* 1 6892
+ 6897 5
= 1823 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6896 6903
imp 6904 89
imp 6905 600
imp 583 6906
all 6907
all 6908
imp 819 6842
imp 812 6910
imp 6909 6911
all 6912
all 6913
all 6914
all 6915
= 1956 797
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 794 6921
imp 6922 89
imp 6923 600
imp 583 6924
all 6925
all 6926
= 1692 593
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 590 6932
imp 6933 89
imp 819 6934
imp 812 6935
imp 6927 6936
all 6937
all 6938
all 6939
all 6940
all 6941
spec 828 267 1624
spec 6942 127 6943
spec 6916 112 6944
spec 6890 17 6945
spec 6851 1281 6946
spec 6827 5 6947
spec 6799 1 6948
mp 6789 6949 1624
mp 3459 6950 1624
mp 266 6951 1624
mp 6473 6788 6952
mp 6677 6734 6953
intro 6954
= 25 762
imp 6956 89
all 6957
imp 6958 89
imp 5385 89
imp 6960 5861
imp 121 6961
spec 210 5 1624
spec 6962 591 6963
= 737 6
imp 6965 89
all 6966
imp 6967 89
imp 6968 121
spec 340 5 1624
spec 6969 591 6970
mp 3459 6971 1624
mp 6959 6964 6972
mp 6662 6973 1624
mp 1165 6955 6974
mp 1099 1624 6975
intro 6976
* 17 1234
s 6978
+ 6979 1
s 6
* 6981 127
s 6982
= 6980 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 6978
= 267 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
subst 2670 5 591 1624 2753
* 3628 127
s 6998
= 1237 6999
imp 7000 89
all 7001
imp 7002 89
* 1 6999
+ 7004 1235
= 267 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7003 7010
imp 7011 89
* 1712 112
s 7013
= 7 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 5
= 127 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
= 3615 7014
imp 7028 89
all 7029
imp 7030 89
+ 7019 591
= 127 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7031 7037
imp 7038 89
+ 1712 1
* 1843 127
s 7041
= 7040 7042
imp 7043 89
all 7044
imp 7045 89
* 1 7042
+ 7047 762
= 267 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7046 7053
imp 7054 89
= 7 7042
imp 7056 89
all 7057
imp 7058 89
+ 7047 5
= 267 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7059 7065
imp 7066 89
= 591 1
imp 7067 7068
imp 7055 7069
* 1976 267
s 7071
= 169 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 17
= 584 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
= 7 7072
imp 7086 89
all 7087
imp 7088 89
+ 7077 5
= 584 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7089 7095
imp 7096 89
imp 7097 104
imp 7085 7098
all 7099
= 169 6740
imp 7101 89
all 7102
imp 7103 89
+ 6745 17
= 591 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7104 7110
imp 7111 89
imp 6753 104
imp 7112 7113
all 7114
all 7115
= 762 534
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 532 7121
imp 7122 89
= 762 689
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 688 7128
imp 7129 89
imp 7130 104
imp 7123 7131
all 7132
all 7133
all 7134
spec 702 112 1624
spec 7135 17 7136
spec 7116 591 7137
spec 7100 584 7138
spec 7070 1 7139
* 1712 267
s 7141
= 3615 7142
imp 7143 89
all 7144
imp 7145 89
* 1 7142
+ 7147 591
= 584 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7146 7153
imp 7154 89
= 7040 1712
imp 7156 89
all 7157
imp 7158 89
+ 1843 1
= 7160 1843
imp 7161 89
all 7162
imp 7163 89
* 1843 584
s 7165
= 7 7166
imp 7167 89
all 7168
imp 7169 89
* 1 7166
+ 7171 5
= 591 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7170 7177
imp 7178 89
imp 7179 7067
imp 7164 7180
spec 6723 591 1624
spec 7181 584 7182
spec 92 1281 1624
mp 7159 7183 7184
mp 7155 7185 1624
mp 7039 7140 7186
= 169 497
imp 7188 89
all 7189
imp 7190 89
* 1 497
+ 7192 17
= 267 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7191 7198
imp 7199 89
subst 7200 5 591 1624 1624
mp 7027 7187 7201
subst 7012 584 1 7202 1624
subst 6996 591 5 6997 7203
mp 1099 1624 7204
intro 7205
mp 6662 6977 7206
intro 7207
dne 7208
intro 7209
intro 7210
gen 7211
gen 7212
mp 5418 1624 7213
mp 6448 7214 1624
intro 7215
mp 6451 6660 7216
intro 7217
mp 6454 6617 7218
intro 7219
mp 6615 6616 7220
intro 7221
intro 7222
mp 6477 1624 1624
intro 7224
intro 7225
mp 6479 1624 7226
intro 7227
dne 7228
mp 6477 7223 7229
intro 7230
mp 6448 1624 1624
intro 7232
intro 7233
mp 6479 1624 7234
intro 7235
dne 7236
mp 6448 7231 7237
intro 7238
mp 6480 7239 1624
mp 6581 1624 7240
intro 7241
gen 7242
mp 6482 1624 7243
intro 7244
dne 7245
mp 6551 1624 7246
intro 7247
gen 7248
mp 6485 6524 7249
intro 7250
dne 7251
intro 7252
mp 751 1624 1624
intro 7254
intro 7255
mp 850 1624 7256
intro 7257
dne 7258
mp 751 7253 7259
intro 7260
mp 848 1624 1624
intro 7262
intro 7263
mp 850 1624 7264
intro 7265
dne 7266
mp 848 7261 7267
intro 7268
mp 851 1624 1624
intro 7270
intro 7271
mp 853 1624 7272
intro 7273
dne 7274
mp 851 7269 7275
intro 7276
mp 853 1624 6106
intro 7278
dne 7279
mp 247 7277 7280
intro 7281
mp 854 7282 1624
mp 6460 1624 7283
intro 7284
gen 7285
mp 856 1624 7286
intro 7287
dne 7288
mp 6433 1624 7289
intro 7290
gen 7291
mp 859 1624 7292
intro 7293
dne 7294
intro 7295
gen 7296
gen 7297
gen 7298
mp 903 6406 7299
intro 7300
* 371 591
s 7302
= 7 7303
imp 7304 89
all 7305
imp 7306 89
* 1 7303
+ 7308 5
= 762 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7307 7314
imp 7315 89
imp 7316 89
all 7317
imp 804 89
all 7319
imp 7320 89
= 1234 259
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 257 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
all 7331
spec 408 584 1624
spec 7332 267 7333
spec 7321 5 7334
= 169 7303
imp 7336 89
all 7337
imp 7338 89
+ 7308 17
= 762 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7339 7345
imp 7346 89
* 633 762
s 7348
= 7 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 5
= 795 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
* 633 584
s 7363
= 169 7364
imp 7365 89
all 7366
imp 7367 89
* 1 7364
+ 7369 17
= 591 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7368 7375
imp 7376 89
= 7 7364
imp 7378 89
all 7379
imp 7380 89
+ 7369 5
= 591 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7381 7387
imp 7388 89
imp 7389 104
imp 7377 7390
* 635 591
s 7392
= 169 7393
imp 7394 89
all 7395
imp 7396 89
* 1 7393
+ 7398 17
= 762 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
= 7 7393
imp 7407 89
all 7408
imp 7409 89
+ 7398 5
= 762 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7410 7416
imp 7417 89
imp 7418 104
imp 7406 7419
all 7420
* 371 762
s 7422
= 169 7423
imp 7424 89
all 7425
imp 7426 89
* 1 7423
+ 7428 17
= 795 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
= 7 7423
imp 7437 89
all 7438
imp 7439 89
+ 7428 5
= 795 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7440 7446
imp 7447 89
imp 7448 104
imp 7436 7449
all 7450
all 7451
= 1234 534
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 532 7457
imp 7458 89
= 1234 689
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 688 7464
imp 7465 89
imp 7466 104
imp 7459 7467
all 7468
all 7469
all 7470
spec 702 267 1624
spec 7471 127 7472
spec 7452 17 7473
spec 7421 1 7474
spec 7391 5 7475
= 737 127
imp 7477 89
all 7478
imp 7479 89
= 634 267
imp 7481 89
all 7482
imp 7483 89
imp 7362 7389
imp 7484 7485
imp 755 6820
all 7487
spec 7488 17 1624
spec 7486 1 7489
mp 7480 7490 1624
mp 7316 7491 1624
mp 5807 7476 7492
mp 5994 7493 1624
subst 7362 1 5 7494 1624
mp 7347 1624 7495
intro 7496
gen 7497
mp 7318 7335 7498
intro 7499
dne 7500
intro 7501
intro 7502
intro 7503
gen 7504
gen 7505
gen 7506
gen 7507
gen 7508
gen 7509
gen 7510
mp 829 7301 7511
intro 7512
imp 436 356
imp 317 7514
all 7515
+ 267 17
+ 7517 1
= 7518 5
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
imp 7525 89
imp 317 7526
imp 7527 89
imp 7528 89
all 7529
+ 584 112
+ 7531 1
= 7532 5
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 359 7537
imp 7538 89
imp 7539 89
imp 317 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
spec 369 113 1624
spec 7545 5 7546
imp 804 266
imp 996 7548
all 7549
all 7550
imp 7551 89
imp 1066 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 771 722
imp 755 7561
all 7562
all 7563
imp 7564 89
all 7565
imp 2333 356
imp 317 7567
all 7568
= 1488 5
imp 7570 89
all 7571
imp 7572 89
imp 804 722
imp 996 7574
all 7575
all 7576
imp 7577 89
all 7578
imp 7579 89
imp 7573 7580
imp 7569 7581
imp 317 7582
imp 6819 722
imp 583 7584
all 7585
all 7586
imp 7587 89
all 7588
imp 7589 89
imp 2451 7590
imp 359 7591
imp 317 7592
all 7593
= 1496 593
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 590 7599
imp 7600 89
imp 7601 722
imp 583 7602
all 7603
all 7604
imp 7605 89
all 7606
imp 7607 89
imp 5857 7608
imp 359 7609
imp 317 7610
all 7611
all 7612
spec 735 127 1624
spec 7613 112 7614
spec 7594 17 7615
spec 7583 1 7616
mp 317 7617 1624
mp 7516 7618 1624
= 1329 7517
imp 7620 89
all 7621
imp 7622 89
= 1488 7531
imp 7624 89
all 7625
imp 7626 89
imp 7536 7573
imp 7627 7628
imp 108 2451
imp 2415 7630
all 7631
spec 125 127 1624
spec 7632 5054 7633
spec 7629 1 7634
= 5054 5054
spec 7621 5 1624
refl 5054
law 7638
mp 7636 7637 7639
intro 7640
mp 7623 7635 7641
mp 7522 7642 1624
mp 2329 7619 7643
= 3497 1170
imp 7645 89
all 7646
imp 7647 89
+ 1175 267
= 17 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7648 7654
imp 7655 89
imp 6819 266
imp 1165 7657
all 7658
all 7659
imp 7660 89
imp 7656 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
* 635 112
s 7670
= 634 7671
imp 7672 89
all 7673
imp 7674 89
* 1 7671
+ 7676 127
= 5 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7675 7682
imp 7683 89
= 127 6466
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 6464 7689
imp 7690 89
= 112 6466
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 6464 7696
imp 7697 89
imp 7691 7698
imp 996 7699
all 7700
all 7701
imp 7702 89
imp 7684 7703
imp 7704 89
imp 7705 89
all 7706
imp 2333 488
imp 317 7708
all 7709
= 8 584
imp 7711 89
all 7712
imp 7713 89
imp 7714 569
imp 317 7715
all 7716
* 861 127
s 7718
= 169 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 17
= 5 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
= 267 593
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 590 7737
imp 7738 89
imp 7739 607
imp 1165 7740
all 7741
all 7742
imp 7743 89
imp 7732 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 352 7749
imp 7717 7750
imp 565 7751
imp 352 440
imp 317 7753
all 7754
= 5 5987
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 5986 7760
imp 7761 89
= 584 764
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 761 7767
imp 7768 89
= 112 764
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 761 7774
imp 7775 89
imp 7769 7776
imp 583 7777
all 7778
all 7779
imp 7780 89
imp 7762 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 436 7786
imp 7755 7787
imp 432 7788
all 7789
spec 623 1 1624
spec 622 5 7791
spec 7790 112 7792
spec 7752 17 7793
mp 313 7794 1624
mp 7710 7795 1624
= 7532 17
imp 7797 89
all 7798
imp 7799 89
= 113 7531
imp 7801 89
all 7802
imp 7803 89
+ 591 127
= 128 7805
imp 7806 89
all 7807
imp 7808 89
+ 7805 1
= 7810 5
imp 7811 89
all 7812
imp 7813 89
imp 7814 707
imp 7809 7815
imp 108 2329
imp 2626 7817
all 7818
spec 125 17 1624
spec 7819 7517 7820
spec 7816 5 7821
+ 17 267
= 7823 7517
spec 7802 267 1624
spec 5002 267 5003
mp 7824 7825 7826
intro 7827
mp 7804 7822 7828
mp 7800 7829 1624
mp 117 7796 7830
= 3557 1283
imp 7832 89
all 7833
imp 7834 89
+ 1288 584
= 17 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7835 7841
imp 7842 89
imp 6842 266
imp 1277 7844
all 7845
all 7846
imp 7847 89
imp 7843 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
spec 7854 1 1624
imp 804 7698
imp 996 7858
all 7859
all 7860
imp 7861 89
imp 7684 7862
imp 7863 89
spec 7664 17 1624
mp 7684 1624 1624
= 267 6746
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 6744 7871
imp 7872 89
= 127 6746
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 6744 7878
imp 7879 89
imp 7873 7880
imp 5853 7881
= 267 764
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 761 7887
imp 7888 89
imp 7769 7889
imp 1277 7890
all 7891
spec 7892 5 1624
spec 7882 1 7893
mp 996 7894 1624
* 371 795
s 7896
= 7 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 5
= 1234 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
imp 7910 7873
imp 5853 7911
imp 6842 7769
imp 1277 7913
all 7914
spec 7915 5 1624
spec 7912 1 7916
mp 996 7917 1624
mp 804 7918 1624
mp 7691 7895 7919
intro 7920
intro 7921
gen 7922
gen 7923
mp 7861 7866 7924
intro 7925
mp 7864 7865 7926
intro 7927
mp 7666 7857 7928
intro 7929
intro 7930
mp 7702 1624 1624
intro 7932
intro 7933
mp 7704 1624 7934
intro 7935
dne 7936
mp 7702 7931 7937
intro 7938
intro 7866
intro 7940
mp 7704 1624 7941
intro 7942
dne 7943
mp 7684 7939 7944
intro 7945
mp 7705 7946 1624
mp 7856 1624 7947
intro 7948
gen 7949
mp 7707 7831 7950
intro 7951
dne 7952
mp 7669 1624 7953
intro 7954
gen 7955
mp 7566 7644 7956
intro 7957
dne 7958
intro 7959
mp 7522 1624 1624
intro 7961
intro 7962
mp 7524 1624 7963
intro 7964
dne 7965
mp 7522 7960 7966
intro 7967
mp 7516 1624 1624
intro 7969
intro 7970
mp 7524 1624 7971
intro 7972
dne 7973
mp 7516 7968 7974
intro 7975
mp 7525 1624 1624
intro 7977
intro 7978
mp 7527 1624 7979
intro 7980
dne 7981
mp 7525 7976 7982
intro 7983
mp 317 1624 1624
intro 7985
intro 7986
mp 7527 1624 7987
intro 7988
dne 7989
mp 317 7984 7990
intro 7991
mp 7528 7992 1624
mp 7560 1624 7993
intro 7994
gen 7995
mp 7530 7547 7996
intro 7997
dne 7998
gen 7999
gen 8000
gen 8001
gen 8002
mp 788 7513 8003
intro 8004
= 169 127
imp 8006 89
all 8007
imp 8008 89
imp 771 7698
imp 8009 8010
all 8011
all 8012
imp 8013 89
all 8014
imp 8015 89
imp 352 8016
all 8017
= 25 17
imp 8019 89
all 8020
imp 8021 89
spec 8017 5 1624
spec 92 5 1624
mp 8022 8023 8024
intro 8025
= 169 633
imp 8027 89
all 8028
imp 8029 89
imp 8030 8010
all 8031
all 8032
imp 8033 89
all 8034
imp 8035 89
imp 495 8036
imp 8017 8037
all 8038
= 2 17
imp 8040 89
all 8041
imp 8042 89
imp 251 723
all 8044
all 8045
imp 8046 89
all 8047
imp 8048 89
imp 8043 8049
ind 8017
= 0 259
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 257 8056
imp 8057 89
imp 6473 8058
imp 251 8059
all 8060
all 8061
spec 8047 0 1624
= 169 17
imp 8064 89
all 8065
imp 8066 89
spec 181 5 1624
= 737 0
imp 8069 89
all 8070
imp 8071 89
imp 97 5861
imp 8072 8073
spec 5874 0 5875
spec 8074 5 8075
mp 251 8076 1624
spec 97 5 1624
mp 8043 8077 8078
mp 8067 8068 8079
intro 8080
dne 8081
intro 8082
intro 8083
gen 8084
gen 8085
mp 8062 8063 8086
intro 8087
intro 8088
mp 8050 8051 8089
mp 352 1624 1624
= 169 635
imp 8092 89
all 8093
imp 8094 89
imp 804 607
imp 8095 8096
all 8097
all 8098
imp 8099 89
all 8100
imp 8101 89
imp 6753 89
all 8103
imp 771 89
all 8105
imp 8106 89
= 795 259
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 257 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
all 8117
spec 408 267 1624
spec 8118 127 8119
spec 8107 5 8120
imp 6819 7776
imp 865 8122
all 8123
all 8124
imp 8125 89
all 8126
imp 8127 89
* 633 267
s 8129
= 169 8130
imp 8131 89
all 8132
imp 8133 89
* 1 8130
+ 8135 17
= 5 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8134 8141
imp 8142 89
imp 7889 7776
imp 755 8144
all 8145
all 8146
imp 8147 89
imp 8143 8148
imp 8149 89
imp 8150 89
all 8151
= 304 267
imp 8153 89
all 8154
imp 8155 89
imp 2333 2342
imp 317 8157
all 8158
* 635 584
s 8160
= 169 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 17
= 5 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
= 584 797
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 794 8179
imp 8180 89
= 112 797
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 794 8186
imp 8187 89
imp 8181 8188
imp 996 8189
all 8190
all 8191
imp 8192 89
imp 8174 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 2333 8198
imp 8159 8199
imp 8156 8200
= 304 584
imp 8202 89
all 8203
imp 8204 89
imp 352 2370
imp 317 8206
all 8207
= 5 7340
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 7339 8213
imp 8214 89
= 591 6812
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 6810 8220
imp 8221 89
= 112 6812
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 6810 8227
imp 8228 89
imp 8222 8229
imp 583 8230
all 8231
all 8232
imp 8233 89
imp 8215 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 7714 8239
imp 8208 8240
imp 8205 8241
all 8242
= 762 593
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 590 8248
imp 8249 89
imp 8250 607
imp 583 8251
all 8252
all 8253
imp 8254 89
imp 579 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 352 8260
imp 572 8261
imp 565 8262
all 8263
all 8264
spec 623 5 1624
spec 8265 112 8266
spec 8243 17 8267
spec 8201 1 8268
mp 432 8269 1624
= 8 591
imp 8271 89
all 8272
imp 8273 89
imp 8274 2342
imp 317 8275
spec 8276 1 1624
mp 317 8277 1624
= 128 584
imp 8279 89
all 8280
imp 8281 89
= 25 267
imp 8283 89
all 8284
imp 8285 89
imp 2329 108
imp 8286 8287
spec 125 1 1624
spec 124 112 8289
spec 8288 267 8290
mp 436 8291 1624
mp 8282 8292 1624
mp 7714 8278 8293
intro 8294
intro 8295
gen 8296
mp 443 8270 8297
= 1680 127
imp 8299 89
all 8300
imp 8301 89
imp 5857 108
imp 6959 8303
spec 124 584 8289
spec 8304 112 8305
* 633 591
s 8307
= 7 8308
imp 8309 89
all 8310
imp 8311 89
* 1 8308
+ 8313 5
= 762 8314
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 8312 8319
imp 8320 89
= 8 762
imp 8322 89
all 8323
imp 8324 89
imp 8321 8325
= 8 795
imp 8327 89
all 8328
imp 8329 89
imp 804 8330
all 8331
= 8 1234
imp 8333 89
all 8334
imp 8335 89
imp 7328 8336
all 8337
all 8338
spec 628 584 1624
spec 8339 267 8340
spec 8332 17 8341
spec 8326 1 8342
mp 6753 8343 1624
mp 8274 8306 8344
mp 8302 8345 1624
mp 436 8298 8346
imp 6842 8188
imp 4749 8348
all 8349
all 8350
imp 8351 89
all 8352
imp 8353 89
spec 8352 1 1624
= 5 267
imp 8356 89
= 737 591
imp 8358 89
all 8359
imp 8360 89
= 584 7441
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 7440 8366
imp 8367 89
= 127 7441
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 7440 8373
imp 8374 89
imp 8368 8375
imp 8361 8376
= 267 6812
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 6810 8382
imp 8383 89
imp 8222 8384
imp 1165 8385
all 8386
spec 8387 5 1624
spec 8377 1 8388
mp 755 8389 1624
* 371 1234
s 8391
= 7 8392
imp 8393 89
all 8394
imp 8395 89
* 1 8392
+ 8397 5
= 1496 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8396 8403
imp 8404 89
imp 8405 8368
imp 8361 8406
imp 6866 8222
imp 1165 8408
all 8409
spec 8410 5 1624
spec 8407 1 8411
mp 755 8412 1624
mp 6819 8413 1624
mp 7889 8390 8414
intro 8415
= 25 584
imp 8417 89
all 8418
imp 8419 89
spec 6962 267 6963
spec 6969 267 6970
mp 865 8422 1624
mp 8420 8421 8423
mp 8357 8424 1624
mp 755 8416 8425
mp 7776 1624 8426
intro 8427
* 6 762
s 8429
= 169 8430
imp 8431 89
all 8432
imp 8433 89
* 1 8430
+ 8435 17
= 127 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8434 8441
imp 8442 89
subst 2670 5 267 1624 2753
* 861 795
s 8445
= 7 8446
imp 8447 89
all 8448
imp 8449 89
* 1 8446
+ 8451 5
= 1234 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8450 8457
imp 8458 89
* 1281 762
s 8460
= 7 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 5
= 127 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
= 634 8446
imp 8475 89
all 8476
imp 8477 89
+ 8451 127
= 1234 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8478 8484
imp 8485 89
* 1281 1234
s 8487
= 3497 8488
imp 8489 89
all 8490
imp 8491 89
* 1 8488
+ 8493 267
= 1496 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8492 8499
imp 8500 89
= 7 8488
imp 8502 89
all 8503
imp 8504 89
+ 8493 5
= 1496 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8505 8511
imp 8512 89
imp 8513 2334
imp 8501 8514
* 1712 1496
s 8516
= 169 8517
imp 8518 89
all 8519
imp 8520 89
* 1 8517
+ 8522 17
= 1692 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8521 8528
imp 8529 89
= 7 8517
imp 8531 89
all 8532
imp 8533 89
+ 8522 5
= 1692 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8534 8540
imp 8541 89
imp 8542 104
imp 8530 8543
all 8544
* 371 1692
s 8546
= 169 8547
imp 8548 89
all 8549
imp 8550 89
* 1 8547
+ 8552 17
= 1823 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8551 8558
imp 8559 89
= 7 8547
imp 8561 89
all 8562
imp 8563 89
+ 8552 5
= 1823 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8564 8570
imp 8571 89
imp 8572 104
imp 8560 8573
all 8574
all 8575
= 1956 534
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 532 8581
imp 8582 89
= 1956 689
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 688 8588
imp 8589 89
imp 8590 104
imp 8583 8591
all 8592
all 8593
all 8594
spec 702 795 1624
spec 8595 762 8596
spec 8576 267 8597
spec 8545 112 8598
spec 8515 1 8599
mp 8486 8600 1624
mp 8459 8601 1624
subst 8474 112 1 8602 1624
intro 8603
* 6 1234
s 8605
= 169 8606
imp 8607 89
all 8608
imp 8609 89
* 1 8606
+ 8611 17
= 1496 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 8610 8617
imp 8618 89
= 1 584
refl 267
law 8621
subst 8620 267 5 8444 8622
subst 8619 5 267 8623 1624
mp 8459 8604 8624
subst 8443 267 5 8444 8625
mp 7776 1624 8626
intro 8627
mp 8357 8428 8628
intro 8629
dne 8630
intro 8631
intro 8632
gen 8633
gen 8634
mp 8125 8355 8635
intro 8636
intro 8637
mp 8147 1624 1624
intro 8639
intro 8640
mp 8149 1624 8641
intro 8642
dne 8643
mp 8147 8638 8644
intro 8645
mp 8143 1624 1624
intro 8647
intro 8648
mp 8149 1624 8649
intro 8650
dne 8651
mp 8143 8646 8652
intro 8653
mp 8150 8654 1624
mp 8354 1624 8655
intro 8656
gen 8657
mp 8152 8347 8658
intro 8659
dne 8660
mp 8128 1624 8661
intro 8662
gen 8663
mp 8104 8121 8664
intro 8665
dne 8666
mp 8102 1624 8667
intro 8668
gen 8669
mp 8015 8091 8670
intro 8671
dne 8672
intro 8673
= 25 168
imp 8675 89
all 8676
imp 8677 89
imp 186 108
imp 8678 8679
spec 124 193 8289
spec 8680 17 8681
spec 102 1 1624
mp 102 8682 8683
mp 495 8684 1624
mp 352 8674 8685
intro 8686
intro 8687
gen 8688
mp 8039 8090 8689
mp 8018 8026 8690
intro 8691
intro 8692
intro 8693
gen 8694
gen 8695
gen 8696
gen 8697
mp 736 8005 8698
intro 8699
+ 542 5
= 8701 267
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 688 8706
imp 8707 89
+ 542 17
= 8709 267
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 532 8714
imp 8715 89
= 737 8130
imp 8717 89
all 8718
imp 8719 89
* 8130 1
+ 8721 112
= 8722 584
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8720 8727
imp 8728 89
= 7 8130
imp 8730 89
all 8731
imp 8732 89
+ 8721 5
= 8734 584
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8733 8739
imp 8740 89
imp 8741 5385
imp 8729 8742
* 8161 1
+ 8744 17
= 8745 591
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 8165 8750
imp 8751 89
= 7 8161
imp 8753 89
all 8754
imp 8755 89
+ 8744 5
= 8757 591
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 8756 8762
imp 8763 89
imp 8764 104
imp 8752 8765
all 8766
= 659 762
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 658 8772
imp 8773 89
= 377 762
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 375 8779
imp 8780 89
imp 8781 104
imp 8774 8782
all 8783
all 8784
spec 678 127 1624
spec 8785 252 8786
spec 8767 5 8787
spec 8743 1 8788
+ 8135 5
= 584 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8733 8795
imp 8796 89
imp 8797 8741
* 586 1
+ 8799 5
= 8800 591
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 590 8805
imp 8806 89
imp 600 8807
all 8808
= 762 259
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 257 8814
imp 8815 89
= 391 762
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 257 8821
imp 8822 89
imp 8816 8823
all 8824
all 8825
spec 683 127 1624
spec 8826 112 8827
spec 8809 17 8828
spec 8798 5 8829
mp 541 8830 1624
mp 8716 8789 8831
spec 8798 1 8829
mp 696 8833 1624
mp 8708 8832 8834
intro 8835
intro 8836
gen 8837
gen 8838
gen 8839
gen 8840
gen 8841
mp 703 8700 8842
intro 8843
mp 257 1624 1624
intro 8845
intro 8846
mp 265 1624 8847
intro 8848
dne 8849
mp 257 1624 8850
mp 263 1624 1624
intro 8852
intro 8853
mp 265 1624 8854
intro 8855
dne 8856
spec 8711 1 1624
* 500 5
+ 8859 17
= 8860 1
= 1 267
refl 127
law 8863
subst 8862 127 259 1624 8864
= 8860 42
= 542 533
spec 66 253 1624
spec 8867 1 8868
refl 391
law 8870
subst 8866 390 258 8869 8871
subst 8861 259 127 8865 8872
mp 392 8858 8873
intro 8874
mp 8713 1624 8875
intro 8876
gen 8877
mp 262 8857 8878
intro 8879
dne 8880
mp 395 8851 8881
intro 8882
intro 8883
gen 8884
gen 8885
gen 8886
gen 8887
mp 684 8844 8888
intro 8889
imp 645 89
all 8891
+ 640 17
= 641 8893
+ 1 127
= 8895 5001
imp 8896 1808
= 4980 13
imp 8898 1940
all 8899
spec 46 112 1624
spec 8900 17 8901
spec 8897 640 8902
+ 5664 127
= 8904 1
= 584 1
* 635 1
+ 8907 112
+ 5664 112
= 8908 8909
imp 352 5385
imp 121 8911
spec 214 5 1624
spec 8912 1 8913
= 737 635
imp 8915 89
all 8916
imp 8917 89
= 634 861
imp 8919 89
all 8920
imp 8921 89
+ 1016 112
= 8923 584
+ 8907 127
= 8925 584
imp 8926 204
imp 8924 8927
imp 8922 8928
= 3497 1281
imp 8930 89
all 8931
imp 8932 89
+ 1169 127
= 8934 591
* 861 1
+ 8936 267
= 8937 591
imp 8938 204
imp 8935 8939
imp 8933 8940
all 8941
= 3557 1712
imp 8943 89
all 8944
imp 8945 89
+ 1282 267
= 8947 762
* 1281 1
+ 8949 17
= 8950 762
imp 8951 204
imp 8948 8952
imp 8946 8953
all 8954
all 8955
= 634 1843
imp 8957 89
all 8958
imp 8959 89
+ 1713 112
= 8961 795
* 1712 1
+ 8963 17
= 8964 795
imp 8965 204
imp 8962 8966
imp 8960 8967
all 8968
all 8969
all 8970
= 641 1234
= 644 1234
imp 8973 204
imp 8972 8974
imp 639 8975
all 8976
all 8977
all 8978
all 8979
spec 653 267 1624
spec 8980 127 8981
spec 8971 17 8982
spec 8956 112 8983
spec 8942 1 8984
spec 8929 5 8985
mp 8918 8986 1624
mp 645 8987 1624
mp 642 8988 1624
mp 108 8914 8989
= 3497 861
imp 8991 89
all 8992
imp 8993 89
= 8904 584
= 8908 584
imp 8996 352
imp 8995 8997
imp 8994 8998
= 3557 1281
imp 9000 89
all 9001
imp 9002 89
+ 1169 267
= 9004 591
+ 8936 127
= 9006 591
imp 9007 204
imp 9005 9008
imp 9003 9009
all 9010
= 3615 1712
imp 9012 89
all 9013
imp 9014 89
+ 1282 584
= 9016 762
imp 9017 8952
imp 9015 9018
all 9019
all 9020
spec 8971 112 8982
spec 9021 17 9022
spec 9011 5 9023
spec 8999 1 9024
mp 639 9025 1624
mp 642 9026 1624
mp 645 9027 1624
mp 204 8990 9028
subst 2670 5 1 9029 2753
subst 4673 1 5 9030 4693
refl 8893
law 9032
subst 8910 5 1 9031 9033
= 1 8923
refl 644
law 9036
subst 9035 644 267 1624 9037
subst 8906 644 8893 9034 9038
subst 8905 267 8893 9039 1624
mp 8894 8903 9040
mp 1656 1624 9041
intro 9042
gen 9043
mp 8892 1624 9044
intro 9045
dne 9046
mp 37 1624 9047
intro 9048
gen 9049
mp 662 1624 9050
intro 9051
dne 9052
intro 9053
mp 670 1624 1624
intro 9055
intro 9056
mp 672 1624 9057
intro 9058
dne 9059
mp 670 9054 9060
intro 9061
mp 375 1624 1624
intro 9063
intro 9064
mp 672 1624 9065
intro 9066
dne 9067
mp 375 9062 9068
intro 9069
mp 673 9070 1624
intro 9071
mp 663 1624 1624
intro 9073
intro 9074
mp 665 1624 9075
intro 9076
dne 9077
mp 663 9072 9078
intro 9079
mp 658 1624 1624
intro 9081
intro 9082
mp 665 1624 9083
intro 9084
dne 9085
mp 658 9080 9086
intro 9087
mp 666 9088 1624
intro 9089
intro 9090
gen 9091
gen 9092
gen 9093
gen 9094
mp 679 8890 9095
intro 9096
s 8904
+ 9098 1
= 9099 8904
imp 9100 89
all 9101
imp 9102 89
spec 181 641 1624
+ 8923 1
= 9105 8904
imp 9106 89
all 9107
imp 9108 89
= 9099 8923
imp 9110 89
all 9111
imp 9112 89
+ 6032 267
s 9114
+ 9115 1
* 861 17
+ 9117 127
= 9116 9118
imp 9119 89
all 9120
imp 9121 89
+ 9118 1
= 9123 5
imp 9124 89
all 9125
imp 9126 89
= 9116 5
imp 9128 89
all 9129
imp 9130 89
imp 9127 9131
imp 9122 9132
* 1281 127
+ 9134 584
s 9135
+ 9136 1
= 9137 17
imp 9138 89
all 9139
imp 9140 89
= 9137 5
imp 9142 89
all 9143
imp 9144 89
imp 108 9145
imp 9141 9146
all 9147
s 641
spec 125 9149 1624
spec 9148 644 9150
spec 9133 641 9151
+ 5664 635
+ 9153 1
= 9154 8923
imp 9155 89
all 9156
imp 9157 89
= 9099 9153
imp 9159 89
all 9160
imp 9161 89
+ 6032 861
= 9116 9163
imp 9164 89
all 9165
imp 9166 89
+ 9163 1
= 9168 5
imp 9169 89
all 9170
imp 9171 89
imp 9172 9131
imp 9167 9173
+ 640 633
spec 9148 9175 9150
spec 9174 644 9176
+ 5664 633
+ 9178 1
= 9179 9153
imp 9180 89
all 9181
imp 9182 89
= 9099 9178
imp 9184 89
all 9185
imp 9186 89
+ 6032 635
= 9116 9188
imp 9189 89
all 9190
imp 9191 89
+ 9188 1
= 9193 5
imp 9194 89
all 9195
imp 9196 89
imp 9197 9131
imp 9192 9198
+ 640 371
spec 9148 9200 9150
spec 9199 9175 9201
= 9149 9200
= 9098 1
imp 9204 9131
spec 110 9149 1624
spec 9205 9200 9206
= 1 9178
addS 640 112
law 9209
refl 9200
law 9211
subst 9208 9200 9149 9210 9212
mp 9203 9207 9213
mp 9187 9202 9214
+ 5664 1
= 9216 5664
imp 9217 89
all 9218
imp 9219 89
+ 6032 1
= 9221 6032
imp 9222 89
all 9223
imp 9224 89
= 3497 5
imp 9226 89
all 9227
imp 9228 89
+ 6032 5
= 9193 9230
imp 9231 89
all 9232
imp 9233 89
imp 9229 9234
imp 9225 9235
+ 9134 1
= 9237 9134
imp 9238 89
all 9239
imp 9240 89
+ 9134 17
+ 9242 1
+ 9134 5
= 9243 9244
imp 9245 89
all 9246
imp 9247 89
imp 108 9248
imp 9241 9249
all 9250
+ 7141 1
= 9252 112
imp 9253 89
all 9254
imp 9255 89
+ 7141 17
+ 9257 1
= 9258 135
imp 9259 89
all 9260
imp 9261 89
imp 108 9262
imp 9256 9263
all 9264
all 9265
spec 144 640 1624
spec 9266 640 9267
spec 9251 371 9268
spec 9236 633 9269
spec 92 640 1624
mp 9220 9270 9271
mp 639 9272 1624
mp 9183 9215 9273
mp 9162 9177 9274
+ 1016 1
= 9276 8923
imp 9277 89
all 9278
imp 9279 89
= 9154 1016
imp 9281 89
all 9282
imp 9283 89
= 9168 9117
imp 9285 89
all 9286
imp 9287 89
+ 9117 1
= 9289 5
imp 9290 89
all 9291
imp 9292 89
imp 9293 9172
imp 9288 9294
+ 9134 1281
+ 9296 1
= 9297 17
imp 9298 89
all 9299
imp 9300 89
= 9297 5
imp 9302 89
all 9303
imp 9304 89
imp 108 9305
imp 9301 9306
all 9307
spec 125 9175 1624
spec 9308 643 9309
spec 9295 644 9310
* 635 168
+ 9312 1
= 9313 1016
imp 9314 89
all 9315
imp 9316 89
= 9154 9312
imp 9318 89
all 9319
imp 9320 89
* 861 371
= 9168 9322
imp 9323 89
all 9324
imp 9325 89
+ 9322 1
= 9327 5
imp 9328 89
all 9329
imp 9330 89
imp 9331 9172
imp 9326 9332
* 633 6
spec 9308 9334 9309
spec 9333 643 9335
= 9175 9334
= 9153 1
imp 9338 9172
spec 110 9175 1624
spec 9339 9334 9340
= 1 9312
mulS 633 5
law 9343
refl 9334
law 9345
subst 9342 9334 9175 9344 9346
mp 9337 9341 9347
mp 9321 9336 9348
= 9327 1169
imp 9350 89
all 9351
imp 9352 89
imp 5861 9353
imp 6031 9354
= 3615 1281
imp 9356 89
all 9357
imp 9358 89
* 1281 17
+ 9360 1
= 9361 1282
imp 9362 89
all 9363
imp 9364 89
imp 108 9365
imp 9359 9366
all 9367
= 7040 112
imp 9369 89
all 9370
imp 9371 89
* 1712 17
+ 9373 1
= 9374 148
imp 9375 89
all 9376
imp 9377 89
imp 108 9378
imp 9372 9379
all 9380
all 9381
spec 157 633 1624
spec 9382 633 9383
spec 9368 6 9384
spec 9355 1 9385
mp 6027 9386 6065
mp 186 9387 1624
mp 9317 9349 9388
mp 9284 9311 9389
= 644 644
spec 9278 17 1624
mp 9391 9392 9037
intro 9393
mp 9280 9390 9394
mp 9158 9275 9395
mp 9113 9152 9396
= 644 641
= 8923 1
imp 9399 9127
spec 110 644 1624
spec 9400 641 9401
= 1 8904
refl 641
law 9404
subst 9403 641 267 1624 9405
subst 9399 267 641 9406 1624
mp 9398 9402 9407
mp 9109 9397 9408
mp 9103 9104 9409
intro 9410
imp 204 89
spec 631 1 1624
spec 630 5 9413
mp 9412 9414 1624
mp 186 9411 9415
intro 9416
dne 9417
intro 9418
intro 9419
intro 9420
gen 9421
gen 9422
gen 9423
gen 9424
gen 9425
gen 9426
mp 654 9097 9427
intro 9428
imp 4673 89
spec 210 1 1624
spec 209 5 9431
imp 360 352
spec 206 5 1624
spec 9433 1 9434
mp 200 9435 1624
mp 204 9432 9436
imp 5385 121
spec 110 5 1624
spec 9438 1 9439
subst 4673 1 5 1624 4693
mp 104 9440 9441
mp 108 1624 9442
intro 9443
mp 9430 9437 9444
intro 9445
gen 9446
gen 9447
mp 632 9429 9448
intro 9449
+ 5 258
= 9451 127
spec 8284 258 1624
* 5 500
+ 17 9454
= 9455 1
= 25 42
spec 15 5 1624
spec 9457 258 9458
subst 9456 259 127 8865 9459
mp 9452 9453 9460
intro 9461
mp 8286 1624 9462
intro 9463
gen 9464
mp 262 8857 9465
intro 9466
dne 9467
intro 9468
gen 9469
gen 9470
gen 9471
gen 9472
mp 629 9450 9473
intro 9474
= 7 127
imp 9476 89
all 9477
imp 9478 89
* 6 267
s 9480
* 9481 1
* 8130 17
s 9483
= 9482 9484
imp 9485 89
all 9486
imp 9487 89
imp 9479 9488
all 9489
imp 9490 89
all 9491
imp 204 440
imp 317 9493
all 9494
* 6 584
s 9496
* 9497 1
* 6740 17
s 9499
= 9498 9500
imp 9501 89
all 9502
imp 9503 89
imp 495 9504
all 9505
imp 9506 89
all 9507
imp 9508 89
imp 9495 9509
imp 432 9510
spec 514 17 1624
spec 9511 5 9512
mp 565 9513 1624
mp 572 9514 1624
+ 8135 112
= 5 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 8720 9521
imp 9522 89
imp 771 7776
imp 755 9524
all 9525
all 9526
imp 9527 89
imp 9523 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
s 8859
* 499 267
+ 9535 17
* 9534 9536
+ 267 9537
= 9538 534
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 532 9543
imp 9544 89
* 8161 112
s 9546
* 8160 591
+ 9548 127
* 9547 9549
+ 591 9550
= 9551 593
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 590 9556
imp 9557 89
imp 600 9558
imp 583 9559
all 9560
all 9561
imp 9562 89
imp 9545 9563
imp 9564 89
s 390
* 252 127
+ 9567 5
* 9566 9568
+ 127 9569
spec 9531 9570 1624
= 25 499
imp 9572 89
all 9573
imp 9574 89
imp 121 6968
spec 175 5 1624
spec 9576 252 9577
= 128 499
imp 9579 89
all 9580
imp 9581 89
imp 2329 121
imp 2571 9583
imp 108 707
imp 1314 9585
all 9586
spec 125 5 1624
spec 9587 112 9588
spec 9584 252 9589
mp 2325 9590 1624
+ 6638 1
= 9592 499
imp 9593 89
all 9594
imp 9595 89
= 128 6638
imp 9597 89
all 9598
imp 9599 89
* 51 267
= 1329 9601
imp 9602 89
all 9603
imp 9604 89
+ 9601 1
= 9606 5
imp 9607 89
all 9608
imp 9609 89
imp 9610 2329
imp 9605 9611
imp 108 7573
imp 2397 9613
all 9614
spec 125 112 1624
spec 9615 6160 9616
spec 9612 252 9617
= 112 6160
imp 2334 2329
spec 110 112 1624
spec 9620 6160 9621
= 1 6638
spec 56 112 1624
refl 6160
law 9625
subst 9623 6160 112 9624 9626
mp 9619 9622 9627
mp 9600 9618 9628
= 128 127
imp 9630 89
all 9631
imp 9632 89
= 304 371
imp 9634 89
all 9635
imp 9636 89
= 304 633
imp 9638 89
all 9639
imp 9640 89
= 9606 640
imp 9642 89
all 9643
imp 9644 89
imp 2329 9645
imp 9641 9646
= 304 635
imp 9648 89
all 9649
imp 9650 89
+ 5750 1
= 9652 1016
imp 9653 89
all 9654
imp 9655 89
imp 108 9656
imp 9651 9657
all 9658
= 9652 148
imp 9660 89
all 9661
imp 9662 89
imp 108 9663
imp 565 9664
all 9665
all 9666
spec 157 51 1624
spec 9667 168 9668
spec 9659 112 9669
spec 9647 112 9670
spec 308 17 1624
mp 9637 9671 9672
spec 92 112 1624
mp 9633 9673 9674
mp 9596 9629 9675
mp 9582 9591 9676
mp 9575 9578 9677
mp 532 1624 9678
* 1 9568
+ 9680 127
* 9681 253
+ 9682 5
= 9570 9683
spec 9540 9681 1624
s 542
* 9686 9536
+ 267 9687
* 1 9536
+ 9689 267
* 9690 500
+ 9691 17
= 9688 9692
s 8721
* 8129 584
+ 9695 5
* 9694 9696
+ 584 9697
* 1 9696
+ 9699 584
* 9700 8130
+ 9701 5
= 9698 9702
all 9703
s 8744
* 8160 17
+ 9706 5
* 9705 9707
+ 17 9708
* 1 9707
+ 9710 17
* 9711 8161
+ 9712 5
= 9709 9713
all 9714
all 9715
spec 527 252 1624
spec 9716 127 9717
spec 9704 5 9718
spec 9693 1 9719
mp 9684 9685 9720
intro 9721
mp 9542 9679 9722
intro 9723
mp 9545 1624 9724
= 8799 9550
imp 9726 89
all 9727
imp 9728 89
* 7303 1
= 9730 5
imp 9731 89
all 9732
imp 9733 89
+ 762 5
= 9735 7340
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 7339 9740
imp 9741 89
imp 9734 9742
imp 7347 9743
+ 9695 112
* 9484 9745
= 169 7349
imp 9747 89
all 9748
imp 9749 89
+ 7354 17
= 795 9751
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9750 9756
imp 9757 89
* 7349 1
= 9759 5
imp 9760 89
all 9761
imp 9762 89
+ 795 5
= 9764 9751
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9750 9769
imp 9770 89
imp 9763 9771
imp 9758 9772
all 9773
= 169 7897
imp 9775 89
all 9776
imp 9777 89
+ 7902 17
= 1234 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
* 7897 1
= 9787 5
imp 9788 89
all 9789
imp 9790 89
+ 1234 5
= 9792 9779
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9778 9797
imp 9798 89
imp 9791 9799
imp 9786 9800
all 9801
all 9802
= 1496 534
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 532 9808
imp 9809 89
+ 1496 5
= 9811 534
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 532 9816
imp 9817 89
imp 546 9818
imp 9810 9819
all 9820
all 9821
all 9822
spec 560 584 1624
spec 9823 267 9824
spec 9803 5 9825
spec 9774 1 9826
spec 9744 9746 9827
mp 600 9828 1624
= 8799 9547
imp 9830 89
all 9831
imp 9832 89
* 861 591
s 9834
* 9835 127
s 9836
= 9730 9837
imp 9838 89
all 9839
imp 9840 89
* 9837 5
= 9730 9842
imp 9843 89
all 9844
imp 9845 89
imp 9841 9846
= 9759 17
imp 9848 89
all 9849
imp 9850 89
= 9759 69
imp 9852 89
all 9853
imp 9854 89
imp 9851 9855
all 9856
spec 337 9481 1624
spec 9857 9484 9858
spec 9847 9745 9859
= 7 584
imp 9861 89
all 9862
imp 9863 89
* 6 591
s 9865
* 9866 1
= 9867 9837
imp 9868 89
all 9869
imp 9870 89
imp 9864 9871
spec 9872 5 1624
mp 583 9873 1624
mp 9833 9860 9874
mp 9729 9829 9875
intro 9876
intro 9877
gen 9878
gen 9879
mp 9562 9725 9880
intro 9881
mp 9565 9571 9882
intro 9883
mp 9533 1624 9884
intro 9885
gen 9886
mp 9492 9515 9887
intro 9888
dne 9889
intro 9890
intro 9891
intro 9892
gen 9893
gen 9894
gen 9895
gen 9896
mp 624 9475 9897
intro 9898
mp 532 1624 1624
intro 9900
intro 9901
mp 540 1624 9902
intro 9903
dne 9904
mp 532 1624 9905
mp 538 1624 1624
intro 9907
intro 9908
mp 540 1624 9909
intro 9910
dne 9911
+ 584 17
= 9913 9516
imp 9914 89
all 9915
imp 9916 89
= 8721 17
imp 9918 89
all 9919
+ 591 112
+ 8166 127
= 9921 9922
imp 9923 89
all 9924
imp 9925 89
* 8 8130
+ 9927 112
= 9913 9928
spec 9924 8 1624
* 18 8161
+ 9931 127
= 5001 9932
* 5 8130
+ 9934 112
= 1 591
refl 584
law 9937
subst 9936 584 9935 1624 9938
* 17 8161
+ 9940 127
+ 9941 1
= 9942 9932
* 8161 5
= 1 9944
refl 8721
law 9946
subst 9945 8721 17 1624 9947
subst 5542 17 8721 9948 5550
+ 9941 9944
= 9950 1
* 1 4035
* 5 4035
+ 268 112
+ 9953 9954
+ 5 9955
+ 4026 9956
+ 9952 9957
+ 1 9958
= 1 9932
= 9932 1
+ 9953 268
+ 5 9962
+ 4026 9963
+ 9952 9964
+ 1 9965
+ 9966 112
* 267 584
* 5 9968
* 17 9968
+ 9970 5540
+ 17 9971
+ 922 9972
+ 9969 9973
+ 5 9974
+ 9975 127
= 9976 1
+ 9965 112
+ 1 9978
+ 9974 127
+ 5 9980
= 9981 8
= 9980 1
+ 9964 112
+ 9952 9984
+ 9973 127
+ 9969 9986
+ 9969 1
= 9987 9988
= 9986 1
+ 9963 112
+ 4026 9991
+ 9972 127
+ 922 9993
+ 922 1
= 9994 9995
= 9993 1
+ 9962 112
+ 5 9998
+ 9971 127
+ 17 10000
= 10001 25
+ 9971 1
+ 5540 1
+ 9970 10004
= 10003 10005
* 584 591
* 112 10007
+ 10008 5
+ 10009 1
+ 10008 8
= 10010 10011
all 10012
spec 23 9953 1624
spec 10013 268 10014
spec 10006 112 10015
refl 9999
law 10017
subst 10002 9998 9955 10016 10018
+ 9972 1
+ 17 10003
= 10020 10021
+ 112 8
= 159 10023
all 10024
spec 23 5 1624
spec 10025 9962 10026
spec 10022 112 10027
subst 9997 9999 9956 10019 10028
refl 9992
law 10030
subst 9996 9991 9956 10029 10031
+ 9973 1
+ 922 10020
= 10033 10034
+ 3378 5
+ 10036 1
+ 3378 8
= 10037 10038
all 10039
spec 23 4026 1624
spec 10040 9963 10041
spec 10035 112 10042
subst 9990 9992 9957 10032 10043
refl 9985
law 10045
subst 9989 9984 9957 10044 10046
+ 9974 1
+ 9969 10033
= 10048 10049
* 17 10007
+ 10051 5
+ 10052 1
+ 10051 8
= 10053 10054
all 10055
spec 23 9952 1624
spec 10056 9964 10057
spec 10050 112 10058
subst 9983 9985 9958 10047 10059
refl 9979
law 10061
subst 9982 9978 9958 10060 10062
+ 9975 1
+ 5 10048
= 10064 10065
spec 23 1 1624
spec 22 9965 10067
spec 10066 112 10068
subst 9977 9979 9959 10063 10069
= 9932 8895
= 9931 1
+ 4035 267
+ 51 10073
* 13 10074
+ 5 17
+ 9968 584
+ 51 10077
* 10076 10078
= 10079 1
+ 9952 4026
+ 1 10081
+ 10082 9963
+ 9969 922
+ 5 10084
+ 10085 9972
= 10086 1
+ 10081 9963
+ 1 10088
+ 10084 9972
+ 5 10090
= 10091 8
+ 10084 1
+ 9969 9995
= 10093 10094
spec 10056 4026 10057
spec 10095 9963 10096
refl 10089
law 10098
subst 10092 10088 9965 10097 10099
+ 10085 1
+ 5 10093
= 10101 10102
spec 22 10081 10067
spec 10103 9963 10104
subst 10087 10089 9966 10100 10105
* 1 10074
* 5 10074
+ 10107 10108
* 5 10078
* 17 10078
+ 10110 10111
= 10112 1
+ 10082 10108
+ 10085 10111
= 10115 10101
= 10111 1
* 5 51
* 5 10073
+ 10118 10119
* 17 51
* 17 10077
+ 10121 10122
= 10123 1
+ 5 10119
+ 17 10122
= 10126 25
+ 9968 1
* 17 10128
+ 9970 70
= 10129 10130
* 112 8
+ 148 326
= 10132 10133
all 10134
spec 74 5 1624
spec 10135 4035 10136
spec 10131 267 10137
refl 10125
law 10139
subst 10127 10119 9962 10138 10140
+ 1 10122
= 10123 10142
refl 10120
law 10144
subst 10143 10118 5 4695 10145
subst 10124 10125 9963 10141 10146
* 17 304
+ 10121 70
= 10148 10149
spec 10135 51 10136
spec 10150 10073 10151
subst 10117 10120 9963 10147 10152
refl 10114
law 10154
subst 10116 10108 9963 10153 10155
+ 1 10111
= 10112 10157
= 10110 1
* 1 10073
+ 52 10160
* 5 10077
+ 10118 10162
= 10163 1
+ 1 10160
+ 5 10162
= 10166 8
* 5 10128
+ 9969 59
= 10168 10169
spec 74 1 1624
spec 73 4035 10171
spec 10170 267 10172
refl 10165
law 10174
subst 10167 10160 10081 10173 10175
+ 1 10162
= 10163 10177
spec 53 1 1624
refl 10161
law 10180
subst 10178 52 1 10179 10181
subst 10164 10165 10082 10176 10182
* 5 304
+ 10118 59
= 10184 10185
spec 73 51 10171
spec 10186 10073 10187
subst 10159 10161 10082 10183 10188
refl 10109
law 10190
subst 10158 10107 10082 10189 10191
subst 10113 10114 10083 10156 10192
* 10076 1
+ 59 70
= 10194 10195
spec 80 1 1624
spec 79 5 10197
spec 10196 10074 10198
subst 10080 10109 10083 10193 10199
subst 10080 10083 9966 10106 10200
* 13 8130
* 10076 8161
= 10203 10194
= 8161 1
+ 10073 51
+ 10077 51
= 10207 1
+ 51 267
+ 4035 10209
+ 9968 304
+ 51 10128
= 10211 10212
+ 10007 8
+ 10007 1
+ 5 10215
= 10214 10216
all 10217
spec 34 4035 1624
spec 10218 51 10219
spec 10213 267 10220
+ 4035 5044
+ 584 51
+ 9968 10223
= 10224 10128
+ 1 584
= 1488 10226
spec 15 267 1624
spec 10227 51 10228
refl 10222
law 10230
subst 10225 5044 10209 10229 10231
+ 10077 1
+ 9968 1488
= 10233 10234
+ 10007 5
+ 10236 1
= 10237 10214
all 10238
spec 23 4035 1624
spec 10239 267 10240
spec 10235 51 10241
subst 10208 10222 10210 10232 10242
subst 10208 10210 10074 10221 10243
s 10073
= 1 10207
+ 10073 0
s 10247
+ 10077 0
s 10249
= 10250 193
add0 10073
law 10252
refl 10248
law 10254
subst 10251 10247 10073 10253 10255
addS 10073 0
law 10257
subst 10208 10248 10245 10256 10258
refl 10206
law 10260
subst 10246 10206 10245 10259 10261
= 8161 193
= 8160 1
* 5030 267
* 10209 584
= 10266 1
+ 267 4035
spec 10227 4035 10228
+ 9601 4035
* 51 584
+ 10271 9968
+ 1 9968
= 10272 10273
spec 56 267 1624
refl 10270
law 10276
subst 10274 9601 267 10275 10277
* 10209 1
+ 55 1268
= 10279 10280
+ 51 5
* 10282 1
+ 55 59
= 10283 10284
all 10285
spec 80 51 1624
spec 10286 127 10287
spec 10281 267 10288
subst 10267 10270 10268 10278 10289
subst 10267 10268 10073 10269 10290
= 8160 4781
= 635 1
= 1 5044
= 5044 1
+ 127 0
s 10296
= 4603 193
add0 127
law 10299
refl 10297
law 10301
subst 10298 10296 127 10300 10302
addS 127 0
law 10304
subst 10295 10297 633 10303 10305
refl 5042
law 10307
subst 10294 5042 633 10306 10308
subst 10293 5042 5030 5047 10309
refl 8129
law 10311
subst 10292 633 5030 10310 10312
subst 10264 10265 10073 10291 10313
refl 8130
law 10315
subst 10263 8129 10073 10314 10316
subst 10205 10245 10206 10262 10317
subst 10205 10206 10074 10244 10318
refl 10202
law 10320
subst 10204 8130 10074 10319 10321
= 9931 8166
spec 9457 1 9458
refl 9927
law 10325
subst 10323 8 13 10324 10326
subst 10072 10202 10075 10322 10327
subst 10072 10075 9966 10201 10328
refl 9928
law 10330
subst 10071 9927 9966 10329 10331
subst 9961 9967 9959 10070 10332
subst 9960 9928 9959 10333 10331
+ 9956 10082
+ 5540 127
+ 9970 10336
+ 17 10337
+ 10338 10085
= 10339 1
+ 4026 9955
+ 9952 10341
+ 1 10342
+ 5 10343
+ 922 10337
+ 9969 10345
+ 5 10346
+ 17 10347
= 10348 1
+ 5 10342
+ 1 10350
+ 17 10346
+ 5 10352
= 10353 8
= 10352 1
+ 5 10341
+ 9952 10356
+ 17 10345
+ 9969 10358
= 10359 9988
+ 17 9995
+ 922 25
= 10361 10362
+ 5 113
= 10023 10364
all 10365
spec 34 5 1624
spec 10366 4026 10367
spec 10363 9955 10368
refl 10357
law 10370
subst 10360 10356 9957 10369 10371
+ 17 9988
+ 9969 25
= 10373 10374
spec 10366 9952 10367
spec 10375 10341 10376
subst 10355 10357 9958 10372 10377
refl 10351
law 10379
subst 10354 10350 9958 10378 10380
spec 10366 1 10367
spec 32 10342 10382
subst 10349 10351 9959 10381 10383
+ 9955 10082
+ 5 10385
+ 10337 10085
+ 17 10387
= 10388 25
= 10387 1
+ 4026 9954
+ 9952 10391
+ 1 10392
+ 9953 10393
+ 922 10336
+ 9969 10395
+ 5 10396
+ 9970 10397
= 10398 1
+ 9953 10392
+ 1 10400
+ 9970 10396
+ 5 10402
= 10403 8
= 10402 1
+ 9953 10391
+ 9952 10406
+ 9970 10395
+ 9969 10408
= 10409 9988
+ 9970 9995
+ 9970 1
+ 922 10412
= 10411 10413
+ 10008 1
+ 5 10415
= 10011 10416
all 10417
spec 34 9953 1624
spec 10418 4026 10419
spec 10414 9954 10420
refl 10407
law 10422
subst 10410 10406 10341 10421 10423
+ 9970 9988
+ 9969 10412
= 10425 10426
spec 10418 9952 10419
spec 10427 10391 10428
subst 10405 10407 10342 10424 10429
refl 10401
law 10431
subst 10404 10400 10342 10430 10432
+ 9970 8
+ 5 10412
= 10434 10435
spec 10418 1 10419
spec 10436 10392 10437
subst 10399 10401 10343 10433 10438
+ 9954 10082
+ 9953 10440
+ 10336 10085
+ 9970 10442
= 10443 10412
= 10442 1
+ 4026 112
+ 9952 10446
+ 1 10447
+ 268 10448
+ 922 127
+ 9969 10450
+ 5 10451
+ 5540 10452
= 10453 1
+ 268 10447
+ 1 10455
+ 5540 10451
+ 5 10457
= 10458 8
= 10457 1
+ 268 10446
+ 9952 10461
+ 5540 10450
+ 9969 10463
= 10464 9988
+ 5540 9995
+ 922 10004
= 10466 10467
+ 6360 8
+ 6360 1
+ 5 10470
= 10469 10471
all 10472
spec 34 268 1624
spec 10473 4026 10474
spec 10468 112 10475
refl 10462
law 10477
subst 10465 10461 10391 10476 10478
+ 5540 9988
+ 9969 10004
= 10480 10481
spec 10473 9952 10474
spec 10482 10446 10483
subst 10460 10462 10392 10479 10484
refl 10456
law 10486
subst 10459 10455 10392 10485 10487
+ 5540 8
+ 5 10004
= 10489 10490
spec 10473 1 10474
spec 10491 10447 10492
subst 10454 10456 10393 10488 10493
+ 112 10082
+ 268 10495
+ 127 10085
+ 5540 10497
= 10498 10004
= 10497 1
+ 112 10081
+ 1 10501
+ 127 10084
+ 5 10503
= 10504 8
= 10503 1
+ 112 4026
+ 9952 10507
+ 127 922
+ 9969 10509
= 10510 9988
= 128 8895
spec 15 112 1624
spec 10512 4026 10513
refl 10508
law 10515
subst 10511 10507 10446 10514 10516
+ 127 9988
+ 9969 128
= 10518 10519
+ 267 8
+ 5 1329
= 10521 10522
all 10523
spec 34 112 1624
spec 10524 9952 10525
spec 10520 4026 10526
subst 10506 10508 10447 10517 10527
refl 10502
law 10529
subst 10505 10501 10447 10528 10530
spec 10524 1 10525
spec 5037 10081 10532
subst 10500 10502 10448 10531 10533
refl 10496
law 10535
subst 10499 10495 10448 10534 10536
+ 10336 1
+ 5540 128
= 10538 10539
+ 6360 5
+ 10541 1
= 10542 10469
all 10543
spec 23 268 1624
spec 10544 112 10545
spec 10540 10082 10546
subst 10445 10496 10449 10537 10547
subst 10445 10449 10393 10494 10548
refl 10441
law 10550
subst 10444 10440 10393 10549 10551
+ 10337 1
+ 9970 10538
= 10553 10554
spec 10013 9954 10014
spec 10555 10082 10556
subst 10390 10441 10394 10552 10557
subst 10390 10394 10343 10439 10558
refl 10386
law 10560
subst 10389 10385 10343 10559 10561
+ 10338 1
+ 17 10553
= 10563 10564
spec 10025 9955 10026
spec 10565 10082 10566
subst 10340 10386 10344 10562 10567
subst 10340 10344 9959 10384 10568
+ 9956 8721
+ 10338 9944
= 10571 10563
= 9944 1
* 10074 1
* 10078 5
= 10575 1
* 10073 1
+ 55 10577
* 10077 5
+ 233 10579
= 10580 1
+ 1 10577
+ 5 10579
= 10583 8
= 10579 1
+ 4085 1268
* 9968 5
+ 10587 6283
= 10588 1
+ 9952 1268
+ 9969 6283
= 10591 9988
= 1539 4781
spec 66 267 1624
spec 10593 1 10594
refl 10590
law 10596
subst 10592 1268 4026 10595 10597
+ 1 6283
= 10588 10599
= 10587 1
* 127 4026
* 267 922
= 10603 1
* 1871 267
* 268 1
* 5 1268
= 10606 10607
spec 85 127 4911
spec 10608 267 10609
* 1413 267
* 4066 584
= 10612 4781
spec 4027 1 4028
refl 10611
law 10615
subst 10613 1413 1871 10614 10616
= 1 10612
spec 6287 1 6288
spec 4069 267 10619
subst 10618 10611 10602 10620 10616
subst 10604 10611 10605 10617 10621
subst 10604 10605 9952 10610 10622
* 267 6283
= 10624 1268
refl 4086
law 10626
subst 10625 1268 4026 10595 10627
* 9968 1
* 267 1539
= 10629 10630
spec 6287 267 6288
spec 10631 1 10632
subst 10601 4086 10602 10628 10633
subst 10601 10602 9952 10623 10634
refl 10586
law 10636
subst 10600 4085 9952 10635 10637
subst 10589 10590 10081 10598 10638
* 10077 1
+ 10629 1539
= 10640 10641
* 10236 1
* 10007 1
+ 10644 59
= 10643 10645
all 10646
spec 80 4035 1624
spec 10647 267 10648
spec 10642 1 10649
subst 10585 10586 10081 10639 10650
refl 10582
law 10652
subst 10584 10577 10081 10651 10653
+ 1 10579
= 10580 10655
spec 56 1 1624
refl 10578
law 10658
subst 10656 55 1 10657 10659
subst 10581 10582 10082 10654 10660
* 10078 1
+ 55 10640
= 10662 10663
spec 10286 10073 10287
spec 10664 1 10665
subst 10576 10578 10082 10661 10666
= 9944 64
subst 10668 8130 10074 10319 9947
subst 10573 10574 10082 10667 10669
refl 10570
law 10671
subst 10572 8721 10082 10670 10672
+ 1 9944
= 9950 10674
= 9941 1
= 9941 8895
= 9940 1
= 9940 70
refl 9934
law 10680
subst 10679 8130 10074 10319 10681
subst 10678 10108 9963 10153 10682
refl 9935
law 10684
subst 10677 9934 9963 10683 10685
subst 10676 9991 9956 10029 10686
+ 9935 8721
refl 10688
law 10689
subst 10675 9935 9956 10687 10690
subst 9951 10570 10335 10673 10691
subst 9951 10335 9959 10569 10692
subst 9951 9959 9928 10334 10693
subst 9943 8721 17 9949 10694
subst 9933 9935 584 9939 10695
mp 9929 9930 10696
intro 10697
mp 9926 1624 10698
intro 10699
gen 10700
mp 9920 1624 10701
intro 10702
dne 10703
mp 9917 1624 10704
intro 10705
gen 10706
mp 537 9912 10707
intro 10708
dne 10709
mp 551 9906 10710
intro 10711
intro 10712
intro 10713
gen 10714
gen 10715
gen 10716
gen 10717
gen 10718
mp 561 9899 10719
intro 10720
+ 4020 17
* 738 10722
+ 112 10723
= 10724 1
* 1 4043
* 1 3384
* 112 112
* 17 10728
* 1 10729
+ 17 3384
+ 5 10731
+ 10730 10732
+ 10727 10733
+ 10726 10734
+ 64 10735
* 5 10722
+ 10737 112
* 10738 633
+ 10739 17
= 1 10740
= 10740 1
+ 10730 10731
+ 10727 10743
+ 10726 10744
+ 64 10745
+ 10746 5
* 5 4022
* 127 127
* 112 10749
* 5 10750
+ 112 4031
+ 10751 10752
+ 4032 10753
+ 10748 10754
+ 3151 10755
+ 10756 17
= 10757 1
+ 10745 5
+ 64 10759
+ 10755 17
+ 3151 10761
+ 3151 1
= 10762 10763
= 10761 1
+ 10744 5
+ 10726 10766
+ 10754 17
+ 10748 10768
+ 10748 1
= 10769 10770
= 10768 1
+ 10743 5
+ 10727 10773
+ 10753 17
+ 4032 10775
+ 4032 1
= 10776 10777
= 10775 1
+ 10731 5
+ 10730 10780
+ 10752 17
+ 10751 10782
+ 10751 1
= 10783 10784
= 10782 1
+ 5 3384
+ 17 10787
+ 112 25
+ 17 113
= 10789 10790
spec 5038 5 5039
spec 10791 3384 10792
+ 3384 5
+ 17 10794
+ 4031 17
+ 112 10796
= 10797 113
+ 4031 1
+ 1 4031
= 10799 10800
spec 15 3384 1624
spec 10801 5 10802
refl 10795
law 10804
subst 10798 10794 10787 10803 10805
+ 10752 1
+ 112 10799
= 10807 10808
spec 5057 3384 5058
spec 10809 5 10810
subst 10786 10795 10788 10806 10811
subst 10786 10788 10732 10793 10812
refl 10781
law 10814
subst 10785 10780 10732 10813 10815
+ 10753 1
+ 10751 10807
= 10817 10818
* 267 267
* 127 10820
* 17 10821
+ 10822 5
+ 10823 1
+ 10822 8
= 10824 10825
all 10826
spec 23 10730 1624
spec 10827 10731 10828
spec 10819 5 10829
subst 10779 10781 10733 10816 10830
refl 10774
law 10832
subst 10778 10773 10733 10831 10833
+ 10754 1
+ 4032 10817
= 10835 10836
* 17 4035
+ 10838 5
+ 10839 1
+ 10838 8
= 10840 10841
all 10842
spec 23 10727 1624
spec 10843 10743 10844
spec 10837 5 10845
subst 10772 10774 10734 10834 10846
refl 10767
law 10848
subst 10771 10766 10734 10847 10849
+ 10755 1
+ 10748 10835
= 10851 10852
* 17 869
+ 10854 5
+ 10855 1
+ 10854 8
= 10856 10857
all 10858
spec 23 10726 1624
spec 10859 10744 10860
spec 10853 5 10861
subst 10765 10767 10735 10850 10862
refl 10760
law 10864
subst 10764 10759 10735 10863 10865
+ 10756 1
+ 3151 10851
= 10867 10868
+ 10794 1
+ 3384 8
= 10870 10871
all 10872
spec 23 64 1624
spec 10873 10745 10874
spec 10869 5 10875
subst 10758 10760 10736 10866 10876
= 10740 42
= 10739 1
+ 10727 17
+ 64 10880
* 10881 4974
+ 4032 112
+ 3151 10883
* 10884 5030
= 10885 1
+ 64 10726
+ 10887 10744
+ 3151 10748
+ 10889 1
+ 3151 10770
= 10890 10891
spec 10873 10726 10874
spec 10892 10744 10893
* 64 4974
* 10880 4974
+ 10895 10896
* 3151 5030
* 10883 5030
+ 10898 10899
= 10900 1
+ 10887 10896
+ 10889 10899
= 10903 10890
= 10899 1
+ 10727 10730
+ 10906 10731
+ 4032 10751
+ 10908 1
+ 4032 10784
= 10909 10910
spec 10843 10730 10844
spec 10911 10731 10912
* 10727 4974
* 17 4974
+ 10914 10915
* 4032 5030
* 112 5030
+ 10917 10918
= 10919 1
+ 10906 10915
+ 10908 10918
= 10922 10909
= 10918 1
+ 10121 3384
* 112 51
+ 10926 4031
= 10927 10800
spec 53 17 1624
refl 10925
law 10930
subst 10928 10121 17 10929 10931
* 112 304
+ 10926 326
= 10933 10934
* 127 8
+ 3399 1413
= 10936 10937
all 10938
spec 74 17 1624
spec 10939 51 10940
spec 10935 112 10941
subst 10924 10925 10731 10932 10942
refl 10921
law 10944
subst 10923 10915 10731 10943 10945
+ 1 10918
= 10919 10947
= 10917 1
* 10727 51
* 10727 112
+ 10950 10951
* 4032 51
* 4032 127
+ 10953 10954
= 10955 1
+ 10727 10951
+ 4032 10954
= 10958 10777
= 10954 1
* 3384 112
* 1 10961
* 4031 127
* 5 10963
= 10964 59
* 4031 1
* 112 1413
= 10966 10967
all 4922
spec 86 17 1624
spec 10969 112 10970
spec 10968 112 10971
refl 10962
law 10973
subst 10965 10961 10729 10972 10974
* 4032 1
* 5 10966
= 10976 10977
spec 85 3384 4911
spec 10978 112 10979
subst 10960 10962 10730 10975 10980
refl 10957
law 10982
subst 10959 10951 10730 10981 10983
+ 1 10954
= 10955 10985
spec 53 10727 1624
refl 10952
law 10988
subst 10986 10950 10727 10987 10989
subst 10956 10957 10906 10984 10990
* 4032 304
+ 10953 10976
= 10992 10993
* 10838 8
* 10838 5
* 10838 1
+ 10996 10997
= 10995 10998
all 10999
spec 74 10727 1624
spec 11000 51 11001
spec 10994 112 11002
subst 10949 10952 10906 10991 11003
refl 10916
law 11005
subst 10948 10914 10906 11004 11006
subst 10920 10921 10907 10946 11007
* 10883 1
+ 10976 326
= 11009 11010
* 10839 1
+ 10997 59
= 11012 11013
all 11014
spec 80 10727 1624
spec 11015 17 11016
spec 11011 4974 11017
subst 10905 10916 10907 11008 11018
subst 10905 10907 10744 10913 11019
refl 10902
law 11021
subst 10904 10896 10744 11020 11022
+ 1 10899
= 10900 11024
= 10898 1
* 64 51
* 64 112
+ 11027 11028
* 3151 51
* 3151 127
+ 11030 11031
= 11032 1
+ 64 11028
+ 3151 11031
= 11035 10763
* 3151 1
* 5 70
= 11037 11038
spec 85 5 4911
spec 11039 112 11040
refl 11034
law 11042
subst 11036 11028 10726 11041 11043
+ 1 11031
= 11032 11045
spec 53 64 1624
refl 11029
law 11048
subst 11046 11027 64 11047 11049
subst 11033 11034 10887 11044 11050
* 3151 304
+ 11030 11037
= 11052 11053
* 3384 8
* 3384 5
* 3384 1
+ 11056 11057
= 11055 11058
all 11059
spec 74 64 1624
spec 11060 51 11061
spec 11054 112 11062
subst 11026 11029 10887 11051 11063
refl 10897
law 11065
subst 11025 10895 10887 11064 11066
subst 10901 10902 10888 11023 11067
* 10884 1
+ 11037 11009
= 11069 11070
* 10794 1
+ 11057 59
= 11072 11073
all 11074
spec 80 64 1624
spec 11075 10880 11076
spec 11071 4974 11077
subst 10886 10897 10888 11068 11078
subst 10886 10888 10746 10894 11079
* 10881 371
* 10884 633
= 11082 11069
= 633 1
spec 10512 51 10513
= 1 5042
= 5042 1
= 10297 193
add0 112
law 11089
refl 5009
law 11091
subst 11088 4728 112 11090 11092
addS 112 0
law 11094
subst 11087 5009 371 11093 11095
refl 5005
law 11097
subst 11086 5005 371 11096 11098
subst 11084 5005 4974 11085 11099
refl 11081
law 11101
subst 11083 371 4974 11100 11102
* 1 633
= 10739 11104
= 10738 1
+ 64 10727
+ 11107 17
+ 3151 4032
+ 11109 1
+ 3151 10777
= 11110 11111
spec 10873 10727 10874
spec 11112 17 11113
= 10738 5001
= 10737 1
* 1 10787
* 5 25
+ 3151 59
= 11118 11119
spec 73 5 10171
spec 11120 3384 11121
= 10737 59
= 10722 1
= 10722 42
spec 4057 17 4058
refl 517
law 11127
subst 11125 421 3384 11126 11128
subst 11124 10794 10787 10803 11129
refl 520
law 11131
subst 11123 517 10787 11130 11132
subst 11116 11117 11107 11122 11133
refl 521
law 11135
subst 11115 520 11107 11134 11136
subst 11106 11108 10881 11114 11137
refl 522
law 11139
subst 11105 521 10881 11138 11140
subst 10879 11081 10882 11103 11141
subst 10879 10882 10746 11080 11142
refl 523
law 11144
subst 10878 522 10746 11143 11145
subst 10742 10747 10736 10877 11146
subst 10741 523 10736 11147 11145
+ 10730 10787
+ 10727 11149
+ 10726 11150
+ 64 11151
+ 17 11152
+ 17 4031
+ 10751 11154
+ 4032 11155
+ 10748 11156
+ 3151 11157
+ 112 11158
= 11159 1
+ 17 11151
+ 64 11161
+ 112 11157
+ 3151 11163
= 11164 10763
= 11163 1
+ 17 11150
+ 10726 11167
+ 112 11156
+ 10748 11169
= 11170 10770
= 11169 1
+ 17 11149
+ 10727 11173
+ 112 11155
+ 4032 11175
= 11176 10777
= 11175 1
+ 10730 10788
+ 112 11154
+ 10751 11180
= 11181 10784
refl 11179
law 11183
subst 11182 10788 10732 10793 11184
+ 112 10784
+ 10751 113
= 11186 11187
spec 5038 10730 5039
spec 11188 10787 11189
subst 11178 11179 10733 11185 11190
refl 11174
law 11192
subst 11177 11173 10733 11191 11193
+ 112 10777
+ 4032 113
= 11195 11196
spec 5038 10727 5039
spec 11197 11149 11198
subst 11172 11174 10734 11194 11199
refl 11168
law 11201
subst 11171 11167 10734 11200 11202
+ 112 10770
+ 10748 113
= 11204 11205
spec 5038 10726 5039
spec 11206 11150 11207
subst 11166 11168 10735 11203 11208
refl 11162
law 11210
subst 11165 11161 10735 11209 11211
+ 112 10763
+ 3151 113
= 11213 11214
spec 5038 64 5039
spec 11215 11151 11216
subst 11160 11162 10736 11212 11217
= 10724 113
= 10723 1
+ 1 1043
+ 51 11221
* 11222 10787
+ 5 4038
+ 51 11224
* 11225 11154
= 11226 1
+ 10726 10906
+ 64 11228
+ 10787 11229
+ 10748 10908
+ 3151 11231
+ 11154 11232
= 11233 1
+ 10730 3384
+ 10727 11235
+ 10726 11236
+ 64 11237
+ 5 11238
+ 10751 4031
+ 4032 11240
+ 10748 11241
+ 3151 11242
+ 17 11243
= 11244 1
+ 5 11237
+ 64 11246
+ 17 11242
+ 3151 11248
= 11249 10763
= 11248 1
+ 5 11236
+ 10726 11252
+ 17 11241
+ 10748 11254
= 11255 10770
= 11254 1
+ 5 11235
+ 10727 11258
+ 17 11240
+ 4032 11260
= 11261 10777
+ 17 10784
+ 10751 25
= 11263 11264
spec 10366 10730 10367
spec 11265 3384 11266
refl 11259
law 11268
subst 11262 11258 11149 11267 11269
+ 17 10777
+ 4032 25
= 11271 11272
spec 10366 10727 10367
spec 11273 11235 11274
subst 11257 11259 11150 11270 11275
refl 11253
law 11277
subst 11256 11252 11150 11276 11278
+ 17 10770
+ 10748 25
= 11280 11281
spec 10366 10726 10367
spec 11282 11236 11283
subst 11251 11253 11151 11279 11284
refl 11247
law 11286
subst 11250 11246 11151 11285 11287
+ 17 10763
+ 3151 25
= 11289 11290
spec 10366 64 10367
spec 11291 11237 11292
subst 11245 11247 11152 11288 11293
+ 3384 11229
+ 5 11295
+ 4031 11232
+ 17 11297
= 11298 25
= 11297 1
+ 3384 11228
+ 64 11301
+ 4031 11231
+ 3151 11303
= 11304 10763
= 11303 1
+ 3384 10906
+ 10726 11307
+ 4031 10908
+ 10748 11309
= 11310 10770
= 11309 1
+ 3384 10730
+ 10727 11313
+ 4031 10751
+ 4032 11315
= 11316 10777
spec 10801 10730 10802
refl 11314
law 11319
subst 11317 11313 11235 11318 11320
+ 4031 10777
+ 4032 10799
= 11322 11323
+ 4035 8
+ 4035 1
+ 5 11326
= 11325 11327
all 11328
spec 34 3384 1624
spec 11329 10727 11330
spec 11324 10730 11331
subst 11312 11314 11236 11321 11332
refl 11308
law 11334
subst 11311 11307 11236 11333 11335
+ 4031 10770
+ 10748 10799
= 11337 11338
spec 11329 10726 11330
spec 11339 10906 11340
subst 11306 11308 11237 11336 11341
refl 11302
law 11343
subst 11305 11301 11237 11342 11344
+ 4031 10763
+ 3151 10799
= 11346 11347
spec 11329 64 11330
spec 11348 11228 11349
subst 11300 11302 11238 11345 11350
refl 11296
law 11352
subst 11299 11295 11238 11351 11353
+ 11154 1
+ 17 10799
= 11355 11356
spec 10025 3384 10026
spec 11357 11229 11358
subst 11234 11296 11239 11354 11359
subst 11234 11239 11152 11294 11360
* 51 10787
* 11221 10787
+ 11362 11363
* 51 11154
* 11224 11154
+ 11365 11366
= 11367 1
+ 10787 11363
+ 11154 11366
= 11370 11355
= 11366 1
+ 10726 10730
+ 11107 11373
+ 10748 10751
+ 11109 11375
= 11376 1
+ 10727 11373
+ 64 11378
+ 4032 11375
+ 3151 11380
= 11381 10763
+ 4032 10770
+ 10748 10777
= 11383 11384
+ 10838 1
+ 5 11386
= 10841 11387
all 11388
spec 34 10727 1624
spec 11389 10726 11390
spec 11385 10730 11391
refl 11379
law 11393
subst 11382 11378 11228 11392 11394
spec 11112 11373 11113
subst 11377 11379 11229 11395 11396
* 1043 10787
+ 11117 11398
* 5 11154
* 4038 11154
+ 11400 11401
= 11402 1
+ 11107 11398
+ 11109 11401
= 11405 11110
= 11401 1
* 1043 5
* 1043 3384
+ 11408 11409
* 4038 17
* 4038 4031
+ 11411 11412
= 11413 1
+ 10726 11409
+ 10748 11412
= 11416 10770
= 11412 1
* 112 3384
* 1 11419
* 127 4031
* 5 11421
= 11422 59
= 11421 1
* 421 112
* 4020 127
= 11426 1871
refl 11425
law 11428
subst 11427 421 3384 11126 11429
= 1 11426
* 4020 1
* 127 326
= 11432 11433
spec 4070 17 4071
spec 11434 112 11435
subst 11431 11425 11419 11436 11429
subst 11424 11425 10961 11430 11437
subst 11424 10961 10729 10972 11438
refl 11420
law 11440
subst 11423 11419 10729 11439 11441
spec 4910 3384 4912
subst 11418 11420 10730 11442 11443
refl 11415
law 11445
subst 11417 11409 10730 11444 11446
+ 1 11412
= 11413 11448
= 11411 1
* 1 148
* 5 146
= 11452 59
refl 11451
law 11454
subst 11453 148 4043 4059 11455
spec 4910 5 4912
subst 11450 11451 10726 11456 11457
refl 11410
law 11459
subst 11449 11408 10726 11458 11460
subst 11414 11415 11373 11447 11461
* 4038 25
+ 11411 4908
= 11463 11464
* 4040 8
* 4040 5
* 4040 1
+ 11467 11468
= 11466 11469
all 11470
spec 74 1043 1624
spec 11471 5 11472
spec 11465 3384 11473
subst 11407 11410 11373 11462 11474
refl 11404
law 11476
subst 11406 11398 11373 11475 11477
+ 1 11401
= 11402 11479
refl 11399
law 11481
subst 11480 11117 11107 11122 11482
subst 11403 11404 11374 11478 11483
* 11224 1
+ 59 4908
= 11485 11486
spec 79 1043 10197
spec 11487 10787 11488
subst 11372 11399 11374 11484 11489
subst 11372 11374 11229 11397 11490
refl 11369
law 11492
subst 11371 11363 11229 11491 11493
+ 1 11366
= 11367 11495
= 11365 1
* 51 3384
+ 233 11498
* 51 4031
+ 5750 11500
= 11501 1
+ 5 11498
+ 17 11500
= 11504 25
spec 56 3384 1624
refl 11503
law 11507
subst 11505 11498 3384 11506 11508
+ 1 11500
= 11501 11510
spec 56 5 1624
refl 11499
law 11513
subst 11511 233 5 11512 11514
subst 11502 11503 10787 11509 11515
* 51 25
+ 5750 55
= 11517 11518
* 51 8
+ 233 55
= 11520 11521
all 11522
spec 74 51 1624
spec 11523 5 11524
spec 11519 3384 11525
subst 11497 11499 10787 11516 11526
refl 11364
law 11528
subst 11496 11362 10787 11527 11529
subst 11368 11369 11230 11494 11530
* 11225 1
+ 55 11485
= 11532 11533
spec 10286 11221 10287
spec 11534 10787 11535
subst 11227 11364 11230 11531 11536
subst 11227 11230 11152 11361 11537
* 11222 517
* 11225 10722
= 11540 11532
refl 11539
law 11542
subst 11541 517 10787 11130 11543
* 1 10722
= 10723 11545
= 738 1
+ 11221 51
+ 11224 51
= 11549 1
+ 51 1043
+ 1 11551
+ 5 304
+ 51 8
= 11553 11554
spec 34 1 1624
spec 33 51 11556
spec 11555 1043 11557
+ 1043 51
+ 1 11559
+ 4038 51
+ 5 11561
= 11562 8
+ 4038 1
+ 1 4038
= 11564 11565
spec 15 1043 1624
spec 11566 51 11567
refl 11560
law 11569
subst 11563 11559 11551 11568 11570
+ 11224 1
+ 5 11564
= 11572 11573
spec 22 1043 10067
spec 11574 51 11575
subst 11550 11560 11552 11571 11576
subst 11550 11552 11222 11558 11577
s 11221
= 1 11549
+ 11221 0
s 11581
+ 11224 0
s 11583
= 11584 193
add0 11221
law 11586
refl 11582
law 11588
subst 11585 11581 11221 11587 11589
addS 11221 0
law 11591
subst 11550 11582 11579 11590 11592
refl 11548
law 11594
subst 11580 11548 11579 11593 11595
= 738 193
= 640 1
* 4974 1
* 5030 5
= 11600 1
+ 55 326
+ 233 3399
= 11603 1
+ 1 326
+ 5 3399
= 11606 8
refl 11605
law 11608
subst 11607 326 1043 4915 11609
+ 1 3399
= 11603 11611
refl 11602
law 11613
subst 11612 55 1 10657 11614
subst 11604 11605 11221 11610 11615
* 5030 1
+ 55 1413
= 11617 11618
spec 10286 112 10287
spec 11619 1 11620
subst 11601 11602 11221 11616 11621
= 640 64
refl 376
law 11624
subst 11623 371 4974 11100 11625
subst 11598 11599 11221 11622 11626
refl 516
law 11628
subst 11597 376 11221 11627 11629
subst 11547 11579 11548 11596 11630
subst 11547 11548 11222 11578 11631
refl 518
law 11633
subst 11546 516 11222 11632 11634
subst 11220 11539 11223 11544 11635
subst 11220 11223 11152 11538 11636
refl 519
law 11638
subst 11219 518 11152 11637 11639
subst 10725 11153 10736 11218 11640
subst 10725 10736 523 11148 11641
gen 11642
gen 11643
gen 11644
gen 11645
mp 528 10721 11646
intro 11647
imp 495 9488
all 11649
imp 11650 89
all 11651
imp 11652 89
imp 204 11653
all 11654
spec 11654 1 1624
spec 92 1 1624
mp 92 11656 11657
intro 11658
imp 375 9488
all 11660
imp 11661 89
all 11662
imp 11663 89
imp 451 11664
imp 11654 11665
all 11666
= 7 0
imp 11668 89
all 11669
imp 11670 89
imp 11671 506
all 11672
imp 11673 89
all 11674
imp 11675 89
imp 97 11676
ind 11654
* 6 112
s 11679
* 11680 1
* 253 0
s 11682
= 11681 11683
imp 11684 89
all 11685
imp 11686 89
imp 11671 11687
all 11688
spec 11674 0 1624
spec 181 1 1624
imp 97 186
imp 251 11692
= 737 17
imp 11694 89
all 11695
imp 11696 89
imp 108 5861
imp 11697 11698
all 11699
spec 125 193 1624
spec 11700 0 11701
spec 11693 1 11702
mp 11671 11703 1624
spec 97 1 1624
mp 97 11704 11705
mp 180 11691 11706
intro 11707
dne 11708
intro 11709
gen 11710
mp 11689 11690 11711
intro 11712
intro 11713
mp 11677 11678 11714
spec 8680 5 8681
mp 102 11716 8683
mp 451 11717 1624
mp 204 1624 11718
= 7 633
imp 11720 89
all 11721
imp 11722 89
* 8161 17
s 11724
= 9498 11725
imp 11726 89
all 11727
imp 11728 89
imp 11723 11729
all 11730
imp 11731 89
all 11732
imp 11733 89
* 456 5
= 11735 9694
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
all 11740
= 113 112
imp 11742 89
all 11743
imp 11744 89
* 586 5
= 11746 9705
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 9479 11753
imp 9633 11754
imp 8159 11755
imp 8156 11756
imp 7714 2370
imp 317 11758
all 11759
* 757 5
s 9730
= 11761 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 451 11769
imp 8286 11770
imp 11760 11771
imp 8205 11772
all 11773
= 304 591
imp 11775 89
all 11776
imp 11777 89
imp 436 2391
imp 317 11779
all 11780
* 790 5
* 7423 1
s 11783
= 11782 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 451 11791
imp 447 11792
imp 11781 11793
imp 11778 11794
all 11795
all 11796
spec 472 112 1624
spec 11797 17 11798
spec 11774 17 11799
spec 11757 5 11800
mp 432 11801 1624
mp 443 11802 1624
spec 92 17 1624
mp 11745 11803 11804
mp 812 11805 1624
= 7 635
imp 11807 89
all 11808
imp 11809 89
* 9835 17
s 11811
= 9867 11812
imp 11813 89
all 11814
imp 11815 89
imp 11810 11816
all 11817
imp 11818 89
all 11819
imp 11820 89
= 7 861
imp 11822 89
all 11823
imp 11824 89
* 8430 1
* 8461 17
s 11827
= 11826 11828
imp 11829 89
all 11830
imp 11831 89
imp 11825 11832
all 11833
imp 11834 89
all 11835
imp 11836 89
* 127 11812
+ 11838 17
* 9835 11839
s 11840
= 9867 11841
imp 11842 89
all 11843
imp 11844 89
imp 11810 11845
all 11846
* 17 9694
+ 11848 1
spec 11835 11849 1624
* 790 1
= 11851 5
imp 11852 89
all 11853
imp 11854 89
s 9944
* 9547 11856
* 112 11856
+ 11858 5
* 8161 11859
s 11860
= 1 11841
* 9835 1
s 11863
* 127 11864
+ 11865 1
* 9835 11866
s 11867
* 9837 11864
= 11868 11869
* 8461 1
s 11871
* 5 11872
+ 11873 1
* 8461 11874
s 11875
* 8461 5
s 11877
* 11878 11872
= 11876 11879
all 11880
spec 483 8161 1624
spec 11881 112 11882
spec 11870 5 11883
refl 11861
law 11885
subst 11862 11861 11857 11884 11886
= 1 127
imp 11888 89
* 9837 11812
= 9867 11890
imp 11891 89
all 11892
imp 11893 89
* 8461 267
s 11895
= 11851 11896
imp 11897 89
all 11898
imp 11899 89
* 11896 5
= 11851 11901
imp 11902 89
all 11903
imp 11904 89
imp 11900 11905
= 9787 17
imp 11907 89
all 11908
imp 11909 89
= 9787 69
imp 11911 89
all 11912
imp 11913 89
imp 11910 11914
all 11915
* 193 584
s 11917
spec 337 11918 1624
spec 11916 9547 11919
spec 11906 11856 11920
= 7 267
imp 11922 89
all 11923
imp 11924 89
= 11826 11896
imp 11926 89
all 11927
imp 11928 89
imp 9864 11929
spec 11930 1 1624
spec 209 127 9431
spec 340 1 1624
spec 339 127 11933
mp 11810 11934 1624
mp 2333 11932 11935
mp 11889 11936 1624
mp 11925 11931 11937
mp 9871 11921 11938
mp 11894 1624 11939
intro 11940
* 8461 112
s 11942
* 11896 11943
= 11826 11944
imp 11945 89
all 11946
imp 11947 89
subst 4673 1 127 1624 4693
* 861 762
s 11950
* 11951 1
= 11952 5
imp 11953 89
all 11954
imp 11955 89
* 11856 9547
= 1 11890
* 9837 1
* 1 9837
= 11959 11960
spec 66 9547 1624
spec 11961 11856 11962
refl 11857
law 11964
subst 11958 11857 11957 11963 11965
* 7393 1
= 11967 11812
imp 11968 89
all 11969
imp 11970 89
= 11952 11943
imp 11972 89
all 11973
imp 11974 89
* 11943 5
= 11952 11976
imp 11977 89
all 11978
imp 11979 89
imp 11975 11980
* 1281 795
s 11982
* 11983 1
= 11984 17
imp 11985 89
all 11986
imp 11987 89
= 11984 69
imp 11989 89
all 11990
imp 11991 89
imp 11988 11992
all 11993
spec 337 7364 1624
spec 11994 11856 11995
spec 11981 9547 11996
* 7364 17
= 11998 11856
spec 11969 17 1624
mp 11999 12000 1624
intro 12001
mp 11971 11997 12002
subst 11956 11957 11857 11966 12003
subst 11948 127 1 11949 12004
mp 11894 1624 12005
intro 12006
mp 11889 11941 12007
intro 12008
dne 12009
subst 11855 11857 11861 11887 12010
intro 12011
gen 12012
mp 11847 11850 12013
intro 12014
mp 11837 1624 12015
intro 12016
gen 12017
mp 11738 1624 12018
intro 12019
dne 12020
mp 11821 1624 12021
intro 12022
gen 12023
mp 11741 11806 12024
intro 12025
dne 12026
mp 11734 1624 12027
intro 12028
gen 12029
mp 11652 11719 12030
intro 12031
dne 12032
intro 12033
intro 12034
gen 12035
mp 11667 11715 12036
mp 11655 11659 12037
intro 12038
intro 12039
gen 12040
gen 12041
mp 515 11648 12042
intro 12043
s 148
* 17 12045
+ 12046 5
* 112 12047
s 12048
= 12049 1
* 17 17
* 5 12051
* 1 12052
+ 1364 3151
+ 12053 12054
+ 51 12055
s 421
* 12057 12045
= 1 12058
= 12058 1
+ 51 3151
+ 51 1364
* 12061 12062
+ 51 3384
+ 51 4043
* 12064 12065
= 12066 1
+ 12053 3151
+ 12062 12068
* 5 10729
+ 12070 3384
+ 12065 12071
= 12072 1
+ 1364 12068
+ 51 12074
+ 4043 12071
+ 51 12076
= 12077 304
+ 12070 1
+ 4043 12079
+ 4043 1
+ 12070 12081
= 12080 12082
+ 4022 8
+ 4022 1
+ 5 12085
= 12084 12086
all 12087
spec 34 1364 1624
spec 12088 12053 12089
spec 12083 3151 12090
refl 12075
law 12092
subst 12078 12074 12055 12091 12093
+ 12065 1
+ 51 12081
= 12095 12096
+ 10282 1
= 12098 11554
all 12099
spec 23 51 1624
spec 12100 1364 12101
spec 12097 12068 12102
subst 12073 12075 12056 12094 12103
* 51 12062
* 3151 12062
+ 12105 12106
* 51 12065
* 3384 12065
+ 12108 12109
= 12110 1
+ 12062 12106
+ 12065 12109
= 12113 12095
= 12109 1
+ 3151 12053
+ 3384 1
+ 1 3384
= 12117 12118
spec 15 3151 1624
spec 12119 12053 12120
* 3151 1364
+ 11030 12122
* 3384 51
* 3384 4043
+ 12124 12125
= 12126 1
+ 3151 12122
+ 3384 12125
= 12129 12117
= 12125 1
* 1 12051
* 5 12132
* 5 10728
* 17 12134
= 12135 1
* 64 12051
spec 11039 12051 11040
* 59 12051
* 69 10728
* 1 10728
= 12140 12141
= 70 1364
spec 66 5 1624
spec 12143 1 12144
refl 12139
law 12146
subst 12142 59 64 12145 12147
= 1 12140
spec 4051 1 4052
spec 84 12051 12150
subst 12149 12139 12133 12151 12147
subst 12136 12139 12137 12148 12152
subst 12136 12137 12053 12138 12153
* 17 1364
* 5 12155
* 112 4043
* 17 12157
= 12158 70
= 12157 1
* 1364 17
* 4043 1
* 5 326
= 12162 12163
spec 85 17 4911
spec 12164 17 12165
* 70 17
* 148 112
= 12168 1043
= 326 1043
spec 66 17 1624
spec 12170 1 12171
refl 12167
law 12173
subst 12169 70 1364 12172 12174
= 1 12168
spec 10969 1 10970
spec 4050 17 12177
subst 12176 12167 12155 12178 12174
subst 12160 12167 12161 12175 12179
subst 12160 12161 12132 12166 12180
refl 12156
law 12182
subst 12159 12155 12132 12181 12183
* 17 326
= 11057 12185
spec 4051 17 4052
spec 12186 1364 12187
subst 12131 12156 12133 12184 12188
subst 12131 12133 12053 12154 12189
refl 12128
law 12191
subst 12130 12122 12053 12190 12192
+ 1 12125
= 12126 12194
spec 53 3151 1624
refl 12123
law 12197
subst 12195 11030 3151 12196 12198
subst 12127 12128 12116 12193 12199
* 3384 304
+ 12124 11057
= 12201 12202
* 4031 8
+ 4034 10966
= 12204 12205
all 12206
spec 74 3151 1624
spec 12207 51 12208
spec 12203 1364 12209
subst 12115 12123 12116 12200 12210
subst 12115 12116 12068 12121 12211
refl 12112
law 12213
subst 12114 12106 12068 12212 12214
+ 1 12109
= 12110 12216
= 12108 1
* 51 51
* 51 1364
+ 12219 12220
* 51 4043
+ 12219 12222
= 12223 1
+ 51 12220
+ 51 12222
= 12226 304
spec 56 1364 1624
refl 12225
law 12229
subst 12227 12220 1364 12228 12230
+ 1 12222
= 12223 12232
spec 56 51 1624
refl 12221
law 12235
subst 12233 12219 51 12234 12236
subst 12224 12225 12062 12231 12237
* 51 304
+ 12219 55
= 12239 12240
spec 11523 51 11524
spec 12241 1364 12242
subst 12218 12221 12062 12238 12243
refl 12107
law 12245
subst 12217 12105 12062 12244 12246
subst 12111 12112 12069 12215 12247
* 12064 1
+ 55 11057
= 12249 12250
spec 10286 3151 10287
spec 12251 12062 12252
subst 12067 12107 12069 12248 12253
subst 12067 12069 12056 12104 12254
* 12061 474
* 12064 12045
= 12257 12249
= 12045 1
+ 1364 51
+ 1 4043
= 12081 12261
spec 15 1364 1624
spec 12262 51 12263
s 1364
+ 4043 51
= 1 12266
= 12266 1
+ 1364 0
s 12269
+ 4043 0
s 12271
= 12272 193
add0 1364
law 12274
refl 12270
law 12276
subst 12273 12269 1364 12275 12277
addS 1364 0
law 12279
subst 12268 12270 12265 12278 12280
refl 12260
law 12282
subst 12267 12260 12265 12281 12283
= 12045 193
refl 474
law 12286
subst 12285 70 1364 12172 12287
subst 12259 12265 12260 12284 12288
subst 12259 12260 12062 12264 12289
refl 12256
law 12291
subst 12258 474 12062 12290 12292
* 1 12045
= 12058 12294
= 12057 1
+ 3151 51
spec 12119 51 12120
s 3151
+ 3384 51
= 1 12300
= 12300 1
+ 3151 0
s 12303
+ 3384 0
s 12305
= 12306 193
add0 3151
law 12308
refl 12304
law 12310
subst 12307 12303 3151 12309 12311
addS 3151 0
law 12313
subst 12302 12304 12299 12312 12314
refl 12297
law 12316
subst 12301 12297 12299 12315 12317
= 12057 193
spec 12170 5 12171
refl 479
law 12321
subst 12319 69 3151 12320 12322
subst 12296 12299 12297 12318 12323
subst 12296 12297 12061 12298 12324
refl 480
law 12326
subst 12295 479 12061 12325 12327
subst 12060 12256 12063 12293 12328
subst 12060 12063 12056 12255 12329
subst 12059 480 12056 12330 12327
+ 12055 51
+ 4043 3384
+ 12070 12333
+ 12334 51
= 12335 1
+ 51 12054
+ 12053 12337
+ 12070 304
+ 51 12079
= 12339 12340
* 17 10750
+ 12342 8
+ 12342 1
+ 5 12344
= 12343 12345
all 12346
spec 34 12053 1624
spec 12347 51 12348
spec 12341 12054 12349
+ 12054 51
+ 12053 12351
+ 12333 51
+ 12070 12353
= 12354 12079
= 12353 1
+ 1364 12061
+ 4043 304
= 12358 12096
spec 12088 51 12089
spec 12359 3151 12360
+ 1364 12297
+ 4043 12300
= 12363 12081
refl 12362
law 12365
subst 12364 12297 12061 12298 12366
+ 12333 1
+ 4043 12117
= 12368 12369
+ 4022 5
+ 12371 1
= 12372 12084
all 12373
spec 23 1364 1624
spec 12374 3151 12375
spec 12370 51 12376
subst 12356 12362 12357 12367 12377
subst 12356 12357 12337 12361 12378
refl 12352
law 12380
subst 12355 12351 12337 12379 12381
+ 12334 1
+ 12070 12368
= 12383 12384
+ 12342 5
+ 12386 1
= 12387 12343
all 12388
spec 23 12053 1624
spec 12389 12054 12390
spec 12385 51 12391
subst 12336 12352 12338 12382 12392
subst 12336 12338 12056 12350 12393
s 12055
= 1 12335
+ 12055 0
s 12397
+ 12334 0
s 12399
= 12400 193
add0 12055
law 12402
refl 12398
law 12404
subst 12401 12397 12055 12403 12405
addS 12055 0
law 12407
subst 12336 12398 12395 12406 12408
refl 12332
law 12410
subst 12396 12332 12395 12409 12411
= 12049 193
= 12048 1
* 1 3151
+ 12415 5
+ 1 12416
* 17 12417
* 5 3384
+ 12419 17
+ 5 12420
* 112 12421
= 12422 1
* 17 12416
+ 70 12424
* 112 12420
+ 148 12426
= 12427 1
+ 1364 12424
+ 4043 12426
= 12430 12081
= 12426 1
* 17 12415
+ 12433 69
* 112 12419
+ 12435 421
= 12436 1
+ 12053 69
+ 12070 421
= 12439 12079
refl 12438
law 12441
subst 12440 69 3151 12320 12442
+ 1 421
= 12436 12444
= 12435 1
* 17 3151
* 1 12447
* 5 11419
= 12449 59
= 11419 1
* 3151 17
spec 12186 17 12187
* 69 17
= 11425 1043
refl 12454
law 12456
subst 12455 69 3151 12320 12457
= 1 11425
* 112 70
= 1220 12460
spec 10969 5 10970
spec 12461 17 12462
subst 12459 12454 12447 12463 12457
subst 12451 12454 12452 12458 12464
subst 12451 12452 12052 12453 12465
refl 12448
law 12467
subst 12450 12447 12052 12466 12468
* 1364 3151
spec 12164 3151 12165
* 70 3151
* 148 3384
= 12473 10727
refl 12472
law 12475
subst 12474 70 1364 12172 12476
= 1 12473
spec 4050 3151 12177
subst 12478 12472 12433 12479 12476
subst 12446 12472 12470 12477 12480
subst 12446 12470 12448 12471 12481
subst 12446 12448 12053 12469 12482
refl 12434
law 12484
subst 12445 12433 12053 12483 12485
subst 12437 12438 12068 12443 12486
+ 12419 1
* 112 12488
+ 12435 326
= 12489 12490
spec 10939 12415 10940
spec 12491 5 12492
subst 12432 12434 12068 12487 12493
refl 12429
law 12495
subst 12431 12424 12068 12494 12496
+ 1 12426
= 12427 12498
refl 12425
law 12500
subst 12499 70 1364 12172 12501
subst 12428 12429 12074 12497 12502
spec 10939 1 10940
spec 10134 12416 12504
subst 12423 12425 12074 12503 12505
subst 12423 12074 12055 12091 12506
= 12048 326
= 12047 1
+ 12416 1
+ 12420 5
= 12511 1
+ 12415 13
+ 12419 8
+ 5 12488
= 12514 12515
* 17 4031
+ 12517 8
+ 12517 1
+ 5 12519
= 12518 12520
all 12521
spec 34 12415 1624
spec 12522 1 12523
spec 12516 5 12524
+ 12415 8
+ 12419 18
= 12527 12488
refl 12526
law 12529
subst 12528 8 13 10324 12530
+ 12420 1
+ 12419 25
= 12532 12533
+ 12517 5
+ 12535 1
= 12536 12518
all 12537
spec 23 12415 1624
spec 12538 5 12539
spec 12534 1 12540
subst 12512 12526 12513 12531 12541
subst 12512 12513 12417 12525 12542
= 12047 13
= 12046 1
* 5 12062
* 17 12065
= 12547 1
+ 5 12415
spec 9457 12415 9458
* 5 1364
+ 10118 12551
* 17 4043
+ 10121 12553
= 12554 1
+ 5 12551
+ 17 12553
= 12557 25
= 12553 1
* 64 17
spec 11039 17 11040
* 59 17
* 69 112
= 12563 1043
refl 12562
law 12565
subst 12564 59 64 12145 12566
= 1 12563
spec 84 17 12150
subst 12568 12562 12551 12569 12566
subst 12559 12562 12560 12567 12570
subst 12559 12560 12415 12561 12571
refl 12556
law 12573
subst 12558 12551 12415 12572 12574
+ 1 12553
= 12554 12576
refl 12552
law 12578
subst 12577 10118 5 4695 12579
subst 12555 12556 12549 12575 12580
spec 10150 1364 10151
subst 12548 12552 12549 12581 12582
subst 12548 12549 12416 12550 12583
= 12046 70
refl 475
law 12586
subst 12585 474 12062 12290 12587
subst 12545 12546 12416 12584 12588
refl 476
law 12590
subst 12544 475 12416 12589 12591
subst 12509 12510 12417 12543 12592
refl 477
law 12594
subst 12508 476 12417 12593 12595
subst 12414 12418 12055 12507 12596
refl 478
law 12598
subst 12413 477 12055 12597 12599
subst 12050 12395 12332 12412 12600
subst 12050 12332 12056 12394 12601
subst 12050 12056 480 12331 12602
gen 12603
gen 12604
gen 12605
mp 484 12044 12606
intro 12607
* 6740 5
* 7364 1
s 12610
= 12609 12611
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
= 58 267
imp 12619 89
all 12620
spec 8158 193 1624
spec 308 1 1624
mp 308 12622 12623
= 113 127
imp 12625 89
all 12626
imp 12627 89
imp 707 186
imp 8009 12629
spec 11700 17 11701
spec 12630 112 12631
+ 193 5
= 12633 17
spec 493 5 1624
+ 6 17
= 12636 1
+ 51 13
+ 168 5
= 1 12639
= 12639 1
+ 4972 5
= 12642 1
+ 51 18
= 12644 304
refl 11554
law 12646
subst 12645 8 13 10324 12647
+ 4972 1
+ 51 25
= 12649 12650
spec 12100 5 12101
spec 12651 1 12652
subst 12643 11554 12638 12648 12653
= 12639 13
= 168 1
+ 5 51
spec 9457 51 9458
= 1 5000
= 5000 1
+ 5 0
s 12661
= 5008 193
add0 5
law 12664
refl 12662
law 12666
subst 12663 12661 5 12665 12667
addS 5 0
law 12669
subst 12660 12662 6 12668 12670
refl 12657
law 12672
subst 12659 12657 6 12671 12673
subst 12656 12657 10282 12658 12674
refl 7
law 12676
subst 12655 6 10282 12675 12677
subst 12641 12098 12638 12654 12678
subst 12640 7 12638 12679 12677
+ 304 5
spec 12100 1 12101
spec 12099 5 12682
= 12636 42
= 6 1
+ 1 51
spec 15 1 1624
spec 14 51 12687
= 1 12657
= 12657 1
+ 1 0
s 12691
= 12662 193
add0 1
law 12694
refl 12692
law 12696
subst 12693 12691 1 12695 12697
addS 1 0
law 12699
subst 12690 12692 193 12698 12700
refl 12686
law 12702
subst 12689 12686 193 12701 12703
subst 12685 12686 304 12688 12704
refl 12633
law 12706
subst 12684 193 304 12705 12707
subst 12637 12681 12638 12683 12708
subst 12637 12638 7 12680 12709
subst 12637 7 17 1624 12710
mp 12634 12635 12711
intro 12712
mp 495 12632 12713
mp 12628 12714 1624
mp 9479 12624 12715
* 8308 5
s 11967
= 12717 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
* 6740 1
* 6739 6739
* 6739 12727
s 12728
= 12726 12729
imp 12730 89
all 12731
= 304 6739
imp 12733 89
all 12734
imp 12735 89
spec 419 452 1624
= 304 640
imp 12738 89
all 12739
imp 12740 89
imp 317 12741
imp 9641 12742
spec 324 168 1624
spec 12743 267 12744
mp 9637 12745 9672
mp 8205 12746 1624
mp 12736 12737 12747
* 635 762
s 12749
* 12750 5
s 11952
= 12751 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
* 633 17
* 633 8307
* 12760 12761
+ 12762 5
* 8308 12763
= 12764 12718
imp 12765 89
all 12766
imp 12767 89
* 371 6739
* 4260 12769
+ 12770 1
spec 12757 12771 1624
* 6740 12771
* 7364 12770
s 12774
= 12773 12775
spec 12766 12770 1624
= 12764 1
* 6740 12770
+ 12779 12726
* 8308 12762
+ 12781 12717
= 12782 1
+ 12779 12729
* 8307 8307
* 8307 12785
s 12786
+ 12781 12787
= 12788 1
* 585 12770
s 12790
+ 12779 12791
* 7302 12762
s 12793
+ 12781 12794
= 12795 1
+ 6740 585
* 12797 12770
s 12798
+ 8308 7302
* 12800 12762
s 12801
* 1 12762
s 12803
= 12802 12804
= 1 7393
= 7393 1
+ 371 168
* 12808 584
s 12809
+ 633 371
* 12811 591
s 12812
= 12813 1
+ 6739 585
s 12815
= 1 12800
+ 8308 1
+ 8307 1
s 12819
= 12818 12820
spec 11 6739 1624
spec 12821 585 12822
refl 12797
law 12824
subst 12817 12797 12816 12823 12825
= 12813 193
* 12811 1
+ 643 376
= 12828 12829
+ 635 5
* 12831 1
+ 8907 59
= 12832 12833
all 12834
spec 80 371 1624
spec 12835 168 12836
spec 12830 584 12837
refl 12810
law 12839
subst 12827 12809 12815 12838 12840
subst 12814 12816 12797 12826 12841
s 4804
= 7393 12843
+ 371 17
s 12845
= 1 12811
addS 371 17
law 12848
refl 12808
law 12850
subst 12847 12808 12846 12849 12851
= 635 193
+ 633 112
= 1 12854
refl 12845
law 12856
subst 12855 12845 127 1624 12857
refl 633
law 12859
subst 12853 127 12845 12858 12860
subst 10293 12846 12808 12852 12861
refl 7364
law 12863
subst 12844 633 12808 12862 12864
subst 12807 12810 12797 12842 12865
subst 12806 7364 12797 12866 12864
refl 12799
law 12868
subst 12805 12797 7364 12867 12869
+ 12779 12790
s 12871
+ 12781 12793
s 12873
= 12874 193
= 1 12801
* 12800 1
* 8308 1
* 7302 1
+ 12878 12879
= 12877 12880
+ 12750 5
* 12882 1
* 12750 1
+ 12884 59
= 12883 12885
all 12886
spec 80 6740 1624
spec 12887 585 12888
spec 12881 12770 12889
refl 12798
law 12891
subst 12876 12798 12871 12890 12892
refl 12872
law 12894
subst 12875 12871 12798 12893 12895
addS 12779 12790
law 12897
subst 12796 12872 12799 12896 12898
subst 12796 12799 12775 12870 12899
+ 12781 193
= 12788 12901
= 1 12793
= 12793 1
* 168 4260
* 584 12769
* 12905 12906
* 591 12761
* 1 12908
= 12909 12786
* 371 12760
= 1 12911
= 12911 1
* 168 5
* 371 12914
* 371 17
* 633 12916
= 12917 643
refl 12915
law 12919
subst 12918 12914 584 1624 12920
+ 12419 4043
+ 3151 12922
+ 5 12923
= 1 12917
= 12917 1
+ 5 3151
* 4974 12927
* 5030 10731
= 12929 1
+ 12927 12922
+ 10731 1
+ 17 12117
= 12932 12933
spec 10025 3151 10026
spec 12934 12922 12935
* 51 12927
* 112 12927
+ 12937 12938
* 51 10731
* 127 10731
+ 12940 12941
= 12942 1
+ 12927 12938
+ 10731 12941
= 12945 12932
= 12941 1
+ 4043 12419
+ 1 4022
= 12085 12949
spec 15 4043 1624
spec 12950 12419 12951
* 112 3151
+ 148 12953
* 127 3384
+ 146 12955
= 12956 1
+ 4043 12953
+ 4022 12955
= 12959 12085
= 12955 1
* 5 421
* 17 4020
= 12963 70
refl 12962
law 12965
subst 12964 421 3384 11126 12966
* 4043 17
spec 4047 17 4053
* 148 17
* 146 112
= 12971 1043
refl 12970
law 12973
subst 12972 148 4043 4059 12974
= 1 12971
spec 4065 17 4072
subst 12976 12970 12953 12977 12974
subst 12961 12970 12968 12975 12978
subst 12961 12968 12962 12969 12979
subst 12961 12962 12419 12967 12980
refl 12958
law 12982
subst 12960 12953 12419 12981 12983
+ 1 12955
= 12956 12985
refl 12954
law 12987
subst 12986 148 4043 4059 12988
subst 12957 12958 12948 12984 12989
* 127 25
+ 146 1413
= 12991 12992
* 267 8
+ 4066 1268
= 12994 12995
all 12996
spec 74 112 1624
spec 12997 5 12998
spec 12993 3151 12999
subst 12947 12954 12948 12990 13000
subst 12947 12948 12922 12952 13001
refl 12944
law 13003
subst 12946 12938 12922 13002 13004
+ 1 12941
= 12942 13006
= 12940 1
* 51 3151
+ 233 13009
+ 5750 11498
= 13011 1
+ 5 13009
+ 17 11498
= 13014 25
spec 56 3151 1624
refl 13013
law 13017
subst 13015 13009 3151 13016 13018
+ 1 11498
= 13011 13020
refl 13010
law 13022
subst 13021 233 5 11512 13023
subst 13012 13013 12927 13019 13024
spec 11519 3151 11525
subst 13008 13010 12927 13025 13026
refl 12939
law 13028
subst 13007 12937 12927 13027 13029
subst 12943 12944 12931 13005 13030
spec 11619 12927 11620
subst 12930 12939 12931 13031 13032
subst 12930 12931 12924 12936 13033
* 4974 12914
* 5030 12916
= 13036 11617
= 12916 1
* 4972 5
* 4974 17
= 13040 1
+ 233 69
+ 5750 421
= 13043 1
+ 5 69
+ 17 421
= 13046 25
refl 13045
law 13048
subst 13047 69 3151 12320 13049
= 13043 12444
refl 13042
law 13052
subst 13051 233 5 11512 13053
subst 13044 13045 12927 13050 13054
= 11599 11602
spec 10286 17 10287
spec 13056 5 13057
subst 13041 13042 12927 13055 13058
= 12916 1364
refl 12914
law 13061
subst 13060 168 4972 5020 13062
subst 13038 13039 12927 13059 13063
refl 13035
law 13065
subst 13037 12914 12927 13064 13066
* 1 12916
= 12917 13068
subst 13069 371 4974 11100 12920
subst 12926 13035 12928 13067 13070
subst 12926 12928 12924 13034 13071
subst 12925 12915 12924 13072 12920
+ 5 4043
* 4972 13074
+ 17 4022
* 4974 13076
= 13077 1
+ 3151 12419
+ 13074 13079
+ 3384 12517
+ 13076 13081
= 13082 1
+ 4043 13079
+ 5 13084
+ 4022 13081
+ 17 13086
= 13087 25
= 13086 1
+ 3151 12948
+ 4022 12517
+ 3384 13091
= 13092 12117
refl 13090
law 13094
subst 13093 12948 12922 12952 13095
+ 4022 12117
+ 3384 12085
= 13097 13098
+ 869 8
+ 869 1
+ 5 13101
= 13100 13102
all 13103
spec 34 4043 1624
spec 13104 3151 13105
spec 13099 12419 13106
subst 13089 13090 12923 13096 13107
refl 13085
law 13109
subst 13088 13084 12923 13108 13110
+ 13076 1
+ 17 12085
= 13112 13113
spec 10025 4043 10026
spec 13114 13079 13115
subst 13083 13085 12924 13111 13116
* 51 13074
* 17 13074
+ 13118 13119
* 51 13076
* 112 13076
+ 13121 13122
= 13123 1
+ 13074 13119
+ 13076 13122
= 13126 13112
= 13122 1
+ 69 12553
* 112 4022
+ 421 13130
= 13131 1
+ 3151 12553
+ 3384 13130
= 13134 12117
= 13130 1
* 3151 112
spec 12186 112 12187
* 421 127
= 13139 1871
refl 12563
law 13141
subst 13140 69 3151 12320 13142
= 1 13139
spec 12461 112 12462
subst 13144 12563 12553 13145 13142
subst 13136 12563 13137 13143 13146
subst 13136 13137 12419 13138 13147
refl 13133
law 13149
subst 13135 12553 12419 13148 13150
+ 1 13130
= 13131 13152
refl 13129
law 13154
subst 13153 69 3151 12320 13155
subst 13132 13133 13079 13151 13156
* 112 25
+ 421 326
= 13158 13159
spec 10939 5 10940
spec 13160 4043 13161
subst 13128 13129 13079 13157 13162
refl 13125
law 13164
subst 13127 13119 13079 13163 13165
+ 1 13122
= 13123 13167
= 13121 1
+ 233 12222
* 51 4022
+ 5750 13171
= 13172 1
+ 5 12222
+ 17 13171
= 13175 25
spec 56 4043 1624
refl 13174
law 13178
subst 13176 12222 4043 13177 13179
+ 1 13171
= 13172 13181
refl 13170
law 13183
subst 13182 233 5 11512 13184
subst 13173 13174 13074 13180 13185
spec 11519 4043 11525
subst 13169 13170 13074 13186 13187
refl 13120
law 13189
subst 13168 13118 13074 13188 13190
subst 13124 13125 13080 13166 13191
spec 13056 13074 13057
subst 13078 13120 13080 13192 13193
subst 13078 13080 12924 13117 13194
* 4972 4260
* 4974 12760
= 13197 11599
= 12760 1
* 4974 5
* 5030 17
= 13201 1
+ 233 148
+ 5750 146
= 13204 1
+ 5 148
+ 17 146
= 13207 25
refl 13206
law 13209
subst 13208 148 4043 4059 13210
+ 1 146
= 13204 13212
refl 13203
law 13214
subst 13213 233 5 11512 13215
subst 13205 13206 13074 13211 13216
spec 11619 5 11620
subst 13202 13203 13074 13217 13218
= 12760 1364
refl 4260
law 13221
subst 13220 371 4974 11100 13222
subst 13199 13200 13074 13219 13223
refl 13196
law 13225
subst 13198 4260 13074 13224 13226
* 1 12760
= 12911 13228
refl 12905
law 13230
subst 13229 168 4972 5020 13231
subst 12913 13196 13075 13227 13232
subst 12913 13075 12924 13195 13233
subst 12913 12924 12915 13073 13234
subst 12913 12915 6739 12921 13235
subst 12912 12905 6739 13236 13231
* 8307 1
= 13238 12786
= 1 12908
= 12908 1
* 584 371
* 13242 6739
* 591 633
* 13244 8307
* 1 8307
= 13245 13246
= 1752 4804
spec 66 584 1624
spec 13248 371 13249
refl 13243
law 13251
subst 13247 13242 6739 13250 13252
= 1 13245
* 13244 1
* 591 643
= 13255 13256
* 762 5
* 13258 1
* 762 59
= 13259 13260
all 13261
spec 86 584 1624
spec 13262 371 13263
spec 13257 6739 13264
subst 13254 13243 12906 13265 13252
subst 13241 13243 12727 13253 13266
refl 12906
law 13268
subst 13240 12906 12727 13267 13269
refl 12728
law 13271
subst 13239 12727 12906 13270 13272
subst 12910 6739 12905 13237 13273
* 12760 1
* 7302 13275
* 12911 1752
= 13276 13277
* 7348 59
* 640 1884
= 13279 13280
all 13281
* 5664 59
* 1016 70
= 13283 13284
all 13285
all 13286
spec 427 168 1624
spec 13287 584 13288
spec 13282 4260 13289
spec 13278 12769 13290
subst 12904 12907 12728 13274 13291
refl 12790
law 13293
subst 12903 12790 12728 13292 13294
refl 12784
law 13296
subst 12902 12728 12790 13295 13297
subst 12789 12792 12775 12900 13298
+ 12781 1
= 12782 13300
refl 12780
law 13302
subst 13301 12726 12729 1624 13303
subst 12783 12784 12775 13299 13304
+ 12762 1
* 8308 13306
+ 12781 12878
= 13307 13308
* 12750 8
+ 12751 12884
= 13310 13311
all 13312
spec 74 6740 1624
spec 13313 12770 13314
spec 13309 1 13315
subst 12778 12780 12775 13305 13316
mp 12776 12777 13317
intro 13318
mp 12768 12772 13319
intro 13320
mp 12759 1624 13321
intro 13322
gen 13323
mp 12732 12748 13324
intro 13325
dne 13326
mp 12725 1624 13327
intro 13328
gen 13329
mp 12621 12716 13330
intro 13331
dne 13332
mp 12618 1624 13333
intro 13334
gen 13335
mp 450 1624 13336
intro 13337
dne 13338
intro 13339
intro 13340
intro 13341
intro 13342
gen 13343
gen 13344
gen 13345
gen 13346
mp 473 12608 13347
intro 13348
* 4020 69
= 13350 1
* 112 83
* 112 69
* 127 13353
= 13354 1
* 112 11038
* 146 148
= 1 13357
spec 4065 70 4072
refl 423
law 13360
subst 13358 423 13356 13359 13361
= 13354 1413
= 13353 1
* 17 148
= 1 13365
= 13365 1
= 13365 70
refl 11038
law 13369
subst 13368 70 1364 12172 13370
subst 13367 12551 12415 12572 13371
subst 13366 11038 12415 13372 13370
* 17 64
= 12953 1
* 1 69
= 12962 59
refl 13376
law 13378
subst 13377 69 3151 12320 13379
* 1364 5
spec 12164 5 12165
* 70 5
= 12970 1364
refl 13383
law 13385
subst 13384 70 1364 12172 13386
= 1 12970
spec 4050 5 12177
subst 13388 13383 13374 13389 13386
subst 13375 13383 13381 13387 13390
subst 13375 13381 13376 13382 13391
subst 13375 13376 12415 13380 13392
= 13353 326
refl 83
law 13395
subst 13394 59 64 12145 13396
subst 13364 13374 12415 13393 13397
subst 13364 12415 11038 13373 13398
refl 13352
law 13400
subst 13363 83 11038 13399 13401
subst 13355 13356 423 13362 13402
spec 11434 59 11435
subst 13351 13352 423 13403 13404
gen 13405
gen 13406
gen 13407
gen 13408
mp 428 13349 13409
intro 13410
spec 410 1 1624
mp 317 13412 1624
* 168 1
* 17 12051
s 13415
= 13414 13416
imp 13417 89
all 13418
imp 13419 89
s 59
* 6 13421
= 13422 414
spec 13418 13421 1624
s 64
* 193 13425
* 1 1
* 1 13427
s 13428
= 13426 13429
subst 2670 5 193 1624 2753
* 6 5
s 13432
* 6981 13433
= 13434 1
+ 13427 13428
+ 13427 13436
+ 13427 13437
+ 1 13438
+ 1 13439
+ 1 13440
+ 51 13441
+ 51 13442
* 193 193
* 193 13444
s 13445
* 6 6
* 6 13447
s 13448
= 1 13449
= 13449 1
+ 13442 51
+ 412 413
+ 412 13453
+ 412 13454
+ 5 13455
+ 5 13456
+ 5 13457
+ 51 13458
+ 13459 51
= 13460 1
+ 13441 51
+ 51 13462
+ 13458 51
+ 51 13464
= 13465 304
= 13464 1
+ 51 13440
+ 1 13468
spec 11555 13440 11557
+ 13440 51
+ 1 13471
+ 13457 51
+ 5 13473
= 13474 8
= 13473 1
+ 51 13439
+ 1 13477
spec 11555 13439 11557
+ 13439 51
+ 1 13480
+ 13456 51
+ 5 13482
= 13483 8
= 13482 1
+ 51 13438
+ 1 13486
spec 11555 13438 11557
+ 13438 51
+ 1 13489
+ 13455 51
+ 5 13491
= 13492 8
= 13491 1
+ 51 13437
+ 13427 13495
+ 412 304
+ 412 1
+ 51 13498
= 13497 13499
+ 12051 8
+ 12051 1
+ 5 13502
= 13501 13503
all 13504
spec 34 13427 1624
spec 13505 51 13506
spec 13500 13437 13507
+ 13437 51
+ 13427 13509
+ 13454 51
+ 412 13511
= 13512 13498
= 13511 1
+ 51 13436
+ 13427 13515
spec 13500 13436 13507
+ 13436 51
+ 13427 13518
+ 13453 51
+ 412 13520
= 13521 13498
= 13520 1
+ 51 13428
+ 13427 13524
spec 13500 13428 13507
+ 13428 51
+ 13427 13527
+ 413 51
+ 412 13529
= 13530 13498
+ 413 1
+ 1 413
= 13532 13533
spec 15 13428 1624
spec 13534 51 13535
refl 13528
law 13537
subst 13531 13527 13524 13536 13538
+ 13453 1
+ 412 13532
= 13540 13541
+ 12051 5
+ 13543 1
= 13544 13501
all 13545
spec 23 13427 1624
spec 13546 13428 13547
spec 13542 51 13548
subst 13523 13528 13525 13539 13549
subst 13523 13525 13515 13526 13550
refl 13519
law 13552
subst 13522 13518 13515 13551 13553
+ 13454 1
+ 412 13540
= 13555 13556
spec 13546 13436 13547
spec 13557 51 13558
subst 13514 13519 13516 13554 13559
subst 13514 13516 13495 13517 13560
refl 13510
law 13562
subst 13513 13509 13495 13561 13563
+ 13455 1
+ 412 13555
= 13565 13566
spec 13546 13437 13547
spec 13567 51 13568
subst 13494 13510 13496 13564 13569
subst 13494 13496 13486 13508 13570
refl 13490
law 13572
subst 13493 13489 13486 13571 13573
+ 13456 1
+ 5 13565
= 13575 13576
spec 22 13438 10067
spec 13577 51 13578
subst 13485 13490 13487 13574 13579
subst 13485 13487 13477 13488 13580
refl 13481
law 13582
subst 13484 13480 13477 13581 13583
+ 13457 1
+ 5 13575
= 13585 13586
spec 22 13439 10067
spec 13587 51 13588
subst 13476 13481 13478 13584 13589
subst 13476 13478 13468 13479 13590
refl 13472
law 13592
subst 13475 13471 13468 13591 13593
+ 13458 1
+ 5 13585
= 13595 13596
spec 22 13440 10067
spec 13597 51 13598
subst 13467 13472 13469 13594 13599
subst 13467 13469 13442 13470 13600
refl 13463
law 13602
subst 13466 13462 13442 13601 13603
+ 13459 1
+ 51 13595
= 13605 13606
spec 12100 13441 12101
spec 13607 51 13608
subst 13461 13463 13443 13604 13609
s 13442
= 1 13460
+ 13442 0
s 13613
+ 13459 0
s 13615
= 13616 193
add0 13442
law 13618
refl 13614
law 13620
subst 13617 13613 13442 13619 13621
addS 13442 0
law 13623
subst 13461 13614 13611 13622 13624
refl 13452
law 13626
subst 13612 13452 13611 13625 13627
= 13449 193
= 13448 1
+ 1 13427
+ 1 13631
+ 51 13632
* 304 13633
+ 5 412
+ 5 13635
+ 51 13636
* 10282 13637
= 13638 1
+ 1 13437
+ 13633 13640
+ 5 13454
+ 13637 13642
= 13643 1
+ 13632 13640
+ 51 13645
+ 13636 13642
+ 51 13647
= 13648 304
= 13647 1
+ 13631 13640
+ 1 13651
+ 13635 13642
+ 5 13653
= 13654 8
= 13653 1
+ 13427 13640
+ 1 13657
+ 412 13642
+ 5 13659
= 13660 8
+ 412 8
+ 5 13498
= 13662 13663
spec 13505 1 13506
spec 13664 13437 13665
refl 13658
law 13667
subst 13661 13657 13439 13666 13668
+ 13635 1
= 13670 13663
spec 22 13427 10067
spec 13671 13640 13672
subst 13656 13658 13440 13669 13673
refl 13652
law 13675
subst 13655 13651 13440 13674 13676
+ 13636 1
+ 5 13670
= 13678 13679
spec 22 13631 10067
spec 13680 13640 13681
subst 13650 13652 13441 13677 13682
refl 13646
law 13684
subst 13649 13645 13441 13683 13685
+ 13637 1
+ 51 13678
= 13687 13688
spec 12100 13632 12101
spec 13689 13640 13690
subst 13644 13646 13442 13686 13691
* 51 13633
* 1 13633
+ 13693 13694
* 51 13637
* 5 13637
+ 13696 13697
= 13698 1
+ 13633 13694
+ 13637 13697
= 13701 13687
= 13697 1
* 1 13632
+ 52 13704
* 5 13636
+ 10118 13706
= 13707 1
+ 1 13704
+ 5 13706
= 13710 8
= 13706 1
* 1 13631
+ 13427 13713
* 5 13635
+ 412 13715
= 13716 13498
* 5 8
+ 412 59
= 13718 13719
spec 73 1 10171
spec 13720 13427 13721
refl 13714
law 13723
subst 13717 13713 13436 13722 13724
spec 13720 13631 13721
subst 13712 13714 13437 13725 13726
refl 13709
law 13728
subst 13711 13704 13437 13727 13729
+ 1 13706
= 13707 13731
refl 13705
law 13733
subst 13732 52 1 10179 13734
subst 13708 13709 13640 13730 13735
spec 10186 13632 10187
subst 13703 13705 13640 13736 13737
refl 13700
law 13739
subst 13702 13694 13640 13738 13740
+ 1 13697
= 13698 13742
= 13696 1
* 51 13632
+ 12219 13745
* 51 13636
+ 12219 13747
= 13748 1
+ 51 13745
+ 51 13747
= 13751 304
= 13747 1
* 51 13631
+ 55 13754
* 51 13635
+ 233 13756
= 13757 1
+ 1 13754
+ 5 13756
= 13760 8
= 13756 1
* 51 13427
+ 55 13763
* 51 412
+ 233 13765
= 13766 1
+ 1 13763
+ 5 13765
= 13769 8
spec 56 13427 1624
refl 13768
law 13772
subst 13770 13763 13427 13771 13773
+ 1 13765
= 13766 13775
refl 13764
law 13777
subst 13776 55 1 10657 13778
subst 13767 13768 13631 13774 13779
spec 11523 1 11524
spec 11522 13427 13781
subst 13762 13764 13631 13780 13782
refl 13759
law 13784
subst 13761 13754 13631 13783 13785
+ 1 13756
= 13757 13787
refl 13755
law 13789
subst 13788 55 1 10657 13790
subst 13758 13759 13632 13786 13791
spec 11522 13631 13781
subst 13753 13755 13632 13792 13793
refl 13750
law 13795
subst 13752 13745 13632 13794 13796
+ 1 13747
= 13748 13798
refl 13746
law 13800
subst 13799 12219 51 12234 13801
subst 13749 13750 13633 13797 13802
spec 12241 13632 12242
subst 13744 13746 13633 13803 13804
refl 13695
law 13806
subst 13743 13693 13633 13805 13807
subst 13699 13700 13641 13741 13808
spec 10286 1 10287
spec 10285 13633 13810
subst 13639 13695 13641 13809 13811
subst 13639 13641 13442 13692 13812
* 304 13444
* 10282 13447
= 13815 10283
= 13447 1
* 304 304
* 10282 10282
= 13819 1
+ 304 13631
spec 12099 13631 12682
* 1 304
+ 12239 13823
* 51 10282
* 5 10282
+ 13825 13826
= 13827 1
+ 304 13823
+ 10282 13826
= 13830 12098
= 13826 1
+ 52 13427
+ 10118 412
+ 1 412
= 13834 13835
refl 13833
law 13837
subst 13836 52 1 10179 13838
spec 10186 1 10187
subst 13832 13833 13631 13839 13840
refl 13829
law 13842
subst 13831 13823 13631 13841 13843
+ 1 13826
= 13827 13845
= 13825 1
+ 12219 233
= 13848 1
+ 51 55
+ 51 233
= 13851 304
refl 13850
law 13853
subst 13852 55 1 10657 13854
+ 1 233
= 13848 13856
refl 12240
law 13858
subst 13857 12219 51 12234 13859
subst 13849 13850 304 13855 13860
spec 12241 1 12242
subst 13847 12240 304 13861 13862
refl 13824
law 13864
subst 13846 12239 304 13863 13865
subst 13828 13829 13821 13844 13866
spec 10285 304 13810
subst 13820 13824 13821 13867 13868
subst 13820 13821 13633 13822 13869
* 304 193
* 10282 6
= 13872 10283
refl 13871
law 13874
subst 13873 193 304 12705 13875
* 1 6
= 13447 13877
refl 13444
law 13879
subst 13878 193 304 12705 13880
subst 13817 13871 13818 13876 13881
subst 13817 13818 13633 13870 13882
refl 13814
law 13884
subst 13816 13444 13633 13883 13885
* 1 13447
= 13448 13887
refl 13445
law 13889
subst 13888 193 304 12705 13890
subst 13630 13814 13634 13886 13891
subst 13630 13634 13442 13813 13892
refl 13446
law 13894
subst 13629 13445 13442 13893 13895
subst 13451 13611 13452 13628 13896
subst 13451 13452 13443 13610 13897
subst 13450 13446 13443 13898 13895
+ 51 304
+ 51 13631
* 13900 13901
+ 51 10282
+ 51 13635
* 13903 13904
= 13905 1
+ 1 13640
+ 51 13907
+ 13901 13908
+ 5 13642
+ 51 13910
+ 13904 13911
= 13912 1
+ 13631 13908
+ 51 13914
+ 13635 13911
+ 51 13916
= 13917 304
= 13916 1
+ 13427 13908
+ 1 13920
+ 412 13911
+ 5 13922
= 13923 8
= 13922 1
+ 13427 13907
+ 51 13926
+ 412 13910
+ 51 13928
= 13929 304
= 13928 1
spec 13664 13640 13665
subst 13931 13658 13440 13669 13932
refl 13927
law 13934
subst 13930 13926 13440 13933 13935
spec 13500 13907 13507
subst 13925 13927 13468 13936 13937
refl 13921
law 13939
subst 13924 13920 13468 13938 13940
spec 13671 13908 13672
subst 13919 13921 13469 13941 13942
subst 13919 13469 13442 13470 13943
refl 13915
law 13945
subst 13918 13914 13442 13944 13946
+ 13904 1
+ 51 13670
= 13948 13949
spec 12100 13631 12101
spec 13950 13908 13951
subst 13913 13915 13443 13947 13952
* 51 13901
* 304 13901
+ 13954 13955
* 51 13904
* 10282 13904
+ 13957 13958
= 13959 1
+ 13901 13955
+ 13904 13958
= 13962 13948
= 13958 1
+ 1 13436
+ 13901 13965
+ 5 13453
+ 13904 13967
= 13968 1
+ 13631 13965
+ 51 13970
+ 13635 13967
+ 51 13972
= 13973 304
= 13972 1
+ 13427 13965
+ 1 13976
+ 412 13967
+ 5 13978
= 13979 8
spec 13664 13436 13665
refl 13977
law 13982
subst 13980 13976 13640 13981 13983
spec 13671 13965 13672
subst 13975 13977 13907 13984 13985
refl 13971
law 13987
subst 13974 13970 13907 13986 13988
spec 13950 13965 13951
subst 13969 13971 13908 13989 13990
* 1 13901
+ 13954 13992
* 5 13904
+ 13957 13994
= 13995 1
+ 13901 13992
+ 13904 13994
= 13998 13948
= 13994 1
+ 52 13713
+ 10118 13715
= 14002 1
+ 1 13713
+ 5 13715
= 14005 8
refl 14004
law 14007
subst 14006 13713 13436 13722 14008
+ 1 13715
= 14002 14010
refl 14001
law 14012
subst 14011 52 1 10179 14013
subst 14003 14004 13965 14009 14014
spec 10186 13631 10187
subst 14000 14001 13965 14015 14016
refl 13997
law 14018
subst 13999 13992 13965 14017 14019
+ 1 13994
= 13995 14021
= 13957 1
+ 12219 13754
+ 12219 13756
= 14025 1
+ 51 13754
+ 51 13756
= 14028 304
refl 14027
law 14030
subst 14029 13754 13631 13783 14031
= 14025 13787
refl 14024
law 14034
subst 14033 12219 51 12234 14035
subst 14026 14027 13901 14032 14036
spec 12241 13631 12242
subst 14023 14024 13901 14037 14038
refl 13993
law 14040
subst 14022 13954 13901 14039 14041
subst 13996 13997 13966 14020 14042
spec 10285 13901 13810
subst 13964 13993 13966 14043 14044
subst 13964 13966 13908 13991 14045
refl 13961
law 14047
subst 13963 13955 13908 14046 14048
+ 1 13958
= 13959 14050
refl 13956
law 14052
subst 14051 13954 13901 14039 14053
subst 13960 13961 13909 14049 14054
* 13903 1
+ 55 10283
= 14056 14057
spec 10286 304 10287
spec 14058 13901 14059
subst 13906 13956 13909 14055 14060
subst 13906 13909 13443 13953 14061
* 193 1
s 14063
* 13900 14064
* 13903 13433
= 14066 14056
= 13433 1
+ 13631 51
+ 13635 51
= 14070 1
+ 51 13427
+ 1 14072
spec 11555 13427 11557
+ 13427 51
+ 1 14075
+ 412 51
+ 5 14077
= 14078 8
= 13498 13835
spec 15 13427 1624
spec 14080 51 14081
refl 14076
law 14083
subst 14079 14075 14072 14082 14084
spec 13671 51 13672
subst 14071 14076 14073 14085 14086
subst 14071 14073 13901 14074 14087
s 13631
= 1 14070
+ 13631 0
s 14091
+ 13635 0
s 14093
= 14094 193
add0 13631
law 14096
refl 14092
law 14098
subst 14095 14091 13631 14097 14099
addS 13631 0
law 14101
subst 14071 14092 14089 14100 14102
refl 14069
law 14104
subst 14090 14069 14089 14103 14105
= 13433 193
= 13432 1
* 304 1
* 10282 5
= 14110 1
+ 55 13427
+ 233 412
= 14113 13835
refl 14112
law 14115
subst 14114 55 1 10657 14116
spec 10285 1 13810
subst 14111 14112 13631 14117 14118
= 13432 64
refl 14063
law 14121
subst 14120 193 304 12705 14122
subst 14108 14109 13631 14119 14123
refl 14064
law 14125
subst 14107 14063 13631 14124 14126
subst 14068 14089 14069 14106 14127
subst 14068 14069 13901 14088 14128
refl 14065
law 14130
subst 14067 14064 13901 14129 14131
* 1 13433
= 13434 14133
s 193
= 6981 1
+ 304 51
+ 10282 51
= 14138 1
+ 51 12686
+ 51 12657
= 14141 304
refl 14140
law 14143
subst 14142 12686 304 12688 14144
spec 12099 51 12682
subst 14139 14140 13900 14145 14146
s 304
= 1 14138
+ 304 0
s 14150
+ 10282 0
s 14152
= 14153 193
add0 304
law 14155
refl 14151
law 14157
subst 14154 14150 304 14156 14158
addS 304 0
law 14160
subst 14139 14151 14148 14159 14161
refl 14137
law 14163
subst 14149 14137 14148 14162 14164
= 6981 193
refl 14135
law 14167
subst 14166 193 304 12705 14168
subst 14136 14148 14137 14165 14169
subst 14136 14137 13900 14147 14170
* 14135 14064
refl 14172
law 14173
subst 14134 14135 13900 14171 14174
subst 13435 14065 13902 14132 14175
subst 13435 13902 13443 14062 14176
subst 13435 13443 13446 13899 14177
subst 13430 193 5 13431 14178
mp 13423 13424 14179
intro 14180
mp 13420 1624 14181
intro 14182
gen 14183
mp 196 13413 14184
intro 14185
dne 14186
intro 14187
gen 14188
mp 420 13411 14189
intro 14190
spec 198 1 1624
= 0 1
imp 14193 89
imp 317 14194
spec 189 0 1624
spec 14195 1 14196
mp 317 14197 1624
subst 4673 1 0 1624 4693
mp 14193 14198 14199
intro 14200
mp 192 14192 14201
intro 14202
gen 14203
mp 411 14191 14204
intro 14205
imp 398 89
all 14207
= 8701 17
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 688 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
* 193 5
spec 388 14219 1624
spec 14218 17 14220
imp 696 89
all 14222
imp 14223 89
spec 14222 1 1624
imp 8708 696
* 453 1
+ 14227 5
= 14228 584
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
imp 6464 14233
imp 14234 89
imp 14235 6473
all 14236
= 391 591
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 257 14242
imp 14243 89
= 591 259
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 257 14249
imp 14250 89
imp 14244 14251
all 14252
all 14253
spec 402 112 1624
spec 14254 17 14255
spec 14237 5 14256
spec 14226 1 14257
mp 398 14258 1624
mp 266 14225 14259
intro 14260
mp 14224 1624 14261
intro 14262
gen 14263
mp 14208 14221 14264
intro 14265
dne 14266
gen 14267
gen 14268
gen 14269
mp 409 14206 14270
intro 14271
mp 397 1624 8847
intro 14273
dne 14274
mp 257 1624 14275
mp 395 1624 1624
intro 14277
intro 14278
mp 397 1624 14279
intro 14280
dne 14281
spec 536 1 1624
= 1 8860
subst 14284 391 127 1624 8871
subst 3410 391 259 8872 14285
mp 260 14283 14286
intro 14287
mp 538 1624 14288
intro 14289
gen 14290
mp 394 14282 14291
intro 14292
dne 14293
mp 263 14276 14294
intro 14295
intro 14296
gen 14297
gen 14298
gen 14299
gen 14300
mp 403 14272 14301
intro 14302
= 377 168
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 375 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 387 14313
all 14314
= 7 168
imp 14316 89
all 14317
imp 14318 89
+ 13414 5
= 14320 0
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 14319 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
ind 387
+ 58 0
= 14332 0
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 308 14337
imp 14338 89
spec 14328 0 1624
mp 308 1624 12623
* 193 0
+ 14342 0
= 14343 0
spec 14334 0 1624
* 6 0
+ 14346 0
= 14347 1
mul0 193
law 14349
add0 14342
law 14351
subst 14348 14342 0 14350 14352
mp 14344 14345 14353
intro 14354
mp 14336 14341 14355
intro 14356
mp 14339 14340 14357
intro 14358
mp 14330 14331 14359
+ 643 5
= 14361 371
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 11723 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
mp 381 1624 1624
intro 14372
intro 14373
mp 383 1624 14374
intro 14375
dne 14376
+ 8907 5
= 14378 633
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
imp 11810 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
= 6 371
imp 14389 89
= 6678 633
imp 14391 89
all 14392
imp 14393 89
+ 643 168
= 14395 371
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 14394 14400
imp 14401 89
spec 14386 6 1624
imp 12656 89
= 6683 5
imp 14405 89
all 14406
imp 14407 89
imp 14404 14408
imp 5861 14409
spec 210 6 1624
spec 14410 371 14411
mp 8030 14412 1624
mp 14390 14413 1624
mp 14394 1624 14414
+ 376 6
= 14416 168
spec 14397 1 1624
+ 640 168
= 14419 1
s 377
s 8893
= 14422 193
refl 14421
law 14424
subst 14423 377 17 1624 14425
addS 376 5
law 14427
subst 14420 14421 168 14426 14428
mp 14417 14418 14429
intro 14430
mp 14399 14415 14431
intro 14432
mp 14402 14403 14433
intro 14434
mp 14388 1624 14435
intro 14436
+ 643 0
= 14438 371
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 9641 14443
imp 14444 89
spec 14386 0 1624
spec 308 112 1624
mp 9641 1624 14447
* 371 193
+ 14449 0
= 14450 168
spec 14440 193 1624
+ 9334 0
= 14453 1
+ 376 371
= 9175 1
+ 64 1
+ 64 168
= 14457 14458
= 1 633
= 1 168
refl 6
law 14462
subst 14461 6 371 1624 14463
refl 371
law 14465
subst 14460 371 6 14464 14466
+ 58 6
refl 14468
law 14469
subst 14459 6 371 14467 14470
subst 14456 14416 168 14429 14471
mulS 371 1
law 14473
add0 14449
law 14475
subst 14454 14449 14455 14474 14476
subst 14454 14455 168 14472 14477
mp 14451 14452 14478
intro 14479
mp 14442 14448 14480
intro 14481
mp 14445 14446 14482
intro 14483
mp 14388 1624 14484
intro 14485
mp 14390 14437 14486
intro 14487
dne 14488
mp 14388 1624 14489
intro 14490
gen 14491
mp 380 14377 14492
intro 14493
dne 14494
intro 14495
mp 383 1624 9065
intro 14497
dne 14498
mp 375 14496 14499
mp 14371 1624 14500
intro 14501
gen 14502
mp 386 1624 14503
intro 14504
dne 14505
intro 14506
gen 14507
mp 14315 14360 14508
gen 14509
mp 389 14303 14510
intro 14511
= 8 371
imp 14513 89
all 14514
imp 14515 89
imp 14516 356
imp 317 14517
all 14518
imp 14519 360
imp 14520 89
imp 14521 89
imp 317 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 368 14527
all 14528
imp 216 89
all 14530
imp 14531 89
imp 14532 356
imp 317 14533
all 14534
imp 14535 200
imp 14536 89
imp 14537 89
imp 317 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
ind 368
= 59 168
imp 14545 89
all 14546
imp 14547 89
imp 14532 14548
imp 317 14549
all 14550
imp 102 89
imp 14551 14552
imp 14553 89
imp 14554 89
imp 308 14555
imp 14556 89
spec 14541 193 1624
= 304 0
imp 14559 89
all 14560
imp 14561 89
spec 181 0 1624
imp 108 317
imp 313 14564
all 14565
spec 125 51 1624
spec 14566 1 14567
spec 14565 0 14568
mp 317 14569 1624
mp 14532 14570 1624
mp 14562 14563 14571
intro 14572
dne 14573
intro 14574
intro 14575
gen 14576
mp 14551 1624 14577
mp 102 14578 8683
intro 14579
mp 14554 14341 14580
intro 14581
mp 14557 14558 14582
intro 14583
mp 14543 14544 14584
= 8 633
imp 14586 89
all 14587
imp 14588 89
imp 14589 356
imp 317 14590
all 14591
imp 707 89
imp 14592 14593
imp 14594 89
imp 14595 89
imp 317 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
* 5 168
= 304 14602
imp 14603 89
all 14604
imp 14605 89
* 17 371
= 59 14607
imp 14608 89
all 14609
imp 14610 89
imp 14516 14611
imp 317 14612
all 14613
= 113 14602
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14614 14619
imp 14620 89
imp 14621 89
imp 14606 14622
imp 14623 89
spec 14599 13877 1624
= 304 168
imp 14626 89
all 14627
imp 14628 89
spec 324 1 1624
spec 323 6 14630
mp 317 14631 1624
spec 308 5 1624
mp 14629 14632 14633
mp 14606 1624 14634
imp 14461 89
= 70 112
imp 14637 89
all 14638
imp 14639 89
= 70 148
imp 14641 89
all 14642
imp 14643 89
imp 14640 14644
spec 337 1 1624
spec 336 5 14646
spec 14645 168 14647
imp 436 488
imp 317 14649
spec 14650 1 1624
mp 317 14651 1624
spec 339 17 11933
spec 209 168 9431
mp 14516 14654 1624
mp 14636 14655 1624
mp 375 14653 14656
mp 352 14652 14657
mp 356 14648 14658
mp 14611 1624 14659
intro 14660
= 64 14602
spec 14609 5 1624
= 1364 14607
subst 4673 1 168 1624 4693
* 1 371
= 376 14666
spec 66 168 1624
spec 14667 5 14668
subst 14664 168 1 14665 14669
mp 14662 14663 14670
intro 14671
mp 14611 1624 14672
intro 14673
mp 14636 14661 14674
intro 14675
dne 14676
intro 14677
intro 14678
gen 14679
mp 14614 1624 14680
= 8 14602
imp 14682 89
all 14683
imp 14684 89
spec 7819 1 7820
spec 9586 13877 14686
mp 121 14687 1624
spec 347 1 1624
spec 346 6 14689
mp 14629 14690 14633
mp 14685 14688 14691
mp 14618 14681 14692
intro 14693
mp 14621 14635 14694
intro 14695
mp 14624 14625 14696
intro 14697
intro 14698
mp 121 1624 1624
intro 14700
intro 14701
mp 361 1624 14702
intro 14703
dne 14704
mp 121 14699 14705
intro 14706
mp 359 1624 1624
intro 14708
intro 14709
mp 361 1624 14710
intro 14711
dne 14712
mp 359 14707 14713
intro 14714
mp 362 1624 1624
intro 14716
intro 14717
mp 364 1624 14718
intro 14719
dne 14720
mp 362 14715 14721
intro 14722
mp 364 1624 7987
intro 14724
dne 14725
mp 317 14723 14726
intro 14727
mp 365 14728 1624
mp 14601 1624 14729
intro 14730
gen 14731
mp 367 1624 14732
intro 14733
dne 14734
intro 14735
gen 14736
mp 14529 14585 14737
gen 14738
mp 370 14512 14739
intro 14740
+ 10121 1
= 14742 69
imp 14743 89
all 14744
imp 14745 89
= 25 10121
imp 14747 89
all 14748
imp 14749 89
= 113 10926
imp 14751 89
all 14752
imp 14753 89
+ 10926 1
= 14755 5
imp 14756 89
all 14757
imp 14758 89
imp 14759 121
imp 14754 14760
spec 9587 10118 9588
spec 14761 59 14762
= 5 10118
spec 9438 10118 9439
= 1 10121
refl 10118
law 14767
subst 14766 10118 5 4695 14768
mp 14764 14765 14769
mp 14750 14763 14770
= 14755 148
imp 14772 89
all 14773
imp 14774 89
imp 317 14775
imp 11745 14776
= 147 3399
imp 14778 89
all 14779
imp 14780 89
imp 108 14781
imp 9633 14782
all 14783
+ 4078 1
= 14785 148
imp 14786 89
all 14787
imp 14788 89
imp 108 14789
imp 2376 14790
all 14791
all 14792
spec 157 5 1624
spec 14793 5 14794
spec 14784 51 14795
spec 14777 1 14796
mp 8022 14797 8024
mp 317 14798 1624
mp 14746 14771 14799
intro 14800
gen 14801
gen 14802
mp 348 14741 14803
intro 14804
+ 5000 1
= 14806 12657
imp 14807 89
all 14808
imp 14809 89
= 5055 18
imp 14811 89
all 14812
imp 14813 89
imp 14814 1314
all 14815
spec 166 5 1624
spec 14816 1 14817
spec 164 51 14818
= 169 12657
imp 14820 89
all 14821
imp 14822 89
= 14806 168
imp 14824 89
all 14825
imp 14826 89
+ 5005 1
= 14828 371
imp 14829 89
all 14830
imp 14831 89
= 14828 5
imp 14833 89
all 14834
imp 14835 89
imp 5861 14836
imp 14832 14837
+ 5042 1
= 14839 17
imp 14840 89
all 14841
imp 14842 89
= 14839 5
imp 14844 89
all 14845
imp 14846 89
imp 108 14847
imp 14843 14848
all 14849
spec 125 12657 1624
spec 14850 6 14851
spec 14838 12686 14852
= 12657 6
imp 12660 14836
spec 110 12657 1624
spec 14855 6 14856
subst 14461 6 10282 12675 14463
subst 12660 10282 6 14858 12658
mp 14854 14857 14859
mp 14827 14853 14860
= 7 12657
imp 14862 89
all 14863
imp 14864 89
= 737 168
imp 14866 89
all 14867
imp 14868 89
imp 186 5861
imp 14869 14870
spec 5874 193 5875
spec 14871 12686 14872
mp 173 14873 1624
= 193 12686
imp 12685 186
spec 110 193 1624
spec 14876 12686 14877
subst 12689 12686 304 12688 12703
subst 12685 304 12686 14879 12705
mp 14875 14878 14880
mp 14865 14874 14881
mp 14823 14861 14882
mp 14810 14819 14883
intro 14884
gen 14885
gen 14886
mp 341 14805 14887
intro 14888
= 1413 421
imp 14890 89
all 14891
imp 14892 89
* 112 64
= 14894 69
spec 14891 64 1624
* 127 3151
= 14897 1
* 326 5
* 3399 17
= 14900 1364
refl 14899
law 14902
subst 14901 326 17 1624 14903
= 1 14900
spec 4922 5 4923
subst 14905 14899 14894 14906 14903
subst 14898 14899 69 14904 14907
mp 14895 14896 14908
intro 14909
mp 14893 1624 14910
intro 14911
gen 14912
mp 329 1624 14913
intro 14914
dne 14915
intro 14916
gen 14917
gen 14918
gen 14919
mp 338 14889 14920
intro 14921
+ 12219 1
= 14923 69
imp 14924 89
all 14925
imp 14926 89
= 304 12219
imp 14928 89
all 14929
imp 14930 89
= 14923 5
imp 14932 89
all 14933
imp 14934 89
imp 14935 317
imp 14931 14936
spec 14566 12219 14567
spec 14937 59 14938
= 51 12219
= 51 1
imp 14941 317
spec 110 51 1624
spec 14942 12219 14943
= 1 12219
refl 12219
law 14946
subst 14945 12219 51 12234 14947
mp 14940 14944 14948
mp 14931 14939 14949
= 14923 148
imp 14951 89
all 14952
imp 14953 89
imp 317 14954
imp 565 14955
= 9652 3399
imp 14957 89
all 14958
imp 14959 89
imp 108 14960
imp 432 14961
all 14962
spec 9667 5 9668
spec 14963 51 14964
spec 14956 1 14965
mp 313 14966 1624
mp 317 14967 1624
mp 14927 14950 14968
intro 14969
intro 14970
gen 14971
gen 14972
mp 325 14922 14973
intro 14974
imp 97 308
spec 175 0 1624
spec 14976 1 14977
mp 97 14978 11705
gen 14979
mp 309 14975 14980
intro 14981
= 51 240
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 238 14987
imp 14988 89
= 51 259
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
imp 257 14994
imp 14995 89
s 4038
+ 14997 1
= 14998 273
imp 14999 89
all 15000
imp 15001 89
+ 278 4038
= 51 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 15002 15008
imp 15009 89
imp 14996 15010
imp 251 15011
all 15012
all 15013
imp 14989 89
imp 15014 15015
imp 15016 89
imp 15017 89
imp 14989 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
spec 300 51 1624
s 12219
= 232 15025
imp 15026 89
all 15027
imp 15028 89
* 1 15025
+ 15030 51
= 51 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15029 15036
imp 15037 89
* 168 51
s 15039
= 7 15040
imp 15041 89
all 15042
imp 15043 89
* 1 15040
+ 15045 5
= 51 15046
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 15044 15051
imp 15052 89
s 4043
+ 15054 1
* 271 51
s 15056
= 15055 15057
imp 15058 89
all 15059
imp 15060 89
* 1 15057
+ 15062 4043
= 51 15063
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15061 15068
imp 15069 89
imp 15053 15070
imp 251 15071
all 15072
all 15073
imp 15038 89
imp 15074 15075
imp 15076 89
imp 15077 89
imp 15038 15078
imp 15079 89
spec 15021 51 1624
+ 231 0
= 15082 15025
spec 15027 0 1624
= 15082 1
+ 51 51
= 1 15025
= 15025 1
= 1 15086
= 15086 1
+ 51 0
s 15091
= 15092 193
add0 51
law 15094
refl 15092
law 15096
subst 15093 15091 51 15095 15097
addS 51 0
law 15099
subst 15090 15092 231 15098 15100
refl 15086
law 15102
subst 15089 15086 231 15101 15103
= 15025 193
refl 15025
law 15106
subst 15105 12219 51 12234 15107
subst 15088 231 15086 15104 15108
subst 15087 15025 15086 15109 15107
+ 15086 0
add0 15086
law 15112
= 15082 12691
refl 15082
law 15115
subst 15114 231 15086 15104 15116
subst 15085 15111 15086 15113 15117
subst 15085 15086 15025 15110 15118
mp 15083 15084 15119
intro 15120
mp 15029 1624 15121
* 0 15025
+ 15123 51
= 51 15124
spec 15033 0 1624
= 1 15124
= 15124 1
+ 0 51
spec 3 51 1624
= 15124 12686
= 15123 1
* 0 15086
spec 49 15086 1624
= 15123 48
refl 15123
law 15136
subst 15135 15025 15086 15109 15137
subst 15132 15133 0 15134 15138
refl 15124
law 15140
subst 15131 15123 0 15139 15141
subst 15128 15129 51 15130 15142
subst 15127 15124 51 15143 15141
mp 15125 15126 15144
intro 15145
mp 15035 15122 15146
intro 15147
mp 15038 1624 15148
mp 15074 1624 8086
mp 15038 15150 15148
intro 15151
mp 15077 15149 15152
intro 15153
mp 15080 15081 15154
intro 15155
mp 15023 15024 15156
intro 15157
gen 15158
mp 303 14982 15159
intro 15160
imp 117 89
= 221 220
= 220 4005
= 17 112
imp 15164 15165
imp 12628 15166
= 4005 221
imp 15168 1595
imp 1314 15169
all 15170
spec 226 5 1624
spec 15171 17 15172
spec 15167 1 15173
imp 14593 436
spec 206 17 1624
spec 15175 5 15176
mp 15162 15177 1624
mp 447 15174 15178
* 112 6
= 1 15180
refl 220
law 15182
subst 15181 220 221 1624 15183
mp 15163 15179 15184
subst 2670 5 17 15185 2753
mp 37 1624 15186
intro 15187
= 4005 220
imp 15189 1656
imp 132 15190
* 127 193
= 15192 221
= 127 5
imp 15193 15194
imp 2626 15195
all 15196
spec 226 17 1624
spec 15197 5 15198
spec 15191 1 15199
mp 117 15200 1624
mp 222 15201 1624
mp 37 1624 15202
intro 15203
mp 15162 15188 15204
intro 15205
dne 15206
intro 15207
gen 15208
gen 15209
gen 15210
mp 230 15161 15211
intro 15212
= 13877 0
= 127 128
= 1 10296
refl 4728
law 15217
subst 15216 4728 112 11090 15218
subst 15215 0 1 14199 15219
subst 2334 113 17 1624 15220
intro 15221
= 14457 0
= 10763 0
imp 15224 191
spec 218 64 1624
spec 15225 1 15226
+ 3151 5
= 15228 1
= 1 14602
mulS 1 5
law 15231
refl 13877
law 15233
subst 15230 13877 14457 15232 15234
subst 15229 13877 0 1624 15235
mp 15223 15227 15236
mp 191 15222 15237
intro 15238
+ 15180 13877
+ 15180 0
= 15240 15241
+ 1 14602
= 15243 12691
= 14602 0
imp 15244 15245
+ 1 14607
= 15247 13
= 14607 5
imp 15248 15249
all 15250
spec 46 13877 1624
spec 15251 0 15252
spec 15246 15180 15253
* 127 168
+ 15255 14602
= 15256 1
* 113 6
* 5054 168
= 15259 1
* 17 6
* 112 168
= 15262 1
+ 15255 0
= 1 15264
add0 15180
law 15266
refl 15241
law 15268
subst 15265 15241 15180 15267 15269
= 1 15255
refl 15180
law 15272
subst 15271 15180 15261 1624 15273
subst 15263 15180 15241 15270 15274
* 1 168
= 15259 15276
refl 15258
law 15278
subst 15277 113 17 1624 15279
subst 15260 15261 15241 15275 15280
+ 4043 112
+ 64 15282
+ 1 15283
= 1 15259
* 5001 10282
+ 5 127
* 15287 4972
= 15288 1
+ 1 64
+ 15290 15282
+ 12927 1
+ 5 10763
= 15292 15293
spec 22 64 10067
spec 15294 15282 15295
* 1 10282
* 112 10282
+ 15297 15298
* 5 4972
* 127 4972
+ 15300 15301
= 15302 1
+ 15290 15298
+ 12927 15301
= 15305 15292
= 15301 1
+ 112 4043
spec 10512 4043 10513
+ 10926 148
* 127 51
+ 15311 146
= 15312 1
+ 112 148
+ 127 146
= 15315 128
refl 15314
law 15317
subst 15316 148 4043 4059 15318
= 15312 13212
spec 53 112 1624
refl 15310
law 15322
subst 15320 10926 112 15321 15323
subst 15313 15314 15308 15319 15324
* 127 304
+ 15311 1413
= 15326 15327
spec 12997 51 12998
spec 15328 5 15329
subst 15307 15310 15308 15325 15330
subst 15307 15308 15282 15309 15331
refl 15304
law 15333
subst 15306 15298 15282 15332 15334
+ 1 15301
= 15302 15336
= 15300 1
+ 52 64
+ 10118 3151
+ 1 3151
= 15340 15341
refl 15339
law 15343
subst 15342 52 1 10179 15344
spec 10186 5 10187
subst 15338 15339 15290 15345 15346
refl 15299
law 15348
subst 15337 15297 15290 15347 15349
subst 15303 15304 15291 15335 15350
* 15287 1
+ 59 1413
= 15352 15353
spec 79 112 10197
spec 15354 10282 15355
subst 15289 15299 15291 15351 15356
subst 15289 15291 15284 15296 15357
* 5001 6
* 15287 168
= 15360 15352
refl 15359
law 15362
subst 15361 6 10282 12675 15363
spec 10512 1 10513
subst 15277 113 5001 15365 15279
subst 15260 15359 15286 15364 15366
subst 15260 15286 15284 15358 15367
subst 15285 15258 15284 15368 15279
+ 15282 15290
+ 4022 127
+ 15371 12927
= 15372 1
+ 64 112
+ 1 15374
+ 4043 15375
+ 3151 127
+ 5 15377
+ 4022 15378
= 15379 1
+ 4043 15374
+ 1 15381
+ 4022 15377
+ 5 15383
= 15384 8
+ 4022 10763
+ 3151 12085
= 15386 15387
spec 13104 64 13105
spec 15388 112 15389
refl 15382
law 15391
subst 15385 15381 15283 15390 15392
spec 13104 1 13105
spec 12087 15374 15394
subst 15380 15382 15284 15393 15395
+ 112 15290
+ 4043 15397
+ 127 12927
+ 4022 15399
= 15400 12085
= 15399 1
+ 112 64
+ 1 15403
+ 127 3151
+ 5 15405
= 15406 8
spec 10512 64 10513
refl 15404
law 15409
subst 15407 15403 15374 15408 15410
spec 5037 64 10532
subst 15402 15404 15375 15411 15412
refl 15398
law 15414
subst 15401 15397 15375 15413 15415
+ 15371 1
+ 4022 128
= 15417 15418
+ 869 5
+ 15420 1
= 15421 13100
all 15422
spec 23 4043 1624
spec 15423 112 15424
spec 15419 15290 15425
subst 15373 15398 15376 15416 15426
subst 15373 15376 15284 15396 15427
+ 15282 13877
+ 15371 14602
= 15430 15417
= 14602 1
= 14602 59
subst 15433 6 10282 12675 15234
subst 15432 15297 15290 15347 15434
refl 15429
law 15436
subst 15431 13877 15290 15435 15437
= 15256 15243
= 15255 1
= 15255 1413
subst 15441 6 10282 12675 15273
subst 15440 15298 15282 15332 15442
refl 15240
law 15444
subst 15439 15180 15282 15443 15445
subst 15257 15429 15370 15438 15446
subst 15257 15370 15284 15428 15447
subst 15257 15284 15258 15369 15448
subst 15257 15258 15241 15281 15449
mp 15242 15254 15450
mp 15214 15239 15451
mp 1656 1624 15452
intro 15453
gen 15454
mp 116 1624 15455
intro 15456
dne 15457
intro 15458
intro 15459
gen 15460
gen 15461
gen 15462
mp 227 15213 15463
intro 15464
+ 5 193
= 15466 0
= 193 0
imp 15467 15468
imp 217 15469
all 15470
= 12691 0
imp 15472 1453
ind 217
intro 2919
mp 15473 15474 15475
= 9 0
nz 8
law 15478
s 18
= 15480 1
+ 17 6
= 1 15482
addS 5 1
law 15484
refl 15466
law 15486
subst 15483 15466 9 15485 15487
subst 15481 15466 0 1624 15488
mp 15477 15479 15489
intro 15490
dne 15491
intro 15492
intro 15493
gen 15494
mp 15471 15476 15495
gen 15496
mp 219 15465 15497
intro 15498
spec 5874 1 5875
spec 11699 5 15500
spec 6962 1 6963
mp 108 15502 1624
mp 187 15503 1624
mp 186 15501 15504
mp 204 15505 1624
mp 8067 8068 15506
intro 15507
dne 15508
intro 15509
intro 15510
gen 15511
gen 15512
mp 215 15499 15513
intro 15514
mp 192 14192 1624
= 634 112
imp 15517 89
all 15518
imp 15519 89
spec 15518 1 1624
+ 633 5
= 15522 1
= 1 133
refl 135
law 15525
subst 15524 135 17 1624 15526
subst 5542 17 135 15527 5550
= 15522 128
+ 51 5001
+ 112 193
+ 127 6
= 1 15532
= 15532 1
+ 127 10282
= 15535 1
+ 51 5054
= 15537 304
refl 5033
law 15539
subst 15538 113 5001 15365 15540
+ 127 304
+ 51 128
= 15542 15543
spec 10524 51 10525
spec 15544 1 15545
subst 15536 5033 15530 15541 15546
= 15532 128
refl 15531
law 15549
subst 15548 193 304 12705 15550
subst 15534 5032 15530 15547 15551
subst 15533 15531 15530 15552 15550
+ 4974 1
+ 5030 5
= 15555 1
+ 5030 1
= 15557 15543
spec 12100 112 12101
spec 15558 1 15559
subst 15556 5033 15530 15541 15560
= 15522 13
refl 737
law 15563
subst 15562 371 4974 11100 15564
subst 15523 15554 15530 15561 15565
subst 15523 15530 15531 15553 15566
subst 15529 193 5 13431 15567
subst 15523 135 17 15528 15568
mp 11694 15521 15569
intro 15570
mp 15520 1624 15571
intro 15572
gen 15573
mp 196 15516 15574
intro 15575
dne 15576
mp 11697 1624 15577
intro 15578
= 112 113
subst 15580 0 1 14199 4734
subst 6157 25 5 1624 15581
mp 37 1624 15582
intro 15583
dne 15584
mp 11697 1624 15585
intro 15586
mp 192 15579 15587
intro 15588
dne 15589
mp 11697 1624 15590
intro 15591
gen 15592
mp 107 1624 15593
intro 15594
dne 15595
intro 15596
intro 15597
gen 15598
gen 15599
mp 211 15515 15600
intro 15601
imp 186 89
= 8 168
imp 15604 89
all 15605
imp 15606 89
imp 15603 15607
all 15608
imp 206 15609
all 15610
imp 97 89
imp 15612 14532
all 15613
ind 206
mp 97 1624 11705
intro 15616
dne 15617
intro 15618
gen 15619
mp 15614 15615 15620
= 25 371
imp 15622 89
all 15623
imp 15624 89
spec 175 1 1624
spec 174 17 15626
spec 15175 1 1624
= 634 6
imp 15629 89
all 15630
imp 15631 89
imp 707 15632
spec 175 17 1624
spec 15633 1 15634
mp 121 15635 1624
subst 5871 193 5 13431 15636
mp 11697 1624 15637
intro 15638
mp 360 15628 15639
mp 352 15627 15640
subst 14589 193 5 13431 15641
mp 15625 1624 15642
intro 15643
gen 15644
mp 196 15516 15645
intro 15646
dne 15647
mp 15607 1624 15648
intro 15649
spec 97 6 1624
subst 14516 0 1 14199 15651
mp 15607 1624 15652
intro 15653
mp 192 15650 15654
intro 15655
dne 15656
intro 15657
gen 15658
intro 15659
gen 15660
mp 15611 15621 15661
mp 207 15602 15662
intro 15663
imp 15468 89
= 6 193
imp 15666 89
all 15667
imp 15668 89
imp 15665 15669
imp 198 15670
all 15671
= 0 193
imp 15673 89
all 15674
imp 15675 89
imp 1466 15676
ind 198
dne 2921
intro 15679
mp 15677 15678 15680
= 193 193
spec 15667 1 1624
refl 193
law 15684
mp 15682 15683 15685
intro 15686
intro 15687
intro 15688
gen 15689
mp 15672 15681 15690
mp 199 15664 15691
intro 15692
mp 186 15501 1624
spec 110 1 1624
spec 109 5 15695
subst 2670 5 1 1624 2753
mp 4673 15696 15697
mp 204 15694 15698
mp 8067 8068 15699
intro 15700
intro 15701
gen 15702
gen 15703
mp 190 15693 15704
intro 15705
nz 1
law 15707
= 15466 12661
+ 1 6
= 15710 12691
= 6 0
imp 15711 15712
+ 1 168
= 15714 13
= 168 5
imp 15715 15716
all 15717
spec 46 193 1624
spec 15718 0 15719
spec 15713 5 15720
= 15482 1
= 1 4727
refl 12661
law 15724
subst 15723 12661 5 12665 15725
subst 12641 5 12661 15726 1624
+ 17 10282
= 15728 1
+ 17 304
= 15730 12650
spec 10366 51 10367
spec 15731 1 15732
subst 15729 11554 12638 12648 15733
= 15482 25
subst 15735 193 304 12705 15487
subst 15722 11553 12638 15734 15736
subst 15722 12638 7 12680 15737
subst 15722 7 12661 15727 15738
mp 15709 15721 15739
mp 15468 15708 15740
mp 89 1624 15741
intro 15742
gen 15743
mp 179 1624 15744
intro 15745
dne 15746
intro 15747
gen 15748
mp 182 15706 15749
intro 15750
spec 14867 1 1624
+ 371 5
= 15753 193
= 1 135
refl 25
law 15756
subst 15755 25 5 1624 15757
subst 2670 5 25 15758 2753
= 15753 1
+ 51 42
s 25
s 135
= 1 15763
= 15763 1
+ 42 51
+ 5 112
+ 15767 51
= 15768 1
+ 1 4972
spec 11555 17 11557
+ 1 5000
+ 5 5005
= 15773 8
refl 15772
law 15775
subst 15774 5000 4972 5004 15776
+ 15767 1
= 15778 10364
spec 22 17 10067
spec 15779 51 15780
subst 15769 15772 15770 15777 15781
subst 15769 15770 15761 15771 15782
s 42
= 1 15768
+ 42 0
s 15786
+ 15767 0
s 15788
= 15789 193
add0 42
law 15791
refl 15787
law 15793
subst 15790 15786 42 15792 15794
addS 42 0
law 15796
subst 15769 15787 15784 15795 15797
refl 15766
law 15799
subst 15785 15766 15784 15798 15800
= 15763 193
spec 5002 1 5003
refl 15762
law 15804
subst 15802 25 42 15803 15805
subst 15765 15784 15766 15801 15806
subst 15765 15766 15761 15783 15807
subst 15764 15762 15761 15808 15805
+ 4974 5
= 15810 1
+ 51 135
= 15812 304
refl 12650
law 15814
subst 15813 25 42 15803 15815
= 15554 5033
spec 12100 17 12101
spec 15817 1 15818
subst 15811 12650 15761 15816 15819
= 15753 13
refl 169
law 15822
subst 15821 168 4972 5020 15823
subst 15760 12649 15761 15820 15824
subst 15760 15761 15762 15809 15825
subst 15754 25 5 15759 15826
mp 170 15752 15827
intro 15828
mp 14869 1624 15829
intro 15830
gen 15831
mp 107 1624 15832
intro 15833
dne 15834
intro 15835
gen 15836
gen 15837
mp 176 15751 15838
intro 15839
spec 130 1 1624
+ 113 5
= 15842 18
= 5055 113
= 5054 112
imp 15844 15845
= 7518 8
= 7517 5
imp 15847 15848
all 15849
spec 40 113 1624
spec 15850 17 15851
spec 15846 5 15852
+ 5054 17
= 15854 1
+ 1 15767
+ 133 5
= 1 15857
= 15857 1
+ 4967 5
= 15860 1
+ 5 5001
spec 32 112 10382
+ 17 5054
= 15864 25
refl 10364
law 15866
subst 15865 113 5001 15365 15867
+ 4967 1
+ 17 128
= 15869 15870
spec 10025 112 10026
spec 15871 1 15872
subst 15861 10364 15862 15868 15873
subst 15861 15862 15856 15863 15874
= 15857 13
spec 10512 5 10513
refl 159
law 15878
subst 15876 135 15767 15877 15879
subst 15859 15778 15856 15875 15880
subst 15858 159 15856 15881 15879
+ 5001 5
+ 15287 17
= 15884 1
+ 1 135
+ 5 133
= 15887 8
refl 15886
law 15889
subst 15888 135 15767 15877 15890
+ 15287 1
= 15892 5036
spec 22 112 10067
spec 15893 5 15894
subst 15885 15886 15856 15891 15895
= 15854 42
refl 15842
law 15898
subst 15897 113 5001 15365 15899
subst 15855 15883 15856 15896 15900
subst 15855 15856 159 15882 15901
subst 15855 159 18 1624 15902
mp 15843 15853 15903
mp 114 15841 15904
intro 15905
mp 132 1624 15906
intro 15907
gen 15908
mp 162 1624 15909
intro 15910
dne 15911
intro 15912
gen 15913
gen 15914
gen 15915
mp 167 15840 15916
intro 15917
+ 1123 1
= 15919 146
imp 15920 89
all 15921
imp 15922 89
+ 4826 1
= 15924 1123
imp 15925 89
all 15926
imp 15927 89
+ 4043 1413
+ 1123 15929
= 15930 146
spec 15926 15929 1624
+ 4022 64
+ 4826 15933
= 15934 1043
= 1 9913
refl 547
law 15937
subst 15936 547 127 1624 15938
subst 8862 127 547 15939 8864
* 9913 5
+ 4022 15941
+ 4826 15942
* 9913 1
= 15943 15944
= 1 5054
refl 113
law 15947
subst 15946 113 17 1624 15948
subst 5542 17 113 15949 5550
= 15943 1
+ 4043 869
+ 4026 15952
+ 64 15953
* 547 113
* 9913 5054
= 1 15956
= 15956 1
+ 5 267
* 15959 5001
+ 17 584
* 15961 15287
= 15962 1
+ 64 4043
+ 4026 869
+ 15964 15965
+ 3151 4022
+ 922 6407
+ 15967 15968
= 15969 1
+ 4043 15965
+ 64 15971
+ 4022 15968
+ 3151 15973
= 15974 10763
+ 4022 9995
+ 922 12085
= 15976 15977
spec 13104 4026 13105
spec 15978 869 15979
refl 15972
law 15981
subst 15975 15971 15953 15980 15982
+ 15967 1
= 15984 15387
spec 10873 4043 10874
spec 15985 15965 15986
subst 15970 15972 15954 15983 15987
* 5 5001
* 267 5001
+ 15989 15990
* 17 15287
* 584 15287
+ 15992 15993
= 15994 1
+ 15964 15990
+ 15967 15993
= 15997 15984
= 15993 1
+ 1268 1123
+ 6283 4826
= 16001 1
+ 4026 1123
+ 922 4826
= 16004 9995
spec 10593 112 10594
refl 16003
law 16007
subst 16005 1123 869 16006 16008
+ 1 4826
= 16001 16010
refl 16000
law 16012
subst 16011 1268 4026 10595 16013
subst 16002 16003 15965 16009 16014
* 584 8
+ 6283 1539
= 16016 16017
* 591 8
* 591 5
+ 16020 1752
= 16019 16021
all 16022
spec 74 267 1624
spec 16023 1 16024
spec 16018 112 16025
subst 15999 16000 15965 16015 16026
refl 15996
law 16028
subst 15998 15990 15965 16027 16029
+ 1 15993
= 15994 16031
= 15992 1
+ 59 4043
+ 69 4022
= 16035 12949
refl 16034
law 16037
subst 16036 59 64 12145 16038
spec 10135 1 10136
spec 72 112 16040
subst 16033 16034 15964 16039 16041
refl 15991
law 16043
subst 16032 15989 15964 16042 16044
subst 15995 15996 15966 16030 16045
* 15961 1
+ 70 1539
= 16047 16048
* 135 1
+ 326 59
= 16050 16051
all 16052
spec 80 5 1624
spec 16053 267 16054
spec 16049 5001 16055
subst 15963 15991 15966 16046 16056
subst 15963 15966 15954 15988 16057
* 15959 113
* 15961 5054
= 16060 16047
refl 16059
law 16062
subst 16061 113 5001 15365 16063
* 1 5054
= 15956 16065
spec 10227 5 10228
refl 15955
law 16068
subst 16066 547 15959 16067 16069
subst 15958 16059 15960 16064 16070
subst 15958 15960 15954 16058 16071
subst 15957 15955 15954 16072 16069
+ 4026 4043
+ 64 16074
+ 869 16075
+ 922 4022
+ 3151 16077
+ 6407 16078
= 16079 1
+ 869 16074
+ 64 16081
+ 6407 16077
+ 3151 16083
= 16084 10763
= 16083 1
+ 869 4043
+ 4026 16087
+ 6407 4022
+ 922 16089
= 16090 9995
+ 6407 1
+ 1 6407
= 16092 16093
spec 15 869 1624
spec 16094 4043 16095
refl 16088
law 16097
subst 16091 16087 15952 16096 16098
+ 6407 9995
+ 922 16092
= 16100 16101
+ 6434 8
+ 6434 1
+ 5 16104
= 16103 16105
all 16106
spec 34 869 1624
spec 16107 4026 16108
spec 16102 4043 16109
subst 16086 16088 15953 16099 16110
refl 16082
law 16112
subst 16085 16081 15953 16111 16113
+ 6407 10763
+ 3151 16092
= 16115 16116
spec 16107 64 16108
spec 16117 16074 16118
subst 16080 16082 15954 16114 16119
* 547 1
+ 4043 16121
+ 869 16122
+ 6407 15942
= 16124 16092
= 15942 1
+ 64 4026
+ 4043 16127
+ 3151 922
+ 4022 16129
= 16130 1
+ 4043 4026
+ 64 16132
+ 4022 922
+ 3151 16134
= 16135 10763
spec 12950 4026 12951
refl 16133
law 16138
subst 16136 16132 16074 16137 16139
spec 15388 4026 15389
subst 16131 16133 16075 16140 16141
= 15942 12085
= 15941 1
* 15959 1
* 15961 5
= 16146 1
+ 59 1268
+ 69 6283
= 16149 1
+ 64 1268
+ 3151 6283
= 16152 10763
refl 16151
law 16154
subst 16153 1268 4026 10595 16155
= 16149 10599
refl 16148
law 16158
subst 16157 59 64 12145 16159
subst 16150 16151 16127 16156 16160
spec 16049 1 16055
subst 16147 16148 16127 16161 16162
= 15941 64
refl 16121
law 16165
subst 16164 547 15959 16067 16166
subst 16144 16145 16127 16163 16167
refl 16122
law 16169
subst 16143 16121 16127 16168 16170
subst 16126 16128 16075 16142 16171
refl 16123
law 16173
subst 16125 16122 16075 16172 16174
+ 1 15942
= 15943 16176
+ 1123 16122
refl 16178
law 16179
subst 16177 1123 869 16006 16180
subst 15951 16123 16076 16175 16181
subst 15951 16076 15954 16120 16182
subst 15951 15954 15955 16073 16183
subst 15945 113 17 15950 16184
subst 15935 547 127 15940 16185
mp 15931 15932 16186
intro 16187
mp 15928 1624 16188
intro 16189
gen 16190
mp 116 1624 16191
intro 16192
dne 16193
mp 15923 1624 16194
intro 16195
gen 16196
mp 131 1624 16197
intro 16198
dne 16199
intro 16200
intro 16201
gen 16202
gen 16203
gen 16204
gen 16205
mp 158 15918 16206
intro 16207
+ 4964 1
= 16209 133
imp 16210 89
all 16211
imp 16212 89
+ 1126 1
= 16214 4964
imp 16215 89
all 16216
imp 16217 89
+ 4964 8
= 16219 133
spec 16216 8 1624
+ 1126 18
= 16222 5001
+ 9913 1
= 16222 16224
= 16222 1
+ 5 5027
+ 1 16227
+ 547 113
+ 9913 5054
= 1 16230
= 16230 1
+ 15959 5001
+ 15961 15287
= 16234 1
+ 1 5027
+ 5 16236
spec 32 5027 10382
+ 267 5001
+ 5 16239
+ 584 15287
+ 17 16241
= 16242 25
= 16241 1
+ 1 4964
+ 5 1126
= 16246 8
spec 10227 112 10228
refl 16245
law 16249
subst 16247 4964 5027 16248 16250
+ 591 8
+ 5 1680
= 16252 16253
all 16254
spec 34 267 1624
spec 16255 1 16256
spec 4992 112 16257
subst 16244 16245 16236 16251 16258
refl 16240
law 16260
subst 16243 16239 16236 16259 16261
+ 15961 1
+ 17 1488
= 16263 16264
spec 10025 267 10026
spec 16265 5001 16266
subst 16235 16240 16237 16262 16267
subst 16235 16237 16228 16238 16268
+ 15959 113
+ 15961 5054
= 16271 16263
refl 16270
law 16273
subst 16272 113 5001 15365 16274
+ 1 5054
= 16230 16276
refl 16229
law 16278
subst 16277 547 15959 16067 16279
subst 16232 16270 16233 16275 16280
subst 16232 16233 16228 16269 16281
subst 16231 16229 16228 16282 16279
+ 5027 13
+ 127 584
+ 16285 10076
= 16286 1
+ 1 15959
+ 112 16288
+ 5 15961
+ 127 16290
= 16291 1
+ 112 15959
+ 1 16293
+ 127 15961
+ 5 16295
= 16296 8
+ 127 25
= 16298 15870
spec 10524 5 10525
spec 16299 267 16300
refl 16294
law 16302
subst 16297 16293 16227 16301 16303
spec 5037 15959 10532
subst 16292 16294 16228 16304 16305
+ 267 13
+ 112 16307
+ 584 10076
+ 127 16309
= 16310 128
= 16309 1
+ 1 547
+ 5 9913
= 16314 8
refl 16313
law 16316
subst 16315 547 15959 16067 16317
spec 4992 5 16257
subst 16312 16313 16288 16318 16319
refl 16308
law 16321
subst 16311 16307 16288 16320 16322
+ 16285 1
+ 127 1488
= 16324 16325
+ 547 1
= 16327 10521
all 16328
spec 23 112 1624
spec 16329 267 16330
spec 16326 13 16331
subst 16287 16308 16289 16323 16332
subst 16287 16289 16228 16306 16333
+ 5027 8
+ 16285 18
= 16336 16324
refl 16335
law 16338
subst 16337 8 13 10324 16339
+ 1 18
= 16222 16341
refl 16219
law 16343
subst 16342 4964 5027 16248 16344
subst 16226 16335 16284 16340 16345
subst 16226 16284 16228 16334 16346
subst 16226 16228 16229 16283 16347
subst 16225 113 17 15950 16348
subst 16223 547 127 15940 16349
mp 16220 16221 16350
intro 16351
mp 16218 1624 16352
intro 16353
gen 16354
mp 116 1624 16355
intro 16356
dne 16357
mp 16213 1624 16358
intro 16359
gen 16360
mp 131 1624 16361
intro 16362
dne 16363
intro 16364
intro 16365
gen 16366
gen 16367
gen 16368
gen 16369
mp 145 16208 16370
intro 16371
= 5035 17
spec 2374 8 1624
+ 267 18
= 16375 1
= 16375 13
= 1 7517
subst 16378 5054 112 1624 7639
refl 112
law 16380
subst 11888 112 5054 16379 16381
+ 1 15287
+ 7517 5
= 1 16384
= 16384 1
+ 7823 5
= 16387 1
+ 5 8895
spec 32 127 10382
+ 17 547
= 16391 25
spec 4981 1 4982
refl 5036
law 16394
subst 16392 128 8895 16393 16395
+ 7823 1
+ 17 1329
= 16397 16398
spec 10025 127 10026
spec 16399 1 16400
subst 16388 5036 16389 16396 16401
subst 16388 16389 16383 16390 16402
= 16384 13
spec 4981 5 4982
refl 5055
law 16406
subst 16404 5054 15287 16405 16407
subst 16386 15892 16383 16403 16408
subst 16385 5055 16383 16409 16407
+ 127 13
+ 267 10076
= 16412 1
+ 5 7517
= 16414 8
refl 16276
law 16416
subst 16415 5054 15287 16405 16417
spec 4993 1 4994
spec 10523 5 16419
subst 16413 16276 16383 16418 16420
= 16375 1329
refl 5035
law 16423
subst 16422 8 13 10324 16424
subst 16376 16411 16383 16421 16425
subst 16376 16383 5055 16410 16426
subst 16377 5054 112 16382 16427
subst 16376 113 17 15950 16428
mp 16373 16374 16429
intro 16430
mp 2376 1624 16431
intro 16432
gen 16433
mp 116 1624 16434
intro 16435
dne 16436
mp 1314 1624 16437
intro 16438
gen 16439
mp 116 1624 16440
intro 16441
dne 16442
intro 16443
intro 16444
gen 16445
gen 16446
gen 16447
mp 126 16372 16448
intro 16449
= 12661 1
spec 106 0 1624
= 4727 1
subst 16453 5 1 1624 12665
mp 16451 16452 16454
intro 16455
intro 16456
gen 16457
gen 16458
mp 111 16450 16459
intro 16460
= 12686 193
spec 100 51 1624
= 1 6
subst 16464 193 304 12705 15685
subst 12690 304 193 16465 12688
mp 16462 16463 16466
intro 16467
gen 16468
mp 103 16461 16469
intro 16470
spec 95 1 1624
spec 3 1 1624
mp 3 16472 16473
intro 16474
gen 16475
mp 98 16471 16476
intro 16477
= 12691 1
spec 90 0 1624
mp 16479 16480 12695
intro 16481
gen 16482
mp 93 16478 16483
intro 16484
* 69 193
* 17 221
= 16486 16487
imp 84 16488
all 16489
* 59 0
* 1 0
* 5 16492
= 16491 16493
ind 84
* 69 0
= 16496 1
* 5 0
* 17 0
= 16499 70
= 1 16498
mul0 1
law 16502
refl 16492
law 16504
subst 16501 16492 0 16503 16505
refl 16498
law 16507
subst 16500 0 16492 16506 16508
= 1 16499
mul0 5
law 16511
subst 16510 16498 0 16512 16508
subst 14193 16498 16493 16509 16513
mul0 59
law 16515
subst 16497 0 16493 16514 16516
mp 16494 16495 16517
* 421 6
= 16519 1
+ 82 69
* 421 5
+ 16522 421
= 16523 1
+ 83 69
+ 13353 421
= 16526 1
+ 59 5
* 17 16528
+ 69 17
* 112 16530
= 16531 326
= 1 15261
mulS 5 1
law 16534
refl 221
law 16536
subst 16533 221 16528 16535 16537
refl 16529
law 16539
subst 16532 16528 221 16538 16540
= 1 16531
+ 69 1
* 112 16543
+ 13353 326
= 16544 16545
spec 10939 59 10940
spec 16546 5 16547
subst 16542 16529 16525 16548 16540
subst 16527 16529 16487 16541 16549
= 16523 12444
refl 16521
law 16552
subst 16551 82 83 1624 16553
subst 16524 16525 16487 16550 16554
mulS 69 1
law 16556
subst 16520 16521 16487 16555 16557
intro 16558
gen 16559
mp 16490 16518 16560
gen 16561
gen 16562
mp 87 16485 16563
intro 16564
+ 112 17
* 16566 5
= 16567 1
* 1 18
* 5 16566
= 16570 1
+ 1364 64
+ 4043 3151
= 16573 1
+ 70 64
+ 148 3151
+ 148 1
= 16576 16577
spec 66 1 1624
spec 65 5 16579
refl 16575
law 16581
subst 16578 64 59 16580 16582
= 16573 15341
spec 65 17 16579
refl 16572
law 16586
subst 16584 1364 70 16585 16587
subst 16574 16575 77 16583 16588
* 5 113
+ 4043 59
= 16590 16591
spec 73 17 10171
spec 16592 5 16593
subst 16571 16572 77 16589 16594
* 16566 1
* 1 16566
= 16596 16597
spec 66 18 1624
spec 16598 1 16599
subst 16568 16569 77 16595 16600
gen 16601
gen 16602
gen 16603
mp 81 16565 16604
intro 16605
* 17 15466
+ 69 220
= 16607 16608
imp 72 16609
all 16610
* 5 12691
+ 59 16498
= 16612 16613
ind 72
* 17 12661
= 16616 1
= 69 1
+ 59 0
+ 69 0
= 16620 16543
refl 16619
law 16622
subst 16621 0 16498 16513 16623
= 1 16620
add0 59
law 16626
subst 16625 16619 59 16627 16623
subst 16618 16619 16613 16624 16628
= 16616 70
refl 16612
law 16631
subst 16630 12691 1 12695 16632
subst 16617 59 16613 16629 16633
mp 16614 16615 16634
* 112 15482
= 16636 1
* 17 9
* 112 15480
= 16639 1
+ 68 17
* 112 18
+ 16642 112
= 16643 1
+ 71 17
+ 421 148
+ 16646 112
= 16647 1
+ 70 17
+ 69 16649
+ 148 112
+ 421 16651
+ 421 1
= 16652 16653
mulS 17 1
law 16655
subst 15181 220 16649 16656 15183
refl 16650
law 16658
subst 16654 16649 220 16657 16659
+ 16646 1
+ 421 16577
= 16661 16662
+ 4020 5
+ 16664 1
+ 4020 8
= 16665 16666
all 16667
spec 23 69 1624
spec 16668 70 16669
spec 16663 17 16670
subst 16648 16650 16608 16660 16671
= 16643 5001
refl 16641
law 16674
subst 16673 68 71 1624 16675
subst 16644 16645 16608 16672 16676
mulS 17 8
law 16678
subst 16640 16641 16608 16677 16679
= 16636 326
refl 16607
law 16682
subst 16681 15466 9 15485 16683
subst 16637 16638 16608 16680 16684
intro 16685
gen 16686
mp 16611 16635 16687
gen 16688
gen 16689
mp 75 16606 16690
intro 16691
= 221 14219
imp 65 16693
all 16694
= 16492 48
ind 65
= 16498 1
* 0 5
= 1 16699
spec 49 1 1624
refl 48
law 16702
subst 16700 48 0 16701 16703
subst 16698 0 48 16704 16503
mp 16696 16697 16705
= 15261 1
= 16530 1
+ 64 5
* 6 17
= 1 16710
spec 62 1 1624
spec 61 5 16712
refl 14219
law 16714
subst 16711 14219 16709 16713 16715
= 16530 42
refl 16528
law 16718
subst 16717 59 64 1624 16719
subst 16708 16709 14219 16716 16720
subst 16707 16528 14219 16721 16535
intro 16722
gen 16723
mp 16695 16706 16724
gen 16725
mp 67 16692 16726
intro 16727
* 6 193
+ 221 193
= 16729 16730
imp 61 16731
all 16732
+ 16492 0
= 14342 16734
ind 61
= 14346 1
+ 16498 0
= 1 16738
add0 16492
law 16740
refl 16734
law 16742
subst 16739 16734 16492 16741 16743
subst 14193 16492 16734 16744 16506
subst 16737 0 16734 16745 14350
mp 16735 16736 16746
* 168 6
= 16748 1
+ 12914 168
= 16750 1
+ 60 6
+ 69 5
+ 16753 168
= 16754 1
+ 60 5
s 16756
+ 16753 17
s 16758
= 16759 1
+ 16528 1
s 16761
+ 16530 5
s 16763
= 16764 1
+ 16528 193
+ 16530 6
= 16767 15710
refl 16766
law 16769
subst 16768 16528 221 16538 16770
= 1 16767
addS 16528 1
law 16773
subst 16772 16766 16762 16774 16770
subst 16765 16766 16730 16771 16775
= 16759 193
+ 16753 1
+ 16543 5
= 16778 16779
+ 517 1
+ 16653 5
= 16781 16782
all 16783
spec 29 59 1624
spec 16784 1 16785
spec 16780 5 16786
refl 16757
law 16788
subst 16777 16756 16761 16787 16789
subst 16760 16762 16730 16776 16790
addS 60 5
law 16792
subst 16755 16757 16730 16791 16793
= 16750 15714
subst 16795 58 60 1624 14470
subst 16751 16752 16730 16794 16796
mulS 6 1
law 16798
subst 16749 14468 16730 16797 16799
intro 16800
gen 16801
mp 16733 16747 16802
gen 16803
mp 63 16728 16804
intro 16805
* 51 193
= 16807 193
imp 56 16808
all 16809
* 51 0
= 16811 0
ind 56
mul0 51
law 16814
mp 16812 16813 16815
* 51 6
= 16817 1
+ 55 51
+ 233 51
= 16820 1
+ 55 0
s 16822
+ 233 0
s 16824
= 16825 1
s 55
= 234 193
refl 16827
law 16829
subst 16828 55 1 1624 16830
= 16825 193
add0 55
law 16833
refl 16823
law 16835
subst 16832 16822 55 16834 16836
subst 16826 16827 193 16831 16837
addS 55 0
law 16839
subst 16821 16823 193 16838 16840
mulS 51 1
law 16842
subst 16818 16819 193 16841 16843
intro 16844
gen 16845
mp 16810 16816 16846
mp 57 16806 16847
intro 16848
= 10118 1
+ 16492 1
+ 16498 5
= 16852 1
= 16852 13
refl 16851
law 16855
subst 16854 16492 0 16503 16856
subst 16853 2 1 16473 16857
mulS 1 0
law 16859
subst 16850 16851 1 16858 16860
gen 16861
mp 54 16849 16862
intro 16863
* 0 193
= 16865 0
imp 49 16866
all 16867
* 0 0
= 16869 0
ind 49
mul0 0
law 16872
mp 16870 16871 16873
* 0 6
= 16875 1
+ 48 0
+ 16699 0
= 16878 1
add0 48
law 16880
subst 16879 48 0 1624 16881
mulS 0 1
law 16883
subst 16876 16877 0 16882 16884
intro 16885
gen 16886
mp 16868 16874 16887
mp 50 16864 16888
intro 16889
= 113 25
imp 16891 1656
= 128 8
imp 16893 15194
all 16894
spec 40 17 1624
spec 16895 5 16896
spec 16892 1 16897
= 135 1
= 15767 1
spec 14 5 12687
subst 16900 13 8 16901 1624
subst 16899 42 8 16902 15803
mp 36 16898 16903
intro 16904
gen 16905
gen 16906
gen 16907
mp 47 16890 16908
intro 16909
+ 17 193
= 16911 15466
imp 16912 37
imp 38 16913
all 16914
= 12661 12691
imp 16916 104
ind 38
subst 16453 12691 1 12695 1624
subst 5385 12661 1 16919 15726
intro 16920
mp 16917 16918 16921
= 15762 9
inj 25 8
law 16924
+ 112 6
= 16926 1
subst 16927 15466 9 15485 1624
= 1 16926
addS 17 1
law 16930
refl 16911
law 16932
subst 16929 16911 15762 16931 16933
subst 15765 16911 9 16928 16934
mp 16923 16925 16935
mp 36 1624 16936
intro 16937
intro 16938
gen 16939
mp 16915 16922 16940
gen 16941
gen 16942
mp 41 16910 16943
intro 16944
+ 112 18
= 16946 1
+ 16566 5
= 16948 1
+ 10076 1
+ 17 112
+ 16951 1
= 16952 10790
spec 10025 17 10026
spec 16953 1 16954
= 16948 13
spec 5002 5 5003
refl 19
law 16958
subst 16956 18 10076 16957 16959
subst 16949 16950 31 16955 16960
= 1 16948
+ 16566 1
= 16963 10789
spec 5057 5 5058
spec 16964 1 16965
subst 16962 19 20 16966 16959
subst 16947 19 31 16961 16967
gen 16968
gen 16969
gen 16970
mp 35 16945 16971
intro 16972
+ 17 13
+ 135 17
= 1 16975
spec 5057 1 5058
spec 10024 5 16977
refl 26
law 16979
subst 16976 26 16974 16978 16980
= 16946 113
refl 20
law 16983
subst 16982 8 13 10324 16984
subst 16947 16974 26 16981 16985
subst 16949 20 26 16986 16966
gen 16987
gen 16988
gen 16989
mp 30 16973 16990
intro 16991
+ 18 193
+ 17 15466
= 16993 16994
imp 21 16995
all 16996
+ 8 0
+ 5 12691
= 16998 16999
ind 21
+ 18 0
= 17002 1
= 18 25
= 1 12661
refl 12691
law 17006
subst 17005 12691 1 12695 17007
refl 8
law 17009
subst 17004 1 12691 17008 17010
add0 8
law 17012
subst 17003 8 16999 17011 17013
mp 17000 17001 17014
+ 16566 6
= 17016 1
s 19
s 16948
= 17019 1
s 20
s 16946
= 17022 1
+ 17 9
+ 112 15480
= 17025 113
refl 17024
law 17027
subst 17026 9 15466 15488 17028
= 1 17025
addS 17 8
law 17031
subst 17030 17024 17021 17032 17028
subst 17023 17024 16994 17029 17033
= 17019 193
refl 17018
law 17036
subst 17035 19 20 1624 17037
subst 17020 17021 16994 17034 17038
addS 18 1
law 17040
subst 17017 17018 16994 17039 17041
intro 17042
gen 17043
mp 16997 17015 17044
gen 17045
gen 17046
mp 24 16992 17047
intro 17048
= 15466 12633
imp 14 17050
all 17051
= 12691 2
ind 14
+ 0 5
= 1 17055
refl 2
law 17057
subst 17056 2 1 16473 17058
subst 16451 1 2 17059 12695
mp 17053 17054 17060
s 13
= 1 12636
spec 11 1 1624
spec 10 5 17064
subst 17063 12633 17062 17065 12707
= 15480 193
refl 9
law 17068
subst 17067 8 13 1624 17069
subst 15481 17062 12633 17066 17070
subst 15722 9 12633 17071 15485
intro 17072
gen 17073
mp 17052 17061 17074
gen 17075
mp 16 17049 17076
intro 17077
+ 6 193
s 15466
= 17079 17080
imp 10 17081
all 17082
+ 193 0
= 17084 12692
ind 10
+ 6 0
= 17087 1
subst 15666 1 12691 17008 15685
add0 193
law 17090
subst 17088 193 12692 17089 17091
mp 17085 17086 17092
+ 168 6
= 17094 1
s 7
s 12639
= 17097 1
s 9
s 15480
= 17100 193
refl 17099
law 17102
subst 17101 9 15466 15488 17103
= 17097 193
refl 17096
law 17106
subst 17105 7 9 1624 17107
subst 17098 17099 17080 17104 17108
addS 6 1
law 17110
subst 17095 17096 17080 17109 17111
intro 17112
gen 17113
mp 17083 17093 17114
gen 17115
mp 12 17078 17116
intro 17117
+ 0 193
= 17119 193
imp 3 17120
all 17121
+ 0 0
= 17123 0
ind 3
add0 0
law 17126
mp 17124 17125 17127
+ 0 6
= 17129 1
s 2
s 17055
= 17132 193
refl 17131
law 17134
subst 17133 2 1 1624 17135
addS 0 1
law 17137
subst 17130 17131 193 17136 17138
intro 17139
gen 17140
mp 17122 17128 17141
mp 4 17118 17142"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n2 = n3))))))) :=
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
