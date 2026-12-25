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
z
= 0 1
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
s 22
+ 34 3
= 35 4
imp 36 10
all 37
imp 38 10
imp 5 39
imp 39 5
imp 41 10
imp 40 42
imp 43 10
imp 13 44
imp 33 45
all 46
all 47
all 48"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 94
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 142 94
imp 269 76
all 270
imp 271 76
* 94 1
+ 273 17
= 274 109
imp 275 76
all 276
imp 277 76
imp 278 76
imp 272 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
= 1 94
imp 262 286
= 7 94
imp 288 76
all 289
imp 290 76
+ 273 5
= 292 109
imp 293 76
all 294
imp 295 76
imp 296 76
imp 291 297
imp 298 76
imp 268 299
imp 300 76
imp 287 301
imp 302 76
imp 303 86
imp 285 304
all 305
all 306
all 307
all 308
= 5 0
= 1 17
imp 310 311
= 190 17
imp 313 76
all 314
imp 315 76
+ 63 5
= 317 94
imp 318 76
all 319
imp 320 76
imp 321 76
imp 200 322
imp 323 76
imp 316 324
imp 325 76
imp 312 326
imp 327 76
= 228 17
imp 329 76
all 330
imp 331 76
imp 332 311
imp 328 333
all 334
all 335
all 336
imp 311 332
hyp
mp 325 339 339
intro 340
intro 341
mp 327 339 342
intro 343
dne 344
mp 316 345 339
mp 200 339 339
intro 347
intro 348
mp 323 346 349
intro 350
dne 351
subst 291 1 17 339 352
intro 353
mp 338 339 354
= 205 94
imp 356 76
all 357
imp 358 76
imp 359 286
imp 303 360
= 1 109
imp 310 362
= 317 206
imp 364 76
all 365
imp 366 76
imp 367 76
imp 200 368
imp 369 76
imp 316 370
imp 371 76
imp 363 372
imp 373 76
+ 207 1
= 375 17
imp 376 76
all 377
imp 378 76
imp 379 362
imp 374 380
all 381
spec 336 17 339
spec 382 5 383
spec 361 1 384
mp 328 385 339
mp 332 386 339
intro 387
mp 333 355 388
intro 389
intro 390
intro 391
gen 392
gen 393
gen 394
intro 395
= 17 17
imp 310 397
+ 63 94
= 399 94
imp 400 76
all 401
imp 402 76
imp 403 76
imp 332 404
imp 405 76
imp 316 406
imp 407 76
imp 398 408
imp 409 76
= 94 0
= 5 109
imp 411 412
= 190 109
imp 414 76
all 415
imp 416 76
= 142 109
imp 418 76
all 419
imp 420 76
* 109 1
+ 422 17
= 423 206
imp 424 76
all 425
imp 426 76
imp 427 76
imp 421 428
imp 429 76
imp 417 430
imp 431 76
imp 413 432
imp 433 76
imp 411 362
= 7 109
imp 436 76
all 437
imp 438 76
+ 422 5
= 440 206
imp 441 76
all 442
imp 443 76
imp 444 76
imp 439 445
imp 446 76
imp 417 447
imp 448 76
imp 435 449
imp 450 76
imp 451 86
imp 434 452
all 453
= 5 206
imp 262 455
v n6
= 274 457
imp 458 76
all 459
imp 460 76
imp 461 76
imp 272 462
imp 463 76
imp 268 464
imp 465 76
imp 456 466
imp 467 76
= 1 206
imp 262 469
= 292 457
imp 471 76
all 472
imp 473 76
imp 474 76
imp 291 475
imp 476 76
imp 268 477
imp 478 76
imp 470 479
imp 480 76
imp 481 86
imp 468 482
all 483
all 484
spec 308 17 339
spec 485 5 486
spec 454 1 487
spec 305 17 488
mp 328 489 339
refl 17
law 491
intro 492
mp 398 339 493
mp 332 339 339
* 5 0
+ 496 17
= 497 17
spec 401 0 339
* 17 0
+ 500 94
= 501 1
+ 0 17
spec 3 17 339
+ 1 94
= 501 505
mul0 5
law 507
refl 497
law 509
subst 506 496 0 508 510
subst 502 503 17 504 511
mp 498 499 512
intro 513
mp 403 495 514
intro 515
intro 516
mp 407 494 517
intro 518
mp 410 490 519
intro 520
intro 521
gen 522
gen 523
gen 524
mp 337 396 525
intro 526
imp 262 76
= 228 109
imp 529 76
all 530
imp 531 76
imp 532 276
imp 533 76
= 94 17
imp 232 425
imp 536 76
imp 535 76
imp 86 538
= 205 206
imp 540 76
all 541
imp 542 76
+ 243 94
= 544 206
imp 545 76
imp 543 546
imp 547 76
= 375 457
imp 549 76
all 550
imp 551 76
* 206 17
+ 553 109
= 554 457
imp 555 76
imp 552 556
imp 557 76
= 7 457
imp 559 76
all 560
imp 561 76
* 206 5
+ 563 1
= 564 457
imp 565 76
imp 562 566
imp 567 76
= 109 1
imp 569 76
imp 37 570
imp 571 76
imp 568 572
imp 558 573
s 457
+ 575 1
v n7
= 576 577
imp 578 76
all 579
imp 580 76
* 457 94
+ 582 206
= 583 577
imp 584 76
imp 581 585
imp 586 76
= 7 577
imp 588 76
all 589
imp 590 76
* 457 5
+ 592 1
= 593 577
imp 594 76
imp 591 595
imp 596 76
= 206 1
imp 598 76
imp 249 599
imp 600 76
imp 597 601
imp 587 602
all 603
v n8
= 228 605
imp 606 76
all 607
imp 608 76
* 577 109
+ 610 17
= 611 605
imp 612 76
imp 609 613
imp 614 76
= 7 605
imp 616 76
all 617
imp 618 76
* 577 5
+ 620 1
= 621 605
imp 622 76
imp 619 623
imp 624 76
= 109 5
imp 626 251
imp 627 76
imp 625 628
imp 615 629
all 630
all 631
v n9
= 228 633
imp 634 76
all 635
imp 636 76
* 605 94
+ 638 17
= 639 633
imp 640 76
imp 637 641
imp 642 76
= 7 633
imp 644 76
all 645
imp 646 76
* 605 5
+ 648 1
= 649 633
imp 650 76
imp 647 651
imp 652 76
imp 653 253
imp 643 654
all 655
all 656
all 657
v n10
= 234 659
imp 660 76
imp 232 661
imp 662 76
= 244 659
imp 664 76
imp 242 665
imp 666 76
imp 667 253
imp 663 668
all 669
all 670
all 671
all 672
spec 260 206 339
spec 673 109 674
spec 658 5 675
spec 632 94 676
spec 604 1 677
spec 574 17 678
mp 548 679 339
mp 537 680 339
mp 535 339 339
intro 682
intro 683
mp 539 681 684
intro 685
dne 686
intro 687
mp 232 339 339
mp 424 689 339
intro 690
mp 537 688 691
mp 535 339 692
intro 693
gen 694
mp 426 339 695
intro 696
dne 697
intro 698
mp 427 339 339
intro 700
intro 701
mp 429 339 702
intro 703
dne 704
mp 427 699 705
intro 706
mp 421 339 339
intro 708
intro 709
mp 429 339 710
intro 711
dne 712
mp 421 707 713
intro 714
mp 431 339 339
intro 716
intro 717
mp 433 339 718
intro 719
dne 720
= 0 94
imp 722 76
= 2 109
imp 724 76
all 725
imp 726 76
= 0 1
imp 728 76
imp 729 194
imp 84 730
spec 183 0 339
spec 731 94 732
spec 84 94 339
mp 727 733 734
refl 0
law 736
subst 164 0 94 339 737
mp 411 339 738
intro 739
mp 723 735 740
mp 417 721 741
mp 430 715 742
intro 743
mp 532 339 339
mp 275 745 339
intro 746
mp 534 744 747
mp 37 339 748
intro 749
gen 750
mp 277 339 751
intro 752
dne 753
intro 754
mp 278 339 339
intro 756
intro 757
mp 280 339 758
intro 759
dne 760
mp 278 755 761
intro 762
mp 272 339 339
intro 764
intro 765
mp 280 339 766
intro 767
dne 768
mp 272 763 769
intro 770
mp 282 339 339
intro 772
intro 773
mp 284 339 774
intro 775
dne 776
= 0 17
imp 778 76
= 2 94
imp 780 76
all 781
imp 782 76
spec 731 17 732
spec 84 17 339
mp 783 784 785
subst 164 0 17 339 737
mp 262 339 787
intro 788
mp 779 786 789
mp 268 777 790
mp 281 771 791
mp 86 339 792
intro 793
= 1 5
mp 287 339 339
intro 796
intro 797
mp 302 339 798
intro 799
dne 800
mp 262 801 339
refl 1
law 803
subst 795 1 94 802 804
mp 264 339 339
intro 806
intro 807
mp 284 339 808
intro 809
dne 810
mp 262 811 339
subst 250 94 1 805 812
mp 86 339 813
intro 814
mp 528 794 815
intro 816
dne 817
intro 818
intro 819
gen 820
gen 821
gen 822
gen 823
mp 309 527 824
intro 825
= 206 166
imp 827 76
all 828
= 190 206
imp 830 76
all 831
imp 832 76
spec 195 109 339
= 190 227
imp 835 76
all 836
imp 837 76
= 190 204
imp 839 76
all 840
imp 841 76
= 205 5
imp 843 76
all 844
imp 845 76
imp 846 194
imp 842 847
imp 90 194
imp 316 849
all 850
spec 107 189 339
spec 851 141 852
spec 848 109 853
= 190 6
imp 855 76
all 856
imp 857 76
imp 84 858
spec 148 0 339
spec 859 17 860
mp 783 861 785
mp 838 854 862
intro 689
intro 864
mp 237 339 865
intro 866
dne 867
mp 232 863 868
mp 833 834 869
= 109 17
imp 249 76
imp 871 872
imp 873 76
= 205 6
imp 875 76
all 876
imp 877 76
* 166 109
+ 879 94
= 880 457
imp 881 76
imp 878 882
imp 883 76
* 166 17
+ 885 5
= 886 457
imp 887 76
imp 146 888
imp 889 76
= 95 206
imp 891 76
all 892
imp 893 76
+ 206 1
= 895 94
imp 896 76
all 897
imp 898 76
+ 457 1
= 900 5
imp 901 76
all 902
imp 903 76
= 8 457
imp 905 76
all 906
imp 907 76
imp 908 598
imp 904 909
spec 187 109 339
spec 910 17 911
= 228 141
imp 913 76
all 914
imp 915 76
* 6 94
+ 917 17
= 918 577
+ 51 109
= 920 577
= 8 109
imp 922 76
all 923
imp 924 76
imp 921 925
imp 919 926
imp 916 927
= 205 227
imp 929 76
all 930
imp 931 76
* 141 5
+ 933 94
= 934 605
* 141 1
+ 936 206
= 937 605
imp 938 177
imp 935 939
imp 932 940
all 941
= 375 204
imp 943 76
all 944
imp 945 76
* 227 5
+ 947 109
= 948 633
* 227 1
+ 950 17
= 951 633
imp 952 177
imp 949 953
imp 946 954
all 955
all 956
= 213 659
= 216 659
imp 959 177
imp 958 960
imp 211 961
all 962
all 963
all 964
v n11
= 213 966
= 216 966
imp 968 177
imp 967 969
imp 211 970
all 971
all 972
all 973
all 974
spec 225 457 339
spec 975 1 976
spec 965 5 977
spec 957 94 978
spec 942 17 979
spec 928 109 980
mp 146 981 339
mp 887 982 339
mp 881 983 339
mp 899 912 984
= 375 141
imp 986 76
all 987
imp 988 76
* 6 206
+ 990 109
= 991 577
+ 51 17
= 993 577
imp 994 908
imp 992 995
imp 989 996
= 576 227
imp 998 76
all 999
imp 1000 76
+ 933 206
= 1002 605
+ 936 94
= 1004 605
imp 1005 177
imp 1003 1006
imp 1001 1007
all 1008
s 577
+ 1010 1
= 1011 204
imp 1012 76
all 1013
imp 1014 76
+ 947 457
= 1016 633
imp 1017 953
imp 1015 1018
all 1019
all 1020
spec 965 94 977
spec 1021 5 1022
spec 1009 109 1023
spec 997 17 1024
mp 878 1025 339
mp 881 1026 339
mp 887 1027 339
mp 894 985 1028
mp 871 339 1029
+ 879 5
= 880 1031
+ 1 109
= 1033 42
imp 1034 871
+ 1 206
= 1036 13
= 206 5
imp 1037 1038
all 1039
spec 46 94 339
spec 1040 5 1041
spec 1035 879 1042
= 991 1
= 577 1
= 918 993
refl 109
law 1047
subst 469 109 17 1029 1048
refl 886
law 1050
subst 1046 17 109 1049 1051
= 1 918
subst 1053 886 457 339 1051
subst 1045 886 1031 1052 1054
subst 1044 457 1031 1055 339
mp 1032 1043 1056
mp 249 1030 1057
intro 1058
intro 1059
mp 887 339 339
intro 1061
intro 1062
mp 889 339 1063
intro 1064
dne 1065
mp 887 1060 1066
intro 1067
mp 146 339 339
intro 1069
intro 1070
mp 889 339 1071
intro 1072
dne 1073
mp 146 1068 1074
intro 1075
= 228 5
imp 1077 76
all 1078
imp 1079 76
* 1 94
+ 1081 17
= 1082 577
imp 1083 76
imp 1080 1084
imp 1085 76
subst 1086 206 166 339 339
mp 890 1076 1087
intro 1088
mp 881 339 339
intro 1090
intro 1091
mp 883 339 1092
intro 1093
dne 1094
mp 881 1089 1095
intro 1096
mp 878 339 339
intro 1098
intro 1099
mp 883 339 1100
intro 1101
dne 1102
mp 878 1097 1103
intro 1104
= 375 5
imp 1106 76
all 1107
imp 1108 76
* 1 206
+ 1110 109
= 1111 577
imp 1112 76
imp 1109 1113
imp 1114 76
subst 1115 206 166 339 339
mp 884 1105 1116
mp 874 339 1117
intro 1118
gen 1119
mp 829 870 1120
intro 1121
dne 1122
intro 1123
intro 1124
gen 1125
gen 1126
gen 1127
gen 1128
gen 1129
gen 1130
mp 261 826 1131
intro 1132
* 207 17
+ 1134 109
s 1135
+ 1136 1
= 1137 1135
imp 1138 76
all 1139
imp 1140 76
spec 154 213 339
* 207 5
+ 1143 94
+ 1144 1
= 1145 1135
imp 1146 76
all 1147
imp 1148 76
= 1137 1144
imp 1150 76
all 1151
imp 1152 76
* 575 94
+ 1154 206
s 1155
+ 1156 1
* 575 17
+ 1158 109
= 1157 1159
imp 1160 76
all 1161
imp 1162 76
+ 1159 1
= 1164 5
imp 1165 76
all 1166
imp 1167 76
= 1157 5
imp 1169 76
all 1170
imp 1171 76
imp 1168 1172
imp 1163 1173
* 1010 109
+ 1175 457
s 1176
+ 1177 1
= 1178 17
imp 1179 76
all 1180
imp 1181 76
= 1178 5
imp 1183 76
all 1184
imp 1185 76
imp 90 1186
imp 1182 1187
all 1188
s 213
spec 107 1190 339
spec 1189 216 1191
spec 1174 213 1192
+ 1134 207
+ 1194 1
= 1195 1144
imp 1196 76
all 1197
imp 1198 76
= 1137 1194
imp 1200 76
all 1201
imp 1202 76
+ 1154 575
= 1157 1204
imp 1205 76
all 1206
imp 1207 76
+ 1204 1
= 1209 5
imp 1210 76
all 1211
imp 1212 76
imp 1213 1172
imp 1208 1214
+ 212 204
spec 1189 1216 1191
spec 1215 216 1217
+ 1134 204
+ 1219 1
= 1220 1194
imp 1221 76
all 1222
imp 1223 76
= 1137 1219
imp 1225 76
all 1226
imp 1227 76
+ 1154 207
= 1157 1229
imp 1230 76
all 1231
imp 1232 76
+ 1229 1
= 1234 5
imp 1235 76
all 1236
imp 1237 76
imp 1238 1172
imp 1233 1239
+ 212 227
spec 1189 1241 1191
spec 1240 1216 1242
= 1190 1241
= 1136 1
imp 1245 1172
spec 92 1190 339
spec 1246 1241 1247
= 1 1219
addS 212 94
law 1250
refl 1241
law 1252
subst 1249 1241 1190 1251 1253
mp 1244 1248 1254
mp 1228 1243 1255
+ 1134 1
= 1257 1134
imp 1258 76
all 1259
imp 1260 76
+ 1154 1
= 1262 1154
imp 1263 76
all 1264
imp 1265 76
+ 1154 5
= 1234 1267
imp 1268 76
all 1269
imp 1270 76
imp 1109 1271
imp 1266 1272
+ 1175 1
= 1274 1175
imp 1275 76
all 1276
imp 1277 76
+ 1175 17
+ 1279 1
+ 1175 5
= 1280 1281
imp 1282 76
all 1283
imp 1284 76
imp 90 1285
imp 1278 1286
all 1287
s 605
* 1289 206
+ 1290 1
= 1291 94
imp 1292 76
all 1293
imp 1294 76
+ 1290 17
+ 1296 1
= 1297 117
imp 1298 76
all 1299
imp 1300 76
imp 90 1301
imp 1295 1302
all 1303
all 1304
spec 126 212 339
spec 1305 212 1306
spec 1288 227 1307
spec 1273 204 1308
spec 79 212 339
mp 1261 1309 1310
mp 211 1311 339
mp 1224 1256 1312
mp 1203 1218 1313
+ 1143 1
= 1315 1144
imp 1316 76
all 1317
imp 1318 76
= 1195 1143
imp 1320 76
all 1321
imp 1322 76
= 1209 1158
imp 1324 76
all 1325
imp 1326 76
+ 1158 1
= 1328 5
imp 1329 76
all 1330
imp 1331 76
imp 1332 1213
imp 1327 1333
+ 1175 1010
+ 1335 1
= 1336 17
imp 1337 76
all 1338
imp 1339 76
= 1336 5
imp 1341 76
all 1342
imp 1343 76
imp 90 1344
imp 1340 1345
all 1346
spec 107 1216 339
spec 1347 215 1348
spec 1334 216 1349
* 207 141
+ 1351 1
= 1352 1143
imp 1353 76
all 1354
imp 1355 76
= 1195 1351
imp 1357 76
all 1358
imp 1359 76
* 575 227
= 1209 1361
imp 1362 76
all 1363
imp 1364 76
+ 1361 1
= 1366 5
imp 1367 76
all 1368
imp 1369 76
imp 1370 1213
imp 1365 1371
* 204 6
spec 1347 1373 1348
spec 1372 215 1374
= 1216 1373
= 1194 1
imp 1377 1213
spec 92 1216 339
spec 1378 1373 1379
= 1 1351
mulS 204 5
law 1382
refl 1373
law 1384
subst 1381 1373 1216 1383 1385
mp 1376 1380 1386
mp 1360 1375 1387
= 375 207
imp 1389 76
all 1390
imp 1391 76
= 576 575
imp 1393 76
all 1394
imp 1395 76
* 575 5
= 1366 1397
imp 1398 76
all 1399
imp 1400 76
imp 1080 1401
imp 1396 1402
= 1011 1010
imp 1404 76
all 1405
imp 1406 76
* 1010 17
+ 1408 1
* 1010 5
= 1409 1410
imp 1411 76
all 1412
imp 1413 76
imp 90 1414
imp 1407 1415
all 1416
+ 1289 1
= 1418 94
imp 1419 76
all 1420
imp 1421 76
* 1289 17
+ 1423 1
= 1424 130
imp 1425 76
all 1426
imp 1427 76
imp 90 1428
imp 1422 1429
all 1430
all 1431
spec 139 204 339
spec 1432 204 1433
spec 1417 6 1434
spec 1403 1 1435
spec 79 204 339
mp 1392 1436 1437
mp 159 1438 339
mp 1356 1388 1439
mp 1323 1350 1440
= 216 216
spec 1317 17 339
refl 216
law 1444
mp 1442 1443 1445
intro 1446
mp 1319 1441 1447
mp 1199 1314 1448
mp 1153 1193 1449
= 216 213
= 1144 1
imp 1452 1168
spec 92 216 339
spec 1453 213 1454
= 1 1135
refl 213
law 1457
subst 1456 213 206 339 1458
subst 1452 206 213 1459 339
mp 1451 1455 1460
mp 1149 1450 1461
mp 1141 1142 1462
intro 1463
imp 177 76
spec 202 1 339
spec 201 5 1466
mp 1465 1467 339
mp 159 1464 1468
intro 1469
dne 1470
intro 1471
intro 1472
intro 1473
gen 1474
gen 1475
gen 1476
gen 1477
gen 1478
gen 1479
mp 226 1133 1480
intro 1481
imp 795 76
spec 183 1 339
spec 182 5 1484
imp 103 76
= 8 94
imp 1487 76
all 1488
imp 1489 76
imp 1486 1490
spec 179 5 339
spec 1491 1 1492
mp 173 1493 339
mp 177 1485 1494
imp 250 103
spec 92 5 339
spec 1496 1 1497
subst 795 1 5 339 804
mp 86 1498 1499
mp 90 339 1500
intro 1501
mp 1483 1495 1502
intro 1503
gen 1504
gen 1505
mp 203 1482 1506
intro 1507
spec 171 1 339
imp 194 729
spec 162 0 339
spec 1510 1 1511
mp 194 1512 339
subst 795 1 0 339 804
mp 728 1513 1514
intro 1515
mp 165 1509 1516
intro 1517
gen 1518
mp 196 1508 1519
intro 1520
= 142 17
imp 1522 76
all 1523
imp 1524 76
spec 154 5 339
imp 90 1080
imp 332 1527
= 205 17
imp 1529 76
all 1530
imp 1531 76
imp 90 846
imp 1532 1533
all 1534
spec 107 6 339
spec 1535 1 1536
spec 1528 5 1537
imp 251 1080
imp 103 1539
spec 183 5 339
spec 1540 1 1541
mp 90 1542 339
mp 160 1543 339
mp 159 1538 1544
mp 177 1545 339
mp 1525 1526 1546
intro 1547
dne 1548
intro 1549
intro 1550
gen 1551
gen 1552
mp 188 1521 1553
intro 1554
mp 165 1509 339
spec 357 1 339
+ 204 5
= 1558 1
= 1 115
refl 117
law 1561
subst 1560 117 17 339 1562
subst 286 17 117 1563 492
= 1558 110
refl 5
law 1566
subst 311 5 166 339 1567
+ 189 505
+ 94 166
+ 109 6
= 1 1571
= 1571 1
+ 94 190
+ 189 5
+ 109 1575
= 1576 1
+ 189 95
+ 109 5
+ 189 1579
= 1580 190
= 110 1033
spec 15 94 339
spec 1582 1 1583
refl 1578
law 1585
subst 1581 95 505 1584 1586
+ 109 190
+ 189 110
= 1588 1589
+ 206 8
+ 5 895
= 1591 1592
all 1593
spec 34 94 339
spec 1594 189 1595
spec 1590 1 1596
subst 1577 1578 1569 1587 1597
= 1571 110
= 6 1
+ 1 189
spec 15 1 339
spec 14 189 1602
+ 5 189
= 1 1604
= 1604 1
+ 1 0
s 1607
+ 5 0
s 1609
= 1610 166
add0 1
law 1612
refl 1608
law 1614
subst 1611 1607 1 1613 1615
addS 1 0
law 1617
subst 1606 1608 166 1616 1618
refl 1601
law 1620
subst 1605 1601 166 1619 1621
subst 1600 1601 190 1603 1622
refl 1570
law 1624
subst 1599 166 190 1623 1625
subst 1573 1574 1569 1598 1626
subst 1572 1570 1569 1627 1625
+ 189 94
+ 1629 1
+ 189 109
+ 1631 5
= 1632 1
+ 1631 1
= 1634 1589
+ 1575 1
+ 189 8
= 1636 1637
all 1638
spec 23 189 339
spec 1639 94 1640
spec 1635 1 1641
subst 1633 1578 1569 1587 1642
= 1558 13
= 204 1
+ 94 189
spec 1582 189 1583
+ 109 189
= 1 1648
= 1648 1
+ 94 0
s 1651
+ 109 0
s 1653
= 1654 166
add0 94
law 1656
refl 1652
law 1658
subst 1655 1651 94 1657 1659
addS 94 0
law 1661
subst 1650 1652 227 1660 1662
refl 1646
law 1664
subst 1649 1646 227 1663 1665
subst 1645 1646 1629 1647 1666
refl 228
law 1668
subst 1644 227 1629 1667 1669
subst 1559 1630 1569 1643 1670
subst 1559 1569 1570 1628 1671
subst 1565 166 5 1568 1672
subst 1559 117 17 1564 1673
mp 329 1557 1674
intro 1675
mp 359 339 1676
intro 1677
gen 1678
mp 169 1556 1679
intro 1680
dne 1681
mp 332 339 1682
intro 1683
= 94 1
= 94 95
= 1 1651
+ 17 0
add0 17
law 1689
refl 1688
law 1691
subst 1687 1688 17 1690 1692
subst 1686 0 1 1514 1693
subst 1685 25 5 339 1694
mp 37 339 1695
intro 1696
dne 1697
mp 332 339 1698
intro 1699
mp 165 1684 1700
intro 1701
dne 1702
mp 332 339 1703
intro 1704
gen 1705
mp 89 339 1706
intro 1707
dne 1708
intro 1709
intro 1710
gen 1711
gen 1712
mp 184 1555 1713
intro 1714
imp 159 76
= 8 141
imp 1717 76
all 1718
imp 1719 76
imp 1716 1720
all 1721
imp 179 1722
all 1723
imp 84 76
= 8 0
imp 1726 76
all 1727
imp 1728 76
imp 1725 1729
all 1730
ind 179
spec 84 1 339
mp 84 339 1733
intro 1734
dne 1735
intro 1736
gen 1737
mp 1731 1732 1738
= 25 227
imp 1740 76
all 1741
imp 1742 76
= 8 204
imp 1744 76
all 1745
imp 1746 76
spec 148 1 339
spec 147 17 1748
= 110 5
imp 1750 76
all 1751
imp 1752 76
imp 1753 76
imp 1754 925
spec 1755 1 339
imp 1753 878
spec 148 17 339
spec 1757 1 1758
mp 103 1759 339
subst 846 166 5 1568 1760
mp 332 339 1761
intro 1762
mp 1486 1756 1763
mp 1490 1749 1764
subst 1747 166 5 1568 1765
mp 1743 339 1766
intro 1767
gen 1768
mp 169 1556 1769
intro 1770
dne 1771
mp 1720 339 1772
intro 1773
= 8 227
imp 1775 76
all 1776
imp 1777 76
spec 84 6 339
subst 1778 0 1 1514 1779
mp 1720 339 1780
intro 1781
mp 165 1774 1782
intro 1783
dne 1784
intro 1785
gen 1786
intro 1787
gen 1788
mp 1724 1739 1789
mp 180 1715 1790
intro 1791
= 166 0
imp 1793 76
= 6 166
imp 1795 76
all 1796
imp 1797 76
imp 1794 1798
imp 171 1799
all 1800
= 0 0
imp 1802 76
= 0 166
imp 1804 76
all 1805
imp 1806 76
imp 1803 1807
ind 171
mp 1802 339 737
intro 1810
dne 1811
intro 1812
mp 1808 1809 1813
= 166 166
spec 1796 1 339
refl 166
law 1817
mp 1815 1816 1818
intro 1819
intro 1820
intro 1821
gen 1822
mp 1801 1814 1823
mp 172 1792 1824
intro 1825
mp 159 1538 339
spec 92 1 339
spec 91 5 1828
subst 311 5 1 339 1567
mp 795 1829 1830
mp 177 1827 1831
mp 1525 1526 1832
intro 1833
intro 1834
gen 1835
gen 1836
mp 163 1826 1837
intro 1838
nz 1
law 1840
+ 5 166
= 1842 1609
+ 1 6
= 1844 1607
= 6 0
imp 1845 1846
+ 1 141
= 1848 13
= 141 5
imp 1849 1850
all 1851
spec 46 166 339
spec 1852 0 1853
spec 1847 5 1854
+ 17 6
= 1856 1
+ 141 5
= 1858 1
= 1 1688
add0 5
law 1861
refl 1609
law 1863
subst 1860 1609 5 1862 1864
subst 1859 5 1609 1865 339
+ 189 13
= 1 1858
+ 189 17
+ 1869 5
= 1870 1
+ 189 18
= 1872 190
= 25 42
spec 15 5 339
spec 1874 1 1875
refl 1637
law 1877
subst 1873 8 13 1876 1878
+ 1869 1
+ 189 25
= 1880 1881
spec 1639 5 1640
spec 1882 1 1883
subst 1871 1637 1867 1879 1884
= 1858 13
= 141 1
spec 1874 189 1875
+ 17 189
= 1 1889
= 1889 1
s 1688
= 1892 166
refl 1610
law 1894
subst 1893 1609 5 1862 1895
addS 5 0
law 1897
subst 1891 1610 6 1896 1898
refl 1604
law 1900
subst 1890 1604 6 1899 1901
subst 1887 1604 1575 1888 1902
refl 7
law 1904
subst 1886 6 1575 1903 1905
subst 1859 1636 1867 1885 1906
subst 1868 7 1867 1907 1905
+ 5 190
+ 17 1575
= 1910 1
+ 17 190
= 1912 1881
+ 94 8
+ 5 95
= 1914 1915
all 1916
spec 34 5 339
spec 1917 189 1918
spec 1913 1 1919
subst 1911 1637 1867 1879 1920
= 1856 25
refl 1842
law 1923
subst 1922 166 190 1623 1924
subst 1857 1909 1867 1921 1925
subst 1857 1867 7 1908 1926
subst 1857 7 1609 1866 1927
mp 1843 1855 1928
mp 1793 1841 1929
mp 76 339 1930
intro 1931
gen 1932
mp 152 339 1933
intro 1934
dne 1935
intro 1936
gen 1937
mp 155 1839 1938
intro 1939
spec 914 1 339
+ 227 5
= 1942 166
= 1 117
refl 25
law 1945
subst 1944 25 5 339 1946
subst 311 5 25 1947 1567
= 1942 1
+ 189 42
s 25
s 117
= 1 1952
= 1952 1
+ 42 189
+ 5 94
+ 1956 189
= 1957 1
+ 1 1869
= 1909 1637
spec 34 1 339
spec 33 189 1961
spec 1960 17 1962
+ 1 1889
+ 5 1646
= 1965 8
= 95 505
spec 15 17 339
spec 1967 189 1968
refl 1964
law 1970
subst 1966 1889 1869 1969 1971
+ 1956 1
= 1973 1915
spec 23 1 339
spec 22 17 1975
spec 1974 189 1976
subst 1958 1964 1959 1972 1977
subst 1958 1959 1950 1963 1978
s 42
= 1 1957
+ 42 0
s 1982
+ 1956 0
s 1984
= 1985 166
add0 42
law 1987
refl 1983
law 1989
subst 1986 1982 42 1988 1990
addS 42 0
law 1992
subst 1958 1983 1980 1991 1993
refl 1955
law 1995
subst 1981 1955 1980 1994 1996
= 1952 166
spec 1967 1 1968
refl 1951
law 2000
subst 1998 25 42 1999 2001
subst 1954 1980 1955 1997 2002
subst 1954 1955 1950 1979 2003
subst 1953 1951 1950 2004 2001
+ 1629 5
= 2006 1
+ 189 117
= 2008 190
refl 1881
law 2010
subst 2009 25 42 1999 2011
= 1630 1578
spec 1639 17 1640
spec 2013 1 2014
subst 2007 1881 1950 2012 2015
= 1942 13
= 227 1
= 1 1646
= 1646 1
= 1652 166
refl 1892
law 2022
subst 2021 1688 17 1690 2023
addS 17 0
law 2025
subst 2020 1892 141 2024 2026
refl 1889
law 2028
subst 2019 1889 141 2027 2029
subst 2018 1889 1869 1969 2030
refl 142
law 2032
subst 2017 141 1869 2031 2033
subst 1949 1880 1950 2016 2034
subst 1949 1950 1951 2005 2035
subst 1943 25 5 1948 2036
mp 143 1941 2037
intro 2038
mp 916 339 2039
intro 2040
gen 2041
mp 89 339 2042
intro 2043
dne 2044
intro 2045
gen 2046
gen 2047
mp 149 1940 2048
intro 2049
* 206 94
+ 2051 1
= 2052 128
imp 2053 76
all 2054
imp 2055 76
* 457 109
+ 2057 1
= 2058 2051
imp 2059 76
all 2060
imp 2061 76
* 5 94
+ 2063 422
+ 2051 2064
= 2065 128
spec 2060 2064 339
* 17 109
+ 2068 57
+ 2057 2069
= 2070 1081
+ 206 5
+ 457 17
= 1 2073
refl 2072
law 2075
subst 2074 2072 109 339 2076
subst 469 109 2072 2077 1048
* 2073 5
+ 2068 2079
+ 2057 2080
* 2073 1
= 2081 2082
= 1 1579
refl 95
law 2085
subst 2084 95 17 339 2086
subst 286 17 95 2087 492
= 2081 1
* 94 206
+ 2063 2090
+ 1110 2091
+ 57 2092
* 2072 95
* 2073 1579
= 1 2095
= 2095 1
+ 5 206
* 2098 505
+ 17 457
+ 5 109
* 2100 2101
= 2102 1
+ 57 2063
+ 1110 2090
+ 2104 2105
* 5 17
+ 2107 2068
* 5 457
* 109 457
+ 2109 2110
+ 2108 2111
= 2112 1
+ 2063 2105
+ 57 2114
+ 2068 2111
+ 2107 2116
+ 2107 1
= 2117 2118
+ 2109 1
+ 2068 2120
+ 2068 1
+ 2109 2122
= 2121 2123
+ 2090 8
+ 2090 1
+ 5 2126
= 2125 2127
all 2128
spec 34 2063 339
spec 2129 1110 2130
spec 2124 2090 2131
refl 2115
law 2133
subst 2119 2114 2092 2132 2134
+ 2108 1
+ 2107 2122
= 2136 2137
* 17 94
+ 2139 5
+ 2140 1
+ 2139 8
= 2141 2142
all 2143
spec 23 57 339
spec 2144 2063 2145
spec 2138 2105 2146
subst 2113 2115 2093 2135 2147
* 5 505
* 206 505
+ 2149 2150
* 17 2101
* 457 2101
+ 2152 2153
= 2154 1
+ 2104 2150
+ 2108 2153
= 2157 2136
= 2153 1
* 206 1
+ 2160 2051
+ 592 2057
= 2162 1
+ 1110 2051
+ 2109 2057
= 2165 2120
* 457 1
* 1 457
= 2167 2168
spec 59 206 339
spec 2169 94 2170
refl 2164
law 2172
subst 2166 2051 2090 2171 2173
+ 1 2057
= 2162 2175
spec 2169 1 2170
refl 2161
law 2178
subst 2176 2160 1110 2177 2179
subst 2163 2164 2105 2174 2180
* 457 8
+ 592 2167
= 2182 2183
* 577 8
* 577 1
+ 620 2186
= 2185 2187
all 2188
spec 67 206 339
spec 2189 1 2190
spec 2184 94 2191
subst 2159 2161 2105 2181 2192
refl 2156
law 2194
subst 2158 2150 2105 2193 2195
+ 1 2153
= 2154 2197
= 2152 1
+ 52 2063
+ 62 2068
+ 1 2068
= 2201 2202
* 1 17
= 63 2204
spec 59 5 339
spec 2205 1 2206
refl 2200
law 2208
subst 2203 52 57 2207 2209
* 94 8
+ 130 273
= 2211 2212
all 2213
spec 67 5 339
spec 2214 1 2215
spec 65 94 2216
subst 2199 2200 2104 2210 2217
refl 2151
law 2219
subst 2198 2149 2104 2218 2220
subst 2155 2156 2106 2196 2221
* 2100 1
+ 63 2167
= 2223 2224
* 117 1
+ 273 52
= 2226 2227
all 2228
spec 73 5 339
spec 2229 206 2230
spec 2225 505 2231
subst 2103 2151 2106 2222 2232
subst 2103 2106 2093 2148 2233
* 2098 95
* 2100 1579
= 2236 2223
refl 2235
law 2238
subst 2237 95 505 1584 2239
* 1 1579
= 2095 2241
+ 1 457
= 900 2243
spec 15 206 339
spec 2244 5 2245
refl 2094
law 2247
subst 2242 2072 2098 2246 2248
subst 2097 2235 2099 2240 2249
subst 2097 2099 2093 2234 2250
subst 2096 2094 2093 2251 2248
+ 1110 2063
+ 57 2253
+ 2090 2254
+ 2109 2068
+ 2107 2256
+ 2110 2257
= 2258 1
+ 2090 2253
+ 57 2260
+ 2110 2256
+ 2107 2262
= 2263 2118
= 2262 1
+ 2090 2063
+ 1110 2266
+ 2110 2068
+ 2109 2268
= 2269 2120
+ 2110 1
+ 1 2110
= 2271 2272
spec 15 2090 339
spec 2273 2063 2274
refl 2267
law 2276
subst 2270 2266 2091 2275 2277
+ 2110 2120
+ 2109 2271
= 2279 2280
* 206 577
+ 2282 8
+ 2282 1
+ 5 2284
= 2283 2285
all 2286
spec 34 2090 339
spec 2287 1110 2288
spec 2281 2063 2289
subst 2265 2267 2092 2278 2290
refl 2261
law 2292
subst 2264 2260 2092 2291 2293
+ 2110 2118
+ 2107 2271
= 2295 2296
spec 2287 57 2288
spec 2297 2253 2298
subst 2259 2261 2093 2294 2299
* 2072 1
+ 2063 2301
+ 2090 2302
+ 2110 2080
= 2304 2271
= 2080 1
+ 57 1110
+ 2063 2307
+ 2107 2109
+ 2068 2309
= 2310 1
+ 2063 1110
+ 57 2312
+ 2068 2109
+ 2107 2314
= 2315 2118
= 2122 2202
spec 15 2063 339
spec 2317 1110 2318
refl 2313
law 2320
subst 2316 2312 2253 2319 2321
+ 2068 2118
= 2323 2137
spec 2129 57 2130
spec 2324 1110 2325
subst 2311 2313 2254 2322 2326
= 2080 2122
= 2079 1
* 2098 1
* 2100 5
= 2331 1
+ 52 2160
+ 62 592
= 2334 1
+ 57 2160
+ 2107 592
= 2337 2118
refl 2336
law 2339
subst 2338 2160 1110 2177 2340
+ 1 592
= 2334 2342
refl 2333
law 2344
subst 2343 52 57 2207 2345
subst 2335 2336 2307 2341 2346
spec 2225 1 2231
subst 2332 2333 2307 2347 2348
= 2079 57
refl 2301
law 2351
subst 2350 2072 2098 2246 2352
subst 2329 2330 2307 2349 2353
refl 2302
law 2355
subst 2328 2301 2307 2354 2356
subst 2306 2308 2254 2327 2357
refl 2303
law 2359
subst 2305 2302 2254 2358 2360
+ 1 2080
= 2081 2362
+ 2051 2302
refl 2364
law 2365
subst 2363 2051 2090 2171 2366
subst 2089 2303 2255 2361 2367
subst 2089 2255 2093 2300 2368
subst 2089 2093 2094 2252 2369
subst 2083 95 17 2088 2370
subst 2071 2072 109 2078 2371
mp 2066 2067 2372
intro 2373
mp 2062 339 2374
intro 2375
gen 2376
mp 98 339 2377
intro 2378
dne 2379
mp 2056 339 2380
intro 2381
gen 2382
mp 113 339 2383
intro 2384
dne 2385
intro 2386
intro 2387
gen 2388
gen 2389
gen 2390
gen 2391
mp 140 2050 2392
intro 2393
+ 206 94
+ 2395 1
= 2396 115
imp 2397 76
all 2398
imp 2399 76
+ 457 109
+ 2401 1
= 2402 2395
imp 2403 76
all 2404
imp 2405 76
+ 2395 8
= 2407 115
spec 2404 8 339
+ 2401 18
= 2410 505
+ 2073 1
= 2410 2412
= 2410 1
+ 94 206
+ 5 2415
+ 1 2416
+ 2072 95
+ 2073 1579
= 1 2419
= 2419 1
+ 2098 505
+ 2100 2101
= 2423 1
+ 1 2415
+ 5 2425
spec 1917 1 1918
spec 32 2415 2427
+ 206 505
+ 5 2429
+ 457 2101
+ 17 2431
= 2432 25
= 2431 1
+ 1 2395
+ 5 2401
= 2436 8
spec 2244 94 2245
refl 2435
law 2439
subst 2437 2395 2415 2438 2440
+ 457 8
+ 5 900
= 2442 2443
+ 577 8
+ 577 1
+ 5 2446
= 2445 2447
all 2448
spec 34 206 339
spec 2449 1 2450
spec 2444 94 2451
subst 2434 2435 2425 2441 2452
refl 2430
law 2454
subst 2433 2429 2425 2453 2455
+ 2100 1
+ 17 900
= 2457 2458
+ 117 1
= 2460 1914
all 2461
spec 23 5 339
spec 2462 206 2463
spec 2459 505 2464
subst 2424 2430 2426 2456 2465
subst 2424 2426 2417 2428 2466
+ 2098 95
+ 2100 1579
= 2469 2457
refl 2468
law 2471
subst 2470 95 505 1584 2472
+ 1 1579
= 2419 2474
refl 2418
law 2476
subst 2475 2072 2098 2246 2477
subst 2421 2468 2422 2473 2478
subst 2421 2422 2417 2467 2479
subst 2420 2418 2417 2480 2477
+ 2415 13
+ 109 457
+ 5 17
+ 2483 2484
= 2485 1
+ 1 2098
+ 94 2487
+ 5 2100
+ 109 2489
= 2490 1
+ 94 2098
+ 1 2492
+ 109 2100
+ 5 2494
= 2495 8
+ 109 25
+ 17 110
= 2497 2498
spec 1594 5 1595
spec 2499 206 2500
refl 2493
law 2502
subst 2496 2492 2416 2501 2503
+ 109 8
+ 5 110
= 2505 2506
spec 1594 1 1595
spec 2507 2098 2508
subst 2491 2493 2417 2504 2509
+ 206 13
+ 94 2511
+ 457 2484
+ 109 2513
= 2514 110
= 2513 1
+ 1 2072
+ 5 2073
= 2518 8
refl 2517
law 2520
subst 2519 2072 2098 2246 2521
spec 2444 5 2451
subst 2516 2517 2487 2522 2523
refl 2512
law 2525
subst 2515 2511 2487 2524 2526
+ 2483 1
+ 109 900
= 2528 2529
+ 2072 1
= 2531 1591
all 2532
spec 23 94 339
spec 2533 206 2534
spec 2530 13 2535
subst 2486 2512 2488 2527 2536
subst 2486 2488 2417 2510 2537
+ 2415 8
+ 2483 18
= 2540 2528
refl 2539
law 2542
subst 2541 8 13 1876 2543
+ 1 18
= 2410 2545
refl 2407
law 2547
subst 2546 2395 2415 2438 2548
subst 2414 2539 2482 2544 2549
subst 2414 2482 2417 2538 2550
subst 2414 2417 2418 2481 2551
subst 2413 95 17 2088 2552
subst 2411 2072 109 2078 2553
mp 2408 2409 2554
intro 2555
mp 2406 339 2556
intro 2557
gen 2558
mp 98 339 2559
intro 2560
dne 2561
mp 2400 339 2562
intro 2563
gen 2564
mp 113 339 2565
intro 2566
dne 2567
intro 2568
intro 2569
gen 2570
gen 2571
gen 2572
gen 2573
mp 127 2394 2574
intro 2575
= 110 17
imp 2577 76
all 2578
imp 2579 76
= 2505 17
spec 897 8 339
+ 206 18
= 2583 1
= 2583 13
+ 206 17
= 1 2586
refl 1579
law 2588
subst 2587 1579 94 339 2589
refl 94
law 2591
subst 362 94 1579 2590 2592
+ 1 2101
+ 1579 1
+ 2586 5
= 1 2596
= 2596 1
+ 2101 1
+ 17 206
+ 2600 5
= 2601 1
+ 5 1033
spec 32 109 2427
+ 17 2072
= 2605 25
= 895 1036
spec 15 109 339
spec 2607 1 2608
refl 2506
law 2610
subst 2606 110 1033 2609 2611
+ 2600 1
+ 17 895
= 2613 2614
spec 2462 109 2463
spec 2615 1 2616
subst 2602 2506 2603 2612 2617
subst 2602 2603 2594 2604 2618
= 2596 13
spec 2607 5 2608
refl 2595
law 2622
subst 2620 1579 2101 2621 2623
subst 2598 2599 2594 2619 2624
subst 2597 2595 2594 2625 2623
+ 109 13
+ 206 2484
= 2628 1
+ 5 2586
= 2630 8
refl 2474
law 2632
subst 2631 1579 2101 2621 2633
all 2444
spec 34 109 339
spec 2635 1 2636
spec 1593 5 2637
subst 2629 2474 2594 2634 2638
= 2583 895
refl 2505
law 2641
subst 2640 8 13 1876 2642
subst 2584 2627 2594 2639 2643
subst 2584 2594 2595 2626 2644
subst 2585 1579 94 2593 2645
subst 2584 95 17 2088 2646
mp 2581 2582 2647
intro 2648
mp 899 339 2649
intro 2650
gen 2651
mp 98 339 2652
intro 2653
dne 2654
mp 2580 339 2655
intro 2656
gen 2657
mp 98 339 2658
intro 2659
dne 2660
intro 2661
intro 2662
gen 2663
gen 2664
gen 2665
mp 108 2576 2666
intro 2667
= 1609 1
spec 88 0 339
= 1688 1
subst 2671 5 1 339 1862
mp 2669 2670 2672
intro 2673
intro 2674
gen 2675
gen 2676
mp 93 2668 2677
intro 2678
spec 82 1 339
spec 3 1 339
mp 3 2680 2681
intro 2682
gen 2683
mp 85 2679 2684
intro 2685
= 1607 1
spec 77 0 339
mp 2687 2688 1613
intro 2689
gen 2690
mp 80 2686 2691
intro 2692
+ 94 17
* 2694 5
= 2695 1
* 1 18
* 5 2694
= 2698 1
+ 2204 57
+ 2063 2107
= 2701 1
+ 63 57
+ 130 2107
+ 130 1
= 2704 2705
spec 59 1 339
spec 58 5 2707
refl 2703
law 2709
subst 2706 57 52 2708 2710
+ 1 2107
= 2701 2712
spec 58 17 2707
refl 2700
law 2715
subst 2713 2204 63 2714 2716
subst 2702 2703 70 2711 2717
* 5 95
+ 2063 52
= 2719 2720
spec 67 1 339
spec 66 17 2722
spec 2721 5 2723
subst 2699 2700 70 2718 2724
* 2694 1
* 1 2694
= 2726 2727
spec 59 18 339
spec 2728 1 2729
subst 2696 2697 70 2725 2730
gen 2731
gen 2732
gen 2733
mp 74 2693 2734
intro 2735
* 17 1842
* 17 166
+ 62 2738
= 2737 2739
imp 65 2740
all 2741
* 5 1607
+ 52 496
= 2743 2744
ind 65
* 17 1609
= 2747 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2751 2752
= 1 500
refl 496
law 2755
subst 2754 496 0 508 2756
refl 2750
law 2758
subst 2753 0 496 2757 2759
= 1 2751
add0 52
law 2762
subst 2761 2750 52 2763 2759
subst 2749 2750 2744 2760 2764
= 2747 63
refl 2743
law 2767
subst 2766 1607 1 1613 2768
subst 2748 52 2744 2765 2769
mp 2745 2746 2770
* 94 1856
= 2772 1
* 17 9
s 18
* 94 2775
= 2776 1
+ 61 17
* 94 18
+ 2779 94
= 2780 1
+ 64 17
* 94 17
+ 2783 130
+ 2784 94
= 2785 1
+ 63 17
+ 62 2787
+ 130 94
+ 2783 2789
+ 2783 1
= 2790 2791
* 94 6
= 1 2793
mulS 17 1
law 2795
refl 2738
law 2797
subst 2794 2738 2787 2796 2798
refl 2788
law 2800
subst 2792 2787 2738 2799 2801
+ 2784 1
+ 2783 2705
= 2803 2804
+ 233 5
+ 2806 1
+ 233 8
= 2807 2808
all 2809
spec 23 62 339
spec 2810 63 2811
spec 2805 17 2812
subst 2786 2788 2739 2802 2813
= 2780 505
refl 2778
law 2816
subst 2815 61 64 339 2817
subst 2781 2782 2739 2814 2818
mulS 17 8
law 2820
subst 2777 2778 2739 2819 2821
= 2772 273
addS 5 1
law 2824
refl 2737
law 2826
subst 2823 1842 9 2825 2827
subst 2773 2774 2739 2822 2828
intro 2829
gen 2830
mp 2742 2771 2831
gen 2832
gen 2833
mp 68 2736 2834
intro 2835
* 5 166
* 166 5
= 2837 2838
imp 58 2839
all 2840
* 1 0
= 2842 48
ind 58
= 496 1
* 0 5
= 1 2846
spec 49 1 339
refl 48
law 2849
subst 2847 48 0 2848 2850
mul0 1
law 2852
subst 2845 0 48 2851 2853
mp 2843 2844 2854
* 17 6
= 2856 1
+ 52 5
+ 62 17
= 2859 1
+ 57 5
* 6 17
= 1 2862
spec 55 1 339
spec 54 5 2864
refl 2838
law 2866
subst 2863 2838 2861 2865 2867
= 2859 42
refl 2858
law 2870
subst 2869 52 57 339 2871
subst 2860 2861 2838 2868 2872
mulS 5 1
law 2874
subst 2857 2858 2838 2873 2875
intro 2876
gen 2877
mp 2841 2855 2878
gen 2879
mp 60 2836 2880
intro 2881
* 6 166
+ 2837 166
= 2883 2884
imp 54 2885
all 2886
* 166 0
+ 2842 0
= 2888 2889
ind 54
* 6 0
= 2892 1
+ 496 0
= 1 2894
add0 2842
law 2896
refl 2889
law 2898
subst 2895 2889 2842 2897 2899
= 1 496
refl 2842
law 2902
subst 2901 2842 0 2853 2903
subst 728 2842 2889 2900 2904
mul0 166
law 2906
subst 2893 0 2889 2905 2907
mp 2890 2891 2908
* 141 6
= 2910 1
+ 51 6
+ 933 141
= 2913 1
+ 53 6
+ 62 5
+ 2916 141
= 2917 1
+ 53 5
s 2919
+ 2916 17
s 2921
= 2922 1
+ 2858 1
s 2924
+ 2859 5
s 2926
= 2927 1
+ 2858 166
+ 2859 6
= 2930 1844
= 1 2856
refl 2837
law 2933
subst 2932 2837 2858 2875 2934
refl 2929
law 2936
subst 2931 2858 2837 2935 2937
= 1 2930
addS 2858 1
law 2940
subst 2939 2929 2925 2941 2937
subst 2928 2929 2884 2938 2942
= 2922 166
+ 2916 1
+ 2752 5
= 2945 2946
+ 2783 5
+ 2948 1
+ 2791 5
= 2949 2950
all 2951
spec 29 52 339
spec 2952 1 2953
spec 2947 5 2954
refl 2920
law 2956
subst 2944 2919 2924 2955 2957
subst 2923 2925 2884 2943 2958
addS 53 5
law 2960
subst 2918 2920 2884 2959 2961
= 2913 1848
refl 2912
law 2964
subst 2963 51 53 339 2965
subst 2914 2915 2884 2962 2966
mulS 6 1
law 2968
subst 2911 2912 2884 2967 2969
intro 2970
gen 2971
mp 2887 2909 2972
gen 2973
mp 56 2882 2974
intro 2975
* 0 166
= 2977 0
imp 49 2978
all 2979
* 0 0
= 2981 0
ind 49
mul0 0
law 2984
mp 2982 2983 2985
* 0 6
= 2987 1
+ 48 0
+ 2846 0
= 2990 1
add0 48
law 2992
subst 2991 48 0 339 2993
mulS 0 1
law 2995
subst 2988 2989 0 2994 2996
intro 2997
gen 2998
mp 2980 2986 2999
mp 50 2976 3000
intro 3001
= 95 25
imp 3003 535
= 110 8
imp 3005 626
all 3006
spec 40 17 339
spec 3007 5 3008
spec 3004 1 3009
= 117 1
= 1956 1
spec 14 5 1602
subst 3012 13 8 3013 339
subst 3011 42 8 3014 1999
mp 36 3010 3015
intro 3016
gen 3017
gen 3018
gen 3019
mp 47 3002 3020
intro 3021
+ 17 166
= 3023 1842
imp 3024 37
imp 38 3025
all 3026
= 1609 1607
imp 3028 86
ind 38
subst 2671 1607 1 1613 339
subst 250 1609 1 3031 1865
intro 3032
mp 3029 3030 3033
= 1951 9
inj 25 8
law 3036
+ 94 6
= 3038 1
subst 3039 1842 9 2825 339
= 1 3038
addS 17 1
law 3042
refl 3023
law 3044
subst 3041 3023 1951 3043 3045
subst 1954 3023 9 3040 3046
mp 3035 3037 3047
mp 36 339 3048
intro 3049
intro 3050
gen 3051
mp 3027 3034 3052
gen 3053
gen 3054
mp 41 3022 3055
intro 3056
+ 94 18
= 3058 1
+ 2694 5
= 3060 1
+ 2484 1
+ 17 94
+ 3063 1
+ 17 95
= 3064 3065
spec 2462 17 2463
spec 3066 1 3067
= 3060 13
spec 1967 5 1968
refl 19
law 3071
subst 3069 18 2484 3070 3072
subst 3061 3062 31 3068 3073
= 1 3060
+ 2694 1
+ 94 25
= 3076 3077
= 2595 2505
all 3079
spec 23 17 339
spec 3080 5 3081
spec 3078 1 3082
subst 3075 19 20 3083 3072
subst 3059 19 31 3074 3084
gen 3085
gen 3086
gen 3087
mp 35 3057 3088
intro 3089
+ 17 13
+ 117 17
= 1 3092
spec 3080 1 3081
spec 2461 5 3094
refl 26
law 3096
subst 3093 26 3091 3095 3097
= 3058 95
refl 20
law 3100
subst 3099 8 13 1876 3101
subst 3059 3091 26 3098 3102
subst 3061 20 26 3103 3083
gen 3104
gen 3105
gen 3106
mp 30 3090 3107
intro 3108
+ 18 166
+ 17 1842
= 3110 3111
imp 21 3112
all 3113
+ 8 0
+ 5 1607
= 3115 3116
ind 21
+ 18 0
= 3119 1
= 18 25
= 1 1609
refl 1607
law 3123
subst 3122 1607 1 1613 3124
refl 8
law 3126
subst 3121 1 1607 3125 3127
add0 8
law 3129
subst 3120 8 3116 3128 3130
mp 3117 3118 3131
+ 2694 6
= 3133 1
s 19
s 3060
= 3136 1
s 20
s 3058
= 3139 1
+ 17 9
+ 94 2775
= 3142 95
= 1 1856
subst 3144 1842 9 2825 1924
refl 3141
law 3146
subst 3143 9 1842 3145 3147
= 1 3142
addS 17 8
law 3150
subst 3149 3141 3138 3151 3147
subst 3140 3141 3111 3148 3152
= 3136 166
refl 3135
law 3155
subst 3154 19 20 339 3156
subst 3137 3138 3111 3153 3157
addS 18 1
law 3159
subst 3134 3135 3111 3158 3160
intro 3161
gen 3162
mp 3114 3132 3163
gen 3164
gen 3165
mp 24 3109 3166
intro 3167
+ 166 5
= 1842 3169
imp 14 3170
all 3171
= 1607 2
ind 14
+ 0 5
= 1 3175
refl 2
law 3177
subst 3176 2 1 2681 3178
subst 2669 1 2 3179 1613
mp 3173 3174 3180
= 2775 1
s 13
+ 6 17
= 1 3184
spec 11 1 339
spec 10 5 3186
refl 3169
law 3188
subst 3185 3169 3183 3187 3189
= 2775 166
refl 9
law 3192
subst 3191 8 13 339 3193
subst 3182 3183 3169 3190 3194
subst 1857 9 3169 3195 2825
intro 3196
gen 3197
mp 3172 3181 3198
gen 3199
mp 16 3168 3200
intro 3201
+ 6 166
s 1842
= 3203 3204
imp 10 3205
all 3206
+ 166 0
= 3208 1608
ind 10
+ 6 0
= 3211 1
subst 1795 1 1607 3125 1818
add0 166
law 3214
subst 3212 166 1608 3213 3215
mp 3209 3210 3216
+ 141 6
= 3218 1
s 7
s 1858
= 3221 1
s 9
s 2775
= 3224 166
refl 3223
law 3226
subst 3225 9 1842 3145 3227
= 3221 166
refl 3220
law 3230
subst 3229 7 9 339 3231
subst 3222 3223 3204 3228 3232
addS 6 1
law 3234
subst 3219 3220 3204 3233 3235
intro 3236
gen 3237
mp 3207 3217 3238
gen 3239
mp 12 3202 3240
intro 3241
+ 0 166
= 3243 166
imp 3 3244
all 3245
+ 0 0
= 3247 0
ind 3
add0 0
law 3250
mp 3248 3249 3251
+ 0 6
= 3253 1
s 2
s 3175
= 3256 166
refl 3255
law 3258
subst 3257 2 1 339 3259
addS 0 1
law 3261
subst 3254 3255 166 3260 3262
intro 3263
gen 3264
mp 3246 3252 3265
mp 4 3242 3266"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((n2 = n0) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (((n2 = n0) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n1))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))))) :=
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
