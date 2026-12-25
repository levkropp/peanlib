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
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
+ 10 2
= 17 0
imp 18 6
all 19
imp 20 6
= 17 4
imp 22 6
all 23
imp 24 6
v n3
v n2
+ 26 27
= 28 0
imp 25 29
+ 4 2
= 31 10
imp 32 6
all 33
imp 34 6
z
= 27 36
imp 35 37
imp 38 6
imp 30 39
imp 40 6
v n1
+ 26 42
= 43 10
imp 21 44
+ 0 2
= 46 10
imp 47 6
all 48
imp 49 6
= 42 36
imp 50 51
imp 52 6
imp 45 53
imp 54 6
= 0 36
+ 27 10
= 2 57
imp 56 58
s 36
+ 60 2
= 61 4
imp 62 6
all 63
imp 64 6
s 42
+ 66 2
= 67 4
imp 68 6
all 69
imp 70 6
* 4 2
+ 72 42
+ 26 0
= 73 74
imp 75 6
all 76
imp 77 6
imp 78 6
imp 71 79
imp 80 6
imp 65 81
imp 82 6
imp 59 83
imp 84 6
= 2 42
imp 85 86
imp 55 87
imp 41 88
imp 21 89
imp 16 90
imp 9 91
all 92
all 93
all 94
all 95
all 96
all 97"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 151 5
imp 165 80
all 166
imp 167 80
imp 95 80
imp 168 169
all 170
all 171
= 1 0
imp 173 80
s 1
= 5 175
imp 176 80
all 177
imp 178 80
imp 174 179
all 180
imp 99 80
= 8 17
imp 183 80
all 184
imp 185 80
imp 182 186
all 187
all 188
imp 169 168
imp 99 190
all 191
all 192
imp 186 95
imp 99 194
all 195
all 196
+ 51 1
= 198 5
imp 199 80
all 200
imp 201 80
imp 202 179
all 203
= 7 17
imp 205 80
all 206
imp 207 80
imp 182 208
all 209
all 210
s 118
+ 212 1
v n5
s 214
= 213 215
imp 216 80
all 217
imp 218 80
* 212 5
+ 220 103
= 221 214
* 212 1
+ 223 17
= 224 214
imp 225 186
imp 222 226
imp 219 227
all 228
all 229
all 230
all 231
all 232
all 233
s 103
+ 235 1
= 236 214
imp 237 80
all 238
imp 239 80
* 118 103
+ 241 17
= 242 214
imp 243 80
imp 240 244
imp 245 80
= 7 214
imp 247 80
all 248
imp 249 80
* 118 5
+ 251 1
= 252 214
imp 253 80
imp 250 254
imp 255 80
= 103 5
= 17 1
imp 258 80
imp 257 259
imp 260 80
imp 256 261
imp 246 262
all 263
all 264
all 265
all 266
all 267
all 268
= 17 0
= 5 103
imp 270 271
= 198 103
imp 273 80
all 274
imp 275 80
= 151 103
imp 277 80
all 278
imp 279 80
* 103 1
+ 281 17
= 282 118
imp 283 80
all 284
imp 285 80
imp 286 80
imp 280 287
imp 288 80
imp 276 289
imp 290 80
imp 272 291
imp 292 80
= 1 103
imp 270 294
= 7 103
imp 296 80
all 297
imp 298 80
+ 281 5
= 300 118
imp 301 80
all 302
imp 303 80
imp 304 80
imp 299 305
imp 306 80
imp 276 307
imp 308 80
imp 295 309
imp 310 80
imp 311 95
imp 293 312
all 313
all 314
all 315
all 316
= 25 103
imp 318 80
all 319
imp 320 80
imp 321 183
imp 108 173
imp 323 80
imp 322 324
imp 325 80
= 8 103
imp 327 80
all 328
imp 329 80
imp 326 330
all 331
all 332
all 333
= 214 0
+ 17 118
= 5 336
imp 335 337
v n6
= 198 339
imp 340 80
all 341
imp 342 80
= 151 339
imp 344 80
all 345
imp 346 80
* 339 1
+ 348 17
+ 103 214
= 349 350
imp 351 80
all 352
imp 353 80
imp 354 80
imp 347 355
imp 356 80
imp 343 357
imp 358 80
imp 338 359
imp 360 80
= 1 336
imp 335 362
= 7 339
imp 364 80
all 365
imp 366 80
+ 348 5
= 368 350
imp 369 80
all 370
imp 371 80
imp 372 80
imp 367 373
imp 374 80
imp 343 375
imp 376 80
imp 363 377
imp 378 80
= 339 0
= 5 350
imp 380 381
v n7
= 198 383
imp 384 80
all 385
imp 386 80
= 151 383
imp 388 80
all 389
imp 390 80
* 383 1
+ 392 17
+ 118 339
= 393 394
imp 395 80
all 396
imp 397 80
imp 398 80
imp 391 399
imp 400 80
imp 387 401
imp 402 80
imp 382 403
imp 404 80
= 1 350
imp 380 406
= 7 383
imp 408 80
all 409
imp 410 80
+ 392 5
= 412 394
imp 413 80
all 414
imp 415 80
imp 416 80
imp 411 417
imp 418 80
imp 387 419
imp 420 80
imp 407 421
imp 422 80
imp 423 95
imp 405 424
= 383 0
= 5 394
imp 426 427
v n8
= 198 429
imp 430 80
all 431
imp 432 80
= 151 429
imp 434 80
all 435
imp 436 80
* 429 1
+ 438 17
+ 214 383
= 439 440
imp 441 80
all 442
imp 443 80
imp 444 80
imp 437 445
imp 446 80
imp 433 447
imp 448 80
imp 428 449
imp 450 80
= 1 394
imp 426 452
= 7 429
imp 454 80
all 455
imp 456 80
+ 438 5
= 458 440
imp 459 80
all 460
imp 461 80
imp 462 80
imp 457 463
imp 464 80
imp 433 465
imp 466 80
imp 453 467
imp 468 80
imp 469 95
imp 451 470
all 471
= 5 440
imp 270 473
+ 339 429
= 282 475
imp 476 80
all 477
imp 478 80
imp 479 80
imp 280 480
imp 481 80
imp 276 482
imp 483 80
imp 474 484
imp 485 80
= 1 440
imp 270 487
= 300 475
imp 489 80
all 490
imp 491 80
imp 492 80
imp 299 493
imp 494 80
imp 276 495
imp 496 80
imp 488 497
imp 498 80
imp 499 95
imp 486 500
all 501
all 502
hyp
spec 316 336 504
spec 503 214 505
spec 472 1 506
spec 425 5 507
mp 379 508 504
= 0 214
= 0 1
imp 511 80
imp 202 512
spec 171 0 504
spec 513 214 514
+ 215 1
= 516 339
imp 517 80
all 518
imp 519 80
= 198 215
imp 521 80
all 522
imp 523 80
s 339
= 198 525
imp 526 80
all 527
imp 528 80
+ 525 1
= 530 5
imp 531 80
all 532
imp 533 80
imp 534 202
imp 529 535
= 198 17
imp 537 80
all 538
imp 539 80
imp 99 202
imp 540 541
all 542
spec 116 51 504
spec 543 212 544
spec 536 214 545
= 2 214
imp 547 80
all 548
imp 549 80
= 198 6
imp 551 80
all 552
imp 553 80
imp 88 554
spec 157 0 504
spec 555 118 556
spec 88 118 504
mp 550 557 558
mp 524 546 559
mp 520 560 504
mp 343 515 561
= 1 339
refl 214
law 564
subst 563 214 0 504 565
mp 510 562 566
intro 567
dne 568
intro 569
mp 338 504 570
= 151 215
imp 572 80
all 573
imp 574 80
= 236 525
imp 576 80
all 577
imp 578 80
= 236 5
imp 580 80
all 581
imp 582 80
imp 534 583
imp 579 584
= 213 17
imp 586 80
all 587
imp 588 80
= 213 5
imp 590 80
all 591
imp 592 80
imp 99 593
imp 589 594
all 595
spec 116 6 504
spec 596 212 597
spec 585 214 598
= 25 214
imp 600 80
all 601
imp 602 80
= 236 6
imp 604 80
all 605
imp 606 80
imp 112 607
spec 157 5 504
spec 608 118 609
= 119 214
imp 611 80
all 612
imp 613 80
= 126 118
imp 614 615
+ 214 1
= 617 118
imp 618 80
all 619
imp 620 80
= 5 0
imp 621 622
imp 623 80
imp 616 624
imp 625 80
= 617 339
imp 627 80
all 628
imp 629 80
imp 630 611
+ 339 1
= 632 214
imp 633 80
all 634
imp 635 80
imp 636 173
imp 637 80
imp 631 638
imp 639 80
= 8 339
imp 641 80
all 642
imp 643 80
imp 640 644
= 25 383
imp 646 80
all 647
imp 648 80
imp 649 641
+ 383 1
= 651 17
imp 652 80
all 653
imp 654 80
imp 655 173
imp 656 80
imp 650 657
imp 658 80
= 8 383
imp 660 80
all 661
imp 662 80
imp 659 663
all 664
spec 333 118 504
spec 665 103 666
spec 645 5 667
mp 626 668 504
mp 603 610 669
mp 575 599 670
mp 520 671 504
mp 347 504 672
* 214 51
+ 674 5
= 675 336
spec 352 51 504
* 339 51
+ 678 17
= 679 1
+ 214 5
+ 103 681
+ 103 336
= 682 683
+ 339 17
+ 1 685
+ 1 350
= 686 687
= 685 350
imp 688 689
+ 383 103
+ 1 691
= 692 13
= 691 5
imp 693 694
all 695
spec 46 681 504
spec 696 336 697
spec 690 103 698
+ 118 685
= 700 1
+ 126 214
+ 124 339
= 703 1
+ 118 214
+ 214 339
= 706 1
+ 103 17
+ 118 708
+ 118 103
+ 214 710
= 711 1
+ 103 118
+ 17 713
+ 118 350
= 1 715
+ 118 104
+ 103 119
= 717 718
+ 214 8
+ 5 617
= 720 721
all 722
spec 34 103 504
spec 723 17 724
spec 719 118 725
refl 683
law 727
subst 716 683 714 726 728
+ 17 103
+ 118 730
+ 214 713
= 732 1
+ 17 710
+ 214 118
+ 103 735
= 736 104
+ 1 214
= 617 738
spec 15 118 504
spec 739 103 740
refl 734
law 742
subst 737 710 713 741 743
+ 214 104
+ 103 617
= 745 746
+ 339 8
+ 5 632
= 748 749
all 750
spec 34 118 504
spec 751 17 752
spec 747 103 753
subst 733 734 714 744 754
= 711 617
+ 1 118
= 119 757
spec 15 103 504
spec 758 17 759
refl 709
law 761
subst 756 708 730 760 762
subst 712 731 714 755 763
subst 712 714 683 729 764
= 706 617
= 1 710
= 119 339
imp 768 80
all 769
imp 770 80
= 708 214
imp 771 772
= 632 118
imp 774 80
all 775
imp 776 80
imp 777 270
imp 778 80
imp 773 779
mp 773 504 504
intro 781
intro 782
mp 780 504 783
intro 784
dne 785
= 213 339
imp 787 80
all 788
imp 789 80
= 119 212
imp 791 80
all 792
imp 793 80
= 617 215
imp 795 80
all 796
imp 797 80
= 516 5
imp 799 80
all 800
imp 801 80
= 617 5
imp 803 80
all 804
imp 805 80
imp 802 806
imp 798 807
= 632 17
imp 809 80
all 810
imp 811 80
= 632 5
imp 813 80
all 814
imp 815 80
imp 99 816
imp 812 817
all 818
spec 116 103 504
spec 819 235 820
spec 808 214 821
spec 93 103 504
mp 794 822 823
mp 790 824 504
mp 771 786 825
refl 708
law 827
subst 767 708 214 826 828
refl 705
law 830
subst 766 214 708 829 831
subst 707 709 683 765 832
+ 1 339
= 703 834
mp 616 504 504
intro 836
intro 837
mp 625 504 838
intro 839
dne 840
mp 614 841 504
refl 702
law 843
subst 835 126 118 842 844
subst 704 705 683 833 845
+ 5 350
= 1 703
+ 5 103
+ 849 214
+ 336 1
+ 17 119
= 851 852
+ 126 1
+ 103 8
= 854 855
all 856
spec 23 5 504
spec 857 103 858
spec 853 214 859
spec 758 5 759
subst 835 126 849 861 844
subst 704 850 847 860 862
subst 848 702 847 863 844
+ 5 214
+ 103 865
+ 118 25
= 867 852
spec 723 5 724
spec 868 214 869
= 700 119
= 632 834
spec 15 214 504
spec 872 5 873
refl 682
law 875
subst 871 681 865 874 876
subst 701 866 847 870 877
subst 701 847 702 864 878
subst 701 702 683 846 879
mp 684 699 880
= 1 685
refl 681
law 883
subst 882 681 865 874 884
= 679 42
spec 53 214 504
refl 675
law 888
subst 886 674 214 887 889
subst 680 681 865 874 890
subst 680 865 681 885 891
subst 680 681 336 881 892
mp 676 677 893
intro 894
mp 354 673 895
intro 896
intro 897
mp 358 571 898
intro 899
mp 361 509 900
intro 901
intro 902
intro 903
intro 904
intro 905
intro 906
gen 907
gen 908
gen 909
gen 910
gen 911
gen 912
intro 913
imp 108 80
= 13 17
spec 328 5 504
+ 5 17
= 918 1
mp 322 504 504
intro 920
intro 921
mp 325 504 922
intro 923
dne 924
= 119 5
imp 926 80
all 927
imp 928 80
imp 929 80
= 8 118
imp 931 80
all 932
imp 933 80
imp 930 934
spec 188 17 504
spec 935 5 936
mp 915 937 504
mp 321 925 938
spec 15 1 504
spec 14 5 940
subst 919 8 17 939 941
mp 916 917 942
intro 943
mp 330 504 944
intro 945
= 1 5
mp 323 504 504
intro 948
intro 949
mp 325 504 950
intro 951
dne 952
mp 108 953 504
refl 1
law 955
subst 947 1 0 954 956
spec 88 17 504
subst 934 0 1 957 958
mp 330 504 959
intro 960
mp 915 946 961
intro 962
dne 963
intro 964
gen 965
gen 966
gen 967
mp 334 914 968
intro 969
imp 270 80
= 236 118
imp 972 80
all 973
imp 974 80
imp 975 284
imp 976 80
= 151 118
imp 978 80
all 979
imp 980 80
* 118 1
+ 982 17
= 983 214
imp 984 80
all 985
imp 986 80
imp 987 80
imp 981 988
imp 989 80
= 103 17
imp 240 985
imp 992 80
imp 991 80
imp 95 994
= 213 214
imp 996 80
all 997
imp 998 80
+ 251 103
= 1000 214
imp 1001 80
imp 999 1002
imp 1003 80
* 214 17
+ 1005 118
= 1006 339
imp 1007 80
imp 520 1008
imp 1009 80
* 214 5
+ 1011 1
= 1012 339
imp 1013 80
imp 367 1014
imp 1015 80
= 118 1
imp 1017 80
imp 37 1018
imp 1019 80
imp 1016 1020
imp 1010 1021
= 530 383
imp 1023 80
all 1024
imp 1025 80
* 339 103
+ 1027 214
= 1028 383
imp 1029 80
imp 1026 1030
imp 1031 80
* 339 5
+ 1033 1
= 1034 383
imp 1035 80
imp 411 1036
imp 1037 80
= 214 1
imp 1039 80
imp 257 1040
imp 1041 80
imp 1038 1042
imp 1032 1043
all 1044
= 236 429
imp 1046 80
all 1047
imp 1048 80
* 383 118
+ 1050 17
= 1051 429
imp 1052 80
imp 1049 1053
imp 1054 80
* 383 5
+ 1056 1
= 1057 429
imp 1058 80
imp 457 1059
imp 1060 80
= 118 5
imp 1062 259
imp 1063 80
imp 1061 1064
imp 1055 1065
all 1066
all 1067
v n9
= 236 1069
imp 1070 80
all 1071
imp 1072 80
* 429 103
+ 1074 17
= 1075 1069
imp 1076 80
imp 1073 1077
imp 1078 80
= 7 1069
imp 1080 80
all 1081
imp 1082 80
* 429 5
+ 1084 1
= 1085 1069
imp 1086 80
imp 1083 1087
imp 1088 80
imp 1089 261
imp 1079 1090
all 1091
all 1092
all 1093
v n10
= 242 1095
imp 1096 80
imp 240 1097
imp 1098 80
= 252 1095
imp 1100 80
imp 250 1101
imp 1102 80
imp 1103 261
imp 1099 1104
all 1105
all 1106
all 1107
all 1108
spec 268 214 504
spec 1109 118 1110
spec 1094 5 1111
spec 1068 103 1112
spec 1045 1 1113
spec 1022 17 1114
mp 1004 1115 504
mp 993 1116 504
mp 991 504 504
intro 1118
intro 1119
mp 995 1117 1120
intro 1121
dne 1122
intro 1123
mp 240 504 504
mp 984 1125 504
intro 1126
mp 993 1124 1127
mp 991 504 1128
intro 1129
gen 1130
mp 986 504 1131
intro 1132
dne 1133
intro 1134
mp 987 504 504
intro 1136
intro 1137
mp 989 504 1138
intro 1139
dne 1140
mp 987 1135 1141
intro 1142
mp 981 504 504
intro 1144
intro 1145
mp 989 504 1146
intro 1147
dne 1148
mp 981 1143 1149
intro 1150
= 198 118
imp 1152 80
all 1153
imp 1154 80
= 103 0
= 5 118
imp 1156 1157
imp 1155 990
imp 1159 80
imp 1158 1160
mp 1159 504 504
intro 1162
intro 1163
mp 1161 504 1164
intro 1165
dne 1166
= 0 103
imp 1168 80
= 2 118
imp 1170 80
all 1171
imp 1172 80
imp 512 202
imp 88 1174
spec 192 0 504
spec 1175 103 1176
spec 88 103 504
mp 1173 1177 1178
refl 0
law 1180
subst 173 0 103 504 1181
mp 1156 504 1182
intro 1183
mp 1169 1179 1184
mp 1155 1167 1185
mp 990 1151 1186
intro 1187
mp 975 504 504
mp 283 1189 504
intro 1190
mp 977 1188 1191
mp 37 504 1192
intro 1193
gen 1194
mp 285 504 1195
intro 1196
dne 1197
intro 1198
mp 286 504 504
intro 1200
intro 1201
mp 288 504 1202
intro 1203
dne 1204
mp 286 1199 1205
intro 1206
mp 280 504 504
intro 1208
intro 1209
mp 288 504 1210
intro 1211
dne 1212
mp 280 1207 1213
intro 1214
mp 290 504 504
intro 1216
intro 1217
mp 292 504 1218
intro 1219
dne 1220
= 0 17
imp 1222 80
= 2 103
imp 1224 80
all 1225
imp 1226 80
spec 1175 17 1176
mp 1227 1228 958
subst 173 0 17 504 1181
mp 270 504 1230
intro 1231
mp 1223 1229 1232
mp 276 1221 1233
mp 289 1215 1234
mp 95 504 1235
intro 1236
mp 295 504 504
intro 1238
intro 1239
mp 310 504 1240
intro 1241
dne 1242
mp 270 1243 504
subst 947 1 103 1244 956
mp 272 504 504
intro 1246
intro 1247
mp 292 504 1248
intro 1249
dne 1250
mp 270 1251 504
subst 258 103 1 1245 1252
mp 95 504 1253
intro 1254
mp 971 1237 1255
intro 1256
dne 1257
intro 1258
intro 1259
gen 1260
gen 1261
gen 1262
gen 1263
mp 317 970 1264
intro 1265
= 214 175
imp 1267 80
all 1268
= 198 214
imp 1270 80
all 1271
imp 1272 80
spec 203 118 504
= 198 235
imp 1275 80
all 1276
imp 1277 80
= 198 212
imp 1279 80
all 1280
imp 1281 80
imp 593 202
imp 1282 1283
spec 543 150 544
spec 1284 118 1285
spec 555 17 556
mp 1227 1287 958
mp 1278 1286 1288
intro 1125
intro 1290
mp 245 504 1291
intro 1292
dne 1293
mp 240 1289 1294
mp 1273 1274 1295
= 118 17
imp 257 80
imp 1297 1298
imp 1299 80
= 213 6
imp 1301 80
all 1302
imp 1303 80
* 175 118
+ 1305 103
= 1306 339
imp 1307 80
imp 1304 1308
imp 1309 80
* 175 17
+ 1311 5
= 1312 339
imp 1313 80
imp 155 1314
imp 1315 80
= 104 214
imp 1317 80
all 1318
imp 1319 80
= 617 103
imp 1321 80
all 1322
imp 1323 80
imp 644 1039
imp 816 1325
spec 196 118 504
spec 1326 17 1327
= 236 150
imp 1329 80
all 1330
imp 1331 80
* 6 103
+ 1333 17
= 1334 383
+ 55 118
= 1336 383
imp 1337 934
imp 1335 1338
imp 1332 1339
= 213 235
imp 1341 80
all 1342
imp 1343 80
* 150 5
+ 1345 103
= 1346 429
* 150 1
+ 1348 214
= 1349 429
imp 1350 186
imp 1347 1351
imp 1344 1352
all 1353
= 516 212
imp 1355 80
all 1356
imp 1357 80
* 235 5
+ 1359 118
= 1360 1069
* 235 1
+ 1362 17
= 1363 1069
imp 1364 186
imp 1361 1365
imp 1358 1366
all 1367
all 1368
= 221 1095
= 224 1095
imp 1371 186
imp 1370 1372
imp 219 1373
all 1374
all 1375
all 1376
v n11
= 221 1378
= 224 1378
imp 1380 186
imp 1379 1381
imp 219 1382
all 1383
all 1384
all 1385
all 1386
spec 233 339 504
spec 1387 1 1388
spec 1377 5 1389
spec 1369 103 1390
spec 1354 17 1391
spec 1340 118 1392
mp 155 1393 504
mp 1313 1394 504
mp 1307 1395 504
mp 1324 1328 1396
= 516 150
imp 1398 80
all 1399
imp 1400 80
* 6 214
+ 1402 118
= 1403 383
+ 55 17
= 1405 383
imp 1406 644
imp 1404 1407
imp 1401 1408
= 530 235
imp 1410 80
all 1411
imp 1412 80
+ 1345 214
= 1414 429
+ 1348 103
= 1416 429
imp 1417 186
imp 1415 1418
imp 1413 1419
all 1420
s 383
+ 1422 1
= 1423 212
imp 1424 80
all 1425
imp 1426 80
+ 1359 339
= 1428 1069
imp 1429 1365
imp 1427 1430
all 1431
all 1432
spec 1377 103 1389
spec 1433 5 1434
spec 1421 118 1435
spec 1409 17 1436
mp 1304 1437 504
mp 1307 1438 504
mp 1313 1439 504
mp 1320 1397 1440
mp 1297 504 1441
+ 1305 5
= 1306 1443
= 757 42
imp 1445 1297
= 738 13
= 214 5
imp 1447 1448
all 1449
spec 46 103 504
spec 1450 5 1451
spec 1446 1305 1452
= 1403 1
= 383 1
= 1334 1405
= 1 214
refl 118
law 1458
subst 1457 118 17 1441 1459
refl 1312
law 1461
subst 1456 17 118 1460 1462
= 1 1334
subst 1464 1312 339 504 1462
subst 1455 1312 1443 1463 1465
subst 1454 339 1443 1466 504
mp 1444 1453 1467
mp 257 1442 1468
intro 1469
intro 1470
mp 1313 504 504
intro 1472
intro 1473
mp 1315 504 1474
intro 1475
dne 1476
mp 1313 1471 1477
intro 1478
mp 155 504 504
intro 1480
intro 1481
mp 1315 504 1482
intro 1483
dne 1484
mp 155 1479 1485
intro 1486
* 1 103
+ 1488 17
= 1489 383
imp 1490 80
imp 583 1491
imp 1492 80
subst 1493 214 175 504 504
mp 1316 1487 1494
intro 1495
mp 1307 504 504
intro 1497
intro 1498
mp 1309 504 1499
intro 1500
dne 1501
mp 1307 1496 1502
intro 1503
mp 1304 504 504
intro 1505
intro 1506
mp 1309 504 1507
intro 1508
dne 1509
mp 1304 1504 1510
intro 1511
* 1 214
+ 1513 118
= 1514 383
imp 1515 80
imp 802 1516
imp 1517 80
subst 1518 214 175 504 504
mp 1310 1512 1519
mp 1300 504 1520
intro 1521
gen 1522
mp 1269 1296 1523
intro 1524
dne 1525
intro 1526
intro 1527
gen 1528
gen 1529
gen 1530
gen 1531
gen 1532
gen 1533
mp 269 1266 1534
intro 1535
* 215 17
+ 1537 118
s 1538
+ 1539 1
= 1540 1538
imp 1541 80
all 1542
imp 1543 80
spec 163 221 504
* 215 5
+ 1546 103
+ 1547 1
= 1548 1538
imp 1549 80
all 1550
imp 1551 80
= 1540 1547
imp 1553 80
all 1554
imp 1555 80
* 525 103
+ 1557 214
s 1558
+ 1559 1
* 525 17
+ 1561 118
= 1560 1562
imp 1563 80
all 1564
imp 1565 80
+ 1562 1
= 1567 5
imp 1568 80
all 1569
imp 1570 80
= 1560 5
imp 1572 80
all 1573
imp 1574 80
imp 1571 1575
imp 1566 1576
* 1422 118
+ 1578 339
s 1579
+ 1580 1
= 1581 17
imp 1582 80
all 1583
imp 1584 80
= 1581 5
imp 1586 80
all 1587
imp 1588 80
imp 99 1589
imp 1585 1590
all 1591
s 221
spec 116 1593 504
spec 1592 224 1594
spec 1577 221 1595
+ 1537 215
+ 1597 1
= 1598 1547
imp 1599 80
all 1600
imp 1601 80
= 1540 1597
imp 1603 80
all 1604
imp 1605 80
+ 1557 525
= 1560 1607
imp 1608 80
all 1609
imp 1610 80
+ 1607 1
= 1612 5
imp 1613 80
all 1614
imp 1615 80
imp 1616 1575
imp 1611 1617
+ 220 212
spec 1592 1619 1594
spec 1618 224 1620
+ 1537 212
+ 1622 1
= 1623 1597
imp 1624 80
all 1625
imp 1626 80
= 1540 1622
imp 1628 80
all 1629
imp 1630 80
+ 1557 215
= 1560 1632
imp 1633 80
all 1634
imp 1635 80
+ 1632 1
= 1637 5
imp 1638 80
all 1639
imp 1640 80
imp 1641 1575
imp 1636 1642
+ 220 235
spec 1592 1644 1594
spec 1643 1619 1645
= 1593 1644
= 1539 1
imp 1648 1575
spec 101 1593 504
spec 1649 1644 1650
= 1 1622
addS 220 103
law 1653
refl 1644
law 1655
subst 1652 1644 1593 1654 1656
mp 1647 1651 1657
mp 1631 1646 1658
+ 1537 1
= 1660 1537
imp 1661 80
all 1662
imp 1663 80
+ 1557 1
= 1665 1557
imp 1666 80
all 1667
imp 1668 80
+ 1557 5
= 1637 1670
imp 1671 80
all 1672
imp 1673 80
imp 802 1674
imp 1669 1675
+ 1578 1
= 1677 1578
imp 1678 80
all 1679
imp 1680 80
+ 1578 17
+ 1682 1
+ 1578 5
= 1683 1684
imp 1685 80
all 1686
imp 1687 80
imp 99 1688
imp 1681 1689
all 1690
s 429
* 1692 214
+ 1693 1
= 1694 103
imp 1695 80
all 1696
imp 1697 80
+ 1693 17
+ 1699 1
= 1700 126
imp 1701 80
all 1702
imp 1703 80
imp 99 1704
imp 1698 1705
all 1706
all 1707
spec 135 220 504
spec 1708 220 1709
spec 1691 235 1710
spec 1676 212 1711
spec 83 220 504
mp 1664 1712 1713
mp 219 1714 504
mp 1627 1659 1715
mp 1606 1621 1716
+ 1546 1
= 1718 1547
imp 1719 80
all 1720
imp 1721 80
= 1598 1546
imp 1723 80
all 1724
imp 1725 80
= 1612 1561
imp 1727 80
all 1728
imp 1729 80
+ 1561 1
= 1731 5
imp 1732 80
all 1733
imp 1734 80
imp 1735 1616
imp 1730 1736
+ 1578 1422
+ 1738 1
= 1739 17
imp 1740 80
all 1741
imp 1742 80
= 1739 5
imp 1744 80
all 1745
imp 1746 80
imp 99 1747
imp 1743 1748
all 1749
spec 116 1619 504
spec 1750 223 1751
spec 1737 224 1752
* 215 150
+ 1754 1
= 1755 1546
imp 1756 80
all 1757
imp 1758 80
= 1598 1754
imp 1760 80
all 1761
imp 1762 80
* 525 235
= 1612 1764
imp 1765 80
all 1766
imp 1767 80
+ 1764 1
= 1769 5
imp 1770 80
all 1771
imp 1772 80
imp 1773 1616
imp 1768 1774
* 212 6
spec 1750 1776 1751
spec 1775 223 1777
= 1619 1776
= 1597 1
imp 1780 1616
spec 101 1619 504
spec 1781 1776 1782
= 1 1754
mulS 212 5
law 1785
refl 1776
law 1787
subst 1784 1776 1619 1786 1788
mp 1779 1783 1789
mp 1763 1778 1790
= 516 215
imp 1792 80
all 1793
imp 1794 80
= 530 525
imp 1796 80
all 1797
imp 1798 80
* 525 5
= 1769 1800
imp 1801 80
all 1802
imp 1803 80
imp 583 1804
imp 1799 1805
= 1423 1422
imp 1807 80
all 1808
imp 1809 80
* 1422 17
+ 1811 1
* 1422 5
= 1812 1813
imp 1814 80
all 1815
imp 1816 80
imp 99 1817
imp 1810 1818
all 1819
+ 1692 1
= 1821 103
imp 1822 80
all 1823
imp 1824 80
* 1692 17
+ 1826 1
= 1827 139
imp 1828 80
all 1829
imp 1830 80
imp 99 1831
imp 1825 1832
all 1833
all 1834
spec 148 212 504
spec 1835 212 1836
spec 1820 6 1837
spec 1806 1 1838
spec 83 212 504
mp 1795 1839 1840
mp 168 1841 504
mp 1759 1791 1842
mp 1726 1753 1843
= 224 224
spec 1720 17 504
refl 224
law 1847
mp 1845 1846 1848
intro 1849
mp 1722 1844 1850
mp 1602 1717 1851
mp 1556 1596 1852
= 224 221
= 1547 1
imp 1855 1571
spec 101 224 504
spec 1856 221 1857
= 1 1538
refl 221
law 1860
subst 1859 221 214 504 1861
subst 1855 214 221 1862 504
mp 1854 1858 1863
mp 1552 1853 1864
mp 1544 1545 1865
intro 1866
imp 186 80
spec 210 1 504
spec 209 5 1869
mp 1868 1870 504
mp 168 1867 1871
intro 1872
dne 1873
intro 1874
intro 1875
intro 1876
gen 1877
gen 1878
gen 1879
gen 1880
gen 1881
gen 1882
mp 234 1536 1883
intro 1884
imp 947 80
spec 192 1 504
spec 191 5 1887
imp 112 80
imp 1889 330
spec 188 5 504
spec 1890 1 1891
mp 182 1892 504
mp 186 1888 1893
imp 258 112
spec 101 5 504
spec 1895 1 1896
subst 947 1 5 504 956
mp 95 1897 1898
mp 99 504 1899
intro 1900
mp 1886 1894 1901
intro 1902
gen 1903
gen 1904
mp 211 1885 1905
intro 1906
spec 180 1 504
spec 513 1 514
mp 202 1909 504
subst 947 1 0 504 956
mp 511 1910 1911
intro 1912
mp 174 1908 1913
intro 1914
gen 1915
mp 204 1907 1916
intro 1917
= 151 17
imp 1919 80
all 1920
imp 1921 80
spec 163 5 504
= 236 17
imp 1924 80
all 1925
imp 1926 80
imp 99 583
imp 1927 1928
spec 596 1 597
spec 1929 5 1930
imp 259 583
imp 112 1932
spec 192 5 504
spec 1933 1 1934
mp 99 1935 504
mp 169 1936 504
mp 168 1931 1937
mp 186 1938 504
mp 1922 1923 1939
intro 1940
dne 1941
intro 1942
intro 1943
gen 1944
gen 1945
mp 197 1918 1946
intro 1947
mp 174 1908 504
= 213 103
imp 1950 80
all 1951
imp 1952 80
spec 1951 1 504
+ 212 5
= 1955 1
= 1 124
refl 126
law 1958
subst 1957 126 17 504 1959
refl 17
law 1961
subst 294 17 126 1960 1962
= 1955 119
= 1 17
refl 5
law 1966
subst 1965 5 175 504 1967
+ 1 103
+ 51 1969
+ 103 175
+ 118 6
= 1 1972
= 1972 1
+ 103 198
+ 51 5
+ 118 1976
= 1977 1
+ 51 104
+ 118 5
+ 51 1980
= 1981 198
spec 758 1 759
refl 1979
law 1984
subst 1982 104 1969 1983 1985
+ 118 198
+ 51 119
= 1987 1988
spec 723 51 724
spec 1989 1 1990
subst 1978 1979 1970 1986 1991
= 1972 119
= 6 1
+ 1 51
spec 14 51 940
+ 5 51
= 1 1997
= 1997 1
+ 1 0
s 2000
+ 5 0
s 2002
= 2003 175
add0 1
law 2005
refl 2001
law 2007
subst 2004 2000 1 2006 2008
addS 1 0
law 2010
subst 1999 2001 175 2009 2011
refl 1995
law 2013
subst 1998 1995 175 2012 2014
subst 1994 1995 198 1996 2015
refl 1971
law 2017
subst 1993 175 198 2016 2018
subst 1974 1975 1970 1992 2019
subst 1973 1971 1970 2020 2018
+ 51 103
+ 2022 1
+ 51 118
+ 2024 5
= 2025 1
+ 2024 1
= 2027 1988
+ 1976 1
+ 51 8
= 2029 2030
all 2031
spec 23 51 504
spec 2032 103 2033
spec 2028 1 2034
subst 2026 1979 1970 1986 2035
= 1955 13
= 212 1
+ 103 51
spec 758 51 759
+ 118 51
= 1 2041
= 2041 1
+ 103 0
s 2044
+ 118 0
s 2046
= 2047 175
add0 103
law 2049
refl 2045
law 2051
subst 2048 2044 103 2050 2052
addS 103 0
law 2054
subst 2043 2045 235 2053 2055
refl 2039
law 2057
subst 2042 2039 235 2056 2058
subst 2038 2039 2022 2040 2059
refl 236
law 2061
subst 2037 235 2022 2060 2062
subst 1956 2023 1970 2036 2063
subst 1956 1970 1971 2021 2064
subst 1964 175 5 1968 2065
subst 1956 126 17 1963 2066
mp 1924 1954 2067
intro 2068
mp 1953 504 2069
intro 2070
gen 2071
mp 178 1949 2072
intro 2073
dne 2074
mp 1927 504 2075
intro 2076
= 103 1
= 103 104
= 1 2044
+ 17 0
add0 17
law 2082
refl 2081
law 2084
subst 2080 2081 17 2083 2085
subst 2079 0 1 1911 2086
subst 2078 25 5 504 2087
mp 37 504 2088
intro 2089
dne 2090
mp 1927 504 2091
intro 2092
mp 174 2077 2093
intro 2094
dne 2095
mp 1927 504 2096
intro 2097
gen 2098
mp 98 504 2099
intro 2100
dne 2101
intro 2102
intro 2103
gen 2104
gen 2105
mp 193 1948 2106
intro 2107
imp 168 80
= 8 150
imp 2110 80
all 2111
imp 2112 80
imp 2109 2113
all 2114
imp 188 2115
all 2116
imp 88 80
= 8 0
imp 2119 80
all 2120
imp 2121 80
imp 2118 2122
all 2123
ind 188
spec 88 1 504
mp 88 504 2126
intro 2127
dne 2128
intro 2129
gen 2130
mp 2124 2125 2131
= 25 235
imp 2133 80
all 2134
imp 2135 80
= 8 212
imp 2137 80
all 2138
imp 2139 80
spec 157 1 504
spec 156 17 2141
spec 935 1 504
imp 929 1304
spec 157 17 504
spec 2144 1 2145
mp 112 2146 504
subst 593 175 5 1968 2147
mp 1927 504 2148
intro 2149
mp 1889 2143 2150
mp 330 2142 2151
subst 2140 175 5 1968 2152
mp 2136 504 2153
intro 2154
gen 2155
mp 178 1949 2156
intro 2157
dne 2158
mp 2113 504 2159
intro 2160
= 8 235
imp 2162 80
all 2163
imp 2164 80
spec 88 6 504
subst 2165 0 1 1911 2166
mp 2113 504 2167
intro 2168
mp 174 2161 2169
intro 2170
dne 2171
intro 2172
gen 2173
intro 2174
gen 2175
mp 2117 2132 2176
mp 189 2108 2177
intro 2178
= 175 0
imp 2180 80
= 6 175
imp 2182 80
all 2183
imp 2184 80
imp 2181 2185
imp 180 2186
all 2187
= 0 0
imp 2189 80
= 0 175
imp 2191 80
all 2192
imp 2193 80
imp 2190 2194
ind 180
mp 2189 504 1181
intro 2197
dne 2198
intro 2199
mp 2195 2196 2200
= 175 175
spec 2183 1 504
refl 175
law 2204
mp 2202 2203 2205
intro 2206
intro 2207
intro 2208
gen 2209
mp 2188 2201 2210
mp 181 2179 2211
intro 2212
mp 168 1931 504
spec 101 1 504
spec 100 5 2215
subst 1965 5 1 504 1967
mp 947 2216 2217
mp 186 2214 2218
mp 1922 1923 2219
intro 2220
intro 2221
gen 2222
gen 2223
mp 172 2213 2224
intro 2225
nz 1
law 2227
+ 5 175
= 2229 2002
+ 1 6
= 2231 2000
= 6 0
imp 2232 2233
+ 1 150
= 2235 13
= 150 5
imp 2236 2237
all 2238
spec 46 175 504
spec 2239 0 2240
spec 2234 5 2241
+ 17 6
= 2243 1
+ 150 5
= 2245 1
= 1 2081
add0 5
law 2248
refl 2002
law 2250
subst 2247 2002 5 2249 2251
subst 2246 5 2002 2252 504
+ 51 13
= 1 2245
+ 51 17
+ 2256 5
= 2257 1
+ 51 18
= 2259 198
= 25 42
spec 15 5 504
spec 2261 1 2262
refl 2030
law 2264
subst 2260 8 13 2263 2265
+ 2256 1
+ 51 25
= 2267 2268
spec 2032 5 2033
spec 2269 1 2270
subst 2258 2030 2254 2266 2271
= 2245 13
= 150 1
spec 2261 51 2262
+ 17 51
= 1 2276
= 2276 1
s 2081
= 2279 175
refl 2003
law 2281
subst 2280 2002 5 2249 2282
addS 5 0
law 2284
subst 2278 2003 6 2283 2285
refl 1997
law 2287
subst 2277 1997 6 2286 2288
subst 2274 1997 1976 2275 2289
refl 7
law 2291
subst 2273 6 1976 2290 2292
subst 2246 2029 2254 2272 2293
subst 2255 7 2254 2294 2292
+ 5 198
+ 17 1976
= 2297 1
+ 17 198
= 2299 2268
+ 5 104
= 855 2301
all 2302
spec 34 5 504
spec 2303 51 2304
spec 2300 1 2305
subst 2298 2030 2254 2266 2306
= 2243 25
refl 2229
law 2309
subst 2308 175 198 2016 2310
subst 2244 2296 2254 2307 2311
subst 2244 2254 7 2295 2312
subst 2244 7 2002 2253 2313
mp 2230 2242 2314
mp 2180 2228 2315
mp 80 504 2316
intro 2317
gen 2318
mp 161 504 2319
intro 2320
dne 2321
intro 2322
gen 2323
mp 164 2226 2324
intro 2325
spec 1330 1 504
+ 235 5
= 2328 175
= 1 126
refl 25
law 2331
subst 2330 25 5 504 2332
subst 1965 5 25 2333 1967
= 2328 1
+ 51 42
s 25
s 126
= 1 2338
= 2338 1
+ 42 51
+ 849 51
= 2342 1
+ 1 2256
= 2296 2030
spec 34 1 504
spec 33 51 2346
spec 2345 17 2347
+ 1 2276
+ 5 2039
= 2350 8
= 104 1969
spec 15 17 504
spec 2352 51 2353
refl 2349
law 2355
subst 2351 2276 2256 2354 2356
+ 849 1
= 2358 2301
spec 23 1 504
spec 22 17 2360
spec 2359 51 2361
subst 2343 2349 2344 2357 2362
subst 2343 2344 2336 2348 2363
s 42
= 1 2342
+ 42 0
s 2367
+ 849 0
s 2369
= 2370 175
add0 42
law 2372
refl 2368
law 2374
subst 2371 2367 42 2373 2375
addS 42 0
law 2377
subst 2343 2368 2365 2376 2378
refl 2341
law 2380
subst 2366 2341 2365 2379 2381
= 2338 175
spec 2352 1 2353
refl 2337
law 2385
subst 2383 25 42 2384 2386
subst 2340 2365 2341 2382 2387
subst 2340 2341 2336 2364 2388
subst 2339 2337 2336 2389 2386
+ 2022 5
= 2391 1
+ 51 126
= 2393 198
refl 2268
law 2395
subst 2394 25 42 2384 2396
= 2023 1979
spec 2032 17 2033
spec 2398 1 2399
subst 2392 2268 2336 2397 2400
= 2328 13
= 235 1
= 1 2039
= 2039 1
= 2045 175
refl 2279
law 2407
subst 2406 2081 17 2083 2408
addS 17 0
law 2410
subst 2405 2279 150 2409 2411
refl 2276
law 2413
subst 2404 2276 150 2412 2414
subst 2403 2276 2256 2354 2415
refl 151
law 2417
subst 2402 150 2256 2416 2418
subst 2335 2267 2336 2401 2419
subst 2335 2336 2337 2390 2420
subst 2329 25 5 2334 2421
mp 152 2327 2422
intro 2423
mp 1332 504 2424
intro 2425
gen 2426
mp 98 504 2427
intro 2428
dne 2429
intro 2430
gen 2431
gen 2432
mp 158 2326 2433
intro 2434
* 214 103
+ 2436 1
= 2437 137
imp 2438 80
all 2439
imp 2440 80
* 339 118
+ 2442 1
= 2443 2436
imp 2444 80
all 2445
imp 2446 80
* 5 103
+ 2448 982
+ 2436 2449
= 2450 137
spec 2445 2449 504
* 17 118
+ 2453 61
+ 2442 2454
= 2455 1488
subst 882 681 118 504 884
subst 1457 118 681 2457 1459
* 685 5
+ 2453 2459
+ 2442 2460
* 685 1
= 2461 2462
= 1 1980
refl 104
law 2465
subst 2464 104 17 504 2466
subst 294 17 104 2467 1962
= 2461 1
* 103 214
+ 2448 2470
+ 1513 2471
+ 61 2472
* 681 104
* 685 1980
= 1 2475
= 2475 1
* 865 1969
+ 17 339
+ 5 118
* 2479 2480
= 2481 1
+ 61 2448
+ 1513 2470
+ 2483 2484
* 5 17
+ 2486 2453
* 5 339
* 118 339
+ 2488 2489
+ 2487 2490
= 2491 1
+ 2448 2484
+ 61 2493
+ 2453 2490
+ 2486 2495
+ 2486 1
= 2496 2497
+ 2488 1
+ 2453 2499
+ 2453 1
+ 2488 2501
= 2500 2502
+ 2470 8
+ 2470 1
+ 5 2505
= 2504 2506
all 2507
spec 34 2448 504
spec 2508 1513 2509
spec 2503 2470 2510
refl 2494
law 2512
subst 2498 2493 2472 2511 2513
+ 2487 1
+ 2486 2501
= 2515 2516
* 17 103
+ 2518 5
+ 2519 1
+ 2518 8
= 2520 2521
all 2522
spec 23 61 504
spec 2523 2448 2524
spec 2517 2484 2525
subst 2492 2494 2473 2514 2526
* 5 1969
* 214 1969
+ 2528 2529
* 17 2480
* 339 2480
+ 2531 2532
= 2533 1
+ 2483 2529
+ 2487 2532
= 2536 2515
= 2532 1
* 214 1
+ 2539 2436
+ 1033 2442
= 2541 1
+ 1513 2436
+ 2488 2442
= 2544 2499
* 1 339
= 348 2546
spec 63 214 504
spec 2547 103 2548
refl 2543
law 2550
subst 2545 2436 2470 2549 2551
+ 1 2442
= 2541 2553
spec 2547 1 2548
refl 2540
law 2556
subst 2554 2539 1513 2555 2557
subst 2542 2543 2484 2552 2558
* 339 8
+ 1033 348
= 2560 2561
* 383 8
+ 1056 392
= 2563 2564
all 2565
spec 71 214 504
spec 2566 1 2567
spec 2562 103 2568
subst 2538 2540 2484 2559 2569
refl 2535
law 2571
subst 2537 2529 2484 2570 2572
+ 1 2532
= 2533 2574
= 2531 1
+ 56 2448
+ 66 2453
+ 1 2453
= 2578 2579
* 1 17
= 67 2581
spec 63 5 504
spec 2582 1 2583
refl 2577
law 2585
subst 2580 56 61 2584 2586
* 103 8
+ 139 281
= 2588 2589
all 2590
spec 71 5 504
spec 2591 1 2592
spec 69 103 2593
subst 2576 2577 2483 2587 2594
refl 2530
law 2596
subst 2575 2528 2483 2595 2597
subst 2534 2535 2485 2573 2598
* 2479 1
+ 67 348
= 2600 2601
* 126 1
+ 281 56
= 2603 2604
all 2605
spec 77 5 504
spec 2606 214 2607
spec 2602 1969 2608
subst 2482 2530 2485 2599 2609
subst 2482 2485 2473 2527 2610
* 865 104
* 2479 1980
= 2613 2600
refl 2612
law 2615
subst 2614 104 1969 1983 2616
* 1 1980
= 2475 2618
refl 2474
law 2620
subst 2619 681 865 874 2621
subst 2477 2612 2478 2617 2622
subst 2477 2478 2473 2611 2623
subst 2476 2474 2473 2624 2621
+ 1513 2448
+ 61 2626
+ 2470 2627
+ 2488 2453
+ 2486 2629
+ 2489 2630
= 2631 1
+ 2470 2626
+ 61 2633
+ 2489 2629
+ 2486 2635
= 2636 2497
= 2635 1
+ 2470 2448
+ 1513 2639
+ 2489 2453
+ 2488 2641
= 2642 2499
+ 2489 1
+ 1 2489
= 2644 2645
spec 15 2470 504
spec 2646 2448 2647
refl 2640
law 2649
subst 2643 2639 2471 2648 2650
+ 2489 2499
+ 2488 2644
= 2652 2653
* 214 383
+ 2655 8
+ 2655 1
+ 5 2657
= 2656 2658
all 2659
spec 34 2470 504
spec 2660 1513 2661
spec 2654 2448 2662
subst 2638 2640 2472 2651 2663
refl 2634
law 2665
subst 2637 2633 2472 2664 2666
+ 2489 2497
+ 2486 2644
= 2668 2669
spec 2660 61 2661
spec 2670 2626 2671
subst 2632 2634 2473 2667 2672
* 681 1
+ 2448 2674
+ 2470 2675
+ 2489 2460
= 2677 2644
= 2460 1
+ 61 1513
+ 2448 2680
+ 2486 2488
+ 2453 2682
= 2683 1
+ 2448 1513
+ 61 2685
+ 2453 2488
+ 2486 2687
= 2688 2497
= 2501 2579
spec 15 2448 504
spec 2690 1513 2691
refl 2686
law 2693
subst 2689 2685 2626 2692 2694
+ 2453 2497
= 2696 2516
spec 2508 61 2509
spec 2697 1513 2698
subst 2684 2686 2627 2695 2699
= 2460 2501
= 2459 1
* 865 1
* 2479 5
= 2704 1
+ 56 2539
+ 66 1033
= 2707 1
+ 61 2539
+ 2486 1033
= 2710 2497
refl 2709
law 2712
subst 2711 2539 1513 2555 2713
+ 1 1033
= 2707 2715
refl 2706
law 2717
subst 2716 56 61 2584 2718
subst 2708 2709 2680 2714 2719
spec 2602 1 2608
subst 2705 2706 2680 2720 2721
= 2459 61
refl 2674
law 2724
subst 2723 681 865 874 2725
subst 2702 2703 2680 2722 2726
refl 2675
law 2728
subst 2701 2674 2680 2727 2729
subst 2679 2681 2627 2700 2730
refl 2676
law 2732
subst 2678 2675 2627 2731 2733
+ 1 2460
= 2461 2735
+ 2436 2675
refl 2737
law 2738
subst 2736 2436 2470 2549 2739
subst 2469 2676 2628 2734 2740
subst 2469 2628 2473 2673 2741
subst 2469 2473 2474 2625 2742
subst 2463 104 17 2468 2743
subst 2456 681 118 2458 2744
mp 2451 2452 2745
intro 2746
mp 2447 504 2747
intro 2748
gen 2749
mp 107 504 2750
intro 2751
dne 2752
mp 2441 504 2753
intro 2754
gen 2755
mp 122 504 2756
intro 2757
dne 2758
intro 2759
intro 2760
gen 2761
gen 2762
gen 2763
gen 2764
mp 149 2435 2765
intro 2766
+ 214 103
+ 2768 1
= 2769 124
imp 2770 80
all 2771
imp 2772 80
+ 339 118
+ 2774 1
= 2775 2768
imp 2776 80
all 2777
imp 2778 80
+ 2768 8
= 2780 124
spec 2777 8 504
+ 2774 18
= 2783 1969
+ 685 1
= 2783 2785
= 2783 1
+ 1 847
+ 681 104
+ 685 1980
= 1 2790
= 2790 1
+ 865 1969
+ 2479 2480
= 2794 1
+ 5 687
spec 2303 1 2304
spec 32 350 2797
+ 214 1969
+ 5 2799
+ 339 2480
+ 17 2801
= 2802 25
= 2801 1
+ 1 2768
+ 5 2774
= 2806 8
spec 872 103 873
refl 2805
law 2809
subst 2807 2768 350 2808 2810
+ 383 8
+ 5 651
= 2812 2813
all 2814
spec 34 214 504
spec 2815 1 2816
spec 750 103 2817
subst 2804 2805 687 2811 2818
refl 2800
law 2820
subst 2803 2799 687 2819 2821
+ 2479 1
+ 17 632
= 2823 2824
spec 857 214 858
spec 2825 1969 2826
subst 2795 2800 2796 2822 2827
subst 2795 2796 2788 2798 2828
+ 865 104
+ 2479 1980
= 2831 2823
refl 2830
law 2833
subst 2832 104 1969 1983 2834
+ 1 1980
= 2790 2836
refl 2789
law 2838
subst 2837 681 865 874 2839
subst 2792 2830 2793 2835 2840
subst 2792 2793 2788 2829 2841
subst 2791 2789 2788 2842 2839
+ 350 13
+ 394 918
= 2845 1
+ 1 865
+ 103 2847
+ 5 2479
+ 118 2849
= 2850 1
+ 1 866
+ 118 2479
+ 5 2853
= 2854 8
refl 2852
law 2856
subst 2855 866 847 870 2857
+ 118 8
+ 5 119
= 2859 2860
spec 723 1 724
spec 2861 865 2862
subst 2851 2852 2788 2858 2863
+ 214 13
+ 103 2865
+ 339 918
+ 118 2867
= 2868 119
= 2867 1
+ 1 681
+ 5 685
= 2872 8
refl 2871
law 2874
subst 2873 681 865 874 2875
spec 750 5 2817
subst 2870 2871 2847 2876 2877
refl 2866
law 2879
subst 2869 2865 2847 2878 2880
+ 394 1
+ 118 632
= 2882 2883
+ 681 1
= 2885 720
all 2886
spec 23 103 504
spec 2887 214 2888
spec 2884 13 2889
subst 2846 2866 2848 2881 2890
subst 2846 2848 2788 2864 2891
+ 350 8
+ 394 18
= 2894 2882
refl 2893
law 2896
subst 2895 8 13 2263 2897
+ 1 18
= 2783 2899
refl 2780
law 2901
subst 2900 2768 350 2808 2902
subst 2787 2893 2844 2898 2903
subst 2787 2844 2788 2892 2904
subst 2787 2788 2789 2843 2905
subst 2786 104 17 2468 2906
subst 2784 681 118 2458 2907
mp 2781 2782 2908
intro 2909
mp 2779 504 2910
intro 2911
gen 2912
mp 107 504 2913
intro 2914
dne 2915
mp 2773 504 2916
intro 2917
gen 2918
mp 122 504 2919
intro 2920
dne 2921
intro 2922
intro 2923
gen 2924
gen 2925
gen 2926
gen 2927
mp 136 2767 2928
intro 2929
= 119 17
imp 2931 80
all 2932
imp 2933 80
= 2859 17
spec 1322 8 504
+ 214 18
= 2937 1
= 2937 13
= 1 118
+ 214 17
= 1 2941
refl 1980
law 2943
subst 2942 1980 103 504 2944
refl 103
law 2946
subst 2940 103 1980 2945 2947
+ 1 2480
+ 1980 1
+ 2941 5
= 1 2951
= 2951 1
+ 2480 1
+ 17 214
+ 2955 5
= 2956 1
+ 5 757
spec 32 118 2797
+ 17 681
= 2960 25
spec 739 1 740
refl 2860
law 2963
subst 2961 119 757 2962 2964
+ 2955 1
+ 17 617
= 2966 2967
spec 857 118 858
spec 2968 1 2969
subst 2957 2860 2958 2965 2970
subst 2957 2958 2949 2959 2971
= 2951 13
spec 739 5 740
refl 2950
law 2975
subst 2973 1980 2480 2974 2976
subst 2953 2954 2949 2972 2977
subst 2952 2950 2949 2978 2976
+ 118 13
+ 214 918
= 2981 1
+ 5 2941
= 2983 8
refl 2836
law 2985
subst 2984 1980 2480 2974 2986
spec 751 1 752
spec 722 5 2988
subst 2982 2836 2949 2987 2989
= 2937 617
refl 2859
law 2992
subst 2991 8 13 2263 2993
subst 2938 2980 2949 2990 2994
subst 2938 2949 2950 2979 2995
subst 2939 1980 103 2948 2996
subst 2938 104 17 2468 2997
mp 2935 2936 2998
intro 2999
mp 1324 504 3000
intro 3001
gen 3002
mp 107 504 3003
intro 3004
dne 3005
mp 2934 504 3006
intro 3007
gen 3008
mp 107 504 3009
intro 3010
dne 3011
intro 3012
intro 3013
gen 3014
gen 3015
gen 3016
mp 117 2930 3017
intro 3018
= 2002 1
spec 97 0 504
= 2081 1
subst 3022 5 1 504 2249
mp 3020 3021 3023
intro 3024
intro 3025
gen 3026
gen 3027
mp 102 3019 3028
intro 3029
= 1995 175
spec 91 51 504
= 1 6
subst 3033 175 198 2016 2205
subst 1999 198 175 3034 1996
mp 3031 3032 3035
intro 3036
gen 3037
mp 94 3030 3038
intro 3039
spec 86 1 504
spec 3 1 504
mp 3 3041 3042
intro 3043
gen 3044
mp 89 3040 3045
intro 3046
= 2000 1
spec 81 0 504
mp 3048 3049 2006
intro 3050
gen 3051
mp 84 3047 3052
intro 3053
* 708 5
= 3055 1
* 1 18
* 5 708
= 3058 1
+ 2581 61
+ 2448 2486
= 3061 1
+ 67 61
+ 139 2486
+ 139 1
= 3064 3065
spec 63 1 504
spec 62 5 3067
refl 3063
law 3069
subst 3066 61 56 3068 3070
+ 1 2486
= 3061 3072
spec 62 17 3067
refl 3060
law 3075
subst 3073 2581 67 3074 3076
subst 3062 3063 74 3071 3077
* 5 104
+ 2448 56
= 3079 3080
spec 71 1 504
spec 70 17 3082
spec 3081 5 3083
subst 3059 3060 74 3078 3084
* 708 1
* 1 708
= 3086 3087
spec 63 18 504
spec 3088 1 3089
subst 3056 3057 74 3085 3090
gen 3091
gen 3092
gen 3093
mp 78 3054 3094
intro 3095
* 17 2229
* 17 175
+ 66 3098
= 3097 3099
imp 69 3100
all 3101
* 5 2000
* 5 0
+ 56 3104
= 3103 3105
ind 69
* 17 2002
= 3108 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3112 3113
* 17 0
= 1 3115
mul0 5
law 3117
refl 3104
law 3119
subst 3116 3104 0 3118 3120
refl 3111
law 3122
subst 3114 0 3104 3121 3123
= 1 3112
add0 56
law 3126
subst 3125 3111 56 3127 3123
subst 3110 3111 3105 3124 3128
= 3108 67
refl 3103
law 3131
subst 3130 2000 1 2006 3132
subst 3109 56 3105 3129 3133
mp 3106 3107 3134
* 103 2243
= 3136 1
* 17 9
s 18
* 103 3139
= 3140 1
+ 65 17
* 103 18
+ 3143 103
= 3144 1
+ 68 17
* 103 17
+ 3147 139
+ 3148 103
= 3149 1
+ 67 17
+ 66 3151
+ 139 103
+ 3147 3153
+ 3147 1
= 3154 3155
* 103 6
= 1 3157
mulS 17 1
law 3159
refl 3098
law 3161
subst 3158 3098 3151 3160 3162
refl 3152
law 3164
subst 3156 3151 3098 3163 3165
+ 3148 1
+ 3147 3065
= 3167 3168
+ 241 5
+ 3170 1
+ 241 8
= 3171 3172
all 3173
spec 23 66 504
spec 3174 67 3175
spec 3169 17 3176
subst 3150 3152 3099 3166 3177
= 3144 1969
refl 3142
law 3180
subst 3179 65 68 504 3181
subst 3145 3146 3099 3178 3182
mulS 17 8
law 3184
subst 3141 3142 3099 3183 3185
= 3136 281
addS 5 1
law 3188
refl 3097
law 3190
subst 3187 2229 9 3189 3191
subst 3137 3138 3099 3186 3192
intro 3193
gen 3194
mp 3102 3135 3195
gen 3196
gen 3197
mp 72 3096 3198
intro 3199
* 5 175
* 175 5
= 3201 3202
imp 62 3203
all 3204
* 1 0
= 3206 48
ind 62
= 3104 1
* 0 5
= 1 3210
spec 49 1 504
refl 48
law 3213
subst 3211 48 0 3212 3214
mul0 1
law 3216
subst 3209 0 48 3215 3217
mp 3207 3208 3218
* 17 6
= 3220 1
+ 56 5
+ 66 17
= 3223 1
+ 61 5
* 6 17
= 1 3226
spec 59 1 504
spec 58 5 3228
refl 3202
law 3230
subst 3227 3202 3225 3229 3231
= 3223 42
refl 3222
law 3234
subst 3233 56 61 504 3235
subst 3224 3225 3202 3232 3236
mulS 5 1
law 3238
subst 3221 3222 3202 3237 3239
intro 3240
gen 3241
mp 3205 3219 3242
gen 3243
mp 64 3200 3244
intro 3245
* 6 175
+ 3201 175
= 3247 3248
imp 58 3249
all 3250
* 175 0
+ 3206 0
= 3252 3253
ind 58
* 6 0
= 3256 1
+ 3104 0
= 1 3258
add0 3206
law 3260
refl 3253
law 3262
subst 3259 3253 3206 3261 3263
= 1 3104
refl 3206
law 3266
subst 3265 3206 0 3217 3267
subst 511 3206 3253 3264 3268
mul0 175
law 3270
subst 3257 0 3253 3269 3271
mp 3254 3255 3272
* 150 6
= 3274 1
+ 55 6
+ 1345 150
= 3277 1
+ 57 6
+ 66 5
+ 3280 150
= 3281 1
+ 57 5
s 3283
+ 3280 17
s 3285
= 3286 1
+ 3222 1
s 3288
+ 3223 5
s 3290
= 3291 1
+ 3222 175
+ 3223 6
= 3294 2231
= 1 3220
refl 3201
law 3297
subst 3296 3201 3222 3239 3298
refl 3293
law 3300
subst 3295 3222 3201 3299 3301
= 1 3294
addS 3222 1
law 3304
subst 3303 3293 3289 3305 3301
subst 3292 3293 3248 3302 3306
= 3286 175
+ 3280 1
+ 3113 5
= 3309 3310
+ 3147 5
+ 3312 1
+ 3155 5
= 3313 3314
all 3315
spec 29 56 504
spec 3316 1 3317
spec 3311 5 3318
refl 3284
law 3320
subst 3308 3283 3288 3319 3321
subst 3287 3289 3248 3307 3322
addS 57 5
law 3324
subst 3282 3284 3248 3323 3325
= 3277 2235
refl 3276
law 3328
subst 3327 55 57 504 3329
subst 3278 3279 3248 3326 3330
mulS 6 1
law 3332
subst 3275 3276 3248 3331 3333
intro 3334
gen 3335
mp 3251 3273 3336
gen 3337
mp 60 3246 3338
intro 3339
* 5 51
= 3341 1
+ 3206 1
+ 3104 5
= 3344 1
= 3344 13
refl 3343
law 3347
subst 3346 3206 0 3217 3348
subst 3345 2 1 3042 3349
mulS 1 0
law 3351
subst 3342 3343 1 3350 3352
gen 3353
mp 54 3340 3354
intro 3355
* 0 175
= 3357 0
imp 49 3358
all 3359
* 0 0
= 3361 0
ind 49
mul0 0
law 3364
mp 3362 3363 3365
* 0 6
= 3367 1
+ 48 0
+ 3210 0
= 3370 1
add0 48
law 3372
subst 3371 48 0 504 3373
mulS 0 1
law 3375
subst 3368 3369 0 3374 3376
intro 3377
gen 3378
mp 3360 3366 3379
mp 50 3356 3380
intro 3381
= 104 25
imp 3383 991
= 119 8
imp 3385 1062
all 3386
spec 40 17 504
spec 3387 5 3388
spec 3384 1 3389
= 126 1
= 849 1
subst 3392 13 8 941 504
subst 3391 42 8 3393 2384
mp 36 3390 3394
intro 3395
gen 3396
gen 3397
gen 3398
mp 47 3382 3399
intro 3400
+ 17 175
= 3402 2229
imp 3403 37
imp 38 3404
all 3405
= 2002 2000
imp 3407 95
ind 38
subst 3022 2000 1 2006 504
subst 258 2002 1 3410 2252
intro 3411
mp 3408 3409 3412
= 2337 9
inj 25 8
law 3415
+ 103 6
= 3417 1
subst 3418 2229 9 3189 504
= 1 3417
addS 17 1
law 3421
refl 3402
law 3423
subst 3420 3402 2337 3422 3424
subst 2340 3402 9 3419 3425
mp 3414 3416 3426
mp 36 504 3427
intro 3428
intro 3429
gen 3430
mp 3406 3413 3431
gen 3432
gen 3433
mp 41 3401 3434
intro 3435
+ 103 18
= 3437 1
+ 708 5
= 3439 1
+ 918 1
+ 730 1
+ 17 104
= 3442 3443
spec 857 17 858
spec 3444 1 3445
= 3439 13
spec 2352 5 2353
refl 19
law 3449
subst 3447 18 918 3448 3450
subst 3440 3441 31 3446 3451
= 1 3439
+ 708 1
+ 103 25
= 3454 3455
= 2950 2859
all 3457
spec 23 17 504
spec 3458 5 3459
spec 3456 1 3460
subst 3453 19 20 3461 3450
subst 3438 19 31 3452 3462
gen 3463
gen 3464
gen 3465
mp 35 3436 3466
intro 3467
+ 17 13
+ 126 17
= 1 3470
spec 3458 1 3459
spec 856 5 3472
refl 26
law 3474
subst 3471 26 3469 3473 3475
= 3437 104
refl 20
law 3478
subst 3477 8 13 2263 3479
subst 3438 3469 26 3476 3480
subst 3440 20 26 3481 3461
gen 3482
gen 3483
gen 3484
mp 30 3468 3485
intro 3486
+ 18 175
+ 17 2229
= 3488 3489
imp 21 3490
all 3491
+ 8 0
+ 5 2000
= 3493 3494
ind 21
+ 18 0
= 3497 1
= 18 25
= 1 2002
refl 2000
law 3501
subst 3500 2000 1 2006 3502
refl 8
law 3504
subst 3499 1 2000 3503 3505
add0 8
law 3507
subst 3498 8 3494 3506 3508
mp 3495 3496 3509
+ 708 6
= 3511 1
s 19
s 3439
= 3514 1
s 20
s 3437
= 3517 1
+ 17 9
+ 103 3139
= 3520 104
= 1 2243
subst 3522 2229 9 3189 2310
refl 3519
law 3524
subst 3521 9 2229 3523 3525
= 1 3520
addS 17 8
law 3528
subst 3527 3519 3516 3529 3525
subst 3518 3519 3489 3526 3530
= 3514 175
refl 3513
law 3533
subst 3532 19 20 504 3534
subst 3515 3516 3489 3531 3535
addS 18 1
law 3537
subst 3512 3513 3489 3536 3538
intro 3539
gen 3540
mp 3492 3510 3541
gen 3542
gen 3543
mp 24 3487 3544
intro 3545
+ 175 5
= 2229 3547
imp 14 3548
all 3549
= 2000 2
ind 14
+ 0 5
= 1 3553
refl 2
law 3555
subst 3554 2 1 3042 3556
subst 3020 1 2 3557 2006
mp 3551 3552 3558
= 3139 1
s 13
+ 6 17
= 1 3562
spec 11 1 504
spec 10 5 3564
refl 3547
law 3566
subst 3563 3547 3561 3565 3567
= 3139 175
refl 9
law 3570
subst 3569 8 13 504 3571
subst 3560 3561 3547 3568 3572
subst 2244 9 3547 3573 3189
intro 3574
gen 3575
mp 3550 3559 3576
gen 3577
mp 16 3546 3578
intro 3579
+ 6 175
s 2229
= 3581 3582
imp 10 3583
all 3584
+ 175 0
= 3586 2001
ind 10
+ 6 0
= 3589 1
subst 2182 1 2000 3503 2205
add0 175
law 3592
subst 3590 175 2001 3591 3593
mp 3587 3588 3594
+ 150 6
= 3596 1
s 7
s 2245
= 3599 1
s 9
s 3139
= 3602 175
refl 3601
law 3604
subst 3603 9 2229 3523 3605
= 3599 175
refl 3598
law 3608
subst 3607 7 9 504 3609
subst 3600 3601 3582 3606 3610
addS 6 1
law 3612
subst 3597 3598 3582 3611 3613
intro 3614
gen 3615
mp 3585 3595 3616
gen 3617
mp 12 3580 3618
intro 3619
+ 0 175
= 3621 175
imp 3 3622
all 3623
+ 0 0
= 3625 0
ind 3
add0 0
law 3628
mp 3626 3627 3629
+ 0 6
= 3631 1
s 2
s 3553
= 3634 175
refl 3633
law 3636
subst 3635 2 1 504 3637
addS 0 1
law 3639
subst 3632 3633 175 3638 3640
intro 3641
gen 3642
mp 3624 3630 3643
mp 4 3620 3644"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((((((∀ n6 : Nat, (((n2 + n6) = n0) → False)) → False) → ((n2 + n3) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((n2 + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n0 = 0) → (n5 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n4))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n0)) → ((∃ n6 : Nat, ((n2 + n6) = n1)) → ((((∃ n6 : Nat, ((n2 + n6) = n0)) → ((n2 + n3) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n2)) → (n3 = 0))) → ((((∃ n6 : Nat, ((n2 + n6) = n1)) → ((n2 + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n2)) → (n4 = 0))) → ((((n0 = 0) → (n5 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = (n3 + n1)))))) → (n5 = n4))))))))))))) :=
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
