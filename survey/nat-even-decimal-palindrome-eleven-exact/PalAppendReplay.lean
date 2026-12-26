-- Self-contained PalAppendKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PalAppendKernel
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

end PalAppendKernel



namespace PalAppendKernel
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

end PalAppendKernel



namespace PalAppendKernel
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

end PalAppendKernel



namespace PalAppendKernel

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

end PalAppendKernel



namespace PalAppendKernel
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

end PalAppendKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PalAppendKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PalAppendKernel.Term.var
  | "z" => some ``PalAppendKernel.Term.zero
  | "s" => some ``PalAppendKernel.Term.succ
  | "+" => some ``PalAppendKernel.Term.add
  | "*" => some ``PalAppendKernel.Term.mul
  | "bot" => some ``PalAppendKernel.Form.bot
  | "=" => some ``PalAppendKernel.Form.eq
  | "in" => some ``PalAppendKernel.Form.mem
  | "imp" => some ``PalAppendKernel.Form.imp
  | "all" => some ``PalAppendKernel.Form.allN
  | "allS" => some ``PalAppendKernel.Form.allS
  | "refl" => some ``PalAppendKernel.Law.refl
  | "inj" => some ``PalAppendKernel.Law.injective
  | "nz" => some ``PalAppendKernel.Law.nonzero
  | "add0" => some ``PalAppendKernel.Law.addZero
  | "addS" => some ``PalAppendKernel.Law.addSucc
  | "mul0" => some ``PalAppendKernel.Law.mulZero
  | "mulS" => some ``PalAppendKernel.Law.mulSucc
  | "?" => some ``PalAppendKernel.Proof.hole
  | "hyp" => some ``PalAppendKernel.Proof.hyp
  | "law" => some ``PalAppendKernel.Proof.law
  | "intro" => some ``PalAppendKernel.Proof.intro
  | "mp" => some ``PalAppendKernel.Proof.app
  | "dne" => some ``PalAppendKernel.Proof.dne
  | "gen" => some ``PalAppendKernel.Proof.genN
  | "genS" => some ``PalAppendKernel.Proof.genS
  | "spec" => some ``PalAppendKernel.Proof.specN
  | "specS" => some ``PalAppendKernel.Proof.specS
  | "subst" => some ``PalAppendKernel.Proof.subst
  | "ind" => some ``PalAppendKernel.Proof.ind
  | "comp" => some ``PalAppendKernel.Proof.comp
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

end PalAppendKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace PalAppendKernel.ReplayBlock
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

end PalAppendKernel.ReplayBlock


namespace PalAppendReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PalAppendKernel.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
+ 5 2
z
s 83
v n11
* 84 85
s 86
= 82 87
imp 88 10
all 89
imp 90 10
v n12
* 2 87
+ 93 4
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
+ 84 2
v n9
* 84 103
s 104
= 102 105
imp 106 10
all 107
imp 108 10
v n10
* 2 105
+ 111 83
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
s 84
+ 120 2
* 84 33
s 122
= 121 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 84
= 40 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
s 26
* 137 85
s 138
= 3 139
imp 140 10
all 141
imp 142 10
* 2 139
+ 144 0
= 92 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 143 150
imp 151 10
* 137 103
s 153
= 25 154
imp 155 10
all 156
imp 157 10
* 2 154
+ 159 14
= 110 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 158 165
imp 166 10
* 137 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 82 110
imp 183 10
all 184
imp 185 10
v n15
* 5 187
s 188
= 3 189
imp 190 10
all 191
imp 192 10
v n16
* 2 189
+ 195 0
= 194 196
imp 197 10
all 198
imp 199 10
imp 200 10
imp 193 201
imp 202 10
v n13
* 5 204
s 205
= 25 206
imp 207 10
all 208
imp 209 10
v n14
* 2 206
+ 212 14
= 211 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 210 218
imp 219 10
* 5 85
s 221
= 32 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 6
= 92 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
* 110 4
+ 6 236
s 237
+ 238 2
v n5
s 240
s 241
* 242 194
s 243
= 239 244
imp 245 10
all 246
imp 247 10
v n17
* 2 244
+ 250 237
= 249 251
imp 252 10
all 253
imp 254 10
imp 255 10
imp 248 256
imp 257 10
* 110 0
+ 6 259
s 260
+ 261 2
* 242 211
s 263
= 262 264
imp 265 10
all 266
imp 267 10
* 2 264
+ 269 260
= 187 270
imp 271 10
all 272
imp 273 10
imp 274 10
imp 268 275
imp 276 10
* 14 110
s 278
+ 279 2
* 242 92
s 281
= 280 282
imp 283 10
all 284
imp 285 10
* 2 282
+ 287 278
= 204 288
imp 289 10
all 290
imp 291 10
imp 292 10
imp 286 293
imp 294 10
imp 295 10
imp 277 296
imp 297 10
imp 298 10
imp 258 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 235 304
imp 220 305
imp 203 306
imp 186 307
all 308
all 309
all 310
all 311
* 2 0
+ 6 313
= 14 314
imp 312 315
imp 182 316
imp 167 317
imp 152 318
imp 136 319
imp 119 320
imp 101 321
all 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
all 332
all 333
imp 334 10
imp 81 335
imp 336 10"
noncomputable def certificate : PalAppendKernel.Proof :=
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
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
v n11
* 51 717
s 718
= 562 719
imp 720 89
all 721
imp 722 89
v n12
* 1 719
+ 725 127
= 724 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 723 731
imp 732 89
v n9
* 51 734
s 735
= 216 736
imp 737 89
all 738
imp 739 89
v n10
* 1 736
+ 742 0
= 741 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 740 748
imp 749 89
s 51
+ 751 1
* 51 519
s 753
= 752 754
imp 755 89
all 756
imp 757 89
* 1 754
+ 759 51
= 690 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 758 765
imp 766 89
s 512
* 768 717
s 769
= 665 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 112
= 724 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
* 768 734
s 784
= 169 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 17
= 741 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
* 768 519
s 799
= 7 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 5
= 690 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
= 562 741
imp 814 89
all 815
imp 816 89
v n15
* 561 818
s 819
= 665 820
imp 821 89
all 822
imp 823 89
v n16
* 1 820
+ 826 112
= 825 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 824 832
imp 833 89
v n13
* 561 835
s 836
= 169 837
imp 838 89
all 839
imp 840 89
v n14
* 1 837
+ 843 17
= 842 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 841 849
imp 850 89
* 561 717
s 852
= 7 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 5
= 724 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
* 741 127
+ 5 867
s 868
+ 869 1
s 563
* 871 825
s 872
= 870 873
imp 874 89
all 875
imp 876 89
v n17
* 1 873
+ 879 868
= 878 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 877 885
imp 886 89
* 741 112
+ 5 888
s 889
+ 890 1
* 871 842
s 892
= 891 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 889
= 818 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
* 17 741
s 907
+ 908 1
* 871 724
s 910
= 909 911
imp 912 89
all 913
imp 914 89
* 1 911
+ 916 907
= 835 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 915 922
imp 923 89
imp 924 89
imp 906 925
imp 926 89
imp 927 89
imp 887 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 866 933
imp 851 934
imp 834 935
imp 817 936
all 937
all 938
all 939
all 940
* 1 112
+ 5 942
= 17 943
imp 941 944
imp 813 945
imp 798 946
imp 783 947
imp 767 948
imp 750 949
imp 733 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
hyp
mp 716 964 964
mp 963 965 964
intro 966
intro 967
= 8 519
imp 969 89
all 970
imp 971 89
* 1 519
+ 5 973
= 17 974
imp 866 975
imp 851 976
imp 834 977
all 978
all 979
all 980
imp 972 981
all 982
s 519
* 984 724
s 985
= 562 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 127
= 835 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
* 984 741
s 1000
= 665 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 112
= 717 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
* 984 690
s 1015
= 7 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 5
= 734 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
* 1 127
+ 17 1030
= 112 1031
imp 1029 1032
imp 1014 1033
imp 999 1034
+ 563 1
s 690
* 1037 835
s 1038
= 1036 1039
imp 1040 89
all 1041
imp 1042 89
* 1 1039
+ 1044 364
= 842 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1043 1050
imp 1051 89
* 1037 717
s 1053
= 169 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 17
= 724 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
* 1037 734
s 1068
= 7 1069
imp 1070 89
all 1071
imp 1072 89
* 1 1069
+ 1074 5
= 741 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1073 1080
imp 1081 89
* 1 364
+ 5 1083
= 127 1084
imp 1082 1085
imp 1067 1086
imp 1052 1087
all 1088
s 734
* 1090 842
s 1091
= 665 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 112
= 818 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
* 1090 724
s 1106
= 169 1107
imp 1108 89
all 1109
imp 1110 89
* 1 1107
+ 1112 17
= 835 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
imp 1111 1118
imp 1119 89
* 1090 741
s 1121
= 7 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 5
= 717 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
* 1 512
+ 5 1136
= 17 1137
imp 1135 1138
imp 1120 1139
imp 1105 1140
all 1141
all 1142
+ 512 1
= 1144 512
imp 1145 89
all 1146
imp 1147 89
spec 982 364 964
spec 92 364 964
mp 1148 1149 1150
spec 1143 17 1151
spec 1089 5 1152
spec 1035 1 1153
mp 783 1154 964
mp 798 1155 964
mp 813 1156 964
intro 1157
= 7 519
imp 1159 89
all 1160
imp 1161 89
s 561
* 1163 818
s 1164
= 665 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 112
= 825 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
* 1163 835
s 1179
= 169 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 17
= 842 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
* 1163 717
s 1194
= 7 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 5
= 724 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
imp 1208 975
imp 1193 1209
imp 1178 1210
all 1211
all 1212
all 1213
imp 1162 1214
imp 982 1215
all 1216
= 2 512
imp 1218 89
all 1219
imp 1220 89
* 51 842
s 1222
= 665 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 112
= 818 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
* 51 724
s 1237
= 169 1238
imp 1239 89
all 1240
imp 1241 89
* 1 1238
+ 1243 17
= 835 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1242 1249
imp 1250 89
* 51 741
s 1252
= 7 1253
imp 1254 89
all 1255
imp 1256 89
* 1 1253
+ 1258 5
= 717 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
imp 1266 1138
imp 1251 1267
imp 1236 1268
all 1269
all 1270
all 1271
imp 1221 1272
ind 982
+ 17 973
= 112 1275
= 752 1253
imp 1277 89
all 1278
imp 1279 89
+ 1258 51
= 717 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
= 752 719
imp 1289 89
all 1290
imp 1291 89
+ 725 51
= 724 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
= 7 719
imp 1301 89
all 1302
imp 1303 89
+ 725 5
= 724 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1304 1310
imp 1311 89
= 51 1
imp 1312 1313
imp 1300 1314
= 7 1238
imp 1316 89
all 1317
imp 1318 89
+ 1243 5
= 835 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 1327 104
imp 1251 1328
all 1329
* 283 835
s 1331
= 169 1332
imp 1333 89
all 1334
imp 1335 89
* 1 1332
+ 1337 17
= 842 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1336 1343
imp 1344 89
= 7 1332
imp 1346 89
all 1347
imp 1348 89
+ 1337 5
= 842 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1349 1355
imp 1356 89
imp 1357 104
imp 1345 1358
all 1359
all 1360
= 818 462
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 460 1366
imp 1367 89
= 818 617
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 616 1373
imp 1374 89
imp 1375 104
imp 1368 1376
all 1377
all 1378
all 1379
spec 630 741 964
spec 1380 734 1381
spec 1361 0 1382
spec 1330 51 1383
spec 1315 1 1384
mp 1288 1385 964
mp 1266 1386 964
+ 1 753
= 112 1388
= 216 1238
imp 1390 89
all 1391
imp 1392 89
+ 1243 0
= 835 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1393 1399
imp 1400 89
* 51 835
s 1402
= 216 1403
imp 1404 89
all 1405
imp 1406 89
* 1 1403
+ 1408 0
= 842 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1407 1414
imp 1415 89
= 7 1403
imp 1417 89
all 1418
imp 1419 89
+ 1408 5
= 842 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1420 1426
imp 1427 89
= 0 1
imp 1428 1429
imp 1416 1430
= 169 1223
imp 1432 89
all 1433
imp 1434 89
+ 1228 17
= 818 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
= 7 1223
imp 1444 89
all 1445
imp 1446 89
+ 1228 5
= 818 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1447 1453
imp 1454 89
imp 1455 104
imp 1443 1456
all 1457
* 283 818
s 1459
= 169 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 17
= 825 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
= 7 1460
imp 1474 89
all 1475
imp 1476 89
+ 1465 5
= 825 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1477 1483
imp 1484 89
imp 1485 104
imp 1473 1486
all 1487
all 1488
= 878 462
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 460 1494
imp 1495 89
= 878 617
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 616 1501
imp 1502 89
imp 1503 104
imp 1496 1504
all 1505
all 1506
all 1507
spec 630 724 964
spec 1508 717 1509
spec 1489 0 1510
spec 1458 0 1511
spec 1431 5 1512
mp 1401 1513 964
mp 1251 1514 964
+ 0 753
= 1 1516
+ 984 1
= 1518 1223
imp 1519 89
all 1520
imp 1521 89
+ 1228 519
= 818 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1522 1528
imp 1529 89
+ 1037 1
* 51 818
s 1532
= 1531 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 690
= 825 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
= 7 1533
imp 1547 89
all 1548
imp 1549 89
+ 1538 5
= 825 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
= 519 1
imp 1558 1559
imp 1546 1560
* 51 825
s 1562
= 169 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 17
= 878 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
= 7 1563
imp 1577 89
all 1578
imp 1579 89
+ 1568 5
= 878 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1580 1586
imp 1587 89
imp 1588 104
imp 1576 1589
all 1590
* 283 878
s 1592
= 169 1593
imp 1594 89
all 1595
imp 1596 89
v n18
* 1 1593
+ 1599 17
= 1598 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1597 1605
imp 1606 89
= 7 1593
imp 1608 89
all 1609
imp 1610 89
+ 1599 5
= 1598 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 1619 104
imp 1607 1620
all 1621
all 1622
v n19
= 1624 462
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 460 1629
imp 1630 89
= 1624 617
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 616 1636
imp 1637 89
imp 1638 104
imp 1631 1639
all 1640
all 1641
all 1642
spec 630 842 964
spec 1643 835 1644
spec 1623 0 1645
spec 1591 512 1646
spec 1561 17 1647
mp 1530 1648 964
mp 1236 1649 964
* 51 512
+ 0 1651
= 1516 1
+ 0 512
spec 3 512 964
= 1516 2
spec 56 512 964
refl 1652
law 1658
subst 1656 1651 512 1657 1659
subst 1653 1654 512 1655 1660
subst 1517 1652 512 1661 1659
subst 1517 512 17 1650 1662
subst 1389 0 5 1515 1663
subst 1276 51 1 1387 1664
intro 1665
intro 1666
intro 1667
gen 1668
gen 1669
gen 1670
intro 1671
mp 1273 1274 1672
* 563 825
s 1674
= 7 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 5
= 878 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
imp 1688 89
all 1689
* 168 878
s 1691
= 7 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 5
= 1598 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
= 1624 318
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 307 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
all 1718
spec 335 818 964
spec 1719 842 1720
spec 1708 112 1721
* 5 690
+ 17 1723
= 112 1724
* 768 818
s 1726
= 7 1727
imp 1728 89
all 1729
imp 1730 89
* 1 1727
+ 1732 5
= 825 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1731 1738
imp 1739 89
imp 1740 89
all 1741
* 168 825
s 1743
= 7 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 5
= 878 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
= 1598 318
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 307 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
all 1770
spec 335 842 964
spec 1771 835 1772
spec 1760 127 1773
* 17 734
+ 112 1775
= 127 1776
* 984 842
s 1778
= 7 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 5
= 818 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
imp 1792 89
all 1793
* 168 818
s 1795
= 7 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 5
= 825 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
= 878 318
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 307 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
all 1822
spec 335 835 964
spec 1823 724 1824
spec 1812 364 1825
* 112 741
+ 127 1827
= 364 1828
* 835 127
+ 5 1830
s 1831
+ 1832 1
s 1037
* 1834 1624
s 1835
= 1833 1836
imp 1837 89
all 1838
imp 1839 89
v n20
* 1 1836
+ 1842 1831
= 1841 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1840 1848
imp 1849 89
* 835 112
+ 5 1851
s 1852
+ 1853 1
* 1834 878
s 1855
= 1854 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 1852
= 1598 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
* 17 835
s 1870
+ 1871 1
* 1834 818
s 1873
= 1872 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 1870
= 825 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
imp 1887 89
imp 1869 1888
imp 1889 89
imp 1890 89
imp 1850 1891
imp 1892 89
imp 1893 89
all 1894
* 984 825
s 1896
= 169 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 17
= 878 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
* 984 1598
s 1911
= 665 1912
imp 1913 89
all 1914
imp 1915 89
* 1 1912
+ 1917 112
= 1624 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1916 1923
imp 1924 89
= 1518 835
imp 1926 89
all 1927
imp 1928 89
= 1531 842
imp 1930 89
all 1931
imp 1932 89
* 1037 1624
s 1934
= 562 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 127
= 1841 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
* 1037 878
s 1949
= 665 1950
imp 1951 89
all 1952
imp 1953 89
* 1 1950
+ 1955 112
= 1598 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1954 1961
imp 1962 89
* 1037 818
s 1964
= 7 1965
imp 1966 89
all 1967
imp 1968 89
* 1 1965
+ 1970 5
= 825 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1969 1976
imp 1977 89
* 842 364
+ 5 1979
s 1980
+ 1981 1
s 1090
* 1983 1841
s 1984
= 1982 1985
imp 1986 89
all 1987
imp 1988 89
v n21
* 1 1985
+ 1991 1980
= 1990 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1989 1997
imp 1998 89
* 842 127
+ 5 2000
s 2001
+ 2002 1
* 1983 1598
s 2004
= 2003 2005
imp 2006 89
all 2007
imp 2008 89
* 1 2005
+ 2010 2001
= 1624 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2009 2016
imp 2017 89
* 17 842
s 2019
+ 2020 1
* 1983 825
s 2022
= 2021 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 2019
= 878 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2018 2037
imp 2038 89
imp 2039 89
imp 1999 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 1978 2045
imp 1963 2046
imp 1948 2047
imp 1933 2048
+ 1090 1
= 2050 818
imp 2051 89
all 2052
imp 2053 89
* 1090 1841
s 2055
= 1036 2056
imp 2057 89
all 2058
imp 2059 89
* 1 2056
+ 2061 364
= 1990 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2060 2067
imp 2068 89
* 1090 1598
s 2070
= 169 2071
imp 2072 89
all 2073
imp 2074 89
* 1 2071
+ 2076 17
= 1624 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2075 2082
imp 2083 89
* 1090 825
s 2085
= 7 2086
imp 2087 89
all 2088
imp 2089 89
* 1 2086
+ 2091 5
= 878 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
* 818 512
+ 5 2100
s 2101
+ 2102 1
s 741
s 2104
* 2105 1990
s 2106
= 2103 2107
imp 2108 89
all 2109
imp 2110 89
v n22
* 1 2107
+ 2113 2101
= 2112 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2111 2119
imp 2120 89
* 818 112
+ 5 2122
s 2123
+ 2124 1
* 2105 1624
s 2126
= 2125 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 2123
= 1841 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
* 17 818
s 2141
+ 2142 1
* 2105 878
s 2144
= 2143 2145
imp 2146 89
all 2147
imp 2148 89
* 1 2145
+ 2150 2141
= 1598 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
imp 2158 89
imp 2140 2159
imp 2160 89
imp 2161 89
imp 2121 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2099 2167
imp 2084 2168
imp 2069 2169
imp 2054 2170
all 2171
+ 2104 1
= 2173 825
imp 2174 89
all 2175
imp 2176 89
* 2104 1990
s 2178
= 665 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 112
= 2112 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
* 2104 1624
s 2193
= 169 2194
imp 2195 89
all 2196
imp 2197 89
* 1 2194
+ 2199 17
= 1841 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2198 2205
imp 2206 89
* 2104 878
s 2208
= 7 2209
imp 2210 89
all 2211
imp 2212 89
* 1 2209
+ 2214 5
= 1598 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
* 825 127
+ 5 2223
s 2224
+ 2225 1
s 717
s 2227
* 2228 2112
s 2229
= 2226 2230
imp 2231 89
all 2232
imp 2233 89
v n23
* 1 2230
+ 2236 2224
= 2235 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2234 2242
imp 2243 89
* 825 112
+ 5 2245
s 2246
+ 2247 1
* 2228 1841
s 2249
= 2248 2250
imp 2251 89
all 2252
imp 2253 89
* 1 2250
+ 2255 2246
= 1990 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2254 2261
imp 2262 89
* 17 825
s 2264
+ 2265 1
* 2228 1598
s 2267
= 2266 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 2264
= 1624 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
imp 2281 89
imp 2263 2282
imp 2283 89
imp 2284 89
imp 2244 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2222 2290
imp 2207 2291
imp 2192 2292
imp 2177 2293
all 2294
all 2295
= 562 878
imp 2297 89
all 2298
imp 2299 89
* 561 2112
s 2301
= 665 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 112
= 2235 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
* 561 1841
s 2316
= 169 2317
imp 2318 89
all 2319
imp 2320 89
* 1 2317
+ 2322 17
= 1990 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2321 2328
imp 2329 89
* 561 1598
s 2331
= 7 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 5
= 1624 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
* 878 127
+ 5 2346
s 2347
+ 2348 1
* 871 2235
s 2350
= 2349 2351
imp 2352 89
all 2353
imp 2354 89
v n24
* 1 2351
+ 2357 2347
= 2356 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2355 2363
imp 2364 89
* 878 112
+ 5 2366
s 2367
+ 2368 1
* 871 1990
s 2370
= 2369 2371
imp 2372 89
all 2373
imp 2374 89
* 1 2371
+ 2376 2367
= 2112 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2375 2382
imp 2383 89
* 17 878
s 2385
+ 2386 1
* 871 1624
s 2388
= 2387 2389
imp 2390 89
all 2391
imp 2392 89
* 1 2389
+ 2394 2385
= 1841 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2393 2400
imp 2401 89
imp 2402 89
imp 2384 2403
imp 2404 89
imp 2405 89
imp 2365 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2345 2411
imp 2330 2412
imp 2315 2413
imp 2300 2414
all 2415
all 2416
all 2417
spec 2418 512 964
spec 2296 17 2419
spec 2172 5 2420
spec 2049 1 2421
mp 1929 2422 964
mp 1925 2423 964
mp 1910 2424 964
mp 1792 2425 964
* 127 717
+ 364 2427
= 512 2428
* 1 724
+ 512 2430
= 519 2431
* 5 724
= 1036 1874
imp 2434 89
all 2435
imp 2436 89
+ 1879 364
= 825 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
* 112 842
s 2446
+ 2447 1
= 2448 2023
imp 2449 89
all 2450
imp 2451 89
+ 2028 2446
= 878 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
= 7 2023
imp 2461 89
all 2462
imp 2463 89
+ 2028 5
= 878 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2464 2470
imp 2471 89
= 1870 1
imp 2472 2473
imp 2460 2474
= 169 2145
imp 2476 89
all 2477
imp 2478 89
+ 2150 17
= 1598 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2479 2485
imp 2486 89
= 7 2145
imp 2488 89
all 2489
imp 2490 89
+ 2150 5
= 1598 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2491 2497
imp 2498 89
imp 2499 104
imp 2487 2500
all 2501
* 283 1598
s 2503
= 169 2504
imp 2505 89
all 2506
imp 2507 89
* 1 2504
+ 2509 17
= 1624 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 2508 2515
imp 2516 89
= 7 2504
imp 2518 89
all 2519
imp 2520 89
+ 2509 5
= 1624 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 2529 104
imp 2517 2530
all 2531
all 2532
= 1841 462
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 460 2538
imp 2539 89
= 1841 617
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 616 2545
imp 2546 89
imp 2547 104
imp 2540 2548
all 2549
all 2550
all 2551
spec 630 818 964
spec 2552 842 2553
spec 2533 984 2554
spec 2502 2433 2555
spec 2475 127 2556
mp 1887 2557 964
mp 2445 2558 964
* 1870 724
+ 1 2560
= 519 2561
* 724 17
+ 1 2563
+ 768 1
= 2565 1856
imp 2566 89
all 2567
imp 2568 89
+ 1861 512
= 1598 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
+ 17 2000
s 2578
+ 2579 1
= 2580 2005
imp 2581 89
all 2582
imp 2583 89
+ 2010 2578
= 1624 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2584 2590
imp 2591 89
= 7 2005
imp 2593 89
all 2594
imp 2595 89
+ 2010 5
= 1624 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
= 1852 1
imp 2604 2605
imp 2592 2606
= 169 2127
imp 2608 89
all 2609
imp 2610 89
+ 2132 17
= 1841 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2611 2617
imp 2618 89
= 7 2127
imp 2620 89
all 2621
imp 2622 89
+ 2132 5
= 1841 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 104
imp 2619 2632
all 2633
* 283 1841
s 2635
= 169 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 17
= 1990 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
= 7 2636
imp 2650 89
all 2651
imp 2652 89
+ 2641 5
= 1990 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 104
imp 2649 2662
all 2663
all 2664
= 2112 462
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 460 2670
imp 2671 89
= 2112 617
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 616 2677
imp 2678 89
imp 2679 104
imp 2672 2680
all 2681
all 2682
all 2683
spec 630 878 964
spec 2684 825 2685
spec 2665 984 2686
spec 2634 2564 2687
spec 2607 364 2688
mp 1869 2689 964
mp 2577 2690 964
+ 1852 2560
= 1 2692
* 724 112
+ 1 2694
= 1518 1836
imp 2696 89
all 2697
imp 2698 89
+ 1842 519
= 1841 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2699 2705
imp 2706 89
+ 17 1979
s 2708
+ 2709 1
= 2710 1985
imp 2711 89
all 2712
imp 2713 89
+ 1991 2708
= 1990 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
= 7 1985
imp 2723 89
all 2724
imp 2725 89
+ 1991 5
= 1990 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
= 1831 1
imp 2734 2735
imp 2722 2736
= 169 2107
imp 2738 89
all 2739
imp 2740 89
+ 2113 17
= 2112 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
= 7 2107
imp 2750 89
all 2751
imp 2752 89
+ 2113 5
= 2112 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2753 2759
imp 2760 89
imp 2761 104
imp 2749 2762
all 2763
* 283 2112
s 2765
= 169 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 17
= 2235 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
= 7 2766
imp 2780 89
all 2781
imp 2782 89
+ 2771 5
= 2235 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 2791 104
imp 2779 2792
all 2793
all 2794
= 2356 462
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 460 2800
imp 2801 89
= 2356 617
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 616 2807
imp 2808 89
imp 2809 104
imp 2802 2810
all 2811
all 2812
all 2813
spec 630 1624 964
spec 2814 1598 2815
spec 2795 984 2816
spec 2764 2695 2817
spec 2737 512 2818
mp 1850 2819 964
mp 2707 2820 964
* 835 1
+ 5 2822
= 2823 2692
* 5 717
+ 17 2825
= 1 127
= 169 1965
imp 2828 89
all 2829
imp 2830 89
+ 1970 17
= 825 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
= 562 2071
imp 2840 89
all 2841
imp 2842 89
+ 2076 127
= 1624 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2843 2849
imp 2850 89
+ 112 2430
= 127 2852
imp 2099 2853
imp 2851 2854
imp 2069 2855
= 2565 2179
imp 2857 89
all 2858
imp 2859 89
+ 2184 512
= 2112 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2860 2866
imp 2867 89
* 1 835
+ 5 2869
= 364 2870
imp 2222 2871
imp 2207 2872
imp 2868 2873
all 2874
* 2227 2112
s 2876
= 665 2877
imp 2878 89
all 2879
imp 2880 89
* 1 2877
+ 2882 112
= 2235 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2881 2888
imp 2889 89
* 2227 1841
s 2891
= 169 2892
imp 2893 89
all 2894
imp 2895 89
* 1 2892
+ 2897 17
= 1990 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2896 2903
imp 2904 89
* 2227 1598
s 2906
= 7 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 5
= 1624 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
* 1 842
+ 5 2921
= 17 2922
imp 2920 2923
imp 2905 2924
imp 2890 2925
all 2926
all 2927
+ 690 1
= 2929 842
imp 2930 89
all 2931
imp 2932 89
= 2929 1037
imp 2934 89
all 2935
imp 2936 89
+ 734 1
= 2938 1090
imp 2939 89
all 2940
imp 2941 89
= 2050 5
imp 2943 89
all 2944
imp 2945 89
= 2938 5
imp 2947 89
all 2948
imp 2949 89
imp 2946 2950
imp 2942 2951
+ 741 1
= 2953 17
imp 2954 89
all 2955
imp 2956 89
= 2953 5
imp 2958 89
all 2959
imp 2960 89
imp 108 2961
imp 2957 2962
all 2963
spec 125 519 964
spec 2964 984 2965
spec 2952 835 2966
spec 102 519 964
mp 2937 2967 2968
mp 1933 2969 964
mp 2933 964 2970
spec 2928 112 2971
spec 2875 17 2972
spec 2856 5 2973
mp 1948 2974 964
mp 1963 2975 964
mp 2839 2976 964
refl 112
law 2978
subst 2827 112 2826 2977 2979
* 17 724
+ 112 2981
* 835 2982
+ 5 2983
= 2984 1
* 717 724
* 5 2986
+ 2987 2981
+ 1 2988
* 2433 717
+ 2564 2990
= 2692 1
+ 1 2981
+ 2993 2987
* 112 835
+ 5 2995
* 724 835
* 17 2997
+ 2996 2998
= 2999 1
+ 2981 2987
+ 1 3001
+ 2995 2998
+ 5 3003
= 3004 8
+ 2995 1
+ 1 2995
= 3006 3007
spec 15 2981 964
spec 3008 2987 3009
refl 3002
law 3011
subst 3005 3001 2988 3010 3012
+ 2996 1
+ 5 3006
= 3014 3015
spec 23 1 964
spec 22 2981 3017
spec 3016 2987 3018
subst 3000 3002 2989 3013 3019
+ 2993 2990
+ 2996 2560
= 3022 3014
= 2560 1
* 724 717
* 5 3025
* 835 724
* 17 3027
= 3028 70
= 2822 2869
spec 66 724 964
spec 3030 717 3031
refl 3026
law 3033
subst 3029 3025 2986 3032 3034
* 1870 1
* 17 2822
= 3036 3037
* 148 1
* 112 59
= 3039 3040
all 3041
spec 86 5 964
spec 3042 724 3043
spec 3038 717 3044
subst 3024 3026 2987 3035 3045
refl 3021
law 3047
subst 3023 2990 2987 3046 3048
= 2692 2561
= 1852 8
spec 3030 17 3031
refl 2564
law 3053
subst 3051 2563 2981 3052 3054
refl 2991
law 3056
subst 3050 2564 2993 3055 3057
subst 2992 3021 2994 3049 3058
subst 2992 2994 2989 3020 3059
subst 2693 2991 2989 3060 3057
= 2984 8
* 724 2826
= 2983 1
+ 2825 17
* 724 3065
+ 2981 112
* 835 3067
= 3068 1
* 724 2825
+ 3070 2563
* 835 2981
+ 3072 1851
= 3073 1
+ 2987 2563
+ 2998 1851
+ 2998 1
= 3076 3077
refl 3075
law 3079
subst 3078 2563 2981 3052 3080
+ 1 1851
= 3073 3082
= 3072 1
* 724 5
* 3085 717
* 835 17
* 3087 724
= 3088 2430
spec 3030 5 3031
refl 3086
law 3091
subst 3089 3085 2433 3090 3092
= 1 3088
* 3087 1
* 835 70
= 3095 3096
* 842 5
* 3098 1
* 842 59
= 3099 3100
all 3101
spec 86 724 964
spec 3102 5 3103
spec 3097 717 3104
subst 3094 3086 3070 3105 3092
subst 3084 3086 2990 3093 3106
subst 3084 2990 3026 3045 3107
subst 3084 3026 2987 3035 3108
refl 3071
law 3110
subst 3083 3070 2987 3109 3111
subst 3074 3075 2988 3081 3112
+ 2981 1
* 835 3114
+ 3072 2822
= 3115 3116
* 842 8
* 842 1
+ 3098 3119
= 3118 3120
all 3121
spec 74 724 964
spec 3122 2825 3123
spec 3117 17 3124
subst 3069 3071 2988 3113 3125
= 2983 2822
+ 1 112
= 113 3128
spec 15 17 964
spec 3129 2825 3130
refl 3063
law 3132
subst 3127 2826 3065 3131 3133
subst 3064 3066 2988 3126 3134
+ 1 3063
refl 3136
law 3137
subst 3062 3063 2988 3135 3138
subst 2985 2989 2991 3061 3139
subst 2824 2826 112 2980 3140
subst 2693 2695 512 2821 3141
subst 2562 2564 364 2691 3142
subst 2432 2433 127 2559 3143
intro 3144
mp 1887 964 964
intro 3146
intro 3147
mp 1889 964 3148
intro 3149
dne 3150
mp 1887 3145 3151
intro 3152
mp 1869 964 964
intro 3154
intro 3155
mp 1889 964 3156
intro 3157
dne 3158
mp 1869 3153 3159
intro 3160
mp 1890 964 964
intro 3162
intro 3163
mp 1892 964 3164
intro 3165
dne 3166
mp 1890 3161 3167
intro 3168
mp 1850 964 964
intro 3170
intro 3171
mp 1892 964 3172
intro 3173
dne 3174
mp 1850 3169 3175
intro 3176
mp 1893 3177 964
mp 2429 964 3178
intro 3179
gen 3180
mp 1895 2426 3181
intro 3182
dne 3183
mp 1829 964 3184
intro 3185
gen 3186
mp 1794 1826 3187
intro 3188
dne 3189
mp 1777 964 3190
intro 3191
gen 3192
mp 1742 1774 3193
intro 3194
dne 3195
mp 1725 964 3196
intro 3197
gen 3198
mp 1690 1722 3199
intro 3200
dne 3201
intro 3202
intro 3203
intro 3204
gen 3205
gen 3206
gen 3207
intro 3208
intro 3209
gen 3210
mp 1217 1673 3211
mp 983 1158 3212
intro 3213
intro 3214
intro 3215
intro 3216
intro 3217
intro 3218
intro 3219
gen 3220
gen 3221
gen 3222
gen 3223
gen 3224
gen 3225
gen 3226
gen 3227
gen 3228
gen 3229
gen 3230
gen 3231
mp 963 968 3232
intro 3233
imp 363 268
imp 229 3235
all 3236
+ 364 17
+ 3238 1
= 3239 5
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
imp 229 3247
imp 3248 89
imp 3249 89
all 3250
+ 512 112
+ 3252 1
= 3253 5
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 271 3258
imp 3259 89
imp 3260 89
imp 229 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
spec 281 113 964
spec 3266 5 3267
* 563 5
s 3269
= 562 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 127
= 17 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
= 169 519
imp 3284 89
all 3285
imp 3286 89
* 168 690
s 3288
= 7 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 5
= 734 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
imp 3302 325
imp 3287 3303
all 3304
all 3305
imp 3306 89
imp 3283 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 699 650
imp 683 3316
all 3317
all 3318
imp 3319 89
all 3320
+ 364 1
= 3322 5
imp 3323 89
all 3324
imp 3325 89
= 8 364
imp 3327 89
all 3328
imp 3329 89
imp 3330 268
imp 229 3331
all 3332
= 1144 5
imp 3334 89
all 3335
imp 3336 89
imp 3302 650
imp 3287 3338
all 3339
all 3340
imp 3341 89
all 3342
imp 3343 89
imp 3337 3344
imp 3333 3345
imp 229 3346
+ 519 1
= 3348 5
imp 3349 89
all 3350
imp 3351 89
* 168 734
s 3353
= 7 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 5
= 741 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
imp 3367 650
imp 511 3368
all 3369
all 3370
imp 3371 89
all 3372
imp 3373 89
imp 3352 3374
imp 271 3375
imp 229 3376
all 3377
= 2929 5
imp 3379 89
all 3380
imp 3381 89
= 717 521
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 518 3387
imp 3388 89
imp 3389 650
imp 511 3390
all 3391
all 3392
imp 3393 89
all 3394
imp 3395 89
imp 3382 3396
imp 271 3397
imp 229 3398
all 3399
all 3400
spec 663 127 964
spec 3401 112 3402
spec 3378 17 3403
spec 3347 1 3404
mp 229 3405 964
mp 3237 3406 964
= 3322 3238
imp 3408 89
all 3409
imp 3410 89
= 1144 3252
imp 3412 89
all 3413
imp 3414 89
imp 3257 3337
imp 3415 3416
= 3348 17
imp 3418 89
all 3419
imp 3420 89
imp 108 3352
imp 3421 3422
all 3423
+ 127 5
spec 125 127 964
spec 3424 3425 3426
spec 3417 1 3427
= 3425 3425
spec 3409 5 964
refl 3425
law 3431
mp 3429 3430 3432
intro 3433
mp 3411 3428 3434
mp 3243 3435 964
mp 3326 3407 3436
* 768 5
s 3438
= 1036 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 364
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
= 169 690
imp 3453 89
all 3454
imp 3455 89
imp 3367 325
imp 3456 3457
all 3458
all 3459
imp 3460 89
imp 3452 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
* 563 112
s 3470
= 562 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 127
= 5 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
= 7 381
imp 3485 89
all 3486
imp 3487 89
* 1 381
+ 3489 5
= 127 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3488 3495
imp 3496 89
= 112 3490
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3488 3502
imp 3503 89
imp 3497 3504
imp 3287 3505
all 3506
all 3507
imp 3508 89
imp 3484 3509
imp 3510 89
imp 3511 89
all 3512
imp 3330 416
imp 229 3514
all 3515
= 8 512
imp 3517 89
all 3518
imp 3519 89
imp 3520 497
imp 229 3521
all 3522
* 768 127
s 3524
= 169 3525
imp 3526 89
all 3527
imp 3528 89
* 1 3525
+ 3530 17
= 5 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3529 3536
imp 3537 89
= 364 521
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 518 3543
imp 3544 89
imp 3545 535
imp 3456 3546
all 3547
all 3548
imp 3549 89
imp 3538 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 264 3555
imp 3523 3556
imp 493 3557
imp 264 368
imp 229 3559
all 3560
= 169 384
imp 3562 89
all 3563
imp 3564 89
* 1 384
+ 3566 17
= 5 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
= 512 692
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 689 3579
imp 3580 89
= 112 692
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 689 3586
imp 3587 89
imp 3581 3588
imp 511 3589
all 3590
all 3591
imp 3592 89
imp 3574 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 363 3598
imp 3561 3599
imp 359 3600
all 3601
spec 551 1 964
spec 550 5 3603
spec 3602 112 3604
spec 3558 17 3605
mp 225 3606 964
mp 3516 3607 964
= 3253 17
imp 3609 89
all 3610
imp 3611 89
= 113 3252
imp 3613 89
all 3614
imp 3615 89
+ 519 127
= 128 3617
imp 3618 89
all 3619
imp 3620 89
+ 3617 1
= 3622 5
imp 3623 89
all 3624
imp 3625 89
imp 3626 635
imp 3621 3627
= 3322 17
imp 3629 89
all 3630
imp 3631 89
imp 108 3326
imp 3632 3633
all 3634
spec 125 17 964
spec 3635 3238 3636
spec 3628 5 3637
+ 17 364
= 3639 3238
spec 3614 364 964
spec 3129 364 3130
mp 3640 3641 3642
intro 3643
mp 3616 3638 3644
mp 3612 3645 964
mp 117 3608 3646
* 984 5
s 3648
= 2565 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 512
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
= 169 734
imp 3663 89
all 3664
imp 3665 89
* 168 741
s 3667
= 7 3668
imp 3669 89
all 3670
imp 3671 89
* 1 3668
+ 3673 5
= 717 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3672 3679
imp 3680 89
imp 3681 325
imp 3666 3682
all 3683
all 3684
imp 3685 89
imp 3662 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
spec 3692 1 964
imp 3302 3504
imp 3287 3696
all 3697
all 3698
imp 3699 89
imp 3484 3700
imp 3701 89
spec 3464 17 964
mp 3484 964 964
= 665 690
imp 3705 89
all 3706
imp 3707 89
* 283 512
s 3709
= 7 3710
imp 3711 89
all 3712
imp 3713 89
* 1 3710
+ 3715 5
= 364 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3714 3721
imp 3722 89
= 127 3716
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3714 3728
imp 3729 89
imp 3723 3730
imp 3708 3731
= 364 692
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 689 3737
imp 3738 89
imp 3581 3739
imp 3666 3740
all 3741
spec 3742 5 964
spec 3732 1 3743
mp 3287 3744 964
* 283 734
s 3746
= 7 3747
imp 3748 89
all 3749
imp 3750 89
* 1 3747
+ 3752 5
= 741 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3751 3758
imp 3759 89
imp 3760 3723
imp 3708 3761
imp 3681 3581
imp 3666 3763
all 3764
spec 3765 5 964
spec 3762 1 3766
mp 3287 3767 964
mp 3302 3768 964
mp 3497 3745 3769
intro 3770
intro 3771
gen 3772
gen 3773
mp 3699 3704 3774
intro 3775
mp 3702 3703 3776
intro 3777
mp 3466 3695 3778
intro 3779
intro 3780
mp 3508 964 964
intro 3782
intro 3783
mp 3510 964 3784
intro 3785
dne 3786
mp 3508 3781 3787
intro 3788
intro 3704
intro 3790
mp 3510 964 3791
intro 3792
dne 3793
mp 3484 3789 3794
intro 3795
mp 3511 3796 964
mp 3694 964 3797
intro 3798
gen 3799
mp 3513 3647 3800
intro 3801
dne 3802
mp 3469 964 3803
intro 3804
gen 3805
mp 3321 3437 3806
intro 3807
dne 3808
intro 3809
mp 3243 964 964
intro 3811
intro 3812
mp 3245 964 3813
intro 3814
dne 3815
mp 3243 3810 3816
intro 3817
mp 3237 964 964
intro 3819
intro 3820
mp 3245 964 3821
intro 3822
dne 3823
mp 3237 3818 3824
intro 3825
mp 3246 964 964
intro 3827
intro 3828
mp 3248 964 3829
intro 3830
dne 3831
mp 3246 3826 3832
intro 3833
mp 229 964 964
intro 3835
intro 3836
mp 3248 964 3837
intro 3838
dne 3839
mp 229 3834 3840
intro 3841
mp 3249 3842 964
mp 3315 964 3843
intro 3844
gen 3845
mp 3251 3268 3846
intro 3847
dne 3848
gen 3849
gen 3850
gen 3851
gen 3852
mp 716 3234 3853
intro 3854
= 169 127
imp 3856 89
all 3857
imp 3858 89
imp 699 3504
imp 3859 3860
all 3861
all 3862
imp 3863 89
all 3864
imp 3865 89
imp 264 3866
all 3867
= 25 17
imp 3869 89
all 3870
imp 3871 89
spec 3867 5 964
spec 92 5 964
mp 3872 3873 3874
intro 3875
= 169 561
imp 3877 89
all 3878
imp 3879 89
imp 3880 3860
all 3881
all 3882
imp 3883 89
all 3884
imp 3885 89
imp 423 3886
imp 3867 3887
all 3888
= 2 17
imp 3890 89
all 3891
imp 3892 89
= 169 0
imp 3894 89
all 3895
imp 3896 89
imp 3897 651
all 3898
all 3899
imp 3900 89
all 3901
imp 3902 89
imp 3893 3903
ind 3867
= 512 3490
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3488 3910
imp 3911 89
= 0 318
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 307 3917
imp 3918 89
imp 3912 3919
imp 3897 3920
all 3921
all 3922
spec 3901 0 964
= 169 17
imp 3925 89
all 3926
imp 3927 89
spec 181 5 964
= 665 0
imp 3930 89
all 3931
imp 3932 89
= 665 5
imp 3934 89
all 3935
imp 3936 89
imp 97 3937
imp 3933 3938
= 562 17
imp 3940 89
all 3941
imp 3942 89
= 562 5
imp 3944 89
all 3945
imp 3946 89
imp 108 3947
imp 3943 3948
all 3949
spec 125 6 964
spec 3950 0 3951
spec 3939 5 3952
mp 3897 3953 964
spec 97 5 964
mp 3893 3954 3955
mp 3928 3929 3956
intro 3957
dne 3958
intro 3959
intro 3960
gen 3961
gen 3962
mp 3923 3924 3963
intro 3964
intro 3965
mp 3904 3905 3966
mp 264 964 964
= 169 563
imp 3969 89
all 3970
imp 3971 89
imp 3302 535
imp 3972 3973
all 3974
all 3975
imp 3976 89
all 3977
imp 3978 89
= 519 3716
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3714 3984
imp 3985 89
imp 3986 89
all 3987
imp 699 89
all 3989
imp 3990 89
= 734 318
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 307 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
all 4001
spec 335 364 964
spec 4002 127 4003
spec 3991 5 4004
= 169 768
imp 4006 89
all 4007
imp 4008 89
imp 3367 3588
imp 4009 4010
all 4011
all 4012
imp 4013 89
all 4014
imp 4015 89
* 561 364
s 4017
= 169 4018
imp 4019 89
all 4020
imp 4021 89
* 1 4018
+ 4023 17
= 5 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4022 4029
imp 4030 89
imp 3739 3588
imp 683 4032
all 4033
all 4034
imp 4035 89
imp 4031 4036
imp 4037 89
imp 4038 89
all 4039
= 216 364
imp 4041 89
all 4042
imp 4043 89
= 59 512
imp 4045 89
all 4046
imp 4047 89
imp 3330 4048
imp 229 4049
all 4050
* 563 512
s 4052
= 169 4053
imp 4054 89
all 4055
imp 4056 89
* 1 4053
+ 4058 17
= 5 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 4057 4064
imp 4065 89
= 512 3295
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 3293 4071
imp 4072 89
= 112 3295
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 3293 4078
imp 4079 89
imp 4073 4080
imp 3287 4081
all 4082
all 4083
imp 4084 89
imp 4066 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 3330 4090
imp 4051 4091
imp 4044 4092
= 216 512
imp 4094 89
all 4095
imp 4096 89
= 59 519
imp 4098 89
all 4099
imp 4100 89
imp 264 4101
imp 229 4102
all 4103
* 283 519
s 4105
= 169 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 17
= 5 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
= 519 3360
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 3358 4124
imp 4125 89
= 112 3360
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 3358 4131
imp 4132 89
imp 4126 4133
imp 511 4134
all 4135
all 4136
imp 4137 89
imp 4119 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 3520 4143
imp 4104 4144
imp 4097 4145
all 4146
= 690 521
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 518 4152
imp 4153 89
imp 4154 535
imp 511 4155
all 4156
all 4157
imp 4158 89
imp 507 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 264 4164
imp 500 4165
imp 493 4166
all 4167
all 4168
spec 551 5 964
spec 4169 112 4170
spec 4147 17 4171
spec 4093 1 4172
mp 359 4173 964
imp 972 4048
imp 229 4175
spec 4176 1 964
mp 229 4177 964
= 128 512
imp 4179 89
all 4180
imp 4181 89
= 25 364
imp 4183 89
all 4184
imp 4185 89
imp 3326 108
imp 4186 4187
spec 125 1 964
spec 124 112 4189
spec 4188 364 4190
mp 363 4191 964
mp 4182 4192 964
mp 3520 4178 4193
intro 4194
intro 4195
gen 4196
mp 371 4174 4197
= 3348 127
imp 4199 89
all 4200
imp 4201 89
= 25 690
imp 4203 89
all 4204
imp 4205 89
imp 3382 108
imp 4206 4207
spec 124 512 4189
spec 4208 112 4209
* 561 519
s 4211
= 7 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 5
= 690 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
= 8 690
imp 4226 89
all 4227
imp 4228 89
imp 4225 4229
= 8 734
imp 4231 89
all 4232
imp 4233 89
imp 3302 4234
all 4235
= 741 318
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 307 4241
imp 4242 89
= 8 741
imp 4244 89
all 4245
imp 4246 89
imp 4243 4247
all 4248
all 4249
spec 556 512 964
spec 4250 364 4251
spec 4236 17 4252
spec 4230 1 4253
mp 3986 4254 964
mp 972 4210 4255
mp 4202 4256 964
mp 363 4198 4257
= 169 984
imp 4259 89
all 4260
imp 4261 89
imp 3681 4080
imp 4262 4263
all 4264
all 4265
imp 4266 89
all 4267
imp 4268 89
spec 4267 1 964
= 5 364
imp 4271 89
= 665 519
imp 4273 89
all 4274
imp 4275 89
* 283 690
s 4277
= 7 4278
imp 4279 89
all 4280
imp 4281 89
* 1 4278
+ 4283 5
= 512 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
= 127 4284
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4282 4296
imp 4297 89
imp 4291 4298
imp 4276 4299
= 364 3360
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 3358 4305
imp 4306 89
imp 4126 4307
imp 3456 4308
all 4309
spec 4310 5 964
spec 4300 1 4311
mp 683 4312 964
* 283 741
s 4314
= 7 4315
imp 4316 89
all 4317
imp 4318 89
* 1 4315
+ 4320 5
= 717 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4319 4326
imp 4327 89
imp 4328 4291
imp 4276 4329
* 168 717
s 4331
= 7 4332
imp 4333 89
all 4334
imp 4335 89
* 1 4332
+ 4337 5
= 724 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4336 4343
imp 4344 89
imp 4345 4126
imp 3456 4346
all 4347
spec 4348 5 964
spec 4330 1 4349
mp 683 4350 964
mp 3367 4351 964
mp 3739 4313 4352
intro 4353
= 25 512
imp 4355 89
all 4356
imp 4357 89
= 17 1
imp 4359 89
imp 4360 3937
imp 121 4361
spec 210 5 964
spec 4362 364 4363
= 665 6
imp 4365 89
all 4366
imp 4367 89
imp 4368 121
spec 252 5 964
spec 4369 364 4370
mp 4009 4371 964
mp 4358 4364 4372
mp 4272 4373 964
mp 683 4354 4374
mp 3588 964 4375
intro 4376
* 6 690
s 4378
= 169 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 17
= 127 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
= 1 17
refl 5
law 4394
subst 4393 5 364 964 4395
= 7 785
imp 4397 89
all 4398
imp 4399 89
+ 790 5
= 741 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4400 4406
imp 4407 89
= 127 1022
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 1020 4413
imp 4414 89
= 562 785
imp 4416 89
all 4417
imp 4418 89
+ 790 127
= 741 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
= 1036 1001
imp 4428 89
all 4429
imp 4430 89
+ 1006 364
= 717 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4431 4437
imp 4438 89
= 7 1001
imp 4440 89
all 4441
imp 4442 89
+ 1006 5
= 717 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4443 4449
imp 4450 89
= 127 1
imp 4451 4452
imp 4439 4453
= 7 1054
imp 4455 89
all 4456
imp 4457 89
+ 1059 5
= 724 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4458 4464
imp 4465 89
imp 4466 104
imp 1067 4467
all 4468
* 283 724
s 4470
= 169 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 17
= 835 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
= 7 4471
imp 4485 89
all 4486
imp 4487 89
+ 4476 5
= 835 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
imp 4496 104
imp 4484 4497
all 4498
all 4499
= 842 462
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 460 4505
imp 4506 89
= 842 617
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 616 4512
imp 4513 89
imp 4514 104
imp 4507 4515
all 4516
all 4517
all 4518
spec 630 734 964
spec 4519 690 4520
spec 4500 364 4521
spec 4469 112 4522
spec 4454 1 4523
mp 4427 4524 964
mp 4408 4525 964
subst 4415 112 1 4526 964
intro 4527
* 6 741
s 4529
= 169 4530
imp 4531 89
all 4532
imp 4533 89
* 1 4530
+ 4535 17
= 717 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4534 4541
imp 4542 89
= 1 512
refl 364
law 4545
subst 4544 364 5 4396 4546
subst 4543 5 364 4547 964
mp 4408 4528 4548
subst 4392 364 5 4396 4549
mp 3588 964 4550
intro 4551
mp 4272 4377 4552
intro 4553
dne 4554
intro 4555
intro 4556
gen 4557
gen 4558
mp 4013 4270 4559
intro 4560
intro 4561
mp 4035 964 964
intro 4563
intro 4564
mp 4037 964 4565
intro 4566
dne 4567
mp 4035 4562 4568
intro 4569
mp 4031 964 964
intro 4571
intro 4572
mp 4037 964 4573
intro 4574
dne 4575
mp 4031 4570 4576
intro 4577
mp 4038 4578 964
mp 4269 964 4579
intro 4580
gen 4581
mp 4040 4258 4582
intro 4583
dne 4584
mp 4016 964 4585
intro 4586
gen 4587
mp 3988 4005 4588
intro 4589
dne 4590
mp 3979 964 4591
intro 4592
gen 4593
mp 3865 3968 4594
intro 4595
dne 4596
intro 4597
= 25 168
imp 4599 89
all 4600
imp 4601 89
imp 186 108
imp 4602 4603
spec 124 193 4189
spec 4604 17 4605
spec 102 1 964
mp 102 4606 4607
mp 423 4608 964
mp 264 4598 4609
intro 4610
intro 4611
gen 4612
mp 3889 3967 4613
mp 3868 3876 4614
intro 4615
intro 4616
intro 4617
gen 4618
gen 4619
gen 4620
gen 4621
mp 664 3855 4622
intro 4623
+ 470 5
= 4625 364
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 616 4630
imp 4631 89
+ 470 17
= 4633 364
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 460 4638
imp 4639 89
= 665 4018
imp 4641 89
all 4642
imp 4643 89
* 4018 1
+ 4645 112
= 4646 512
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
= 7 4018
imp 4654 89
all 4655
imp 4656 89
+ 4645 5
= 4658 512
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4657 4663
imp 4664 89
imp 4665 4359
imp 4653 4666
* 4053 1
+ 4668 17
= 4669 519
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4057 4674
imp 4675 89
= 7 4053
imp 4677 89
all 4678
imp 4679 89
+ 4668 5
= 4681 519
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 4688 104
imp 4676 4689
all 4690
= 587 690
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 586 4696
imp 4697 89
= 289 690
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 287 4703
imp 4704 89
imp 4705 104
imp 4698 4706
all 4707
all 4708
spec 606 127 964
spec 4709 302 4710
spec 4691 5 4711
spec 4667 1 4712
+ 4023 5
= 512 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4657 4719
imp 4720 89
imp 4721 4665
* 514 1
+ 4723 5
= 4724 519
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 518 4729
imp 4730 89
imp 528 4731
all 4732
= 690 318
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 307 4738
imp 4739 89
= 309 690
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 307 4745
imp 4746 89
imp 4740 4747
all 4748
all 4749
spec 611 127 964
spec 4750 112 4751
spec 4733 17 4752
spec 4722 5 4753
mp 469 4754 964
mp 4640 4713 4755
spec 4722 1 4753
mp 624 4757 964
mp 4632 4756 4758
intro 4759
intro 4760
gen 4761
gen 4762
gen 4763
gen 4764
gen 4765
mp 631 4624 4766
intro 4767
mp 307 964 964
intro 4769
intro 4770
mp 324 964 4771
intro 4772
dne 4773
mp 307 964 4774
mp 322 964 964
intro 4776
intro 4777
mp 324 964 4778
intro 4779
dne 4780
spec 4635 1 964
* 428 5
+ 4783 17
= 4784 1
= 1 364
refl 127
law 4787
subst 4786 127 318 964 4788
= 4784 42
= 470 461
spec 66 303 964
spec 4791 1 4792
refl 309
law 4794
subst 4790 308 317 4793 4795
subst 4785 318 127 4789 4796
mp 310 4782 4797
intro 4798
mp 4637 964 4799
intro 4800
gen 4801
mp 321 4781 4802
intro 4803
dne 4804
mp 313 4775 4805
intro 4806
intro 4807
gen 4808
gen 4809
gen 4810
gen 4811
mp 612 4768 4812
intro 4813
imp 573 89
all 4815
= 112 17
+ 568 17
= 569 4818
+ 1 127
= 4820 3128
= 127 112
imp 4821 4822
+ 1 364
= 4824 13
= 364 5
imp 4825 4826
all 4827
spec 46 112 964
spec 4828 17 4829
spec 4823 568 4830
* 563 17
+ 4832 127
= 4833 1
= 512 1
* 563 1
+ 4836 112
+ 4832 112
= 4837 4838
= 1 5
imp 264 4359
imp 121 4841
spec 214 5 964
spec 4842 1 4843
= 665 563
imp 4845 89
all 4846
imp 4847 89
= 562 768
imp 4849 89
all 4850
imp 4851 89
+ 3269 112
= 4853 512
+ 4836 127
= 4855 512
imp 4856 204
imp 4854 4857
imp 4852 4858
= 1036 984
imp 4860 89
all 4861
imp 4862 89
+ 3438 127
= 4864 519
* 768 1
+ 4866 364
= 4867 519
imp 4868 204
imp 4865 4869
imp 4863 4870
all 4871
= 2565 1037
imp 4873 89
all 4874
imp 4875 89
+ 3648 364
= 4877 690
* 984 1
+ 4879 17
= 4880 690
imp 4881 204
imp 4878 4882
imp 4876 4883
all 4884
all 4885
= 562 1090
imp 4887 89
all 4888
imp 4889 89
* 1037 5
+ 4891 112
= 4892 734
* 1037 1
+ 4894 17
= 4895 734
imp 4896 204
imp 4893 4897
imp 4890 4898
all 4899
all 4900
all 4901
= 569 741
= 572 741
imp 4904 204
imp 4903 4905
imp 567 4906
all 4907
all 4908
all 4909
all 4910
spec 581 364 964
spec 4911 127 4912
spec 4902 17 4913
spec 4886 112 4914
spec 4872 1 4915
spec 4859 5 4916
mp 4848 4917 964
mp 573 4918 964
mp 570 4919 964
mp 108 4844 4920
= 1036 768
imp 4922 89
all 4923
imp 4924 89
= 4833 512
= 4837 512
imp 4927 264
imp 4926 4928
imp 4925 4929
= 2565 984
imp 4931 89
all 4932
imp 4933 89
+ 3438 364
= 4935 519
+ 4866 127
= 4937 519
imp 4938 204
imp 4936 4939
imp 4934 4940
all 4941
= 1518 1037
imp 4943 89
all 4944
imp 4945 89
+ 3648 512
= 4947 690
imp 4948 4882
imp 4946 4949
all 4950
all 4951
spec 4902 112 4913
spec 4952 17 4953
spec 4942 5 4954
spec 4930 1 4955
mp 567 4956 964
mp 570 4957 964
mp 573 4958 964
mp 204 4921 4959
subst 4393 5 1 4960 4395
refl 1
law 4962
subst 4840 1 5 4961 4963
refl 4818
law 4965
subst 4839 5 1 4964 4966
= 1 4853
refl 572
law 4969
subst 4968 572 364 964 4970
subst 4835 572 4818 4967 4971
subst 4834 364 4818 4972 964
mp 4819 4831 4973
mp 4817 964 4974
intro 4975
gen 4976
mp 4816 964 4977
intro 4978
dne 4979
mp 37 964 4980
intro 4981
gen 4982
mp 590 964 4983
intro 4984
dne 4985
intro 4986
mp 598 964 964
intro 4988
intro 4989
mp 600 964 4990
intro 4991
dne 4992
mp 598 4987 4993
intro 4994
mp 287 964 964
intro 4996
intro 4997
mp 600 964 4998
intro 4999
dne 5000
mp 287 4995 5001
intro 5002
mp 601 5003 964
intro 5004
mp 591 964 964
intro 5006
intro 5007
mp 593 964 5008
intro 5009
dne 5010
mp 591 5005 5011
intro 5012
mp 586 964 964
intro 5014
intro 5015
mp 593 964 5016
intro 5017
dne 5018
mp 586 5013 5019
intro 5020
mp 594 5021 964
intro 5022
intro 5023
gen 5024
gen 5025
gen 5026
gen 5027
mp 607 4814 5028
intro 5029
s 4833
+ 5031 1
= 5032 4833
imp 5033 89
all 5034
imp 5035 89
spec 181 569 964
+ 4853 1
= 5038 4833
imp 5039 89
all 5040
imp 5041 89
= 5032 4853
imp 5043 89
all 5044
imp 5045 89
* 768 112
+ 5047 364
s 5048
+ 5049 1
* 768 17
+ 5051 127
= 5050 5052
imp 5053 89
all 5054
imp 5055 89
+ 5052 1
= 5057 5
imp 5058 89
all 5059
imp 5060 89
= 5050 5
imp 5062 89
all 5063
imp 5064 89
imp 5061 5065
imp 5056 5066
* 984 127
+ 5068 512
s 5069
+ 5070 1
= 5071 17
imp 5072 89
all 5073
imp 5074 89
= 5071 5
imp 5076 89
all 5077
imp 5078 89
imp 108 5079
imp 5075 5080
all 5081
s 569
spec 125 5083 964
spec 5082 572 5084
spec 5067 569 5085
+ 4832 563
+ 5087 1
= 5088 4853
imp 5089 89
all 5090
imp 5091 89
= 5032 5087
imp 5093 89
all 5094
imp 5095 89
+ 5047 768
= 5050 5097
imp 5098 89
all 5099
imp 5100 89
+ 5097 1
= 5102 5
imp 5103 89
all 5104
imp 5105 89
imp 5106 5065
imp 5101 5107
+ 568 561
spec 5082 5109 5084
spec 5108 572 5110
+ 4832 561
+ 5112 1
= 5113 5087
imp 5114 89
all 5115
imp 5116 89
= 5032 5112
imp 5118 89
all 5119
imp 5120 89
+ 5047 563
= 5050 5122
imp 5123 89
all 5124
imp 5125 89
+ 5122 1
= 5127 5
imp 5128 89
all 5129
imp 5130 89
imp 5131 5065
imp 5126 5132
+ 568 283
spec 5082 5134 5084
spec 5133 5109 5135
= 5083 5134
= 5031 1
imp 5138 5065
spec 110 5083 964
spec 5139 5134 5140
= 1 5112
addS 568 112
law 5143
refl 5134
law 5145
subst 5142 5134 5083 5144 5146
mp 5137 5141 5147
mp 5121 5136 5148
+ 4832 1
= 5150 4832
imp 5151 89
all 5152
imp 5153 89
+ 5047 1
= 5155 5047
imp 5156 89
all 5157
imp 5158 89
= 1036 5
imp 5160 89
all 5161
imp 5162 89
+ 5047 5
= 5127 5164
imp 5165 89
all 5166
imp 5167 89
imp 5163 5168
imp 5159 5169
+ 5068 1
= 5171 5068
imp 5172 89
all 5173
imp 5174 89
+ 5068 17
+ 5176 1
+ 5068 5
= 5177 5178
imp 5179 89
all 5180
imp 5181 89
imp 108 5182
imp 5175 5183
all 5184
* 1037 364
+ 5186 1
= 5187 112
imp 5188 89
all 5189
imp 5190 89
+ 5186 17
+ 5192 1
= 5193 135
imp 5194 89
all 5195
imp 5196 89
imp 108 5197
imp 5191 5198
all 5199
all 5200
spec 144 568 964
spec 5201 568 5202
spec 5185 283 5203
spec 5170 561 5204
spec 92 568 964
mp 5154 5205 5206
mp 567 5207 964
mp 5117 5149 5208
mp 5096 5111 5209
+ 3269 1
= 5211 4853
imp 5212 89
all 5213
imp 5214 89
= 5088 3269
imp 5216 89
all 5217
imp 5218 89
= 5102 5051
imp 5220 89
all 5221
imp 5222 89
+ 5051 1
= 5224 5
imp 5225 89
all 5226
imp 5227 89
imp 5228 5106
imp 5223 5229
+ 5068 984
+ 5231 1
= 5232 17
imp 5233 89
all 5234
imp 5235 89
= 5232 5
imp 5237 89
all 5238
imp 5239 89
imp 108 5240
imp 5236 5241
all 5242
spec 125 5109 964
spec 5243 571 5244
spec 5230 572 5245
* 563 168
+ 5247 1
= 5248 3269
imp 5249 89
all 5250
imp 5251 89
= 5088 5247
imp 5253 89
all 5254
imp 5255 89
* 768 283
= 5102 5257
imp 5258 89
all 5259
imp 5260 89
+ 5257 1
= 5262 5
imp 5263 89
all 5264
imp 5265 89
imp 5266 5106
imp 5261 5267
* 561 6
spec 5243 5269 5244
spec 5268 571 5270
= 5109 5269
= 5087 1
imp 5273 5106
spec 110 5109 964
spec 5274 5269 5275
= 1 5247
mulS 561 5
law 5278
refl 5269
law 5280
subst 5277 5269 5109 5279 5281
mp 5272 5276 5282
mp 5256 5271 5283
= 1036 563
imp 5285 89
all 5286
imp 5287 89
= 2565 768
imp 5289 89
all 5290
imp 5291 89
= 5262 3438
imp 5293 89
all 5294
imp 5295 89
imp 3937 5296
imp 5292 5297
= 1518 984
imp 5299 89
all 5300
imp 5301 89
* 984 17
+ 5303 1
= 5304 3648
imp 5305 89
all 5306
imp 5307 89
imp 108 5308
imp 5302 5309
all 5310
= 1531 112
imp 5312 89
all 5313
imp 5314 89
* 1037 17
+ 5316 1
= 5317 148
imp 5318 89
all 5319
imp 5320 89
imp 108 5321
imp 5315 5322
all 5323
all 5324
spec 157 561 964
spec 5325 561 5326
spec 5311 6 5327
spec 5298 1 5328
spec 92 561 964
mp 5288 5329 5330
mp 186 5331 964
mp 5252 5284 5332
mp 5219 5246 5333
= 572 572
spec 5213 17 964
mp 5335 5336 4970
intro 5337
mp 5215 5334 5338
mp 5092 5210 5339
mp 5046 5086 5340
= 572 569
= 4853 1
imp 5343 5061
spec 110 572 964
spec 5344 569 5345
= 1 4833
refl 569
law 5348
subst 5347 569 364 964 5349
subst 5343 364 569 5350 964
mp 5342 5346 5351
mp 5042 5341 5352
mp 5036 5037 5353
intro 5354
imp 204 89
spec 559 1 964
spec 558 5 5357
mp 5356 5358 964
mp 186 5355 5359
intro 5360
dne 5361
intro 5362
intro 5363
intro 5364
gen 5365
gen 5366
gen 5367
gen 5368
gen 5369
gen 5370
mp 582 5030 5371
intro 5372
imp 4840 89
spec 210 1 964
spec 209 5 5375
imp 272 264
spec 206 5 964
spec 5377 1 5378
mp 200 5379 964
mp 204 5376 5380
imp 4359 121
spec 110 5 964
spec 5382 1 5383
subst 4840 1 5 964 4963
mp 104 5384 5385
mp 108 964 5386
intro 5387
mp 5374 5381 5388
intro 5389
gen 5390
gen 5391
mp 560 5373 5392
intro 5393
+ 5 317
= 5395 127
spec 4184 317 964
* 5 428
+ 17 5398
= 5399 1
= 25 42
spec 15 5 964
spec 5401 317 5402
subst 5400 318 127 4789 5403
mp 5396 5397 5404
intro 5405
mp 4186 964 5406
intro 5407
gen 5408
mp 321 4781 5409
intro 5410
dne 5411
intro 5412
gen 5413
gen 5414
gen 5415
gen 5416
mp 557 5394 5417
intro 5418
= 7 127
imp 5420 89
all 5421
imp 5422 89
* 6 364
s 5424
* 5425 1
* 4018 17
s 5427
= 5426 5428
imp 5429 89
all 5430
imp 5431 89
imp 5423 5432
all 5433
imp 5434 89
all 5435
imp 204 368
imp 229 5437
all 5438
* 6 512
s 5440
* 5441 1
* 3710 17
s 5443
= 5442 5444
imp 5445 89
all 5446
imp 5447 89
imp 423 5448
all 5449
imp 5450 89
all 5451
imp 5452 89
imp 5439 5453
imp 359 5454
spec 442 17 964
spec 5455 5 5456
mp 493 5457 964
mp 500 5458 964
+ 4023 112
= 5 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 4644 5465
imp 5466 89
imp 699 3588
imp 683 5468
all 5469
all 5470
imp 5471 89
imp 5467 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
s 4783
* 427 364
+ 5479 17
* 5478 5480
+ 364 5481
= 5482 462
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 460 5487
imp 5488 89
* 4053 112
s 5490
* 4052 519
+ 5492 127
* 5491 5493
+ 519 5494
= 5495 521
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 518 5500
imp 5501 89
imp 528 5502
imp 511 5503
all 5504
all 5505
imp 5506 89
imp 5489 5507
imp 5508 89
s 308
* 302 127
+ 5511 5
* 5510 5512
+ 127 5513
spec 5475 5514 964
= 25 427
imp 5516 89
all 5517
imp 5518 89
imp 121 4368
spec 175 5 964
spec 5520 302 5521
= 128 427
imp 5523 89
all 5524
imp 5525 89
= 25 127
imp 5527 89
all 5528
imp 5529 89
= 113 364
imp 5531 89
all 5532
imp 5533 89
imp 3326 121
imp 5534 5535
= 128 17
imp 5537 89
all 5538
imp 5539 89
imp 108 635
imp 5540 5541
all 5542
spec 125 5 964
spec 5543 112 5544
spec 5536 302 5545
mp 5530 5546 964
* 51 127
+ 5548 1
= 5549 427
imp 5550 89
all 5551
imp 5552 89
= 128 5548
imp 5554 89
all 5555
imp 5556 89
* 51 364
= 3322 5558
imp 5559 89
all 5560
imp 5561 89
+ 5558 1
= 5563 5
imp 5564 89
all 5565
imp 5566 89
imp 5567 3326
imp 5562 5568
= 1144 17
imp 5570 89
all 5571
imp 5572 89
imp 108 3337
imp 5573 5574
all 5575
* 51 112
spec 125 112 964
spec 5576 5577 5578
spec 5569 302 5579
= 112 5577
imp 4452 3326
spec 110 112 964
spec 5582 5577 5583
= 1 5548
spec 56 112 964
refl 5577
law 5587
subst 5585 5577 112 5586 5588
mp 5581 5584 5589
mp 5557 5580 5590
= 128 127
imp 5592 89
all 5593
imp 5594 89
= 216 283
imp 5596 89
all 5597
imp 5598 89
= 216 561
imp 5600 89
all 5601
imp 5602 89
= 5563 568
imp 5604 89
all 5605
imp 5606 89
imp 3326 5607
imp 5603 5608
= 216 563
imp 5610 89
all 5611
imp 5612 89
* 51 17
+ 5614 1
= 5615 3269
imp 5616 89
all 5617
imp 5618 89
imp 108 5619
imp 5613 5620
all 5621
= 5615 148
imp 5623 89
all 5624
imp 5625 89
imp 108 5626
imp 493 5627
all 5628
all 5629
spec 157 51 964
spec 5630 168 5631
spec 5622 112 5632
spec 5609 112 5633
spec 220 17 964
mp 5599 5634 5635
spec 92 112 964
mp 5595 5636 5637
mp 5553 5591 5638
mp 5526 5547 5639
mp 5519 5522 5640
mp 460 964 5641
* 1 5512
+ 5643 127
* 5644 303
+ 5645 5
= 5514 5646
spec 5484 5644 964
s 470
* 5649 5480
+ 364 5650
* 1 5480
+ 5652 364
* 5653 428
+ 5654 17
= 5651 5655
s 4645
* 4017 512
+ 5658 5
* 5657 5659
+ 512 5660
* 1 5659
+ 5662 512
* 5663 4018
+ 5664 5
= 5661 5665
all 5666
s 4668
* 4052 17
+ 5669 5
* 5668 5670
+ 17 5671
* 1 5670
+ 5673 17
* 5674 4053
+ 5675 5
= 5672 5676
all 5677
all 5678
spec 455 302 964
spec 5679 127 5680
spec 5667 5 5681
spec 5656 1 5682
mp 5647 5648 5683
intro 5684
mp 5486 5642 5685
intro 5686
mp 5489 964 5687
= 4723 5494
imp 5689 89
all 5690
imp 5691 89
= 690 4112
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 4110 5697
imp 5698 89
* 4106 1
= 5700 5
imp 5701 89
all 5702
imp 5703 89
+ 690 5
= 5705 4112
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 4110 5710
imp 5711 89
imp 5704 5712
imp 5699 5713
+ 5658 112
* 5428 5715
* 561 690
s 5717
= 169 5718
imp 5719 89
all 5720
imp 5721 89
* 1 5718
+ 5723 17
= 734 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5722 5729
imp 5730 89
* 5718 1
= 5732 5
imp 5733 89
all 5734
imp 5735 89
+ 734 5
= 5737 5724
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5722 5742
imp 5743 89
imp 5736 5744
imp 5731 5745
all 5746
= 169 3747
imp 5748 89
all 5749
imp 5750 89
+ 3752 17
= 741 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5751 5757
imp 5758 89
* 3747 1
= 5760 5
imp 5761 89
all 5762
imp 5763 89
+ 741 5
= 5765 5752
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5751 5770
imp 5771 89
imp 5764 5772
imp 5759 5773
all 5774
all 5775
= 717 462
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 460 5781
imp 5782 89
+ 717 5
= 5784 462
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 460 5789
imp 5790 89
imp 474 5791
imp 5783 5792
all 5793
all 5794
all 5795
spec 488 512 964
spec 5796 364 5797
spec 5776 5 5798
spec 5747 1 5799
spec 5714 5716 5800
mp 528 5801 964
= 4723 5491
imp 5803 89
all 5804
imp 5805 89
* 800 127
s 5807
= 5700 5808
imp 5809 89
all 5810
imp 5811 89
* 5808 5
= 5700 5813
imp 5814 89
all 5815
imp 5816 89
imp 5812 5817
= 5732 17
imp 5819 89
all 5820
imp 5821 89
= 5732 69
imp 5823 89
all 5824
imp 5825 89
imp 5822 5826
all 5827
spec 249 5425 964
spec 5828 5428 5829
spec 5818 5715 5830
= 7 512
imp 5832 89
all 5833
imp 5834 89
* 6 519
s 5836
* 5837 1
= 5838 5808
imp 5839 89
all 5840
imp 5841 89
imp 5835 5842
spec 5843 5 964
mp 511 5844 964
mp 5806 5831 5845
mp 5692 5802 5846
intro 5847
intro 5848
gen 5849
gen 5850
mp 5506 5688 5851
intro 5852
mp 5509 5515 5853
intro 5854
mp 5477 964 5855
intro 5856
gen 5857
mp 5436 5459 5858
intro 5859
dne 5860
intro 5861
intro 5862
intro 5863
gen 5864
gen 5865
gen 5866
gen 5867
mp 552 5419 5868
intro 5869
mp 460 964 964
intro 5871
intro 5872
mp 468 964 5873
intro 5874
dne 5875
mp 460 964 5876
mp 466 964 964
intro 5878
intro 5879
mp 468 964 5880
intro 5881
dne 5882
+ 512 17
= 5884 5460
imp 5885 89
all 5886
imp 5887 89
= 4645 17
imp 5889 89
all 5890
+ 519 112
+ 4058 127
= 5892 5893
imp 5894 89
all 5895
imp 5896 89
* 8 4018
+ 5898 112
= 5884 5899
spec 5895 8 964
* 18 4053
+ 5902 127
= 3128 5903
* 5 4018
+ 5905 112
= 1 519
refl 512
law 5908
subst 5907 512 5906 964 5909
* 17 4053
+ 5911 127
+ 5912 1
= 5913 5903
= 1 112
* 4053 5
= 1 5916
refl 4645
law 5918
subst 5917 4645 17 964 5919
refl 17
law 5921
subst 5915 17 4645 5920 5922
+ 5912 5916
= 5924 1
* 127 364
* 1 5926
* 5 5926
* 5 364
+ 5929 112
+ 5928 5930
+ 5 5931
+ 1083 5932
+ 5927 5933
+ 1 5934
= 1 5903
= 5903 1
+ 5928 5929
+ 5 5938
+ 1083 5939
+ 5927 5940
+ 1 5941
+ 5942 112
* 364 512
* 5 5944
* 5 512
* 17 5944
* 17 512
+ 5947 5948
+ 17 5949
+ 5946 5950
+ 5945 5951
+ 5 5952
+ 5953 127
= 5954 1
+ 5941 112
+ 1 5956
+ 5952 127
+ 5 5958
= 5959 8
= 5958 1
+ 5940 112
+ 5927 5962
+ 5951 127
+ 5945 5964
+ 5945 1
= 5965 5966
= 5964 1
+ 5939 112
+ 1083 5969
+ 5950 127
+ 5946 5971
+ 5946 1
= 5972 5973
= 5971 1
+ 5938 112
+ 5 5976
+ 5949 127
+ 17 5978
= 5979 25
+ 5949 1
+ 5948 1
+ 5947 5982
= 5981 5983
* 512 519
* 112 5985
+ 5986 5
+ 5987 1
+ 5986 8
= 5988 5989
all 5990
spec 23 5928 964
spec 5991 5929 5992
spec 5984 112 5993
refl 5977
law 5995
subst 5980 5976 5931 5994 5996
+ 5950 1
+ 17 5981
= 5998 5999
+ 112 8
= 159 6001
all 6002
spec 23 5 964
spec 6003 5938 6004
spec 6000 112 6005
subst 5975 5977 5932 5997 6006
refl 5970
law 6008
subst 5974 5969 5932 6007 6009
+ 5951 1
+ 5946 5998
= 6011 6012
* 17 519
+ 6014 5
+ 6015 1
+ 6014 8
= 6016 6017
all 6018
spec 23 1083 964
spec 6019 5939 6020
spec 6013 112 6021
subst 5968 5970 5933 6010 6022
refl 5963
law 6024
subst 5967 5962 5933 6023 6025
+ 5952 1
+ 5945 6011
= 6027 6028
* 17 5985
+ 6030 5
+ 6031 1
+ 6030 8
= 6032 6033
all 6034
spec 23 5927 964
spec 6035 5940 6036
spec 6029 112 6037
subst 5961 5963 5934 6026 6038
refl 5957
law 6040
subst 5960 5956 5934 6039 6041
+ 5953 1
+ 5 6027
= 6043 6044
spec 22 5941 3017
spec 6045 112 6046
subst 5955 5957 5935 6042 6047
= 5903 4820
= 5902 1
+ 5926 364
+ 51 6051
* 13 6052
+ 5 17
+ 5944 512
+ 51 6055
* 6054 6056
= 6057 1
+ 5927 1083
+ 1 6059
+ 6060 5939
+ 5945 5946
+ 5 6062
+ 6063 5950
= 6064 1
+ 6059 5939
+ 1 6066
+ 6062 5950
+ 5 6068
= 6069 8
+ 6062 1
+ 5945 5973
= 6071 6072
spec 6035 1083 6036
spec 6073 5939 6074
refl 6067
law 6076
subst 6070 6066 5941 6075 6077
+ 6063 1
+ 5 6071
= 6079 6080
spec 22 6059 3017
spec 6081 5939 6082
subst 6065 6067 5942 6078 6083
* 1 6052
* 5 6052
+ 6085 6086
* 5 6056
* 17 6056
+ 6088 6089
= 6090 1
+ 6060 6086
+ 6063 6089
= 6093 6079
= 6089 1
* 5 51
* 5 6051
+ 6096 6097
* 17 51
* 17 6055
+ 6099 6100
= 6101 1
+ 5 6097
+ 17 6100
= 6104 25
+ 5944 1
* 17 6106
+ 5947 70
= 6107 6108
* 112 8
+ 148 238
= 6110 6111
all 6112
spec 74 5 964
spec 6113 5926 6114
spec 6109 364 6115
refl 6103
law 6117
subst 6105 6097 5938 6116 6118
+ 1 6100
= 6101 6120
spec 53 5 964
refl 6098
law 6123
subst 6121 6096 5 6122 6124
subst 6102 6103 5939 6119 6125
* 17 216
+ 6099 70
= 6127 6128
spec 6113 51 6114
spec 6129 6051 6130
subst 6095 6098 5939 6126 6131
refl 6092
law 6133
subst 6094 6086 5939 6132 6134
+ 1 6089
= 6090 6136
= 6088 1
* 1 6051
+ 52 6139
* 5 6055
+ 6096 6141
= 6142 1
+ 1 6139
+ 5 6141
= 6145 8
* 5 6106
+ 5945 59
= 6147 6148
spec 74 1 964
spec 73 5926 6150
spec 6149 364 6151
refl 6144
law 6153
subst 6146 6139 6059 6152 6154
+ 1 6141
= 6142 6156
spec 53 1 964
refl 6140
law 6159
subst 6157 52 1 6158 6160
subst 6143 6144 6060 6155 6161
* 5 216
+ 6096 59
= 6163 6164
spec 73 51 6150
spec 6165 6051 6166
subst 6138 6140 6060 6162 6167
refl 6087
law 6169
subst 6137 6085 6060 6168 6170
subst 6091 6092 6061 6135 6171
* 6054 1
+ 59 70
= 6173 6174
spec 80 1 964
spec 79 5 6176
spec 6175 6052 6177
subst 6058 6087 6061 6172 6178
subst 6058 6061 5942 6084 6179
* 13 4018
* 6054 4053
= 6182 6173
= 4053 1
+ 6051 51
+ 6055 51
= 6186 1
+ 51 364
+ 5926 6188
+ 5944 216
+ 51 6106
= 6190 6191
+ 5985 8
+ 5985 1
+ 5 6194
= 6193 6195
all 6196
spec 34 5926 964
spec 6197 51 6198
spec 6192 364 6199
+ 364 51
+ 5926 6201
+ 512 51
+ 5944 6203
= 6204 6106
+ 1 512
= 1144 6206
spec 15 364 964
spec 6207 51 6208
refl 6202
law 6210
subst 6205 6201 6188 6209 6211
+ 6055 1
+ 5944 1144
= 6213 6214
+ 5985 5
+ 6216 1
= 6217 6193
all 6218
spec 23 5926 964
spec 6219 364 6220
spec 6215 51 6221
subst 6187 6202 6189 6212 6222
subst 6187 6189 6052 6200 6223
s 6051
= 1 6186
+ 6051 0
s 6227
+ 6055 0
s 6229
= 6230 193
add0 6051
law 6232
refl 6228
law 6234
subst 6231 6227 6051 6233 6235
addS 6051 0
law 6237
subst 6187 6228 6225 6236 6238
refl 6185
law 6240
subst 6226 6185 6225 6239 6241
= 4053 193
= 4052 1
+ 51 127
* 6245 364
* 6188 512
= 6247 1
+ 364 5926
spec 6207 5926 6208
+ 5558 5926
+ 1651 5944
+ 1 5944
= 6252 6253
spec 56 364 964
refl 6251
law 6256
subst 6254 5558 364 6255 6257
* 6188 1
* 364 1
+ 55 6260
= 6259 6261
+ 51 5
* 6263 1
+ 55 59
= 6264 6265
all 6266
spec 80 51 964
spec 6267 127 6268
spec 6262 364 6269
subst 6248 6251 6249 6258 6270
subst 6248 6249 6051 6250 6271
= 4052 1136
= 563 1
+ 127 51
= 3322 4824
spec 15 127 964
spec 6276 51 6277
= 1 6201
= 6201 1
+ 127 0
s 6281
+ 364 0
s 6283
= 6284 193
add0 127
law 6286
refl 6282
law 6288
subst 6285 6281 127 6287 6289
addS 127 0
law 6291
subst 6280 6282 561 6290 6292
refl 6275
law 6294
subst 6279 6275 561 6293 6295
subst 6274 6275 6245 6278 6296
refl 4017
law 6298
subst 6273 561 6245 6297 6299
subst 6244 6246 6051 6272 6300
refl 4018
law 6302
subst 6243 4017 6051 6301 6303
subst 6184 6225 6185 6242 6304
subst 6184 6185 6052 6224 6305
refl 6181
law 6307
subst 6183 4018 6052 6306 6308
= 5902 4058
spec 5401 1 5402
refl 5898
law 6312
subst 6310 8 13 6311 6313
subst 6050 6181 6053 6309 6314
subst 6050 6053 5942 6180 6315
refl 5899
law 6317
subst 6049 5898 5942 6316 6318
subst 5937 5943 5935 6048 6319
subst 5936 5899 5935 6320 6318
+ 5932 6060
+ 5948 127
+ 5947 6323
+ 17 6324
+ 6325 6063
= 6326 1
+ 1083 5931
+ 5927 6328
+ 1 6329
+ 5 6330
+ 5946 6324
+ 5945 6332
+ 5 6333
+ 17 6334
= 6335 1
+ 5 6329
+ 1 6337
+ 17 6333
+ 5 6339
= 6340 8
= 6339 1
+ 5 6328
+ 5927 6343
+ 17 6332
+ 5945 6345
= 6346 5966
+ 17 5973
+ 5946 25
= 6348 6349
+ 5 113
= 6001 6351
all 6352
spec 34 5 964
spec 6353 1083 6354
spec 6350 5931 6355
refl 6344
law 6357
subst 6347 6343 5933 6356 6358
+ 17 5966
+ 5945 25
= 6360 6361
spec 6353 5927 6354
spec 6362 6328 6363
subst 6342 6344 5934 6359 6364
refl 6338
law 6366
subst 6341 6337 5934 6365 6367
spec 6353 1 6354
spec 32 6329 6369
subst 6336 6338 5935 6368 6370
+ 5931 6060
+ 5 6372
+ 6324 6063
+ 17 6374
= 6375 25
= 6374 1
+ 1083 5930
+ 5927 6378
+ 1 6379
+ 5928 6380
+ 5946 6323
+ 5945 6382
+ 5 6383
+ 5947 6384
= 6385 1
+ 5928 6379
+ 1 6387
+ 5947 6383
+ 5 6389
= 6390 8
= 6389 1
+ 5928 6378
+ 5927 6393
+ 5947 6382
+ 5945 6395
= 6396 5966
+ 5947 5973
+ 5947 1
+ 5946 6399
= 6398 6400
+ 5986 1
+ 5 6402
= 5989 6403
all 6404
spec 34 5928 964
spec 6405 1083 6406
spec 6401 5930 6407
refl 6394
law 6409
subst 6397 6393 6328 6408 6410
+ 5947 5966
+ 5945 6399
= 6412 6413
spec 6405 5927 6406
spec 6414 6378 6415
subst 6392 6394 6329 6411 6416
refl 6388
law 6418
subst 6391 6387 6329 6417 6419
+ 5947 8
+ 5 6399
= 6421 6422
spec 6405 1 6406
spec 6423 6379 6424
subst 6386 6388 6330 6420 6425
+ 5930 6060
+ 5928 6427
+ 6323 6063
+ 5947 6429
= 6430 6399
= 6429 1
+ 1083 112
+ 5927 6433
+ 1 6434
+ 5929 6435
+ 5946 127
+ 5945 6437
+ 5 6438
+ 5948 6439
= 6440 1
+ 5929 6434
+ 1 6442
+ 5948 6438
+ 5 6444
= 6445 8
= 6444 1
+ 5929 6433
+ 5927 6448
+ 5948 6437
+ 5945 6450
= 6451 5966
+ 5948 5973
+ 5946 5982
= 6453 6454
* 112 519
+ 6456 8
+ 6456 1
+ 5 6458
= 6457 6459
all 6460
spec 34 5929 964
spec 6461 1083 6462
spec 6455 112 6463
refl 6449
law 6465
subst 6452 6448 6378 6464 6466
+ 5948 5966
+ 5945 5982
= 6468 6469
spec 6461 5927 6462
spec 6470 6433 6471
subst 6447 6449 6379 6467 6472
refl 6443
law 6474
subst 6446 6442 6379 6473 6475
+ 5948 8
+ 5 5982
= 6477 6478
spec 6461 1 6462
spec 6479 6434 6480
subst 6441 6443 6380 6476 6481
+ 112 6060
+ 5929 6483
+ 127 6063
+ 5948 6485
= 6486 5982
= 6485 1
+ 112 6059
+ 1 6489
+ 127 6062
+ 5 6491
= 6492 8
= 6491 1
+ 112 1083
+ 5927 6495
+ 127 5946
+ 5945 6497
= 6498 5966
= 128 4820
spec 15 112 964
spec 6500 1083 6501
refl 6496
law 6503
subst 6499 6495 6433 6502 6504
+ 127 5966
+ 5945 128
= 6506 6507
+ 364 8
+ 5 3322
= 6509 6510
all 6511
spec 34 112 964
spec 6512 5927 6513
spec 6508 1083 6514
subst 6494 6496 6434 6505 6515
refl 6490
law 6517
subst 6493 6489 6434 6516 6518
+ 127 8
+ 5 128
= 6520 6521
spec 6512 1 6513
spec 6522 6059 6523
subst 6488 6490 6435 6519 6524
refl 6484
law 6526
subst 6487 6483 6435 6525 6527
+ 6323 1
+ 5948 128
= 6529 6530
+ 6456 5
+ 6532 1
= 6533 6457
all 6534
spec 23 5929 964
spec 6535 112 6536
spec 6531 6060 6537
subst 6432 6484 6436 6528 6538
subst 6432 6436 6380 6482 6539
refl 6428
law 6541
subst 6431 6427 6380 6540 6542
+ 6324 1
+ 5947 6529
= 6544 6545
spec 5991 5930 5992
spec 6546 6060 6547
subst 6377 6428 6381 6543 6548
subst 6377 6381 6330 6426 6549
refl 6373
law 6551
subst 6376 6372 6330 6550 6552
+ 6325 1
+ 17 6544
= 6554 6555
spec 6003 5931 6004
spec 6556 6060 6557
subst 6327 6373 6331 6553 6558
subst 6327 6331 5935 6371 6559
+ 5932 4645
+ 6325 5916
= 6562 6554
= 5916 1
* 6052 1
* 6056 5
= 6566 1
* 6051 1
+ 55 6568
* 51 5
* 6055 5
+ 6570 6571
= 6572 1
+ 1 6568
+ 5 6571
= 6575 8
= 6571 1
* 5926 1
+ 6578 6260
* 5944 5
* 512 5
+ 6580 6581
= 6582 1
+ 5927 6260
+ 5945 6581
= 6585 5966
* 512 1
= 6587 1136
spec 66 364 964
spec 6588 1 6589
refl 6584
law 6591
subst 6586 6260 1083 6590 6592
+ 1 6581
= 6582 6594
= 6580 1
* 127 1083
* 364 5946
= 6598 1
* 1030 364
* 5929 1
* 5 6260
= 6601 6602
spec 86 1 964
spec 85 127 6604
spec 6603 364 6605
* 127 1
* 6607 364
* 364 5
* 6609 512
= 6610 1136
= 6260 1083
spec 66 127 964
spec 6612 1 6613
refl 6608
law 6615
subst 6611 6607 1030 6614 6616
= 1 6610
* 6609 1
* 364 59
= 6619 6620
* 6581 1
* 512 59
= 6622 6623
all 6624
spec 86 127 964
spec 6625 1 6626
spec 6621 364 6627
subst 6618 6608 6597 6628 6616
subst 6599 6608 6600 6617 6629
subst 6599 6600 5927 6606 6630
* 127 6260
* 364 6581
= 6633 6260
refl 6632
law 6635
subst 6634 6260 1083 6590 6636
* 5944 1
* 364 6587
= 6638 6639
spec 6625 364 6626
spec 6640 1 6641
subst 6596 6632 6597 6637 6642
subst 6596 6597 5927 6631 6643
refl 6579
law 6645
subst 6595 6578 5927 6644 6646
subst 6583 6584 6059 6593 6647
* 6055 1
+ 6638 6587
= 6649 6650
* 6216 1
* 5985 1
+ 6653 59
= 6652 6654
all 6655
spec 80 5926 964
spec 6656 364 6657
spec 6651 1 6658
subst 6577 6579 6059 6648 6659
refl 6574
law 6661
subst 6576 6568 6059 6660 6662
+ 1 6571
= 6572 6664
spec 56 1 964
refl 6569
law 6667
subst 6665 55 1 6666 6668
subst 6573 6574 6060 6663 6669
* 6056 1
+ 55 6649
= 6671 6672
spec 6267 6051 6268
spec 6673 1 6674
subst 6567 6569 6060 6670 6675
= 5916 64
subst 6677 4018 6052 6306 5919
subst 6564 6565 6060 6676 6678
refl 6561
law 6680
subst 6563 4645 6060 6679 6681
+ 1 5916
= 5924 6683
= 5912 1
= 5912 4820
= 5911 1
= 5911 70
refl 5905
law 6689
subst 6688 4018 6052 6306 6690
subst 6687 6086 5939 6132 6691
refl 5906
law 6693
subst 6686 5905 5939 6692 6694
subst 6685 5969 5932 6007 6695
+ 5906 4645
refl 6697
law 6698
subst 6684 5906 5932 6696 6699
subst 5925 6561 6322 6682 6700
subst 5925 6322 5935 6560 6701
subst 5925 5935 5899 6321 6702
subst 5914 4645 17 5923 6703
subst 5904 5906 512 5910 6704
mp 5900 5901 6705
intro 6706
mp 5897 964 6707
intro 6708
gen 6709
mp 5891 964 6710
intro 6711
dne 6712
mp 5888 964 6713
intro 6714
gen 6715
mp 465 5883 6716
intro 6717
dne 6718
mp 479 5877 6719
intro 6720
intro 6721
intro 6722
gen 6723
gen 6724
gen 6725
gen 6726
gen 6727
mp 489 5870 6728
intro 6729
* 127 112
+ 6731 17
* 666 6732
+ 112 6733
= 6734 1
* 5 112
* 1 6736
* 17 112
* 1 6738
* 112 112
* 17 6740
* 1 6741
+ 17 6738
+ 5 6743
+ 6742 6744
+ 6739 6745
+ 6737 6746
+ 64 6747
* 5 6732
+ 6749 112
* 6750 561
+ 6751 17
= 1 6752
= 6752 1
+ 6742 6743
+ 6739 6755
+ 6737 6756
+ 64 6757
+ 6758 5
* 5 17
* 17 127
* 5 6761
* 112 127
* 5 6763
* 127 127
* 112 6765
* 5 6766
+ 112 6763
+ 6767 6768
+ 6764 6769
+ 6762 6770
+ 6760 6771
+ 6772 17
= 6773 1
+ 6757 5
+ 64 6775
+ 6771 17
+ 6760 6777
+ 6760 1
= 6778 6779
= 6777 1
+ 6756 5
+ 6737 6782
+ 6770 17
+ 6762 6784
+ 6762 1
= 6785 6786
= 6784 1
+ 6755 5
+ 6739 6789
+ 6769 17
+ 6764 6791
+ 6764 1
= 6792 6793
= 6791 1
+ 6743 5
+ 6742 6796
+ 6768 17
+ 6767 6798
+ 6767 1
= 6799 6800
= 6798 1
+ 5 6738
+ 17 6803
+ 112 25
+ 17 113
= 6805 6806
all 6522
spec 34 17 964
spec 6808 5 6809
spec 6807 6738 6810
+ 6738 5
+ 17 6812
+ 6763 17
+ 112 6814
= 6815 113
+ 6763 1
+ 1 6763
= 6817 6818
spec 15 6738 964
spec 6819 5 6820
refl 6813
law 6822
subst 6816 6812 6803 6821 6823
+ 6768 1
+ 112 6817
= 6825 6826
+ 3425 1
= 6828 6520
all 6829
spec 23 17 964
spec 6830 6738 6831
spec 6827 5 6832
subst 6802 6813 6804 6824 6833
subst 6802 6804 6744 6811 6834
refl 6797
law 6836
subst 6801 6796 6744 6835 6837
+ 6769 1
+ 6767 6825
= 6839 6840
* 364 364
* 127 6842
* 17 6843
+ 6844 5
+ 6845 1
+ 6844 8
= 6846 6847
all 6848
spec 23 6742 964
spec 6849 6743 6850
spec 6841 5 6851
subst 6795 6797 6745 6838 6852
refl 6790
law 6854
subst 6794 6789 6745 6853 6855
+ 6770 1
+ 6764 6839
= 6857 6858
* 17 5926
+ 6860 5
+ 6861 1
+ 6860 8
= 6862 6863
all 6864
spec 23 6739 964
spec 6865 6755 6866
spec 6859 5 6867
subst 6788 6790 6746 6856 6868
refl 6783
law 6870
subst 6787 6782 6746 6869 6871
+ 6771 1
+ 6762 6857
= 6873 6874
* 112 364
* 17 6876
+ 6877 5
+ 6878 1
+ 6877 8
= 6879 6880
all 6881
spec 23 6737 964
spec 6882 6756 6883
spec 6875 5 6884
subst 6781 6783 6747 6872 6885
refl 6776
law 6887
subst 6780 6775 6747 6886 6888
+ 6772 1
+ 6760 6873
= 6890 6891
+ 6812 1
+ 6738 8
= 6893 6894
all 6895
spec 23 64 964
spec 6896 6757 6897
spec 6892 5 6898
subst 6774 6776 6748 6889 6899
= 6752 42
= 6751 1
+ 6739 17
+ 64 6903
+ 51 112
* 6904 6905
+ 6764 112
+ 6760 6907
* 6908 6245
= 6909 1
+ 64 6737
+ 6911 6756
+ 6760 6762
+ 6913 1
+ 6760 6786
= 6914 6915
spec 6896 6737 6897
spec 6916 6756 6917
* 64 6905
* 6903 6905
+ 6919 6920
* 6760 6245
* 6907 6245
+ 6922 6923
= 6924 1
+ 6911 6920
+ 6913 6923
= 6927 6914
= 6923 1
+ 6739 6742
+ 6930 6743
+ 6764 6767
+ 6932 1
+ 6764 6800
= 6933 6934
spec 6865 6742 6866
spec 6935 6743 6936
* 6739 6905
* 17 6905
+ 6938 6939
* 6764 6245
* 112 6245
+ 6941 6942
= 6943 1
+ 6930 6939
+ 6932 6942
= 6946 6933
= 6942 1
+ 6099 6738
* 112 51
+ 6950 6763
= 6951 6818
spec 53 17 964
refl 6949
law 6954
subst 6952 6099 17 6953 6955
* 112 216
+ 6950 238
= 6957 6958
* 127 8
* 127 5
+ 6961 6607
= 6960 6962
all 6963
spec 74 17 964
spec 6964 51 6965
spec 6959 112 6966
subst 6948 6949 6743 6956 6967
refl 6945
law 6969
subst 6947 6939 6743 6968 6970
+ 1 6942
= 6943 6972
= 6941 1
* 6739 51
* 6739 112
+ 6975 6976
* 6764 51
* 6764 127
+ 6978 6979
= 6980 1
+ 6739 6976
+ 6764 6979
= 6983 6793
= 6979 1
* 6738 112
* 1 6986
* 6763 127
* 5 6988
= 6989 59
* 6763 1
* 112 6607
= 6991 6992
* 6961 1
* 127 59
= 6994 6995
all 6996
spec 86 17 964
spec 6997 112 6998
spec 6993 112 6999
refl 6987
law 7001
subst 6990 6986 6741 7000 7002
* 6764 1
* 5 6991
= 7004 7005
spec 85 6738 6604
spec 7006 112 7007
subst 6985 6987 6742 7003 7008
refl 6982
law 7010
subst 6984 6976 6742 7009 7011
+ 1 6979
= 6980 7013
spec 53 6739 964
refl 6977
law 7016
subst 7014 6975 6739 7015 7017
subst 6981 6982 6930 7012 7018
* 6764 216
+ 6978 7004
= 7020 7021
* 6860 8
* 6860 5
* 6860 1
+ 7024 7025
= 7023 7026
all 7027
spec 74 6739 964
spec 7028 51 7029
spec 7022 112 7030
subst 6974 6977 6930 7019 7031
refl 6940
law 7033
subst 6973 6938 6930 7032 7034
subst 6944 6945 6931 6971 7035
* 6907 1
+ 7004 238
= 7037 7038
* 6861 1
+ 7025 59
= 7040 7041
all 7042
spec 80 6739 964
spec 7043 17 7044
spec 7039 6905 7045
subst 6929 6940 6931 7036 7046
subst 6929 6931 6756 6937 7047
refl 6926
law 7049
subst 6928 6920 6756 7048 7050
+ 1 6923
= 6924 7052
= 6922 1
* 64 51
* 64 112
+ 7055 7056
* 6760 51
* 6760 127
+ 7058 7059
= 7060 1
+ 64 7056
+ 6760 7059
= 7063 6779
* 6760 1
* 5 70
= 7065 7066
spec 85 5 6604
spec 7067 112 7068
refl 7062
law 7070
subst 7064 7056 6737 7069 7071
+ 1 7059
= 7060 7073
spec 53 64 964
refl 7057
law 7076
subst 7074 7055 64 7075 7077
subst 7061 7062 6911 7072 7078
* 6760 216
+ 7058 7065
= 7080 7081
* 6738 8
* 6738 5
* 6738 1
+ 7084 7085
= 7083 7086
all 7087
spec 74 64 964
spec 7088 51 7089
spec 7082 112 7090
subst 7054 7057 6911 7079 7091
refl 6921
law 7093
subst 7053 6919 6911 7092 7094
subst 6925 6926 6912 7051 7095
* 6908 1
+ 7065 7037
= 7097 7098
* 6812 1
+ 7085 59
= 7100 7101
all 7102
spec 80 64 964
spec 7103 6903 7104
spec 7099 6905 7105
subst 6910 6921 6912 7096 7106
subst 6910 6912 6758 6918 7107
* 6904 283
* 6908 561
= 7110 7097
= 561 1
+ 112 51
spec 6500 51 6501
= 1 6275
= 6275 1
+ 112 0
s 7117
= 6282 193
add0 112
law 7120
refl 7118
law 7122
subst 7119 7117 112 7121 7123
addS 112 0
law 7125
subst 7116 7118 283 7124 7126
refl 7113
law 7128
subst 7115 7113 283 7127 7129
subst 7112 7113 6905 7114 7130
refl 7109
law 7132
subst 7111 283 6905 7131 7133
* 1 561
= 6751 7135
= 6750 1
+ 64 6739
+ 7138 17
+ 6760 6764
+ 7140 1
+ 6760 6793
= 7141 7142
spec 6896 6739 6897
spec 7143 17 7144
= 6750 3128
= 6749 1
* 1 6803
* 5 25
+ 6760 59
= 7149 7150
spec 73 5 6150
spec 7151 6738 7152
= 6749 59
= 6732 1
= 6732 42
= 6607 1030
spec 66 112 964
spec 7157 17 7158
refl 445
law 7160
subst 7156 348 6738 7159 7161
subst 7155 6812 6803 6821 7162
refl 448
law 7164
subst 7154 445 6803 7163 7165
subst 7147 7148 7138 7153 7166
refl 449
law 7168
subst 7146 448 7138 7167 7169
subst 7137 7139 6904 7145 7170
refl 450
law 7172
subst 7136 449 6904 7171 7173
subst 6902 7109 6906 7134 7174
subst 6902 6906 6758 7108 7175
refl 451
law 7177
subst 6901 450 6758 7176 7178
subst 6754 6759 6748 6900 7179
subst 6753 451 6748 7180 7178
+ 6742 6803
+ 6739 7182
+ 6737 7183
+ 64 7184
+ 17 7185
+ 17 6763
+ 6767 7187
+ 6764 7188
+ 6762 7189
+ 6760 7190
+ 112 7191
= 7192 1
+ 17 7184
+ 64 7194
+ 112 7190
+ 6760 7196
= 7197 6779
= 7196 1
+ 17 7183
+ 6737 7200
+ 112 7189
+ 6762 7202
= 7203 6786
= 7202 1
+ 17 7182
+ 6739 7206
+ 112 7188
+ 6764 7208
= 7209 6793
= 7208 1
+ 6742 6804
+ 112 7187
+ 6767 7213
= 7214 6800
refl 7212
law 7216
subst 7215 6804 6744 6811 7217
+ 112 6800
+ 6767 113
= 7219 7220
spec 6808 6742 6809
spec 7221 6803 7222
subst 7211 7212 6745 7218 7223
refl 7207
law 7225
subst 7210 7206 6745 7224 7226
+ 112 6793
+ 6764 113
= 7228 7229
spec 6808 6739 6809
spec 7230 7182 7231
subst 7205 7207 6746 7227 7232
refl 7201
law 7234
subst 7204 7200 6746 7233 7235
+ 112 6786
+ 6762 113
= 7237 7238
spec 6808 6737 6809
spec 7239 7183 7240
subst 7199 7201 6747 7236 7241
refl 7195
law 7243
subst 7198 7194 6747 7242 7244
+ 112 6779
+ 6760 113
= 7246 7247
spec 6808 64 6809
spec 7248 7184 7249
subst 7193 7195 6748 7245 7250
= 6734 113
= 6733 1
+ 1 942
+ 51 7254
* 7255 6803
* 5 127
+ 5 7257
+ 51 7258
* 7259 7187
= 7260 1
+ 6737 6930
+ 64 7262
+ 6803 7263
+ 6762 6932
+ 6760 7265
+ 7187 7266
= 7267 1
+ 6742 6738
+ 6739 7269
+ 6737 7270
+ 64 7271
+ 5 7272
+ 6767 6763
+ 6764 7274
+ 6762 7275
+ 6760 7276
+ 17 7277
= 7278 1
+ 5 7271
+ 64 7280
+ 17 7276
+ 6760 7282
= 7283 6779
= 7282 1
+ 5 7270
+ 6737 7286
+ 17 7275
+ 6762 7288
= 7289 6786
= 7288 1
+ 5 7269
+ 6739 7292
+ 17 7274
+ 6764 7294
= 7295 6793
+ 17 6800
+ 6767 25
= 7297 7298
spec 6353 6742 6354
spec 7299 6738 7300
refl 7293
law 7302
subst 7296 7292 7182 7301 7303
+ 17 6793
+ 6764 25
= 7305 7306
spec 6353 6739 6354
spec 7307 7269 7308
subst 7291 7293 7183 7304 7309
refl 7287
law 7311
subst 7290 7286 7183 7310 7312
+ 17 6786
+ 6762 25
= 7314 7315
spec 6353 6737 6354
spec 7316 7270 7317
subst 7285 7287 7184 7313 7318
refl 7281
law 7320
subst 7284 7280 7184 7319 7321
+ 17 6779
+ 6760 25
= 7323 7324
spec 6353 64 6354
spec 7325 7271 7326
subst 7279 7281 7185 7322 7327
+ 6738 7263
+ 5 7329
+ 6763 7266
+ 17 7331
= 7332 25
= 7331 1
+ 6738 7262
+ 64 7335
+ 6763 7265
+ 6760 7337
= 7338 6779
= 7337 1
+ 6738 6930
+ 6737 7341
+ 6763 6932
+ 6762 7343
= 7344 6786
= 7343 1
+ 6738 6742
+ 6739 7347
+ 6763 6767
+ 6764 7349
= 7350 6793
spec 6819 6742 6820
refl 7348
law 7353
subst 7351 7347 7269 7352 7354
+ 6763 6793
+ 6764 6817
= 7356 7357
+ 5926 8
+ 5926 1
+ 5 7360
= 7359 7361
all 7362
spec 34 6738 964
spec 7363 6739 7364
spec 7358 6742 7365
subst 7346 7348 7270 7355 7366
refl 7342
law 7368
subst 7345 7341 7270 7367 7369
+ 6763 6786
+ 6762 6817
= 7371 7372
spec 7363 6737 7364
spec 7373 6930 7374
subst 7340 7342 7271 7370 7375
refl 7336
law 7377
subst 7339 7335 7271 7376 7378
+ 6763 6779
+ 6760 6817
= 7380 7381
spec 7363 64 7364
spec 7382 7262 7383
subst 7334 7336 7272 7379 7384
refl 7330
law 7386
subst 7333 7329 7272 7385 7387
+ 7187 1
+ 17 6817
= 7389 7390
spec 6003 6738 6004
spec 7391 7263 7392
subst 7268 7330 7273 7388 7393
subst 7268 7273 7185 7328 7394
* 51 6803
* 7254 6803
+ 7396 7397
* 51 7187
* 7258 7187
+ 7399 7400
= 7401 1
+ 6803 7397
+ 7187 7400
= 7404 7389
= 7400 1
+ 6737 6742
+ 7138 7407
+ 6762 6767
+ 7140 7409
= 7410 1
+ 6739 7407
+ 64 7412
+ 6764 7409
+ 6760 7414
= 7415 6779
+ 6764 6786
+ 6762 6793
= 7417 7418
+ 6860 1
+ 5 7420
= 6863 7421
all 7422
spec 34 6739 964
spec 7423 6737 7424
spec 7419 6742 7425
refl 7413
law 7427
subst 7416 7412 7262 7426 7428
spec 7143 7407 7144
subst 7411 7413 7263 7429 7430
* 942 6803
+ 7148 7432
* 5 7187
* 7257 7187
+ 7434 7435
= 7436 1
+ 7138 7432
+ 7140 7435
= 7439 7141
= 7435 1
* 942 5
* 942 6738
+ 7442 7443
* 7257 17
* 7257 6763
+ 7445 7446
= 7447 1
+ 6737 7443
+ 6762 7446
= 7450 6786
= 7446 1
* 112 6738
* 1 7453
* 127 6763
* 5 7455
= 7456 59
= 7455 1
* 348 112
* 6731 127
= 7460 1030
refl 7459
law 7462
subst 7461 348 6738 7159 7463
= 1 7460
* 6731 1
* 127 238
= 7466 7467
all 6621
spec 86 112 964
spec 7469 17 7470
spec 7468 112 7471
subst 7465 7459 7453 7472 7463
subst 7458 7459 6986 7464 7473
subst 7458 6986 6741 7000 7474
refl 7454
law 7476
subst 7457 7453 6741 7475 7477
* 7257 1
* 5 6607
= 7479 7480
spec 85 112 6604
spec 7481 6738 7482
subst 7452 7454 6742 7478 7483
refl 7449
law 7485
subst 7451 7443 6742 7484 7486
+ 1 7446
= 7447 7488
= 7445 1
* 1 148
* 5 146
= 7492 59
spec 7157 5 7158
refl 7491
law 7495
subst 7493 148 6736 7494 7496
spec 7481 5 7482
subst 7490 7491 6737 7497 7498
refl 7444
law 7500
subst 7489 7442 6737 7499 7501
subst 7448 7449 7407 7487 7502
* 7257 25
+ 7445 7479
= 7504 7505
* 17 364
* 7507 8
* 7507 5
* 7507 1
+ 7509 7510
= 7508 7511
all 7512
spec 74 942 964
spec 7513 5 7514
spec 7506 6738 7515
subst 7441 7444 7407 7503 7516
refl 7438
law 7518
subst 7440 7432 7407 7517 7519
+ 1 7435
= 7436 7521
refl 7433
law 7523
subst 7522 7148 7138 7153 7524
subst 7437 7438 7408 7520 7525
* 7258 1
+ 59 7479
= 7527 7528
spec 79 942 6176
spec 7529 6803 7530
subst 7406 7433 7408 7526 7531
subst 7406 7408 7263 7431 7532
refl 7403
law 7534
subst 7405 7397 7263 7533 7535
+ 1 7400
= 7401 7537
= 7399 1
* 51 6738
+ 6570 7540
* 51 6763
+ 5614 7542
= 7543 1
+ 5 7540
+ 17 7542
= 7546 25
spec 56 6738 964
refl 7545
law 7549
subst 7547 7540 6738 7548 7550
+ 1 7542
= 7543 7552
spec 56 5 964
refl 7541
law 7555
subst 7553 6570 5 7554 7556
subst 7544 7545 6803 7551 7557
* 51 25
+ 5614 55
= 7559 7560
* 51 8
+ 6570 55
= 7562 7563
all 7564
spec 74 51 964
spec 7565 5 7566
spec 7561 6738 7567
subst 7539 7541 6803 7558 7568
refl 7398
law 7570
subst 7538 7396 6803 7569 7571
subst 7402 7403 7264 7536 7572
* 7259 1
+ 55 7527
= 7574 7575
spec 6267 7254 6268
spec 7576 6803 7577
subst 7261 7398 7264 7573 7578
subst 7261 7264 7185 7395 7579
* 7255 445
* 7259 6732
= 7582 7574
refl 7581
law 7584
subst 7583 445 6803 7163 7585
* 1 6732
= 6733 7587
= 666 1
+ 7254 51
+ 7258 51
= 7591 1
+ 51 942
+ 1 7593
+ 5 216
+ 51 8
= 7595 7596
spec 34 1 964
spec 33 51 7598
spec 7597 942 7599
+ 942 51
+ 1 7601
+ 7257 51
+ 5 7603
= 7604 8
+ 7257 1
+ 1 7257
= 7606 7607
spec 15 942 964
spec 7608 51 7609
refl 7602
law 7611
subst 7605 7601 7593 7610 7612
+ 7258 1
+ 5 7606
= 7614 7615
spec 22 942 3017
spec 7616 51 7617
subst 7592 7602 7594 7613 7618
subst 7592 7594 7255 7600 7619
s 7254
= 1 7591
+ 7254 0
s 7623
+ 7258 0
s 7625
= 7626 193
add0 7254
law 7628
refl 7624
law 7630
subst 7627 7623 7254 7629 7631
addS 7254 0
law 7633
subst 7592 7624 7621 7632 7634
refl 7590
law 7636
subst 7622 7590 7621 7635 7637
= 666 193
= 568 1
* 6905 1
* 6245 5
= 7642 1
+ 55 238
+ 6570 6961
= 7645 1
+ 1 238
+ 5 6961
= 7648 8
spec 7157 1 7158
refl 7647
law 7651
subst 7649 238 942 7650 7652
+ 1 6961
= 7645 7654
refl 7644
law 7656
subst 7655 55 1 6666 7657
subst 7646 7647 7254 7653 7658
* 6245 1
+ 55 6607
= 7660 7661
spec 6267 112 6268
spec 7662 1 7663
subst 7643 7644 7254 7659 7664
= 568 64
refl 288
law 7667
subst 7666 283 6905 7131 7668
subst 7640 7641 7254 7665 7669
refl 444
law 7671
subst 7639 288 7254 7670 7672
subst 7589 7621 7590 7638 7673
subst 7589 7590 7255 7620 7674
refl 446
law 7676
subst 7588 444 7255 7675 7677
subst 7253 7581 7256 7586 7678
subst 7253 7256 7185 7580 7679
refl 447
law 7681
subst 7252 446 7185 7680 7682
subst 6735 7186 6748 7251 7683
subst 6735 6748 451 7181 7684
gen 7685
gen 7686
gen 7687
gen 7688
mp 456 6730 7689
intro 7690
imp 423 5432
all 7692
imp 7693 89
all 7694
imp 7695 89
imp 204 7696
all 7697
spec 7697 1 964
spec 92 1 964
mp 92 7699 7700
intro 7701
imp 287 5432
all 7703
imp 7704 89
all 7705
imp 7706 89
imp 379 7707
imp 7697 7708
all 7709
= 7 0
imp 7711 89
all 7712
imp 7713 89
imp 7714 434
all 7715
imp 7716 89
all 7717
imp 7718 89
imp 97 7719
ind 7697
* 6 112
s 7722
* 7723 1
* 303 0
s 7725
= 7724 7726
imp 7727 89
all 7728
imp 7729 89
imp 7714 7730
all 7731
spec 7717 0 964
spec 181 1 964
imp 97 186
imp 3897 7735
= 665 17
imp 7737 89
all 7738
imp 7739 89
imp 108 3937
imp 7740 7741
all 7742
spec 125 193 964
spec 7743 0 7744
spec 7736 1 7745
mp 7714 7746 964
spec 97 1 964
mp 97 7747 7748
mp 180 7734 7749
intro 7750
dne 7751
intro 7752
gen 7753
mp 7732 7733 7754
intro 7755
intro 7756
mp 7720 7721 7757
spec 4604 5 4605
mp 102 7759 4607
mp 379 7760 964
mp 204 964 7761
= 7 561
imp 7763 89
all 7764
imp 7765 89
* 4053 17
s 7767
= 5442 7768
imp 7769 89
all 7770
imp 7771 89
imp 7766 7772
all 7773
imp 7774 89
all 7775
imp 7776 89
* 384 5
= 7778 5657
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
= 169 112
imp 7785 89
all 7786
imp 7787 89
= 113 112
imp 7789 89
all 7790
imp 7791 89
* 514 5
= 7793 5668
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 5423 7800
imp 5595 7801
imp 4051 7802
imp 4044 7803
imp 3520 4101
imp 229 7805
all 7806
* 685 5
s 5700
= 7808 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 379 7816
imp 4186 7817
imp 7807 7818
imp 4097 7819
all 7820
= 216 519
imp 7822 89
all 7823
imp 7824 89
= 59 690
imp 7826 89
all 7827
imp 7828 89
imp 363 7829
imp 229 7830
all 7831
* 3289 5
* 4278 1
s 7834
= 7833 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 379 7842
imp 375 7843
imp 7832 7844
imp 7825 7845
all 7846
all 7847
spec 400 112 964
spec 7848 17 7849
spec 7821 17 7850
spec 7804 5 7851
mp 359 7852 964
mp 371 7853 964
spec 92 17 964
mp 7792 7854 7855
mp 7788 7856 964
= 7 563
imp 7858 89
all 7859
imp 7860 89
* 800 17
s 7862
= 5838 7863
imp 7864 89
all 7865
imp 7866 89
imp 7861 7867
all 7868
imp 7869 89
all 7870
imp 7871 89
= 7 768
imp 7873 89
all 7874
imp 7875 89
* 4379 1
* 1016 17
s 7878
= 7877 7879
imp 7880 89
all 7881
imp 7882 89
imp 7876 7883
all 7884
imp 7885 89
all 7886
imp 7887 89
* 127 7863
+ 7889 17
* 800 7890
s 7891
= 5838 7892
imp 7893 89
all 7894
imp 7895 89
imp 7861 7896
all 7897
* 17 5657
+ 7899 1
spec 7886 7900 964
* 3289 1
= 7902 5
imp 7903 89
all 7904
imp 7905 89
s 5916
* 5491 7907
* 112 7907
+ 7909 5
* 4053 7910
s 7911
= 1 7892
* 800 1
s 7914
* 127 7915
+ 7916 1
* 800 7917
s 7918
* 5808 7915
= 7919 7920
* 1016 1
s 7922
* 5 7923
+ 7924 1
* 1016 7925
s 7926
* 1016 5
s 7928
* 7929 7923
= 7927 7930
all 7931
spec 411 4053 964
spec 7932 112 7933
spec 7921 5 7934
refl 7912
law 7936
subst 7913 7912 7908 7935 7937
imp 2827 89
* 5808 7863
= 5838 7940
imp 7941 89
all 7942
imp 7943 89
* 1016 364
s 7945
= 7902 7946
imp 7947 89
all 7948
imp 7949 89
* 7946 5
= 7902 7951
imp 7952 89
all 7953
imp 7954 89
imp 7950 7955
= 5760 17
imp 7957 89
all 7958
imp 7959 89
= 5760 69
imp 7961 89
all 7962
imp 7963 89
imp 7960 7964
all 7965
* 193 512
s 7967
spec 249 7968 964
spec 7966 5491 7969
spec 7956 7907 7970
= 7 364
imp 7972 89
all 7973
imp 7974 89
= 7877 7946
imp 7976 89
all 7977
imp 7978 89
imp 5835 7979
spec 7980 1 964
spec 209 127 5375
spec 252 1 964
spec 251 127 7983
mp 7861 7984 964
mp 3330 7982 7985
mp 7939 7986 964
mp 7975 7981 7987
mp 5842 7971 7988
mp 7944 964 7989
intro 7990
* 1016 112
s 7992
* 7946 7993
= 7877 7994
imp 7995 89
all 7996
imp 7997 89
subst 4840 1 127 964 4963
* 768 690
s 8000
* 8001 1
= 8002 5
imp 8003 89
all 8004
imp 8005 89
* 7907 5491
= 1 7940
* 5808 1
* 1 5808
= 8009 8010
spec 66 5491 964
spec 8011 7907 8012
refl 7908
law 8014
subst 8008 7908 8007 8013 8015
* 563 519
s 8017
* 8018 1
= 8019 7863
imp 8020 89
all 8021
imp 8022 89
= 8002 7993
imp 8024 89
all 8025
imp 8026 89
* 7993 5
= 8002 8028
imp 8029 89
all 8030
imp 8031 89
imp 8027 8032
* 984 734
s 8034
* 8035 1
= 8036 17
imp 8037 89
all 8038
imp 8039 89
= 8036 69
imp 8041 89
all 8042
imp 8043 89
imp 8040 8044
all 8045
* 561 512
s 8047
spec 249 8048 964
spec 8046 7907 8049
spec 8033 5491 8050
* 8048 17
= 8052 7907
spec 8021 17 964
mp 8053 8054 964
intro 8055
mp 8023 8051 8056
subst 8006 8007 7908 8016 8057
subst 7998 127 1 7999 8058
mp 7944 964 8059
intro 8060
mp 7939 7991 8061
intro 8062
dne 8063
subst 7906 7908 7912 7938 8064
intro 8065
gen 8066
mp 7898 7901 8067
intro 8068
mp 7888 964 8069
intro 8070
gen 8071
mp 7781 964 8072
intro 8073
dne 8074
mp 7872 964 8075
intro 8076
gen 8077
mp 7784 7857 8078
intro 8079
dne 8080
mp 7777 964 8081
intro 8082
gen 8083
mp 7695 7762 8084
intro 8085
dne 8086
intro 8087
intro 8088
gen 8089
mp 7710 7758 8090
mp 7698 7702 8091
intro 8092
intro 8093
gen 8094
gen 8095
mp 443 7691 8096
intro 8097
s 148
* 17 8099
+ 8100 5
* 112 8101
s 8102
= 8103 1
* 17 17
* 5 8105
* 1 8106
* 1 17
+ 8108 6760
+ 8107 8109
+ 51 8110
s 348
* 8112 8099
= 1 8113
= 8113 1
+ 51 6760
+ 51 8108
* 8116 8117
+ 51 6738
+ 51 6736
* 8119 8120
= 8121 1
+ 8107 6760
+ 8117 8123
* 5 6741
+ 8125 6738
+ 8120 8126
= 8127 1
+ 8108 8123
+ 51 8129
+ 6736 8126
+ 51 8131
= 8132 216
+ 8125 1
+ 6736 8134
+ 6736 1
+ 8125 8136
= 8135 8137
+ 6761 8
+ 6761 1
+ 5 8140
= 8139 8141
all 8142
spec 34 8108 964
spec 8143 8107 8144
spec 8138 6760 8145
refl 8130
law 8147
subst 8133 8129 8110 8146 8148
+ 8120 1
+ 51 8136
= 8150 8151
+ 6263 1
= 8153 7596
all 8154
spec 23 51 964
spec 8155 8108 8156
spec 8152 8123 8157
subst 8128 8130 8111 8149 8158
* 51 8117
* 6760 8117
+ 8160 8161
* 51 8120
* 6738 8120
+ 8163 8164
= 8165 1
+ 8117 8161
+ 8120 8164
= 8168 8150
= 8164 1
+ 6760 8107
+ 6738 1
+ 1 6738
= 8172 8173
spec 15 6760 964
spec 8174 8107 8175
* 6760 8108
+ 7058 8177
* 6738 51
* 6738 6736
+ 8179 8180
= 8181 1
+ 6760 8177
+ 6738 8180
= 8184 8172
= 8180 1
* 1 8105
* 5 8187
* 5 6740
* 17 8189
= 8190 1
* 64 8105
spec 7067 8105 7068
* 59 8105
* 69 6740
* 1 6740
= 8195 8196
= 70 8108
spec 66 5 964
spec 8198 1 8199
refl 8194
law 8201
subst 8197 59 64 8200 8202
= 1 8195
spec 3042 1 3043
spec 84 8105 8205
subst 8204 8194 8188 8206 8202
subst 8191 8194 8192 8203 8207
subst 8191 8192 8107 8193 8208
* 17 8108
* 5 8210
* 112 6736
* 17 8212
= 8213 70
= 8212 1
* 8108 17
* 6736 1
* 5 238
= 8217 8218
spec 85 17 6604
spec 8219 17 8220
* 70 17
* 148 112
= 8223 942
= 238 942
spec 66 17 964
spec 8225 1 8226
refl 8222
law 8228
subst 8224 70 8108 8227 8229
= 1 8223
spec 6997 1 6998
spec 3041 17 8232
subst 8231 8222 8210 8233 8229
subst 8215 8222 8216 8230 8234
subst 8215 8216 8187 8221 8235
refl 8211
law 8237
subst 8214 8210 8187 8236 8238
* 17 238
= 7085 8240
spec 3042 17 3043
spec 8241 8108 8242
subst 8186 8211 8188 8239 8243
subst 8186 8188 8107 8209 8244
refl 8183
law 8246
subst 8185 8177 8107 8245 8247
+ 1 8180
= 8181 8249
spec 53 6760 964
refl 8178
law 8252
subst 8250 7058 6760 8251 8253
subst 8182 8183 8171 8248 8254
* 6738 216
+ 8179 7085
= 8256 8257
* 6763 8
* 6763 5
+ 8260 6991
= 8259 8261
all 8262
spec 74 6760 964
spec 8263 51 8264
spec 8258 8108 8265
subst 8170 8178 8171 8255 8266
subst 8170 8171 8123 8176 8267
refl 8167
law 8269
subst 8169 8161 8123 8268 8270
+ 1 8164
= 8165 8272
= 8163 1
* 51 51
* 51 8108
+ 8275 8276
* 51 6736
+ 8275 8278
= 8279 1
+ 51 8276
+ 51 8278
= 8282 216
spec 56 8108 964
refl 8281
law 8285
subst 8283 8276 8108 8284 8286
+ 1 8278
= 8279 8288
spec 56 51 964
refl 8277
law 8291
subst 8289 8275 51 8290 8292
subst 8280 8281 8117 8287 8293
* 51 216
+ 8275 55
= 8295 8296
spec 7565 51 7566
spec 8297 8108 8298
subst 8274 8277 8117 8294 8299
refl 8162
law 8301
subst 8273 8160 8117 8300 8302
subst 8166 8167 8124 8271 8303
* 8119 1
+ 55 7085
= 8305 8306
spec 6267 6760 6268
spec 8307 8117 8308
subst 8122 8162 8124 8304 8309
subst 8122 8124 8111 8159 8310
* 8116 402
* 8119 8099
= 8313 8305
= 8099 1
+ 8108 51
+ 1 6736
= 8136 8317
spec 15 8108 964
spec 8318 51 8319
s 8108
+ 6736 51
= 1 8322
= 8322 1
+ 8108 0
s 8325
+ 6736 0
s 8327
= 8328 193
add0 8108
law 8330
refl 8326
law 8332
subst 8329 8325 8108 8331 8333
addS 8108 0
law 8335
subst 8324 8326 8321 8334 8336
refl 8316
law 8338
subst 8323 8316 8321 8337 8339
= 8099 193
refl 402
law 8342
subst 8341 70 8108 8227 8343
subst 8315 8321 8316 8340 8344
subst 8315 8316 8117 8320 8345
refl 8312
law 8347
subst 8314 402 8117 8346 8348
* 1 8099
= 8113 8350
= 8112 1
+ 6760 51
spec 8174 51 8175
s 6760
+ 6738 51
= 1 8356
= 8356 1
+ 6760 0
s 8359
+ 6738 0
s 8361
= 8362 193
add0 6760
law 8364
refl 8360
law 8366
subst 8363 8359 6760 8365 8367
addS 6760 0
law 8369
subst 8358 8360 8355 8368 8370
refl 8353
law 8372
subst 8357 8353 8355 8371 8373
= 8112 193
spec 8225 5 8226
refl 407
law 8377
subst 8375 69 6760 8376 8378
subst 8352 8355 8353 8374 8379
subst 8352 8353 8116 8354 8380
refl 408
law 8382
subst 8351 407 8116 8381 8383
subst 8115 8312 8118 8349 8384
subst 8115 8118 8111 8311 8385
subst 8114 408 8111 8386 8383
+ 8110 51
+ 6736 6738
+ 8125 8389
+ 8390 51
= 8391 1
+ 51 8109
+ 8107 8393
+ 8125 216
+ 51 8134
= 8395 8396
* 17 6766
+ 8398 8
+ 8398 1
+ 5 8400
= 8399 8401
all 8402
spec 34 8107 964
spec 8403 51 8404
spec 8397 8109 8405
+ 8109 51
+ 8107 8407
+ 8389 51
+ 8125 8409
= 8410 8134
= 8409 1
+ 8108 8116
+ 6736 216
= 8414 8151
spec 8143 51 8144
spec 8415 6760 8416
+ 8108 8353
+ 6736 8356
= 8419 8136
refl 8418
law 8421
subst 8420 8353 8116 8354 8422
+ 8389 1
+ 6736 8172
= 8424 8425
+ 6761 5
+ 8427 1
= 8428 8139
all 8429
spec 23 8108 964
spec 8430 6760 8431
spec 8426 51 8432
subst 8412 8418 8413 8423 8433
subst 8412 8413 8393 8417 8434
refl 8408
law 8436
subst 8411 8407 8393 8435 8437
+ 8390 1
+ 8125 8424
= 8439 8440
+ 8398 5
+ 8442 1
= 8443 8399
all 8444
spec 23 8107 964
spec 8445 8109 8446
spec 8441 51 8447
subst 8392 8408 8394 8438 8448
subst 8392 8394 8111 8406 8449
s 8110
= 1 8391
+ 8110 0
s 8453
+ 8390 0
s 8455
= 8456 193
add0 8110
law 8458
refl 8454
law 8460
subst 8457 8453 8110 8459 8461
addS 8110 0
law 8463
subst 8392 8454 8451 8462 8464
refl 8388
law 8466
subst 8452 8388 8451 8465 8467
= 8103 193
= 8102 1
* 1 6760
+ 8471 5
+ 1 8472
* 17 8473
* 5 6738
+ 8475 17
+ 5 8476
* 112 8477
= 8478 1
* 17 8472
+ 70 8480
* 112 8476
+ 148 8482
= 8483 1
+ 8108 8480
+ 6736 8482
= 8486 8136
= 8482 1
* 17 8471
+ 8489 69
* 112 8475
+ 8491 348
= 8492 1
+ 8107 69
+ 8125 348
= 8495 8134
refl 8494
law 8497
subst 8496 69 6760 8376 8498
+ 1 348
= 8492 8500
= 8491 1
* 17 6760
* 1 8503
* 5 7453
= 8505 59
= 7453 1
* 6760 17
spec 8241 17 8242
* 69 17
= 7459 942
refl 8510
law 8512
subst 8511 69 6760 8376 8513
= 1 7459
* 348 1
* 112 70
= 8516 8517
spec 6997 5 6998
spec 8518 17 8519
subst 8515 8510 8503 8520 8513
subst 8507 8510 8508 8514 8521
subst 8507 8508 8106 8509 8522
refl 8504
law 8524
subst 8506 8503 8106 8523 8525
* 8108 6760
spec 8219 6760 8220
* 70 6760
* 148 6738
= 8530 6739
refl 8529
law 8532
subst 8531 70 8108 8227 8533
= 1 8530
spec 3041 6760 8232
subst 8535 8529 8489 8536 8533
subst 8502 8529 8527 8534 8537
subst 8502 8527 8504 8528 8538
subst 8502 8504 8107 8526 8539
refl 8490
law 8541
subst 8501 8489 8107 8540 8542
subst 8493 8494 8123 8499 8543
+ 8475 1
* 112 8545
+ 8491 238
= 8546 8547
spec 6964 8471 6965
spec 8548 5 8549
subst 8488 8490 8123 8544 8550
refl 8485
law 8552
subst 8487 8480 8123 8551 8553
+ 1 8482
= 8483 8555
refl 8481
law 8557
subst 8556 70 8108 8227 8558
subst 8484 8485 8129 8554 8559
spec 6964 1 6965
spec 6112 8472 8561
subst 8479 8481 8129 8560 8562
subst 8479 8129 8110 8146 8563
= 8102 238
= 8101 1
+ 8472 1
+ 8476 5
= 8568 1
+ 8471 13
+ 8475 8
+ 5 8545
= 8571 8572
* 17 6763
+ 8574 8
+ 8574 1
+ 5 8576
= 8575 8577
all 8578
spec 34 8471 964
spec 8579 1 8580
spec 8573 5 8581
+ 8471 8
+ 8475 18
= 8584 8545
refl 8583
law 8586
subst 8585 8 13 6311 8587
+ 8476 1
+ 8475 25
= 8589 8590
+ 8574 5
+ 8592 1
= 8593 8575
all 8594
spec 23 8471 964
spec 8595 5 8596
spec 8591 1 8597
subst 8569 8583 8570 8588 8598
subst 8569 8570 8473 8582 8599
= 8101 13
= 8100 1
* 5 8117
* 17 8120
= 8604 1
+ 5 8471
spec 5401 8471 5402
* 5 8108
+ 6096 8608
* 17 6736
+ 6099 8610
= 8611 1
+ 5 8608
+ 17 8610
= 8614 25
= 8610 1
* 64 17
spec 7067 17 7068
* 59 17
* 69 112
= 8620 942
refl 8619
law 8622
subst 8621 59 64 8200 8623
= 1 8620
spec 84 17 8205
subst 8625 8619 8608 8626 8623
subst 8616 8619 8617 8624 8627
subst 8616 8617 8471 8618 8628
refl 8613
law 8630
subst 8615 8608 8471 8629 8631
+ 1 8610
= 8611 8633
refl 8609
law 8635
subst 8634 6096 5 6122 8636
subst 8612 8613 8606 8632 8637
spec 6129 8108 6130
subst 8605 8609 8606 8638 8639
subst 8605 8606 8472 8607 8640
= 8100 70
refl 403
law 8643
subst 8642 402 8117 8346 8644
subst 8602 8603 8472 8641 8645
refl 404
law 8647
subst 8601 403 8472 8646 8648
subst 8566 8567 8473 8600 8649
refl 405
law 8651
subst 8565 404 8473 8650 8652
subst 8470 8474 8110 8564 8653
refl 406
law 8655
subst 8469 405 8110 8654 8656
subst 8104 8451 8388 8468 8657
subst 8104 8388 8111 8450 8658
subst 8104 8111 408 8387 8659
gen 8660
gen 8661
gen 8662
mp 412 8098 8663
intro 8664
* 3710 5
* 8048 1
s 8667
= 8666 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
= 58 364
imp 8676 89
all 8677
spec 4050 193 964
spec 220 1 964
mp 220 8679 8680
= 113 127
imp 8682 89
all 8683
imp 8684 89
imp 635 186
imp 3859 8686
spec 7743 17 7744
spec 8687 112 8688
+ 193 5
= 8690 17
spec 421 5 964
+ 6 17
= 8693 1
+ 51 13
+ 168 5
= 1 8696
= 8696 1
+ 51 17
+ 8699 5
= 8700 1
+ 51 18
= 8702 216
refl 7596
law 8704
subst 8703 8 13 6311 8705
+ 8699 1
+ 51 25
= 8707 8708
spec 8155 5 8156
spec 8709 1 8710
subst 8701 7596 8695 8706 8711
= 8696 13
= 168 1
+ 5 51
spec 5401 51 5402
+ 17 51
= 1 8717
= 8717 1
+ 5 0
s 8720
+ 17 0
s 8722
= 8723 193
add0 5
law 8725
refl 8721
law 8727
subst 8724 8720 5 8726 8728
addS 5 0
law 8730
subst 8719 8721 6 8729 8731
refl 8715
law 8733
subst 8718 8715 6 8732 8734
subst 8714 8715 6263 8716 8735
refl 7
law 8737
subst 8713 6 6263 8736 8738
subst 8698 8153 8695 8712 8739
subst 8697 7 8695 8740 8738
+ 216 5
spec 8155 1 8156
spec 8154 5 8743
= 8693 42
= 6 1
+ 1 51
spec 15 1 964
spec 14 51 8748
= 1 8715
= 8715 1
+ 1 0
s 8752
= 8721 193
add0 1
law 8755
refl 8753
law 8757
subst 8754 8752 1 8756 8758
addS 1 0
law 8760
subst 8751 8753 193 8759 8761
refl 8747
law 8763
subst 8750 8747 193 8762 8764
subst 8746 8747 216 8749 8765
refl 8690
law 8767
subst 8745 193 216 8766 8768
subst 8694 8742 8695 8744 8769
subst 8694 8695 7 8741 8770
subst 8694 7 17 964 8771
mp 8691 8692 8772
intro 8773
mp 423 8689 8774
mp 8685 8775 964
mp 5423 8681 8776
* 4212 5
s 8019
= 8778 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
* 3710 1
* 3709 3709
* 3709 8788
s 8789
= 8787 8790
imp 8791 89
all 8792
= 216 3709
imp 8794 89
all 8795
imp 8796 89
spec 346 380 964
= 216 568
imp 8799 89
all 8800
imp 8801 89
imp 229 8802
imp 5603 8803
spec 236 168 964
spec 8804 364 8805
mp 5599 8806 5635
mp 4097 8807 964
mp 8797 8798 8808
* 563 690
s 8810
* 8811 5
s 8002
= 8812 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
* 561 17
* 561 4211
* 8821 8822
+ 8823 5
* 4212 8824
= 8825 8779
imp 8826 89
all 8827
imp 8828 89
* 283 5
* 283 3709
* 8830 8831
+ 8832 1
spec 8818 8833 964
* 3710 8833
* 8048 8832
s 8836
= 8835 8837
spec 8827 8832 964
= 8825 1
* 3710 8832
+ 8841 8787
* 4212 8823
+ 8843 8778
= 8844 1
+ 8841 8790
* 4211 4211
* 4211 8847
s 8848
+ 8843 8849
= 8850 1
* 513 8832
s 8852
+ 8841 8853
* 4105 8823
s 8855
+ 8843 8856
= 8857 1
+ 3710 513
* 8859 8832
s 8860
+ 4212 4105
* 8862 8823
s 8863
* 1 8823
s 8865
= 8864 8866
= 1 8018
= 8018 1
+ 283 168
* 8870 512
s 8871
+ 561 283
* 8873 519
s 8874
= 8875 1
+ 3709 513
s 8877
= 1 8862
+ 4212 1
+ 4211 1
s 8881
= 8880 8882
spec 11 3709 964
spec 8883 513 8884
refl 8859
law 8886
subst 8879 8859 8878 8885 8887
= 8875 193
* 8873 1
+ 571 288
= 8890 8891
+ 563 5
* 8893 1
+ 4836 59
= 8894 8895
all 8896
spec 80 283 964
spec 8897 168 8898
spec 8892 512 8899
refl 8872
law 8901
subst 8889 8871 8877 8900 8902
subst 8876 8878 8859 8888 8903
s 973
= 8018 8905
+ 283 17
s 8907
= 1 8873
addS 283 17
law 8910
refl 8870
law 8912
subst 8909 8870 8908 8911 8913
= 563 193
+ 561 112
= 1 8916
refl 8907
law 8918
subst 8917 8907 127 964 8919
refl 561
law 8921
subst 8915 127 8907 8920 8922
subst 6274 8908 8870 8914 8923
refl 8048
law 8925
subst 8906 561 8870 8924 8926
subst 8869 8872 8859 8904 8927
subst 8868 8048 8859 8928 8926
refl 8861
law 8930
subst 8867 8859 8048 8929 8931
+ 8841 8852
s 8933
+ 8843 8855
s 8935
= 8936 193
= 1 8863
* 8862 1
* 4212 1
* 4105 1
+ 8940 8941
= 8939 8942
+ 8811 5
* 8944 1
* 8811 1
+ 8946 59
= 8945 8947
all 8948
spec 80 3710 964
spec 8949 513 8950
spec 8943 8832 8951
refl 8860
law 8953
subst 8938 8860 8933 8952 8954
refl 8934
law 8956
subst 8937 8933 8860 8955 8957
addS 8841 8852
law 8959
subst 8858 8934 8861 8958 8960
subst 8858 8861 8837 8932 8961
+ 8843 193
= 8850 8963
= 1 8855
= 8855 1
* 168 8830
* 512 8831
* 8967 8968
* 519 8822
* 1 8970
= 8971 8848
* 283 8821
= 1 8973
= 8973 1
* 168 5
* 283 8976
* 283 17
* 561 8978
= 8979 571
refl 8977
law 8981
subst 8980 8976 512 964 8982
+ 8475 6736
+ 6760 8984
+ 5 8985
= 1 8979
= 8979 1
+ 5 6760
* 6905 8989
* 6245 6743
= 8991 1
+ 8989 8984
+ 6743 1
+ 17 8172
= 8994 8995
spec 6003 6760 6004
spec 8996 8984 8997
* 51 8989
* 112 8989
+ 8999 9000
* 51 6743
* 127 6743
+ 9002 9003
= 9004 1
+ 8989 9000
+ 6743 9003
= 9007 8994
= 9003 1
+ 6736 8475
+ 1 6761
= 8140 9011
spec 15 6736 964
spec 9012 8475 9013
* 112 6760
+ 148 9015
* 127 6738
+ 146 9017
= 9018 1
+ 6736 9015
+ 6761 9017
= 9021 8140
= 9017 1
* 5 348
* 17 6731
= 9025 70
refl 9024
law 9027
subst 9026 348 6738 7159 9028
* 6736 17
* 6761 1
* 17 6607
= 9031 9032
spec 3042 112 3043
spec 9033 17 9034
* 148 17
* 146 112
= 9037 942
refl 9036
law 9039
subst 9038 148 6736 7494 9040
= 1 9037
* 146 1
* 127 70
= 9043 9044
spec 7469 5 7470
spec 9045 17 9046
subst 9042 9036 9015 9047 9040
subst 9023 9036 9030 9041 9048
subst 9023 9030 9024 9035 9049
subst 9023 9024 8475 9029 9050
refl 9020
law 9052
subst 9022 9015 8475 9051 9053
+ 1 9017
= 9018 9055
refl 9016
law 9057
subst 9056 148 6736 7494 9058
subst 9019 9020 9010 9054 9059
* 127 25
+ 146 6607
= 9061 9062
* 364 8
+ 6609 6260
= 9064 9065
all 9066
spec 74 112 964
spec 9067 5 9068
spec 9063 6760 9069
subst 9009 9016 9010 9060 9070
subst 9009 9010 8984 9014 9071
refl 9006
law 9073
subst 9008 9000 8984 9072 9074
+ 1 9003
= 9004 9076
= 9002 1
* 51 6760
+ 6570 9079
+ 5614 7540
= 9081 1
+ 5 9079
+ 17 7540
= 9084 25
spec 56 6760 964
refl 9083
law 9087
subst 9085 9079 6760 9086 9088
+ 1 7540
= 9081 9090
refl 9080
law 9092
subst 9091 6570 5 7554 9093
subst 9082 9083 8989 9089 9094
spec 7561 6760 7567
subst 9078 9080 8989 9095 9096
refl 9001
law 9098
subst 9077 8999 8989 9097 9099
subst 9005 9006 8993 9075 9100
spec 7662 8989 7663
subst 8992 9001 8993 9101 9102
subst 8992 8993 8986 8998 9103
* 6905 8976
* 6245 8978
= 9106 7660
= 8978 1
* 8699 5
* 6905 17
= 9110 1
+ 6570 69
+ 5614 348
= 9113 1
+ 5 69
+ 17 348
= 9116 25
refl 9115
law 9118
subst 9117 69 6760 8376 9119
= 9113 8500
refl 9112
law 9122
subst 9121 6570 5 7554 9123
subst 9114 9115 8989 9120 9124
= 7641 7644
spec 6267 17 6268
spec 9126 5 9127
subst 9111 9112 8989 9125 9128
= 8978 8108
= 283 1
spec 3129 51 3130
= 1 7113
= 7113 1
= 7118 193
add0 17
law 9136
refl 8723
law 9138
subst 9135 8722 17 9137 9139
addS 17 0
law 9141
subst 9134 8723 168 9140 9142
refl 8717
law 9144
subst 9133 8717 168 9143 9145
subst 9131 8717 8699 9132 9146
refl 8976
law 9148
subst 9130 168 8699 9147 9149
subst 9108 9109 8989 9129 9150
refl 9105
law 9152
subst 9107 8976 8989 9151 9153
* 1 8978
= 8979 9155
subst 9156 283 6905 7131 8982
subst 8988 9105 8990 9154 9157
subst 8988 8990 8986 9104 9158
subst 8987 8977 8986 9159 8982
+ 5 6736
* 8699 9161
+ 17 6761
* 6905 9163
= 9164 1
+ 6760 8475
+ 9161 9166
+ 6738 8574
+ 9163 9168
= 9169 1
+ 6736 9166
+ 5 9171
+ 6761 9168
+ 17 9173
= 9174 25
= 9173 1
+ 6760 9010
+ 6761 8574
+ 6738 9178
= 9179 8172
refl 9177
law 9181
subst 9180 9010 8984 9014 9182
+ 6761 8172
+ 6738 8140
= 9184 9185
+ 6876 8
+ 6876 1
+ 5 9188
= 9187 9189
all 9190
spec 34 6736 964
spec 9191 6760 9192
spec 9186 8475 9193
subst 9176 9177 8985 9183 9194
refl 9172
law 9196
subst 9175 9171 8985 9195 9197
+ 9163 1
+ 17 8140
= 9199 9200
spec 6003 6736 6004
spec 9201 9166 9202
subst 9170 9172 8986 9198 9203
* 51 9161
* 17 9161
+ 9205 9206
* 51 9163
* 112 9163
+ 9208 9209
= 9210 1
+ 9161 9206
+ 9163 9209
= 9213 9199
= 9209 1
+ 69 8610
* 112 6761
+ 348 9217
= 9218 1
+ 6760 8610
+ 6738 9217
= 9221 8172
= 9217 1
* 6760 112
spec 8241 112 8242
* 348 127
= 9226 1030
refl 8620
law 9228
subst 9227 69 6760 8376 9229
= 1 9226
spec 8518 112 8519
subst 9231 8620 8610 9232 9229
subst 9223 8620 9224 9230 9233
subst 9223 9224 8475 9225 9234
refl 9220
law 9236
subst 9222 8610 8475 9235 9237
+ 1 9217
= 9218 9239
refl 9216
law 9241
subst 9240 69 6760 8376 9242
subst 9219 9220 9166 9238 9243
* 112 25
+ 348 238
= 9245 9246
spec 6964 5 6965
spec 9247 6736 9248
subst 9215 9216 9166 9244 9249
refl 9212
law 9251
subst 9214 9206 9166 9250 9252
+ 1 9209
= 9210 9254
= 9208 1
+ 6570 8278
* 51 6761
+ 5614 9258
= 9259 1
+ 5 8278
+ 17 9258
= 9262 25
spec 56 6736 964
refl 9261
law 9265
subst 9263 8278 6736 9264 9266
+ 1 9258
= 9259 9268
refl 9257
law 9270
subst 9269 6570 5 7554 9271
subst 9260 9261 9161 9267 9272
spec 7561 6736 7567
subst 9256 9257 9161 9273 9274
refl 9207
law 9276
subst 9255 9205 9161 9275 9277
subst 9211 9212 9167 9253 9278
spec 9126 9161 9127
subst 9165 9207 9167 9279 9280
subst 9165 9167 8986 9204 9281
* 8699 8830
* 6905 8821
= 9284 7641
= 8821 1
* 6905 5
* 6245 17
= 9288 1
+ 6570 148
+ 5614 146
= 9291 1
+ 5 148
+ 17 146
= 9294 25
refl 9293
law 9296
subst 9295 148 6736 7494 9297
+ 1 146
= 9291 9299
refl 9290
law 9301
subst 9300 6570 5 7554 9302
subst 9292 9293 9161 9298 9303
spec 7662 5 7663
subst 9289 9290 9161 9304 9305
= 8821 8108
refl 8830
law 9308
subst 9307 283 6905 7131 9309
subst 9286 9287 9161 9306 9310
refl 9283
law 9312
subst 9285 8830 9161 9311 9313
* 1 8821
= 8973 9315
refl 8967
law 9317
subst 9316 168 8699 9147 9318
subst 8975 9283 9162 9314 9319
subst 8975 9162 8986 9282 9320
subst 8975 8986 8977 9160 9321
subst 8975 8977 3709 8983 9322
subst 8974 8967 3709 9323 9318
* 4211 1
= 9325 8848
= 1 8970
= 8970 1
* 512 283
* 9329 3709
* 519 561
* 9331 4211
* 1 4211
= 9332 9333
* 519 1
= 9335 973
spec 66 512 964
spec 9336 283 9337
refl 9330
law 9339
subst 9334 9329 3709 9338 9340
= 1 9332
* 9331 1
* 519 571
= 9343 9344
* 690 5
* 9346 1
* 690 59
= 9347 9348
all 9349
spec 86 512 964
spec 9350 283 9351
spec 9345 3709 9352
subst 9342 9330 8968 9353 9340
subst 9328 9330 8788 9341 9354
refl 8968
law 9356
subst 9327 8968 8788 9355 9357
refl 8789
law 9359
subst 9326 8788 8968 9358 9360
subst 8972 3709 8967 9324 9361
* 8821 1
* 4105 9363
* 8973 9335
= 9364 9365
* 5717 59
* 690 1
* 568 9368
= 9367 9369
all 9370
* 4832 59
* 3269 70
= 9372 9373
all 9374
all 9375
spec 354 168 964
spec 9376 512 9377
spec 9371 8830 9378
spec 9366 8831 9379
subst 8966 8969 8789 9362 9380
refl 8852
law 9382
subst 8965 8852 8789 9381 9383
refl 8846
law 9385
subst 8964 8789 8852 9384 9386
subst 8851 8854 8837 8962 9387
+ 8843 1
= 8844 9389
refl 8842
law 9391
subst 9390 8787 8790 964 9392
subst 8845 8846 8837 9388 9393
+ 8823 1
* 4212 9395
+ 8843 8940
= 9396 9397
* 8811 8
+ 8812 8946
= 9399 9400
all 9401
spec 74 3710 964
spec 9402 8832 9403
spec 9398 1 9404
subst 8840 8842 8837 9394 9405
mp 8838 8839 9406
intro 9407
mp 8829 8834 9408
intro 9409
mp 8820 964 9410
intro 9411
gen 9412
mp 8793 8809 9413
intro 9414
dne 9415
mp 8786 964 9416
intro 9417
gen 9418
mp 8678 8777 9419
intro 9420
dne 9421
mp 8675 964 9422
intro 9423
gen 9424
mp 378 964 9425
intro 9426
dne 9427
intro 9428
intro 9429
intro 9430
intro 9431
gen 9432
gen 9433
gen 9434
gen 9435
mp 401 8665 9436
intro 9437
* 6731 69
= 9439 1
* 112 83
* 112 69
* 127 9442
= 9443 1
* 112 7066
* 146 148
= 1 9446
spec 9045 70 9046
refl 350
law 9449
subst 9447 350 9445 9448 9450
= 9443 6607
= 9442 1
* 17 148
= 1 9454
= 9454 1
= 9454 70
refl 7066
law 9458
subst 9457 70 8108 8227 9459
subst 9456 8608 8471 8629 9460
subst 9455 7066 8471 9461 9459
* 17 64
= 9015 1
* 1 69
= 9024 59
refl 9465
law 9467
subst 9466 69 6760 8376 9468
* 8108 5
spec 8219 5 8220
* 70 5
= 9036 8108
refl 9472
law 9474
subst 9473 70 8108 8227 9475
= 1 9036
spec 3041 5 8232
subst 9477 9472 9463 9478 9475
subst 9464 9472 9470 9476 9479
subst 9464 9470 9465 9471 9480
subst 9464 9465 8471 9469 9481
= 9442 238
refl 83
law 9484
subst 9483 59 64 8200 9485
subst 9453 9463 8471 9482 9486
subst 9453 8471 7066 9462 9487
refl 9441
law 9489
subst 9452 83 7066 9488 9490
subst 9444 9445 350 9451 9491
spec 7468 59 7471
subst 9440 9441 350 9492 9493
gen 9494
gen 9495
gen 9496
gen 9497
mp 355 9438 9498
intro 9499
spec 337 1 964
mp 229 9501 964
* 168 1
* 17 8105
s 9504
= 9503 9505
imp 9506 89
all 9507
imp 9508 89
s 59
* 6 9510
= 9511 341
spec 9507 9510 964
s 64
* 193 9514
* 1 1
* 1 9516
s 9517
= 9515 9518
subst 4393 5 193 964 4395
s 6
* 6 5
s 9522
* 9521 9523
= 9524 1
+ 9516 9517
+ 9516 9526
+ 9516 9527
+ 1 9528
+ 1 9529
+ 1 9530
+ 51 9531
+ 51 9532
* 193 193
* 193 9534
s 9535
* 6 6
* 6 9537
s 9538
= 1 9539
= 9539 1
+ 9532 51
+ 339 340
+ 339 9543
+ 339 9544
+ 5 9545
+ 5 9546
+ 5 9547
+ 51 9548
+ 9549 51
= 9550 1
+ 9531 51
+ 51 9552
+ 9548 51
+ 51 9554
= 9555 216
= 9554 1
+ 51 9530
+ 1 9558
spec 7597 9530 7599
+ 9530 51
+ 1 9561
+ 9547 51
+ 5 9563
= 9564 8
= 9563 1
+ 51 9529
+ 1 9567
spec 7597 9529 7599
+ 9529 51
+ 1 9570
+ 9546 51
+ 5 9572
= 9573 8
= 9572 1
+ 51 9528
+ 1 9576
spec 7597 9528 7599
+ 9528 51
+ 1 9579
+ 9545 51
+ 5 9581
= 9582 8
= 9581 1
+ 51 9527
+ 9516 9585
+ 339 216
+ 339 1
+ 51 9588
= 9587 9589
+ 8105 8
+ 8105 1
+ 5 9592
= 9591 9593
all 9594
spec 34 9516 964
spec 9595 51 9596
spec 9590 9527 9597
+ 9527 51
+ 9516 9599
+ 9544 51
+ 339 9601
= 9602 9588
= 9601 1
+ 51 9526
+ 9516 9605
spec 9590 9526 9597
+ 9526 51
+ 9516 9608
+ 9543 51
+ 339 9610
= 9611 9588
= 9610 1
+ 51 9517
+ 9516 9614
spec 9590 9517 9597
+ 9517 51
+ 9516 9617
+ 340 51
+ 339 9619
= 9620 9588
+ 340 1
+ 1 340
= 9622 9623
spec 15 9517 964
spec 9624 51 9625
refl 9618
law 9627
subst 9621 9617 9614 9626 9628
+ 9543 1
+ 339 9622
= 9630 9631
+ 8105 5
+ 9633 1
= 9634 9591
all 9635
spec 23 9516 964
spec 9636 9517 9637
spec 9632 51 9638
subst 9613 9618 9615 9629 9639
subst 9613 9615 9605 9616 9640
refl 9609
law 9642
subst 9612 9608 9605 9641 9643
+ 9544 1
+ 339 9630
= 9645 9646
spec 9636 9526 9637
spec 9647 51 9648
subst 9604 9609 9606 9644 9649
subst 9604 9606 9585 9607 9650
refl 9600
law 9652
subst 9603 9599 9585 9651 9653
+ 9545 1
+ 339 9645
= 9655 9656
spec 9636 9527 9637
spec 9657 51 9658
subst 9584 9600 9586 9654 9659
subst 9584 9586 9576 9598 9660
refl 9580
law 9662
subst 9583 9579 9576 9661 9663
+ 9546 1
+ 5 9655
= 9665 9666
spec 22 9528 3017
spec 9667 51 9668
subst 9575 9580 9577 9664 9669
subst 9575 9577 9567 9578 9670
refl 9571
law 9672
subst 9574 9570 9567 9671 9673
+ 9547 1
+ 5 9665
= 9675 9676
spec 22 9529 3017
spec 9677 51 9678
subst 9566 9571 9568 9674 9679
subst 9566 9568 9558 9569 9680
refl 9562
law 9682
subst 9565 9561 9558 9681 9683
+ 9548 1
+ 5 9675
= 9685 9686
spec 22 9530 3017
spec 9687 51 9688
subst 9557 9562 9559 9684 9689
subst 9557 9559 9532 9560 9690
refl 9553
law 9692
subst 9556 9552 9532 9691 9693
+ 9549 1
+ 51 9685
= 9695 9696
spec 8155 9531 8156
spec 9697 51 9698
subst 9551 9553 9533 9694 9699
s 9532
= 1 9550
+ 9532 0
s 9703
+ 9549 0
s 9705
= 9706 193
add0 9532
law 9708
refl 9704
law 9710
subst 9707 9703 9532 9709 9711
addS 9532 0
law 9713
subst 9551 9704 9701 9712 9714
refl 9542
law 9716
subst 9702 9542 9701 9715 9717
= 9539 193
= 9538 1
+ 1 9516
+ 1 9721
+ 51 9722
* 216 9723
+ 5 339
+ 5 9725
+ 51 9726
* 6263 9727
= 9728 1
+ 1 9527
+ 9723 9730
+ 5 9544
+ 9727 9732
= 9733 1
+ 9722 9730
+ 51 9735
+ 9726 9732
+ 51 9737
= 9738 216
= 9737 1
+ 9721 9730
+ 1 9741
+ 9725 9732
+ 5 9743
= 9744 8
= 9743 1
+ 9516 9730
+ 1 9747
+ 339 9732
+ 5 9749
= 9750 8
+ 339 8
+ 5 9588
= 9752 9753
spec 9595 1 9596
spec 9754 9527 9755
refl 9748
law 9757
subst 9751 9747 9529 9756 9758
+ 9725 1
= 9760 9753
spec 22 9516 3017
spec 9761 9730 9762
subst 9746 9748 9530 9759 9763
refl 9742
law 9765
subst 9745 9741 9530 9764 9766
+ 9726 1
+ 5 9760
= 9768 9769
spec 22 9721 3017
spec 9770 9730 9771
subst 9740 9742 9531 9767 9772
refl 9736
law 9774
subst 9739 9735 9531 9773 9775
+ 9727 1
+ 51 9768
= 9777 9778
spec 8155 9722 8156
spec 9779 9730 9780
subst 9734 9736 9532 9776 9781
* 51 9723
* 1 9723
+ 9783 9784
* 51 9727
* 5 9727
+ 9786 9787
= 9788 1
+ 9723 9784
+ 9727 9787
= 9791 9777
= 9787 1
* 1 9722
+ 52 9794
* 5 9726
+ 6096 9796
= 9797 1
+ 1 9794
+ 5 9796
= 9800 8
= 9796 1
* 1 9721
+ 9516 9803
* 5 9725
+ 339 9805
= 9806 9588
* 5 8
+ 339 59
= 9808 9809
spec 73 1 6150
spec 9810 9516 9811
refl 9804
law 9813
subst 9807 9803 9526 9812 9814
spec 9810 9721 9811
subst 9802 9804 9527 9815 9816
refl 9799
law 9818
subst 9801 9794 9527 9817 9819
+ 1 9796
= 9797 9821
refl 9795
law 9823
subst 9822 52 1 6158 9824
subst 9798 9799 9730 9820 9825
spec 6165 9722 6166
subst 9793 9795 9730 9826 9827
refl 9790
law 9829
subst 9792 9784 9730 9828 9830
+ 1 9787
= 9788 9832
= 9786 1
* 51 9722
+ 8275 9835
* 51 9726
+ 8275 9837
= 9838 1
+ 51 9835
+ 51 9837
= 9841 216
= 9837 1
* 51 9721
+ 55 9844
* 51 9725
+ 6570 9846
= 9847 1
+ 1 9844
+ 5 9846
= 9850 8
= 9846 1
* 51 9516
+ 55 9853
* 51 339
+ 6570 9855
= 9856 1
+ 1 9853
+ 5 9855
= 9859 8
spec 56 9516 964
refl 9858
law 9862
subst 9860 9853 9516 9861 9863
+ 1 9855
= 9856 9865
refl 9854
law 9867
subst 9866 55 1 6666 9868
subst 9857 9858 9721 9864 9869
spec 7565 1 7566
spec 7564 9516 9871
subst 9852 9854 9721 9870 9872
refl 9849
law 9874
subst 9851 9844 9721 9873 9875
+ 1 9846
= 9847 9877
refl 9845
law 9879
subst 9878 55 1 6666 9880
subst 9848 9849 9722 9876 9881
spec 7564 9721 9871
subst 9843 9845 9722 9882 9883
refl 9840
law 9885
subst 9842 9835 9722 9884 9886
+ 1 9837
= 9838 9888
refl 9836
law 9890
subst 9889 8275 51 8290 9891
subst 9839 9840 9723 9887 9892
spec 8297 9722 8298
subst 9834 9836 9723 9893 9894
refl 9785
law 9896
subst 9833 9783 9723 9895 9897
subst 9789 9790 9731 9831 9898
spec 6267 1 6268
spec 6266 9723 9900
subst 9729 9785 9731 9899 9901
subst 9729 9731 9532 9782 9902
* 216 9534
* 6263 9537
= 9905 6264
= 9537 1
* 216 216
* 6263 6263
= 9909 1
+ 216 9721
spec 8154 9721 8743
* 1 216
+ 8295 9913
* 51 6263
* 5 6263
+ 9915 9916
= 9917 1
+ 216 9913
+ 6263 9916
= 9920 8153
= 9916 1
+ 52 9516
+ 6096 339
+ 1 339
= 9924 9925
refl 9923
law 9927
subst 9926 52 1 6158 9928
spec 6165 1 6166
subst 9922 9923 9721 9929 9930
refl 9919
law 9932
subst 9921 9913 9721 9931 9933
+ 1 9916
= 9917 9935
= 9915 1
+ 8275 6570
= 9938 1
+ 51 55
+ 51 6570
= 9941 216
refl 9940
law 9943
subst 9942 55 1 6666 9944
+ 1 6570
= 9938 9946
refl 8296
law 9948
subst 9947 8275 51 8290 9949
subst 9939 9940 216 9945 9950
spec 8297 1 8298
subst 9937 8296 216 9951 9952
refl 9914
law 9954
subst 9936 8295 216 9953 9955
subst 9918 9919 9911 9934 9956
spec 6266 216 9900
subst 9910 9914 9911 9957 9958
subst 9910 9911 9723 9912 9959
* 216 193
* 6263 6
= 9962 6264
refl 9961
law 9964
subst 9963 193 216 8766 9965
* 1 6
= 9537 9967
refl 9534
law 9969
subst 9968 193 216 8766 9970
subst 9907 9961 9908 9966 9971
subst 9907 9908 9723 9960 9972
refl 9904
law 9974
subst 9906 9534 9723 9973 9975
* 1 9537
= 9538 9977
refl 9535
law 9979
subst 9978 193 216 8766 9980
subst 9720 9904 9724 9976 9981
subst 9720 9724 9532 9903 9982
refl 9536
law 9984
subst 9719 9535 9532 9983 9985
subst 9541 9701 9542 9718 9986
subst 9541 9542 9533 9700 9987
subst 9540 9536 9533 9988 9985
+ 51 216
+ 51 9721
* 9990 9991
+ 51 6263
+ 51 9725
* 9993 9994
= 9995 1
+ 1 9730
+ 51 9997
+ 9991 9998
+ 5 9732
+ 51 10000
+ 9994 10001
= 10002 1
+ 9721 9998
+ 51 10004
+ 9725 10001
+ 51 10006
= 10007 216
= 10006 1
+ 9516 9998
+ 1 10010
+ 339 10001
+ 5 10012
= 10013 8
= 10012 1
+ 9516 9997
+ 51 10016
+ 339 10000
+ 51 10018
= 10019 216
= 10018 1
spec 9754 9730 9755
subst 10021 9748 9530 9759 10022
refl 10017
law 10024
subst 10020 10016 9530 10023 10025
spec 9590 9997 9597
subst 10015 10017 9558 10026 10027
refl 10011
law 10029
subst 10014 10010 9558 10028 10030
spec 9761 9998 9762
subst 10009 10011 9559 10031 10032
subst 10009 9559 9532 9560 10033
refl 10005
law 10035
subst 10008 10004 9532 10034 10036
+ 9994 1
+ 51 9760
= 10038 10039
spec 8155 9721 8156
spec 10040 9998 10041
subst 10003 10005 9533 10037 10042
* 51 9991
* 216 9991
+ 10044 10045
* 51 9994
* 6263 9994
+ 10047 10048
= 10049 1
+ 9991 10045
+ 9994 10048
= 10052 10038
= 10048 1
+ 1 9526
+ 9991 10055
+ 5 9543
+ 9994 10057
= 10058 1
+ 9721 10055
+ 51 10060
+ 9725 10057
+ 51 10062
= 10063 216
= 10062 1
+ 9516 10055
+ 1 10066
+ 339 10057
+ 5 10068
= 10069 8
spec 9754 9526 9755
refl 10067
law 10072
subst 10070 10066 9730 10071 10073
spec 9761 10055 9762
subst 10065 10067 9997 10074 10075
refl 10061
law 10077
subst 10064 10060 9997 10076 10078
spec 10040 10055 10041
subst 10059 10061 9998 10079 10080
* 1 9991
+ 10044 10082
* 5 9994
+ 10047 10084
= 10085 1
+ 9991 10082
+ 9994 10084
= 10088 10038
= 10084 1
+ 52 9803
+ 6096 9805
= 10092 1
+ 1 9803
+ 5 9805
= 10095 8
refl 10094
law 10097
subst 10096 9803 9526 9812 10098
+ 1 9805
= 10092 10100
refl 10091
law 10102
subst 10101 52 1 6158 10103
subst 10093 10094 10055 10099 10104
spec 6165 9721 6166
subst 10090 10091 10055 10105 10106
refl 10087
law 10108
subst 10089 10082 10055 10107 10109
+ 1 10084
= 10085 10111
= 10047 1
+ 8275 9844
+ 8275 9846
= 10115 1
+ 51 9844
+ 51 9846
= 10118 216
refl 10117
law 10120
subst 10119 9844 9721 9873 10121
= 10115 9877
refl 10114
law 10124
subst 10123 8275 51 8290 10125
subst 10116 10117 9991 10122 10126
spec 8297 9721 8298
subst 10113 10114 9991 10127 10128
refl 10083
law 10130
subst 10112 10044 9991 10129 10131
subst 10086 10087 10056 10110 10132
spec 6266 9991 9900
subst 10054 10083 10056 10133 10134
subst 10054 10056 9998 10081 10135
refl 10051
law 10137
subst 10053 10045 9998 10136 10138
+ 1 10048
= 10049 10140
refl 10046
law 10142
subst 10141 10044 9991 10129 10143
subst 10050 10051 9999 10139 10144
* 9993 1
+ 55 6264
= 10146 10147
spec 6267 216 6268
spec 10148 9991 10149
subst 9996 10046 9999 10145 10150
subst 9996 9999 9533 10043 10151
* 193 1
s 10153
* 9990 10154
* 9993 9523
= 10156 10146
= 9523 1
+ 9721 51
+ 9725 51
= 10160 1
+ 51 9516
+ 1 10162
spec 7597 9516 7599
+ 9516 51
+ 1 10165
+ 339 51
+ 5 10167
= 10168 8
= 9588 9925
spec 15 9516 964
spec 10170 51 10171
refl 10166
law 10173
subst 10169 10165 10162 10172 10174
spec 9761 51 9762
subst 10161 10166 10163 10175 10176
subst 10161 10163 9991 10164 10177
s 9721
= 1 10160
+ 9721 0
s 10181
+ 9725 0
s 10183
= 10184 193
add0 9721
law 10186
refl 10182
law 10188
subst 10185 10181 9721 10187 10189
addS 9721 0
law 10191
subst 10161 10182 10179 10190 10192
refl 10159
law 10194
subst 10180 10159 10179 10193 10195
= 9523 193
= 9522 1
* 216 1
* 6263 5
= 10200 1
+ 55 9516
+ 6570 339
= 10203 9925
refl 10202
law 10205
subst 10204 55 1 6666 10206
spec 6266 1 9900
subst 10201 10202 9721 10207 10208
= 9522 64
refl 10153
law 10211
subst 10210 193 216 8766 10212
subst 10198 10199 9721 10209 10213
refl 10154
law 10215
subst 10197 10153 9721 10214 10216
subst 10158 10179 10159 10196 10217
subst 10158 10159 9991 10178 10218
refl 10155
law 10220
subst 10157 10154 9991 10219 10221
* 1 9523
= 9524 10223
s 193
= 9521 1
+ 216 51
+ 6263 51
= 10228 1
+ 51 8747
+ 51 8715
= 10231 216
refl 10230
law 10233
subst 10232 8747 216 8749 10234
spec 8154 51 8743
subst 10229 10230 9990 10235 10236
s 216
= 1 10228
+ 216 0
s 10240
+ 6263 0
s 10242
= 10243 193
add0 216
law 10245
refl 10241
law 10247
subst 10244 10240 216 10246 10248
addS 216 0
law 10250
subst 10229 10241 10238 10249 10251
refl 10227
law 10253
subst 10239 10227 10238 10252 10254
= 9521 193
refl 10225
law 10257
subst 10256 193 216 8766 10258
subst 10226 10238 10227 10255 10259
subst 10226 10227 9990 10237 10260
* 10225 10154
refl 10262
law 10263
subst 10224 10225 9990 10261 10264
subst 9525 10155 9992 10222 10265
subst 9525 9992 9533 10152 10266
subst 9525 9533 9536 9989 10267
subst 9519 193 5 9520 10268
mp 9512 9513 10269
intro 10270
mp 9509 964 10271
intro 10272
gen 10273
mp 196 9502 10274
intro 10275
dne 10276
intro 10277
gen 10278
mp 347 9500 10279
intro 10280
spec 198 1 964
imp 1429 89
imp 229 10283
spec 189 0 964
spec 10284 1 10285
mp 229 10286 964
subst 4840 1 0 964 4963
mp 1429 10287 10288
intro 10289
mp 192 10282 10290
intro 10291
gen 10292
mp 338 10281 10293
intro 10294
imp 316 89
all 10296
= 4625 17
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 616 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
* 193 5
spec 300 10308 964
spec 10307 17 10309
imp 624 89
all 10311
imp 10312 89
spec 10311 1 964
imp 4632 624
* 381 1
+ 10316 5
= 10317 512
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 3488 10322
imp 10323 89
imp 10324 3912
all 10325
= 309 519
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 307 10331
imp 10332 89
= 519 318
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 307 10338
imp 10339 89
imp 10333 10340
all 10341
all 10342
spec 329 112 964
spec 10343 17 10344
spec 10326 5 10345
spec 10315 1 10346
mp 316 10347 964
mp 325 10314 10348
intro 10349
mp 10313 964 10350
intro 10351
gen 10352
mp 10297 10310 10353
intro 10354
dne 10355
gen 10356
gen 10357
gen 10358
mp 336 10295 10359
intro 10360
mp 315 964 4771
intro 10362
dne 10363
mp 307 964 10364
mp 313 964 964
intro 10366
intro 10367
mp 315 964 10368
intro 10369
dne 10370
spec 464 1 964
= 364 1
= 1 4784
subst 10374 309 127 964 4795
subst 10373 309 318 4796 10375
mp 319 10372 10376
intro 10377
mp 466 964 10378
intro 10379
gen 10380
mp 312 10371 10381
intro 10382
dne 10383
mp 322 10365 10384
intro 10385
intro 10386
gen 10387
gen 10388
gen 10389
gen 10390
mp 330 10361 10391
intro 10392
= 289 168
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 287 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 299 10403
all 10404
= 7 168
imp 10406 89
all 10407
imp 10408 89
+ 9503 5
= 10410 0
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10409 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
ind 299
+ 58 0
= 10422 0
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 220 10427
imp 10428 89
spec 10418 0 964
mp 220 964 8680
* 193 0
+ 10432 0
= 10433 0
spec 10424 0 964
* 6 0
+ 10436 0
= 10437 1
mul0 193
law 10439
add0 10432
law 10441
subst 10438 10432 0 10440 10442
mp 10434 10435 10443
intro 10444
mp 10426 10431 10445
intro 10446
mp 10429 10430 10447
intro 10448
mp 10420 10421 10449
+ 571 5
= 10451 283
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 7766 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
mp 293 964 964
intro 10462
intro 10463
mp 295 964 10464
intro 10465
dne 10466
+ 4836 5
= 10468 561
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
imp 7861 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
= 6 283
imp 10479 89
s 168
+ 10481 1
= 10482 561
imp 10483 89
all 10484
imp 10485 89
+ 571 168
= 10487 283
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10486 10492
imp 10493 89
spec 10476 6 964
imp 8714 89
s 283
+ 10497 1
= 10498 5
imp 10499 89
all 10500
imp 10501 89
imp 10496 10502
imp 3937 10503
spec 210 6 964
spec 10504 283 10505
mp 3880 10506 964
mp 10480 10507 964
mp 10486 964 10508
+ 288 6
= 10510 168
spec 10489 1 964
+ 568 168
= 10513 1
s 289
s 4818
= 10516 193
refl 10515
law 10518
subst 10517 289 17 964 10519
addS 288 5
law 10521
subst 10514 10515 168 10520 10522
mp 10511 10512 10523
intro 10524
mp 10491 10509 10525
intro 10526
mp 10494 10495 10527
intro 10528
mp 10478 964 10529
intro 10530
+ 571 0
= 10532 283
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 5603 10537
imp 10538 89
spec 10476 0 964
spec 220 112 964
mp 5603 964 10541
* 283 193
+ 10543 0
= 10544 168
spec 10534 193 964
+ 5269 0
= 10547 1
+ 288 283
= 5109 1
+ 64 1
+ 64 168
= 10551 10552
= 1 561
= 1 168
refl 6
law 10556
subst 10555 6 283 964 10557
refl 283
law 10559
subst 10554 283 6 10558 10560
+ 58 6
refl 10562
law 10563
subst 10553 6 283 10561 10564
subst 10550 10510 168 10523 10565
mulS 283 1
law 10567
add0 10543
law 10569
subst 10548 10543 10549 10568 10570
subst 10548 10549 168 10566 10571
mp 10545 10546 10572
intro 10573
mp 10536 10542 10574
intro 10575
mp 10539 10540 10576
intro 10577
mp 10478 964 10578
intro 10579
mp 10480 10531 10580
intro 10581
dne 10582
mp 10478 964 10583
intro 10584
gen 10585
mp 292 10467 10586
intro 10587
dne 10588
intro 10589
mp 295 964 4998
intro 10591
dne 10592
mp 287 10590 10593
mp 10461 964 10594
intro 10595
gen 10596
mp 298 964 10597
intro 10598
dne 10599
intro 10600
gen 10601
mp 10405 10450 10602
gen 10603
mp 301 10393 10604
intro 10605
= 8 283
imp 10607 89
all 10608
imp 10609 89
imp 10610 268
imp 229 10611
all 10612
imp 10613 272
imp 10614 89
imp 10615 89
imp 229 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 280 10621
all 10622
= 8 0
imp 10624 89
all 10625
imp 10626 89
imp 10627 268
imp 229 10628
all 10629
imp 10630 200
imp 10631 89
imp 10632 89
imp 229 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
ind 280
= 59 168
imp 10640 89
all 10641
imp 10642 89
imp 10627 10643
imp 229 10644
all 10645
imp 102 89
imp 10646 10647
imp 10648 89
imp 10649 89
imp 220 10650
imp 10651 89
spec 10636 193 964
= 216 0
imp 10654 89
all 10655
imp 10656 89
spec 181 0 964
imp 108 229
imp 225 10659
all 10660
spec 125 51 964
spec 10661 1 10662
spec 10660 0 10663
mp 229 10664 964
mp 10627 10665 964
mp 10657 10658 10666
intro 10667
dne 10668
intro 10669
intro 10670
gen 10671
mp 10646 964 10672
mp 102 10673 4607
intro 10674
mp 10649 10431 10675
intro 10676
mp 10652 10653 10677
intro 10678
mp 10638 10639 10679
= 8 561
imp 10681 89
all 10682
imp 10683 89
imp 10684 268
imp 229 10685
all 10686
imp 635 89
imp 10687 10688
imp 10689 89
imp 10690 89
imp 229 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
* 5 168
= 216 10697
imp 10698 89
all 10699
imp 10700 89
* 17 283
= 59 10702
imp 10703 89
all 10704
imp 10705 89
imp 10610 10706
imp 229 10707
all 10708
= 113 10697
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
imp 10709 10714
imp 10715 89
imp 10716 89
imp 10701 10717
imp 10718 89
spec 10694 9967 964
= 216 168
imp 10721 89
all 10722
imp 10723 89
spec 236 1 964
spec 235 6 10725
mp 229 10726 964
spec 220 5 964
mp 10724 10727 10728
mp 10701 964 10729
imp 10555 89
= 70 112
imp 10732 89
all 10733
imp 10734 89
= 70 148
imp 10736 89
all 10737
imp 10738 89
imp 10735 10739
spec 249 1 964
spec 248 5 10741
spec 10740 168 10742
imp 363 416
imp 229 10744
spec 10745 1 964
mp 229 10746 964
spec 251 17 7983
spec 209 168 5375
mp 10610 10749 964
mp 10731 10750 964
mp 287 10748 10751
mp 264 10747 10752
mp 268 10743 10753
mp 10706 964 10754
intro 10755
= 64 10697
spec 10704 5 964
= 8108 10702
subst 4840 1 168 964 4963
* 1 283
= 288 10761
spec 66 168 964
spec 10762 5 10763
subst 10759 168 1 10760 10764
mp 10757 10758 10765
intro 10766
mp 10706 964 10767
intro 10768
mp 10731 10756 10769
intro 10770
dne 10771
intro 10772
intro 10773
gen 10774
mp 10709 964 10775
= 8 10697
imp 10777 89
all 10778
imp 10779 89
spec 3635 1 3636
spec 5542 9967 10781
mp 121 10782 964
spec 259 1 964
spec 258 6 10784
mp 10724 10785 10728
mp 10780 10783 10786
mp 10713 10776 10787
intro 10788
mp 10716 10730 10789
intro 10790
mp 10719 10720 10791
intro 10792
intro 10793
mp 121 964 964
intro 10795
intro 10796
mp 273 964 10797
intro 10798
dne 10799
mp 121 10794 10800
intro 10801
mp 271 964 964
intro 10803
intro 10804
mp 273 964 10805
intro 10806
dne 10807
mp 271 10802 10808
intro 10809
mp 274 964 964
intro 10811
intro 10812
mp 276 964 10813
intro 10814
dne 10815
mp 274 10810 10816
intro 10817
mp 276 964 3837
intro 10819
dne 10820
mp 229 10818 10821
intro 10822
mp 277 10823 964
mp 10696 964 10824
intro 10825
gen 10826
mp 279 964 10827
intro 10828
dne 10829
intro 10830
gen 10831
mp 10623 10680 10832
gen 10833
mp 282 10606 10834
intro 10835
+ 6099 1
= 10837 69
imp 10838 89
all 10839
imp 10840 89
= 25 6099
imp 10842 89
all 10843
imp 10844 89
= 113 6950
imp 10846 89
all 10847
imp 10848 89
+ 6950 1
= 10850 5
imp 10851 89
all 10852
imp 10853 89
imp 10854 121
imp 10849 10855
spec 5543 6096 5544
spec 10856 59 10857
= 5 6096
spec 5382 6096 5383
= 1 6099
refl 6096
law 10862
subst 10861 6096 5 6122 10863
mp 10859 10860 10864
mp 10845 10858 10865
= 10850 148
imp 10867 89
all 10868
imp 10869 89
imp 229 10870
imp 7792 10871
= 147 6961
imp 10873 89
all 10874
imp 10875 89
imp 108 10876
imp 5595 10877
all 10878
= 3322 112
imp 10880 89
all 10881
imp 10882 89
* 364 17
+ 10884 1
= 10885 148
imp 10886 89
all 10887
imp 10888 89
imp 108 10889
imp 10883 10890
all 10891
all 10892
spec 157 5 964
spec 10893 5 10894
spec 10879 51 10895
spec 10872 1 10896
mp 3872 10897 3874
mp 229 10898 964
mp 10841 10866 10899
intro 10900
gen 10901
gen 10902
mp 260 10836 10903
intro 10904
+ 8717 1
= 10906 8715
imp 10907 89
all 10908
imp 10909 89
= 6828 18
imp 10911 89
all 10912
imp 10913 89
imp 10914 5540
all 10915
spec 166 5 964
spec 10916 1 10917
spec 164 51 10918
= 169 8715
imp 10920 89
all 10921
imp 10922 89
= 10906 168
imp 10924 89
all 10925
imp 10926 89
+ 7113 1
= 10928 283
imp 10929 89
all 10930
imp 10931 89
= 10928 5
imp 10933 89
all 10934
imp 10935 89
imp 3937 10936
imp 10932 10937
+ 6275 1
= 10939 17
imp 10940 89
all 10941
imp 10942 89
= 10939 5
imp 10944 89
all 10945
imp 10946 89
imp 108 10947
imp 10943 10948
all 10949
spec 125 8715 964
spec 10950 6 10951
spec 10938 8747 10952
= 8715 6
imp 8719 10936
spec 110 8715 964
spec 10955 6 10956
subst 10555 6 6263 8736 10557
subst 8719 6263 6 10958 8716
mp 10954 10957 10959
mp 10927 10953 10960
= 7 8715
imp 10962 89
all 10963
imp 10964 89
= 665 168
imp 10966 89
all 10967
imp 10968 89
imp 186 3937
imp 10969 10970
spec 3950 193 3951
spec 10971 8747 10972
mp 173 10973 964
= 193 8747
imp 8746 186
spec 110 193 964
spec 10976 8747 10977
subst 8750 8747 216 8749 8764
subst 8746 216 8747 10979 8766
mp 10975 10978 10980
mp 10965 10974 10981
mp 10923 10961 10982
mp 10910 10919 10983
intro 10984
gen 10985
gen 10986
mp 253 10905 10987
intro 10988
= 6607 348
imp 10990 89
all 10991
imp 10992 89
* 112 64
= 10994 69
spec 10991 64 964
* 127 6760
= 10997 1
* 238 5
* 6961 17
= 11000 8108
refl 10999
law 11002
subst 11001 238 17 964 11003
= 1 11000
spec 7469 1 7470
spec 6996 5 11006
subst 11005 10999 10994 11007 11003
subst 10998 10999 69 11004 11008
mp 10995 10996 11009
intro 11010
mp 10993 964 11011
intro 11012
gen 11013
mp 241 964 11014
intro 11015
dne 11016
intro 11017
gen 11018
gen 11019
gen 11020
mp 250 10989 11021
intro 11022
+ 8275 1
= 11024 69
imp 11025 89
all 11026
imp 11027 89
= 216 8275
imp 11029 89
all 11030
imp 11031 89
= 11024 5
imp 11033 89
all 11034
imp 11035 89
imp 11036 229
imp 11032 11037
spec 10661 8275 10662
spec 11038 59 11039
= 51 8275
imp 1313 229
spec 110 51 964
spec 11042 8275 11043
= 1 8275
refl 8275
law 11046
subst 11045 8275 51 8290 11047
mp 11041 11044 11048
mp 11032 11040 11049
= 11024 148
imp 11051 89
all 11052
imp 11053 89
imp 229 11054
imp 493 11055
= 5615 6961
imp 11057 89
all 11058
imp 11059 89
imp 108 11060
imp 359 11061
all 11062
spec 5630 5 5631
spec 11063 51 11064
spec 11056 1 11065
mp 225 11066 964
mp 229 11067 964
mp 11028 11050 11068
intro 11069
intro 11070
gen 11071
gen 11072
mp 237 11023 11073
intro 11074
imp 97 220
spec 175 0 964
spec 11076 1 11077
mp 97 11078 7748
gen 11079
mp 221 11075 11080
intro 11081
spec 3950 1 3951
spec 7742 5 11083
spec 4362 1 4363
mp 108 11085 964
mp 187 11086 964
mp 186 11084 11087
mp 204 11088 964
mp 3928 3929 11089
intro 11090
dne 11091
intro 11092
intro 11093
gen 11094
gen 11095
mp 215 11082 11096
intro 11097
mp 192 10282 964
= 562 112
imp 11100 89
all 11101
imp 11102 89
spec 11101 1 964
+ 561 5
= 11105 1
= 1 133
refl 135
law 11108
subst 11107 135 17 964 11109
subst 5915 17 135 11110 5922
= 11105 128
+ 51 3128
+ 112 193
+ 127 6
= 1 11115
= 11115 1
+ 112 216
+ 127 6263
= 11119 1
+ 51 113
+ 51 3425
= 11122 216
spec 6500 1 6501
refl 11121
law 11125
subst 11123 113 3128 11124 11126
+ 127 216
+ 51 128
= 11128 11129
spec 6512 51 6513
spec 11130 1 11131
subst 11120 11121 11113 11127 11132
= 11115 128
refl 11114
law 11135
subst 11134 193 216 8766 11136
subst 11117 11118 11113 11133 11137
subst 11116 11114 11113 11138 11136
+ 6905 1
+ 6245 5
= 11141 1
+ 6245 1
= 11143 11129
spec 8155 112 8156
spec 11144 1 11145
subst 11142 11121 11113 11127 11146
= 11105 13
refl 665
law 11149
subst 11148 283 6905 7131 11150
subst 11106 11140 11113 11147 11151
subst 11106 11113 11114 11139 11152
subst 11112 193 5 9520 11153
subst 11106 135 17 11111 11154
mp 7737 11104 11155
intro 11156
mp 11103 964 11157
intro 11158
gen 11159
mp 196 11099 11160
intro 11161
dne 11162
mp 7740 964 11163
intro 11164
= 112 1
= 112 113
= 1 7117
refl 8722
law 11169
subst 11168 8722 17 9137 11170
subst 11167 0 1 10288 11171
subst 11166 25 5 964 11172
mp 37 964 11173
intro 11174
dne 11175
mp 7740 964 11176
intro 11177
mp 192 11165 11178
intro 11179
dne 11180
mp 7740 964 11181
intro 11182
gen 11183
mp 107 964 11184
intro 11185
dne 11186
intro 11187
intro 11188
gen 11189
gen 11190
mp 211 11098 11191
intro 11192
imp 186 89
= 8 168
imp 11195 89
all 11196
imp 11197 89
imp 11194 11198
all 11199
imp 206 11200
all 11201
imp 97 89
imp 11203 10627
all 11204
ind 206
mp 97 964 7748
intro 11207
dne 11208
intro 11209
gen 11210
mp 11205 11206 11211
= 25 283
imp 11213 89
all 11214
imp 11215 89
spec 175 1 964
spec 174 17 11217
imp 10688 363
spec 11219 1 964
= 562 6
imp 11221 89
all 11222
imp 11223 89
imp 635 11224
spec 175 17 964
spec 11225 1 11226
mp 121 11227 964
subst 3947 193 5 9520 11228
mp 7740 964 11229
intro 11230
mp 272 11220 11231
mp 264 11218 11232
subst 10684 193 5 9520 11233
mp 11216 964 11234
intro 11235
gen 11236
mp 196 11099 11237
intro 11238
dne 11239
mp 11198 964 11240
intro 11241
spec 97 6 964
subst 10610 0 1 10288 11243
mp 11198 964 11244
intro 11245
mp 192 11242 11246
intro 11247
dne 11248
intro 11249
gen 11250
intro 11251
gen 11252
mp 11202 11212 11253
mp 207 11193 11254
intro 11255
= 193 0
imp 11257 89
= 6 193
imp 11259 89
all 11260
imp 11261 89
imp 11258 11262
imp 198 11263
all 11264
= 0 0
imp 11266 89
= 0 193
imp 11268 89
all 11269
imp 11270 89
imp 11267 11271
ind 198
refl 0
law 11274
mp 11266 964 11275
intro 11276
dne 11277
intro 11278
mp 11272 11273 11279
= 193 193
spec 11260 1 964
refl 193
law 11283
mp 11281 11282 11284
intro 11285
intro 11286
intro 11287
gen 11288
mp 11265 11280 11289
mp 199 11256 11290
intro 11291
mp 186 11084 964
spec 110 1 964
spec 109 5 11294
subst 4393 5 1 964 4395
mp 4840 11295 11296
mp 204 11293 11297
mp 3928 3929 11298
intro 11299
intro 11300
gen 11301
gen 11302
mp 190 11292 11303
intro 11304
nz 1
law 11306
+ 5 193
= 11308 8720
+ 1 6
= 11310 8752
= 6 0
imp 11311 11312
+ 1 168
= 11314 13
= 168 5
imp 11315 11316
all 11317
spec 46 193 964
spec 11318 0 11319
spec 11313 5 11320
+ 17 6
= 11322 1
= 1 8722
refl 8720
law 11325
subst 11324 8720 5 8726 11326
subst 8698 5 8720 11327 964
+ 17 6263
= 11329 1
+ 17 216
= 11331 8708
spec 6353 51 6354
spec 11332 1 11333
subst 11330 7596 8695 8706 11334
= 11322 25
refl 11308
law 11337
subst 11336 193 216 8766 11338
subst 11323 7595 8695 11335 11339
subst 11323 8695 7 8741 11340
subst 11323 7 8720 11328 11341
mp 11309 11321 11342
mp 11257 11307 11343
mp 89 964 11344
intro 11345
gen 11346
mp 179 964 11347
intro 11348
dne 11349
intro 11350
gen 11351
mp 182 11305 11352
intro 11353
spec 10967 1 964
+ 283 5
= 11356 193
= 1 135
refl 25
law 11359
subst 11358 25 5 964 11360
subst 4393 5 25 11361 4395
= 11356 1
+ 51 42
s 25
s 135
= 1 11366
= 11366 1
+ 42 51
+ 5 112
+ 11370 51
= 11371 1
+ 1 8699
spec 7597 17 7599
+ 1 8717
+ 5 7113
= 11376 8
refl 11375
law 11378
subst 11377 8717 8699 9132 11379
+ 11370 1
= 11381 6351
spec 22 17 3017
spec 11382 51 11383
subst 11372 11375 11373 11380 11384
subst 11372 11373 11364 11374 11385
s 42
= 1 11371
+ 42 0
s 11389
+ 11370 0
s 11391
= 11392 193
add0 42
law 11394
refl 11390
law 11396
subst 11393 11389 42 11395 11397
addS 42 0
law 11399
subst 11372 11390 11387 11398 11400
refl 11369
law 11402
subst 11388 11369 11387 11401 11403
= 11366 193
spec 3129 1 3130
refl 11365
law 11407
subst 11405 25 42 11406 11408
subst 11368 11387 11369 11404 11409
subst 11368 11369 11364 11386 11410
subst 11367 11365 11364 11411 11408
+ 6905 5
= 11413 1
+ 51 135
= 11415 216
refl 8708
law 11417
subst 11416 25 42 11406 11418
= 11140 11121
spec 8155 17 8156
spec 11420 1 11421
subst 11414 8708 11364 11419 11422
= 11356 13
refl 169
law 11425
subst 11424 168 8699 9147 11426
subst 11363 8707 11364 11423 11427
subst 11363 11364 11365 11412 11428
subst 11357 25 5 11362 11429
mp 170 11355 11430
intro 11431
mp 10969 964 11432
intro 11433
gen 11434
mp 107 964 11435
intro 11436
dne 11437
intro 11438
gen 11439
gen 11440
mp 176 11354 11441
intro 11442
spec 130 1 964
+ 113 5
= 11445 18
= 6828 113
= 3425 112
imp 11447 11448
= 3239 8
= 3238 5
imp 11450 11451
all 11452
spec 40 113 964
spec 11453 17 11454
spec 11449 5 11455
+ 3425 17
= 11457 1
+ 1 11370
+ 133 5
= 1 11460
= 11460 1
+ 17 127
+ 11463 5
= 11464 1
+ 5 3128
spec 32 112 6369
+ 17 3425
= 11468 25
refl 6351
law 11470
subst 11469 113 3128 11124 11471
+ 11463 1
+ 17 128
= 11473 11474
spec 6003 112 6004
spec 11475 1 11476
subst 11465 6351 11466 11472 11477
subst 11465 11466 11459 11467 11478
= 11460 13
spec 6500 5 6501
refl 159
law 11482
subst 11480 135 11370 11481 11483
subst 11462 11381 11459 11479 11484
subst 11461 159 11459 11485 11483
+ 3128 5
+ 5 127
+ 11488 17
= 11489 1
+ 1 135
+ 5 133
= 11492 8
refl 11491
law 11494
subst 11493 135 11370 11481 11495
+ 11488 1
= 11497 6521
spec 22 112 3017
spec 11498 5 11499
subst 11490 11491 11459 11496 11500
= 11457 42
refl 11445
law 11503
subst 11502 113 3128 11124 11504
subst 11458 11487 11459 11501 11505
subst 11458 11459 159 11486 11506
subst 11458 159 18 964 11507
mp 11446 11456 11508
mp 114 11444 11509
intro 11510
mp 132 964 11511
intro 11512
gen 11513
mp 162 964 11514
intro 11515
dne 11516
intro 11517
gen 11518
gen 11519
gen 11520
mp 167 11443 11521
intro 11522
* 364 112
+ 11524 1
= 11525 146
imp 11526 89
all 11527
imp 11528 89
* 512 127
+ 11530 1
= 11531 11524
imp 11532 89
all 11533
imp 11534 89
+ 6736 6607
+ 11524 11536
= 11537 146
spec 11533 11536 964
+ 6761 64
+ 11530 11540
= 11541 942
= 1 5884
refl 475
law 11544
subst 11543 475 127 964 11545
subst 4786 127 475 11546 4788
* 5884 5
+ 6761 11548
+ 11530 11549
* 5884 1
= 11550 11551
= 1 3425
refl 113
law 11554
subst 11553 113 17 964 11555
subst 5915 17 113 11556 5922
= 11550 1
+ 6736 6876
+ 1083 11559
+ 64 11560
* 475 113
* 5884 3425
= 1 11563
= 11563 1
+ 5 364
* 11566 3128
+ 17 512
* 11568 11488
= 11569 1
+ 64 6736
+ 1083 6876
+ 11571 11572
+ 6760 6761
* 127 512
+ 5946 11575
+ 11574 11576
= 11577 1
+ 6736 11572
+ 64 11579
+ 6761 11576
+ 6760 11581
= 11582 6779
+ 6761 5973
+ 5946 8140
= 11584 11585
spec 9191 1083 9192
spec 11586 6876 11587
refl 11580
law 11589
subst 11583 11579 11560 11588 11590
+ 11574 1
+ 6760 8140
= 11592 11593
spec 6896 6736 6897
spec 11594 11572 11595
subst 11578 11580 11561 11591 11596
* 5 3128
* 364 3128
+ 11598 11599
* 17 11488
* 512 11488
+ 11601 11602
= 11603 1
+ 11571 11599
+ 11574 11602
= 11606 11592
= 11602 1
+ 6260 11524
+ 6581 11530
= 11610 1
+ 1083 11524
+ 5946 11530
= 11613 5973
spec 6588 112 6589
refl 11612
law 11616
subst 11614 11524 6876 11615 11617
+ 1 11530
= 11610 11619
refl 11609
law 11621
subst 11620 6260 1083 6590 11622
subst 11611 11612 11572 11618 11623
* 512 8
+ 6581 6587
= 11625 11626
* 519 8
* 519 5
+ 11629 9335
= 11628 11630
all 11631
spec 74 364 964
spec 11632 1 11633
spec 11627 112 11634
subst 11608 11609 11572 11624 11635
refl 11605
law 11637
subst 11607 11599 11572 11636 11638
+ 1 11602
= 11603 11640
= 11601 1
+ 59 6736
+ 69 6761
= 11644 9011
refl 11643
law 11646
subst 11645 59 64 8200 11647
spec 6113 1 6114
spec 72 112 11649
subst 11642 11643 11571 11648 11650
refl 11600
law 11652
subst 11641 11598 11571 11651 11653
subst 11604 11605 11573 11639 11654
* 11568 1
+ 70 6587
= 11656 11657
* 135 1
+ 238 59
= 11659 11660
all 11661
spec 80 5 964
spec 11662 364 11663
spec 11658 3128 11664
subst 11570 11600 11573 11655 11665
subst 11570 11573 11561 11597 11666
* 11566 113
* 11568 3425
= 11669 11656
refl 11668
law 11671
subst 11670 113 3128 11124 11672
* 1 3425
= 11563 11674
spec 6207 5 6208
refl 11562
law 11677
subst 11675 475 11566 11676 11678
subst 11565 11668 11567 11673 11679
subst 11565 11567 11561 11667 11680
subst 11564 11562 11561 11681 11678
+ 1083 6736
+ 64 11683
+ 6876 11684
+ 5946 6761
+ 6760 11686
+ 11575 11687
= 11688 1
+ 6876 11683
+ 64 11690
+ 11575 11686
+ 6760 11692
= 11693 6779
= 11692 1
+ 6876 6736
+ 1083 11696
+ 11575 6761
+ 5946 11698
= 11699 5973
+ 11575 1
+ 1 11575
= 11701 11702
spec 15 6876 964
spec 11703 6736 11704
refl 11697
law 11706
subst 11700 11696 11559 11705 11707
+ 11575 5973
+ 5946 11701
= 11709 11710
* 364 519
+ 11712 8
+ 11712 1
+ 5 11714
= 11713 11715
all 11716
spec 34 6876 964
spec 11717 1083 11718
spec 11711 6736 11719
subst 11695 11697 11560 11708 11720
refl 11691
law 11722
subst 11694 11690 11560 11721 11723
+ 11575 6779
+ 6760 11701
= 11725 11726
spec 11717 64 11718
spec 11727 11683 11728
subst 11689 11691 11561 11724 11729
* 475 1
+ 6736 11731
+ 6876 11732
+ 11575 11549
= 11734 11701
= 11549 1
+ 64 1083
+ 6736 11737
+ 6760 5946
+ 6761 11739
= 11740 1
+ 6736 1083
+ 64 11742
+ 6761 5946
+ 6760 11744
= 11745 6779
spec 9012 1083 9013
refl 11743
law 11748
subst 11746 11742 11683 11747 11749
+ 6761 6779
= 11751 11593
spec 9191 64 9192
spec 11752 1083 11753
subst 11741 11743 11684 11750 11754
= 11549 8140
= 11548 1
* 11566 1
* 11568 5
= 11759 1
+ 59 6260
+ 69 6581
= 11762 1
+ 64 6260
+ 6760 6581
= 11765 6779
refl 11764
law 11767
subst 11766 6260 1083 6590 11768
= 11762 6594
refl 11761
law 11771
subst 11770 59 64 8200 11772
subst 11763 11764 11737 11769 11773
spec 11658 1 11664
subst 11760 11761 11737 11774 11775
= 11548 64
refl 11731
law 11778
subst 11777 475 11566 11676 11779
subst 11757 11758 11737 11776 11780
refl 11732
law 11782
subst 11756 11731 11737 11781 11783
subst 11736 11738 11684 11755 11784
refl 11733
law 11786
subst 11735 11732 11684 11785 11787
+ 1 11549
= 11550 11789
+ 11524 11732
refl 11791
law 11792
subst 11790 11524 6876 11615 11793
subst 11558 11733 11685 11788 11794
subst 11558 11685 11561 11730 11795
subst 11558 11561 11562 11682 11796
subst 11552 113 17 11557 11797
subst 11542 475 127 11547 11798
mp 11538 11539 11799
intro 11800
mp 11535 964 11801
intro 11802
gen 11803
mp 116 964 11804
intro 11805
dne 11806
mp 11529 964 11807
intro 11808
gen 11809
mp 131 964 11810
intro 11811
dne 11812
intro 11813
intro 11814
gen 11815
gen 11816
gen 11817
gen 11818
mp 158 11523 11819
intro 11820
+ 364 112
+ 11822 1
= 11823 133
imp 11824 89
all 11825
imp 11826 89
+ 512 127
+ 11828 1
= 11829 11822
imp 11830 89
all 11831
imp 11832 89
+ 11822 8
= 11834 133
spec 11831 8 964
+ 11828 18
= 11837 3128
+ 5884 1
= 11837 11839
= 11837 1
+ 112 364
+ 5 11842
+ 1 11843
+ 475 113
+ 5884 3425
= 1 11846
= 11846 1
+ 11566 3128
+ 11568 11488
= 11850 1
+ 1 11842
+ 5 11852
spec 32 11842 6369
+ 364 3128
+ 5 11855
+ 512 11488
+ 17 11857
= 11858 25
= 11857 1
+ 1 11822
+ 5 11828
= 11862 8
spec 6207 112 6208
refl 11861
law 11865
subst 11863 11822 11842 11864 11866
+ 512 8
+ 5 1144
= 11868 11869
+ 519 8
+ 5 3348
= 11871 11872
all 11873
spec 34 364 964
spec 11874 1 11875
spec 11870 112 11876
subst 11860 11861 11852 11867 11877
refl 11856
law 11879
subst 11859 11855 11852 11878 11880
+ 11568 1
+ 17 1144
= 11882 11883
spec 6003 364 6004
spec 11884 3128 11885
subst 11851 11856 11853 11881 11886
subst 11851 11853 11844 11854 11887
+ 11566 113
+ 11568 3425
= 11890 11882
refl 11889
law 11892
subst 11891 113 3128 11124 11893
+ 1 3425
= 11846 11895
refl 11845
law 11897
subst 11896 475 11566 11676 11898
subst 11848 11889 11849 11894 11899
subst 11848 11849 11844 11888 11900
subst 11847 11845 11844 11901 11898
+ 11842 13
+ 127 512
+ 11904 6054
= 11905 1
+ 1 11566
+ 112 11907
+ 5 11568
+ 127 11909
= 11910 1
+ 112 11566
+ 1 11912
+ 127 11568
+ 5 11914
= 11915 8
+ 127 25
= 11917 11474
spec 6512 5 6513
spec 11918 364 11919
refl 11913
law 11921
subst 11916 11912 11843 11920 11922
spec 6522 11566 6523
subst 11911 11913 11844 11923 11924
+ 364 13
+ 112 11926
+ 512 6054
+ 127 11928
= 11929 128
= 11928 1
+ 1 475
+ 5 5884
= 11933 8
refl 11932
law 11935
subst 11934 475 11566 11676 11936
spec 11870 5 11876
subst 11931 11932 11907 11937 11938
refl 11927
law 11940
subst 11930 11926 11907 11939 11941
+ 11904 1
+ 127 1144
= 11943 11944
+ 475 1
= 11946 6509
all 11947
spec 23 112 964
spec 11948 364 11949
spec 11945 13 11950
subst 11906 11927 11908 11942 11951
subst 11906 11908 11844 11925 11952
+ 11842 8
+ 11904 18
= 11955 11943
refl 11954
law 11957
subst 11956 8 13 6311 11958
+ 1 18
= 11837 11960
refl 11834
law 11962
subst 11961 11822 11842 11864 11963
subst 11841 11954 11903 11959 11964
subst 11841 11903 11844 11953 11965
subst 11841 11844 11845 11902 11966
subst 11840 113 17 11557 11967
subst 11838 475 127 11547 11968
mp 11835 11836 11969
intro 11970
mp 11833 964 11971
intro 11972
gen 11973
mp 116 964 11974
intro 11975
dne 11976
mp 11827 964 11977
intro 11978
gen 11979
mp 131 964 11980
intro 11981
dne 11982
intro 11983
intro 11984
gen 11985
gen 11986
gen 11987
gen 11988
mp 145 11821 11989
intro 11990
= 6520 17
spec 10881 8 964
+ 364 18
= 11994 1
= 11994 13
= 1 3238
subst 11997 3425 112 964 3432
subst 2827 112 3425 11998 2979
+ 1 11488
+ 3238 5
= 1 12001
= 12001 1
+ 3639 5
= 12004 1
+ 5 4820
spec 32 127 6369
+ 17 475
= 12008 25
spec 6276 1 6277
refl 6521
law 12011
subst 12009 128 4820 12010 12012
+ 3639 1
+ 17 3322
= 12014 12015
spec 6003 127 6004
spec 12016 1 12017
subst 12005 6521 12006 12013 12018
subst 12005 12006 12000 12007 12019
= 12001 13
spec 6276 5 6277
refl 6828
law 12023
subst 12021 3425 11488 12022 12024
subst 12003 11497 12000 12020 12025
subst 12002 6828 12000 12026 12024
+ 127 13
+ 364 6054
= 12029 1
+ 5 3238
= 12031 8
refl 11895
law 12033
subst 12032 3425 11488 12022 12034
all 11870
spec 34 127 964
spec 12036 1 12037
spec 6511 5 12038
subst 12030 11895 12000 12035 12039
= 11994 3322
refl 6520
law 12042
subst 12041 8 13 6311 12043
subst 11995 12028 12000 12040 12044
subst 11995 12000 6828 12027 12045
subst 11996 3425 112 11999 12046
subst 11995 113 17 11557 12047
mp 11992 11993 12048
intro 12049
mp 10883 964 12050
intro 12051
gen 12052
mp 116 964 12053
intro 12054
dne 12055
mp 5540 964 12056
intro 12057
gen 12058
mp 116 964 12059
intro 12060
dne 12061
intro 12062
intro 12063
gen 12064
gen 12065
gen 12066
mp 126 11991 12067
intro 12068
= 8720 1
spec 106 0 964
= 8722 1
subst 12072 5 1 964 8726
mp 12070 12071 12073
intro 12074
intro 12075
gen 12076
gen 12077
mp 111 12069 12078
intro 12079
= 8747 193
spec 100 51 964
= 1 6
subst 12083 193 216 8766 11284
subst 8751 216 193 12084 8749
mp 12081 12082 12085
intro 12086
gen 12087
mp 103 12080 12088
intro 12089
spec 95 1 964
spec 3 1 964
mp 3 12091 12092
intro 12093
gen 12094
mp 98 12090 12095
intro 12096
= 8752 1
spec 90 0 964
mp 12098 12099 8756
intro 12100
gen 12101
mp 93 12097 12102
intro 12103
* 69 193
* 5 193
* 17 12106
= 12105 12107
imp 84 12108
all 12109
* 59 0
* 1 0
* 5 12112
= 12111 12113
ind 84
* 69 0
= 12116 1
* 5 0
* 17 0
= 12119 70
= 1 12118
mul0 1
law 12122
refl 12112
law 12124
subst 12121 12112 0 12123 12125
refl 12118
law 12127
subst 12120 0 12112 12126 12128
= 1 12119
mul0 5
law 12131
subst 12130 12118 0 12132 12128
subst 1429 12118 12113 12129 12133
mul0 59
law 12135
subst 12117 0 12113 12134 12136
mp 12114 12115 12137
* 348 6
= 12139 1
+ 82 69
* 348 5
+ 12142 348
= 12143 1
+ 83 69
+ 9442 348
= 12146 1
+ 59 5
* 17 12148
+ 69 17
* 112 12150
= 12151 238
* 17 6
= 1 12153
mulS 5 1
law 12155
refl 12106
law 12157
subst 12154 12106 12148 12156 12158
refl 12149
law 12160
subst 12152 12148 12106 12159 12161
= 1 12151
+ 69 1
* 112 12164
+ 9442 238
= 12165 12166
spec 6964 59 6965
spec 12167 5 12168
subst 12163 12149 12145 12169 12161
subst 12147 12149 12107 12162 12170
= 12143 8500
refl 12141
law 12173
subst 12172 82 83 964 12174
subst 12144 12145 12107 12171 12175
mulS 69 1
law 12177
subst 12140 12141 12107 12176 12178
intro 12179
gen 12180
mp 12110 12138 12181
gen 12182
gen 12183
mp 87 12104 12184
intro 12185
+ 112 17
* 12187 5
= 12188 1
* 1 18
* 5 12187
= 12191 1
+ 8108 64
+ 6736 6760
= 12194 1
+ 70 64
+ 148 6760
+ 148 1
= 12197 12198
spec 66 1 964
spec 65 5 12200
refl 12196
law 12202
subst 12199 64 59 12201 12203
+ 1 6760
= 12194 12205
spec 65 17 12200
refl 12193
law 12208
subst 12206 8108 70 12207 12209
subst 12195 12196 77 12204 12210
* 5 113
+ 6736 59
= 12212 12213
spec 73 17 6150
spec 12214 5 12215
subst 12192 12193 77 12211 12216
* 12187 1
* 1 12187
= 12218 12219
spec 66 18 964
spec 12220 1 12221
subst 12189 12190 77 12217 12222
gen 12223
gen 12224
gen 12225
mp 81 12186 12226
intro 12227
* 17 11308
* 17 193
+ 69 12230
= 12229 12231
imp 72 12232
all 12233
* 5 8752
+ 59 12118
= 12235 12236
ind 72
* 17 8720
= 12239 1
= 69 1
+ 59 0
+ 69 0
= 12243 12164
refl 12242
law 12245
subst 12244 0 12118 12133 12246
= 1 12243
add0 59
law 12249
subst 12248 12242 59 12250 12246
subst 12241 12242 12236 12247 12251
= 12239 70
refl 12235
law 12254
subst 12253 8752 1 8756 12255
subst 12240 59 12236 12252 12256
mp 12237 12238 12257
* 112 11322
= 12259 1
* 17 9
s 18
* 112 12262
= 12263 1
+ 68 17
* 112 18
+ 12266 112
= 12267 1
+ 71 17
+ 348 148
+ 12270 112
= 12271 1
+ 70 17
+ 69 12273
+ 148 112
+ 348 12275
+ 348 1
= 12276 12277
* 112 6
= 1 12279
mulS 17 1
law 12281
refl 12230
law 12283
subst 12280 12230 12273 12282 12284
refl 12274
law 12286
subst 12278 12273 12230 12285 12287
+ 12270 1
+ 348 12198
= 12289 12290
+ 6731 5
+ 12292 1
+ 6731 8
= 12293 12294
all 12295
spec 23 69 964
spec 12296 70 12297
spec 12291 17 12298
subst 12272 12274 12231 12288 12299
= 12267 3128
refl 12265
law 12302
subst 12301 68 71 964 12303
subst 12268 12269 12231 12300 12304
mulS 17 8
law 12306
subst 12264 12265 12231 12305 12307
= 12259 238
addS 5 1
law 12310
refl 12229
law 12312
subst 12309 11308 9 12311 12313
subst 12260 12261 12231 12308 12314
intro 12315
gen 12316
mp 12234 12258 12317
gen 12318
gen 12319
mp 75 12228 12320
intro 12321
= 12106 10308
imp 65 12323
all 12324
= 12112 48
ind 65
= 12118 1
* 0 5
= 1 12329
spec 49 1 964
refl 48
law 12332
subst 12330 48 0 12331 12333
subst 12328 0 48 12334 12123
mp 12326 12327 12335
= 12153 1
= 12150 1
+ 64 5
* 6 17
= 1 12340
spec 62 1 964
spec 61 5 12342
refl 10308
law 12344
subst 12341 10308 12339 12343 12345
= 12150 42
refl 12148
law 12348
subst 12347 59 64 964 12349
subst 12338 12339 10308 12346 12350
subst 12337 12148 10308 12351 12156
intro 12352
gen 12353
mp 12325 12336 12354
gen 12355
mp 67 12322 12356
intro 12357
* 6 193
+ 12106 193
= 12359 12360
imp 61 12361
all 12362
+ 12112 0
= 10432 12364
ind 61
= 10436 1
+ 12118 0
= 1 12368
add0 12112
law 12370
refl 12364
law 12372
subst 12369 12364 12112 12371 12373
subst 1429 12112 12364 12374 12126
subst 12367 0 12364 12375 10440
mp 12365 12366 12376
* 168 6
= 12378 1
+ 8976 168
= 12380 1
+ 60 6
+ 69 5
+ 12383 168
= 12384 1
+ 60 5
s 12386
+ 12383 17
s 12388
= 12389 1
+ 12148 1
s 12391
+ 12150 5
s 12393
= 12394 1
+ 12148 193
+ 12150 6
= 12397 11310
refl 12396
law 12399
subst 12398 12148 12106 12159 12400
= 1 12397
addS 12148 1
law 12403
subst 12402 12396 12392 12404 12400
subst 12395 12396 12360 12401 12405
= 12389 193
+ 12383 1
+ 12164 5
= 12408 12409
+ 445 1
+ 12277 5
= 12411 12412
all 12413
spec 29 59 964
spec 12414 1 12415
spec 12410 5 12416
refl 12387
law 12418
subst 12407 12386 12391 12417 12419
subst 12390 12392 12360 12406 12420
addS 60 5
law 12422
subst 12385 12387 12360 12421 12423
= 12380 11314
subst 12425 58 60 964 10564
subst 12381 12382 12360 12424 12426
mulS 6 1
law 12428
subst 12379 10562 12360 12427 12429
intro 12430
gen 12431
mp 12363 12377 12432
gen 12433
mp 63 12358 12434
intro 12435
* 51 193
= 12437 193
imp 56 12438
all 12439
* 51 0
= 12441 0
ind 56
mul0 51
law 12444
mp 12442 12443 12445
* 51 6
= 12447 1
+ 55 51
+ 6570 51
= 12450 1
+ 55 0
s 12452
+ 6570 0
s 12454
= 12455 1
s 55
s 6570
= 12458 193
refl 12457
law 12460
subst 12459 55 1 964 12461
= 12455 193
add0 55
law 12464
refl 12453
law 12466
subst 12463 12452 55 12465 12467
subst 12456 12457 193 12462 12468
addS 55 0
law 12470
subst 12451 12453 193 12469 12471
mulS 51 1
law 12473
subst 12448 12449 193 12472 12474
intro 12475
gen 12476
mp 12440 12446 12477
mp 57 12436 12478
intro 12479
= 6096 1
+ 12112 1
+ 12118 5
= 12483 1
= 12483 13
refl 12482
law 12486
subst 12485 12112 0 12123 12487
subst 12484 2 1 12092 12488
mulS 1 0
law 12490
subst 12481 12482 1 12489 12491
gen 12492
mp 54 12480 12493
intro 12494
* 0 193
= 12496 0
imp 49 12497
all 12498
* 0 0
= 12500 0
ind 49
mul0 0
law 12503
mp 12501 12502 12504
* 0 6
= 12506 1
+ 48 0
+ 12329 0
= 12509 1
add0 48
law 12511
subst 12510 48 0 964 12512
mulS 0 1
law 12514
subst 12507 12508 0 12513 12515
intro 12516
gen 12517
mp 12499 12505 12518
mp 50 12495 12519
intro 12520
= 113 25
imp 12522 4817
= 128 8
= 127 5
imp 12524 12525
all 12526
spec 40 17 964
spec 12527 5 12528
spec 12523 1 12529
= 135 1
= 11370 1
spec 14 5 8748
subst 12532 13 8 12533 964
subst 12531 42 8 12534 11406
mp 36 12530 12535
intro 12536
gen 12537
gen 12538
gen 12539
mp 47 12521 12540
intro 12541
+ 17 193
= 12543 11308
imp 12544 37
imp 38 12545
all 12546
= 8720 8752
imp 12548 104
ind 38
subst 12072 8752 1 8756 964
subst 4359 8720 1 12551 11327
intro 12552
mp 12549 12550 12553
= 11365 9
inj 25 8
law 12556
+ 112 6
= 12558 1
subst 12559 11308 9 12311 964
= 1 12558
addS 17 1
law 12562
refl 12543
law 12564
subst 12561 12543 11365 12563 12565
subst 11368 12543 9 12560 12566
mp 12555 12557 12567
mp 36 964 12568
intro 12569
intro 12570
gen 12571
mp 12547 12554 12572
gen 12573
gen 12574
mp 41 12542 12575
intro 12576
+ 112 18
= 12578 1
+ 12187 5
= 12580 1
+ 6054 1
+ 17 112
+ 12583 1
= 12584 6806
spec 6003 17 6004
spec 12585 1 12586
= 12580 13
spec 3129 5 3130
refl 19
law 12590
subst 12588 18 6054 12589 12591
subst 12581 12582 31 12587 12592
= 1 12580
+ 12187 1
= 12595 6805
spec 6830 5 6831
spec 12596 1 12597
subst 12594 19 20 12598 12591
subst 12579 19 31 12593 12599
gen 12600
gen 12601
gen 12602
mp 35 12577 12603
intro 12604
+ 17 13
+ 135 17
= 1 12607
spec 6830 1 6831
spec 6002 5 12609
refl 26
law 12611
subst 12608 26 12606 12610 12612
= 12578 113
refl 20
law 12615
subst 12614 8 13 6311 12616
subst 12579 12606 26 12613 12617
subst 12581 20 26 12618 12598
gen 12619
gen 12620
gen 12621
mp 30 12605 12622
intro 12623
+ 18 193
+ 17 11308
= 12625 12626
imp 21 12627
all 12628
+ 8 0
+ 5 8752
= 12630 12631
ind 21
+ 18 0
= 12634 1
= 18 25
= 1 8720
refl 8752
law 12638
subst 12637 8752 1 8756 12639
refl 8
law 12641
subst 12636 1 8752 12640 12642
add0 8
law 12644
subst 12635 8 12631 12643 12645
mp 12632 12633 12646
+ 12187 6
= 12648 1
s 19
s 12580
= 12651 1
s 20
s 12578
= 12654 1
+ 17 9
+ 112 12262
= 12657 113
= 1 11322
subst 12659 11308 9 12311 11338
refl 12656
law 12661
subst 12658 9 11308 12660 12662
= 1 12657
addS 17 8
law 12665
subst 12664 12656 12653 12666 12662
subst 12655 12656 12626 12663 12667
= 12651 193
refl 12650
law 12670
subst 12669 19 20 964 12671
subst 12652 12653 12626 12668 12672
addS 18 1
law 12674
subst 12649 12650 12626 12673 12675
intro 12676
gen 12677
mp 12629 12647 12678
gen 12679
gen 12680
mp 24 12624 12681
intro 12682
= 11308 8690
imp 14 12684
all 12685
= 8752 2
ind 14
+ 0 5
= 1 12689
refl 2
law 12691
subst 12690 2 1 12092 12692
subst 12070 1 2 12693 8756
mp 12687 12688 12694
= 12262 1
s 13
= 1 8693
spec 11 1 964
spec 10 5 12699
subst 12698 8690 12697 12700 8768
= 12262 193
refl 9
law 12703
subst 12702 8 13 964 12704
subst 12696 12697 8690 12701 12705
subst 11323 9 8690 12706 12311
intro 12707
gen 12708
mp 12686 12695 12709
gen 12710
mp 16 12683 12711
intro 12712
+ 6 193
s 11308
= 12714 12715
imp 10 12716
all 12717
+ 193 0
= 12719 8753
ind 10
+ 6 0
= 12722 1
subst 11259 1 8752 12640 11284
add0 193
law 12725
subst 12723 193 8753 12724 12726
mp 12720 12721 12727
+ 168 6
= 12729 1
s 7
s 8696
= 12732 1
s 9
s 12262
= 12735 193
refl 12734
law 12737
subst 12736 9 11308 12660 12738
= 12732 193
refl 12731
law 12741
subst 12740 7 9 964 12742
subst 12733 12734 12715 12739 12743
addS 6 1
law 12745
subst 12730 12731 12715 12744 12746
intro 12747
gen 12748
mp 12718 12728 12749
gen 12750
mp 12 12713 12751
intro 12752
+ 0 193
= 12754 193
imp 3 12755
all 12756
+ 0 0
= 12758 0
ind 3
add0 0
law 12761
mp 12759 12760 12762
+ 0 6
= 12764 1
s 2
s 12689
= 12767 193
refl 12766
law 12769
subst 12768 2 1 964 12770
addS 0 1
law 12772
subst 12765 12766 193 12771 12773
intro 12774
gen 12775
mp 12757 12763 12776
mp 4 12753 12777"
open PalAppendKernel.ReplayBlock
theorem goalOk : allowed PalAppendKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take PalAppendKernel.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take PalAppendKernel.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take PalAppendKernel.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take PalAppendKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take PalAppendKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take PalAppendKernel.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take PalAppendKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take PalAppendKernel.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take PalAppendKernel.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done PalAppendKernel.Theory.pa target part8.rest := by decide +kernel
theorem verified : PalAppendKernel.accept PalAppendKernel.Theory.pa target certificate := 
  finish PalAppendKernel.Theory.pa target certificate goalOk
    (link PalAppendKernel.Theory.pa target (start certificate) 23 result0
    (link PalAppendKernel.Theory.pa target part0.rest 14 result1
    (link PalAppendKernel.Theory.pa target part1.rest 5 result2
    (link PalAppendKernel.Theory.pa target part2.rest 2 result3
    (link PalAppendKernel.Theory.pa target part3.rest 2 result4
    (link PalAppendKernel.Theory.pa target part4.rest 1 result5
    (link PalAppendKernel.Theory.pa target part5.rest 5 result6
    (link PalAppendKernel.Theory.pa target part6.rest 5 result7
    (link PalAppendKernel.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (n9 = (n10 + (n11 * n8)))))))))))))))))))))) → False)) → False) :=
  PalAppendKernel.export_negative verified PalAppendKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) → (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7)))))))))))))))) → (n9 = (n10 + (n11 * n8))))))))))))))))))))))) :=
  PalAppendKernel.export_correct verified PalAppendKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end PalAppendReplay

-- PalAppendPA's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace PalAppendReplay
open PalAppendKernel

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

end PalAppendReplay
