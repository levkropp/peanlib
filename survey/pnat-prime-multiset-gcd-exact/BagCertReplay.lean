-- Self-contained BagCertKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace BagCertKernel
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

end BagCertKernel



namespace BagCertKernel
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

end BagCertKernel



namespace BagCertKernel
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

end BagCertKernel



namespace BagCertKernel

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

end BagCertKernel



namespace BagCertKernel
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

end BagCertKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace BagCertKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``BagCertKernel.Term.var
  | "z" => some ``BagCertKernel.Term.zero
  | "s" => some ``BagCertKernel.Term.succ
  | "+" => some ``BagCertKernel.Term.add
  | "*" => some ``BagCertKernel.Term.mul
  | "bot" => some ``BagCertKernel.Form.bot
  | "=" => some ``BagCertKernel.Form.eq
  | "in" => some ``BagCertKernel.Form.mem
  | "imp" => some ``BagCertKernel.Form.imp
  | "all" => some ``BagCertKernel.Form.allN
  | "allS" => some ``BagCertKernel.Form.allS
  | "refl" => some ``BagCertKernel.Law.refl
  | "inj" => some ``BagCertKernel.Law.injective
  | "nz" => some ``BagCertKernel.Law.nonzero
  | "add0" => some ``BagCertKernel.Law.addZero
  | "addS" => some ``BagCertKernel.Law.addSucc
  | "mul0" => some ``BagCertKernel.Law.mulZero
  | "mulS" => some ``BagCertKernel.Law.mulSucc
  | "?" => some ``BagCertKernel.Proof.hole
  | "hyp" => some ``BagCertKernel.Proof.hyp
  | "law" => some ``BagCertKernel.Proof.law
  | "intro" => some ``BagCertKernel.Proof.intro
  | "mp" => some ``BagCertKernel.Proof.app
  | "dne" => some ``BagCertKernel.Proof.dne
  | "gen" => some ``BagCertKernel.Proof.genN
  | "genS" => some ``BagCertKernel.Proof.genS
  | "spec" => some ``BagCertKernel.Proof.specN
  | "specS" => some ``BagCertKernel.Proof.specS
  | "subst" => some ``BagCertKernel.Proof.subst
  | "ind" => some ``BagCertKernel.Proof.ind
  | "comp" => some ``BagCertKernel.Proof.comp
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

end BagCertKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace BagCertKernel.ReplayBlock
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

end BagCertKernel.ReplayBlock


namespace BagCertReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : BagCertKernel.Form :=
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
= 3 26
imp 82 10
all 83
imp 84 10
v n13
* 1 86
s 87
= 25 88
imp 89 10
all 90
imp 91 10
v n14
* 2 88
+ 94 14
= 93 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 92 100
imp 101 10
v n11
* 1 103
s 104
= 32 105
imp 106 10
all 107
imp 108 10
v n12
* 2 105
+ 111 6
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
+ 6 14
s 120
+ 121 2
s 1
* 123 103
s 124
= 122 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 120
= 110 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
imp 119 138
imp 102 139
imp 85 140
all 141
all 142
all 143
v n9
* 1 145
s 146
= 25 147
imp 148 10
all 149
imp 150 10
v n10
* 2 147
+ 153 14
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 151 159
imp 160 10
* 1 33
s 162
= 32 163
imp 164 10
all 165
imp 166 10
* 2 163
+ 168 6
= 40 169
imp 170 10
all 171
imp 172 10
imp 173 10
imp 167 174
imp 175 10
* 123 33
s 177
= 122 178
imp 179 10
all 180
imp 181 10
* 2 178
+ 183 120
= 40 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 182 189
imp 190 10
imp 176 191
imp 161 192
imp 85 193
all 194
all 195
all 196
z
s 198
+ 199 2
* 199 40
s 201
= 200 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 198
= 145 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 199 4
s 216
= 200 217
imp 218 10
all 219
imp 220 10
v n5
* 2 217
+ 223 198
= 222 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 221 229
imp 230 10
= 32 147
imp 232 10
all 233
imp 234 10
+ 153 6
= 152 236
imp 237 10
all 238
imp 239 10
imp 240 10
imp 235 241
imp 242 10
= 14 4
+ 2 0
= 6 245
imp 244 246
imp 244 10
= 6 2
imp 248 249
imp 250 10
imp 247 251
imp 252 10
imp 243 253
imp 102 254
imp 85 255
all 256
all 257
all 258
+ 0 2
= 260 26
imp 261 10
all 262
imp 263 10
= 25 163
imp 265 10
all 266
imp 267 10
+ 168 14
= 40 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 268 274
imp 275 10
= 260 222
imp 277 10
all 278
imp 279 10
= 2 6
imp 280 281
s 222
+ 283 2
= 284 0
imp 285 10
all 286
imp 287 10
+ 6 0
= 2 289
imp 288 290
imp 291 10
imp 282 292
imp 293 10
imp 119 294
imp 276 295
imp 264 296
all 297
all 298
all 299
imp 259 300
imp 231 301
imp 215 302
imp 197 303
imp 144 304
all 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
all 315
= 3 4
imp 317 10
all 318
imp 319 10
* 1 222
s 321
= 32 322
imp 323 10
all 324
imp 325 10
* 2 322
+ 327 6
= 26 328
imp 329 10
all 330
imp 331 10
imp 332 10
imp 326 333
imp 334 10
* 123 222
s 336
= 122 337
imp 338 10
all 339
imp 340 10
* 2 337
+ 342 120
= 26 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 341 348
imp 349 10
imp 335 350
imp 276 351
imp 320 352
all 353
all 354
all 355
* 199 14
s 357
= 200 358
imp 359 10
all 360
imp 361 10
* 2 358
+ 363 198
= 0 364
imp 365 10
all 366
imp 367 10
imp 368 10
imp 362 369
imp 370 10
= 32 14
imp 372 10
all 373
imp 374 10
* 31 222
s 376
= 200 377
imp 378 10
all 379
imp 380 10
* 2 377
+ 382 198
= 26 383
imp 384 10
all 385
imp 386 10
imp 387 10
imp 381 388
imp 389 10
imp 375 390
all 391
+ 14 2
= 393 0
imp 394 10
all 395
imp 396 10
* 24 4
s 398
= 32 399
imp 400 10
all 401
imp 402 10
* 2 399
+ 404 6
= 222 405
imp 406 10
all 407
imp 408 10
imp 409 10
imp 403 410
imp 411 10
= 2 198
imp 412 413
imp 397 414
all 415
all 416
imp 392 417
imp 371 418
imp 356 419
all 420
all 421
all 422
all 423
all 424
imp 425 10
imp 316 426
imp 427 10
imp 428 10
imp 81 429
imp 430 10
= 25 0
imp 432 10
all 433
imp 434 10
* 24 26
s 436
= 32 437
imp 438 10
all 439
imp 440 10
* 2 437
+ 442 6
= 33 443
imp 444 10
all 445
imp 446 10
imp 447 10
imp 441 448
imp 449 10
+ 6 2
= 451 199
imp 452 10
all 453
imp 454 10
imp 450 455
imp 435 456
all 457
all 458
= 451 14
imp 460 10
all 461
imp 462 10
imp 412 463
imp 397 464
all 465
all 466
imp 459 467
imp 371 468
imp 356 469
all 470
all 471
all 472
all 473
all 474
s 199
+ 476 2
= 477 377
imp 478 10
all 479
imp 480 10
+ 382 199
= 26 482
imp 483 10
all 484
imp 485 10
imp 486 10
imp 481 487
imp 488 10
imp 489 10
imp 490 390
imp 375 491
all 492
= 32 0
imp 494 10
all 495
imp 496 10
* 31 33
s 498
= 477 499
imp 500 10
all 501
imp 502 10
* 2 499
+ 504 199
= 40 505
imp 506 10
all 507
imp 508 10
imp 509 10
imp 503 510
imp 511 10
imp 497 512
all 513
imp 281 514
imp 514 281
imp 516 10
imp 515 517
imp 518 10
= 200 499
imp 520 10
all 521
imp 522 10
+ 504 198
= 40 524
imp 525 10
all 526
imp 527 10
imp 528 10
imp 523 529
imp 530 10
imp 497 531
all 532
imp 413 533
imp 533 413
imp 535 10
imp 534 536
imp 537 10
imp 538 10
imp 519 539
imp 540 10
imp 412 541
imp 397 542
all 543
all 544
imp 493 545
imp 459 546
imp 371 547
imp 356 548
all 549
all 550
all 551
all 552
all 553
= 25 105
imp 555 10
all 556
imp 557 10
+ 111 14
= 110 559
imp 560 10
all 561
imp 562 10
imp 563 10
imp 558 564
imp 565 10
* 123 145
s 567
= 122 568
imp 569 10
all 570
imp 571 10
* 2 568
+ 573 120
= 152 574
imp 575 10
all 576
imp 577 10
imp 578 10
imp 572 579
imp 580 10
imp 243 581
imp 566 582
imp 320 583
all 584
all 585
all 586
* 199 26
s 588
= 200 589
imp 590 10
all 591
imp 592 10
* 2 589
+ 594 198
= 33 595
imp 596 10
all 597
imp 598 10
imp 599 10
imp 593 600
imp 601 10
imp 176 452
imp 566 603
imp 320 604
all 605
all 606
all 607
= 260 4
imp 609 10
all 610
imp 611 10
imp 335 460
imp 161 613
imp 612 614
all 615
all 616
all 617
imp 608 618
imp 371 619
imp 602 620
imp 356 621
imp 587 622
all 623
all 624
all 625
all 626
all 627
all 628
all 629
all 630
all 631
imp 632 10
imp 554 633
imp 634 10
imp 635 10
imp 475 636
imp 637 10
imp 638 10
imp 81 639
imp 640 10
imp 641 10
imp 431 642
imp 643 10"
noncomputable def certificate : BagCertKernel.Proof :=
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
= 341 6
imp 342 89
all 343
imp 344 89
all 345
= 264 17
imp 347 89
all 348
imp 349 89
imp 350 89
imp 263 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
all 357
imp 301 292
all 359
all 360
all 361
all 362
imp 292 89
all 364
imp 365 89
all 366
all 367
all 368
= 341 17
imp 370 89
all 371
imp 372 89
= 341 5
imp 374 89
all 375
imp 376 89
= 341 69
imp 378 89
all 379
imp 380 89
imp 377 381
imp 373 382
all 383
all 384
* 112 1
= 386 17
imp 387 89
all 388
imp 389 89
= 386 69
imp 391 89
all 392
imp 393 89
imp 390 394
all 395
all 396
all 397
imp 173 108
all 399
all 400
= 25 69
imp 402 89
all 403
imp 404 89
imp 377 405
all 406
all 407
= 8 112
imp 409 89
all 410
imp 411 89
= 59 17
imp 413 89
all 414
imp 415 89
imp 412 416
imp 377 417
all 418
imp 121 89
imp 419 420
imp 421 89
imp 422 89
imp 377 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
imp 377 197
all 431
* 5 5
* 5 433
s 434
= 58 435
imp 436 89
all 437
imp 438 89
imp 377 439
all 440
* 112 17
* 442 59
* 148 70
= 443 444
all 445
all 446
all 447
all 448
= 341 127
imp 450 89
all 451
imp 452 89
= 8 127
imp 454 89
all 455
imp 456 89
= 59 225
imp 458 89
all 459
imp 460 89
imp 457 461
imp 377 462
all 463
= 25 112
imp 465 89
all 466
imp 467 89
* 168 225
s 469
* 470 5
* 246 225
s 472
* 473 1
s 474
= 471 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 219 482
imp 468 483
imp 464 484
imp 453 485
all 486
all 487
all 488
all 489
s 70
* 5 491
+ 492 1
* 17 493
s 494
s 69
* 496 491
= 495 497
all 498
all 499
all 500
= 59 112
imp 502 89
all 503
imp 504 89
imp 204 505
imp 377 506
all 507
= 7 112
imp 509 89
all 510
imp 511 89
* 6 127
s 513
* 514 1
* 308 17
s 516
= 515 517
imp 518 89
all 519
imp 520 89
imp 512 521
all 522
imp 523 89
all 524
imp 525 89
imp 508 526
imp 373 527
all 528
all 529
s 251
+ 442 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 246
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
* 308 1
= 544 5
imp 545 89
all 546
imp 547 89
+ 225 5
= 549 314
imp 550 89
all 551
imp 552 89
imp 553 89
imp 312 554
imp 555 89
imp 548 556
imp 321 557
all 558
all 559
all 560
all 561
all 562
= 341 112
imp 564 89
all 565
imp 566 89
= 59 127
imp 568 89
all 569
imp 570 89
imp 412 571
imp 377 572
all 573
= 5 314
imp 575 89
all 576
imp 577 89
imp 578 89
imp 312 579
imp 580 89
= 169 225
imp 582 89
all 583
imp 584 89
v n6
* 168 586
s 587
= 7 588
imp 589 89
all 590
imp 591 89
v n7
* 1 588
+ 594 5
= 593 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 592 600
imp 601 89
= 112 595
imp 603 89
all 604
imp 605 89
imp 606 89
imp 592 607
imp 608 89
imp 602 609
imp 585 610
all 611
all 612
imp 613 89
imp 581 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 412 619
imp 574 620
imp 567 621
all 622
all 623
all 624
all 625
imp 292 457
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
imp 602 650
imp 585 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 419 658
imp 377 659
all 660
all 661
all 662
all 663
+ 246 1
s 231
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
= 169 586
imp 680 89
all 681
imp 682 89
* 168 593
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
imp 699 292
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
= 665 690
imp 717 89
all 718
imp 719 89
v n11
* 246 721
s 722
= 169 723
imp 724 89
all 725
imp 726 89
v n12
* 1 723
+ 729 17
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
v n9
* 246 738
s 739
= 7 740
imp 741 89
all 742
imp 743 89
v n10
* 1 740
+ 746 5
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 744 752
imp 753 89
+ 5 17
s 755
+ 756 1
s 246
* 758 738
s 759
= 757 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 755
= 745 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
imp 754 773
imp 737 774
imp 720 775
all 776
all 777
all 778
= 224 225
imp 780 89
all 781
imp 782 89
* 223 690
s 784
= 665 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 112
= 738 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
* 223 586
s 799
= 169 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 17
= 593 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
s 223
* 814 586
s 815
= 7 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 5
= 593 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
= 1 755
imp 829 830
imp 813 831
imp 798 832
imp 783 833
imp 779 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
= 665 127
imp 845 89
all 846
imp 847 89
* 246 593
s 849
= 169 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 17
= 690 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
= 7 473
imp 864 89
all 865
imp 866 89
* 1 473
+ 868 5
= 586 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 758 225
s 877
= 757 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 755
= 586 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
imp 876 891
imp 863 892
imp 848 893
all 894
all 895
all 896
* 51 17
s 898
= 341 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 0
= 112 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
= 169 112
imp 913 89
all 914
imp 915 89
= 8 51
imp 917 89
all 918
imp 919 89
imp 602 920
imp 916 921
all 922
all 923
= 225 643
imp 925 89
all 926
imp 927 89
imp 928 89
imp 641 929
imp 930 89
imp 931 204
imp 468 932
all 933
all 934
imp 924 935
imp 912 936
imp 897 937
all 938
all 939
all 940
all 941
all 942
s 51
+ 944 1
* 6 225
s 946
= 945 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 51
= 586 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
imp 960 89
= 341 947
imp 962 89
all 963
imp 964 89
+ 952 0
= 586 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 961 973
imp 219 974
all 975
= 1 5
* 6 593
s 978
= 945 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 51
= 690 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
imp 512 992
all 993
imp 977 994
imp 994 977
imp 996 89
imp 995 997
imp 998 89
= 341 979
imp 1000 89
all 1001
imp 1002 89
+ 984 0
= 690 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 512 1011
all 1012
imp 191 1013
imp 1013 191
imp 1015 89
imp 1014 1016
imp 1017 89
imp 1018 89
imp 999 1019
imp 1020 89
imp 931 1021
imp 468 1022
all 1023
all 1024
imp 976 1025
imp 924 1026
imp 912 1027
imp 897 1028
all 1029
all 1030
all 1031
all 1032
all 1033
imp 848 775
all 1035
all 1036
all 1037
* 51 586
s 1039
= 341 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 0
= 593 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
= 7 850
imp 1054 89
all 1055
imp 1056 89
+ 855 5
= 690 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
imp 1065 917
imp 737 1066
imp 848 1067
all 1068
all 1069
all 1070
= 113 127
imp 1072 89
all 1073
imp 1074 89
= 169 740
imp 1076 89
all 1077
imp 1078 89
+ 746 17
= 745 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 876 201
imp 1087 1088
imp 1075 1089
all 1090
all 1091
all 1092
imp 1071 1093
imp 912 1094
imp 1053 1095
imp 897 1096
imp 1038 1097
all 1098
all 1099
all 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
imp 1107 89
imp 1034 1108
imp 1109 89
imp 1110 89
imp 943 1111
imp 1112 89
imp 1113 89
imp 716 1114
imp 1115 89
= 665 586
imp 1117 89
all 1118
imp 1119 89
v n13
* 246 1121
s 1122
= 169 1123
imp 1124 89
all 1125
imp 1126 89
v n14
* 1 1123
+ 1129 17
= 1128 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1127 1135
imp 1136 89
= 7 723
imp 1138 89
all 1139
imp 1140 89
+ 729 5
= 728 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
* 758 721
s 1150
= 757 1151
imp 1152 89
all 1153
imp 1154 89
* 1 1151
+ 1156 755
= 728 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1155 1162
imp 1163 89
imp 1149 1164
imp 1137 1165
imp 1120 1166
all 1167
all 1168
all 1169
* 758 593
s 1171
= 757 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 755
= 690 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1065 1185
imp 1087 1186
imp 1120 1187
all 1188
all 1189
all 1190
* 51 690
s 1192
= 341 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 0
= 738 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
* 51 127
s 1207
= 341 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 0
= 225 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
= 17 127
+ 1 112
= 5 1223
imp 1222 1224
imp 1222 89
imp 1226 104
imp 1227 89
imp 1225 1228
imp 1229 89
imp 754 1230
imp 1137 1231
imp 1120 1232
all 1233
all 1234
all 1235
= 113 586
imp 1237 89
all 1238
imp 1239 89
= 113 225
imp 1241 89
all 1242
imp 1243 89
imp 1244 977
+ 226 1
= 1246 112
imp 1247 89
all 1248
imp 1249 89
+ 5 112
= 1 1251
imp 1250 1252
imp 1253 89
imp 1245 1254
imp 1255 89
imp 1149 1256
imp 863 1257
imp 1240 1258
all 1259
all 1260
all 1261
imp 1236 1262
imp 1221 1263
imp 1206 1264
imp 1191 1265
imp 1170 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
all 1273
all 1274
all 1275
all 1276
all 1277
imp 219 973
all 1279
imp 931 191
imp 468 1281
all 1282
all 1283
imp 1280 1284
imp 912 1285
imp 897 1286
all 1287
all 1288
all 1289
all 1290
all 1291
imp 1292 89
imp 1278 1293
imp 1294 89
imp 1295 89
imp 716 1296
imp 1297 89
hyp
mp 716 1299 1299
= 169 1172
imp 1301 89
all 1302
imp 1303 89
+ 1177 17
= 690 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1304 1310
imp 1311 89
= 7 1151
imp 1313 89
all 1314
imp 1315 89
+ 1156 5
= 728 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1323 89
= 665 225
imp 1325 89
all 1326
imp 1327 89
imp 1328 977
= 1246 246
imp 1330 89
all 1331
imp 1332 89
imp 1333 1252
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1324 1337
imp 1312 1338
imp 1120 1339
all 1340
all 1341
imp 1261 1342
all 1343
= 2 225
imp 1345 89
all 1346
imp 1347 89
= 169 1040
imp 1349 89
all 1350
imp 1351 89
+ 1045 17
= 593 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
* 51 745
s 1361
= 7 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 5
= 721 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
= 2 127
imp 1376 89
all 1377
imp 1378 89
imp 1379 977
= 224 0
imp 1381 89
all 1382
imp 1383 89
imp 1384 830
imp 1385 89
imp 1380 1386
imp 1387 89
imp 1375 1388
imp 1360 1389
imp 1348 1390
all 1391
all 1392
ind 1261
= 5 0
= 1 17
refl 5
law 1397
subst 1396 5 0 1299 1398
subst 104 0 5 1399 1299
intro 1400
mp 1380 1299 1401
= 224 127
imp 1403 89
all 1404
imp 1405 89
spec 181 112 1299
= 1246 0
imp 1408 89
all 1409
imp 1410 89
= 1246 5
imp 1412 89
all 1413
imp 1414 89
imp 97 1415
imp 1411 1416
s 586
+ 1418 1
= 1419 17
imp 1420 89
all 1421
imp 1422 89
= 1419 5
imp 1424 89
all 1425
imp 1426 89
imp 108 1427
imp 1423 1428
all 1429
spec 125 246 1299
spec 1430 0 1431
spec 1417 112 1432
mp 1384 1433 1299
spec 97 112 1299
mp 1379 1434 1435
mp 1406 1407 1436
intro 1437
dne 1438
intro 1439
mp 1385 1402 1440
intro 1441
intro 1442
= 341 1362
imp 1444 89
all 1445
imp 1446 89
+ 1367 0
= 721 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1447 1453
imp 1454 89
* 51 721
s 1456
= 169 1457
imp 1458 89
all 1459
imp 1460 89
* 1 1457
+ 1462 17
= 728 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1461 1468
imp 1469 89
= 7 1457
imp 1471 89
all 1472
imp 1473 89
+ 1462 5
= 728 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
imp 1482 104
imp 1470 1483
* 51 728
s 1485
= 169 1486
imp 1487 89
all 1488
imp 1489 89
* 1 1486
+ 1491 17
= 1121 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1490 1497
imp 1498 89
= 7 1486
imp 1500 89
all 1501
imp 1502 89
+ 1491 5
= 1121 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 1511 104
imp 1499 1512
all 1513
= 7 1123
imp 1515 89
all 1516
imp 1517 89
+ 1129 5
= 1128 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 1526 104
imp 1137 1527
all 1528
all 1529
v n15
= 1531 314
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 312 1536
imp 1537 89
= 1531 326
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 325 1543
imp 1544 89
imp 1545 104
imp 1538 1546
all 1547
all 1548
all 1549
spec 339 745 1299
spec 1550 738 1551
spec 1530 0 1552
spec 1514 1 1553
spec 1484 0 1554
mp 1375 1555 1299
mp 1455 1556 1299
mp 191 1443 1557
intro 1558
* 51 593
s 1560
= 665 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 112
= 690 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
= 7 1561
imp 1575 89
all 1576
imp 1577 89
+ 1566 5
= 690 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
= 17 1
imp 1586 1587
imp 1574 1588
= 169 1193
imp 1590 89
all 1591
imp 1592 89
+ 1198 17
= 738 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1593 1599
imp 1600 89
= 7 1193
imp 1602 89
all 1603
imp 1604 89
+ 1198 5
= 738 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1605 1611
imp 1612 89
imp 1613 104
imp 1601 1614
all 1615
imp 754 104
imp 1087 1617
all 1618
all 1619
= 721 314
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 312 1625
imp 1626 89
= 721 326
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 325 1632
imp 1633 89
imp 1634 104
imp 1627 1635
all 1636
all 1637
all 1638
spec 339 586 1299
spec 1639 225 1640
spec 1620 0 1641
spec 1616 5 1642
spec 1589 0 1643
mp 1360 1644 1299
mp 1053 1645 1299
mp 1395 1559 1646
intro 1647
intro 1648
intro 1649
gen 1650
gen 1651
mp 1393 1394 1652
* 223 1128
s 1654
= 7 1655
imp 1656 89
all 1657
imp 1658 89
* 1 1655
+ 1660 5
= 1531 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1659 1666
imp 1667 89
imp 1668 89
all 1669
* 168 1531
s 1671
= 7 1672
imp 1673 89
all 1674
imp 1675 89
v n16
* 1 1672
+ 1678 5
= 1677 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1676 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
v n17
= 1690 285
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 283 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
all 1700
spec 368 1121 1299
spec 1701 728 1702
spec 1689 17 1703
= 224 586
imp 1705 89
all 1706
imp 1707 89
= 5 17
imp 1708 1709
= 1419 223
imp 1711 89
all 1712
imp 1713 89
+ 17 127
= 5 1715
imp 1714 1716
imp 1717 89
imp 1710 1718
imp 1719 89
* 226 721
s 1721
= 7 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 5
= 728 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
imp 1735 89
all 1736
* 168 728
s 1738
= 7 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 5
= 1121 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
= 1128 285
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 283 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
all 1765
spec 368 745 1299
spec 1766 738 1767
spec 1755 112 1768
= 1246 593
imp 1770 89
all 1771
imp 1772 89
= 17 112
imp 1773 1774
s 593
+ 1776 1
= 1777 226
imp 1778 89
all 1779
imp 1780 89
+ 112 225
= 17 1782
imp 1781 1783
imp 1784 89
imp 1775 1785
imp 1786 89
* 1418 1128
s 1788
= 7 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 5
= 1531 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
imp 1802 89
all 1803
spec 1689 127 1703
= 1419 690
imp 1806 89
all 1807
imp 1808 89
= 112 127
imp 1809 1810
s 690
+ 1812 1
= 1813 1418
imp 1814 89
all 1815
imp 1816 89
+ 127 586
= 112 1818
imp 1817 1819
imp 1820 89
imp 1811 1821
imp 1822 89
* 1776 721
s 1824
= 7 1825
imp 1826 89
all 1827
imp 1828 89
* 1 1825
+ 1830 5
= 728 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1829 1836
imp 1837 89
imp 1838 89
all 1839
spec 1755 225 1768
= 1777 738
imp 1842 89
all 1843
imp 1844 89
= 127 225
imp 1845 1846
s 738
+ 1848 1
= 1849 1776
imp 1850 89
all 1851
imp 1852 89
+ 225 593
= 127 1854
imp 1853 1855
imp 1856 89
imp 1847 1857
imp 1858 89
+ 593 1
= 1860 738
imp 1861 89
all 1862
imp 1863 89
imp 1864 104
= 1849 593
imp 1866 89
all 1867
imp 1868 89
+ 1 593
= 5 1870
imp 1869 1871
imp 1872 89
imp 1865 1873
imp 1874 89
= 586 690
+ 17 593
= 112 1877
imp 1876 1878
imp 1876 89
= 112 17
imp 1880 1881
imp 1882 89
imp 1879 1883
imp 1884 89
= 225 42
= 127 1251
= 1 586
= 1 225
refl 127
law 1890
subst 1889 127 1251 1299 1891
= 1715 1
refl 225
law 1894
subst 1888 225 42 1299 1895
+ 1 127
= 1897 1251
subst 1396 5 1 1299 1398
= 8 1251
= 1 127
refl 112
law 1902
subst 1901 112 17 1299 1903
refl 42
law 1905
subst 1900 17 112 1904 1906
subst 1898 1 5 1899 1907
subst 1893 42 225 1896 1908
subst 1888 1251 127 1892 1909
intro 1910
= 1813 5
imp 1912 89
all 1913
imp 1914 89
= 593 1
imp 1916 89
imp 1915 1917
spec 189 586 1299
spec 1918 690 1919
mp 1845 1920 1299
mp 1880 1299 1921
mp 1881 1911 1922
intro 1923
= 1860 1776
imp 1925 89
all 1926
imp 1927 89
+ 690 1
= 1929 1812
imp 1930 89
all 1931
imp 1932 89
= 1929 5
imp 1934 89
all 1935
imp 1936 89
imp 1915 1937
imp 1933 1938
+ 738 1
= 1940 17
imp 1941 89
all 1942
imp 1943 89
= 1940 5
imp 1945 89
all 1946
imp 1947 89
imp 108 1948
imp 1944 1949
all 1950
spec 125 586 1299
spec 1951 1418 1952
spec 1939 690 1953
spec 102 586 1299
mp 1928 1954 1955
mp 1845 1956 1299
mp 1864 1299 1957
mp 104 1924 1958
intro 1959
mp 1847 1299 1960
+ 586 690
= 1 1962
+ 1 690
= 1715 1964
+ 1251 690
= 1897 1966
subst 1396 5 1870 1299 1398
+ 5 690
+ 1969 1
= 1970 1966
+ 1969 112
= 1972 1
+ 1 1877
+ 42 593
= 1 1966
+ 1251 1
+ 5 113
= 1977 1978
spec 23 1 1299
spec 22 17 1980
spec 1979 593 1981
refl 1975
law 1983
subst 1976 1975 1974 1982 1984
+ 593 17
+ 1 1986
+ 690 112
+ 5 1988
= 1989 8
= 1929 1964
spec 15 593 1299
spec 1991 17 1992
refl 1987
law 1994
subst 1990 1986 1877 1993 1995
+ 5 1929
= 1970 1997
spec 22 593 1980
spec 1998 17 1999
subst 1973 1987 1974 1996 2000
subst 1973 1974 1975 1985 2001
subst 1971 17 112 1904 2002
subst 1967 1870 5 1968 2003
subst 1965 42 225 1896 2004
subst 1963 1251 127 1892 2005
intro 2006
mp 1880 1299 1299
mp 1881 2007 2008
intro 2009
= 690 586
imp 2011 89
= 1940 593
imp 2013 89
all 2014
imp 2015 89
+ 745 1
= 2017 5
imp 2018 89
all 2019
imp 2020 89
= 738 1
imp 2022 89
s 745
+ 2024 1
= 2025 5
imp 2026 89
all 2027
imp 2028 89
imp 2023 2029
imp 2021 2030
spec 210 690 1299
spec 2031 586 2032
= 2025 6
imp 2034 89
all 2035
imp 2036 89
imp 2037 2021
spec 400 690 1299
spec 2038 586 2039
mp 1853 2040 1299
mp 2016 2033 2041
= 1 738
refl 690
law 2044
subst 2043 690 586 1299 2045
mp 1876 1299 2046
intro 2047
mp 2012 2042 2048
mp 1869 1299 2049
mp 1871 2010 2050
mp 1855 1299 2051
intro 2052
= 8 1966
subst 1901 112 1877 1299 1903
subst 2054 1877 112 2055 1985
subst 1967 1 5 1899 2056
subst 1965 42 225 1896 2057
subst 1963 1251 127 1892 2058
intro 2059
mp 1876 1299 1299
mp 1878 2060 2061
intro 2062
imp 1916 1937
spec 110 586 1299
spec 2064 690 2065
mp 1876 2066 1299
mp 1864 1299 2067
mp 104 2063 2068
mp 1855 1299 2069
intro 2070
mp 1880 2053 2071
intro 2072
dne 2073
intro 2074
mp 1856 1961 2075
intro 2076
intro 2077
s 1715
+ 2079 1
s 1776
* 2081 1531
s 2082
= 2080 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 1715
= 1677 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
= 1246 2083
imp 2097 89
all 2098
imp 2099 89
+ 2088 225
= 1677 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2100 2106
imp 2107 89
s 1812
* 2109 1677
s 2110
= 1419 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 586
= 1690 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
= 7 2111
imp 2125 89
all 2126
imp 2127 89
+ 2116 5
= 1690 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2128 2134
imp 2135 89
= 225 1
imp 2136 2137
imp 2124 2138
s 1848
* 2140 1690
s 2141
= 169 2142
imp 2143 89
all 2144
imp 2145 89
v n18
* 1 2142
+ 2148 17
= 2147 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2146 2154
imp 2155 89
= 7 2142
imp 2157 89
all 2158
imp 2159 89
+ 2148 5
= 2147 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2168 104
imp 2156 2169
all 2170
* 246 2147
s 2172
= 169 2173
imp 2174 89
all 2175
imp 2176 89
v n19
* 1 2173
+ 2179 17
= 2178 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2177 2185
imp 2186 89
= 7 2173
imp 2188 89
all 2189
imp 2190 89
+ 2179 5
= 2178 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2191 2197
imp 2198 89
imp 2199 104
imp 2187 2200
all 2201
all 2202
v n20
= 2204 314
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 312 2209
imp 2210 89
= 2204 326
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 325 2216
imp 2217 89
imp 2218 104
imp 2211 2219
all 2220
all 2221
all 2222
spec 339 1531 1299
spec 2223 1128 2224
spec 2203 1418 2225
spec 2171 127 2226
spec 2139 1251 2227
mp 2108 2228 1299
* 1776 1531
s 2230
= 169 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 17
= 1677 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
* 1776 1690
s 2245
= 224 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 127
= 2147 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
= 1777 745
imp 2260 89
all 2261
imp 2262 89
= 1813 721
imp 2264 89
all 2265
imp 2266 89
* 1812 2147
s 2268
= 1246 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 225
= 2178 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
* 1812 1677
s 2283
= 7 2284
imp 2285 89
all 2286
imp 2287 89
* 1 2284
+ 2289 5
= 1690 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2288 2295
imp 2296 89
+ 5 225
s 2298
+ 2299 1
= 2300 2111
imp 2301 89
all 2302
imp 2303 89
+ 2116 2298
= 1690 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2304 2310
imp 2311 89
imp 2297 2312
imp 2282 2313
imp 2267 2314
= 1849 728
imp 2316 89
all 2317
imp 2318 89
* 1848 2178
s 2320
= 169 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 17
= 2204 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
* 1848 1690
s 2335
= 7 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 5
= 2147 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
= 757 2142
imp 2350 89
all 2351
imp 2352 89
+ 2148 755
= 2147 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2353 2359
imp 2360 89
imp 2349 2361
imp 2334 2362
imp 2319 2363
all 2364
= 665 1121
imp 2366 89
all 2367
imp 2368 89
* 246 2204
s 2370
= 169 2371
imp 2372 89
all 2373
imp 2374 89
v n21
* 1 2371
+ 2377 17
= 2376 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2375 2383
imp 2384 89
* 758 2147
s 2386
= 757 2387
imp 2388 89
all 2389
imp 2390 89
* 1 2387
+ 2392 755
= 2178 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 2199 2400
imp 2385 2401
imp 2369 2402
all 2403
all 2404
spec 2405 586 1299
spec 2365 112 2406
spec 2315 5 2407
mp 2263 2408 1299
mp 2259 2409 1299
mp 2244 2410 1299
mp 2096 2229 2411
mp 1887 2078 2412
intro 2413
s 1251
+ 2415 1
* 2081 721
s 2417
= 2416 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 1251
= 728 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
= 1419 2418
imp 2432 89
all 2433
imp 2434 89
+ 2423 586
= 728 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
* 2109 728
s 2444
= 1777 2445
imp 2446 89
all 2447
imp 2448 89
* 1 2445
+ 2450 593
= 1121 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2449 2456
imp 2457 89
= 7 2445
imp 2459 89
all 2460
imp 2461 89
+ 2450 5
= 1121 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
= 586 1
imp 2470 2471
imp 2458 2472
* 2140 1121
s 2474
= 169 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 17
= 1128 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 7 2475
imp 2489 89
all 2490
imp 2491 89
+ 2480 5
= 1128 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2500 104
imp 2488 2501
all 2502
* 246 1128
s 2504
= 169 2505
imp 2506 89
all 2507
imp 2508 89
* 1 2505
+ 2510 17
= 1531 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2509 2516
imp 2517 89
= 7 2505
imp 2519 89
all 2520
imp 2521 89
+ 2510 5
= 1531 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2522 2528
imp 2529 89
imp 2530 104
imp 2518 2531
all 2532
all 2533
= 1677 314
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 312 2539
imp 2540 89
= 1677 326
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 325 2546
imp 2547 89
imp 2548 104
imp 2541 2549
all 2550
all 2551
all 2552
spec 339 721 1299
spec 2553 745 2554
spec 2534 1418 2555
spec 2503 225 2556
spec 2473 42 2557
mp 2443 2558 1299
* 1776 1121
s 2560
= 665 2561
imp 2562 89
all 2563
imp 2564 89
* 1 2561
+ 2566 112
= 1128 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
* 1812 1128
s 2575
= 224 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 127
= 1531 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
* 1812 728
s 2590
= 7 2591
imp 2592 89
all 2593
imp 2594 89
* 1 2591
+ 2596 5
= 1121 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
+ 5 127
s 2605
+ 2606 1
= 2607 2445
imp 2608 89
all 2609
imp 2610 89
+ 2450 2605
= 1121 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2611 2617
imp 2618 89
imp 2604 2619
imp 2589 2620
imp 2267 2621
* 1848 1531
s 2623
= 169 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 17
= 1677 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
* 1848 1121
s 2638
= 7 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 5
= 1128 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
= 757 2475
imp 2653 89
all 2654
imp 2655 89
+ 2480 755
= 1128 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2656 2662
imp 2663 89
imp 2652 2664
imp 2637 2665
imp 2319 2666
all 2667
* 246 1677
s 2669
= 169 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 17
= 1690 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
* 758 1128
s 2684
= 757 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 755
= 1531 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
imp 2530 2698
imp 2683 2699
imp 2369 2700
all 2701
all 2702
spec 2703 586 1299
spec 2668 17 2704
spec 2622 1 2705
mp 2263 2706 1299
mp 2574 2707 1299
mp 1838 2708 1299
mp 2431 2559 2709
mp 1886 2414 2710
intro 2711
mp 1882 1299 1299
intro 2713
intro 2714
mp 1884 1299 2715
intro 2716
dne 2717
mp 1882 2712 2718
intro 2719
mp 1879 1299 1299
intro 2721
intro 2722
mp 1884 1299 2723
intro 2724
dne 2725
mp 1879 2720 2726
intro 2727
= 7 2576
imp 2729 89
all 2730
imp 2731 89
+ 2581 5
= 1531 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
= 593 738
= 127 1964
imp 2741 2742
imp 2741 89
= 127 1
imp 2744 2745
imp 2746 89
imp 2743 2747
imp 2748 89
imp 2740 2749
imp 2282 2750
imp 2267 2751
= 7 2624
imp 2753 89
all 2754
imp 2755 89
+ 2629 5
= 1677 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
= 690 745
+ 1 738
= 5 2766
imp 2765 2767
imp 2765 89
imp 2769 104
imp 2770 89
imp 2768 2771
imp 2772 89
imp 2764 2773
imp 2334 2774
imp 2319 2775
all 2776
= 7 2670
imp 2778 89
all 2779
imp 2780 89
+ 2675 5
= 1690 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2781 2787
imp 2788 89
= 17 721
+ 1 745
= 5 2791
imp 2790 2792
imp 2790 89
imp 2794 104
imp 2795 89
imp 2793 2796
imp 2797 89
imp 2789 2798
imp 2385 2799
imp 2369 2800
all 2801
all 2802
spec 2803 586 1299
spec 2777 112 2804
spec 2752 17 2805
mp 2263 2806 1299
mp 2259 2807 1299
mp 2574 2808 1299
mp 1885 2728 2809
intro 2810
mp 1872 1299 1299
intro 2812
intro 2813
mp 1874 1299 2814
intro 2815
dne 2816
mp 1872 2811 2817
intro 2818
mp 1865 1299 1299
intro 2820
intro 2821
mp 1874 1299 2822
intro 2823
dne 2824
mp 1865 2819 2825
intro 2826
= 1860 745
imp 2828 89
all 2829
imp 2830 89
= 1929 721
imp 2832 89
all 2833
imp 2834 89
= 169 2591
imp 2836 89
all 2837
imp 2838 89
+ 2596 17
= 1121 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2839 2845
imp 2846 89
= 1929 745
imp 2848 89
all 2849
imp 2850 89
imp 2851 977
= 2025 690
imp 2853 89
all 2854
imp 2855 89
= 1 1969
imp 2856 2857
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2297 2861
imp 2847 2862
imp 2835 2863
= 1940 728
imp 2865 89
all 2866
imp 2867 89
= 169 2639
imp 2869 89
all 2870
imp 2871 89
+ 2644 17
= 1128 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2872 2878
imp 2879 89
= 1940 721
imp 2881 89
all 2882
imp 2883 89
imp 2884 977
s 721
+ 2886 1
= 2887 738
imp 2888 89
all 2889
imp 2890 89
+ 5 738
= 1 2892
imp 2891 2893
imp 2894 89
imp 2885 2895
imp 2896 89
imp 2349 2897
imp 2880 2898
imp 2868 2899
all 2900
spec 2901 1 1299
spec 2864 5 2902
spec 1939 738 1953
mp 1928 2904 1955
mp 2263 2905 1299
mp 2831 2903 2906
mp 1838 2907 1299
mp 2244 2908 1299
mp 1875 2827 2909
mp 1859 1299 2910
intro 2911
gen 2912
mp 1840 1841 2913
intro 2914
dne 2915
mp 1823 1299 2916
intro 2917
gen 2918
mp 1804 1805 2919
intro 2920
dne 2921
mp 1787 1299 2922
intro 2923
gen 2924
mp 1737 1769 2925
intro 2926
dne 2927
mp 1720 1299 2928
intro 2929
gen 2930
mp 1670 1704 2931
intro 2932
dne 2933
intro 2934
intro 2935
intro 2936
gen 2937
gen 2938
intro 2939
gen 2940
mp 1344 1653 2941
intro 2942
intro 2943
intro 2944
intro 2945
intro 2946
gen 2947
gen 2948
gen 2949
gen 2950
gen 2951
gen 2952
gen 2953
gen 2954
gen 2955
gen 2956
gen 2957
mp 1278 1299 2958
s 168
* 2960 127
s 2961
= 7 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 5
= 225 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
imp 2975 191
imp 916 2976
all 2977
imp 1283 2978
all 2979
= 2 17
imp 2981 89
all 2982
imp 2983 89
* 51 112
s 2985
= 7 2986
imp 2987 89
all 2988
imp 2989 89
* 1 2986
+ 2991 5
= 127 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2990 2997
imp 2998 89
imp 2999 191
imp 2984 3000
all 3001
ind 1283
= 341 2986
imp 3004 89
all 3005
imp 3006 89
+ 2991 0
= 127 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
= 169 1208
imp 3016 89
all 3017
imp 3018 89
+ 1213 17
= 225 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3019 3025
imp 3026 89
= 7 1208
imp 3028 89
all 3029
imp 3030 89
+ 1213 5
= 225 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3031 3037
imp 3038 89
imp 3039 104
imp 3027 3040
* 51 225
s 3042
= 169 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 17
= 586 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
= 7 3043
imp 3057 89
all 3058
imp 3059 89
+ 3048 5
= 586 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 3068 104
imp 3056 3069
all 3070
* 246 586
s 3072
= 169 3073
imp 3074 89
all 3075
imp 3076 89
* 1 3073
+ 3078 17
= 593 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3077 3084
imp 3085 89
= 7 3073
imp 3087 89
all 3088
imp 3089 89
+ 3078 5
= 593 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3090 3096
imp 3097 89
imp 3098 104
imp 3086 3099
all 3100
all 3101
= 690 314
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 312 3107
imp 3108 89
= 690 326
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 325 3114
imp 3115 89
imp 3116 104
imp 3109 3117
all 3118
all 3119
all 3120
spec 339 112 1299
spec 3121 17 3122
spec 3102 0 3123
spec 3071 1 3124
spec 3041 0 3125
mp 2999 3126 1299
mp 3015 3127 1299
intro 3128
intro 3129
gen 3130
mp 3002 3003 3131
imp 876 89
all 3133
imp 602 89
all 3135
imp 3136 89
= 690 285
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 283 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
all 3147
spec 368 127 1299
spec 3148 112 3149
spec 3137 5 3150
+ 1 0
= 5 3152
subst 1396 5 3152 1299 1398
= 3152 0
refl 1
law 3156
subst 977 1 0 1299 3157
add0 0
law 3159
subst 3155 0 1 3158 3160
subst 191 3152 5 3154 3161
intro 3162
+ 5 0
s 3164
+ 3165 1
= 3166 878
imp 3167 89
all 3168
imp 3169 89
+ 883 3164
= 586 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
= 169 878
imp 3179 89
all 3180
imp 3181 89
+ 883 17
= 586 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
= 665 816
imp 3191 89
all 3192
imp 3193 89
+ 821 112
= 593 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3194 3200
imp 3201 89
imp 829 1587
imp 3202 3203
s 226
* 3205 593
s 3206
= 169 3207
imp 3208 89
all 3209
imp 3210 89
* 1 3207
+ 3212 17
= 690 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3211 3218
imp 3219 89
= 7 3207
imp 3221 89
all 3222
imp 3223 89
+ 3212 5
= 690 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3224 3230
imp 3231 89
imp 3232 104
imp 3220 3233
all 3234
* 246 690
s 3236
= 169 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 17
= 738 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
= 7 3237
imp 3251 89
all 3252
imp 3253 89
+ 3242 5
= 738 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
imp 3262 104
imp 3250 3263
all 3264
all 3265
= 745 314
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 312 3271
imp 3272 89
= 745 326
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 325 3278
imp 3279 89
imp 3280 104
imp 3273 3281
all 3282
all 3283
all 3284
spec 339 225 1299
spec 3285 127 3286
spec 3266 168 3287
spec 3235 5 3288
spec 3204 3152 3289
mp 3190 3290 1299
= 341 850
imp 3292 89
all 3293
imp 3294 89
+ 855 0
= 690 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
= 341 785
imp 3304 89
all 3305
imp 3306 89
+ 790 0
= 738 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
= 7 800
imp 3316 89
all 3317
imp 3318 89
+ 805 5
= 593 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
= 3166 816
imp 3328 89
all 3329
imp 3330 89
+ 821 3164
= 593 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3331 3337
imp 3338 89
imp 3327 3339
imp 3315 3340
imp 783 3341
= 1246 586
imp 3343 89
all 3344
imp 3345 89
* 226 738
s 3347
= 169 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 17
= 745 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
* 226 593
s 3362
= 7 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 5
= 690 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
= 757 3207
imp 3377 89
all 3378
imp 3379 89
+ 3212 755
= 690 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
imp 3376 3388
imp 3361 3389
imp 3346 3390
all 3391
= 665 593
imp 3393 89
all 3394
imp 3395 89
* 246 745
s 3397
= 169 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 17
= 721 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
* 758 690
s 3412
= 757 3413
imp 3414 89
all 3415
imp 3416 89
* 1 3413
+ 3418 755
= 738 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3417 3424
imp 3425 89
imp 3262 3426
imp 3411 3427
imp 3396 3428
all 3429
all 3430
spec 3431 17 1299
spec 3392 0 3432
spec 3342 1 3433
mp 848 3434 1299
= 7 225
imp 3436 89
all 3437
imp 3438 89
* 6 690
s 3440
= 341 3441
imp 3442 89
all 3443
imp 3444 89
* 1 3441
+ 3446 0
= 738 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3445 3452
imp 3453 89
imp 3439 3454
spec 3455 17 1299
mp 848 3456 1299
mp 3303 3435 3457
mp 876 3458 1299
mp 3178 3291 3459
mp 3153 3163 3460
intro 3461
= 128 225
imp 3463 89
all 3464
imp 3465 89
imp 3327 191
imp 3466 3467
spec 3468 1 1299
= 113 246
imp 3470 89
all 3471
imp 3472 89
= 128 223
imp 3474 89
all 3475
imp 3476 89
= 224 5
imp 3478 89
all 3479
imp 3480 89
imp 3481 635
imp 3477 3482
+ 225 1
= 3484 17
imp 3485 89
all 3486
imp 3487 89
= 3484 5
imp 3489 89
all 3490
imp 3491 89
imp 108 3492
imp 3488 3493
all 3494
spec 125 17 1299
spec 3495 168 3496
spec 3483 112 3497
spec 102 17 1299
mp 3473 3498 3499
mp 848 3500 1299
mp 1075 3469 3501
mp 876 3502 1299
mp 191 3462 3503
mp 1395 1299 3504
intro 3505
gen 3506
mp 3134 3151 3507
intro 3508
dne 3509
intro 3510
intro 3511
gen 3512
intro 3513
gen 3514
mp 2980 3132 3515
intro 3516
intro 3517
intro 3518
gen 3519
gen 3520
gen 3521
gen 3522
gen 3523
mp 1292 2959 3524
intro 3525
mp 1295 1300 3526
intro 3527
mp 1298 1299 3528
= 8 168
imp 3530 89
all 3531
imp 3532 89
imp 2975 3533
imp 916 3534
all 3535
imp 934 3536
all 3537
= 8 0
imp 3539 89
all 3540
imp 3541 89
imp 2999 3542
imp 2984 3543
all 3544
ind 934
spec 110 1 1299
spec 109 0 3547
mp 191 3548 3128
intro 3549
intro 3550
gen 3551
mp 3545 3546 3552
imp 1065 89
all 3554
* 168 690
s 3556
= 7 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 5
= 738 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
= 745 285
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 283 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
all 3583
spec 368 586 1299
spec 3584 225 3585
spec 3573 5 3586
= 25 246
imp 3588 89
all 3589
imp 3590 89
imp 3327 89
all 3592
imp 699 89
all 3594
imp 3595 89
= 738 285
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 283 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
all 3606
spec 368 225 1299
spec 3607 127 3608
spec 3596 17 3609
= 113 223
imp 3611 89
all 3612
imp 3613 89
= 17 13
= 8 226
imp 3616 89
all 3617
imp 3618 89
= 1 112
refl 17
law 3621
subst 3620 17 13 1299 3622
+ 17 112
+ 3624 1
= 3625 5
imp 3626 89
all 3627
imp 3628 89
+ 112 51
+ 127 51
= 3631 1
+ 51 112
= 1 223
= 223 1
= 128 1897
spec 15 112 1299
spec 3636 51 3637
= 1 3631
+ 112 0
s 3640
+ 127 0
s 3642
= 3643 193
add0 112
law 3645
refl 3641
law 3647
subst 3644 3640 112 3646 3648
addS 112 0
law 3650
subst 3632 3641 246 3649 3651
refl 3630
law 3653
subst 3639 3630 246 3652 3654
subst 3635 3630 3633 3638 3655
refl 246
law 3657
subst 3634 246 3633 3656 3658
subst 3632 3633 246 3659 3638
= 25 51
imp 3661 89
all 3662
imp 3663 89
= 25 225
imp 3665 89
all 3666
imp 3667 89
= 3625 549
imp 3669 89
all 3670
imp 3671 89
imp 121 3672
imp 3668 3673
+ 112 17
+ 3675 1
+ 586 5
= 3676 3677
imp 3678 89
all 3679
imp 3680 89
imp 108 3681
imp 1240 3682
all 3683
spec 144 1 1299
spec 143 112 3685
spec 3684 5 3686
spec 3674 51 3687
= 3484 586
imp 3689 89
all 3690
imp 3691 89
= 8 225
imp 3693 89
all 3694
imp 3695 89
imp 3376 3696
imp 3692 3697
spec 3698 1 1299
= 3484 226
imp 3700 89
all 3701
imp 3702 89
imp 1415 3492
imp 3703 3704
+ 586 1
= 3706 17
imp 3707 89
all 3708
imp 3709 89
= 3706 5
imp 3711 89
all 3712
imp 3713 89
imp 108 3714
imp 3710 3715
all 3716
spec 125 112 1299
spec 3717 246 3718
spec 3705 127 3719
spec 102 112 1299
mp 3477 3720 3721
mp 783 3722 1299
mp 3466 3699 3723
mp 3327 3724 1299
mp 457 3688 3725
= 169 785
imp 3727 89
all 3728
imp 3729 89
+ 790 17
= 738 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
= 7 3348
imp 3739 89
all 3740
imp 3741 89
+ 3353 5
= 745 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
imp 3750 920
imp 3346 3751
= 169 593
imp 3753 89
all 3754
imp 3755 89
* 168 745
s 3757
= 7 3758
imp 3759 89
all 3760
imp 3761 89
* 1 3758
+ 3763 5
= 721 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3762 3769
imp 3770 89
imp 3771 920
imp 3756 3772
all 3773
spec 3774 112 1299
spec 3752 5 3775
mp 783 3776 1299
mp 3738 3777 1299
mp 3664 3726 3778
subst 3629 3630 246 3660 3779
subst 3619 13 17 3623 3780
intro 3781
= 665 738
imp 3783 89
all 3784
imp 3785 89
* 246 728
s 3787
= 169 3788
imp 3789 89
all 3790
imp 3791 89
* 1 3788
+ 3793 17
= 1121 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3792 3799
imp 3800 89
= 7 3398
imp 3802 89
all 3803
imp 3804 89
+ 3403 5
= 721 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3805 3811
imp 3812 89
* 758 745
s 3814
= 757 3815
imp 3816 89
all 3817
imp 3818 89
* 1 3815
+ 3820 755
= 721 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3819 3826
imp 3827 89
imp 3813 3828
imp 3801 3829
imp 3786 3830
all 3831
all 3832
all 3833
= 665 3348
imp 3835 89
all 3836
imp 3837 89
+ 3353 112
= 745 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
= 169 3363
imp 3847 89
all 3848
imp 3849 89
+ 3368 17
= 690 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
imp 3232 830
imp 3858 3859
imp 3846 3860
imp 3346 3861
imp 3834 3862
= 665 745
imp 3864 89
all 3865
imp 3866 89
imp 3867 1166
all 3868
all 3869
all 3870
= 1419 593
imp 3872 89
all 3873
imp 3874 89
* 1418 745
s 3876
= 224 3877
imp 3878 89
all 3879
imp 3880 89
* 1 3877
+ 3882 127
= 721 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3881 3888
imp 3889 89
* 1418 690
s 3891
= 169 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 17
= 738 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
s 1418
* 3906 690
s 3907
= 7 3908
imp 3909 89
all 3910
imp 3911 89
* 1 3908
+ 3913 5
= 738 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3912 3919
imp 3920 89
imp 3921 1252
imp 3905 3922
imp 3890 3923
imp 3875 3924
imp 3871 3925
all 3926
= 665 721
imp 3928 89
all 3929
imp 3930 89
= 7 3788
imp 3932 89
all 3933
imp 3934 89
+ 3793 5
= 1121 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3935 3941
imp 3942 89
* 758 728
s 3944
= 757 3945
imp 3946 89
all 3947
imp 3948 89
* 1 3945
+ 3950 755
= 1121 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3949 3956
imp 3957 89
imp 3943 3958
imp 2518 3959
imp 3931 3960
all 3961
all 3962
all 3963
= 1777 690
imp 3965 89
all 3966
imp 3967 89
= 665 1825
imp 3969 89
all 3970
imp 3971 89
+ 1830 112
= 728 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3972 3978
imp 3979 89
* 1776 738
s 3981
= 169 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 17
= 745 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
* 2081 738
s 3996
= 7 3997
imp 3998 89
all 3999
imp 4000 89
* 1 3997
+ 4002 5
= 745 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4001 4008
imp 4009 89
imp 4010 830
imp 3995 4011
imp 3980 4012
imp 3968 4013
imp 3964 4014
all 4015
all 4016
= 665 728
imp 4018 89
all 4019
imp 4020 89
* 246 1531
s 4022
= 169 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 17
= 1677 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
* 758 1121
s 4037
= 757 4038
imp 4039 89
all 4040
imp 4041 89
* 1 4038
+ 4043 755
= 1128 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4042 4049
imp 4050 89
imp 1526 4051
imp 4036 4052
imp 4021 4053
all 4054
all 4055
all 4056
= 224 738
imp 4058 89
all 4059
imp 4060 89
* 223 728
s 4062
= 665 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 112
= 1121 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
* 223 745
s 4077
= 169 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 17
= 721 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
* 814 745
s 4092
= 7 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 5
= 721 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
imp 4106 830
imp 4091 4107
imp 4076 4108
imp 4061 4109
imp 4057 4110
all 4111
all 4112
all 4113
imp 720 2700
all 4115
all 4116
all 4117
* 223 1121
s 4119
= 665 4120
imp 4121 89
all 4122
imp 4123 89
* 1 4120
+ 4125 112
= 1128 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4124 4131
imp 4132 89
* 223 721
s 4134
= 169 4135
imp 4136 89
all 4137
imp 4138 89
* 1 4135
+ 4140 17
= 728 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
* 814 721
s 4149
= 7 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 5
= 728 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
imp 4163 830
imp 4148 4164
imp 4133 4165
imp 783 4166
imp 4118 4167
all 4168
all 4169
all 4170
all 4171
* 246 1690
s 4173
= 169 4174
imp 4175 89
all 4176
imp 4177 89
* 1 4174
+ 4179 17
= 2147 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4178 4185
imp 4186 89
= 1677 747
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 744 4192
imp 4193 89
= 1677 766
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 764 4199
imp 4200 89
imp 4194 4201
imp 4187 4202
imp 720 4203
all 4204
all 4205
all 4206
= 665 1655
imp 4208 89
all 4209
imp 4210 89
+ 1660 112
= 1531 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
= 1121 806
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 804 4224
imp 4225 89
= 1121 822
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 820 4231
imp 4232 89
imp 4233 830
imp 4226 4234
imp 4219 4235
imp 783 4236
imp 4207 4237
all 4238
all 4239
all 4240
all 4241
all 4242
imp 2187 774
imp 720 4244
all 4245
all 4246
all 4247
* 223 1531
s 4249
= 665 4250
imp 4251 89
all 4252
imp 4253 89
* 1 4250
+ 4255 112
= 1677 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
imp 4263 832
imp 783 4264
imp 4248 4265
all 4266
all 4267
all 4268
all 4269
all 4270
all 4271
= 2204 730
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 727 4277
imp 4278 89
imp 4279 774
imp 720 4280
all 4281
all 4282
all 4283
= 1690 791
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 789 4289
imp 4290 89
imp 4291 832
imp 783 4292
imp 4284 4293
all 4294
all 4295
all 4296
all 4297
all 4298
all 4299
all 4300
spec 843 690 1299
spec 4301 593 4302
spec 4272 586 4303
spec 4243 225 4304
spec 4172 127 4305
spec 4114 112 4306
spec 4017 5 4307
spec 3927 1 4308
spec 3863 17 4309
mp 779 4310 1299
mp 783 4311 1299
mp 3738 4312 1299
mp 3327 4313 1299
mp 3202 4314 1299
mp 3615 3782 4315
mp 3614 1299 4316
intro 4317
gen 4318
mp 3593 3610 4319
intro 4320
dne 4321
mp 3591 1299 4322
intro 4323
gen 4324
mp 3555 3587 4325
intro 4326
dne 4327
intro 4328
intro 4329
gen 4330
intro 4331
gen 4332
mp 3538 3553 4333
intro 4334
intro 4335
intro 4336
gen 4337
gen 4338
gen 4339
gen 4340
gen 4341
mp 943 1299 4342
= 1 6
imp 263 992
all 4345
imp 4344 4346
imp 4346 4344
imp 4348 89
imp 4347 4349
imp 4350 89
imp 263 1011
all 4352
imp 191 4353
imp 4353 191
imp 4355 89
imp 4354 4356
imp 4357 89
imp 4358 89
imp 4351 4359
imp 4360 89
imp 2975 4361
imp 916 4362
all 4363
imp 1024 4364
all 4365
= 7 0
imp 4367 89
all 4368
imp 4369 89
* 6 586
s 4371
= 945 4372
imp 4373 89
all 4374
imp 4375 89
* 1 4372
+ 4377 51
= 593 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4376 4383
imp 4384 89
imp 4370 4385
all 4386
imp 191 4387
imp 4387 191
imp 4389 89
imp 4388 4390
imp 4391 89
= 341 4372
imp 4393 89
all 4394
imp 4395 89
+ 4377 0
= 593 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 4370 4404
all 4405
imp 191 4406
imp 4406 191
imp 4408 89
imp 4407 4409
imp 4410 89
imp 4411 89
imp 4392 4412
imp 4413 89
imp 2999 4414
imp 2984 4415
all 4416
ind 1024
spec 181 1 1299
= 169 0
imp 4420 89
all 4421
imp 4422 89
imp 97 186
imp 4423 4424
= 665 17
imp 4426 89
all 4427
imp 4428 89
= 665 5
imp 4430 89
all 4431
imp 4432 89
imp 108 4433
imp 4429 4434
all 4435
spec 125 193 1299
spec 4436 0 4437
spec 4425 1 4438
mp 4370 4439 1299
spec 97 1 1299
mp 97 4440 4441
mp 180 4419 4442
intro 4443
dne 4444
intro 4445
gen 4446
intro 4447
mp 4388 1299 4448
intro 1299
mp 4389 4449 4450
intro 4451
mp 4392 1299 4452
mp 4407 1299 4448
mp 4408 4454 4450
intro 4455
mp 4411 4453 4456
intro 4457
intro 4458
mp 191 4459 3128
intro 4460
intro 4461
gen 4462
mp 4417 4418 4463
= 5 168
= 7 223
imp 4466 89
all 4467
imp 4468 89
= 945 3441
imp 4470 89
all 4471
imp 4472 89
+ 3446 51
= 738 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 4469 4481
all 4482
imp 4465 4483
imp 4483 4465
imp 4485 89
imp 4484 4486
imp 4487 89
imp 4469 3454
all 4489
imp 1395 4490
imp 4490 1395
imp 4492 89
imp 4491 4493
imp 4494 89
imp 4495 89
imp 4488 4496
imp 4497 89
= 7 127
imp 4499 89
all 4500
imp 4501 89
imp 4502 4481
all 4503
imp 1396 4504
imp 4504 1396
imp 4506 89
imp 4505 4507
imp 4508 89
imp 4502 3454
all 4510
imp 191 4511
imp 4511 191
imp 4513 89
imp 4512 4514
imp 4515 89
imp 4516 89
imp 4509 4517
imp 4518 89
= 945 850
imp 4520 89
all 4521
imp 4522 89
+ 855 51
= 690 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4523 4529
imp 4530 89
imp 4531 89
= 665 112
imp 4533 89
all 4534
imp 4535 89
spec 181 17 1299
= 665 246
imp 4538 89
all 4539
imp 4540 89
= 224 223
imp 4542 89
all 4543
imp 4544 89
imp 3481 3481
imp 4545 4546
= 1246 17
imp 4548 89
all 4549
imp 4550 89
imp 108 1415
imp 4551 4552
all 4553
spec 125 168 1299
spec 4554 168 4555
spec 4547 17 4556
spec 92 168 1299
mp 4541 4557 4558
= 3164 1
subst 4560 5 168 1299 3154
= 1 3164
add0 1
law 4563
refl 3152
law 4565
subst 4562 3152 1 4564 4566
subst 104 3152 168 4561 4567
subst 457 1 168 4568 1299
mp 4536 4559 4569
mp 4536 4537 4570
intro 4571
dne 4572
intro 4573
mp 4484 1299 4574
= 0 51
= 341 51
imp 4577 89
all 4578
imp 4579 89
= 0 1
imp 4581 89
imp 377 4582
spec 189 0 1299
spec 4583 51 4584
spec 92 51 1299
mp 4580 4585 4586
= 7 785
imp 4588 89
all 4589
imp 4590 89
+ 790 5
= 738 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4591 4597
imp 4598 89
imp 4599 4581
imp 3315 4600
imp 3750 104
imp 3361 4602
all 4603
imp 3813 104
imp 3411 4605
all 4606
all 4607
= 728 314
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 312 4613
imp 4614 89
= 728 326
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 325 4620
imp 4621 89
imp 4622 104
imp 4615 4623
all 4624
all 4625
all 4626
spec 339 593 1299
spec 4627 586 4628
spec 4608 17 4629
spec 4604 0 4630
spec 4601 51 4631
mp 3303 4632 1299
spec 4482 17 1299
mp 4541 4634 4558
mp 4531 4633 4635
mp 4576 4587 4636
intro 4637
dne 4638
intro 4639
mp 4485 4575 4640
intro 4641
mp 4488 1299 4642
imp 3620 89
* 6 738
s 4645
= 341 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 0
= 745 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
imp 3439 4659
spec 4660 1 1299
spec 210 1 1299
spec 209 112 4662
spec 400 1 1299
spec 399 112 4664
mp 4469 4665 1299
mp 457 4663 4666
mp 4644 4667 1299
mp 4502 4661 4668
mp 3454 1299 4669
intro 4670
subst 977 1 112 1299 3157
subst 4659 112 1 4672 1299
mp 3454 1299 4673
intro 4674
mp 4644 4671 4675
intro 4676
dne 4677
intro 4678
gen 4679
intro 4680
mp 4512 1299 1299
intro 4682
intro 4683
mp 4515 1299 4684
intro 4685
dne 4686
mp 191 4687 1299
mp 4511 4681 4688
intro 4689
subst 4560 5 0 1299 3154
subst 104 3152 0 4691 4567
mp 191 4690 4692
intro 4693
mp 4491 1299 4694
mp 4513 1299 1299
intro 4696
intro 4697
mp 4515 1299 4698
intro 4699
dne 4700
mp 4511 4701 1299
mp 191 3163 4702
intro 4703
= 7 226
imp 4705 89
all 4706
imp 4707 89
imp 4708 4659
spec 4709 1 1299
imp 3492 186
imp 585 4711
spec 4436 112 4437
spec 4712 246 4713
mp 4502 4714 1299
mp 3477 4715 3721
mp 4469 4710 4716
intro 4717
gen 4718
mp 4511 4704 4719
intro 4720
mp 4492 4695 4721
intro 4722
mp 4495 4643 4723
intro 4724
intro 4725
all 3431
imp 829 4562
imp 813 4728
imp 3315 4729
imp 783 4730
imp 779 4731
= 341 3348
imp 4733 89
all 4734
imp 4735 89
+ 3353 0
= 745 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 3232 4562
imp 3858 4745
imp 4744 4746
imp 3346 4747
imp 3834 4748
all 4749
= 665 3877
imp 4751 89
all 4752
imp 4753 89
+ 3882 112
= 721 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4754 4760
imp 4761 89
imp 3921 830
imp 3905 4763
imp 4762 4764
imp 3875 4765
imp 3871 4766
all 4767
all 4768
= 224 690
imp 4770 89
all 4771
imp 4772 89
= 665 4135
imp 4774 89
all 4775
imp 4776 89
+ 4140 112
= 728 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
* 223 738
s 4786
= 169 4787
imp 4788 89
all 4789
imp 4790 89
* 1 4787
+ 4792 17
= 745 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
* 814 738
s 4801
= 7 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 5
= 745 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
imp 4815 830
imp 4800 4816
imp 4785 4817
imp 4773 4818
imp 3964 4819
all 4820
all 4821
all 4822
imp 720 4053
all 4824
all 4825
all 4826
imp 783 4109
imp 4827 4828
all 4829
all 4830
all 4831
all 4832
= 1531 747
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 744 4838
imp 4839 89
= 1531 766
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 764 4845
imp 4846 89
imp 4840 4847
imp 2683 4848
imp 720 4849
all 4850
all 4851
all 4852
= 728 806
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 804 4858
imp 4859 89
= 728 822
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 820 4865
imp 4866 89
imp 4867 830
imp 4860 4868
imp 4133 4869
imp 783 4870
imp 4853 4871
all 4872
all 4873
all 4874
all 4875
all 4876
imp 4187 774
imp 720 4878
all 4879
all 4880
all 4881
imp 4219 832
imp 783 4883
imp 4882 4884
all 4885
all 4886
all 4887
all 4888
all 4889
all 4890
= 2178 730
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 727 4896
imp 4897 89
imp 4898 774
imp 720 4899
all 4900
all 4901
all 4902
= 1677 791
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 789 4908
imp 4909 89
imp 4910 832
imp 783 4911
imp 4903 4912
all 4913
all 4914
all 4915
all 4916
all 4917
all 4918
all 4919
spec 843 593 1299
spec 4920 586 4921
spec 4891 225 4922
spec 4877 127 4923
spec 4833 112 4924
spec 4823 17 4925
spec 4769 0 4926
spec 4750 1 4927
spec 4732 5 4928
mp 4727 4929 1299
mp 848 4930 1299
mp 3303 4931 1299
mp 876 4932 1299
mp 3190 4933 1299
mp 3153 4726 4934
intro 4935
imp 4481 89
imp 4937 3454
imp 3439 4938
spec 4939 17 1299
mp 848 4940 1299
mp 4532 4941 1299
mp 3303 4936 4942
mp 4498 1299 4943
intro 4944
+ 1 51
= 5 4946
= 945 4646
imp 4948 89
all 4949
imp 4950 89
+ 4651 51
= 745 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4951 4957
imp 4958 89
imp 3439 4959
spec 4960 1 1299
mp 4502 4961 4668
mp 4481 1299 4962
intro 4963
subst 4959 112 1 4672 1299
mp 4481 1299 4965
intro 4966
mp 4644 4964 4967
intro 4968
dne 4969
intro 4970
gen 4971
intro 4972
mp 4505 1299 1299
intro 4974
intro 4975
mp 4508 1299 4976
intro 4977
dne 4978
mp 1396 4979 1299
mp 4504 4973 4980
intro 4981
+ 17 51
= 4946 4983
= 8 113
= 5 112
imp 4985 4986
spec 40 1 1299
spec 39 17 4988
spec 4987 51 4989
+ 5 51
= 4991 1
= 246 1
+ 51 17
= 1 3630
= 113 1223
spec 15 17 1299
spec 4996 51 4997
refl 4983
law 4999
subst 4995 4983 4994 4998 5000
= 3630 1
+ 17 0
s 5003
= 3641 193
add0 17
law 5006
refl 5004
law 5008
subst 5005 5003 17 5007 5009
addS 17 0
law 5011
subst 5002 5004 168 5010 5012
subst 4995 4983 168 5013 5000
subst 4993 4983 4994 4998 5014
subst 4993 4994 4983 5001 5015
subst 1587 168 4983 5016 1299
subst 1396 5 4946 1299 1398
subst 4992 5 4983 5017 5018
mp 4984 4990 5019
mp 1396 4982 5020
intro 5021
mp 4484 1299 5022
= 1 246
= 4946 246
subst 977 1 17 1299 3157
refl 168
law 5027
subst 5024 168 4994 5015 5028
subst 5002 4994 168 5029 4998
subst 5025 17 1 5026 5030
subst 5024 4946 5 5018 5031
intro 5032
mp 4506 1299 1299
intro 5034
intro 5035
mp 4508 1299 5036
intro 5037
dne 5038
mp 4504 5039 1299
mp 1396 5033 5040
intro 5041
imp 4708 4959
spec 5043 1 1299
mp 4469 5044 4716
intro 5045
gen 5046
mp 4504 5042 5047
intro 5048
mp 4485 5023 5049
intro 5050
mp 4488 1299 5051
= 341 0
imp 5053 89
all 5054
imp 5055 89
spec 181 0 1299
+ 4991 1
= 5058 0
imp 5059 89
all 5060
imp 5061 89
= 341 4991
imp 5063 89
all 5064
imp 5065 89
= 341 4983
imp 5067 89
all 5068
imp 5069 89
+ 4983 1
= 5071 5
imp 5072 89
all 5073
imp 5074 89
imp 5075 377
imp 5070 5076
imp 108 377
imp 373 5078
all 5079
spec 125 51 1299
spec 5080 4946 5081
spec 5077 0 5082
= 6 1
= 1 4991
spec 15 1 1299
spec 14 51 5086
refl 4946
law 5088
subst 5085 4946 341 5087 5089
s 3152
= 3165 193
refl 5091
law 5093
subst 5092 3152 1 4564 5094
addS 1 0
law 5096
subst 4992 5091 193 5095 5097
subst 5085 4946 193 5098 5089
subst 5084 4946 341 5087 5099
subst 5084 341 4946 5090 5100
spec 345 1 1299
subst 377 193 4946 5101 5102
mp 5066 5083 5103
= 4946 0
imp 4992 5075
spec 110 4946 1299
spec 5106 0 5107
subst 4992 5 0 1299 5018
mp 5105 5108 5109
mp 5062 5104 5110
mp 5056 5057 5111
intro 5112
dne 5113
intro 5114
mp 4491 1299 5115
spec 4489 17 1299
mp 4541 5117 4558
mp 3303 4632 5118
mp 4531 5119 1299
mp 4576 4587 5120
intro 5121
dne 5122
intro 5123
mp 4492 5116 5124
intro 5125
mp 4495 5052 5126
intro 5127
intro 5128
= 945 785
imp 5130 89
all 5131
imp 5132 89
+ 790 51
= 738 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 829 5085
imp 813 5142
imp 5141 5143
imp 783 5144
imp 779 5145
= 945 3348
imp 5147 89
all 5148
imp 5149 89
+ 3353 51
= 745 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5150 5156
imp 5157 89
imp 3232 5085
imp 3858 5159
imp 5158 5160
imp 3346 5161
imp 3834 5162
all 5163
spec 4769 51 4926
spec 5164 1 5165
spec 5146 5 5166
mp 4727 5167 1299
mp 848 5168 1299
mp 4531 5169 1299
mp 876 5170 1299
mp 3190 5171 1299
mp 4947 5129 5172
mp 4498 1299 5173
intro 5174
mp 4532 4945 5175
intro 5176
dne 5177
intro 5178
mp 4516 1299 1299
intro 5180
intro 5181
mp 4518 1299 5182
intro 5183
dne 5184
mp 4516 5179 5185
intro 5186
mp 4509 1299 1299
intro 5188
intro 5189
mp 4518 1299 5190
intro 5191
dne 5192
mp 4509 5187 5193
intro 5194
all 4960
imp 3620 5196
imp 5196 3620
imp 5198 89
imp 5197 5199
imp 5200 89
all 4660
imp 191 5202
imp 5202 191
imp 5204 89
imp 5203 5205
imp 5206 89
imp 5207 89
imp 5201 5208
imp 5209 89
imp 3327 5210
imp 3466 5211
spec 5212 1 1299
mp 1075 5213 3501
mp 876 5214 1299
mp 4519 5195 5215
intro 5216
imp 3327 457
imp 3466 5218
= 25 586
imp 5220 89
all 5221
imp 5222 89
imp 699 204
imp 5223 5224
all 5225
* 168 738
s 5227
= 7 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 5
= 745 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5241 920
imp 683 5242
all 5243
all 5244
= 341 3043
imp 5246 89
all 5247
imp 5248 89
+ 3048 0
= 586 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 5249 5255
imp 5256 89
imp 916 3772
all 5258
all 5259
imp 3570 204
imp 468 5261
all 5262
all 5263
imp 5260 5264
imp 1053 5265
imp 1038 5266
= 721 869
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 867 5272
imp 5273 89
= 721 884
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 882 5279
imp 5280 89
imp 5274 5281
imp 3801 5282
imp 848 5283
all 5284
all 5285
all 5286
= 690 905
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 903 5292
imp 5293 89
* 168 721
s 5295
= 7 5296
imp 5297 89
all 5298
imp 5299 89
* 1 5296
+ 5301 5
= 728 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5300 5307
imp 5308 89
imp 5309 920
imp 916 5310
all 5311
all 5312
= 745 643
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 641 5318
imp 5319 89
imp 5320 204
imp 468 5321
all 5322
all 5323
imp 5313 5324
imp 5294 5325
imp 5287 5326
all 5327
imp 1137 892
imp 848 5329
all 5330
all 5331
all 5332
imp 1752 920
imp 916 5334
all 5335
all 5336
imp 5337 935
imp 912 5338
imp 5333 5339
all 5340
all 5341
= 1531 856
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 854 5347
imp 5348 89
imp 5349 892
imp 848 5350
all 5351
all 5352
all 5353
= 1128 595
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 592 5359
imp 5360 89
imp 5361 920
imp 916 5362
all 5363
all 5364
imp 5365 935
imp 912 5366
imp 5354 5367
all 5368
all 5369
all 5370
spec 942 593 1299
spec 5371 586 5372
spec 5342 225 5373
spec 5328 127 5374
spec 5267 112 5375
mp 4727 5376 1299
mp 5257 5377 1299
mp 5245 5378 1299
spec 5226 17 5379
spec 5219 1 5380
mp 1075 5381 3501
mp 876 5382 1299
mp 412 5217 5383
mp 4498 1299 5384
intro 5385
gen 5386
mp 3134 3151 5387
intro 5388
dne 5389
intro 5390
intro 5391
gen 5392
intro 5393
gen 5394
mp 4366 4464 5395
intro 5396
intro 5397
intro 5398
intro 5399
gen 5400
gen 5401
gen 5402
gen 5403
gen 5404
mp 1034 1299 5405
= 169 760
imp 5407 89
all 5408
imp 5409 89
+ 765 17
= 745 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
= 7 878
imp 5419 89
all 5420
imp 5421 89
+ 883 5
= 586 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5422 5428
imp 5429 89
imp 5430 3530
imp 5418 5431
imp 848 5432
all 5433
all 5434
imp 1092 5435
all 5436
= 2 112
imp 5438 89
all 5439
imp 5440 89
imp 3039 3539
imp 1601 5442
imp 5441 5443
all 5444
all 5445
ind 1092
= 13 0
= 2 0
subst 5449 0 1 3158 3160
subst 5448 0 5 1399 5450
intro 5451
= 7 1040
imp 5453 89
all 5454
imp 5455 89
+ 1045 5
= 593 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5456 5462
imp 5463 89
imp 5464 104
imp 1360 5465
all 5466
imp 1065 104
imp 863 5468
all 5469
all 5470
= 738 314
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 312 5476
imp 5477 89
= 738 326
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 325 5483
imp 5484 89
imp 5485 104
imp 5478 5486
all 5487
all 5488
all 5489
spec 339 127 1299
spec 5490 112 5491
spec 5471 0 5492
spec 5467 1 5493
spec 3070 0 5494
mp 3039 5495 1299
mp 1221 5496 1299
mp 191 5452 5497
intro 5498
* 51 738
s 5500
= 665 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 112
= 745 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
= 7 5501
imp 5515 89
all 5516
imp 5517 89
+ 5506 5
= 745 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 5526 1587
imp 5514 5527
= 169 1362
imp 5529 89
all 5530
imp 5531 89
+ 1367 17
= 721 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5532 5538
imp 5539 89
imp 1375 104
imp 5540 5541
all 5542
imp 1149 104
imp 737 5544
all 5545
all 5546
= 1121 314
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 312 5552
imp 5553 89
= 1121 326
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 325 5559
imp 5560 89
imp 5561 104
imp 5554 5562
all 5563
all 5564
all 5565
spec 339 690 1299
spec 5566 593 5567
spec 5547 0 5568
spec 5543 5 5569
spec 5528 0 5570
mp 1601 5571 1299
mp 1206 5572 1299
mp 1395 5499 5573
intro 5574
intro 5575
intro 5576
gen 5577
gen 5578
mp 5446 5447 5579
= 7 4063
imp 5581 89
all 5582
imp 5583 89
+ 4068 5
= 1121 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
imp 5592 89
all 5593
* 168 1121
s 5595
= 7 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 5
= 1128 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
= 1531 285
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 283 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
all 5622
spec 368 721 1299
spec 5623 745 5624
spec 5612 17 5625
= 18 246
imp 3750 89
all 5628
imp 3771 89
all 5630
imp 5631 89
= 728 285
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 283 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
all 5642
spec 368 690 1299
spec 5643 593 5644
spec 5632 112 5645
= 3675 223
* 1418 728
s 5648
= 7 5649
imp 5650 89
all 5651
imp 5652 89
* 1 5649
+ 5654 5
= 1121 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5653 5660
imp 5661 89
imp 5662 89
all 5663
spec 5612 127 5625
+ 127 112
= 5666 226
= 7 3982
imp 5668 89
all 5669
imp 5670 89
+ 3987 5
= 745 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5671 5677
imp 5678 89
imp 5679 89
all 5680
spec 5632 225 5645
+ 225 127
= 5683 1418
= 8 586
= 3675 51
= 225 1251
= 127 42
+ 586 225
= 5689 1
+ 1251 42
+ 1715 1251
= 5692 1
+ 8 3675
+ 18 5666
= 5695 1
+ 586 3675
= 1 5666
refl 3675
law 5699
subst 5698 3675 51 1299 5700
+ 593 51
= 5702 1
+ 51 586
= 1 1776
= 1776 1
+ 586 51
= 1860 1870
spec 15 586 1299
spec 5708 51 5709
= 1 5702
+ 586 0
s 5712
+ 593 0
s 5714
= 5715 193
add0 586
law 5717
refl 5713
law 5719
subst 5716 5712 586 5718 5720
addS 586 0
law 5722
subst 5703 5713 1418 5721 5723
refl 5707
law 5725
subst 5711 5707 1418 5724 5726
subst 5706 5707 5704 5710 5727
refl 1418
law 5729
subst 5705 1418 5704 5728 5730
subst 5703 5704 1418 5731 5710
subst 1925 51 3675 5701 5732
+ 1 5666
+ 593 5666
= 5734 5735
= 1 18
refl 8
law 5738
subst 5737 8 586 1299 5739
refl 5697
law 5741
subst 5736 586 8 5740 5742
subst 5696 5697 1418 5733 5743
+ 5 3624
+ 1 5745
= 1 5695
+ 13 3624
+ 755 1
= 5749 31
spec 22 5 1980
spec 5750 3624 5751
+ 13 3675
+ 755 5666
= 5754 5749
spec 3636 17 3637
refl 5753
law 5757
subst 5755 3675 3624 5756 5758
= 5695 5734
= 25 42
spec 15 5 1299
spec 5761 1 5762
refl 5694
law 5764
subst 5760 8 13 5763 5765
subst 5696 5753 5748 5759 5766
subst 5696 5748 5746 5752 5767
subst 5747 5694 5746 5768 5765
+ 1 3624
+ 5 5770
+ 112 8
= 5772 1978
all 5773
spec 34 5 1299
spec 5774 1 5775
spec 32 3624 5776
+ 112 42
+ 5 5778
+ 127 1251
+ 17 5780
= 5781 25
= 5780 1
+ 1 3675
+ 5 5666
= 5785 8
refl 5784
law 5787
subst 5786 3675 3624 5756 5788
+ 127 8
+ 5 128
= 5790 5791
+ 225 8
+ 5 3484
= 5793 5794
all 5795
spec 34 112 1299
spec 5796 1 5797
spec 5792 17 5798
subst 5783 5784 5770 5789 5799
refl 5779
law 5801
subst 5782 5778 5770 5800 5802
+ 1715 1
+ 17 128
= 5804 5805
= 159 5772
all 5807
spec 23 5 1299
spec 5808 112 5809
spec 5806 42 5810
subst 5693 5779 5771 5803 5811
subst 5693 5771 5746 5777 5812
subst 5693 5746 5694 5769 5813
subst 5693 5694 1418 5744 5814
+ 1 225
= 5816 5692
subst 1888 225 1251 1299 1895
= 5804 5692
subst 1889 127 42 1299 1891
refl 5691
law 5821
subst 5819 42 127 5820 5822
subst 5817 1251 225 5818 5823
subst 5690 5691 1418 5815 5824
intro 5825
= 1246 3997
imp 5827 89
all 5828
imp 5829 89
+ 4002 225
= 745 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5830 5836
imp 5837 89
= 1813 738
imp 5839 89
all 5840
imp 5841 89
= 224 2591
imp 5843 89
all 5844
imp 5845 89
+ 2596 127
= 1121 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5846 5852
imp 5853 89
* 1812 745
s 5855
= 169 5856
imp 5857 89
all 5858
imp 5859 89
* 1 5856
+ 5861 17
= 721 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5860 5867
imp 5868 89
* 2109 745
s 5870
= 7 5871
imp 5872 89
all 5873
imp 5874 89
* 1 5871
+ 5876 5
= 721 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5875 5882
imp 5883 89
imp 5884 1252
imp 5869 5885
imp 5854 5886
imp 5842 5887
imp 4057 5888
all 2703
= 1849 745
imp 5891 89
all 5892
imp 5893 89
= 1246 2639
imp 5895 89
all 5896
imp 5897 89
+ 2644 225
= 1128 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5898 5904
imp 5905 89
* 1848 721
s 5907
= 169 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 17
= 728 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
* 2140 721
s 5922
= 7 5923
imp 5924 89
all 5925
imp 5926 89
* 1 5923
+ 5928 5
= 728 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5927 5934
imp 5935 89
= 1 2605
imp 5936 5937
imp 5921 5938
imp 5906 5939
imp 5894 5940
imp 5890 5941
all 5942
= 665 1128
imp 5944 89
all 5945
imp 5946 89
= 7 4023
imp 5948 89
all 5949
imp 5950 89
+ 4028 5
= 1677 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
* 758 1531
s 5960
= 757 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 755
= 1677 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
imp 5959 5974
imp 4187 5975
imp 5947 5976
all 5977
all 5978
all 5979
= 2025 721
imp 5981 89
all 5982
imp 5983 89
* 2024 1128
s 5985
= 665 5986
imp 5987 89
all 5988
imp 5989 89
* 1 5986
+ 5991 112
= 1531 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5990 5997
imp 5998 89
* 2024 728
s 6000
= 169 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 17
= 1121 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
s 2024
* 6015 728
s 6016
= 7 6017
imp 6018 89
all 6019
imp 6020 89
* 1 6017
+ 6022 5
= 1121 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6021 6028
imp 6029 89
imp 6030 830
imp 6014 6031
imp 5999 6032
imp 5984 6033
imp 5980 6034
all 6035
all 6036
= 665 1531
imp 6038 89
all 6039
imp 6040 89
* 758 1677
s 6042
= 757 6043
imp 6044 89
all 6045
imp 6046 89
* 1 6043
+ 6048 755
= 1690 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6047 6054
imp 6055 89
imp 2789 6056
imp 2187 6057
imp 6041 6058
all 6059
all 6060
all 6061
= 224 728
imp 6063 89
all 6064
imp 6065 89
= 169 4120
imp 6067 89
all 6068
imp 6069 89
+ 4125 17
= 1128 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
* 814 1121
s 6079
= 7 6080
imp 6081 89
all 6082
imp 6083 89
* 1 6080
+ 6085 5
= 1128 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6084 6091
imp 6092 89
imp 6093 830
imp 6078 6094
imp 4263 6095
imp 6066 6096
imp 6062 6097
all 6098
all 6099
all 6100
* 246 2178
s 6102
= 169 6103
imp 6104 89
all 6105
imp 6106 89
* 1 6103
+ 6108 17
= 2204 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
= 7 4174
imp 6117 89
all 6118
imp 6119 89
+ 4179 5
= 2147 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
* 758 1690
s 6129
= 757 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 755
= 2147 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
imp 6128 6143
imp 6116 6144
imp 720 6145
all 6146
all 6147
all 6148
* 223 1677
s 6150
= 665 6151
imp 6152 89
all 6153
imp 6154 89
* 1 6151
+ 6156 112
= 1690 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6155 6162
imp 6163 89
= 169 1655
imp 6165 89
all 6166
imp 6167 89
+ 1660 17
= 1531 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
* 814 1128
s 6177
= 7 6178
imp 6179 89
all 6180
imp 6181 89
* 1 6178
+ 6183 5
= 1531 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6182 6189
imp 6190 89
imp 6191 830
imp 6176 6192
imp 6164 6193
imp 783 6194
imp 6149 6195
all 6196
all 6197
all 6198
all 6199
= 2178 747
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 744 6205
imp 6206 89
= 2178 766
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 764 6212
imp 6213 89
imp 6207 6214
imp 2385 6215
imp 720 6216
all 6217
all 6218
all 6219
* 223 1690
s 6221
= 665 6222
imp 6223 89
all 6224
imp 6225 89
* 1 6222
+ 6227 112
= 2147 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6226 6233
imp 6234 89
= 1677 806
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 804 6240
imp 6241 89
= 1677 822
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 820 6247
imp 6248 89
imp 6249 830
imp 6242 6250
imp 6235 6251
imp 783 6252
imp 6220 6253
all 6254
all 6255
all 6256
all 6257
all 6258
* 246 2376
s 6260
= 169 6261
imp 6262 89
all 6263
imp 6264 89
v n22
* 1 6261
+ 6267 17
= 6266 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6265 6273
imp 6274 89
imp 6275 774
imp 720 6276
all 6277
all 6278
all 6279
* 223 2147
s 6281
= 665 6282
imp 6283 89
all 6284
imp 6285 89
* 1 6282
+ 6287 112
= 2178 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6286 6293
imp 6294 89
imp 6295 832
imp 783 6296
imp 6280 6297
all 6298
all 6299
all 6300
all 6301
all 6302
all 6303
v n23
= 6305 730
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 727 6310
imp 6311 89
imp 6312 774
imp 720 6313
all 6314
all 6315
all 6316
= 2204 791
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 789 6322
imp 6323 89
imp 6324 832
imp 783 6325
imp 6317 6326
all 6327
all 6328
all 6329
all 6330
all 6331
all 6332
all 6333
spec 843 721 1299
spec 6334 745 6335
spec 6304 738 6336
spec 6259 690 6337
spec 6200 593 6338
spec 6101 586 6339
spec 6037 17 6340
spec 5943 1 6341
spec 5889 127 6342
mp 3964 6343 1299
mp 3968 6344 1299
mp 3980 6345 1299
mp 5679 6346 1299
mp 5838 6347 1299
mp 5688 5826 6348
intro 6349
* 2081 1121
s 6351
= 1419 6352
imp 6353 89
all 6354
imp 6355 89
* 1 6352
+ 6357 586
= 1128 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6356 6363
imp 6364 89
= 169 2561
imp 6366 89
all 6367
imp 6368 89
+ 2566 17
= 1128 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
= 224 2231
imp 6378 89
all 6379
imp 6380 89
+ 2236 127
= 1677 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 3931 6058
all 6390
all 6391
all 6392
imp 4021 6145
all 6394
all 6395
all 6396
= 1246 2284
imp 6398 89
all 6399
imp 6400 89
+ 2289 225
= 1690 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6401 6407
imp 6408 89
= 665 2576
imp 6410 89
all 6411
imp 6412 89
+ 2581 112
= 1531 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
* 2109 1128
s 6422
= 7 6423
imp 6424 89
all 6425
imp 6426 89
* 1 6423
+ 6428 5
= 1531 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
= 1 1715
imp 6436 6437
imp 6421 6438
imp 6409 6439
imp 5842 6440
imp 6397 6441
all 2405
= 1419 2336
imp 6444 89
all 6445
imp 6446 89
+ 2341 586
= 2147 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
* 2140 1531
s 6456
= 7 6457
imp 6458 89
all 6459
imp 6460 89
* 1 6457
+ 6462 5
= 1677 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 6461 6468
imp 6469 89
= 1 2298
imp 6470 6471
imp 2637 6472
imp 6455 6473
imp 5894 6474
imp 6443 6475
all 6476
= 7 6103
imp 6478 89
all 6479
imp 6480 89
+ 6108 5
= 2204 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6481 6487
imp 6488 89
* 758 2178
s 6490
= 757 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 755
= 2204 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
imp 6489 6504
imp 6275 6505
imp 5947 6506
all 6507
all 6508
all 6509
* 2024 2147
s 6511
= 665 6512
imp 6513 89
all 6514
imp 6515 89
* 1 6512
+ 6517 112
= 2178 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
* 2024 1677
s 6526
= 169 6527
imp 6528 89
all 6529
imp 6530 89
* 1 6527
+ 6532 17
= 1690 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6531 6538
imp 6539 89
* 6015 1677
s 6541
= 7 6542
imp 6543 89
all 6544
imp 6545 89
* 1 6542
+ 6547 5
= 1690 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6546 6553
imp 6554 89
imp 6555 830
imp 6540 6556
imp 6525 6557
imp 5984 6558
imp 6510 6559
all 6560
all 6561
* 246 6266
s 6563
= 169 6564
imp 6565 89
all 6566
imp 6567 89
* 1 6564
+ 6569 17
= 6305 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6568 6575
imp 6576 89
= 7 2371
imp 6578 89
all 6579
imp 6580 89
+ 2377 5
= 2376 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6581 6587
imp 6588 89
* 758 2204
s 6590
= 757 6591
imp 6592 89
all 6593
imp 6594 89
* 1 6591
+ 6596 755
= 2376 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6595 6602
imp 6603 89
imp 6589 6604
imp 6577 6605
imp 6041 6606
all 6607
all 6608
all 6609
* 223 2178
s 6611
= 665 6612
imp 6613 89
all 6614
imp 6615 89
* 1 6612
+ 6617 112
= 2204 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6616 6623
imp 6624 89
= 169 6222
imp 6626 89
all 6627
imp 6628 89
+ 6227 17
= 2147 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
* 814 1690
s 6638
= 7 6639
imp 6640 89
all 6641
imp 6642 89
* 1 6639
+ 6644 5
= 2147 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
imp 6652 830
imp 6637 6653
imp 6625 6654
imp 6066 6655
imp 6610 6656
all 6657
all 6658
all 6659
* 246 6305
s 6661
= 169 6662
imp 6663 89
all 6664
imp 6665 89
v n24
* 1 6662
+ 6668 17
= 6667 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6666 6674
imp 6675 89
= 7 6261
imp 6677 89
all 6678
imp 6679 89
+ 6267 5
= 6266 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6680 6686
imp 6687 89
* 758 2376
s 6689
= 757 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 755
= 6266 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
imp 6688 6703
imp 6676 6704
imp 720 6705
all 6706
all 6707
all 6708
* 223 2204
s 6710
= 665 6711
imp 6712 89
all 6713
imp 6714 89
* 1 6711
+ 6716 112
= 2376 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6715 6722
imp 6723 89
= 169 6282
imp 6725 89
all 6726
imp 6727 89
+ 6287 17
= 2178 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6728 6734
imp 6735 89
* 814 2147
s 6737
= 7 6738
imp 6739 89
all 6740
imp 6741 89
* 1 6738
+ 6743 5
= 2178 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6742 6749
imp 6750 89
imp 6751 830
imp 6736 6752
imp 6724 6753
imp 783 6754
imp 6709 6755
all 6756
all 6757
all 6758
all 6759
* 246 6667
s 6761
= 169 6762
imp 6763 89
all 6764
imp 6765 89
v n25
* 1 6762
+ 6768 17
= 6767 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6766 6774
imp 6775 89
= 6305 747
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 744 6781
imp 6782 89
= 6305 766
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 764 6788
imp 6789 89
imp 6783 6790
imp 6776 6791
imp 720 6792
all 6793
all 6794
all 6795
* 223 2376
s 6797
= 665 6798
imp 6799 89
all 6800
imp 6801 89
* 1 6798
+ 6803 112
= 6266 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6802 6809
imp 6810 89
= 2204 806
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 804 6816
imp 6817 89
= 2204 822
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 820 6823
imp 6824 89
imp 6825 830
imp 6818 6826
imp 6811 6827
imp 783 6828
imp 6796 6829
all 6830
all 6831
all 6832
all 6833
all 6834
* 246 6767
s 6836
= 169 6837
imp 6838 89
all 6839
imp 6840 89
v n26
* 1 6837
+ 6843 17
= 6842 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6841 6849
imp 6850 89
imp 6851 774
imp 720 6852
all 6853
all 6854
all 6855
* 223 6266
s 6857
= 665 6858
imp 6859 89
all 6860
imp 6861 89
* 1 6858
+ 6863 112
= 6305 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6862 6869
imp 6870 89
imp 6871 832
imp 783 6872
imp 6856 6873
all 6874
all 6875
all 6876
all 6877
all 6878
all 6879
v n27
= 6881 730
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 727 6886
imp 6887 89
imp 6888 774
imp 720 6889
all 6890
all 6891
all 6892
= 6667 791
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 789 6898
imp 6899 89
imp 6900 832
imp 783 6901
imp 6893 6902
all 6903
all 6904
all 6905
all 6906
all 6907
all 6908
all 6909
spec 843 1531 1299
spec 6910 1128 6911
spec 6880 1121 6912
spec 6835 728 6913
spec 6760 593 6914
spec 6660 586 6915
spec 6562 112 6916
spec 6477 5 6917
spec 6442 225 6918
mp 6393 6919 1299
mp 3968 6920 1299
mp 6389 6921 1299
mp 6377 6922 1299
mp 6365 6923 1299
mp 5687 6350 6924
intro 6925
= 128 51
imp 2604 6927
imp 6409 6928
imp 5842 6929
= 169 2336
imp 6931 89
all 6932
imp 6933 89
+ 2341 17
= 2147 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
imp 2652 917
imp 6942 6943
imp 5894 6944
all 6945
imp 2530 917
imp 2187 6947
imp 3931 6948
all 6949
all 6950
spec 6951 586 1299
spec 6946 112 6952
spec 6930 17 6953
mp 3968 6954 1299
mp 6389 6955 1299
mp 3980 6956 1299
mp 5686 6926 6957
intro 6958
= 1860 690
imp 6960 89
all 6961
imp 6962 89
= 1929 738
imp 6964 89
all 6965
imp 6966 89
= 7 5856
imp 6968 89
all 6969
imp 6970 89
+ 5861 5
= 721 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6971 6977
imp 6978 89
= 25 593
imp 6979 6980
imp 6421 6981
imp 6967 6982
= 1940 745
imp 6984 89
all 6985
imp 6986 89
= 7 5908
imp 6988 89
all 6989
imp 6990 89
+ 5913 5
= 728 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
= 8 690
imp 6999 7000
imp 2637 7001
imp 6987 7002
all 7003
spec 7004 5 1299
spec 6983 1 7005
spec 1939 593 1953
mp 1928 7007 1955
mp 3968 7008 1299
mp 6963 7006 7009
mp 6377 7010 1299
mp 5679 7011 1299
mp 5685 6959 7012
mp 5684 1299 7013
intro 7014
gen 7015
mp 5681 5682 7016
intro 7017
dne 7018
mp 5667 1299 7019
intro 7020
gen 7021
mp 5664 5665 7022
intro 7023
dne 7024
mp 5647 1299 7025
intro 7026
gen 7027
mp 5629 5646 7028
intro 7029
dne 7030
mp 5627 1299 7031
intro 7032
gen 7033
mp 5594 5626 7034
intro 7035
dne 7036
intro 7037
intro 7038
intro 7039
gen 7040
gen 7041
intro 7042
gen 7043
mp 5437 5580 7044
intro 7045
intro 7046
intro 7047
intro 7048
intro 7049
gen 7050
gen 7051
gen 7052
gen 7053
gen 7054
gen 7055
gen 7056
gen 7057
gen 7058
mp 1107 5406 7059
intro 7060
mp 1110 4343 7061
intro 7062
mp 1113 1300 7063
intro 7064
mp 1116 3529 7065
intro 7066
intro 7067
mp 943 7068 4342
intro 7069
s 3624
+ 7071 1
= 7072 816
imp 7073 89
all 7074
imp 7075 89
+ 821 3624
= 593 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7076 7082
imp 7083 89
= 169 3908
imp 7085 89
all 7086
imp 7087 89
+ 3913 17
= 738 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7088 7094
imp 7095 89
imp 3921 104
imp 7096 7097
all 7098
spec 1620 246 1641
spec 7099 1 7100
spec 3234 755 7101
mp 829 7102 1299
= 224 3348
imp 7104 89
all 7105
imp 7106 89
+ 3353 127
= 745 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7107 7113
imp 7114 89
= 2607 3207
imp 7116 89
all 7117
imp 7118 89
+ 3212 2605
= 690 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
imp 3376 7127
imp 7115 7128
imp 3346 7129
= 169 3877
imp 7131 89
all 7132
imp 7133 89
+ 3882 17
= 721 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7141 89
= 7 3892
imp 7143 89
all 7144
imp 7145 89
+ 3897 5
= 738 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7146 7152
imp 7153 89
= 757 3908
imp 7155 89
all 7156
imp 7157 89
+ 3913 755
= 738 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7158 7164
imp 7165 89
imp 7154 7166
imp 7142 7167
imp 3875 7168
all 7169
spec 778 112 1299
spec 7170 17 7171
spec 7130 5 7172
mp 783 7173 1299
mp 798 7174 1299
mp 813 7175 1299
mp 7084 7103 7176
intro 7177
intro 7178
intro 7179
intro 7180
intro 7181
gen 7182
gen 7183
gen 7184
gen 7185
gen 7186
gen 7187
gen 7188
gen 7189
gen 7190
mp 844 7070 7191
intro 7192
imp 457 416
imp 377 7194
all 7195
+ 225 17
+ 7197 1
= 7198 5
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 7196 7203
imp 7204 89
imp 7205 89
imp 377 7206
imp 7207 89
imp 7208 89
all 7209
+ 586 112
+ 7211 1
= 7212 5
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 419 7217
imp 7218 89
imp 7219 89
imp 377 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
spec 429 113 1299
spec 7225 5 7226
* 226 5
s 7228
= 224 7229
imp 7230 89
all 7231
imp 7232 89
* 1 7229
+ 7234 127
= 17 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7233 7240
imp 7241 89
imp 3570 292
imp 3756 7243
all 7244
all 7245
imp 7246 89
imp 7242 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 699 650
imp 683 7256
all 7257
all 7258
imp 7259 89
all 7260
imp 3696 416
imp 377 7262
all 7263
imp 3570 650
imp 3756 7265
all 7266
all 7267
imp 7268 89
all 7269
imp 7270 89
imp 3714 7271
imp 7264 7272
imp 377 7273
= 1860 5
imp 7275 89
all 7276
imp 7277 89
imp 5241 650
imp 585 7279
all 7280
all 7281
imp 7282 89
all 7283
imp 7284 89
imp 7278 7285
imp 419 7286
imp 377 7287
all 7288
= 721 595
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 592 7294
imp 7295 89
imp 7296 650
imp 585 7297
all 7298
all 7299
imp 7300 89
all 7301
imp 7302 89
imp 1937 7303
imp 419 7304
imp 377 7305
all 7306
all 7307
spec 663 127 1299
spec 7308 112 7309
spec 7289 17 7310
spec 7274 1 7311
mp 377 7312 1299
mp 7196 7313 1299
= 3484 7197
imp 7315 89
all 7316
imp 7317 89
= 3706 7211
imp 7319 89
all 7320
imp 7321 89
imp 7216 3714
imp 7322 7323
= 1860 17
imp 7325 89
all 7326
imp 7327 89
imp 108 7278
imp 7328 7329
all 7330
+ 127 5
spec 125 127 1299
spec 7331 7332 7333
spec 7324 1 7334
= 7332 7332
spec 7316 5 1299
refl 7332
law 7338
mp 7336 7337 7339
intro 7340
mp 7318 7335 7341
mp 7202 7342 1299
mp 3492 7314 7343
* 1418 5
s 7345
= 1246 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 225
= 17 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
= 169 690
imp 7360 89
all 7361
imp 7362 89
imp 5241 292
imp 7363 7364
all 7365
all 7366
imp 7367 89
imp 7359 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
* 226 112
s 7377
= 224 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 127
= 5 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
= 7 470
imp 7392 89
all 7393
imp 7394 89
* 1 470
+ 7396 5
= 127 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
= 112 7397
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 7395 7409
imp 7410 89
imp 7404 7411
imp 3756 7412
all 7413
all 7414
imp 7415 89
imp 7391 7416
imp 7417 89
imp 7418 89
all 7419
imp 3696 505
imp 377 7421
all 7422
imp 5685 89
all 7424
imp 7425 89
imp 7426 571
imp 377 7427
all 7428
* 1418 127
s 7430
= 169 7431
imp 7432 89
all 7433
imp 7434 89
* 1 7431
+ 7436 17
= 5 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7435 7442
imp 7443 89
= 225 595
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 592 7449
imp 7450 89
imp 7451 609
imp 7363 7452
all 7453
all 7454
imp 7455 89
imp 7444 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 412 7461
imp 7429 7462
imp 567 7463
imp 412 461
imp 377 7465
all 7466
= 169 473
imp 7468 89
all 7469
imp 7470 89
+ 868 17
= 5 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7471 7477
imp 7478 89
= 586 692
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 689 7484
imp 7485 89
= 112 692
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 689 7491
imp 7492 89
imp 7486 7493
imp 585 7494
all 7495
all 7496
imp 7497 89
imp 7479 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 457 7503
imp 7467 7504
imp 453 7505
all 7506
spec 625 1 1299
spec 624 5 7508
spec 7507 112 7509
spec 7464 17 7510
mp 373 7511 1299
mp 7423 7512 1299
= 7212 17
imp 7514 89
all 7515
imp 7516 89
= 113 7211
imp 7518 89
all 7519
imp 7520 89
+ 593 127
= 128 7522
imp 7523 89
all 7524
imp 7525 89
+ 7522 1
= 7527 5
imp 7528 89
all 7529
imp 7530 89
imp 7531 635
imp 7526 7532
spec 3495 7197 3496
spec 7533 5 7534
+ 17 225
= 7536 7197
spec 7519 225 1299
spec 4996 225 4997
mp 7537 7538 7539
intro 7540
mp 7521 7535 7541
mp 7517 7542 1299
mp 117 7513 7543
* 1776 5
s 7545
= 1419 7546
imp 7547 89
all 7548
imp 7549 89
* 1 7546
+ 7551 586
= 17 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7550 7557
imp 7558 89
= 169 738
imp 7560 89
all 7561
imp 7562 89
imp 3771 292
imp 7563 7564
all 7565
all 7566
imp 7567 89
imp 7559 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
spec 7574 1 1299
imp 3570 7411
imp 3756 7578
all 7579
all 7580
imp 7581 89
imp 7391 7582
imp 7583 89
spec 7371 17 1299
mp 7391 1299 1299
= 225 3091
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 3090 7591
imp 7592 89
= 127 3091
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 3090 7598
imp 7599 89
imp 7593 7600
imp 720 7601
= 225 692
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 689 7607
imp 7608 89
imp 7486 7609
imp 7563 7610
all 7611
spec 7612 5 1299
spec 7602 1 7613
mp 3756 7614 1299
imp 754 7593
imp 720 7616
imp 3771 7486
imp 7563 7618
all 7619
spec 7620 5 1299
spec 7617 1 7621
mp 3756 7622 1299
mp 3570 7623 1299
mp 7404 7615 7624
intro 7625
intro 7626
gen 7627
gen 7628
mp 7581 7586 7629
intro 7630
mp 7584 7585 7631
intro 7632
mp 7373 7577 7633
intro 7634
intro 7635
mp 7415 1299 1299
intro 7637
intro 7638
mp 7417 1299 7639
intro 7640
dne 7641
mp 7415 7636 7642
intro 7643
intro 7586
intro 7645
mp 7417 1299 7646
intro 7647
dne 7648
mp 7391 7644 7649
intro 7650
mp 7418 7651 1299
mp 7576 1299 7652
intro 7653
gen 7654
mp 7420 7544 7655
intro 7656
dne 7657
mp 7376 1299 7658
intro 7659
gen 7660
mp 7261 7344 7661
intro 7662
dne 7663
intro 7664
mp 7202 1299 1299
intro 7666
intro 7667
mp 7204 1299 7668
intro 7669
dne 7670
mp 7202 7665 7671
intro 7672
mp 7196 1299 1299
intro 7674
intro 7675
mp 7204 1299 7676
intro 7677
dne 7678
mp 7196 7673 7679
intro 7680
mp 7205 1299 1299
intro 7682
intro 7683
mp 7207 1299 7684
intro 7685
dne 7686
mp 7205 7681 7687
intro 7688
mp 377 1299 1299
intro 7690
intro 7691
mp 7207 1299 7692
intro 7693
dne 7694
mp 377 7689 7695
intro 7696
mp 7208 7697 1299
mp 7255 1299 7698
intro 7699
gen 7700
mp 7210 7227 7701
intro 7702
dne 7703
gen 7704
gen 7705
gen 7706
gen 7707
mp 716 7193 7708
intro 7709
= 169 127
imp 7711 89
all 7712
imp 7713 89
imp 699 7411
imp 7714 7715
all 7716
all 7717
imp 7718 89
all 7719
imp 7720 89
imp 412 7721
all 7722
= 25 17
imp 7724 89
all 7725
imp 7726 89
spec 7722 5 1299
spec 92 5 1299
mp 7727 7728 7729
intro 7730
= 169 223
imp 7732 89
all 7733
imp 7734 89
imp 7735 7715
all 7736
all 7737
imp 7738 89
all 7739
imp 7740 89
imp 512 7741
imp 7722 7742
all 7743
imp 4423 651
all 7745
all 7746
imp 7747 89
all 7748
imp 7749 89
imp 2984 7750
ind 7722
= 586 7397
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7395 7757
imp 7758 89
= 0 285
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 283 7764
imp 7765 89
imp 7759 7766
imp 4423 7767
all 7768
all 7769
spec 7748 0 1299
= 169 17
imp 7772 89
all 7773
imp 7774 89
spec 181 5 1299
= 665 0
imp 7777 89
all 7778
imp 7779 89
imp 97 4433
imp 7780 7781
= 224 17
imp 7783 89
all 7784
imp 7785 89
imp 108 3481
imp 7786 7787
all 7788
spec 125 6 1299
spec 7789 0 7790
spec 7782 5 7791
mp 4423 7792 1299
spec 97 5 1299
mp 2984 7793 7794
mp 7775 7776 7795
intro 7796
dne 7797
intro 7798
intro 7799
gen 7800
gen 7801
mp 7770 7771 7802
intro 7803
intro 7804
mp 7751 7752 7805
mp 412 1299 1299
= 169 226
imp 7808 89
all 7809
imp 7810 89
imp 3570 609
imp 7811 7812
all 7813
all 7814
imp 7815 89
all 7816
imp 7817 89
imp 3098 89
all 7819
spec 3596 5 3609
= 169 1418
imp 7822 89
all 7823
imp 7824 89
imp 5241 7493
imp 7825 7826
all 7827
all 7828
imp 7829 89
all 7830
imp 7831 89
* 223 225
s 7833
= 169 7834
imp 7835 89
all 7836
imp 7837 89
* 1 7834
+ 7839 17
= 5 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7838 7845
imp 7846 89
imp 7609 7493
imp 683 7848
all 7849
all 7850
imp 7851 89
imp 7847 7852
imp 7853 89
imp 7854 89
all 7855
= 341 225
imp 7857 89
all 7858
imp 7859 89
= 59 586
imp 7861 89
all 7862
imp 7863 89
imp 3696 7864
imp 377 7865
all 7866
* 226 586
s 7868
= 169 7869
imp 7870 89
all 7871
imp 7872 89
* 1 7869
+ 7874 17
= 5 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7873 7880
imp 7881 89
= 586 3563
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 3561 7887
imp 7888 89
= 112 3563
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 3561 7894
imp 7895 89
imp 7889 7896
imp 3756 7897
all 7898
all 7899
imp 7900 89
imp 7882 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 3696 7906
imp 7867 7907
imp 7860 7908
= 341 586
imp 7910 89
all 7911
imp 7912 89
= 59 593
imp 7914 89
all 7915
imp 7916 89
imp 412 7917
imp 377 7918
all 7919
= 5 856
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 854 7925
imp 7926 89
= 593 5234
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 5232 7932
imp 7933 89
= 112 5234
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 5232 7939
imp 7940 89
imp 7934 7941
imp 585 7942
all 7943
all 7944
imp 7945 89
imp 7927 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7426 7951
imp 7920 7952
imp 7913 7953
all 7954
= 690 595
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 592 7960
imp 7961 89
imp 7962 609
imp 585 7963
all 7964
all 7965
imp 7966 89
imp 581 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 412 7972
imp 574 7973
imp 567 7974
all 7975
all 7976
spec 625 5 1299
spec 7977 112 7978
spec 7955 17 7979
spec 7909 1 7980
mp 453 7981 1299
= 8 593
imp 7983 89
all 7984
imp 7985 89
imp 7986 7864
imp 377 7987
spec 7988 1 1299
mp 377 7989 1299
= 128 586
imp 7991 89
all 7992
imp 7993 89
imp 3492 108
imp 3668 7995
spec 125 1 1299
spec 124 112 7997
spec 7996 225 7998
mp 457 7999 1299
mp 7994 8000 1299
mp 7426 7990 8001
intro 8002
intro 8003
gen 8004
mp 464 7982 8005
= 1860 127
imp 8007 89
all 8008
imp 8009 89
= 25 690
imp 8011 89
all 8012
imp 8013 89
imp 1937 108
imp 8014 8015
spec 124 586 7997
spec 8016 112 8017
* 223 593
s 8019
= 7 8020
imp 8021 89
all 8022
imp 8023 89
* 1 8020
+ 8025 5
= 690 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8024 8031
imp 8032 89
imp 7000 89
all 8034
imp 8035 89
imp 8033 8036
= 8 738
imp 8038 89
all 8039
imp 8040 89
imp 3570 8041
all 8042
= 8 745
imp 8044 89
all 8045
imp 8046 89
imp 3580 8047
all 8048
all 8049
spec 630 586 1299
spec 8050 225 8051
spec 8043 17 8052
spec 8037 1 8053
mp 3098 8054 1299
mp 7986 8018 8055
mp 8010 8056 1299
mp 457 8006 8057
= 169 1776
imp 8059 89
all 8060
imp 8061 89
imp 3771 7896
imp 8062 8063
all 8064
all 8065
imp 8066 89
all 8067
imp 8068 89
spec 8067 1 1299
= 5 225
imp 8071 89
= 586 3255
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 3254 8077
imp 8078 89
= 127 3255
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 3254 8084
imp 8085 89
imp 8079 8086
imp 3396 8087
= 225 5234
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 5232 8093
imp 8094 89
imp 7934 8095
imp 7363 8096
all 8097
spec 8098 5 1299
spec 8088 1 8099
mp 683 8100 1299
imp 3813 8079
imp 3396 8102
imp 5309 7934
imp 7363 8104
all 8105
spec 8106 5 1299
spec 8103 1 8107
mp 683 8108 1299
mp 5241 8109 1299
mp 7609 8101 8110
intro 8111
imp 1587 89
imp 8113 4433
imp 121 8114
spec 210 5 1299
spec 8115 225 8116
= 665 6
imp 8118 89
all 8119
imp 8120 89
imp 8121 121
spec 400 5 1299
spec 8122 225 8123
mp 7825 8124 1299
mp 5223 8117 8125
mp 8072 8126 1299
mp 683 8112 8127
mp 7493 1299 8128
intro 8129
= 169 3441
imp 8131 89
all 8132
imp 8133 89
+ 3446 17
= 127 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
subst 1396 5 225 1299 1398
* 1418 738
s 8144
= 7 8145
imp 8146 89
all 8147
imp 8148 89
* 1 8145
+ 8150 5
= 745 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8149 8156
imp 8157 89
* 1776 690
s 8159
= 7 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 5
= 127 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
= 224 8145
imp 8174 89
all 8175
imp 8176 89
+ 8150 127
= 745 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8177 8183
imp 8184 89
* 1776 745
s 8186
= 1246 8187
imp 8188 89
all 8189
imp 8190 89
* 1 8187
+ 8192 225
= 721 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8191 8198
imp 8199 89
= 7 8187
imp 8201 89
all 8202
imp 8203 89
+ 8192 5
= 721 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
imp 8212 2745
imp 8200 8213
* 1812 721
s 8215
= 169 8216
imp 8217 89
all 8218
imp 8219 89
* 1 8216
+ 8221 17
= 728 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8220 8227
imp 8228 89
= 7 8216
imp 8230 89
all 8231
imp 8232 89
+ 8221 5
= 728 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 8233 8239
imp 8240 89
imp 8241 104
imp 8229 8242
all 8243
imp 3943 104
imp 3801 8245
all 8246
all 8247
= 1128 314
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 312 8253
imp 8254 89
= 1128 326
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 325 8260
imp 8261 89
imp 8262 104
imp 8255 8263
all 8264
all 8265
all 8266
spec 339 738 1299
spec 8267 690 8268
spec 8248 225 8269
spec 8244 112 8270
spec 8214 1 8271
mp 8185 8272 1299
mp 8158 8273 1299
subst 8173 112 1 8274 1299
intro 8275
* 6 745
s 8277
= 169 8278
imp 8279 89
all 8280
imp 8281 89
* 1 8278
+ 8283 17
= 721 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8282 8289
imp 8290 89
subst 1888 225 5 8143 1895
subst 8291 5 225 8292 1299
mp 8158 8276 8293
subst 8142 225 5 8143 8294
mp 7493 1299 8295
intro 8296
mp 8072 8130 8297
intro 8298
dne 8299
intro 8300
intro 8301
gen 8302
gen 8303
mp 7829 8070 8304
intro 8305
intro 8306
mp 7851 1299 1299
intro 8308
intro 8309
mp 7853 1299 8310
intro 8311
dne 8312
mp 7851 8307 8313
intro 8314
mp 7847 1299 1299
intro 8316
intro 8317
mp 7853 1299 8318
intro 8319
dne 8320
mp 7847 8315 8321
intro 8322
mp 7854 8323 1299
mp 8069 1299 8324
intro 8325
gen 8326
mp 7856 8058 8327
intro 8328
dne 8329
mp 7832 1299 8330
intro 8331
gen 8332
mp 7820 7821 8333
intro 8334
dne 8335
mp 7818 1299 8336
intro 8337
gen 8338
mp 7720 7807 8339
intro 8340
dne 8341
intro 8342
= 25 168
imp 8344 89
all 8345
imp 8346 89
imp 186 108
imp 8347 8348
spec 124 193 7997
spec 8349 17 8350
spec 102 1 1299
mp 102 8351 8352
mp 512 8353 1299
mp 412 8343 8354
intro 8355
intro 8356
gen 8357
mp 7744 7806 8358
mp 7723 7731 8359
intro 8360
intro 8361
intro 8362
gen 8363
gen 8364
gen 8365
gen 8366
mp 664 7710 8367
intro 8368
mp 289 1299 1299
intro 8370
intro 8371
mp 291 1299 8372
intro 8373
dne 8374
+ 5 284
= 8376 127
spec 3666 284 1299
* 5 308
+ 17 8379
= 8380 1
subst 1889 127 285 1299 1891
spec 5761 284 5762
subst 8381 285 127 8382 8383
mp 8377 8378 8384
intro 8385
mp 3668 1299 8386
intro 8387
gen 8388
mp 288 8375 8389
intro 8390
dne 8391
intro 8392
gen 8393
gen 8394
gen 8395
gen 8396
mp 631 8369 8397
intro 8398
* 947 1
* 7834 17
s 8401
= 8400 8402
imp 8403 89
all 8404
imp 8405 89
imp 4502 8406
all 8407
imp 8408 89
all 8409
imp 204 461
imp 377 8411
all 8412
* 4372 1
* 3073 17
s 8415
= 8414 8416
imp 8417 89
all 8418
imp 8419 89
imp 512 8420
all 8421
imp 8422 89
all 8423
imp 8424 89
imp 8413 8425
imp 453 8426
spec 529 17 1299
spec 8427 5 8428
mp 567 8429 1299
mp 574 8430 1299
= 665 7834
imp 8432 89
all 8433
imp 8434 89
+ 7839 112
= 5 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8435 8441
imp 8442 89
imp 699 7493
imp 683 8444
all 8445
all 8446
imp 8447 89
imp 8443 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
* 308 5
s 8454
* 307 225
+ 8456 17
* 8455 8457
+ 225 8458
= 8459 314
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 312 8464
imp 8465 89
* 7869 112
s 8467
* 7868 593
+ 8469 127
* 8468 8470
+ 593 8471
= 8472 595
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 592 8477
imp 8478 89
imp 602 8479
imp 585 8480
all 8481
all 8482
imp 8483 89
imp 8466 8484
imp 8485 89
s 293
* 278 127
+ 8488 5
* 8487 8489
+ 127 8490
spec 8451 8491 1299
= 25 307
imp 8493 89
all 8494
imp 8495 89
imp 121 8121
spec 175 5 1299
spec 8497 278 8498
= 128 307
imp 8500 89
all 8501
imp 8502 89
= 25 127
imp 8504 89
all 8505
imp 8506 89
imp 3492 121
imp 1244 8508
= 128 17
imp 8510 89
all 8511
imp 8512 89
imp 108 635
imp 8513 8514
all 8515
spec 125 5 1299
spec 8516 112 8517
spec 8509 278 8518
mp 8507 8519 1299
+ 1207 1
= 8521 307
imp 8522 89
all 8523
imp 8524 89
= 128 1207
imp 8526 89
all 8527
imp 8528 89
= 3484 3042
imp 8530 89
all 8531
imp 8532 89
+ 3042 1
= 8534 5
imp 8535 89
all 8536
imp 8537 89
imp 8538 3492
imp 8533 8539
spec 3717 2985 3718
spec 8540 278 8541
= 112 2985
imp 2745 3492
spec 110 112 1299
spec 8544 2985 8545
= 1 1207
spec 56 112 1299
refl 2985
law 8549
subst 8547 2985 112 8548 8550
mp 8543 8546 8551
mp 8529 8542 8552
= 128 127
imp 8554 89
all 8555
imp 8556 89
= 341 246
imp 8558 89
all 8559
imp 8560 89
= 341 223
imp 8562 89
all 8563
imp 8564 89
= 8534 231
imp 8566 89
all 8567
imp 8568 89
imp 3492 8569
imp 8565 8570
= 341 226
imp 8572 89
all 8573
imp 8574 89
+ 898 1
= 8576 7228
imp 8577 89
all 8578
imp 8579 89
imp 108 8580
imp 8575 8581
all 8582
= 8576 148
imp 8584 89
all 8585
imp 8586 89
imp 108 8587
imp 567 8588
all 8589
all 8590
spec 157 51 1299
spec 8591 168 8592
spec 8583 112 8593
spec 8571 112 8594
spec 345 17 1299
mp 8561 8595 8596
spec 92 112 1299
mp 8557 8597 8598
mp 8525 8553 8599
mp 8503 8520 8600
mp 8496 8499 8601
mp 312 1299 8602
* 1 8489
+ 8604 127
* 8605 279
+ 8606 5
= 8491 8607
spec 8461 8605 1299
s 544
* 8610 8457
+ 225 8611
* 1 8457
+ 8613 225
* 8614 308
+ 8615 17
= 8612 8616
* 7834 1
s 8618
* 7833 586
+ 8620 5
* 8619 8621
+ 586 8622
* 1 8621
+ 8624 586
* 8625 7834
+ 8626 5
= 8623 8627
all 8628
* 7869 1
s 8630
* 7868 17
+ 8632 5
* 8631 8633
+ 17 8634
* 1 8633
+ 8636 17
* 8637 7869
+ 8638 5
= 8635 8639
all 8640
all 8641
spec 542 278 1299
spec 8642 127 8643
spec 8629 5 8644
spec 8617 1 8645
mp 8608 8609 8646
intro 8647
mp 8463 8603 8648
intro 8649
mp 8466 1299 8650
* 588 1
= 8652 8471
imp 8653 89
all 8654
imp 8655 89
* 850 1
= 8657 5
imp 8658 89
all 8659
imp 8660 89
+ 690 5
= 8662 856
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 854 8667
imp 8668 89
imp 8661 8669
imp 863 8670
+ 8620 112
* 8402 8672
* 785 1
= 8674 5
imp 8675 89
all 8676
imp 8677 89
+ 738 5
= 8679 3731
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 3730 8684
imp 8685 89
imp 8678 8686
imp 3738 8687
all 8688
* 740 1
= 8690 5
imp 8691 89
all 8692
imp 8693 89
+ 745 5
= 8695 1080
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 1079 8700
imp 8701 89
imp 8694 8702
imp 1087 8703
all 8704
all 8705
+ 721 5
= 8707 314
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 312 8712
imp 8713 89
imp 548 8714
imp 1627 8715
all 8716
all 8717
all 8718
spec 562 586 1299
spec 8719 225 8720
spec 8706 5 8721
spec 8689 1 8722
spec 8671 8673 8723
mp 602 8724 1299
= 8652 8468
imp 8726 89
all 8727
imp 8728 89
* 1418 593
s 8730
* 8731 127
s 8732
= 8657 8733
imp 8734 89
all 8735
imp 8736 89
* 8733 5
= 8657 8738
imp 8739 89
all 8740
imp 8741 89
imp 8737 8742
= 8674 17
imp 8744 89
all 8745
imp 8746 89
= 8674 69
imp 8748 89
all 8749
imp 8750 89
imp 8747 8751
all 8752
spec 397 947 1299
spec 8753 8402 8754
spec 8743 8672 8755
= 7 586
imp 8757 89
all 8758
imp 8759 89
* 979 1
= 8761 8733
imp 8762 89
all 8763
imp 8764 89
imp 8760 8765
spec 8766 5 1299
mp 585 8767 1299
mp 8729 8756 8768
mp 8656 8725 8769
intro 8770
intro 8771
gen 8772
gen 8773
mp 8483 8651 8774
intro 8775
mp 8486 8492 8776
intro 8777
mp 8453 1299 8778
intro 8779
gen 8780
mp 8410 8431 8781
intro 8782
dne 8783
intro 8784
intro 8785
intro 8786
gen 8787
gen 8788
gen 8789
gen 8790
mp 626 8399 8791
intro 8792
mp 312 1299 1299
intro 8794
intro 8795
mp 320 1299 8796
intro 8797
dne 8798
mp 312 1299 8799
mp 318 1299 1299
intro 8801
intro 8802
mp 320 1299 8803
intro 8804
dne 8805
+ 586 17
= 8807 8436
imp 8808 89
all 8809
imp 8810 89
= 8618 17
imp 8812 89
all 8813
+ 593 112
+ 7874 127
= 8815 8816
imp 8817 89
all 8818
imp 8819 89
* 8 7834
+ 8821 112
= 8807 8822
spec 8818 8 1299
* 18 7869
+ 8825 127
= 1223 8826
* 5 7834
+ 8828 112
= 1 593
refl 586
law 8831
subst 8830 586 8829 1299 8832
* 17 7869
+ 8834 127
+ 8835 1
= 8836 8826
* 7869 5
= 1 8838
refl 8618
law 8840
subst 8839 8618 17 1299 8841
subst 3620 17 8618 8842 3622
+ 8835 8838
= 8844 1
* 127 225
* 1 8846
* 1 225
* 5 8846
* 5 225
+ 8850 112
+ 8849 8851
+ 5 8852
+ 8848 8853
+ 8847 8854
+ 1 8855
= 1 8826
= 8826 1
+ 8849 8850
+ 5 8859
+ 8848 8860
+ 8847 8861
+ 1 8862
+ 8863 112
* 225 586
* 5 8865
* 5 586
* 17 8865
* 17 586
+ 8868 8869
+ 17 8870
+ 8867 8871
+ 8866 8872
+ 5 8873
+ 8874 127
= 8875 1
+ 8862 112
+ 1 8877
+ 8873 127
+ 5 8879
= 8880 8
= 8879 1
+ 8861 112
+ 8847 8883
+ 8872 127
+ 8866 8885
+ 8866 1
= 8886 8887
= 8885 1
+ 8860 112
+ 8848 8890
+ 8871 127
+ 8867 8892
+ 8867 1
= 8893 8894
= 8892 1
+ 8859 112
+ 5 8897
+ 8870 127
+ 17 8899
= 8900 25
+ 8870 1
+ 8869 1
+ 8868 8903
= 8902 8904
* 586 593
* 112 8906
+ 8907 5
+ 8908 1
+ 8907 8
= 8909 8910
all 8911
spec 23 8849 1299
spec 8912 8850 8913
spec 8905 112 8914
refl 8898
law 8916
subst 8901 8897 8852 8915 8917
+ 8871 1
+ 17 8902
= 8919 8920
spec 5808 8859 5809
spec 8921 112 8922
subst 8896 8898 8853 8918 8923
refl 8891
law 8925
subst 8895 8890 8853 8924 8926
+ 8872 1
+ 8867 8919
= 8928 8929
* 17 593
+ 8931 5
+ 8932 1
+ 8931 8
= 8933 8934
all 8935
spec 23 8848 1299
spec 8936 8860 8937
spec 8930 112 8938
subst 8889 8891 8854 8927 8939
refl 8884
law 8941
subst 8888 8883 8854 8940 8942
+ 8873 1
+ 8866 8928
= 8944 8945
* 17 8906
+ 8947 5
+ 8948 1
+ 8947 8
= 8949 8950
all 8951
spec 23 8847 1299
spec 8952 8861 8953
spec 8946 112 8954
subst 8882 8884 8855 8943 8955
refl 8878
law 8957
subst 8881 8877 8855 8956 8958
+ 8874 1
+ 5 8944
= 8960 8961
spec 22 8862 1980
spec 8962 112 8963
subst 8876 8878 8856 8959 8964
= 8826 1897
= 8825 1
+ 8846 225
+ 51 8968
* 13 8969
+ 8865 586
+ 51 8971
* 755 8972
= 8973 1
+ 8847 8848
+ 1 8975
+ 8976 8860
+ 8866 8867
+ 5 8978
+ 8979 8871
= 8980 1
+ 8975 8860
+ 1 8982
+ 8978 8871
+ 5 8984
= 8985 8
+ 8978 1
+ 8866 8894
= 8987 8988
spec 8952 8848 8953
spec 8989 8860 8990
refl 8983
law 8992
subst 8986 8982 8862 8991 8993
+ 8979 1
+ 5 8987
= 8995 8996
spec 22 8975 1980
spec 8997 8860 8998
subst 8981 8983 8863 8994 8999
* 1 8969
* 5 8969
+ 9001 9002
* 5 8972
* 17 8972
+ 9004 9005
= 9006 1
+ 8976 9002
+ 8979 9005
= 9009 8995
= 9005 1
* 5 51
* 5 8968
+ 9012 9013
* 17 51
* 17 8971
+ 9015 9016
= 9017 1
+ 5 9013
+ 17 9016
= 9020 25
+ 8865 1
* 17 9022
+ 8868 70
= 9023 9024
* 112 8
+ 148 386
= 9026 9027
all 9028
spec 74 5 1299
spec 9029 8846 9030
spec 9025 225 9031
refl 9019
law 9033
subst 9021 9013 8859 9032 9034
+ 1 9016
= 9017 9036
spec 53 5 1299
refl 9014
law 9039
subst 9037 9012 5 9038 9040
subst 9018 9019 8860 9035 9041
* 17 341
+ 9015 70
= 9043 9044
spec 9029 51 9030
spec 9045 8968 9046
subst 9011 9014 8860 9042 9047
refl 9008
law 9049
subst 9010 9002 8860 9048 9050
+ 1 9005
= 9006 9052
= 9004 1
* 1 8968
+ 52 9055
* 5 8971
+ 9012 9057
= 9058 1
+ 1 9055
+ 5 9057
= 9061 8
* 5 9022
+ 8866 59
= 9063 9064
spec 74 1 1299
spec 73 8846 9066
spec 9065 225 9067
refl 9060
law 9069
subst 9062 9055 8975 9068 9070
+ 1 9057
= 9058 9072
spec 53 1 1299
refl 9056
law 9075
subst 9073 52 1 9074 9076
subst 9059 9060 8976 9071 9077
* 5 341
+ 9012 59
= 9079 9080
spec 73 51 9066
spec 9081 8968 9082
subst 9054 9056 8976 9078 9083
refl 9003
law 9085
subst 9053 9001 8976 9084 9086
subst 9007 9008 8977 9051 9087
* 755 1
+ 59 70
= 9089 9090
spec 80 1 1299
spec 79 5 9092
spec 9091 8969 9093
subst 8974 9003 8977 9088 9094
subst 8974 8977 8863 9000 9095
* 13 7834
* 755 7869
= 9098 9089
= 7869 1
+ 8968 51
+ 8971 51
= 9102 1
+ 51 225
+ 8846 9104
+ 8865 341
+ 51 9022
= 9106 9107
+ 8906 8
+ 8906 1
+ 5 9110
= 9109 9111
all 9112
spec 34 8846 1299
spec 9113 51 9114
spec 9108 225 9115
+ 225 51
+ 8846 9117
+ 8865 5707
= 9119 9022
+ 1 586
= 3706 9121
spec 15 225 1299
spec 9122 51 9123
refl 9118
law 9125
subst 9120 9117 9104 9124 9126
+ 8971 1
+ 8865 3706
= 9128 9129
+ 8906 5
+ 9131 1
= 9132 9109
all 9133
spec 23 8846 1299
spec 9134 225 9135
spec 9130 51 9136
subst 9103 9118 9105 9127 9137
subst 9103 9105 8969 9116 9138
s 8968
= 1 9102
+ 8968 0
s 9142
+ 8971 0
s 9144
= 9145 193
add0 8968
law 9147
refl 9143
law 9149
subst 9146 9142 8968 9148 9150
addS 8968 0
law 9152
subst 9103 9143 9140 9151 9153
refl 9101
law 9155
subst 9141 9101 9140 9154 9156
= 7869 193
= 7868 1
+ 51 127
* 9160 225
* 9104 586
= 9162 1
+ 225 8846
spec 9122 8846 9123
+ 3042 8846
+ 1039 8865
+ 1 8865
= 9167 9168
spec 56 225 1299
refl 9166
law 9171
subst 9169 3042 225 9170 9172
* 9104 1
* 225 1
+ 55 9175
= 9174 9176
+ 51 5
* 9178 1
+ 55 59
= 9179 9180
all 9181
spec 80 51 1299
spec 9182 127 9183
spec 9177 225 9184
subst 9163 9166 9164 9173 9185
subst 9163 9164 8968 9165 9186
* 1 586
= 7868 9188
= 226 1
= 3484 5816
spec 15 127 1299
spec 9191 51 9192
= 1 9117
= 9117 1
+ 225 0
s 9196
= 9197 193
add0 127
law 9199
refl 3643
law 9201
subst 9198 3642 127 9200 9202
addS 127 0
law 9204
subst 9195 3643 223 9203 9205
refl 3631
law 9207
subst 9194 3631 223 9206 9208
subst 9190 3631 9160 9193 9209
refl 7833
law 9211
subst 9189 223 9160 9210 9212
subst 9159 9161 8968 9187 9213
refl 7834
law 9215
subst 9158 7833 8968 9214 9216
subst 9100 9140 9101 9157 9217
subst 9100 9101 8969 9139 9218
refl 9097
law 9220
subst 9099 7834 8969 9219 9221
= 8825 7874
refl 8821
law 9224
subst 9223 8 13 5763 9225
subst 8967 9097 8970 9222 9226
subst 8967 8970 8863 9096 9227
refl 8822
law 9229
subst 8966 8821 8863 9228 9230
subst 8858 8864 8856 8965 9231
subst 8857 8822 8856 9232 9230
+ 8853 8976
+ 8869 127
+ 8868 9235
+ 17 9236
+ 9237 8979
= 9238 1
+ 8848 8852
+ 8847 9240
+ 1 9241
+ 5 9242
+ 8867 9236
+ 8866 9244
+ 5 9245
+ 17 9246
= 9247 1
+ 5 9241
+ 1 9249
+ 17 9245
+ 5 9251
= 9252 8
= 9251 1
+ 5 9240
+ 8847 9255
+ 17 9244
+ 8866 9257
= 9258 8887
+ 17 8894
+ 8867 25
= 9260 9261
spec 5774 8848 5775
spec 9262 8852 9263
refl 9256
law 9265
subst 9259 9255 8854 9264 9266
+ 17 8887
+ 8866 25
= 9268 9269
spec 5774 8847 5775
spec 9270 9240 9271
subst 9254 9256 8855 9267 9272
refl 9250
law 9274
subst 9253 9249 8855 9273 9275
spec 32 9241 5776
subst 9248 9250 8856 9276 9277
+ 8852 8976
+ 5 9279
+ 9236 8979
+ 17 9281
= 9282 25
= 9281 1
+ 8848 8851
+ 8847 9285
+ 1 9286
+ 8849 9287
+ 8867 9235
+ 8866 9289
+ 5 9290
+ 8868 9291
= 9292 1
+ 8849 9286
+ 1 9294
+ 8868 9290
+ 5 9296
= 9297 8
= 9296 1
+ 8849 9285
+ 8847 9300
+ 8868 9289
+ 8866 9302
= 9303 8887
+ 8868 8894
+ 8868 1
+ 8867 9306
= 9305 9307
+ 8907 1
+ 5 9309
= 8910 9310
all 9311
spec 34 8849 1299
spec 9312 8848 9313
spec 9308 8851 9314
refl 9301
law 9316
subst 9304 9300 9240 9315 9317
+ 8868 8887
+ 8866 9306
= 9319 9320
spec 9312 8847 9313
spec 9321 9285 9322
subst 9299 9301 9241 9318 9323
refl 9295
law 9325
subst 9298 9294 9241 9324 9326
+ 8868 8
+ 5 9306
= 9328 9329
spec 9312 1 9313
spec 9330 9286 9331
subst 9293 9295 9242 9327 9332
+ 8851 8976
+ 8849 9334
+ 9235 8979
+ 8868 9336
= 9337 9306
= 9336 1
+ 8848 112
+ 8847 9340
+ 1 9341
+ 8850 9342
+ 8867 127
+ 8866 9344
+ 5 9345
+ 8869 9346
= 9347 1
+ 8850 9341
+ 1 9349
+ 8869 9345
+ 5 9351
= 9352 8
= 9351 1
+ 8850 9340
+ 8847 9355
+ 8869 9344
+ 8866 9357
= 9358 8887
+ 8869 8894
+ 8867 8903
= 9360 9361
* 112 593
+ 9363 8
+ 9363 1
+ 5 9365
= 9364 9366
all 9367
spec 34 8850 1299
spec 9368 8848 9369
spec 9362 112 9370
refl 9356
law 9372
subst 9359 9355 9285 9371 9373
+ 8869 8887
+ 8866 8903
= 9375 9376
spec 9368 8847 9369
spec 9377 9340 9378
subst 9354 9356 9286 9374 9379
refl 9350
law 9381
subst 9353 9349 9286 9380 9382
+ 8869 8
+ 5 8903
= 9384 9385
spec 9368 1 9369
spec 9386 9341 9387
subst 9348 9350 9287 9383 9388
+ 112 8976
+ 8850 9390
+ 127 8979
+ 8869 9392
= 9393 8903
= 9392 1
+ 112 8975
+ 1 9396
+ 127 8978
+ 5 9398
= 9399 8
= 9398 1
+ 112 8848
+ 8847 9402
+ 127 8867
+ 8866 9404
= 9405 8887
spec 3636 8848 3637
refl 9403
law 9408
subst 9406 9402 9340 9407 9409
+ 127 8887
+ 8866 128
= 9411 9412
spec 5796 8847 5797
spec 9413 8848 9414
subst 9401 9403 9341 9410 9415
refl 9397
law 9417
subst 9400 9396 9341 9416 9418
spec 5792 8975 5798
subst 9395 9397 9342 9419 9420
refl 9391
law 9422
subst 9394 9390 9342 9421 9423
+ 9235 1
+ 8869 128
= 9425 9426
+ 9363 5
+ 9428 1
= 9429 9364
all 9430
spec 23 8850 1299
spec 9431 112 9432
spec 9427 8976 9433
subst 9339 9391 9343 9424 9434
subst 9339 9343 9287 9389 9435
refl 9335
law 9437
subst 9338 9334 9287 9436 9438
+ 9236 1
+ 8868 9425
= 9440 9441
spec 8912 8851 8913
spec 9442 8976 9443
subst 9284 9335 9288 9439 9444
subst 9284 9288 9242 9333 9445
refl 9280
law 9447
subst 9283 9279 9242 9446 9448
+ 9237 1
+ 17 9440
= 9450 9451
spec 5808 8852 5809
spec 9452 8976 9453
subst 9239 9280 9243 9449 9454
subst 9239 9243 8856 9278 9455
+ 8853 8618
+ 9237 8838
= 9458 9450
= 8838 1
* 8969 1
* 8972 5
= 9462 1
* 8968 1
+ 55 9464
* 51 5
* 8971 5
+ 9466 9467
= 9468 1
+ 1 9464
+ 5 9467
= 9471 8
= 9467 1
* 8846 1
+ 9474 9175
* 8865 5
* 586 5
+ 9476 9477
= 9478 1
+ 8847 9175
+ 8866 9477
= 9481 8887
* 586 1
= 9483 9188
spec 66 225 1299
spec 9484 1 9485
refl 9480
law 9487
subst 9482 9175 8848 9486 9488
+ 1 9477
= 9478 9490
= 9476 1
* 127 8848
* 225 8867
= 9494 1
* 1 127
* 9496 225
* 8850 1
* 5 9175
= 9498 9499
spec 86 1 1299
spec 85 127 9501
spec 9500 225 9502
* 127 1
* 9504 225
* 225 5
* 9506 586
= 9507 9188
= 9175 8848
spec 66 127 1299
spec 9509 1 9510
refl 9505
law 9512
subst 9508 9504 9496 9511 9513
= 1 9507
* 9506 1
* 225 59
= 9516 9517
* 9477 1
* 586 59
= 9519 9520
all 9521
spec 86 127 1299
spec 9522 1 9523
spec 9518 225 9524
subst 9515 9505 9493 9525 9513
subst 9495 9505 9497 9514 9526
subst 9495 9497 8847 9503 9527
* 127 9175
* 225 9477
= 9530 9175
refl 9529
law 9532
subst 9531 9175 8848 9486 9533
* 8865 1
* 225 9483
= 9535 9536
spec 9522 225 9523
spec 9537 1 9538
subst 9492 9529 9493 9534 9539
subst 9492 9493 8847 9528 9540
refl 9475
law 9542
subst 9491 9474 8847 9541 9543
subst 9479 9480 8975 9489 9544
* 8971 1
+ 9535 9483
= 9546 9547
* 9131 1
* 8906 1
+ 9550 59
= 9549 9551
all 9552
spec 80 8846 1299
spec 9553 225 9554
spec 9548 1 9555
subst 9473 9475 8975 9545 9556
refl 9470
law 9558
subst 9472 9464 8975 9557 9559
+ 1 9467
= 9468 9561
spec 56 1 1299
refl 9465
law 9564
subst 9562 55 1 9563 9565
subst 9469 9470 8976 9560 9566
* 8972 1
+ 55 9546
= 9568 9569
spec 9182 8968 9183
spec 9570 1 9571
subst 9463 9465 8976 9567 9572
= 8838 64
subst 9574 7834 8969 9219 8841
subst 9460 9461 8976 9573 9575
refl 9457
law 9577
subst 9459 8618 8976 9576 9578
+ 1 8838
= 8844 9580
= 8835 1
= 8835 1897
= 8834 1
= 8834 70
refl 8828
law 9586
subst 9585 7834 8969 9219 9587
subst 9584 9002 8860 9048 9588
refl 8829
law 9590
subst 9583 8828 8860 9589 9591
subst 9582 8890 8853 8924 9592
+ 8829 8618
refl 9594
law 9595
subst 9581 8829 8853 9593 9596
subst 8845 9457 9234 9579 9597
subst 8845 9234 8856 9456 9598
subst 8845 8856 8822 9233 9599
subst 8837 8618 17 8843 9600
subst 8827 8829 586 8833 9601
mp 8823 8824 9602
intro 9603
mp 8820 1299 9604
intro 9605
gen 9606
mp 8814 1299 9607
intro 9608
dne 9609
mp 8811 1299 9610
intro 9611
gen 9612
mp 317 8806 9613
intro 9614
dne 9615
mp 553 8800 9616
intro 9617
intro 9618
intro 9619
gen 9620
gen 9621
gen 9622
gen 9623
gen 9624
mp 563 8793 9625
intro 9626
* 127 112
+ 9628 17
* 666 9629
+ 112 9630
= 9631 1
* 5 112
* 1 9633
* 17 112
* 1 9635
* 112 112
* 17 9637
* 1 9638
+ 17 9635
+ 5 9640
+ 9639 9641
+ 9636 9642
+ 9634 9643
+ 64 9644
* 5 9629
+ 9646 112
* 9647 223
+ 9648 17
= 1 9649
= 9649 1
+ 9639 9640
+ 9636 9652
+ 9634 9653
+ 64 9654
+ 9655 5
* 5 17
* 17 127
* 5 9658
* 112 127
* 5 9660
* 127 127
* 112 9662
* 5 9663
+ 112 9660
+ 9664 9665
+ 9661 9666
+ 9659 9667
+ 9657 9668
+ 9669 17
= 9670 1
+ 9654 5
+ 64 9672
+ 9668 17
+ 9657 9674
+ 9657 1
= 9675 9676
= 9674 1
+ 9653 5
+ 9634 9679
+ 9667 17
+ 9659 9681
+ 9659 1
= 9682 9683
= 9681 1
+ 9652 5
+ 9636 9686
+ 9666 17
+ 9661 9688
+ 9661 1
= 9689 9690
= 9688 1
+ 9640 5
+ 9639 9693
+ 9665 17
+ 9664 9695
+ 9664 1
= 9696 9697
= 9695 1
+ 5 9635
+ 17 9700
+ 112 25
+ 17 113
= 9702 9703
all 5792
spec 34 17 1299
spec 9705 5 9706
spec 9704 9635 9707
+ 9635 5
+ 17 9709
+ 9660 17
+ 112 9711
= 9712 113
+ 9660 1
+ 1 9660
= 9714 9715
spec 15 9635 1299
spec 9716 5 9717
refl 9710
law 9719
subst 9713 9709 9700 9718 9720
+ 9665 1
+ 112 9714
= 9722 9723
+ 7332 1
= 9725 5790
all 9726
spec 23 17 1299
spec 9727 9635 9728
spec 9724 5 9729
subst 9699 9710 9701 9721 9730
subst 9699 9701 9641 9708 9731
refl 9694
law 9733
subst 9698 9693 9641 9732 9734
+ 9666 1
+ 9664 9722
= 9736 9737
* 225 225
* 127 9739
* 17 9740
+ 9741 5
+ 9742 1
+ 9741 8
= 9743 9744
all 9745
spec 23 9639 1299
spec 9746 9640 9747
spec 9738 5 9748
subst 9692 9694 9642 9735 9749
refl 9687
law 9751
subst 9691 9686 9642 9750 9752
+ 9667 1
+ 9661 9736
= 9754 9755
* 17 8846
+ 9757 5
+ 9758 1
+ 9757 8
= 9759 9760
all 9761
spec 23 9636 1299
spec 9762 9652 9763
spec 9756 5 9764
subst 9685 9687 9643 9753 9765
refl 9680
law 9767
subst 9684 9679 9643 9766 9768
+ 9668 1
+ 9659 9754
= 9770 9771
* 112 225
* 17 9773
+ 9774 5
+ 9775 1
+ 9774 8
= 9776 9777
all 9778
spec 23 9634 1299
spec 9779 9653 9780
spec 9772 5 9781
subst 9678 9680 9644 9769 9782
refl 9673
law 9784
subst 9677 9672 9644 9783 9785
+ 9669 1
+ 9657 9770
= 9787 9788
+ 9709 1
+ 9635 8
= 9790 9791
all 9792
spec 23 64 1299
spec 9793 9654 9794
spec 9789 5 9795
subst 9671 9673 9645 9786 9796
= 9649 42
= 9648 1
+ 9636 17
+ 64 9800
* 9801 3633
+ 9661 112
+ 9657 9803
* 9804 9160
= 9805 1
+ 64 9634
+ 9807 9653
+ 9657 9659
+ 9809 1
+ 9657 9683
= 9810 9811
spec 9793 9634 9794
spec 9812 9653 9813
* 64 3633
* 9800 3633
+ 9815 9816
* 9657 9160
* 9803 9160
+ 9818 9819
= 9820 1
+ 9807 9816
+ 9809 9819
= 9823 9810
= 9819 1
+ 9636 9639
+ 9826 9640
+ 9661 9664
+ 9828 1
+ 9661 9697
= 9829 9830
spec 9762 9639 9763
spec 9831 9640 9832
* 9636 3633
* 17 3633
+ 9834 9835
* 9661 9160
* 112 9160
+ 9837 9838
= 9839 1
+ 9826 9835
+ 9828 9838
= 9842 9829
= 9838 1
+ 9015 9635
* 112 51
+ 9846 9660
= 9847 9715
spec 53 17 1299
refl 9845
law 9850
subst 9848 9015 17 9849 9851
* 112 341
+ 9846 386
= 9853 9854
* 127 8
* 127 5
+ 9857 9504
= 9856 9858
all 9859
spec 74 17 1299
spec 9860 51 9861
spec 9855 112 9862
subst 9844 9845 9640 9852 9863
refl 9841
law 9865
subst 9843 9835 9640 9864 9866
+ 1 9838
= 9839 9868
= 9837 1
* 9636 51
* 9636 112
+ 9871 9872
* 9661 51
* 9661 127
+ 9874 9875
= 9876 1
+ 9636 9872
+ 9661 9875
= 9879 9690
= 9875 1
* 9635 112
* 1 9882
* 9660 127
* 5 9884
= 9885 59
* 9660 1
* 112 9504
= 9887 9888
* 9857 1
* 127 59
= 9890 9891
all 9892
spec 86 17 1299
spec 9893 112 9894
spec 9889 112 9895
refl 9883
law 9897
subst 9886 9882 9638 9896 9898
* 9661 1
* 5 9887
= 9900 9901
spec 85 9635 9501
spec 9902 112 9903
subst 9881 9883 9639 9899 9904
refl 9878
law 9906
subst 9880 9872 9639 9905 9907
+ 1 9875
= 9876 9909
spec 53 9636 1299
refl 9873
law 9912
subst 9910 9871 9636 9911 9913
subst 9877 9878 9826 9908 9914
* 9661 341
+ 9874 9900
= 9916 9917
* 9757 8
* 9757 5
* 9757 1
+ 9920 9921
= 9919 9922
all 9923
spec 74 9636 1299
spec 9924 51 9925
spec 9918 112 9926
subst 9870 9873 9826 9915 9927
refl 9836
law 9929
subst 9869 9834 9826 9928 9930
subst 9840 9841 9827 9867 9931
* 9803 1
+ 9900 386
= 9933 9934
* 9758 1
+ 9921 59
= 9936 9937
all 9938
spec 80 9636 1299
spec 9939 17 9940
spec 9935 3633 9941
subst 9825 9836 9827 9932 9942
subst 9825 9827 9653 9833 9943
refl 9822
law 9945
subst 9824 9816 9653 9944 9946
+ 1 9819
= 9820 9948
= 9818 1
* 64 51
* 64 112
+ 9951 9952
* 9657 51
* 9657 127
+ 9954 9955
= 9956 1
+ 64 9952
+ 9657 9955
= 9959 9676
* 9657 1
* 5 70
= 9961 9962
spec 85 5 9501
spec 9963 112 9964
refl 9958
law 9966
subst 9960 9952 9634 9965 9967
+ 1 9955
= 9956 9969
spec 53 64 1299
refl 9953
law 9972
subst 9970 9951 64 9971 9973
subst 9957 9958 9807 9968 9974
* 9657 341
+ 9954 9961
= 9976 9977
* 9635 8
* 9635 5
* 9635 1
+ 9980 9981
= 9979 9982
all 9983
spec 74 64 1299
spec 9984 51 9985
spec 9978 112 9986
subst 9950 9953 9807 9975 9987
refl 9817
law 9989
subst 9949 9815 9807 9988 9990
subst 9821 9822 9808 9947 9991
* 9804 1
+ 9961 9933
= 9993 9994
* 9709 1
+ 9981 59
= 9996 9997
all 9998
spec 80 64 1299
spec 9999 9800 10000
spec 9995 3633 10001
subst 9806 9817 9808 9992 10002
subst 9806 9808 9655 9814 10003
* 9801 246
* 9804 223
= 10006 9993
refl 10005
law 10008
subst 10007 246 3633 3656 10009
* 1 223
= 9648 10011
= 9647 1
+ 64 9636
+ 10014 17
+ 9657 9661
+ 10016 1
+ 9657 9690
= 10017 10018
spec 9793 9636 9794
spec 10019 17 10020
= 9647 1223
= 9646 1
* 1 9700
* 5 25
+ 9657 59
= 10025 10026
spec 73 5 9066
spec 10027 9635 10028
= 9646 59
= 9629 1
= 9629 42
= 9504 9496
spec 66 112 1299
spec 10033 17 10034
refl 532
law 10036
subst 10032 442 9635 10035 10037
subst 10031 9709 9700 9718 10038
refl 535
law 10040
subst 10030 532 9700 10039 10041
subst 10023 10024 10014 10029 10042
refl 536
law 10044
subst 10022 535 10014 10043 10045
subst 10013 10015 9801 10021 10046
refl 537
law 10048
subst 10012 536 9801 10047 10049
subst 9799 10005 9802 10010 10050
subst 9799 9802 9655 10004 10051
refl 538
law 10053
subst 9798 537 9655 10052 10054
subst 9651 9656 9645 9797 10055
subst 9650 538 9645 10056 10054
+ 9639 9700
+ 9636 10058
+ 9634 10059
+ 64 10060
+ 17 10061
+ 17 9660
+ 9664 10063
+ 9661 10064
+ 9659 10065
+ 9657 10066
+ 112 10067
= 10068 1
+ 17 10060
+ 64 10070
+ 112 10066
+ 9657 10072
= 10073 9676
= 10072 1
+ 17 10059
+ 9634 10076
+ 112 10065
+ 9659 10078
= 10079 9683
= 10078 1
+ 17 10058
+ 9636 10082
+ 112 10064
+ 9661 10084
= 10085 9690
= 10084 1
+ 9639 9701
+ 112 10063
+ 9664 10089
= 10090 9697
refl 10088
law 10092
subst 10091 9701 9641 9708 10093
+ 112 9697
+ 9664 113
= 10095 10096
spec 9705 9639 9706
spec 10097 9700 10098
subst 10087 10088 9642 10094 10099
refl 10083
law 10101
subst 10086 10082 9642 10100 10102
+ 112 9690
+ 9661 113
= 10104 10105
spec 9705 9636 9706
spec 10106 10058 10107
subst 10081 10083 9643 10103 10108
refl 10077
law 10110
subst 10080 10076 9643 10109 10111
+ 112 9683
+ 9659 113
= 10113 10114
spec 9705 9634 9706
spec 10115 10059 10116
subst 10075 10077 9644 10112 10117
refl 10071
law 10119
subst 10074 10070 9644 10118 10120
+ 112 9676
+ 9657 113
= 10122 10123
spec 9705 64 9706
spec 10124 10060 10125
subst 10069 10071 9645 10121 10126
= 9631 113
= 9630 1
* 1 112
+ 1 10130
+ 51 10131
* 10132 9700
* 5 127
+ 5 10134
+ 51 10135
* 10136 10063
= 10137 1
+ 9634 9826
+ 64 10139
+ 9700 10140
+ 9659 9828
+ 9657 10142
+ 10063 10143
= 10144 1
+ 9639 9635
+ 9636 10146
+ 9634 10147
+ 64 10148
+ 5 10149
+ 9664 9660
+ 9661 10151
+ 9659 10152
+ 9657 10153
+ 17 10154
= 10155 1
+ 5 10148
+ 64 10157
+ 17 10153
+ 9657 10159
= 10160 9676
= 10159 1
+ 5 10147
+ 9634 10163
+ 17 10152
+ 9659 10165
= 10166 9683
= 10165 1
+ 5 10146
+ 9636 10169
+ 17 10151
+ 9661 10171
= 10172 9690
+ 17 9697
+ 9664 25
= 10174 10175
spec 5774 9639 5775
spec 10176 9635 10177
refl 10170
law 10179
subst 10173 10169 10058 10178 10180
+ 17 9690
+ 9661 25
= 10182 10183
spec 5774 9636 5775
spec 10184 10146 10185
subst 10168 10170 10059 10181 10186
refl 10164
law 10188
subst 10167 10163 10059 10187 10189
+ 17 9683
+ 9659 25
= 10191 10192
spec 5774 9634 5775
spec 10193 10147 10194
subst 10162 10164 10060 10190 10195
refl 10158
law 10197
subst 10161 10157 10060 10196 10198
+ 17 9676
+ 9657 25
= 10200 10201
spec 5774 64 5775
spec 10202 10148 10203
subst 10156 10158 10061 10199 10204
+ 9635 10140
+ 5 10206
+ 9660 10143
+ 17 10208
= 10209 25
= 10208 1
+ 9635 10139
+ 64 10212
+ 9660 10142
+ 9657 10214
= 10215 9676
= 10214 1
+ 9635 9826
+ 9634 10218
+ 9660 9828
+ 9659 10220
= 10221 9683
= 10220 1
+ 9635 9639
+ 9636 10224
+ 9660 9664
+ 9661 10226
= 10227 9690
spec 9716 9639 9717
refl 10225
law 10230
subst 10228 10224 10146 10229 10231
+ 9660 9690
+ 9661 9714
= 10233 10234
+ 8846 8
+ 8846 1
+ 5 10237
= 10236 10238
all 10239
spec 34 9635 1299
spec 10240 9636 10241
spec 10235 9639 10242
subst 10223 10225 10147 10232 10243
refl 10219
law 10245
subst 10222 10218 10147 10244 10246
+ 9660 9683
+ 9659 9714
= 10248 10249
spec 10240 9634 10241
spec 10250 9826 10251
subst 10217 10219 10148 10247 10252
refl 10213
law 10254
subst 10216 10212 10148 10253 10255
+ 9660 9676
+ 9657 9714
= 10257 10258
spec 10240 64 10241
spec 10259 10139 10260
subst 10211 10213 10149 10256 10261
refl 10207
law 10263
subst 10210 10206 10149 10262 10264
+ 10063 1
+ 17 9714
= 10266 10267
spec 5808 9635 5809
spec 10268 10140 10269
subst 10145 10207 10150 10265 10270
subst 10145 10150 10061 10205 10271
* 51 9700
* 10131 9700
+ 10273 10274
* 51 10063
* 10135 10063
+ 10276 10277
= 10278 1
+ 9700 10274
+ 10063 10277
= 10281 10266
= 10277 1
+ 9634 9639
+ 10014 10284
+ 9659 9664
+ 10016 10286
= 10287 1
+ 9636 10284
+ 64 10289
+ 9661 10286
+ 9657 10291
= 10292 9676
+ 9661 9683
+ 9659 9690
= 10294 10295
+ 9757 1
+ 5 10297
= 9760 10298
all 10299
spec 34 9636 1299
spec 10300 9634 10301
spec 10296 9639 10302
refl 10290
law 10304
subst 10293 10289 10139 10303 10305
spec 10019 10284 10020
subst 10288 10290 10140 10306 10307
* 10130 9700
+ 10024 10309
* 5 10063
* 10134 10063
+ 10311 10312
= 10313 1
+ 10014 10309
+ 10016 10312
= 10316 10017
= 10312 1
* 10130 5
* 10130 9635
+ 10319 10320
* 10134 17
* 10134 9660
+ 10322 10323
= 10324 1
+ 9634 10320
+ 9659 10323
= 10327 9683
= 10323 1
* 112 9635
* 1 10330
* 127 9660
* 5 10332
= 10333 59
= 10332 1
* 442 112
* 9628 127
= 10337 9496
refl 10336
law 10339
subst 10338 442 9635 10035 10340
= 1 10337
* 9628 1
* 127 386
= 10343 10344
all 9518
spec 86 112 1299
spec 10346 17 10347
spec 10345 112 10348
subst 10342 10336 10330 10349 10340
subst 10335 10336 9882 10341 10350
subst 10335 9882 9638 9896 10351
refl 10331
law 10353
subst 10334 10330 9638 10352 10354
* 10134 1
* 5 9504
= 10356 10357
spec 85 112 9501
spec 10358 9635 10359
subst 10329 10331 9639 10355 10360
refl 10326
law 10362
subst 10328 10320 9639 10361 10363
+ 1 10323
= 10324 10365
= 10322 1
* 1 148
* 5 146
= 10369 59
spec 10033 5 10034
refl 10368
law 10372
subst 10370 148 9633 10371 10373
spec 10358 5 10359
subst 10367 10368 9634 10374 10375
refl 10321
law 10377
subst 10366 10319 9634 10376 10378
subst 10325 10326 10284 10364 10379
* 10134 25
+ 10322 10356
= 10381 10382
* 17 225
* 10384 8
* 10384 5
* 10384 1
+ 10386 10387
= 10385 10388
all 10389
spec 74 10130 1299
spec 10390 5 10391
spec 10383 9635 10392
subst 10318 10321 10284 10380 10393
refl 10315
law 10395
subst 10317 10309 10284 10394 10396
+ 1 10312
= 10313 10398
refl 10310
law 10400
subst 10399 10024 10014 10029 10401
subst 10314 10315 10285 10397 10402
* 10135 1
+ 59 10356
= 10404 10405
spec 79 10130 9092
spec 10406 9700 10407
subst 10283 10310 10285 10403 10408
subst 10283 10285 10140 10308 10409
refl 10280
law 10411
subst 10282 10274 10140 10410 10412
+ 1 10277
= 10278 10414
= 10276 1
* 51 9635
+ 9466 10417
* 51 9660
+ 898 10419
= 10420 1
+ 5 10417
+ 17 10419
= 10423 25
spec 56 9635 1299
refl 10422
law 10426
subst 10424 10417 9635 10425 10427
+ 1 10419
= 10420 10429
spec 56 5 1299
refl 10418
law 10432
subst 10430 9466 5 10431 10433
subst 10421 10422 9700 10428 10434
* 51 25
+ 898 55
= 10436 10437
* 51 8
+ 9466 55
= 10439 10440
all 10441
spec 74 51 1299
spec 10442 5 10443
spec 10438 9635 10444
subst 10416 10418 9700 10435 10445
refl 10275
law 10447
subst 10415 10273 9700 10446 10448
subst 10279 10280 10141 10413 10449
* 10136 1
+ 55 10404
= 10451 10452
spec 9182 10131 9183
spec 10453 9700 10454
subst 10138 10275 10141 10450 10455
subst 10138 10141 10061 10272 10456
* 10132 532
* 10136 9629
= 10459 10451
refl 10458
law 10461
subst 10460 532 9700 10039 10462
* 1 9629
= 9630 10464
= 666 1
+ 10131 51
+ 10135 51
= 10468 1
+ 51 10130
+ 1 10470
+ 5 341
+ 51 8
= 10472 10473
spec 34 1 1299
spec 33 51 10475
spec 10474 10130 10476
+ 10130 51
+ 1 10478
+ 10134 51
+ 5 10480
= 10481 8
+ 10134 1
+ 1 10134
= 10483 10484
spec 15 10130 1299
spec 10485 51 10486
refl 10479
law 10488
subst 10482 10478 10470 10487 10489
+ 10135 1
+ 5 10483
= 10491 10492
spec 22 10130 1980
spec 10493 51 10494
subst 10469 10479 10471 10490 10495
subst 10469 10471 10132 10477 10496
s 10131
= 1 10468
+ 10131 0
s 10500
+ 10135 0
s 10502
= 10503 193
add0 10131
law 10505
refl 10501
law 10507
subst 10504 10500 10131 10506 10508
addS 10131 0
law 10510
subst 10469 10501 10498 10509 10511
refl 10467
law 10513
subst 10499 10467 10498 10512 10514
= 666 193
= 231 1
* 3633 1
* 9160 5
= 10519 1
+ 55 386
+ 9466 9857
= 10522 1
+ 1 386
+ 5 9857
= 10525 8
spec 10033 1 10034
refl 10524
law 10528
subst 10526 386 10130 10527 10529
+ 1 9857
= 10522 10531
refl 10521
law 10533
subst 10532 55 1 9563 10534
subst 10523 10524 10131 10530 10535
* 9160 1
+ 55 9504
= 10537 10538
spec 9182 112 9183
spec 10539 1 10540
subst 10520 10521 10131 10536 10541
= 231 64
refl 251
law 10544
subst 10543 246 3633 3656 10545
subst 10517 10518 10131 10542 10546
refl 531
law 10548
subst 10516 251 10131 10547 10549
subst 10466 10498 10467 10515 10550
subst 10466 10467 10132 10497 10551
refl 533
law 10553
subst 10465 531 10132 10552 10554
subst 10129 10458 10133 10463 10555
subst 10129 10133 10061 10457 10556
refl 534
law 10558
subst 10128 533 10061 10557 10559
subst 9632 10062 9645 10127 10560
subst 9632 9645 538 10057 10561
gen 10562
gen 10563
gen 10564
gen 10565
mp 543 9627 10566
intro 10567
imp 512 8406
all 10569
imp 10570 89
all 10571
imp 10572 89
imp 204 10573
all 10574
spec 10574 1 1299
spec 92 1 1299
mp 92 10576 10577
intro 10578
imp 263 8406
all 10580
imp 10581 89
all 10582
imp 10583 89
imp 219 10584
imp 10574 10585
all 10586
imp 4370 521
all 10588
imp 10589 89
all 10590
imp 10591 89
imp 97 10592
ind 10574
* 6 112
s 10595
* 10596 1
* 279 0
s 10598
= 10597 10599
imp 10600 89
all 10601
imp 10602 89
imp 4370 10603
all 10604
spec 10590 0 1299
mp 10605 10606 4447
intro 10607
intro 10608
mp 10593 10594 10609
spec 8349 5 8350
mp 102 10611 8352
mp 219 10612 1299
mp 204 1299 10613
* 7869 17
s 10615
= 8414 10616
imp 10617 89
all 10618
imp 10619 89
imp 4469 10620
all 10621
imp 10622 89
all 10623
imp 10624 89
* 473 5
= 10626 8619
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
= 113 112
imp 10633 89
all 10634
imp 10635 89
* 588 5
= 10637 8631
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 4502 10644
imp 8557 10645
imp 7867 10646
imp 7860 10647
imp 7426 7917
imp 377 10649
all 10650
* 685 5
s 8657
= 10652 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 219 10660
imp 3668 10661
imp 10651 10662
imp 7913 10663
all 10664
= 341 593
imp 10666 89
all 10667
imp 10668 89
= 59 690
imp 10670 89
all 10671
imp 10672 89
imp 457 10673
imp 377 10674
all 10675
* 3557 5
* 3237 1
s 10678
= 10677 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 219 10686
imp 468 10687
imp 10676 10688
imp 10669 10689
all 10690
all 10691
spec 489 112 1299
spec 10692 17 10693
spec 10665 17 10694
spec 10648 5 10695
mp 453 10696 1299
mp 464 10697 1299
spec 92 17 1299
mp 10636 10698 10699
mp 916 10700 1299
* 8731 17
s 10702
= 8761 10703
imp 10704 89
all 10705
imp 10706 89
imp 4708 10707
all 10708
imp 10709 89
all 10710
imp 10711 89
= 7 1418
imp 10713 89
all 10714
imp 10715 89
* 3441 1
* 8160 17
s 10718
= 10717 10719
imp 10720 89
all 10721
imp 10722 89
imp 10716 10723
all 10724
imp 10725 89
all 10726
imp 10727 89
* 127 10703
+ 10729 17
* 8731 10730
s 10731
= 8761 10732
imp 10733 89
all 10734
imp 10735 89
imp 4708 10736
all 10737
* 17 8619
+ 10739 1
spec 10726 10740 1299
* 3557 1
= 10742 5
imp 10743 89
all 10744
imp 10745 89
s 8838
* 8468 10747
* 112 10747
+ 10749 5
* 7869 10750
s 10751
= 1 10732
* 8731 1
s 10754
* 127 10755
+ 10756 1
* 8731 10757
s 10758
* 8733 10755
= 10759 10760
* 8160 1
s 10762
* 5 10763
+ 10764 1
* 8160 10765
s 10766
* 8160 5
s 10768
* 10769 10763
= 10767 10770
all 10771
spec 500 7869 1299
spec 10772 112 10773
spec 10761 5 10774
refl 10752
law 10776
subst 10753 10752 10748 10775 10777
imp 1901 89
* 8733 10703
= 8761 10780
imp 10781 89
all 10782
imp 10783 89
* 8160 225
s 10785
= 10742 10786
imp 10787 89
all 10788
imp 10789 89
* 10786 5
= 10742 10791
imp 10792 89
all 10793
imp 10794 89
imp 10790 10795
= 8690 17
imp 10797 89
all 10798
imp 10799 89
= 8690 69
imp 10801 89
all 10802
imp 10803 89
imp 10800 10804
all 10805
* 193 586
s 10807
spec 397 10808 1299
spec 10806 8468 10809
spec 10796 10747 10810
= 10717 10786
imp 10812 89
all 10813
imp 10814 89
imp 8760 10815
spec 10816 1 1299
spec 209 127 4662
spec 399 127 4664
mp 4708 10819 1299
mp 3696 10818 10820
mp 10779 10821 1299
mp 3439 10817 10822
mp 8765 10811 10823
mp 10784 1299 10824
intro 10825
* 8160 112
s 10827
* 10786 10828
= 10717 10829
imp 10830 89
all 10831
imp 10832 89
subst 977 1 127 1299 3157
* 3892 1
= 10835 5
imp 10836 89
all 10837
imp 10838 89
* 10747 8468
= 1 10780
* 8733 1
* 1 8733
= 10842 10843
spec 66 8468 1299
spec 10844 10747 10845
refl 10748
law 10847
subst 10841 10748 10840 10846 10848
* 3363 1
= 10850 10703
imp 10851 89
all 10852
imp 10853 89
= 10835 10828
imp 10855 89
all 10856
imp 10857 89
* 10828 5
= 10835 10859
imp 10860 89
all 10861
imp 10862 89
imp 10858 10863
* 3982 1
= 10865 17
imp 10866 89
all 10867
imp 10868 89
= 10865 69
imp 10870 89
all 10871
imp 10872 89
imp 10869 10873
all 10874
spec 397 800 1299
spec 10875 10747 10876
spec 10864 8468 10877
* 800 17
= 10879 10747
spec 10852 17 1299
mp 10880 10881 1299
intro 10882
mp 10854 10878 10883
subst 10839 10840 10748 10849 10884
subst 10833 127 1 10834 10885
mp 10784 1299 10886
intro 10887
mp 10779 10826 10888
intro 10889
dne 10890
subst 10746 10748 10752 10778 10891
intro 10892
gen 10893
mp 10738 10741 10894
intro 10895
mp 10728 1299 10896
intro 10897
gen 10898
mp 10629 1299 10899
intro 10900
dne 10901
mp 10712 1299 10902
intro 10903
gen 10904
mp 10632 10701 10905
intro 10906
dne 10907
mp 10625 1299 10908
intro 10909
gen 10910
mp 10572 10614 10911
intro 10912
dne 10913
intro 10914
intro 10915
gen 10916
mp 10587 10610 10917
mp 10575 10579 10918
intro 10919
intro 10920
gen 10921
gen 10922
mp 530 10568 10923
intro 10924
s 148
* 17 10926
+ 10927 5
* 112 10928
s 10929
= 10930 1
* 17 17
* 5 10932
* 1 10933
* 1 17
+ 10935 9657
+ 10934 10936
+ 51 10937
s 442
* 10939 10926
= 1 10940
= 10940 1
+ 51 9657
+ 51 10935
* 10943 10944
+ 51 9635
+ 51 9633
* 10946 10947
= 10948 1
+ 10934 9657
+ 10944 10950
* 5 9638
+ 10952 9635
+ 10947 10953
= 10954 1
+ 10935 10950
+ 51 10956
+ 9633 10953
+ 51 10958
= 10959 341
+ 10952 1
+ 9633 10961
+ 9633 1
+ 10952 10963
= 10962 10964
+ 9658 8
+ 9658 1
+ 5 10967
= 10966 10968
all 10969
spec 34 10935 1299
spec 10970 10934 10971
spec 10965 9657 10972
refl 10957
law 10974
subst 10960 10956 10937 10973 10975
+ 10947 1
+ 51 10963
= 10977 10978
+ 9178 1
= 10980 10473
all 10981
spec 23 51 1299
spec 10982 10935 10983
spec 10979 10950 10984
subst 10955 10957 10938 10976 10985
* 51 10944
* 9657 10944
+ 10987 10988
* 51 10947
* 9635 10947
+ 10990 10991
= 10992 1
+ 10944 10988
+ 10947 10991
= 10995 10977
= 10991 1
+ 9657 10934
+ 9635 1
+ 1 9635
= 10999 11000
spec 15 9657 1299
spec 11001 10934 11002
* 9657 10935
+ 9954 11004
* 9635 51
* 9635 9633
+ 11006 11007
= 11008 1
+ 9657 11004
+ 9635 11007
= 11011 10999
= 11007 1
* 1 10932
* 5 11014
* 5 9637
* 17 11016
= 11017 1
* 64 10932
spec 9963 10932 9964
* 59 10932
* 69 9637
* 1 9637
= 11022 11023
= 70 10935
spec 66 5 1299
spec 11025 1 11026
refl 11021
law 11028
subst 11024 59 64 11027 11029
= 1 11022
* 148 1
* 112 59
= 11032 11033
all 11034
spec 86 5 1299
spec 11035 1 11036
spec 84 10932 11037
subst 11031 11021 11015 11038 11029
subst 11018 11021 11019 11030 11039
subst 11018 11019 10934 11020 11040
* 17 10935
* 5 11042
* 112 9633
* 17 11044
= 11045 70
= 11044 1
* 10935 17
* 9633 1
* 5 386
= 11049 11050
spec 85 17 9501
spec 11051 17 11052
* 70 17
* 148 112
= 11055 10130
= 386 10130
spec 66 17 1299
spec 11057 1 11058
refl 11054
law 11060
subst 11056 70 10935 11059 11061
= 1 11055
spec 9893 1 9894
spec 11034 17 11064
subst 11063 11054 11042 11065 11061
subst 11047 11054 11048 11062 11066
subst 11047 11048 11014 11053 11067
refl 11043
law 11069
subst 11046 11042 11014 11068 11070
* 17 386
= 9981 11072
spec 11035 17 11036
spec 11073 10935 11074
subst 11013 11043 11015 11071 11075
subst 11013 11015 10934 11041 11076
refl 11010
law 11078
subst 11012 11004 10934 11077 11079
+ 1 11007
= 11008 11081
spec 53 9657 1299
refl 11005
law 11084
subst 11082 9954 9657 11083 11085
subst 11009 11010 10998 11080 11086
* 9635 341
+ 11006 9981
= 11088 11089
* 9660 8
* 9660 5
+ 11092 9887
= 11091 11093
all 11094
spec 74 9657 1299
spec 11095 51 11096
spec 11090 10935 11097
subst 10997 11005 10998 11087 11098
subst 10997 10998 10950 11003 11099
refl 10994
law 11101
subst 10996 10988 10950 11100 11102
+ 1 10991
= 10992 11104
= 10990 1
* 51 51
* 51 10935
+ 11107 11108
* 51 9633
+ 11107 11110
= 11111 1
+ 51 11108
+ 51 11110
= 11114 341
spec 56 10935 1299
refl 11113
law 11117
subst 11115 11108 10935 11116 11118
+ 1 11110
= 11111 11120
spec 56 51 1299
refl 11109
law 11123
subst 11121 11107 51 11122 11124
subst 11112 11113 10944 11119 11125
* 51 341
+ 11107 55
= 11127 11128
spec 10442 51 10443
spec 11129 10935 11130
subst 11106 11109 10944 11126 11131
refl 10989
law 11133
subst 11105 10987 10944 11132 11134
subst 10993 10994 10951 11103 11135
* 10946 1
+ 55 9981
= 11137 11138
spec 9182 9657 9183
spec 11139 10944 11140
subst 10949 10989 10951 11136 11141
subst 10949 10951 10938 10986 11142
* 10943 491
* 10946 10926
= 11145 11137
= 10926 1
+ 10935 51
+ 1 9633
= 10963 11149
spec 15 10935 1299
spec 11150 51 11151
s 10935
+ 9633 51
= 1 11154
= 11154 1
+ 10935 0
s 11157
+ 9633 0
s 11159
= 11160 193
add0 10935
law 11162
refl 11158
law 11164
subst 11161 11157 10935 11163 11165
addS 10935 0
law 11167
subst 11156 11158 11153 11166 11168
refl 11148
law 11170
subst 11155 11148 11153 11169 11171
= 10926 193
refl 491
law 11174
subst 11173 70 10935 11059 11175
subst 11147 11153 11148 11172 11176
subst 11147 11148 10944 11152 11177
refl 11144
law 11179
subst 11146 491 10944 11178 11180
* 1 10926
= 10940 11182
= 10939 1
+ 9657 51
spec 11001 51 11002
s 9657
+ 9635 51
= 1 11188
= 11188 1
+ 9657 0
s 11191
+ 9635 0
s 11193
= 11194 193
add0 9657
law 11196
refl 11192
law 11198
subst 11195 11191 9657 11197 11199
addS 9657 0
law 11201
subst 11190 11192 11187 11200 11202
refl 11185
law 11204
subst 11189 11185 11187 11203 11205
= 10939 193
spec 11057 5 11058
refl 496
law 11209
subst 11207 69 9657 11208 11210
subst 11184 11187 11185 11206 11211
subst 11184 11185 10943 11186 11212
refl 497
law 11214
subst 11183 496 10943 11213 11215
subst 10942 11144 10945 11181 11216
subst 10942 10945 10938 11143 11217
subst 10941 497 10938 11218 11215
+ 10937 51
+ 9633 9635
+ 10952 11221
+ 11222 51
= 11223 1
+ 51 10936
+ 10934 11225
+ 10952 341
+ 51 10961
= 11227 11228
* 17 9663
+ 11230 8
+ 11230 1
+ 5 11232
= 11231 11233
all 11234
spec 34 10934 1299
spec 11235 51 11236
spec 11229 10936 11237
+ 10936 51
+ 10934 11239
+ 11221 51
+ 10952 11241
= 11242 10961
= 11241 1
+ 10935 10943
+ 9633 341
= 11246 10978
spec 10970 51 10971
spec 11247 9657 11248
+ 10935 11185
+ 9633 11188
= 11251 10963
refl 11250
law 11253
subst 11252 11185 10943 11186 11254
+ 11221 1
+ 9633 10999
= 11256 11257
+ 9658 5
+ 11259 1
= 11260 10966
all 11261
spec 23 10935 1299
spec 11262 9657 11263
spec 11258 51 11264
subst 11244 11250 11245 11255 11265
subst 11244 11245 11225 11249 11266
refl 11240
law 11268
subst 11243 11239 11225 11267 11269
+ 11222 1
+ 10952 11256
= 11271 11272
+ 11230 5
+ 11274 1
= 11275 11231
all 11276
spec 23 10934 1299
spec 11277 10936 11278
spec 11273 51 11279
subst 11224 11240 11226 11270 11280
subst 11224 11226 10938 11238 11281
s 10937
= 1 11223
+ 10937 0
s 11285
+ 11222 0
s 11287
= 11288 193
add0 10937
law 11290
refl 11286
law 11292
subst 11289 11285 10937 11291 11293
addS 10937 0
law 11295
subst 11224 11286 11283 11294 11296
refl 11220
law 11298
subst 11284 11220 11283 11297 11299
= 10930 193
= 10929 1
* 1 9657
+ 11303 5
+ 1 11304
* 17 11305
* 5 9635
+ 11307 17
+ 5 11308
* 112 11309
= 11310 1
* 17 11304
+ 70 11312
* 112 11308
+ 148 11314
= 11315 1
+ 10935 11312
+ 9633 11314
= 11318 10963
= 11314 1
* 17 11303
+ 11321 69
* 112 11307
+ 11323 442
= 11324 1
+ 10934 69
+ 10952 442
= 11327 10961
refl 11326
law 11329
subst 11328 69 9657 11208 11330
+ 1 442
= 11324 11332
= 11323 1
* 17 9657
* 1 11335
* 5 10330
= 11337 59
= 10330 1
* 9657 17
spec 11073 17 11074
* 69 17
= 10336 10130
refl 11342
law 11344
subst 11343 69 9657 11208 11345
= 1 10336
* 442 1
* 112 70
= 11348 11349
spec 9893 5 9894
spec 11350 17 11351
subst 11347 11342 11335 11352 11345
subst 11339 11342 11340 11346 11353
subst 11339 11340 10933 11341 11354
refl 11336
law 11356
subst 11338 11335 10933 11355 11357
* 10935 9657
spec 11051 9657 11052
* 70 9657
* 148 9635
= 11362 9636
refl 11361
law 11364
subst 11363 70 10935 11059 11365
= 1 11362
spec 11034 9657 11064
subst 11367 11361 11321 11368 11365
subst 11334 11361 11359 11366 11369
subst 11334 11359 11336 11360 11370
subst 11334 11336 10934 11358 11371
refl 11322
law 11373
subst 11333 11321 10934 11372 11374
subst 11325 11326 10950 11331 11375
+ 11307 1
* 112 11377
+ 11323 386
= 11378 11379
spec 9860 11303 9861
spec 11380 5 11381
subst 11320 11322 10950 11376 11382
refl 11317
law 11384
subst 11319 11312 10950 11383 11385
+ 1 11314
= 11315 11387
refl 11313
law 11389
subst 11388 70 10935 11059 11390
subst 11316 11317 10956 11386 11391
spec 9860 1 9861
spec 9028 11304 11393
subst 11311 11313 10956 11392 11394
subst 11311 10956 10937 10973 11395
= 10929 386
= 10928 1
+ 11304 1
+ 11308 5
= 11400 1
+ 11303 13
+ 11307 8
+ 5 11377
= 11403 11404
* 17 9660
+ 11406 8
+ 11406 1
+ 5 11408
= 11407 11409
all 11410
spec 34 11303 1299
spec 11411 1 11412
spec 11405 5 11413
+ 11303 8
+ 11307 18
= 11416 11377
refl 11415
law 11418
subst 11417 8 13 5763 11419
+ 11308 1
+ 11307 25
= 11421 11422
+ 11406 5
+ 11424 1
= 11425 11407
all 11426
spec 23 11303 1299
spec 11427 5 11428
spec 11423 1 11429
subst 11401 11415 11402 11420 11430
subst 11401 11402 11305 11414 11431
= 10928 13
= 10927 1
* 5 10944
* 17 10947
= 11436 1
+ 5 11303
spec 5761 11303 5762
* 5 10935
+ 9012 11440
* 17 9633
+ 9015 11442
= 11443 1
+ 5 11440
+ 17 11442
= 11446 25
= 11442 1
* 64 17
spec 9963 17 9964
* 59 17
* 69 112
= 11452 10130
refl 11451
law 11454
subst 11453 59 64 11027 11455
= 1 11452
spec 84 17 11037
subst 11457 11451 11440 11458 11455
subst 11448 11451 11449 11456 11459
subst 11448 11449 11303 11450 11460
refl 11445
law 11462
subst 11447 11440 11303 11461 11463
+ 1 11442
= 11443 11465
refl 11441
law 11467
subst 11466 9012 5 9038 11468
subst 11444 11445 11438 11464 11469
spec 9045 10935 9046
subst 11437 11441 11438 11470 11471
subst 11437 11438 11304 11439 11472
= 10927 70
refl 492
law 11475
subst 11474 491 10944 11178 11476
subst 11434 11435 11304 11473 11477
refl 493
law 11479
subst 11433 492 11304 11478 11480
subst 11398 11399 11305 11432 11481
refl 494
law 11483
subst 11397 493 11305 11482 11484
subst 11302 11306 10937 11396 11485
refl 495
law 11487
subst 11301 494 10937 11486 11488
subst 10931 11283 11220 11300 11489
subst 10931 11220 10938 11282 11490
subst 10931 10938 497 11219 11491
gen 11492
gen 11493
gen 11494
mp 501 10925 11495
intro 11496
* 3073 5
* 800 1
s 11499
= 11498 11500
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
= 58 225
imp 11508 89
all 11509
spec 7866 193 1299
mp 345 11511 5102
imp 635 186
imp 7714 11513
spec 4436 17 4437
spec 11514 112 11515
+ 193 5
= 11517 17
spec 510 5 1299
+ 6 17
= 11520 1
+ 51 13
+ 168 5
= 1 11523
= 11523 1
+ 4994 5
= 11526 1
+ 51 18
= 11528 341
refl 10473
law 11530
subst 11529 8 13 5763 11531
+ 4994 1
+ 51 25
= 11533 11534
spec 10982 5 10983
spec 11535 1 11536
subst 11527 10473 11522 11532 11537
= 11523 13
= 168 1
spec 5761 51 5762
= 1 4983
= 4983 1
= 5004 193
add0 5
law 11545
refl 3165
law 11547
subst 11544 3164 5 11546 11548
addS 5 0
law 11550
subst 11543 3165 6 11549 11551
refl 4991
law 11553
subst 11542 4991 6 11552 11554
subst 11540 4991 9178 11541 11555
refl 7
law 11557
subst 11539 6 9178 11556 11558
subst 11525 10980 11522 11538 11559
subst 11524 7 11522 11560 11558
+ 341 5
spec 10982 1 10983
spec 10981 5 11563
= 11520 42
refl 11517
law 11566
subst 11565 193 341 5100 11567
subst 11521 11562 11522 11564 11568
subst 11521 11522 7 11561 11569
subst 11521 7 17 1299 11570
mp 11518 11519 11571
intro 11572
mp 512 11516 11573
mp 1075 11574 1299
mp 4502 11512 11575
* 8020 5
s 10850
= 11577 11578
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
* 3073 1
* 3072 3072
* 3072 11587
s 11588
= 11586 11589
imp 11590 89
all 11591
= 341 3072
imp 11593 89
all 11594
imp 11595 89
spec 440 469 1299
= 341 231
imp 11598 89
all 11599
imp 11600 89
imp 377 11601
imp 8565 11602
spec 384 168 1299
spec 11603 225 11604
mp 8561 11605 8596
mp 7913 11606 1299
mp 11596 11597 11607
* 226 690
s 11609
* 11610 5
s 10835
= 11611 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
* 223 17
* 223 8019
* 11620 11621
+ 11622 5
* 8020 11623
= 11624 11578
imp 11625 89
all 11626
imp 11627 89
* 246 5
* 246 3072
* 11629 11630
+ 11631 1
spec 11617 11632 1299
* 3073 11632
* 800 11631
s 11635
= 11634 11636
spec 11626 11631 1299
= 11624 1
* 3073 11631
+ 11640 11586
* 8020 11622
+ 11642 11577
= 11643 1
+ 11640 11589
* 8019 8019
* 8019 11646
s 11647
+ 11642 11648
= 11649 1
* 587 11631
s 11651
+ 11640 11652
* 849 11622
s 11654
+ 11642 11655
= 11656 1
+ 3073 587
* 11658 11631
s 11659
+ 8020 849
* 11661 11622
s 11662
* 1 11622
s 11664
= 11663 11665
= 1 3363
= 3363 1
+ 246 168
* 11669 586
s 11670
+ 223 246
* 11672 593
s 11673
= 11674 1
+ 3072 587
s 11676
= 1 11661
+ 8020 1
+ 8019 1
s 11680
= 11679 11681
spec 11 3072 1299
spec 11682 587 11683
refl 11658
law 11685
subst 11678 11658 11677 11684 11686
= 11674 193
* 11672 1
+ 234 251
= 11689 11690
+ 226 5
* 11692 1
* 226 1
+ 11694 59
= 11693 11695
all 11696
spec 80 246 1299
spec 11697 168 11698
spec 11691 586 11699
refl 11671
law 11701
subst 11688 11670 11676 11700 11702
subst 11675 11677 11658 11687 11703
* 1 593
s 11705
= 3363 11706
+ 246 17
s 11708
= 1 11672
addS 246 17
law 11711
refl 11669
law 11713
subst 11710 11669 11709 11712 11714
= 226 193
+ 223 112
= 1 11717
refl 11708
law 11719
subst 11718 11708 127 1299 11720
refl 223
law 11722
subst 11716 127 11708 11721 11723
subst 9190 11709 11669 11715 11724
refl 800
law 11726
subst 11707 223 11669 11725 11727
subst 11668 11671 11658 11704 11728
subst 11667 800 11658 11729 11727
refl 11660
law 11731
subst 11666 11658 800 11730 11732
+ 11640 11651
s 11734
+ 11642 11654
s 11736
= 11737 193
= 1 11662
* 11661 1
* 8020 1
* 849 1
+ 11741 11742
= 11740 11743
+ 11610 5
* 11745 1
* 11610 1
+ 11747 59
= 11746 11748
all 11749
spec 80 3073 1299
spec 11750 587 11751
spec 11744 11631 11752
refl 11659
law 11754
subst 11739 11659 11734 11753 11755
refl 11735
law 11757
subst 11738 11734 11659 11756 11758
addS 11640 11651
law 11760
subst 11657 11735 11660 11759 11761
subst 11657 11660 11636 11733 11762
+ 11642 193
= 11649 11764
= 1 11654
= 11654 1
* 168 11629
* 586 11630
* 11768 11769
* 593 11621
* 1 11771
= 11772 11647
* 246 11620
= 1 11774
= 11774 1
* 168 5
* 246 11777
* 246 17
* 223 11779
= 11780 234
refl 11778
law 11782
subst 11781 11777 586 1299 11783
+ 11307 9633
+ 9657 11785
+ 5 11786
= 1 11780
= 11780 1
+ 5 9657
* 3633 11790
* 9160 9640
= 11792 1
+ 11790 11785
+ 9640 1
+ 17 10999
= 11795 11796
spec 5808 9657 5809
spec 11797 11785 11798
* 51 11790
* 112 11790
+ 11800 11801
* 51 9640
* 127 9640
+ 11803 11804
= 11805 1
+ 11790 11801
+ 9640 11804
= 11808 11795
= 11804 1
+ 9633 11307
+ 1 9658
= 10967 11812
spec 15 9633 1299
spec 11813 11307 11814
* 112 9657
+ 148 11816
* 127 9635
+ 146 11818
= 11819 1
+ 9633 11816
+ 9658 11818
= 11822 10967
= 11818 1
* 5 442
* 17 9628
= 11826 70
refl 11825
law 11828
subst 11827 442 9635 10035 11829
* 9633 17
* 9658 1
* 17 9504
= 11832 11833
spec 11035 112 11036
spec 11834 17 11835
* 148 17
* 146 112
= 11838 10130
refl 11837
law 11840
subst 11839 148 9633 10371 11841
= 1 11838
* 146 1
* 127 70
= 11844 11845
spec 10346 5 10347
spec 11846 17 11847
subst 11843 11837 11816 11848 11841
subst 11824 11837 11831 11842 11849
subst 11824 11831 11825 11836 11850
subst 11824 11825 11307 11830 11851
refl 11821
law 11853
subst 11823 11816 11307 11852 11854
+ 1 11818
= 11819 11856
refl 11817
law 11858
subst 11857 148 9633 10371 11859
subst 11820 11821 11811 11855 11860
* 127 25
+ 146 9504
= 11862 11863
* 225 8
+ 9506 9175
= 11865 11866
all 11867
spec 74 112 1299
spec 11868 5 11869
spec 11864 9657 11870
subst 11810 11817 11811 11861 11871
subst 11810 11811 11785 11815 11872
refl 11807
law 11874
subst 11809 11801 11785 11873 11875
+ 1 11804
= 11805 11877
= 11803 1
* 51 9657
+ 9466 11880
+ 898 10417
= 11882 1
+ 5 11880
+ 17 10417
= 11885 25
spec 56 9657 1299
refl 11884
law 11888
subst 11886 11880 9657 11887 11889
+ 1 10417
= 11882 11891
refl 11881
law 11893
subst 11892 9466 5 10431 11894
subst 11883 11884 11790 11890 11895
spec 10438 9657 10444
subst 11879 11881 11790 11896 11897
refl 11802
law 11899
subst 11878 11800 11790 11898 11900
subst 11806 11807 11794 11876 11901
spec 10539 11790 10540
subst 11793 11802 11794 11902 11903
subst 11793 11794 11787 11799 11904
* 3633 11777
* 9160 11779
= 11907 10537
= 11779 1
* 4994 5
* 3633 17
= 11911 1
+ 9466 69
+ 898 442
= 11914 1
+ 5 69
+ 17 442
= 11917 25
refl 11916
law 11919
subst 11918 69 9657 11208 11920
= 11914 11332
refl 11913
law 11923
subst 11922 9466 5 10431 11924
subst 11915 11916 11790 11921 11925
= 10518 10521
spec 9182 17 9183
spec 11927 5 11928
subst 11912 11913 11790 11926 11929
= 11779 10935
refl 11777
law 11932
subst 11931 168 4994 5015 11933
subst 11909 11910 11790 11930 11934
refl 11906
law 11936
subst 11908 11777 11790 11935 11937
* 1 11779
= 11780 11939
subst 11940 246 3633 3656 11783
subst 11789 11906 11791 11938 11941
subst 11789 11791 11787 11905 11942
subst 11788 11778 11787 11943 11783
+ 5 9633
* 4994 11945
+ 17 9658
* 3633 11947
= 11948 1
+ 9657 11307
+ 11945 11950
+ 9635 11406
+ 11947 11952
= 11953 1
+ 9633 11950
+ 5 11955
+ 9658 11952
+ 17 11957
= 11958 25
= 11957 1
+ 9657 11811
+ 9658 11406
+ 9635 11962
= 11963 10999
refl 11961
law 11965
subst 11964 11811 11785 11815 11966
+ 9658 10999
+ 9635 10967
= 11968 11969
+ 9773 8
+ 9773 1
+ 5 11972
= 11971 11973
all 11974
spec 34 9633 1299
spec 11975 9657 11976
spec 11970 11307 11977
subst 11960 11961 11786 11967 11978
refl 11956
law 11980
subst 11959 11955 11786 11979 11981
+ 11947 1
+ 17 10967
= 11983 11984
spec 5808 9633 5809
spec 11985 11950 11986
subst 11954 11956 11787 11982 11987
* 51 11945
* 17 11945
+ 11989 11990
* 51 11947
* 112 11947
+ 11992 11993
= 11994 1
+ 11945 11990
+ 11947 11993
= 11997 11983
= 11993 1
+ 69 11442
* 112 9658
+ 442 12001
= 12002 1
+ 9657 11442
+ 9635 12001
= 12005 10999
= 12001 1
* 9657 112
spec 11073 112 11074
* 442 127
= 12010 9496
refl 11452
law 12012
subst 12011 69 9657 11208 12013
= 1 12010
spec 11350 112 11351
subst 12015 11452 11442 12016 12013
subst 12007 11452 12008 12014 12017
subst 12007 12008 11307 12009 12018
refl 12004
law 12020
subst 12006 11442 11307 12019 12021
+ 1 12001
= 12002 12023
refl 12000
law 12025
subst 12024 69 9657 11208 12026
subst 12003 12004 11950 12022 12027
* 112 25
+ 442 386
= 12029 12030
spec 9860 5 9861
spec 12031 9633 12032
subst 11999 12000 11950 12028 12033
refl 11996
law 12035
subst 11998 11990 11950 12034 12036
+ 1 11993
= 11994 12038
= 11992 1
+ 9466 11110
* 51 9658
+ 898 12042
= 12043 1
+ 5 11110
+ 17 12042
= 12046 25
spec 56 9633 1299
refl 12045
law 12049
subst 12047 11110 9633 12048 12050
+ 1 12042
= 12043 12052
refl 12041
law 12054
subst 12053 9466 5 10431 12055
subst 12044 12045 11945 12051 12056
spec 10438 9633 10444
subst 12040 12041 11945 12057 12058
refl 11991
law 12060
subst 12039 11989 11945 12059 12061
subst 11995 11996 11951 12037 12062
spec 11927 11945 11928
subst 11949 11991 11951 12063 12064
subst 11949 11951 11787 11988 12065
* 4994 11629
* 3633 11620
= 12068 10518
= 11620 1
* 3633 5
* 9160 17
= 12072 1
+ 9466 148
+ 898 146
= 12075 1
+ 5 148
+ 17 146
= 12078 25
refl 12077
law 12080
subst 12079 148 9633 10371 12081
+ 1 146
= 12075 12083
refl 12074
law 12085
subst 12084 9466 5 10431 12086
subst 12076 12077 11945 12082 12087
spec 10539 5 10540
subst 12073 12074 11945 12088 12089
= 11620 10935
refl 11629
law 12092
subst 12091 246 3633 3656 12093
subst 12070 12071 11945 12090 12094
refl 12067
law 12096
subst 12069 11629 11945 12095 12097
* 1 11620
= 11774 12099
refl 11768
law 12101
subst 12100 168 4994 5015 12102
subst 11776 12067 11946 12098 12103
subst 11776 11946 11787 12066 12104
subst 11776 11787 11778 11944 12105
subst 11776 11778 3072 11784 12106
subst 11775 11768 3072 12107 12102
* 8019 1
= 12109 11647
= 1 11771
= 11771 1
* 586 246
* 12113 3072
* 593 223
* 12115 8019
* 1 8019
= 12116 12117
* 593 1
= 12119 11705
spec 66 586 1299
spec 12120 246 12121
refl 12114
law 12123
subst 12118 12113 3072 12122 12124
= 1 12116
* 12115 1
* 593 234
= 12127 12128
* 690 5
* 12130 1
* 690 59
= 12131 12132
all 12133
spec 86 586 1299
spec 12134 246 12135
spec 12129 3072 12136
subst 12126 12114 11769 12137 12124
subst 12112 12114 11587 12125 12138
refl 11769
law 12140
subst 12111 11769 11587 12139 12141
refl 11588
law 12143
subst 12110 11587 11769 12142 12144
subst 11773 3072 11768 12108 12145
* 11620 1
* 849 12147
* 11774 12119
= 12148 12149
* 784 59
* 690 1
* 231 12152
= 12151 12153
all 12154
* 226 17
* 12156 59
* 7228 70
= 12157 12158
all 12159
all 12160
spec 448 168 1299
spec 12161 586 12162
spec 12155 11629 12163
spec 12150 11630 12164
subst 11767 11770 11588 12146 12165
refl 11651
law 12167
subst 11766 11651 11588 12166 12168
refl 11645
law 12170
subst 11765 11588 11651 12169 12171
subst 11650 11653 11636 11763 12172
+ 11642 1
= 11643 12174
refl 11641
law 12176
subst 12175 11586 11589 1299 12177
subst 11644 11645 11636 12173 12178
+ 11622 1
* 8020 12180
+ 11642 11741
= 12181 12182
* 11610 8
+ 11611 11747
= 12184 12185
all 12186
spec 74 3073 1299
spec 12187 11631 12188
spec 12183 1 12189
subst 11639 11641 11636 12179 12190
mp 11637 11638 12191
intro 12192
mp 11628 11633 12193
intro 12194
mp 11619 1299 12195
intro 12196
gen 12197
mp 11592 11608 12198
intro 12199
dne 12200
mp 11585 1299 12201
intro 12202
gen 12203
mp 11510 11576 12204
intro 12205
dne 12206
mp 11507 1299 12207
intro 12208
gen 12209
mp 218 1299 12210
intro 12211
dne 12212
intro 12213
intro 12214
intro 12215
intro 12216
gen 12217
gen 12218
gen 12219
gen 12220
mp 490 11497 12221
intro 12222
* 9628 69
= 12224 1
* 112 83
* 112 69
* 127 12227
= 12228 1
* 112 9962
* 146 148
= 1 12231
spec 11846 70 11847
refl 444
law 12234
subst 12232 444 12230 12233 12235
= 12228 9504
= 12227 1
* 17 148
= 1 12239
= 12239 1
= 12239 70
refl 9962
law 12243
subst 12242 70 10935 11059 12244
subst 12241 11440 11303 11461 12245
subst 12240 9962 11303 12246 12244
* 17 64
= 11816 1
* 1 69
= 11825 59
refl 12250
law 12252
subst 12251 69 9657 11208 12253
* 10935 5
spec 11051 5 11052
* 70 5
= 11837 10935
refl 12257
law 12259
subst 12258 70 10935 11059 12260
= 1 11837
spec 11034 5 11064
subst 12262 12257 12248 12263 12260
subst 12249 12257 12255 12261 12264
subst 12249 12255 12250 12256 12265
subst 12249 12250 11303 12254 12266
= 12227 386
refl 83
law 12269
subst 12268 59 64 11027 12270
subst 12238 12248 11303 12267 12271
subst 12238 11303 9962 12247 12272
refl 12226
law 12274
subst 12237 83 9962 12273 12275
subst 12229 12230 444 12236 12276
spec 10345 59 10348
subst 12225 12226 444 12277 12278
gen 12279
gen 12280
gen 12281
gen 12282
mp 449 12223 12283
intro 12284
spec 431 1 1299
mp 377 12286 1299
* 168 1
* 17 10932
s 12289
= 12288 12290
imp 12291 89
all 12292
imp 12293 89
s 59
* 6 12295
= 12296 435
spec 12292 12295 1299
s 64
* 193 12299
* 1 1
* 1 12301
s 12302
= 12300 12303
subst 1396 5 193 1299 1398
s 6
* 6 5
s 12307
* 12306 12308
= 12309 1
+ 12301 12302
+ 12301 12311
+ 12301 12312
+ 1 12313
+ 1 12314
+ 1 12315
+ 51 12316
+ 51 12317
* 193 193
* 193 12319
s 12320
* 6 6
* 6 12322
s 12323
= 1 12324
= 12324 1
+ 12317 51
+ 433 434
+ 433 12328
+ 433 12329
+ 5 12330
+ 5 12331
+ 5 12332
+ 51 12333
+ 12334 51
= 12335 1
+ 12316 51
+ 51 12337
+ 12333 51
+ 51 12339
= 12340 341
= 12339 1
+ 51 12315
+ 1 12343
spec 10474 12315 10476
+ 12315 51
+ 1 12346
+ 12332 51
+ 5 12348
= 12349 8
= 12348 1
+ 51 12314
+ 1 12352
spec 10474 12314 10476
+ 12314 51
+ 1 12355
+ 12331 51
+ 5 12357
= 12358 8
= 12357 1
+ 51 12313
+ 1 12361
spec 10474 12313 10476
+ 12313 51
+ 1 12364
+ 12330 51
+ 5 12366
= 12367 8
= 12366 1
+ 51 12312
+ 12301 12370
+ 433 341
+ 433 1
+ 51 12373
= 12372 12374
+ 10932 8
+ 10932 1
+ 5 12377
= 12376 12378
all 12379
spec 34 12301 1299
spec 12380 51 12381
spec 12375 12312 12382
+ 12312 51
+ 12301 12384
+ 12329 51
+ 433 12386
= 12387 12373
= 12386 1
+ 51 12311
+ 12301 12390
spec 12375 12311 12382
+ 12311 51
+ 12301 12393
+ 12328 51
+ 433 12395
= 12396 12373
= 12395 1
+ 51 12302
+ 12301 12399
spec 12375 12302 12382
+ 12302 51
+ 12301 12402
+ 434 51
+ 433 12404
= 12405 12373
+ 434 1
+ 1 434
= 12407 12408
spec 15 12302 1299
spec 12409 51 12410
refl 12403
law 12412
subst 12406 12402 12399 12411 12413
+ 12328 1
+ 433 12407
= 12415 12416
+ 10932 5
+ 12418 1
= 12419 12376
all 12420
spec 23 12301 1299
spec 12421 12302 12422
spec 12417 51 12423
subst 12398 12403 12400 12414 12424
subst 12398 12400 12390 12401 12425
refl 12394
law 12427
subst 12397 12393 12390 12426 12428
+ 12329 1
+ 433 12415
= 12430 12431
spec 12421 12311 12422
spec 12432 51 12433
subst 12389 12394 12391 12429 12434
subst 12389 12391 12370 12392 12435
refl 12385
law 12437
subst 12388 12384 12370 12436 12438
+ 12330 1
+ 433 12430
= 12440 12441
spec 12421 12312 12422
spec 12442 51 12443
subst 12369 12385 12371 12439 12444
subst 12369 12371 12361 12383 12445
refl 12365
law 12447
subst 12368 12364 12361 12446 12448
+ 12331 1
+ 5 12440
= 12450 12451
spec 22 12313 1980
spec 12452 51 12453
subst 12360 12365 12362 12449 12454
subst 12360 12362 12352 12363 12455
refl 12356
law 12457
subst 12359 12355 12352 12456 12458
+ 12332 1
+ 5 12450
= 12460 12461
spec 22 12314 1980
spec 12462 51 12463
subst 12351 12356 12353 12459 12464
subst 12351 12353 12343 12354 12465
refl 12347
law 12467
subst 12350 12346 12343 12466 12468
+ 12333 1
+ 5 12460
= 12470 12471
spec 22 12315 1980
spec 12472 51 12473
subst 12342 12347 12344 12469 12474
subst 12342 12344 12317 12345 12475
refl 12338
law 12477
subst 12341 12337 12317 12476 12478
+ 12334 1
+ 51 12470
= 12480 12481
spec 10982 12316 10983
spec 12482 51 12483
subst 12336 12338 12318 12479 12484
s 12317
= 1 12335
+ 12317 0
s 12488
+ 12334 0
s 12490
= 12491 193
add0 12317
law 12493
refl 12489
law 12495
subst 12492 12488 12317 12494 12496
addS 12317 0
law 12498
subst 12336 12489 12486 12497 12499
refl 12327
law 12501
subst 12487 12327 12486 12500 12502
= 12324 193
= 12323 1
+ 1 12301
+ 1 12506
+ 51 12507
* 341 12508
+ 5 433
+ 5 12510
+ 51 12511
* 9178 12512
= 12513 1
+ 1 12312
+ 12508 12515
+ 5 12329
+ 12512 12517
= 12518 1
+ 12507 12515
+ 51 12520
+ 12511 12517
+ 51 12522
= 12523 341
= 12522 1
+ 12506 12515
+ 1 12526
+ 12510 12517
+ 5 12528
= 12529 8
= 12528 1
+ 12301 12515
+ 1 12532
+ 433 12517
+ 5 12534
= 12535 8
+ 433 8
+ 5 12373
= 12537 12538
spec 12380 1 12381
spec 12539 12312 12540
refl 12533
law 12542
subst 12536 12532 12314 12541 12543
+ 12510 1
= 12545 12538
spec 22 12301 1980
spec 12546 12515 12547
subst 12531 12533 12315 12544 12548
refl 12527
law 12550
subst 12530 12526 12315 12549 12551
+ 12511 1
+ 5 12545
= 12553 12554
spec 22 12506 1980
spec 12555 12515 12556
subst 12525 12527 12316 12552 12557
refl 12521
law 12559
subst 12524 12520 12316 12558 12560
+ 12512 1
+ 51 12553
= 12562 12563
spec 10982 12507 10983
spec 12564 12515 12565
subst 12519 12521 12317 12561 12566
* 51 12508
* 1 12508
+ 12568 12569
* 51 12512
* 5 12512
+ 12571 12572
= 12573 1
+ 12508 12569
+ 12512 12572
= 12576 12562
= 12572 1
* 1 12507
+ 52 12579
* 5 12511
+ 9012 12581
= 12582 1
+ 1 12579
+ 5 12581
= 12585 8
= 12581 1
* 1 12506
+ 12301 12588
* 5 12510
+ 433 12590
= 12591 12373
* 5 8
+ 433 59
= 12593 12594
spec 73 1 9066
spec 12595 12301 12596
refl 12589
law 12598
subst 12592 12588 12311 12597 12599
spec 12595 12506 12596
subst 12587 12589 12312 12600 12601
refl 12584
law 12603
subst 12586 12579 12312 12602 12604
+ 1 12581
= 12582 12606
refl 12580
law 12608
subst 12607 52 1 9074 12609
subst 12583 12584 12515 12605 12610
spec 9081 12507 9082
subst 12578 12580 12515 12611 12612
refl 12575
law 12614
subst 12577 12569 12515 12613 12615
+ 1 12572
= 12573 12617
= 12571 1
* 51 12507
+ 11107 12620
* 51 12511
+ 11107 12622
= 12623 1
+ 51 12620
+ 51 12622
= 12626 341
= 12622 1
* 51 12506
+ 55 12629
* 51 12510
+ 9466 12631
= 12632 1
+ 1 12629
+ 5 12631
= 12635 8
= 12631 1
* 51 12301
+ 55 12638
* 51 433
+ 9466 12640
= 12641 1
+ 1 12638
+ 5 12640
= 12644 8
spec 56 12301 1299
refl 12643
law 12647
subst 12645 12638 12301 12646 12648
+ 1 12640
= 12641 12650
refl 12639
law 12652
subst 12651 55 1 9563 12653
subst 12642 12643 12506 12649 12654
spec 10442 1 10443
spec 10441 12301 12656
subst 12637 12639 12506 12655 12657
refl 12634
law 12659
subst 12636 12629 12506 12658 12660
+ 1 12631
= 12632 12662
refl 12630
law 12664
subst 12663 55 1 9563 12665
subst 12633 12634 12507 12661 12666
spec 10441 12506 12656
subst 12628 12630 12507 12667 12668
refl 12625
law 12670
subst 12627 12620 12507 12669 12671
+ 1 12622
= 12623 12673
refl 12621
law 12675
subst 12674 11107 51 11122 12676
subst 12624 12625 12508 12672 12677
spec 11129 12507 11130
subst 12619 12621 12508 12678 12679
refl 12570
law 12681
subst 12618 12568 12508 12680 12682
subst 12574 12575 12516 12616 12683
spec 9182 1 9183
spec 9181 12508 12685
subst 12514 12570 12516 12684 12686
subst 12514 12516 12317 12567 12687
* 341 12319
* 9178 12322
= 12690 9179
= 12322 1
* 341 341
* 9178 9178
= 12694 1
+ 341 12506
spec 10981 12506 11563
* 1 341
+ 11127 12698
* 51 9178
* 5 9178
+ 12700 12701
= 12702 1
+ 341 12698
+ 9178 12701
= 12705 10980
= 12701 1
+ 52 12301
+ 9012 433
+ 1 433
= 12709 12710
refl 12708
law 12712
subst 12711 52 1 9074 12713
spec 9081 1 9082
subst 12707 12708 12506 12714 12715
refl 12704
law 12717
subst 12706 12698 12506 12716 12718
+ 1 12701
= 12702 12720
= 12700 1
+ 11107 9466
= 12723 1
+ 51 55
+ 51 9466
= 12726 341
refl 12725
law 12728
subst 12727 55 1 9563 12729
+ 1 9466
= 12723 12731
refl 11128
law 12733
subst 12732 11107 51 11122 12734
subst 12724 12725 341 12730 12735
spec 11129 1 11130
subst 12722 11128 341 12736 12737
refl 12699
law 12739
subst 12721 11127 341 12738 12740
subst 12703 12704 12696 12719 12741
spec 9181 341 12685
subst 12695 12699 12696 12742 12743
subst 12695 12696 12508 12697 12744
* 341 193
* 9178 6
= 12747 9179
refl 12746
law 12749
subst 12748 193 341 5100 12750
* 1 6
= 12322 12752
refl 12319
law 12754
subst 12753 193 341 5100 12755
subst 12692 12746 12693 12751 12756
subst 12692 12693 12508 12745 12757
refl 12689
law 12759
subst 12691 12319 12508 12758 12760
* 1 12322
= 12323 12762
refl 12320
law 12764
subst 12763 193 341 5100 12765
subst 12505 12689 12509 12761 12766
subst 12505 12509 12317 12688 12767
refl 12321
law 12769
subst 12504 12320 12317 12768 12770
subst 12326 12486 12327 12503 12771
subst 12326 12327 12318 12485 12772
subst 12325 12321 12318 12773 12770
+ 51 341
+ 51 12506
* 12775 12776
+ 51 9178
+ 51 12510
* 12778 12779
= 12780 1
+ 1 12515
+ 51 12782
+ 12776 12783
+ 5 12517
+ 51 12785
+ 12779 12786
= 12787 1
+ 12506 12783
+ 51 12789
+ 12510 12786
+ 51 12791
= 12792 341
= 12791 1
+ 12301 12783
+ 1 12795
+ 433 12786
+ 5 12797
= 12798 8
= 12797 1
+ 12301 12782
+ 51 12801
+ 433 12785
+ 51 12803
= 12804 341
= 12803 1
spec 12539 12515 12540
subst 12806 12533 12315 12544 12807
refl 12802
law 12809
subst 12805 12801 12315 12808 12810
spec 12375 12782 12382
subst 12800 12802 12343 12811 12812
refl 12796
law 12814
subst 12799 12795 12343 12813 12815
spec 12546 12783 12547
subst 12794 12796 12344 12816 12817
subst 12794 12344 12317 12345 12818
refl 12790
law 12820
subst 12793 12789 12317 12819 12821
+ 12779 1
+ 51 12545
= 12823 12824
spec 10982 12506 10983
spec 12825 12783 12826
subst 12788 12790 12318 12822 12827
* 51 12776
* 341 12776
+ 12829 12830
* 51 12779
* 9178 12779
+ 12832 12833
= 12834 1
+ 12776 12830
+ 12779 12833
= 12837 12823
= 12833 1
+ 1 12311
+ 12776 12840
+ 5 12328
+ 12779 12842
= 12843 1
+ 12506 12840
+ 51 12845
+ 12510 12842
+ 51 12847
= 12848 341
= 12847 1
+ 12301 12840
+ 1 12851
+ 433 12842
+ 5 12853
= 12854 8
spec 12539 12311 12540
refl 12852
law 12857
subst 12855 12851 12515 12856 12858
spec 12546 12840 12547
subst 12850 12852 12782 12859 12860
refl 12846
law 12862
subst 12849 12845 12782 12861 12863
spec 12825 12840 12826
subst 12844 12846 12783 12864 12865
* 1 12776
+ 12829 12867
* 5 12779
+ 12832 12869
= 12870 1
+ 12776 12867
+ 12779 12869
= 12873 12823
= 12869 1
+ 52 12588
+ 9012 12590
= 12877 1
+ 1 12588
+ 5 12590
= 12880 8
refl 12879
law 12882
subst 12881 12588 12311 12597 12883
+ 1 12590
= 12877 12885
refl 12876
law 12887
subst 12886 52 1 9074 12888
subst 12878 12879 12840 12884 12889
spec 9081 12506 9082
subst 12875 12876 12840 12890 12891
refl 12872
law 12893
subst 12874 12867 12840 12892 12894
+ 1 12869
= 12870 12896
= 12832 1
+ 11107 12629
+ 11107 12631
= 12900 1
+ 51 12629
+ 51 12631
= 12903 341
refl 12902
law 12905
subst 12904 12629 12506 12658 12906
= 12900 12662
refl 12899
law 12909
subst 12908 11107 51 11122 12910
subst 12901 12902 12776 12907 12911
spec 11129 12506 11130
subst 12898 12899 12776 12912 12913
refl 12868
law 12915
subst 12897 12829 12776 12914 12916
subst 12871 12872 12841 12895 12917
spec 9181 12776 12685
subst 12839 12868 12841 12918 12919
subst 12839 12841 12783 12866 12920
refl 12836
law 12922
subst 12838 12830 12783 12921 12923
+ 1 12833
= 12834 12925
refl 12831
law 12927
subst 12926 12829 12776 12914 12928
subst 12835 12836 12784 12924 12929
* 12778 1
+ 55 9179
= 12931 12932
spec 9182 341 9183
spec 12933 12776 12934
subst 12781 12831 12784 12930 12935
subst 12781 12784 12318 12828 12936
* 193 1
s 12938
* 12775 12939
* 12778 12308
= 12941 12931
= 12308 1
+ 12506 51
+ 12510 51
= 12945 1
+ 51 12301
+ 1 12947
spec 10474 12301 10476
+ 12301 51
+ 1 12950
+ 433 51
+ 5 12952
= 12953 8
= 12373 12710
spec 15 12301 1299
spec 12955 51 12956
refl 12951
law 12958
subst 12954 12950 12947 12957 12959
spec 12546 51 12547
subst 12946 12951 12948 12960 12961
subst 12946 12948 12776 12949 12962
s 12506
= 1 12945
+ 12506 0
s 12966
+ 12510 0
s 12968
= 12969 193
add0 12506
law 12971
refl 12967
law 12973
subst 12970 12966 12506 12972 12974
addS 12506 0
law 12976
subst 12946 12967 12964 12975 12977
refl 12944
law 12979
subst 12965 12944 12964 12978 12980
= 12308 193
= 12307 1
* 341 1
* 9178 5
= 12985 1
+ 55 12301
+ 9466 433
= 12988 12710
refl 12987
law 12990
subst 12989 55 1 9563 12991
spec 9181 1 12685
subst 12986 12987 12506 12992 12993
= 12307 64
refl 12938
law 12996
subst 12995 193 341 5100 12997
subst 12983 12984 12506 12994 12998
refl 12939
law 13000
subst 12982 12938 12506 12999 13001
subst 12943 12964 12944 12981 13002
subst 12943 12944 12776 12963 13003
refl 12940
law 13005
subst 12942 12939 12776 13004 13006
* 1 12308
= 12309 13008
s 193
= 12306 1
+ 341 51
+ 9178 51
= 13013 1
+ 51 4946
+ 51 4991
= 13016 341
refl 13015
law 13018
subst 13017 4946 341 5087 13019
spec 10981 51 11563
subst 13014 13015 12775 13020 13021
s 341
= 1 13013
+ 341 0
s 13025
+ 9178 0
s 13027
= 13028 193
add0 341
law 13030
refl 13026
law 13032
subst 13029 13025 341 13031 13033
addS 341 0
law 13035
subst 13014 13026 13023 13034 13036
refl 13012
law 13038
subst 13024 13012 13023 13037 13039
= 12306 193
refl 13010
law 13042
subst 13041 193 341 5100 13043
subst 13011 13023 13012 13040 13044
subst 13011 13012 12775 13022 13045
* 13010 12939
refl 13047
law 13048
subst 13009 13010 12775 13046 13049
subst 12310 12940 12777 13007 13050
subst 12310 12777 12318 12937 13051
subst 12310 12318 12321 12774 13052
subst 12304 193 5 12305 13053
mp 12297 12298 13054
intro 13055
mp 12294 1299 13056
intro 13057
gen 13058
mp 196 12287 13059
intro 13060
dne 13061
intro 13062
gen 13063
mp 441 12285 13064
intro 13065
spec 198 1 1299
spec 4583 1 4584
mp 377 13068 1299
mp 4581 13069 3158
intro 13070
mp 192 13067 13071
intro 13072
gen 13073
mp 432 13066 13074
intro 13075
= 8 246
imp 13077 89
all 13078
imp 13079 89
imp 13080 416
imp 377 13081
all 13082
imp 13083 420
imp 13084 89
imp 13085 89
imp 377 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 428 13091
all 13092
imp 3542 416
imp 377 13094
all 13095
imp 13096 200
imp 13097 89
imp 13098 89
imp 377 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
ind 428
= 59 168
imp 13106 89
all 13107
imp 13108 89
imp 3542 13109
imp 377 13110
all 13111
imp 102 89
imp 13112 13113
imp 13114 89
imp 13115 89
imp 345 13116
imp 13117 89
spec 13102 193 1299
mp 345 1299 5102
spec 5080 1 5081
spec 5079 0 13121
mp 377 13122 1299
mp 3542 13123 1299
mp 5056 5057 13124
intro 13125
dne 13126
intro 13127
intro 13128
gen 13129
mp 13112 1299 13130
mp 102 13131 8352
intro 13132
mp 13115 13120 13133
intro 13134
mp 13118 13119 13135
intro 13136
mp 13104 13105 13137
= 8 223
imp 13139 89
all 13140
imp 13141 89
imp 13142 416
imp 377 13143
all 13144
imp 635 89
imp 13145 13146
imp 13147 89
imp 13148 89
imp 377 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
* 5 168
= 341 13155
imp 13156 89
all 13157
imp 13158 89
* 17 246
= 59 13160
imp 13161 89
all 13162
imp 13163 89
imp 13080 13164
imp 377 13165
all 13166
= 113 13155
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
imp 13167 13172
imp 13173 89
imp 13174 89
imp 13159 13175
imp 13176 89
spec 13152 12752 1299
= 341 168
imp 13179 89
all 13180
imp 13181 89
spec 384 1 1299
spec 383 6 13183
mp 377 13184 1299
spec 345 5 1299
mp 13182 13185 13186
mp 13159 1299 13187
= 1 168
imp 13189 89
= 70 112
imp 13191 89
all 13192
imp 13193 89
= 70 148
imp 13195 89
all 13196
imp 13197 89
imp 13194 13198
spec 397 1 1299
spec 396 5 13200
spec 13199 168 13201
imp 457 505
imp 377 13203
spec 13204 1 1299
mp 377 13205 1299
spec 399 17 4664
spec 209 168 4662
mp 13080 13208 1299
mp 13190 13209 1299
mp 263 13207 13210
mp 412 13206 13211
mp 416 13202 13212
mp 13164 1299 13213
intro 13214
= 64 13155
spec 13162 5 1299
= 10935 13160
subst 977 1 168 1299 3157
* 1 246
= 251 13220
spec 66 168 1299
spec 13221 5 13222
subst 13218 168 1 13219 13223
mp 13216 13217 13224
intro 13225
mp 13164 1299 13226
intro 13227
mp 13190 13215 13228
intro 13229
dne 13230
intro 13231
intro 13232
gen 13233
mp 13167 1299 13234
= 8 13155
imp 13236 89
all 13237
imp 13238 89
spec 3495 1 3496
spec 8515 12752 13240
mp 121 13241 1299
spec 407 1 1299
spec 406 6 13243
mp 13182 13244 13186
mp 13239 13242 13245
mp 13171 13235 13246
intro 13247
mp 13174 13188 13248
intro 13249
mp 13177 13178 13250
intro 13251
intro 13252
mp 121 1299 1299
intro 13254
intro 13255
mp 421 1299 13256
intro 13257
dne 13258
mp 121 13253 13259
intro 13260
mp 419 1299 1299
intro 13262
intro 13263
mp 421 1299 13264
intro 13265
dne 13266
mp 419 13261 13267
intro 13268
mp 422 1299 1299
intro 13270
intro 13271
mp 424 1299 13272
intro 13273
dne 13274
mp 422 13269 13275
intro 13276
mp 424 1299 7692
intro 13278
dne 13279
mp 377 13277 13280
intro 13281
mp 425 13282 1299
mp 13154 1299 13283
intro 13284
gen 13285
mp 427 1299 13286
intro 13287
dne 13288
intro 13289
gen 13290
mp 13093 13138 13291
gen 13292
mp 430 13076 13293
intro 13294
+ 9015 1
= 13296 69
imp 13297 89
all 13298
imp 13299 89
= 25 9015
imp 13301 89
all 13302
imp 13303 89
= 113 9846
imp 13305 89
all 13306
imp 13307 89
+ 9846 1
= 13309 5
imp 13310 89
all 13311
imp 13312 89
imp 13313 121
imp 13308 13314
spec 8516 9012 8517
spec 13315 59 13316
= 5 9012
imp 1587 121
spec 110 5 1299
spec 13319 9012 13320
= 1 9015
refl 9012
law 13323
subst 13322 9012 5 9038 13324
mp 13318 13321 13325
mp 13304 13317 13326
= 13309 148
imp 13328 89
all 13329
imp 13330 89
imp 377 13331
imp 10636 13332
= 147 9857
imp 13334 89
all 13335
imp 13336 89
imp 108 13337
imp 8557 13338
all 13339
= 3484 112
imp 13341 89
all 13342
imp 13343 89
* 225 17
+ 13345 1
= 13346 148
imp 13347 89
all 13348
imp 13349 89
imp 108 13350
imp 13344 13351
all 13352
all 13353
spec 157 5 1299
spec 13354 5 13355
spec 13340 51 13356
spec 13333 1 13357
mp 7727 13358 7729
mp 377 13359 1299
mp 13300 13327 13360
intro 13361
gen 13362
gen 13363
mp 408 13295 13364
intro 13365
= 5071 4991
imp 13367 89
all 13368
imp 13369 89
= 9725 18
imp 13371 89
all 13372
imp 13373 89
imp 13374 8513
all 13375
spec 166 5 1299
spec 13376 1 13377
spec 164 51 13378
= 169 4991
imp 13380 89
all 13381
imp 13382 89
= 5071 168
imp 13384 89
all 13385
imp 13386 89
+ 3630 1
= 13388 246
imp 13389 89
all 13390
imp 13391 89
= 13388 5
imp 13393 89
all 13394
imp 13395 89
imp 4433 13396
imp 13392 13397
+ 3631 1
= 13399 17
imp 13400 89
all 13401
imp 13402 89
= 13399 5
imp 13404 89
all 13405
imp 13406 89
imp 108 13407
imp 13403 13408
all 13409
spec 125 4991 1299
spec 13410 6 13411
spec 13398 4946 13412
= 4991 6
imp 11543 13396
spec 110 4991 1299
spec 13415 6 13416
refl 6
law 13418
subst 13189 6 9178 11556 13419
subst 11543 9178 6 13420 11541
mp 13414 13417 13421
mp 13387 13413 13422
= 7 4991
imp 13424 89
all 13425
imp 13426 89
= 665 168
imp 13428 89
all 13429
imp 13430 89
imp 186 4433
imp 13431 13432
spec 7789 193 7790
spec 13433 4946 13434
mp 173 13435 1299
= 193 4946
imp 5084 186
spec 110 193 1299
spec 13438 4946 13439
mp 13437 13440 5101
mp 13427 13436 13441
mp 13383 13423 13442
mp 13370 13379 13443
intro 13444
gen 13445
gen 13446
mp 401 13366 13447
intro 13448
= 9504 442
imp 13450 89
all 13451
imp 13452 89
* 112 64
= 13454 69
spec 13451 64 1299
* 127 9657
= 13457 1
* 386 5
* 9857 17
= 13460 10935
refl 13459
law 13462
subst 13461 386 17 1299 13463
= 1 13460
spec 10346 1 10347
spec 9892 5 13466
subst 13465 13459 13454 13467 13463
subst 13458 13459 69 13464 13468
mp 13455 13456 13469
intro 13470
mp 13453 1299 13471
intro 13472
gen 13473
mp 389 1299 13474
intro 13475
dne 13476
intro 13477
gen 13478
gen 13479
gen 13480
mp 398 13449 13481
intro 13482
+ 11107 1
= 13484 69
imp 13485 89
all 13486
imp 13487 89
= 341 11107
imp 13489 89
all 13490
imp 13491 89
= 13484 5
imp 13493 89
all 13494
imp 13495 89
imp 13496 377
imp 13492 13497
spec 5080 11107 5081
spec 13498 59 13499
= 51 11107
= 51 1
imp 13502 377
spec 110 51 1299
spec 13503 11107 13504
= 1 11107
refl 11107
law 13507
subst 13506 11107 51 11122 13508
mp 13501 13505 13509
mp 13492 13500 13510
= 13484 148
imp 13512 89
all 13513
imp 13514 89
imp 377 13515
imp 567 13516
= 8576 9857
imp 13518 89
all 13519
imp 13520 89
imp 108 13521
imp 453 13522
all 13523
spec 8591 5 8592
spec 13524 51 13525
spec 13517 1 13526
mp 373 13527 1299
mp 377 13528 1299
mp 13488 13511 13529
intro 13530
intro 13531
gen 13532
gen 13533
mp 385 13483 13534
intro 13535
imp 301 89
all 13537
+ 544 5
= 13539 17
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 325 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
* 193 5
spec 357 13550 1299
spec 13549 17 13551
imp 333 89
all 13553
imp 13554 89
spec 13553 1 1299
= 13539 225
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 325 13561
imp 13562 89
imp 13563 333
* 470 1
+ 13565 5
= 13566 586
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 7395 13571
imp 13572 89
imp 13573 7759
all 13574
= 294 593
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 283 13580
imp 13581 89
= 593 285
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 283 13587
imp 13588 89
imp 13582 13589
all 13590
all 13591
spec 362 112 1299
spec 13592 17 13593
spec 13575 5 13594
spec 13564 1 13595
mp 301 13596 1299
mp 292 13556 13597
intro 13598
mp 13555 1299 13599
intro 13600
gen 13601
mp 13538 13552 13602
intro 13603
dne 13604
gen 13605
gen 13606
gen 13607
mp 369 13536 13608
intro 13609
mp 283 1299 1299
intro 13611
intro 13612
mp 300 1299 13613
intro 13614
dne 13615
mp 283 1299 13616
mp 298 1299 1299
intro 13618
intro 13619
mp 300 1299 13620
intro 13621
dne 13622
spec 316 1 1299
+ 8454 17
= 13625 42
= 544 313
spec 66 279 1299
spec 13627 1 13628
refl 294
law 13630
subst 13626 293 284 13629 13631
= 1 13625
subst 13633 294 127 1299 13631
subst 2137 294 285 13632 13634
mp 286 13624 13635
intro 13636
mp 318 1299 13637
intro 13638
gen 13639
mp 297 13623 13640
intro 13641
dne 13642
mp 289 13617 13643
intro 13644
intro 13645
gen 13646
gen 13647
gen 13648
gen 13649
mp 363 13610 13650
intro 13651
= 264 168
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 263 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 356 13662
all 13663
= 7 168
imp 13665 89
all 13666
imp 13667 89
+ 12288 5
= 13669 0
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 13668 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
ind 356
+ 58 0
= 13681 0
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 345 13686
imp 13687 89
spec 13677 0 1299
* 193 0
+ 13690 0
= 13691 0
spec 13683 0 1299
* 6 0
+ 13694 0
= 13695 1
mul0 193
law 13697
add0 13690
law 13699
subst 13696 13690 0 13698 13700
mp 13692 13693 13701
intro 13702
mp 13685 13120 13703
intro 13704
mp 13688 13689 13705
intro 13706
mp 13679 13680 13707
+ 234 5
= 13709 246
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 4469 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
mp 350 1299 1299
intro 13720
intro 13721
mp 352 1299 13722
intro 13723
dne 13724
+ 11694 5
= 13726 223
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 4708 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
= 6 246
imp 13737 89
+ 2960 1
= 13739 223
imp 13740 89
all 13741
imp 13742 89
+ 234 168
= 13744 246
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 13743 13749
imp 13750 89
spec 13734 6 1299
imp 11540 89
+ 758 1
= 13754 5
imp 13755 89
all 13756
imp 13757 89
imp 13753 13758
imp 4433 13759
spec 210 6 1299
spec 13760 246 13761
mp 7735 13762 1299
mp 13738 13763 1299
mp 13743 1299 13764
+ 251 6
= 13766 168
spec 13746 1 1299
+ 231 168
= 13769 1
s 264
+ 231 17
s 13772
= 13773 193
refl 13771
law 13775
subst 13774 264 17 1299 13776
addS 251 5
law 13778
subst 13770 13771 168 13777 13779
mp 13767 13768 13780
intro 13781
mp 13748 13765 13782
intro 13783
mp 13751 13752 13784
intro 13785
mp 13736 1299 13786
intro 13787
+ 234 0
= 13789 246
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 8565 13794
imp 13795 89
spec 13734 0 1299
spec 345 112 1299
mp 8565 1299 13798
* 246 193
+ 13800 0
= 13801 168
spec 13791 193 1299
* 223 6
+ 13804 0
= 13805 1
+ 251 246
+ 231 223
= 13808 1
+ 64 1
+ 64 168
= 13810 13811
subst 13189 6 246 1299 13419
subst 3634 246 6 13813 3658
+ 58 6
refl 13815
law 13816
subst 13812 6 246 13814 13817
subst 13809 13766 168 13780 13818
mulS 246 1
law 13820
add0 13800
law 13822
subst 13806 13800 13807 13821 13823
subst 13806 13807 168 13819 13824
mp 13802 13803 13825
intro 13826
mp 13793 13799 13827
intro 13828
mp 13796 13797 13829
intro 13830
mp 13736 1299 13831
intro 13832
mp 13738 13788 13833
intro 13834
dne 13835
mp 13736 1299 13836
intro 13837
gen 13838
mp 349 13725 13839
intro 13840
dne 13841
intro 13842
mp 263 1299 1299
intro 13844
intro 13845
mp 352 1299 13846
intro 13847
dne 13848
mp 263 13843 13849
mp 13719 1299 13850
intro 13851
gen 13852
mp 355 1299 13853
intro 13854
dne 13855
intro 13856
gen 13857
mp 13664 13708 13858
gen 13859
mp 358 13652 13860
intro 13861
imp 97 345
spec 175 0 1299
spec 13863 1 13864
mp 97 13865 4441
gen 13866
mp 346 13862 13867
intro 13868
+ 544 17
= 13870 225
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 312 13875
imp 13876 89
+ 8618 112
= 13878 586
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 8435 13883
imp 13884 89
= 7 7834
imp 13886 89
all 13887
imp 13888 89
+ 8618 5
= 13890 586
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 13889 13895
imp 13896 89
imp 13897 1587
imp 13885 13898
+ 8630 17
= 13900 593
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 7873 13905
imp 13906 89
= 7 7869
imp 13908 89
all 13909
imp 13910 89
+ 8630 5
= 13912 593
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
imp 13911 13917
imp 13918 89
imp 13919 104
imp 13907 13920
all 13921
= 252 690
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 250 13927
imp 13928 89
= 264 690
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 263 13934
imp 13935 89
imp 13936 104
imp 13929 13937
all 13938
all 13939
spec 276 127 1299
spec 13940 278 13941
spec 13922 5 13942
spec 13899 1 13943
+ 7839 5
= 586 13945
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 13889 13950
imp 13951 89
imp 13952 13897
+ 8652 5
= 13954 593
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 592 13959
imp 13960 89
imp 602 13961
all 13962
= 294 690
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 283 13968
imp 13969 89
imp 3144 13970
all 13971
all 13972
spec 305 127 1299
spec 13973 112 13974
spec 13963 17 13975
spec 13953 5 13976
mp 321 13977 1299
mp 13877 13944 13978
spec 13953 1 13976
mp 333 13980 1299
mp 13563 13979 13981
intro 13982
intro 13983
gen 13984
gen 13985
gen 13986
gen 13987
gen 13988
mp 340 13869 13989
intro 13990
mp 291 1299 13613
intro 13992
dne 13993
mp 283 1299 13994
spec 13872 1 1299
= 13625 1
subst 13997 285 127 8382 13632
mp 295 13996 13998
intro 13999
mp 13874 1299 14000
intro 14001
gen 14002
mp 288 8375 14003
intro 14004
dne 14005
mp 298 13995 14006
intro 14007
intro 14008
gen 14009
gen 14010
gen 14011
gen 14012
mp 306 13991 14013
intro 14014
imp 236 89
all 14016
= 232 13772
= 1897 1223
= 127 112
imp 14019 14020
= 5816 13
= 225 5
imp 14022 14023
all 14024
spec 46 112 1299
spec 14025 17 14026
spec 14021 231 14027
+ 12156 127
= 14029 1
+ 11694 112
+ 12156 112
= 14031 14032
imp 412 1587
imp 121 14034
spec 214 5 1299
spec 14035 1 14036
= 665 226
imp 14038 89
all 14039
imp 14040 89
= 224 1418
imp 14042 89
all 14043
imp 14044 89
+ 7228 112
= 14046 586
+ 11694 127
= 14048 586
imp 14049 204
imp 14047 14050
imp 14045 14051
= 1246 1776
imp 14053 89
all 14054
imp 14055 89
+ 7345 127
= 14057 593
* 1418 1
+ 14059 225
= 14060 593
imp 14061 204
imp 14058 14062
imp 14056 14063
all 14064
= 1419 1812
imp 14066 89
all 14067
imp 14068 89
+ 7545 225
= 14070 690
* 1776 1
+ 14072 17
= 14073 690
imp 14074 204
imp 14071 14075
imp 14069 14076
all 14077
all 14078
= 224 1848
imp 14080 89
all 14081
imp 14082 89
* 1812 5
+ 14084 112
= 14085 738
* 1812 1
+ 14087 17
= 14088 738
imp 14089 204
imp 14086 14090
imp 14083 14091
all 14092
all 14093
all 14094
= 232 745
= 235 745
imp 14097 204
imp 14096 14098
imp 230 14099
all 14100
all 14101
all 14102
all 14103
spec 244 225 1299
spec 14104 127 14105
spec 14095 17 14106
spec 14079 112 14107
spec 14065 1 14108
spec 14052 5 14109
mp 14041 14110 1299
mp 236 14111 1299
mp 233 14112 1299
mp 108 14037 14113
= 1246 1418
imp 14115 89
all 14116
imp 14117 89
= 14029 586
= 14031 586
imp 14120 412
imp 14119 14121
imp 14118 14122
= 1419 1776
imp 14124 89
all 14125
imp 14126 89
+ 7345 225
= 14128 593
+ 14059 127
= 14130 593
imp 14131 204
imp 14129 14132
imp 14127 14133
all 14134
= 1777 1812
imp 14136 89
all 14137
imp 14138 89
+ 7545 586
= 14140 690
imp 14141 14075
imp 14139 14142
all 14143
all 14144
spec 14095 112 14106
spec 14145 17 14146
spec 14135 5 14147
spec 14123 1 14148
mp 230 14149 1299
mp 233 14150 1299
mp 236 14151 1299
mp 204 14114 14152
subst 1396 5 1 14153 1398
subst 977 1 5 14154 3157
refl 13772
law 14156
subst 14033 5 1 14155 14157
= 1 14046
refl 235
law 14160
subst 14159 235 225 1299 14161
subst 2471 235 13772 14158 14162
subst 14030 225 13772 14163 1299
mp 14018 14028 14164
mp 1881 1299 14165
intro 14166
gen 14167
mp 14017 1299 14168
intro 14169
dne 14170
mp 37 1299 14171
intro 14172
gen 14173
mp 255 1299 14174
intro 14175
dne 14176
intro 14177
mp 268 1299 1299
intro 14179
intro 14180
mp 270 1299 14181
intro 14182
dne 14183
mp 268 14178 14184
intro 14185
mp 270 1299 13846
intro 14187
dne 14188
mp 263 14186 14189
intro 14190
mp 271 14191 1299
intro 14192
mp 256 1299 1299
intro 14194
intro 14195
mp 258 1299 14196
intro 14197
dne 14198
mp 256 14193 14199
intro 14200
mp 250 1299 1299
intro 14202
intro 14203
mp 258 1299 14204
intro 14205
dne 14206
mp 250 14201 14207
intro 14208
mp 259 14209 1299
intro 14210
intro 14211
gen 14212
gen 14213
gen 14214
gen 14215
mp 277 14015 14216
intro 14217
s 14029
+ 14219 1
= 14220 14029
imp 14221 89
all 14222
imp 14223 89
spec 181 232 1299
+ 14046 1
= 14226 14029
imp 14227 89
all 14228
imp 14229 89
= 14220 14046
imp 14231 89
all 14232
imp 14233 89
* 1418 112
+ 14235 225
s 14236
+ 14237 1
* 1418 17
+ 14239 127
= 14238 14240
imp 14241 89
all 14242
imp 14243 89
+ 14240 1
= 14245 5
imp 14246 89
all 14247
imp 14248 89
= 14238 5
imp 14250 89
all 14251
imp 14252 89
imp 14249 14253
imp 14244 14254
* 1776 127
+ 14256 586
s 14257
+ 14258 1
= 14259 17
imp 14260 89
all 14261
imp 14262 89
= 14259 5
imp 14264 89
all 14265
imp 14266 89
imp 108 14267
imp 14263 14268
all 14269
s 232
spec 125 14271 1299
spec 14270 235 14272
spec 14255 232 14273
+ 12156 226
+ 14275 1
= 14276 14046
imp 14277 89
all 14278
imp 14279 89
= 14220 14275
imp 14281 89
all 14282
imp 14283 89
+ 14235 1418
= 14238 14285
imp 14286 89
all 14287
imp 14288 89
+ 14285 1
= 14290 5
imp 14291 89
all 14292
imp 14293 89
imp 14294 14253
imp 14289 14295
spec 14270 13808 14272
spec 14296 235 14297
+ 12156 223
+ 14299 1
= 14300 14275
imp 14301 89
all 14302
imp 14303 89
= 14220 14299
imp 14305 89
all 14306
imp 14307 89
+ 14235 226
= 14238 14309
imp 14310 89
all 14311
imp 14312 89
+ 14309 1
= 14314 5
imp 14315 89
all 14316
imp 14317 89
imp 14318 14253
imp 14313 14319
+ 231 246
spec 14270 14321 14272
spec 14320 13808 14322
= 14271 14321
= 14219 1
imp 14325 14253
spec 110 14271 1299
spec 14326 14321 14327
= 1 14299
addS 231 112
law 14330
refl 14321
law 14332
subst 14329 14321 14271 14331 14333
mp 14324 14328 14334
mp 14308 14323 14335
+ 12156 1
= 14337 12156
imp 14338 89
all 14339
imp 14340 89
+ 14235 1
= 14342 14235
imp 14343 89
all 14344
imp 14345 89
+ 14235 5
= 14314 14347
imp 14348 89
all 14349
imp 14350 89
imp 1415 14351
imp 14346 14352
+ 14256 1
= 14354 14256
imp 14355 89
all 14356
imp 14357 89
+ 14256 17
+ 14359 1
+ 14256 5
= 14360 14361
imp 14362 89
all 14363
imp 14364 89
imp 108 14365
imp 14358 14366
all 14367
* 1812 225
+ 14369 1
= 14370 112
imp 14371 89
all 14372
imp 14373 89
+ 14369 17
+ 14375 1
= 14376 135
imp 14377 89
all 14378
imp 14379 89
imp 108 14380
imp 14374 14381
all 14382
all 14383
spec 144 231 1299
spec 14384 231 14385
spec 14368 246 14386
spec 14353 223 14387
spec 92 231 1299
mp 14341 14388 14389
mp 230 14390 1299
mp 14304 14336 14391
mp 14284 14298 14392
+ 7228 1
= 14394 14046
imp 14395 89
all 14396
imp 14397 89
= 14276 7228
imp 14399 89
all 14400
imp 14401 89
= 14290 14239
imp 14403 89
all 14404
imp 14405 89
+ 14239 1
= 14407 5
imp 14408 89
all 14409
imp 14410 89
imp 14411 14294
imp 14406 14412
+ 14256 1776
+ 14414 1
= 14415 17
imp 14416 89
all 14417
imp 14418 89
= 14415 5
imp 14420 89
all 14421
imp 14422 89
imp 108 14423
imp 14419 14424
all 14425
spec 125 13808 1299
spec 14426 234 14427
spec 14413 235 14428
* 226 168
+ 14430 1
= 14431 7228
imp 14432 89
all 14433
imp 14434 89
= 14276 14430
imp 14436 89
all 14437
imp 14438 89
* 1418 246
= 14290 14440
imp 14441 89
all 14442
imp 14443 89
+ 14440 1
= 14445 5
imp 14446 89
all 14447
imp 14448 89
imp 14449 14294
imp 14444 14450
spec 14426 13804 14427
spec 14451 234 14452
= 13808 13804
= 14275 1
imp 14455 14294
spec 110 13808 1299
spec 14456 13804 14457
= 1 14430
mulS 223 5
law 14460
refl 13804
law 14462
subst 14459 13804 13808 14461 14463
mp 14454 14458 14464
mp 14439 14453 14465
= 1246 226
imp 14467 89
all 14468
imp 14469 89
= 1419 1418
imp 14471 89
all 14472
imp 14473 89
= 14445 7345
imp 14475 89
all 14476
imp 14477 89
imp 4433 14478
imp 14474 14479
= 1777 1776
imp 14481 89
all 14482
imp 14483 89
* 1776 17
+ 14485 1
= 14486 7545
imp 14487 89
all 14488
imp 14489 89
imp 108 14490
imp 14484 14491
all 14492
= 1813 112
imp 14494 89
all 14495
imp 14496 89
* 1812 17
+ 14498 1
= 14499 148
imp 14500 89
all 14501
imp 14502 89
imp 108 14503
imp 14497 14504
all 14505
all 14506
spec 157 223 1299
spec 14507 223 14508
spec 14493 6 14509
spec 14480 1 14510
spec 92 223 1299
mp 14470 14511 14512
mp 186 14513 1299
mp 14435 14466 14514
mp 14402 14429 14515
= 235 235
spec 14396 17 1299
mp 14517 14518 14161
intro 14519
mp 14398 14516 14520
mp 14280 14393 14521
mp 14234 14274 14522
= 235 232
= 14046 1
imp 14525 14249
spec 110 235 1299
spec 14526 232 14527
= 1 14029
refl 232
law 14530
subst 14529 232 225 1299 14531
subst 14525 225 232 14532 1299
mp 14524 14528 14533
mp 14230 14523 14534
mp 14224 14225 14535
intro 14536
imp 204 89
spec 221 1 1299
spec 220 5 14539
mp 14538 14540 1299
mp 186 14537 14541
intro 14542
dne 14543
intro 14544
intro 14545
intro 14546
gen 14547
gen 14548
gen 14549
gen 14550
gen 14551
gen 14552
mp 245 14218 14553
intro 14554
imp 977 89
spec 209 5 4662
imp 420 412
spec 206 5 1299
spec 14558 1 14559
mp 200 14560 1299
mp 204 14557 14561
spec 13319 1 13320
subst 977 1 5 1299 3157
mp 104 14563 14564
mp 108 1299 14565
intro 14566
mp 14556 14562 14567
intro 14568
gen 14569
gen 14570
mp 222 14555 14571
intro 14572
spec 7789 1 7790
spec 4435 5 14574
spec 8115 1 8116
mp 108 14576 1299
mp 187 14577 1299
mp 186 14575 14578
mp 204 14579 1299
mp 7775 7776 14580
intro 14581
dne 14582
intro 14583
intro 14584
gen 14585
gen 14586
mp 215 14573 14587
intro 14588
mp 192 13067 1299
= 224 112
imp 14591 89
all 14592
imp 14593 89
spec 14592 1 1299
+ 223 5
= 14596 1
= 1 133
refl 135
law 14599
subst 14598 135 17 1299 14600
subst 3620 17 135 14601 3622
= 14596 128
+ 51 1223
+ 112 193
+ 127 6
= 1 14606
= 14606 1
+ 112 341
+ 127 9178
= 14610 1
+ 51 113
+ 51 7332
= 14613 341
spec 3636 1 3637
refl 14612
law 14616
subst 14614 113 1223 14615 14617
+ 127 341
+ 51 128
= 14619 14620
spec 5796 51 5797
spec 14621 1 14622
subst 14611 14612 14604 14618 14623
= 14606 128
refl 14605
law 14626
subst 14625 193 341 5100 14627
subst 14608 14609 14604 14624 14628
subst 14607 14605 14604 14629 14627
+ 3633 1
+ 9160 5
= 14632 1
+ 9160 1
= 14634 14620
spec 10982 112 10983
spec 14635 1 14636
subst 14633 14612 14604 14618 14637
= 14596 13
refl 665
law 14640
subst 14639 246 3633 3656 14641
subst 14597 14631 14604 14638 14642
subst 14597 14604 14605 14630 14643
subst 14603 193 5 12305 14644
subst 14597 135 17 14602 14645
mp 4426 14595 14646
intro 14647
mp 14594 1299 14648
intro 14649
gen 14650
mp 196 14590 14651
intro 14652
dne 14653
mp 4429 1299 14654
intro 14655
= 112 1
= 112 113
= 1 3640
refl 5003
law 14660
subst 14659 5003 17 5007 14661
subst 14658 0 1 3158 14662
subst 14657 25 5 1299 14663
mp 37 1299 14664
intro 14665
dne 14666
mp 4429 1299 14667
intro 14668
mp 192 14656 14669
intro 14670
dne 14671
mp 4429 1299 14672
intro 14673
gen 14674
mp 107 1299 14675
intro 14676
dne 14677
intro 14678
intro 14679
gen 14680
gen 14681
mp 211 14589 14682
intro 14683
imp 186 89
imp 14685 3533
all 14686
imp 206 14687
all 14688
imp 97 89
imp 14690 3542
all 14691
ind 206
mp 97 1299 4441
intro 14694
dne 14695
intro 14696
gen 14697
mp 14692 14693 14698
spec 175 1 1299
spec 174 17 14700
imp 13146 457
spec 14702 1 1299
= 224 6
imp 14704 89
all 14705
imp 14706 89
imp 635 14707
spec 175 17 1299
spec 14708 1 14709
mp 121 14710 1299
subst 3481 193 5 12305 14711
mp 4429 1299 14712
intro 14713
mp 420 14703 14714
mp 412 14701 14715
subst 13142 193 5 12305 14716
mp 3591 1299 14717
intro 14718
gen 14719
mp 196 14590 14720
intro 14721
dne 14722
mp 3533 1299 14723
intro 14724
spec 97 6 1299
subst 13080 0 1 3158 14726
mp 3533 1299 14727
intro 14728
mp 192 14725 14729
intro 14730
dne 14731
intro 14732
gen 14733
intro 14734
gen 14735
mp 14689 14699 14736
mp 207 14684 14737
intro 14738
= 193 0
imp 14740 89
= 6 193
imp 14742 89
all 14743
imp 14744 89
imp 14741 14745
imp 198 14746
all 14747
= 0 0
imp 14749 89
= 0 193
imp 14751 89
all 14752
imp 14753 89
imp 14750 14754
ind 198
refl 0
law 14757
mp 14749 1299 14758
intro 14759
dne 14760
intro 14761
mp 14755 14756 14762
= 193 193
spec 14743 1 1299
refl 193
law 14766
mp 14764 14765 14767
intro 14768
intro 14769
intro 14770
gen 14771
mp 14748 14763 14772
mp 199 14739 14773
intro 14774
mp 186 14575 1299
spec 109 5 3547
mp 977 14777 1899
mp 204 14776 14778
mp 7775 7776 14779
intro 14780
intro 14781
gen 14782
gen 14783
mp 190 14775 14784
intro 14785
nz 1
law 14787
+ 5 193
= 14789 3164
+ 1 6
= 14791 3152
= 6 0
imp 14792 14793
+ 1 168
= 14795 13
= 168 5
imp 14796 14797
all 14798
spec 46 193 1299
spec 14799 0 14800
spec 14794 5 14801
+ 17 6
= 14803 1
= 1 5003
refl 3164
law 14806
subst 14805 3164 5 11546 14807
subst 11525 5 3164 14808 1299
+ 17 9178
= 14810 1
+ 17 341
= 14812 11534
spec 5774 51 5775
spec 14813 1 14814
subst 14811 10473 11522 11532 14815
= 14803 25
refl 14789
law 14818
subst 14817 193 341 5100 14819
subst 14804 10472 11522 14816 14820
subst 14804 11522 7 11561 14821
subst 14804 7 3164 14809 14822
mp 14790 14802 14823
mp 14740 14788 14824
mp 89 1299 14825
intro 14826
gen 14827
mp 179 1299 14828
intro 14829
dne 14830
intro 14831
gen 14832
mp 182 14786 14833
intro 14834
spec 13429 1 1299
+ 246 5
= 14837 193
= 1 135
refl 25
law 14840
subst 14839 25 5 1299 14841
subst 1396 5 25 14842 1398
= 14837 1
+ 51 42
s 25
s 135
= 1 14847
= 14847 1
+ 42 51
+ 1251 51
= 14851 1
+ 1 4994
spec 10474 17 10476
+ 1 4983
+ 5 3630
= 14856 8
refl 14855
law 14858
subst 14857 4983 4994 4998 14859
spec 1979 51 1981
subst 14852 14855 14853 14860 14861
subst 14852 14853 14845 14854 14862
s 42
= 1 14851
+ 42 0
s 14866
+ 1251 0
s 14868
= 14869 193
add0 42
law 14871
refl 14867
law 14873
subst 14870 14866 42 14872 14874
addS 42 0
law 14876
subst 14852 14867 14864 14875 14877
refl 14850
law 14879
subst 14865 14850 14864 14878 14880
= 14847 193
spec 4996 1 4997
refl 14846
law 14884
subst 14882 25 42 14883 14885
subst 14849 14864 14850 14881 14886
subst 14849 14850 14845 14863 14887
subst 14848 14846 14845 14888 14885
+ 3633 5
= 14890 1
+ 51 135
= 14892 341
refl 11534
law 14894
subst 14893 25 42 14883 14895
= 14631 14612
spec 10982 17 10983
spec 14897 1 14898
subst 14891 11534 14845 14896 14899
= 14837 13
refl 169
law 14902
subst 14901 168 4994 5015 14903
subst 14844 11533 14845 14900 14904
subst 14844 14845 14846 14889 14905
subst 14838 25 5 14843 14906
mp 170 14836 14907
intro 14908
mp 13431 1299 14909
intro 14910
gen 14911
mp 107 1299 14912
intro 14913
dne 14914
intro 14915
gen 14916
gen 14917
mp 176 14835 14918
intro 14919
spec 130 1 1299
+ 113 5
= 14922 18
= 9725 113
= 7332 112
imp 14924 14925
= 7198 8
= 7197 5
imp 14927 14928
all 14929
spec 40 113 1299
spec 14930 17 14931
spec 14926 5 14932
+ 7332 17
= 14934 1
+ 1 1251
+ 133 5
= 1 14937
= 14937 1
+ 1715 5
= 14940 1
+ 5 1223
spec 32 112 5776
+ 17 7332
= 14944 25
refl 1978
law 14946
subst 14945 113 1223 14615 14947
spec 5806 1 5810
subst 14941 1978 14942 14948 14949
subst 14941 14942 14936 14943 14950
= 14937 13
spec 3636 5 3637
refl 159
law 14954
subst 14952 135 1251 14953 14955
subst 14939 1977 14936 14951 14956
subst 14938 159 14936 14957 14955
+ 1223 5
+ 2605 17
= 14960 1
+ 1 135
+ 5 133
= 14963 8
refl 14962
law 14965
subst 14964 135 1251 14953 14966
+ 2605 1
= 14968 5791
spec 22 112 1980
spec 14969 5 14970
subst 14961 14962 14936 14967 14971
= 14934 42
refl 14922
law 14974
subst 14973 113 1223 14615 14975
subst 14935 14959 14936 14972 14976
subst 14935 14936 159 14958 14977
subst 14935 159 18 1299 14978
mp 14923 14933 14979
mp 114 14921 14980
intro 14981
mp 132 1299 14982
intro 14983
gen 14984
mp 162 1299 14985
intro 14986
dne 14987
intro 14988
gen 14989
gen 14990
gen 14991
mp 167 14920 14992
intro 14993
* 225 112
+ 14995 1
= 14996 146
imp 14997 89
all 14998
imp 14999 89
* 586 127
+ 15001 1
= 15002 14995
imp 15003 89
all 15004
imp 15005 89
+ 9633 9504
+ 14995 15007
= 15008 146
spec 15004 15007 1299
+ 9658 64
+ 15001 15011
= 15012 10130
= 1 8807
refl 549
law 15015
subst 15014 549 127 1299 15016
subst 1889 127 549 15017 1891
* 8807 5
+ 9658 15019
+ 15001 15020
* 8807 1
= 15021 15022
= 1 7332
refl 113
law 15025
subst 15024 113 17 1299 15026
subst 3620 17 113 15027 3622
= 15021 1
+ 9633 9773
+ 8848 15030
+ 64 15031
* 549 113
* 8807 7332
= 1 15034
= 15034 1
* 2298 1223
+ 17 586
* 15038 2605
= 15039 1
+ 64 9633
+ 8848 9773
+ 15041 15042
+ 9657 9658
* 127 586
+ 8867 15045
+ 15044 15046
= 15047 1
+ 9633 15042
+ 64 15049
+ 9658 15046
+ 9657 15051
= 15052 9676
+ 9658 8894
+ 8867 10967
= 15054 15055
spec 11975 8848 11976
spec 15056 9773 15057
refl 15050
law 15059
subst 15053 15049 15031 15058 15060
+ 15044 1
+ 9657 10967
= 15062 15063
spec 9793 9633 9794
spec 15064 15042 15065
subst 15048 15050 15032 15061 15066
* 5 1223
* 225 1223
+ 15068 15069
* 17 2605
* 586 2605
+ 15071 15072
= 15073 1
+ 15041 15069
+ 15044 15072
= 15076 15062
= 15072 1
+ 9175 14995
+ 9477 15001
= 15080 1
+ 8848 14995
+ 8867 15001
= 15083 8894
spec 9484 112 9485
refl 15082
law 15086
subst 15084 14995 9773 15085 15087
+ 1 15001
= 15080 15089
refl 15079
law 15091
subst 15090 9175 8848 9486 15092
subst 15081 15082 15042 15088 15093
* 586 8
+ 9477 9483
= 15095 15096
* 593 8
* 593 5
+ 15099 12119
= 15098 15100
all 15101
spec 74 225 1299
spec 15102 1 15103
spec 15097 112 15104
subst 15078 15079 15042 15094 15105
refl 15075
law 15107
subst 15077 15069 15042 15106 15108
+ 1 15072
= 15073 15110
= 15071 1
+ 59 9633
+ 69 9658
= 15114 11812
refl 15113
law 15116
subst 15115 59 64 11027 15117
spec 9029 1 9030
spec 72 112 15119
subst 15112 15113 15041 15118 15120
refl 15070
law 15122
subst 15111 15068 15041 15121 15123
subst 15074 15075 15043 15109 15124
* 15038 1
+ 70 9483
= 15126 15127
* 135 1
+ 386 59
= 15129 15130
all 15131
spec 80 5 1299
spec 15132 225 15133
spec 15128 1223 15134
subst 15040 15070 15043 15125 15135
subst 15040 15043 15032 15067 15136
* 2298 113
* 15038 7332
= 15139 15126
refl 15138
law 15141
subst 15140 113 1223 14615 15142
* 1 7332
= 15034 15144
spec 9122 5 9123
refl 15033
law 15147
subst 15145 549 2298 15146 15148
subst 15036 15138 15037 15143 15149
subst 15036 15037 15032 15137 15150
subst 15035 15033 15032 15151 15148
+ 8848 9633
+ 64 15153
+ 9773 15154
+ 8867 9658
+ 9657 15156
+ 15045 15157
= 15158 1
+ 9773 15153
+ 64 15160
+ 15045 15156
+ 9657 15162
= 15163 9676
= 15162 1
+ 9773 9633
+ 8848 15166
+ 15045 9658
+ 8867 15168
= 15169 8894
+ 15045 1
+ 1 15045
= 15171 15172
spec 15 9773 1299
spec 15173 9633 15174
refl 15167
law 15176
subst 15170 15166 15030 15175 15177
+ 15045 8894
+ 8867 15171
= 15179 15180
* 225 593
+ 15182 8
+ 15182 1
+ 5 15184
= 15183 15185
all 15186
spec 34 9773 1299
spec 15187 8848 15188
spec 15181 9633 15189
subst 15165 15167 15031 15178 15190
refl 15161
law 15192
subst 15164 15160 15031 15191 15193
+ 15045 9676
+ 9657 15171
= 15195 15196
spec 15187 64 15188
spec 15197 15153 15198
subst 15159 15161 15032 15194 15199
* 549 1
+ 9633 15201
+ 9773 15202
+ 15045 15020
= 15204 15171
= 15020 1
+ 64 8848
+ 9633 15207
+ 9657 8867
+ 9658 15209
= 15210 1
+ 9633 8848
+ 64 15212
+ 9658 8867
+ 9657 15214
= 15215 9676
spec 11813 8848 11814
refl 15213
law 15218
subst 15216 15212 15153 15217 15219
+ 9658 9676
= 15221 15063
spec 11975 64 11976
spec 15222 8848 15223
subst 15211 15213 15154 15220 15224
= 15020 10967
= 15019 1
* 2298 1
* 15038 5
= 15229 1
+ 59 9175
+ 69 9477
= 15232 1
+ 64 9175
+ 9657 9477
= 15235 9676
refl 15234
law 15237
subst 15236 9175 8848 9486 15238
= 15232 9490
refl 15231
law 15241
subst 15240 59 64 11027 15242
subst 15233 15234 15207 15239 15243
spec 15128 1 15134
subst 15230 15231 15207 15244 15245
= 15019 64
refl 15201
law 15248
subst 15247 549 2298 15146 15249
subst 15227 15228 15207 15246 15250
refl 15202
law 15252
subst 15226 15201 15207 15251 15253
subst 15206 15208 15154 15225 15254
refl 15203
law 15256
subst 15205 15202 15154 15255 15257
+ 1 15020
= 15021 15259
+ 14995 15202
refl 15261
law 15262
subst 15260 14995 9773 15085 15263
subst 15029 15203 15155 15258 15264
subst 15029 15155 15032 15200 15265
subst 15029 15032 15033 15152 15266
subst 15023 113 17 15028 15267
subst 15013 549 127 15018 15268
mp 15009 15010 15269
intro 15270
mp 15006 1299 15271
intro 15272
gen 15273
mp 116 1299 15274
intro 15275
dne 15276
mp 15000 1299 15277
intro 15278
gen 15279
mp 131 1299 15280
intro 15281
dne 15282
intro 15283
intro 15284
gen 15285
gen 15286
gen 15287
gen 15288
mp 158 14994 15289
intro 15290
+ 225 112
+ 15292 1
= 15293 133
imp 15294 89
all 15295
imp 15296 89
+ 586 127
+ 15298 1
= 15299 15292
imp 15300 89
all 15301
imp 15302 89
+ 15292 8
= 15304 133
spec 15301 8 1299
+ 15298 18
= 15307 1223
+ 8807 1
= 15307 15309
= 15307 1
+ 5 1782
+ 1 15312
+ 549 113
+ 8807 7332
= 1 15315
= 15315 1
+ 2298 1223
+ 15038 2605
= 15319 1
+ 1 1782
+ 5 15321
spec 32 1782 5776
+ 225 1223
+ 5 15324
+ 586 2605
+ 17 15326
= 15327 25
= 15326 1
+ 1 15292
+ 5 15298
= 15331 8
spec 9122 112 9123
refl 15330
law 15334
subst 15332 15292 1782 15333 15335
+ 586 8
+ 5 3706
= 15337 15338
+ 593 8
+ 5 1860
= 15340 15341
all 15342
spec 34 225 1299
spec 15343 1 15344
spec 15339 112 15345
subst 15329 15330 15321 15336 15346
refl 15325
law 15348
subst 15328 15324 15321 15347 15349
+ 15038 1
+ 17 3706
= 15351 15352
spec 5808 225 5809
spec 15353 1223 15354
subst 15320 15325 15322 15350 15355
subst 15320 15322 15313 15323 15356
+ 2298 113
+ 15038 7332
= 15359 15351
refl 15358
law 15361
subst 15360 113 1223 14615 15362
+ 1 7332
= 15315 15364
refl 15314
law 15366
subst 15365 549 2298 15146 15367
subst 15317 15358 15318 15363 15368
subst 15317 15318 15313 15357 15369
subst 15316 15314 15313 15370 15367
+ 1782 13
+ 1818 755
= 15373 1
+ 1 2298
+ 112 15375
+ 5 15038
+ 127 15377
= 15378 1
+ 112 2298
+ 1 15380
+ 127 15038
+ 5 15382
= 15383 8
+ 127 25
= 15385 5805
spec 5796 5 5797
spec 15386 225 15387
refl 15381
law 15389
subst 15384 15380 15312 15388 15390
spec 5792 2298 5798
subst 15379 15381 15313 15391 15392
+ 225 13
+ 112 15394
+ 586 755
+ 127 15396
= 15397 128
= 15396 1
+ 1 549
+ 5 8807
= 15401 8
refl 15400
law 15403
subst 15402 549 2298 15146 15404
spec 15339 5 15345
subst 15399 15400 15375 15405 15406
refl 15395
law 15408
subst 15398 15394 15375 15407 15409
+ 1818 1
+ 127 3706
= 15411 15412
+ 549 1
= 15414 5793
all 15415
spec 23 112 1299
spec 15416 225 15417
spec 15413 13 15418
subst 15374 15395 15376 15410 15419
subst 15374 15376 15313 15393 15420
+ 1782 8
+ 1818 18
= 15423 15411
refl 15422
law 15425
subst 15424 8 13 5763 15426
+ 1 18
= 15307 15428
refl 15304
law 15430
subst 15429 15292 1782 15333 15431
subst 15311 15422 15372 15427 15432
subst 15311 15372 15313 15421 15433
subst 15311 15313 15314 15371 15434
subst 15310 113 17 15028 15435
subst 15308 549 127 15018 15436
mp 15305 15306 15437
intro 15438
mp 15303 1299 15439
intro 15440
gen 15441
mp 116 1299 15442
intro 15443
dne 15444
mp 15297 1299 15445
intro 15446
gen 15447
mp 131 1299 15448
intro 15449
dne 15450
intro 15451
intro 15452
gen 15453
gen 15454
gen 15455
gen 15456
mp 145 15291 15457
intro 15458
= 5790 17
spec 13342 8 1299
+ 225 18
= 15462 1
= 15462 13
= 1 7197
subst 15465 7332 112 1299 7339
subst 1901 112 7332 15466 1903
+ 1 2605
+ 7197 5
= 1 15469
= 15469 1
+ 7536 5
= 15472 1
+ 5 1897
spec 32 127 5776
+ 17 549
= 15476 25
spec 9191 1 9192
refl 5791
law 15479
subst 15477 128 1897 15478 15480
+ 7536 1
+ 17 3484
= 15482 15483
spec 5808 127 5809
spec 15484 1 15485
subst 15473 5791 15474 15481 15486
subst 15473 15474 15468 15475 15487
= 15469 13
spec 9191 5 9192
refl 9725
law 15491
subst 15489 7332 2605 15490 15492
subst 15471 14968 15468 15488 15493
subst 15470 9725 15468 15494 15492
+ 127 13
+ 225 755
= 15497 1
+ 5 7197
= 15499 8
refl 15364
law 15501
subst 15500 7332 2605 15490 15502
all 15339
spec 34 127 1299
spec 15504 1 15505
spec 5795 5 15506
subst 15498 15364 15468 15503 15507
= 15462 3484
refl 5790
law 15510
subst 15509 8 13 5763 15511
subst 15463 15496 15468 15508 15512
subst 15463 15468 9725 15495 15513
subst 15464 7332 112 15467 15514
subst 15463 113 17 15028 15515
mp 15460 15461 15516
intro 15517
mp 13344 1299 15518
intro 15519
gen 15520
mp 116 1299 15521
intro 15522
dne 15523
mp 8513 1299 15524
intro 15525
gen 15526
mp 116 1299 15527
intro 15528
dne 15529
intro 15530
intro 15531
gen 15532
gen 15533
gen 15534
mp 126 15459 15535
intro 15536
spec 106 0 1299
= 5003 1
subst 15539 5 1 1299 11546
mp 4560 15538 15540
intro 15541
intro 15542
gen 15543
gen 15544
mp 111 15537 15545
intro 15546
= 4946 193
spec 100 51 1299
subst 4344 193 341 5100 14767
subst 4992 341 193 15550 5087
mp 15548 15549 15551
intro 15552
gen 15553
mp 103 15547 15554
intro 15555
spec 95 1 1299
spec 3 1 1299
mp 3 15557 15558
intro 15559
gen 15560
mp 98 15556 15561
intro 15562
= 3152 1
spec 90 0 1299
mp 15564 15565 4564
intro 15566
gen 15567
mp 93 15563 15568
intro 15569
* 69 193
* 5 193
* 17 15572
= 15571 15573
imp 84 15574
all 15575
* 59 0
* 1 0
* 5 15578
= 15577 15579
ind 84
* 69 0
= 15582 1
* 5 0
* 17 0
= 15585 70
= 1 15584
mul0 1
law 15588
refl 15578
law 15590
subst 15587 15578 0 15589 15591
refl 15584
law 15593
subst 15586 0 15578 15592 15594
= 1 15585
mul0 5
law 15597
subst 15596 15584 0 15598 15594
subst 4581 15584 15579 15595 15599
mul0 59
law 15601
subst 15583 0 15579 15600 15602
mp 15580 15581 15603
* 442 6
= 15605 1
+ 82 69
* 442 5
+ 15608 442
= 15609 1
+ 83 69
+ 12227 442
= 15612 1
+ 59 5
* 17 15614
+ 69 17
* 112 15616
= 15617 386
* 17 6
= 1 15619
mulS 5 1
law 15621
refl 15572
law 15623
subst 15620 15572 15614 15622 15624
refl 15615
law 15626
subst 15618 15614 15572 15625 15627
= 1 15617
+ 69 1
* 112 15630
+ 12227 386
= 15631 15632
spec 9860 59 9861
spec 15633 5 15634
subst 15629 15615 15611 15635 15627
subst 15613 15615 15573 15628 15636
= 15609 11332
refl 15607
law 15639
subst 15638 82 83 1299 15640
subst 15610 15611 15573 15637 15641
mulS 69 1
law 15643
subst 15606 15607 15573 15642 15644
intro 15645
gen 15646
mp 15576 15604 15647
gen 15648
gen 15649
mp 87 15570 15650
intro 15651
* 3675 5
= 15653 1
* 1 18
* 5 3675
= 15656 1
+ 10935 64
+ 9633 9657
= 15659 1
+ 70 64
+ 148 9657
+ 148 1
= 15662 15663
spec 66 1 1299
spec 65 5 15665
refl 15661
law 15667
subst 15664 64 59 15666 15668
+ 1 9657
= 15659 15670
spec 65 17 15665
refl 15658
law 15673
subst 15671 10935 70 15672 15674
subst 15660 15661 77 15669 15675
* 5 113
+ 9633 59
= 15677 15678
spec 73 17 9066
spec 15679 5 15680
subst 15657 15658 77 15676 15681
* 3675 1
* 1 3675
= 15683 15684
spec 66 18 1299
spec 15685 1 15686
subst 15654 15655 77 15682 15687
gen 15688
gen 15689
gen 15690
mp 81 15652 15691
intro 15692
* 17 14789
* 17 193
+ 69 15695
= 15694 15696
imp 72 15697
all 15698
* 5 3152
+ 59 15584
= 15700 15701
ind 72
* 17 3164
= 15704 1
= 69 1
+ 59 0
+ 69 0
= 15708 15630
refl 15707
law 15710
subst 15709 0 15584 15599 15711
= 1 15708
add0 59
law 15714
subst 15713 15707 59 15715 15711
subst 15706 15707 15701 15712 15716
= 15704 70
refl 15700
law 15719
subst 15718 3152 1 4564 15720
subst 15705 59 15701 15717 15721
mp 15702 15703 15722
* 112 14803
= 15724 1
* 17 9
s 18
* 112 15727
= 15728 1
+ 68 17
* 112 18
+ 15731 112
= 15732 1
+ 71 17
+ 442 148
+ 15735 112
= 15736 1
+ 70 17
+ 69 15738
+ 148 112
+ 442 15740
+ 442 1
= 15741 15742
* 112 6
= 1 15744
mulS 17 1
law 15746
refl 15695
law 15748
subst 15745 15695 15738 15747 15749
refl 15739
law 15751
subst 15743 15738 15695 15750 15752
+ 15735 1
+ 442 15663
= 15754 15755
+ 9628 5
+ 15757 1
+ 9628 8
= 15758 15759
all 15760
spec 23 69 1299
spec 15761 70 15762
spec 15756 17 15763
subst 15737 15739 15696 15753 15764
= 15732 1223
refl 15730
law 15767
subst 15766 68 71 1299 15768
subst 15733 15734 15696 15765 15769
mulS 17 8
law 15771
subst 15729 15730 15696 15770 15772
= 15724 386
addS 5 1
law 15775
refl 15694
law 15777
subst 15774 14789 9 15776 15778
subst 15725 15726 15696 15773 15779
intro 15780
gen 15781
mp 15699 15723 15782
gen 15783
gen 15784
mp 75 15693 15785
intro 15786
= 15572 13550
imp 65 15788
all 15789
= 15578 48
ind 65
= 15584 1
* 0 5
= 1 15794
spec 49 1 1299
refl 48
law 15797
subst 15795 48 0 15796 15798
subst 15793 0 48 15799 15589
mp 15791 15792 15800
= 15619 1
= 15616 1
+ 64 5
* 6 17
= 1 15805
spec 62 1 1299
spec 61 5 15807
refl 13550
law 15809
subst 15806 13550 15804 15808 15810
= 15616 42
refl 15614
law 15813
subst 15812 59 64 1299 15814
subst 15803 15804 13550 15811 15815
subst 15802 15614 13550 15816 15622
intro 15817
gen 15818
mp 15790 15801 15819
gen 15820
mp 67 15787 15821
intro 15822
* 6 193
+ 15572 193
= 15824 15825
imp 61 15826
all 15827
+ 15578 0
= 13690 15829
ind 61
= 13694 1
+ 15584 0
= 1 15833
add0 15578
law 15835
refl 15829
law 15837
subst 15834 15829 15578 15836 15838
subst 4581 15578 15829 15839 15592
subst 15832 0 15829 15840 13698
mp 15830 15831 15841
* 168 6
= 15843 1
+ 11777 168
= 15845 1
+ 60 6
+ 69 5
+ 15848 168
= 15849 1
+ 60 5
s 15851
+ 15848 17
s 15853
= 15854 1
+ 15614 1
s 15856
+ 15616 5
s 15858
= 15859 1
+ 15614 193
+ 15616 6
= 15862 14791
refl 15861
law 15864
subst 15863 15614 15572 15625 15865
= 1 15862
addS 15614 1
law 15868
subst 15867 15861 15857 15869 15865
subst 15860 15861 15825 15866 15870
= 15854 193
+ 15848 1
+ 15630 5
= 15873 15874
+ 532 1
+ 15742 5
= 15876 15877
all 15878
spec 29 59 1299
spec 15879 1 15880
spec 15875 5 15881
refl 15852
law 15883
subst 15872 15851 15856 15882 15884
subst 15855 15857 15825 15871 15885
addS 60 5
law 15887
subst 15850 15852 15825 15886 15888
= 15845 14795
subst 15890 58 60 1299 13817
subst 15846 15847 15825 15889 15891
mulS 6 1
law 15893
subst 15844 13815 15825 15892 15894
intro 15895
gen 15896
mp 15828 15842 15897
gen 15898
mp 63 15823 15899
intro 15900
* 51 193
= 15902 193
imp 56 15903
all 15904
* 51 0
= 15906 0
ind 56
mul0 51
law 15909
mp 15907 15908 15910
* 51 6
= 15912 1
+ 55 51
+ 9466 51
= 15915 1
+ 55 0
s 15917
+ 9466 0
s 15919
= 15920 1
s 55
s 9466
= 15923 193
refl 15922
law 15925
subst 15924 55 1 1299 15926
= 15920 193
add0 55
law 15929
refl 15918
law 15931
subst 15928 15917 55 15930 15932
subst 15921 15922 193 15927 15933
addS 55 0
law 15935
subst 15916 15918 193 15934 15936
mulS 51 1
law 15938
subst 15913 15914 193 15937 15939
intro 15940
gen 15941
mp 15905 15911 15942
mp 57 15901 15943
intro 15944
= 9012 1
+ 15578 1
+ 15584 5
= 15948 1
= 15948 13
refl 15947
law 15951
subst 15950 15578 0 15589 15952
subst 15949 2 1 15558 15953
mulS 1 0
law 15955
subst 15946 15947 1 15954 15956
gen 15957
mp 54 15945 15958
intro 15959
* 0 193
= 15961 0
imp 49 15962
all 15963
* 0 0
= 15965 0
ind 49
mul0 0
law 15968
mp 15966 15967 15969
* 0 6
= 15971 1
+ 48 0
+ 15794 0
= 15974 1
add0 48
law 15976
subst 15975 48 0 1299 15977
mulS 0 1
law 15979
subst 15972 15973 0 15978 15980
intro 15981
gen 15982
mp 15964 15970 15983
mp 50 15960 15984
intro 15985
= 113 25
imp 15987 1881
= 128 8
= 127 5
imp 15989 15990
all 15991
spec 40 17 1299
spec 15992 5 15993
spec 15988 1 15994
= 135 1
= 1251 1
spec 14 5 5086
subst 15997 13 8 15998 1299
subst 15996 42 8 15999 14883
mp 36 15995 16000
intro 16001
gen 16002
gen 16003
gen 16004
mp 47 15986 16005
intro 16006
+ 17 193
= 16008 14789
imp 16009 37
imp 38 16010
all 16011
= 3164 3152
imp 16013 104
ind 38
subst 15539 3152 1 4564 1299
subst 1587 3164 1 16016 14808
intro 16017
mp 16014 16015 16018
= 14846 9
inj 25 8
law 16021
+ 112 6
= 16023 1
subst 16024 14789 9 15776 1299
= 1 16023
addS 17 1
law 16027
refl 16008
law 16029
subst 16026 16008 14846 16028 16030
subst 14849 16008 9 16025 16031
mp 16020 16022 16032
mp 36 1299 16033
intro 16034
intro 16035
gen 16036
mp 16012 16019 16037
gen 16038
gen 16039
mp 41 16007 16040
intro 16041
+ 112 18
= 16043 1
+ 3675 5
= 16045 1
= 3625 9703
spec 5808 17 5809
spec 16047 1 16048
= 16045 13
spec 4996 5 4997
refl 19
law 16052
subst 16050 18 755 16051 16053
subst 16046 5749 31 16049 16054
= 1 16045
= 3676 9702
spec 9727 5 9728
spec 16057 1 16058
subst 16056 19 20 16059 16053
subst 16044 19 31 16055 16060
gen 16061
gen 16062
gen 16063
mp 35 16042 16064
intro 16065
+ 17 13
+ 135 17
= 1 16068
spec 9727 1 9728
spec 5807 5 16070
refl 26
law 16072
subst 16069 26 16067 16071 16073
= 16043 113
refl 20
law 16076
subst 16075 8 13 5763 16077
subst 16044 16067 26 16074 16078
subst 16046 20 26 16079 16059
gen 16080
gen 16081
gen 16082
mp 30 16066 16083
intro 16084
+ 18 193
+ 17 14789
= 16086 16087
imp 21 16088
all 16089
+ 8 0
+ 5 3152
= 16091 16092
ind 21
+ 18 0
= 16095 1
= 18 25
subst 16097 1 3152 4567 5739
add0 8
law 16099
subst 16096 8 16092 16098 16100
mp 16093 16094 16101
+ 3675 6
= 16103 1
s 19
s 16045
= 16106 1
s 20
s 16043
= 16109 1
+ 17 9
+ 112 15727
= 16112 113
= 1 14803
subst 16114 14789 9 15776 14819
refl 16111
law 16116
subst 16113 9 14789 16115 16117
= 1 16112
addS 17 8
law 16120
subst 16119 16111 16108 16121 16117
subst 16110 16111 16087 16118 16122
= 16106 193
refl 16105
law 16125
subst 16124 19 20 1299 16126
subst 16107 16108 16087 16123 16127
addS 18 1
law 16129
subst 16104 16105 16087 16128 16130
intro 16131
gen 16132
mp 16090 16102 16133
gen 16134
gen 16135
mp 24 16085 16136
intro 16137
= 14789 11517
imp 14 16139
all 16140
= 3152 2
ind 14
+ 0 5
= 1 16144
refl 2
law 16146
subst 16145 2 1 15558 16147
subst 4560 1 2 16148 4564
mp 16142 16143 16149
= 15727 1
s 13
= 1 11520
spec 11 1 1299
spec 10 5 16154
subst 16153 11517 16152 16155 11567
= 15727 193
refl 9
law 16158
subst 16157 8 13 1299 16159
subst 16151 16152 11517 16156 16160
subst 14804 9 11517 16161 15776
intro 16162
gen 16163
mp 16141 16150 16164
gen 16165
mp 16 16138 16166
intro 16167
+ 6 193
s 14789
= 16169 16170
imp 10 16171
all 16172
+ 193 0
= 16174 5091
ind 10
+ 6 0
= 16177 1
subst 14742 1 3152 4567 14767
add0 193
law 16180
subst 16178 193 5091 16179 16181
mp 16175 16176 16182
+ 168 6
= 16184 1
s 7
s 11523
= 16187 1
s 9
s 15727
= 16190 193
refl 16189
law 16192
subst 16191 9 14789 16115 16193
= 16187 193
refl 16186
law 16196
subst 16195 7 9 1299 16197
subst 16188 16189 16170 16194 16198
addS 6 1
law 16200
subst 16185 16186 16170 16199 16201
intro 16202
gen 16203
mp 16173 16183 16204
gen 16205
mp 12 16168 16206
intro 16207
+ 0 193
= 16209 193
imp 3 16210
all 16211
+ 0 0
= 16213 0
ind 3
mp 16214 16215 3160
+ 0 6
= 16217 1
s 2
s 16144
= 16220 193
refl 16219
law 16222
subst 16221 2 1 1299 16223
addS 0 1
law 16225
subst 16218 16219 193 16224 16226
intro 16227
gen 16228
mp 16212 16216 16229
mp 4 16208 16230"
open BagCertKernel.ReplayBlock
theorem goalOk : allowed BagCertKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take BagCertKernel.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take BagCertKernel.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take BagCertKernel.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take BagCertKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take BagCertKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take BagCertKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take BagCertKernel.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take BagCertKernel.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done BagCertKernel.Theory.pa target part7.rest := by decide +kernel
theorem verified : BagCertKernel.accept BagCertKernel.Theory.pa target certificate := 
  finish BagCertKernel.Theory.pa target certificate goalOk
    (link BagCertKernel.Theory.pa target (start certificate) 23 result0
    (link BagCertKernel.Theory.pa target part0.rest 14 result1
    (link BagCertKernel.Theory.pa target part1.rest 9 result2
    (link BagCertKernel.Theory.pa target part2.rest 2 result3
    (link BagCertKernel.Theory.pa target part3.rest 2 result4
    (link BagCertKernel.Theory.pa target part4.rest 2 result5
    (link BagCertKernel.Theory.pa target part5.rest 3 result6
    (link BagCertKernel.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)) → False)) → False) → False)) → False) → ((((n11 = n9) → (n12 = (n13 + n10))) → ((((n11 = n9) → False) → (n12 = n13)) → False)) → False))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((n11 + n14) = n9) → False)) → False) → (n13 = n12)) → ((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n11) → False)) → False) → (n13 = (n12 + n10))) → False)) → False))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n6 = 0))))))))))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (Nat.succ 0)) → False)) → False))))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (Nat.succ 0)) → False)) → False))))) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False)))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((((((n6 = n5) → (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False)))) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False))) → (n6 = n5)) → False)) → False) → (((((n6 = 0) → (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)) → False)) → False) → False)) → False)))) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)) → False)) → False) → False)) → False))) → (n6 = 0)) → False)) → False) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))) → False)) → False) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + (n11 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((n10 + n11) = (Nat.succ 0)))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → ((n10 + n11) = n9))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  BagCertKernel.export_negative verified BagCertKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))))))))))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)))) → (((n11 = n9) → (n12 = (n13 + n10))) ∧ (((n11 = n9) → False) → (n12 = n13))))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n14 : Nat, ((n11 + n14) = n9)) → (n13 = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n11)) → (n13 = (n12 + n10)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n6 = 0))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = (Nat.succ 0))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = n5)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = (Nat.succ 0))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → ((((n6 = n5) → (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0)))))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))))) → (n6 = n5))) ∧ (((n6 = 0) → (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0))))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)))))) → (n6 = 0))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + (n11 + n10))))))))))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → ((n10 + n11) = (Nat.succ 0)))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → ((n10 + n11) = n9))))))))))))))))))))))))) :=
  BagCertKernel.export_correct verified BagCertKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end BagCertReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace BagCertReplay
open BagCertKernel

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

end BagCertReplay
