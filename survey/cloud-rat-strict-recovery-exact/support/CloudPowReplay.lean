-- Self-contained CloudPowKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CloudPowKernel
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

end CloudPowKernel



namespace CloudPowKernel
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

end CloudPowKernel



namespace CloudPowKernel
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

end CloudPowKernel



namespace CloudPowKernel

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

end CloudPowKernel



namespace CloudPowKernel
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

end CloudPowKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CloudPowKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CloudPowKernel.Term.var
  | "z" => some ``CloudPowKernel.Term.zero
  | "s" => some ``CloudPowKernel.Term.succ
  | "+" => some ``CloudPowKernel.Term.add
  | "*" => some ``CloudPowKernel.Term.mul
  | "bot" => some ``CloudPowKernel.Form.bot
  | "=" => some ``CloudPowKernel.Form.eq
  | "in" => some ``CloudPowKernel.Form.mem
  | "imp" => some ``CloudPowKernel.Form.imp
  | "all" => some ``CloudPowKernel.Form.allN
  | "allS" => some ``CloudPowKernel.Form.allS
  | "refl" => some ``CloudPowKernel.Law.refl
  | "inj" => some ``CloudPowKernel.Law.injective
  | "nz" => some ``CloudPowKernel.Law.nonzero
  | "add0" => some ``CloudPowKernel.Law.addZero
  | "addS" => some ``CloudPowKernel.Law.addSucc
  | "mul0" => some ``CloudPowKernel.Law.mulZero
  | "mulS" => some ``CloudPowKernel.Law.mulSucc
  | "?" => some ``CloudPowKernel.Proof.hole
  | "hyp" => some ``CloudPowKernel.Proof.hyp
  | "law" => some ``CloudPowKernel.Proof.law
  | "intro" => some ``CloudPowKernel.Proof.intro
  | "mp" => some ``CloudPowKernel.Proof.app
  | "dne" => some ``CloudPowKernel.Proof.dne
  | "gen" => some ``CloudPowKernel.Proof.genN
  | "genS" => some ``CloudPowKernel.Proof.genS
  | "spec" => some ``CloudPowKernel.Proof.specN
  | "specS" => some ``CloudPowKernel.Proof.specS
  | "subst" => some ``CloudPowKernel.Proof.subst
  | "ind" => some ``CloudPowKernel.Proof.ind
  | "comp" => some ``CloudPowKernel.Proof.comp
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

end CloudPowKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace CloudPowKernel.ReplayBlock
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

end CloudPowKernel.ReplayBlock


namespace CloudPowReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CloudPowKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
* 5 3
= 108 25
imp 109 9
all 110
imp 111 9
v n5
= 108 113
imp 114 9
all 115
imp 116 9
= 3 1
imp 117 118
imp 112 119
all 120
= 24 49
imp 122 9
all 123
imp 124 9
v n9
* 5 126
s 127
+ 128 3
= 129 55
imp 130 9
all 131
imp 132 9
+ 60 127
= 39 134
imp 135 9
all 136
imp 137 9
imp 138 9
imp 133 139
imp 140 9
imp 48 141
imp 125 142
all 143
all 144
+ 75 3
s 113
* 147 5
s 148
= 146 149
imp 150 9
all 151
imp 152 9
* 3 149
+ 154 39
= 13 155
imp 156 9
all 157
imp 158 9
imp 159 9
imp 153 160
imp 161 9
imp 162 9
imp 145 163
imp 164 9
imp 165 9
imp 22 166
imp 167 9
imp 168 9
all 169
imp 170 9
imp 171 9
all 172
imp 173 9
v n8
* 5 175
s 176
+ 177 3
= 178 55
imp 179 9
all 180
imp 181 9
+ 60 176
= 39 183
imp 184 9
all 185
imp 186 9
imp 187 9
imp 182 188
imp 189 9
imp 48 190
imp 125 191
all 192
all 193
= 74 149
imp 195 9
all 196
imp 197 9
+ 154 32
= 13 199
imp 200 9
all 201
imp 202 9
imp 203 9
imp 198 204
imp 205 9
imp 206 9
imp 194 207
imp 208 9
imp 209 9
imp 22 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
= 108 32
imp 219 9
all 220
imp 221 9
= 108 13
imp 223 9
all 224
imp 225 9
imp 226 118
imp 222 227
all 228
imp 218 229
imp 174 230
imp 121 231
all 232
all 233
all 234
all 235
all 236
imp 237 9
imp 107 238
imp 239 9"
noncomputable def certificate : CloudPowKernel.Proof :=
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 231 89
all 246
imp 247 89
imp 248 206
all 249
= 59 17
imp 251 89
all 252
imp 253 89
imp 254 254
imp 102 255
all 256
imp 257 89
imp 92 258
imp 259 89
imp 260 89
imp 102 261
imp 262 89
all 263
+ 51 1
= 265 5
imp 266 89
all 267
imp 268 89
imp 269 212
all 270
= 265 6
imp 272 89
all 273
imp 274 89
all 275
s 127
= 7 277
imp 278 89
all 279
imp 280 89
* 277 1
+ 282 5
= 283 17
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
imp 290 89
all 291
imp 292 89
all 293
all 294
= 7 127
imp 296 89
all 297
imp 298 89
+ 69 1
= 300 127
imp 301 89
imp 299 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
imp 269 310
all 311
all 312
= 17 0
= 1 127
imp 314 315
= 265 127
imp 317 89
all 318
imp 319 89
* 127 1
+ 321 5
= 322 142
imp 323 89
all 324
imp 325 89
imp 326 89
imp 299 327
imp 328 89
imp 320 329
imp 330 89
imp 316 331
imp 332 89
imp 304 333
all 334
all 335
all 336
all 337
= 5 0
= 1 17
imp 339 340
= 265 17
imp 342 89
all 343
imp 344 89
= 7 17
imp 346 89
all 347
imp 348 89
+ 70 5
= 350 127
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 345 357
imp 358 89
imp 341 359
imp 360 89
imp 361 89
all 362
imp 363 89
all 364
all 365
imp 188 123
all 367
all 368
= 59 127
imp 370 89
all 371
imp 372 89
= 59 142
imp 374 89
all 375
imp 376 89
imp 373 254
imp 377 378
all 379
imp 380 89
imp 254 381
imp 382 89
imp 383 89
imp 373 384
imp 385 89
imp 377 254
imp 373 387
all 388
imp 389 89
imp 373 390
imp 391 89
imp 392 89
imp 254 393
imp 394 89
imp 386 395
all 396
all 397
all 398
= 321 17
imp 400 89
all 401
imp 402 89
= 321 18
imp 404 89
all 405
imp 406 89
= 321 5
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
all 415
imp 407 403
imp 411 417
all 418
all 419
all 420
+ 17 163
+ 0 321
= 422 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 70 5
imp 431 89
all 432
imp 433 89
imp 430 434
all 435
all 436
v n5
* 438 5
+ 142 439
* 438 1
+ 127 441
= 440 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
+ 127 439
+ 17 441
= 450 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
= 440 451
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 458 465
imp 449 466
all 467
all 468
all 469
all 470
* 142 5
+ 127 472
* 142 1
+ 17 474
= 473 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
+ 17 472
+ 127 474
= 483 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 482 491
all 492
all 493
all 494
= 474 127
imp 496 89
all 497
imp 498 89
imp 482 458
imp 499 500
all 501
all 502
all 503
all 504
imp 434 430
all 506
all 507
= 59 438
imp 509 89
all 510
imp 511 89
imp 512 254
imp 377 513
all 514
imp 515 89
imp 377 516
imp 517 89
imp 518 89
imp 373 519
imp 520 89
imp 373 513
all 522
imp 523 89
imp 377 524
imp 525 89
imp 526 89
imp 254 527
imp 528 89
imp 521 529
imp 449 530
all 531
all 532
all 533
all 534
imp 314 339
= 7 142
imp 537 89
all 538
imp 539 89
* 127 17
+ 541 1
= 542 142
imp 543 89
imp 540 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 320 549
imp 550 89
imp 536 551
imp 552 89
imp 304 553
all 554
all 555
all 556
all 557
imp 339 206
imp 345 307
imp 560 89
imp 559 561
imp 562 89
imp 563 89
all 564
imp 565 89
all 566
all 567
imp 215 349
all 569
all 570
s 142
+ 572 1
s 438
= 573 574
imp 575 89
all 576
imp 577 89
* 572 5
+ 579 127
= 580 438
* 572 1
+ 582 17
= 583 438
imp 584 219
imp 581 585
imp 578 586
all 587
all 588
all 589
all 590
all 591
all 592
+ 277 1
= 594 438
imp 595 89
all 596
imp 597 89
* 142 127
+ 599 17
= 600 438
imp 601 89
imp 598 602
imp 603 89
= 7 438
imp 605 89
all 606
imp 607 89
+ 472 1
= 609 438
imp 610 89
imp 608 611
imp 612 89
= 127 5
= 17 1
imp 615 89
imp 614 616
imp 617 89
imp 613 618
imp 604 619
all 620
all 621
all 622
all 623
all 624
all 625
imp 333 304
imp 553 627
imp 320 628
all 629
all 630
all 631
all 632
imp 333 301
imp 553 634
all 635
all 636
all 637
all 638
+ 142 321
= 422 640
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 361 647
all 648
all 649
all 650
= 127 0
= 5 17
imp 652 653
= 265 142
imp 655 89
all 656
imp 657 89
= 184 142
imp 659 89
all 660
imp 661 89
+ 474 17
= 663 127
imp 664 89
all 665
imp 666 89
imp 667 89
imp 662 668
imp 669 89
imp 658 670
imp 671 89
imp 654 672
imp 673 89
imp 512 387
all 675
imp 676 89
imp 373 677
imp 678 89
imp 679 89
imp 377 680
imp 681 89
imp 529 682
imp 674 683
all 684
all 685
all 686
all 687
= 25 127
imp 689 89
all 690
imp 691 89
imp 386 89
all 693
imp 694 89
imp 692 695
all 696
all 697
all 698
all 695
all 700
imp 434 411
imp 403 702
all 703
all 704
all 705
* 541 1
= 707 163
imp 708 89
all 709
imp 710 89
imp 434 711
all 712
all 713
all 714
imp 314 89
imp 711 434
imp 716 717
all 718
all 719
all 720
= 321 438
imp 722 89
all 723
imp 724 89
= 321 142
imp 726 89
all 727
imp 728 89
v n6
= 59 730
imp 731 89
all 732
imp 733 89
imp 512 377
imp 734 735
all 736
imp 737 89
imp 729 738
imp 739 89
imp 740 89
imp 725 741
imp 742 89
* 17 438
= 59 744
imp 745 89
all 746
imp 747 89
* 17 142
= 59 749
imp 750 89
all 751
imp 752 89
* 17 127
= 59 754
imp 755 89
all 756
imp 757 89
imp 753 758
imp 748 759
imp 743 760
all 761
all 762
all 763
all 764
all 765
imp 119 434
all 767
all 768
= 1 51
imp 254 770
imp 373 771
all 772
= 55 17
imp 774 89
all 775
imp 776 89
= 59 51
imp 778 89
all 779
imp 780 89
imp 254 781
imp 373 782
all 783
imp 784 89
imp 97 785
imp 786 89
imp 787 89
imp 777 788
imp 789 89
imp 773 790
all 791
all 792
= 321 69
imp 794 89
all 795
imp 796 89
imp 403 797
all 798
all 799
all 800
imp 373 770
imp 254 802
all 803
= 59 541
imp 805 89
all 806
imp 807 89
imp 808 373
imp 373 808
imp 810 89
imp 809 811
imp 812 89
imp 804 813
all 814
all 815
all 816
imp 377 770
imp 254 818
all 819
imp 808 254
imp 254 808
imp 822 89
imp 821 823
imp 824 89
imp 820 825
all 826
all 827
all 828
imp 377 771
all 830
imp 773 831
imp 403 832
all 833
all 834
all 835
= 184 277
imp 837 89
all 838
imp 839 89
+ 282 17
= 841 142
imp 842 89
all 843
imp 844 89
imp 845 89
imp 840 846
imp 847 89
= 283 142
imp 849 89
all 850
imp 851 89
imp 852 89
imp 281 853
imp 854 89
imp 855 119
imp 848 856
all 857
all 858
all 859
all 860
* 183 127
s 862
= 7 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 5
= 142 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 863 1
+ 877 5
= 878 142
imp 879 89
all 880
imp 881 89
imp 882 89
imp 867 883
imp 884 89
imp 876 885
all 886
all 887
all 888
all 889
* 277 142
s 891
= 184 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 17
= 438 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
= 7 892
imp 906 89
all 907
imp 908 89
+ 897 5
= 438 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 917 119
imp 905 918
all 919
all 920
all 921
all 922
all 923
s 51
+ 925 1
* 51 5
s 927
= 926 928
imp 929 89
all 930
imp 931 89
* 1 928
+ 933 51
= 17 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 932 939
imp 940 89
= 184 0
imp 942 89
all 943
imp 944 89
* 5 730
s 946
+ 947 1
s 183
* 949 127
s 950
= 948 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 946
= 142 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
imp 876 964
imp 945 965
all 966
all 967
= 594 928
imp 969 89
all 970
imp 971 89
+ 933 127
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 968 981
imp 982 89
imp 983 89
imp 941 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 770
all 993
all 994
= 25 69
imp 996 89
all 997
imp 998 89
imp 269 999
all 1000
all 1001
imp 207 123
imp 434 1003
all 1004
all 1005
= 48 5
imp 1007 89
all 1008
imp 1009 89
imp 1010 206
all 1011
imp 254 119
imp 434 1013
all 1014
all 1015
imp 781 770
all 1017
imp 885 876
all 1019
all 1020
all 1021
all 1022
imp 876 89
all 1024
imp 1025 89
all 1026
all 1027
all 1028
s 730
= 184 1030
imp 1031 89
all 1032
imp 1033 89
v n7
* 5 1035
s 1036
+ 1037 1
= 1038 951
imp 1039 89
all 1040
imp 1041 89
+ 956 1036
= 142 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 876 1050
imp 1034 1051
all 1052
all 1053
s 572
* 1055 5
s 1056
= 594 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 127
= 17 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
imp 1070 89
imp 1054 1071
imp 1072 89
imp 1073 89
imp 941 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
= 184 1035
imp 1083 89
all 1084
imp 1085 89
v n8
* 5 1087
s 1088
+ 1089 1
= 1090 951
imp 1091 89
all 1092
imp 1093 89
+ 956 1088
= 142 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 876 1102
imp 1086 1103
all 1104
all 1105
* 574 5
s 1107
= 594 1108
imp 1109 89
all 1110
imp 1111 89
* 1 1108
+ 1113 127
= 17 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1112 1119
imp 1120 89
imp 1121 89
imp 1106 1122
imp 1123 89
imp 1124 89
imp 941 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
* 1 127
= 5 1134
imp 1135 89
imp 1133 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1082 1141
all 1142
all 1143
all 1144
* 5 438
s 1146
+ 1147 1
= 1148 951
imp 1149 89
all 1150
imp 1151 89
+ 956 1146
= 142 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1152 1158
imp 1159 89
imp 876 1160
imp 945 1161
all 1162
all 1163
imp 941 89
imp 1164 1165
imp 1166 89
imp 1167 89
imp 941 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
all 1176
= 265 69
imp 1178 89
all 1179
imp 1180 89
imp 269 1181
imp 345 1182
all 1183
all 1184
= 8 127
imp 1186 89
all 1187
imp 1188 89
imp 1189 254
imp 269 1190
all 1191
imp 136 89
imp 1192 1193
imp 1194 89
imp 1195 89
imp 269 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
all 1201
all 1202
* 5 5
* 5 1204
s 1205
= 58 1206
imp 1207 89
all 1208
imp 1209 89
imp 269 1210
all 1211
* 541 59
* 163 70
= 1213 1214
all 1215
all 1216
all 1217
all 1218
= 8 142
imp 1220 89
all 1221
imp 1222 89
imp 1223 512
imp 269 1224
all 1225
* 183 438
s 1227
* 1228 5
* 277 438
s 1230
* 1231 1
s 1232
= 1229 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 349 1240
imp 692 1241
imp 1226 1242
imp 658 1243
all 1244
all 1245
all 1246
all 1247
s 70
* 5 1249
+ 1250 1
* 17 1251
s 1252
s 69
* 1254 1249
= 1253 1255
all 1256
all 1257
all 1258
imp 219 373
imp 269 1260
all 1261
* 6 142
s 1263
* 1264 1
* 892 17
s 1266
= 1265 1267
imp 1268 89
all 1269
imp 1270 89
imp 299 1271
all 1272
imp 1273 89
all 1274
imp 1275 89
imp 1262 1276
imp 345 1277
all 1278
all 1279
s 282
+ 541 5
* 1281 1282
+ 17 1283
* 1 1282
+ 1285 17
* 1286 277
+ 1287 5
= 1284 1288
all 1289
all 1290
all 1291
all 1292
* 892 1
= 1294 5
imp 1295 89
all 1296
imp 1297 89
+ 438 5
= 1299 898
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 896 1304
imp 1305 89
imp 1298 1306
imp 905 1307
all 1308
all 1309
all 1310
all 1311
all 1312
imp 1189 377
imp 269 1314
all 1315
= 5 898
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 896 1321
imp 1322 89
= 184 438
imp 1324 89
all 1325
imp 1326 89
* 183 730
s 1328
= 7 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 5
= 1035 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
= 127 1335
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1333 1347
imp 1348 89
imp 1342 1349
imp 1327 1350
all 1351
all 1352
imp 1353 89
imp 1323 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1189 1359
imp 1316 1360
imp 320 1361
all 1362
all 1363
all 1364
all 1365
imp 876 1223
all 1367
all 1368
all 1369
all 1370
= 143 5
imp 1372 89
all 1373
imp 1374 89
* 183 142
s 1376
= 7 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 5
= 127 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1342 1390
imp 1327 1391
all 1392
all 1393
imp 1394 89
all 1395
imp 1396 89
imp 1375 1397
imp 1192 1398
imp 269 1399
all 1400
all 1401
all 1402
all 1403
s 579
= 594 1405
imp 1406 89
all 1407
imp 1408 89
* 1 1405
+ 1410 127
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1409 1416
imp 1417 89
= 184 730
imp 1419 89
all 1420
imp 1421 89
* 183 1035
s 1423
= 7 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 5
= 1087 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 1437 876
imp 1422 1438
all 1439
all 1440
imp 1441 89
imp 1418 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
all 1450
all 1451
all 1452
all 1453
* 183 1087
s 1455
= 7 1456
imp 1457 89
all 1458
imp 1459 89
v n9
* 1 1456
+ 1462 5
= 1461 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1460 1468
imp 1469 89
imp 1470 1342
imp 1327 1471
all 1472
all 1473
= 184 127
imp 1475 89
all 1476
imp 1477 89
= 438 1383
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1381 1483
imp 1484 89
imp 1485 1342
imp 1478 1486
imp 1474 1487
all 1488
all 1489
all 1490
all 1491
all 1492
all 1493
all 1494
imp 1422 1051
all 1496
all 1497
imp 1418 89
imp 1498 1499
imp 1500 89
imp 1501 89
imp 941 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
* 127 438
s 1511
+ 1512 1
= 1513 1057
imp 1514 89
all 1515
imp 1516 89
+ 1062 1511
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 1054 1526
imp 1527 89
imp 1528 89
imp 941 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1510 1537
all 1538
all 1539
all 1540
imp 1510 89
all 1542
imp 1543 89
all 1544
all 1545
imp 773 804
all 1547
all 1548
imp 377 802
all 1550
imp 808 770
imp 377 1552
all 1553
imp 831 1554
imp 1551 1555
all 1556
all 1557
all 1558
imp 512 771
all 1560
imp 1510 1561
all 1562
all 1563
imp 773 1564
all 1565
all 1566
imp 512 770
imp 734 1568
all 1569
* 5 1461
s 1571
+ 1572 1
= 1573 951
imp 1574 89
all 1575
imp 1576 89
+ 956 1571
= 142 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 876 1585
imp 1086 1586
all 1587
all 1588
= 573 1108
imp 1590 89
all 1591
imp 1592 89
+ 1113 142
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1593 1599
imp 1600 89
imp 1601 89
imp 1589 1602
imp 1603 89
imp 1604 89
imp 941 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1133 773
imp 1613 1614
imp 1570 1615
all 1616
all 1617
all 1618
all 1619
all 1620
hyp
mp 1546 1622 1622
= 184 1087
imp 1624 89
all 1625
imp 1626 89
imp 1627 1586
all 1628
all 1629
* 1030 5
s 1631
= 594 1632
imp 1633 89
all 1634
imp 1635 89
* 1 1632
+ 1637 127
= 17 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1645 89
imp 1630 1646
imp 1647 89
imp 1648 89
imp 941 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 831
v n10
* 5 1659
s 1660
+ 1661 1
= 1662 951
imp 1663 89
all 1664
imp 1665 89
+ 956 1660
= 142 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 876 1674
imp 1422 1675
all 1676
all 1677
imp 1678 1499
imp 1679 89
imp 1680 89
imp 941 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 1561
all 1690
imp 373 1568
all 1692
imp 734 771
all 1694
imp 1510 1695
all 1696
all 1697
imp 831 1698
spec 1566 5 1622
spec 1699 127 1700
imp 512 802
all 1702
imp 734 770
imp 254 1704
all 1705
imp 1695 1706
spec 1548 127 1622
spec 1707 5 1708
imp 1627 1675
all 1710
all 1711
imp 1712 1646
imp 1713 89
imp 1714 89
imp 941 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 1695
v n11
* 5 1725
s 1726
+ 1727 1
= 1728 951
imp 1729 89
all 1730
imp 1731 89
+ 956 1726
= 142 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1732 1738
imp 1739 89
imp 876 1740
imp 1422 1741
all 1742
all 1743
imp 1744 1499
imp 1745 89
imp 1746 89
imp 941 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
= 59 1035
imp 1756 89
all 1757
imp 1758 89
imp 1759 771
all 1760
imp 1755 1761
all 1762
imp 512 1704
all 1764
= 59 1087
imp 1766 89
all 1767
imp 1768 89
imp 1769 771
all 1770
imp 1510 1771
all 1772
all 1773
imp 1695 1774
spec 1566 127 1622
spec 1775 142 1776
imp 1759 770
imp 254 1778
all 1779
imp 1761 1780
spec 1548 142 1622
spec 1781 127 1782
mp 1570 1783 1622
mp 1765 1777 1784
spec 1763 17 1785
spec 1724 5 1786
mp 1613 1787 1622
mp 1703 1709 1788
mp 1693 1701 1789
spec 1691 17 1790
spec 1658 1 1791
mp 1133 1792 1622
intro 1793
intro 1794
intro 1795
gen 1796
gen 1797
gen 1798
gen 1799
gen 1800
mp 1621 1623 1801
intro 1802
intro 1803
imp 1082 1561
all 1805
imp 1563 1806
all 1807
imp 992 831
all 1809
ind 1563
= 1 5
imp 945 1051
all 1813
all 1814
imp 1815 981
imp 1816 89
imp 1817 89
imp 941 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 770
spec 994 5 1622
spec 1827 1 1828
mp 992 1829 1622
refl 1
law 1831
subst 1812 1 51 1830 1832
spec 1017 1 1622
mp 781 1834 1622
intro 1835
intro 1836
gen 1837
subst 1561 51 1 1833 1838
intro 1839
gen 1840
mp 1810 1811 1841
s 1035
= 184 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 1103
all 1848
all 1849
s 574
* 1851 5
s 1852
= 594 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 127
= 17 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
imp 1866 89
imp 1850 1867
imp 1868 89
imp 1869 89
imp 941 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
* 1 142
= 5 1879
imp 1880 89
imp 1657 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1878 1886
imp 1034 1586
all 1888
all 1889
imp 1890 1071
imp 1891 89
imp 1892 89
imp 941 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1086 1675
all 1902
all 1903
imp 1904 1122
imp 1905 89
imp 1906 89
imp 941 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
* 1 438
= 5 1916
imp 1917 89
imp 1915 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1901 1923
all 1924
spec 1144 17 1622
spec 1925 5 1926
spec 1887 1 1927
mp 1082 1928 1622
imp 734 802
all 1930
refl 5
law 1932
subst 340 5 1134 1622 1933
imp 1759 802
all 1935
imp 1759 1552
all 1937
imp 1761 1938
imp 1936 1939
imp 1769 802
all 1941
imp 1769 1552
all 1943
imp 1771 1944
imp 1942 1945
all 1946
spec 1558 142 1622
spec 1947 1 1948
spec 1940 127 1949
imp 1657 1761
spec 1951 1 1622
mp 1133 1952 1622
mp 1695 1950 1953
mp 1570 1954 1622
subst 1761 1134 5 1934 1955
intro 1956
mp 1135 1622 1622
intro 1958
intro 1959
mp 1137 1622 1960
intro 1961
dne 1962
mp 1135 1957 1963
intro 1964
mp 1133 1622 1622
intro 1966
intro 1967
mp 1137 1622 1968
intro 1969
dne 1970
mp 1133 1965 1971
intro 1972
mp 1138 1973 1622
mp 1931 1622 1974
intro 1975
gen 1976
mp 1140 1929 1977
intro 1978
dne 1979
intro 1980
gen 1981
intro 1982
gen 1983
mp 1808 1842 1984
intro 1985
gen 1986
gen 1987
mp 1567 1804 1988
intro 1989
spec 1702 1 1622
mp 377 1991 1622
imp 254 1568
all 1993
= 59 599
imp 1995 89
all 1996
imp 1997 89
imp 1998 373
imp 373 1998
imp 2000 89
imp 1999 2001
imp 2002 89
imp 1994 2003
* 438 17
= 59 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 254
imp 254 2009
imp 2011 89
imp 2010 2012
imp 2013 89
imp 1706 2014
all 2015
spec 828 17 1622
spec 2016 5 2017
spec 2004 1 2018
imp 512 818
all 2020
= 70 438
imp 2022 89
all 2023
imp 2024 89
imp 1695 773
imp 2025 2026
spec 835 1 1622
spec 834 127 2028
spec 2027 17 2029
mp 377 2030 1622
mp 2021 2031 1622
mp 820 2019 2032
mp 821 1622 1622
intro 2034
intro 2035
mp 824 2033 2036
intro 2037
dne 2038
mp 808 2039 1622
mp 254 1992 2040
intro 2041
intro 2042
gen 2043
intro 2044
intro 2045
gen 2046
gen 2047
gen 2048
mp 1559 1990 2049
intro 2050
spec 1550 1 1622
mp 373 2052 1622
mp 254 2053 1622
intro 2054
intro 2055
gen 2056
intro 2057
gen 2058
gen 2059
mp 1549 2051 2060
intro 2061
imp 1082 89
all 2063
imp 2064 89
imp 1544 2065
all 2066
imp 992 89
all 2068
imp 2069 89
ind 1544
spec 2068 51 1622
spec 1176 1 1622
mp 1176 2072 2073
intro 2074
mp 2070 2071 2075
imp 1878 89
all 2077
imp 2078 89
* 1 17
spec 2077 2080 1622
* 127 730
s 2082
+ 2083 1
= 2084 1853
imp 2085 89
all 2086
imp 2087 89
+ 1858 2082
= 17 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2088 2094
imp 2095 89
imp 2096 89
imp 1850 2097
imp 2098 89
imp 2099 89
imp 941 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 1133 2108
imp 1422 1586
all 2110
all 2111
imp 2112 1499
imp 2113 89
imp 2114 89
imp 941 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
* 127 1035
s 2124
+ 2125 1
= 2126 1057
imp 2127 89
all 2128
imp 2129 89
+ 1062 2124
= 17 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2130 2136
imp 2137 89
imp 2138 89
imp 1890 2139
imp 2140 89
imp 2141 89
imp 941 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2123 2150
all 2151
spec 1540 17 1622
spec 2152 5 2153
spec 2109 1 2154
mp 1510 2155 1622
mp 1537 2081 2156
intro 2157
mp 2079 1622 2158
intro 2159
gen 2160
mp 1543 1622 2161
intro 2162
dne 2163
intro 2164
gen 2165
mp 2067 2076 2166
gen 2167
mp 1546 2062 2168
intro 2169
* 142 730
s 2171
+ 2172 1
= 2173 1853
imp 2174 89
all 2175
imp 2176 89
+ 1858 2171
= 17 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2177 2183
imp 2184 89
imp 2185 89
imp 1850 2186
imp 2187 89
imp 2188 89
imp 941 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
s 1087
= 184 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 1586
all 2203
all 2204
* 438 1035
s 2206
+ 2207 1
s 1030
* 2209 5
s 2210
= 2208 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 2206
= 17 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2224 89
imp 2205 2225
imp 2226 89
imp 2227 89
imp 941 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
= 7 1228
imp 2237 89
all 2238
imp 2239 89
* 1 1228
+ 2241 5
= 730 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
imp 2249 876
imp 2202 2250
all 2251
all 2252
imp 2253 89
imp 2224 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
s 1843
* 2262 5
s 2263
= 594 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 127
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
s 1461
= 184 2278
imp 2279 89
all 2280
imp 2281 89
imp 1342 876
imp 2282 2283
all 2284
all 2285
imp 2286 89
imp 2277 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
= 1461 1430
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 1428 2300
imp 2301 89
imp 2302 876
imp 1422 2303
all 2304
all 2305
imp 2306 89
imp 1418 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
all 2315
all 2316
spec 1453 5 1622
spec 2317 1 2318
spec 1451 277 2319
spec 2295 749 2320
imp 2282 1675
all 2322
all 2323
* 730 1087
s 2325
+ 2326 1
= 2327 2264
imp 2328 89
all 2329
imp 2330 89
+ 2269 2325
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2331 2337
imp 2338 89
imp 2339 89
imp 2324 2340
imp 2341 89
imp 2342 89
imp 941 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
s 1659
= 184 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 1741
all 2357
all 2358
* 1035 1461
s 2360
+ 2361 1
s 2198
* 2363 5
s 2364
= 2362 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 2360
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
imp 2378 89
imp 2359 2379
imp 2380 89
imp 2381 89
imp 941 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 127 934
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 932 2395
imp 2396 89
= 438 869
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 867 2402
imp 2403 89
= 438 1667
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 1666 2409
imp 2410 89
imp 2404 2411
imp 2282 2412
all 2413
all 2414
= 127 2332
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2331 2420
imp 2421 89
imp 2422 89
imp 2415 2423
imp 2424 89
imp 2425 89
imp 2397 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
spec 2388 5 1622
spec 2429 1 1622
* 51 127
s 2434
= 926 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 51
= 142 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
= 265 1030
imp 2449 89
all 2450
imp 2451 89
= 265 1843
imp 2453 89
all 2454
imp 2455 89
* 51 142
s 2457
= 7 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 5
= 438 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
* 51 17
s 2472
= 7 2473
imp 2474 89
all 2475
imp 2476 89
* 1 2473
+ 2478 5
= 127 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
imp 2471 2486
imp 2456 2487
spec 2252 0 1622
spec 2488 51 2489
spec 275 438 1622
mp 2452 2490 2491
mp 2448 2492 1622
mp 941 1622 2493
= 5 1035
imp 2495 89
* 949 438
s 2497
= 1573 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 1571
= 730 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
+ 949 1
= 2512 2198
imp 2513 89
all 2514
imp 2515 89
s 277
+ 2517 1
= 2518 2278
imp 2519 89
all 2520
imp 2521 89
* 2517 730
s 2523
= 7 2524
imp 2525 89
all 2526
imp 2527 89
* 1 2524
+ 2529 5
= 1035 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
* 2517 142
s 2538
= 7 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 5
= 438 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
imp 2537 2552
imp 2522 2553
* 1 1087
imp 1437 2249
imp 2356 2556
all 2557
spec 2558 6 1622
spec 2554 2555 2559
= 594 5
imp 2561 89
all 2562
imp 2563 89
= 2518 6
imp 2565 89
all 2566
imp 2567 89
imp 2564 2568
spec 190 6 1622
spec 2569 1035 2570
mp 1627 2571 1622
mp 2516 2560 2572
= 594 1461
imp 2574 89
all 2575
imp 2576 89
* 277 730
s 2578
= 7 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 5
= 1035 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
= 1662 2524
imp 2593 89
all 2594
imp 2595 89
+ 2529 1660
= 1035 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 2592 2604
imp 2577 2605
= 184 1659
imp 2607 89
all 2608
imp 2609 89
* 949 1035
s 2611
= 1728 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 1726
= 1087 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
imp 1437 2625
imp 2610 2626
all 2627
spec 2628 5 1622
spec 2606 1 2629
mp 1627 2630 1622
all 2558
s 1725
= 184 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 1471
all 2638
all 2639
= 594 2278
imp 2641 89
all 2642
imp 2643 89
imp 917 2592
imp 2644 2645
imp 2640 2646
v n12
s 2648
= 184 2649
imp 2650 89
all 2651
imp 2652 89
* 183 1461
s 2654
= 7 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 5
= 1659 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
imp 2668 1437
imp 2653 2669
all 2670
all 2671
imp 2249 1437
imp 2356 2673
imp 2672 2674
all 2675
* 183 1659
s 2677
= 7 2678
imp 2679 89
all 2680
imp 2681 89
* 1 2678
+ 2683 5
= 1725 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
imp 2691 1470
imp 1327 2692
all 2693
all 2694
imp 1342 1470
imp 1478 2696
imp 2695 2697
all 2698
all 2699
* 183 1725
s 2701
= 7 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 5
= 2648 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
= 1659 1335
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 1333 2720
imp 2721 89
imp 2715 2722
imp 1327 2723
all 2724
all 2725
= 1087 1383
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 1381 2731
imp 2732 89
imp 2733 2668
imp 1478 2734
imp 2726 2735
all 2736
all 2737
all 2738
* 183 2648
s 2740
= 7 2741
imp 2742 89
all 2743
imp 2744 89
v n13
* 1 2741
+ 2747 5
= 2746 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2745 2753
imp 2754 89
imp 2755 1342
imp 1327 2756
all 2757
all 2758
imp 1485 2691
imp 1478 2760
imp 2759 2761
all 2762
all 2763
all 2764
all 2765
v n14
= 2767 1463
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 1460 2772
imp 2773 89
imp 2774 1342
imp 1327 2775
all 2776
all 2777
= 2648 1335
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 1333 2783
imp 2784 89
imp 1485 2785
imp 1478 2786
imp 2778 2787
all 2788
all 2789
all 2790
all 2791
all 2792
spec 1494 438 1622
spec 2793 142 2794
spec 2766 127 2795
spec 2739 17 2796
spec 2700 1843 2797
spec 2676 5 2798
spec 2647 1 2799
mp 2632 2800 1622
mp 2202 2801 1622
mp 876 2802 1622
mp 2249 2631 2803
mp 2511 2573 2804
intro 2805
= 25 1087
imp 2807 89
all 2808
imp 2809 89
imp 616 2564
imp 136 2811
spec 225 5 1622
spec 2812 1035 2813
= 594 6
imp 2815 89
all 2816
imp 2817 89
imp 2818 136
spec 368 5 1622
spec 2819 1035 2820
mp 2202 2821 1622
mp 2810 2814 2822
mp 2496 2823 1622
mp 1627 2806 2824
mp 1585 1622 2825
intro 2826
* 17 1659
s 2828
+ 2829 1
s 6
* 2831 142
s 2832
= 2830 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 2828
= 438 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
subst 340 5 1035 1622 1933
s 2278
* 2848 142
s 2849
= 1662 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 1660
= 438 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
* 2198 127
s 2864
= 7 2865
imp 2866 89
all 2867
imp 2868 89
* 1 2865
+ 2870 5
= 142 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2869 2876
imp 2877 89
+ 1843 1
= 2879 2865
imp 2880 89
all 2881
imp 2882 89
+ 2870 1035
= 142 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2883 2889
imp 2890 89
+ 2198 1
* 2278 142
s 2893
= 2892 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 1087
= 438 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
= 7 2894
imp 2908 89
all 2909
imp 2910 89
+ 2899 5
= 438 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
= 1035 1
imp 2919 2920
imp 2907 2921
* 2352 438
s 2923
= 184 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 17
= 730 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
= 7 2924
imp 2938 89
all 2939
imp 2940 89
+ 2929 5
= 730 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2941 2947
imp 2948 89
imp 2949 119
imp 2937 2950
all 2951
= 184 2579
imp 2953 89
all 2954
imp 2955 89
+ 2584 17
= 1035 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2956 2962
imp 2963 89
imp 2592 119
imp 2964 2965
all 2966
all 2967
= 1087 898
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 896 2973
imp 2974 89
= 1087 910
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 909 2980
imp 2981 89
imp 2982 119
imp 2975 2983
all 2984
all 2985
all 2986
spec 923 127 1622
spec 2987 17 2988
spec 2968 1035 2989
spec 2952 730 2990
spec 2922 1 2991
* 2198 438
s 2993
= 2879 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 1035
= 730 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
= 2892 2198
imp 3008 89
all 3009
imp 3010 89
+ 2278 1
= 3012 2278
imp 3013 89
all 3014
imp 3015 89
* 2278 730
s 3017
= 7 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 5
= 1035 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
imp 3031 2919
imp 3016 3032
spec 2558 1035 1622
spec 3033 730 3034
spec 107 1843 1622
mp 3011 3035 3036
mp 3007 3037 1622
mp 2891 2992 3038
= 184 1264
imp 3040 89
all 3041
imp 3042 89
* 1 1264
+ 3044 17
= 438 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
subst 3052 5 1035 1622 1622
mp 2878 3039 3053
subst 2863 730 1 3054 1622
subst 2846 1035 5 2847 3055
mp 1585 1622 3056
intro 3057
mp 2496 2827 3058
intro 3059
dne 3060
intro 3061
intro 3062
gen 3063
gen 3064
mp 2205 1622 3065
mp 2224 3066 1622
intro 3067
mp 2227 2494 3068
intro 3069
mp 2230 2433 3070
intro 3071
mp 2431 2432 3072
intro 3073
intro 3074
mp 2253 1622 1622
intro 3076
intro 3077
mp 2255 1622 3078
intro 3079
dne 3080
mp 2253 3075 3081
intro 3082
mp 2224 1622 1622
intro 3084
intro 3085
mp 2255 1622 3086
intro 3087
dne 3088
mp 2224 3083 3089
intro 3090
mp 2256 3091 1622
mp 2390 1622 3092
intro 3093
gen 3094
mp 2258 1622 3095
intro 3096
dne 3097
mp 2351 1622 3098
intro 3099
gen 3100
mp 2261 2321 3101
intro 3102
dne 3103
intro 3104
mp 1418 1622 1622
intro 3106
intro 3107
mp 1500 1622 3108
intro 3109
dne 3110
mp 1418 3105 3111
intro 3112
mp 1498 1622 1622
intro 3114
intro 3115
mp 1500 1622 3116
intro 3117
dne 3118
mp 1498 3113 3119
intro 3120
mp 1501 1622 1622
intro 3122
intro 3123
mp 1503 1622 3124
intro 3125
dne 3126
mp 1501 3121 3127
intro 3128
mp 941 1622 1622
intro 3130
intro 3131
mp 1503 1622 3132
intro 3133
dne 3134
mp 941 3129 3135
intro 3136
mp 1504 3137 1622
mp 2236 1622 3138
intro 3139
gen 3140
mp 1506 1622 3141
intro 3142
dne 3143
mp 2197 1622 3144
intro 3145
gen 3146
mp 1509 1622 3147
intro 3148
dne 3149
intro 3150
gen 3151
gen 3152
gen 3153
mp 1541 2170 3154
intro 3155
* 277 1035
s 3157
= 7 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 5
= 1087 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 89
all 3172
imp 1470 89
all 3174
imp 3175 89
= 1659 869
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 867 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
all 3186
spec 1028 730 1622
spec 3187 438 3188
spec 3176 5 3189
= 184 3158
imp 3191 89
all 3192
imp 3193 89
+ 3163 17
= 1087 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3194 3200
imp 3201 89
* 572 1087
s 3203
= 7 3204
imp 3205 89
all 3206
imp 3207 89
* 1 3204
+ 3209 5
= 1461 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3208 3215
imp 3216 89
= 184 1231
imp 3218 89
all 3219
imp 3220 89
* 1 1231
+ 3222 17
= 730 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3221 3228
imp 3229 89
= 7 1231
imp 3231 89
all 3232
imp 3233 89
+ 3222 5
= 730 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
* 572 730
s 3243
= 184 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 17
= 1035 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
= 7 3244
imp 3258 89
all 3259
imp 3260 89
+ 3249 5
= 1035 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3261 3267
imp 3268 89
imp 3269 119
imp 3257 3270
* 574 1035
s 3272
= 184 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 17
= 1087 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
= 7 3273
imp 3287 89
all 3288
imp 3289 89
+ 3278 5
= 1087 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 3298 119
imp 3286 3299
all 3300
* 277 1087
s 3302
= 184 3303
imp 3304 89
all 3305
imp 3306 89
* 1 3303
+ 3308 17
= 1461 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3307 3314
imp 3315 89
= 7 3303
imp 3317 89
all 3318
imp 3319 89
+ 3308 5
= 1461 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3320 3326
imp 3327 89
imp 3328 119
imp 3316 3329
all 3330
all 3331
= 1659 898
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 896 3337
imp 3338 89
= 1659 910
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 909 3344
imp 3345 89
imp 3346 119
imp 3339 3347
all 3348
all 3349
all 3350
spec 923 438 1622
spec 3351 142 3352
spec 3332 17 3353
spec 3301 1 3354
spec 3271 5 3355
= 594 142
imp 3357 89
all 3358
imp 3359 89
= 573 438
imp 3361 89
all 3362
imp 3363 89
imp 3217 3269
imp 3364 3365
imp 1422 2669
all 3367
spec 3368 17 1622
spec 3366 1 3369
mp 3360 3370 1622
mp 3171 3371 1622
mp 3242 3356 3372
mp 3230 3373 1622
subst 3217 1 5 3374 1622
mp 3202 1622 3375
intro 3376
gen 3377
mp 3173 3190 3378
intro 3379
dne 3380
intro 3381
intro 3382
intro 3383
gen 3384
gen 3385
gen 3386
gen 3387
gen 3388
gen 3389
gen 3390
mp 1495 3156 3391
intro 3392
imp 1223 254
imp 269 3394
all 3395
+ 438 17
+ 3397 1
= 3398 5
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
imp 3405 89
imp 269 3406
imp 3407 89
imp 3408 89
all 3409
+ 730 127
+ 3411 1
= 3412 5
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 1192 3417
imp 3418 89
imp 3419 89
imp 269 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
spec 1202 128 1622
spec 3425 5 3426
imp 1470 876
imp 1086 3428
all 3429
all 3430
imp 3431 89
imp 1601 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 1437 1390
imp 1422 3441
all 3442
all 3443
imp 3444 89
all 3445
+ 438 1
= 3447 5
imp 3448 89
all 3449
imp 3450 89
= 8 438
imp 3452 89
all 3453
imp 3454 89
imp 3455 254
imp 269 3456
all 3457
+ 730 1
= 3459 5
imp 3460 89
all 3461
imp 3462 89
imp 1470 1390
imp 1086 3464
all 3465
all 3466
imp 3467 89
all 3468
imp 3469 89
imp 3463 3470
imp 3458 3471
imp 269 3472
+ 1035 1
= 3474 5
imp 3475 89
all 3476
imp 3477 89
imp 2668 1390
imp 1327 3479
all 3480
all 3481
imp 3482 89
all 3483
imp 3484 89
imp 3478 3485
imp 1192 3486
imp 269 3487
all 3488
+ 1087 1
= 3490 5
imp 3491 89
all 3492
imp 3493 89
= 1725 1335
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 1333 3499
imp 3500 89
imp 3501 1390
imp 1327 3502
all 3503
all 3504
imp 3505 89
all 3506
imp 3507 89
imp 3494 3508
imp 1192 3509
imp 269 3510
all 3511
all 3512
spec 1403 142 1622
spec 3513 127 3514
spec 3489 17 3515
spec 3473 1 3516
mp 269 3517 1622
mp 3396 3518 1622
= 3447 3397
imp 3520 89
all 3521
imp 3522 89
= 3459 3411
imp 3524 89
all 3525
imp 3526 89
imp 3416 3463
imp 3527 3528
= 3474 17
imp 3530 89
all 3531
imp 3532 89
imp 123 3478
imp 3533 3534
all 3535
+ 142 5
spec 140 142 1622
spec 3536 3537 3538
spec 3529 1 3539
= 3537 3537
spec 3521 5 1622
refl 3537
law 3543
mp 3541 3542 3544
intro 3545
mp 3523 3540 3546
mp 3402 3547 1622
mp 3451 3519 3548
+ 574 1
= 3550 1632
imp 3551 89
all 3552
imp 3553 89
+ 1637 438
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 2668 876
imp 1627 3563
all 3564
all 3565
imp 3566 89
imp 3562 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
* 574 127
s 3576
= 573 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 142
= 5 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
= 142 2242
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 2240 3595
imp 3596 89
= 127 2242
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 2240 3602
imp 3603 89
imp 3597 3604
imp 1086 3605
all 3606
all 3607
imp 3608 89
imp 3590 3609
imp 3610 89
imp 3611 89
all 3612
imp 3455 373
imp 269 3614
all 3615
= 8 730
imp 3617 89
all 3618
imp 3619 89
imp 3620 377
imp 269 3621
all 3622
* 1030 142
s 3624
= 184 3625
imp 3626 89
all 3627
imp 3628 89
* 1 3625
+ 3630 17
= 5 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3629 3636
imp 3637 89
= 438 1335
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 1333 3643
imp 3644 89
imp 3645 1349
imp 1627 3646
all 3647
all 3648
imp 3649 89
imp 3638 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 1189 3655
imp 3623 3656
imp 320 3657
imp 1189 512
imp 269 3659
all 3660
= 5 3223
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3221 3666
imp 3667 89
= 730 1430
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 1428 3673
imp 3674 89
= 127 1430
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 1428 3680
imp 3681 89
imp 3675 3682
imp 1327 3683
all 3684
all 3685
imp 3686 89
imp 3668 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 1223 3692
imp 3661 3693
imp 658 3694
all 3695
spec 1365 1 1622
spec 1364 5 3697
spec 3696 127 3698
spec 3658 17 3699
mp 345 3700 1622
mp 3616 3701 1622
= 3412 17
imp 3703 89
all 3704
imp 3705 89
= 128 3411
imp 3707 89
all 3708
imp 3709 89
+ 1035 142
= 143 3711
imp 3712 89
all 3713
imp 3714 89
+ 3711 1
= 3716 5
imp 3717 89
all 3718
imp 3719 89
imp 3720 1375
imp 3715 3721
= 3447 17
imp 3723 89
all 3724
imp 3725 89
imp 123 3451
imp 3726 3727
all 3728
spec 140 17 1622
spec 3729 3397 3730
spec 3722 5 3731
+ 17 438
= 3733 3397
spec 3708 438 1622
+ 1 127
= 128 3736
spec 15 17 1622
spec 3737 438 3738
mp 3734 3735 3739
intro 3740
mp 3710 3732 3741
mp 3706 3742 1622
mp 132 3702 3743
+ 1030 1
* 1843 5
s 3746
= 3745 3747
imp 3748 89
all 3749
imp 3750 89
* 1 3747
+ 3752 730
= 17 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3751 3758
imp 3759 89
= 184 1461
imp 3761 89
all 3762
imp 3763 89
imp 2691 876
imp 3764 3765
all 3766
all 3767
imp 3768 89
imp 3760 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
spec 3775 1 1622
imp 1470 3604
imp 1086 3779
all 3780
all 3781
imp 3782 89
imp 3590 3783
imp 3784 89
spec 3570 17 1622
mp 3590 1622 1622
= 594 1087
imp 3788 89
all 3789
imp 3790 89
= 438 2585
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 2583 3796
imp 3797 89
= 142 2585
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 2583 3803
imp 3804 89
imp 3798 3805
imp 3791 3806
= 438 1430
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 1428 3812
imp 3813 89
imp 3675 3814
imp 3764 3815
all 3816
spec 3817 5 1622
spec 3807 1 3818
mp 1086 3819 1622
* 277 1461
s 3821
= 7 3822
imp 3823 89
all 3824
imp 3825 89
* 1 3822
+ 3827 5
= 1659 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3826 3833
imp 3834 89
imp 3835 3798
imp 3791 3836
imp 2691 3675
imp 3764 3838
all 3839
spec 3840 5 1622
spec 3837 1 3841
mp 1086 3842 1622
mp 1470 3843 1622
mp 3597 3820 3844
intro 3845
intro 3846
gen 3847
gen 3848
mp 3782 3787 3849
intro 3850
mp 3785 3786 3851
intro 3852
mp 3572 3778 3853
intro 3854
intro 3855
mp 3608 1622 1622
intro 3857
intro 3858
mp 3610 1622 3859
intro 3860
dne 3861
mp 3608 3856 3862
intro 3863
intro 3787
intro 3865
mp 3610 1622 3866
intro 3867
dne 3868
mp 3590 3864 3869
intro 3870
mp 3611 3871 1622
mp 3777 1622 3872
intro 3873
gen 3874
mp 3613 3744 3875
intro 3876
dne 3877
mp 3575 1622 3878
intro 3879
gen 3880
mp 3446 3549 3881
intro 3882
dne 3883
intro 3884
mp 3402 1622 1622
intro 3886
intro 3887
mp 3404 1622 3888
intro 3889
dne 3890
mp 3402 3885 3891
intro 3892
mp 3396 1622 1622
intro 3894
intro 3895
mp 3404 1622 3896
intro 3897
dne 3898
mp 3396 3893 3899
intro 3900
mp 3405 1622 1622
intro 3902
intro 3903
mp 3407 1622 3904
intro 3905
dne 3906
mp 3405 3901 3907
intro 3908
mp 269 1622 1622
intro 3910
intro 3911
mp 3407 1622 3912
intro 3913
dne 3914
mp 269 3909 3915
intro 3916
mp 3408 3917 1622
mp 3440 1622 3918
intro 3919
gen 3920
mp 3410 3427 3921
intro 3922
dne 3923
gen 3924
gen 3925
gen 3926
gen 3927
mp 1454 3393 3928
intro 3929
imp 1437 3604
imp 662 3931
all 3932
all 3933
imp 3934 89
all 3935
imp 3936 89
imp 1189 3937
all 3938
= 25 17
imp 3940 89
all 3941
imp 3942 89
spec 3938 5 1622
spec 107 5 1622
mp 3943 3944 3945
intro 3946
= 184 572
imp 3948 89
all 3949
imp 3950 89
imp 3951 3931
all 3952
all 3953
imp 3954 89
all 3955
imp 3956 89
imp 299 3957
imp 3938 3958
all 3959
= 2 17
imp 3961 89
all 3962
imp 3963 89
imp 945 1391
all 3965
all 3966
imp 3967 89
all 3968
imp 3969 89
imp 3964 3970
ind 3938
= 0 869
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 867 3977
imp 3978 89
imp 2249 3979
imp 945 3980
all 3981
all 3982
spec 3968 0 1622
= 184 17
imp 3985 89
all 3986
imp 3987 89
spec 196 5 1622
= 594 0
imp 3990 89
all 3991
imp 3992 89
imp 112 2564
imp 3993 3994
= 573 17
imp 3996 89
all 3997
imp 3998 89
= 573 5
imp 4000 89
all 4001
imp 4002 89
imp 123 4003
imp 3999 4004
all 4005
spec 140 6 1622
spec 4006 0 4007
spec 3995 5 4008
mp 945 4009 1622
spec 112 5 1622
mp 3964 4010 4011
mp 3988 3989 4012
intro 4013
dne 4014
intro 4015
intro 4016
gen 4017
gen 4018
mp 3983 3984 4019
intro 4020
intro 4021
mp 3971 3972 4022
mp 1189 1622 1622
= 184 574
imp 4025 89
all 4026
imp 4027 89
imp 1470 1349
imp 4028 4029
all 4030
all 4031
imp 4032 89
all 4033
imp 4034 89
imp 2592 89
all 4036
imp 1437 89
all 4038
imp 4039 89
= 1461 869
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 867 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
all 4050
spec 1028 438 1622
spec 4051 142 4052
spec 4040 5 4053
imp 2668 3682
imp 1034 4055
all 4056
all 4057
imp 4058 89
all 4059
imp 4060 89
* 572 438
s 4062
= 184 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 17
= 5 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
imp 3814 3682
imp 1422 4077
all 4078
all 4079
imp 4080 89
imp 4076 4081
imp 4082 89
imp 4083 89
all 4084
= 265 438
imp 4086 89
all 4087
imp 4088 89
imp 3455 734
imp 269 4090
all 4091
* 574 730
s 4093
= 184 4094
imp 4095 89
all 4096
imp 4097 89
* 1 4094
+ 4099 17
= 5 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4098 4105
imp 4106 89
= 730 1463
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 1460 4112
imp 4113 89
= 127 1463
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 1460 4119
imp 4120 89
imp 4114 4121
imp 1086 4122
all 4123
all 4124
imp 4125 89
imp 4107 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 3455 4131
imp 4092 4132
imp 4089 4133
= 265 730
imp 4135 89
all 4136
imp 4137 89
imp 1189 1759
imp 269 4139
all 4140
= 5 3195
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 3194 4146
imp 4147 89
= 1035 2661
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 2659 4153
imp 4154 89
= 127 2661
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 2659 4160
imp 4161 89
imp 4155 4162
imp 1327 4163
all 4164
all 4165
imp 4166 89
imp 4148 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 3620 4172
imp 4141 4173
imp 4138 4174
all 4175
= 1087 1335
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 1333 4181
imp 4182 89
imp 4183 1349
imp 1327 4184
all 4185
all 4186
imp 4187 89
imp 1323 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 1189 4193
imp 1316 4194
imp 320 4195
all 4196
all 4197
spec 1365 5 1622
spec 4198 127 4199
spec 4176 17 4200
spec 4134 1 4201
mp 658 4202 1622
= 8 1035
imp 4204 89
all 4205
imp 4206 89
imp 4207 734
imp 269 4208
spec 4209 1 1622
mp 269 4210 1622
= 143 730
imp 4212 89
all 4213
imp 4214 89
= 25 438
imp 4216 89
all 4217
imp 4218 89
imp 3451 123
imp 4219 4220
spec 140 1 1622
spec 139 127 4222
spec 4221 438 4223
mp 1223 4224 1622
mp 4215 4225 1622
mp 3620 4211 4226
intro 4227
intro 4228
gen 4229
mp 1226 4203 4230
= 3474 142
imp 4232 89
all 4233
imp 4234 89
imp 3494 123
imp 2810 4236
spec 139 730 4222
spec 4237 127 4238
* 572 1035
s 4240
= 7 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 5
= 1087 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
= 8 1087
imp 4255 89
all 4256
imp 4257 89
imp 4254 4258
= 8 1461
imp 4260 89
all 4261
imp 4262 89
imp 1470 4263
all 4264
= 8 1659
imp 4266 89
all 4267
imp 4268 89
imp 3183 4269
all 4270
all 4271
spec 1370 730 1622
spec 4272 438 4273
spec 4265 17 4274
spec 4259 1 4275
mp 2592 4276 1622
mp 4207 4239 4277
mp 4235 4278 1622
mp 1223 4231 4279
imp 2691 4121
imp 1847 4281
all 4282
all 4283
imp 4284 89
all 4285
imp 4286 89
spec 4285 1 1622
= 5 438
imp 4289 89
= 594 1035
imp 4291 89
all 4292
imp 4293 89
= 730 3321
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 3320 4299
imp 4300 89
= 142 3321
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 3320 4306
imp 4307 89
imp 4301 4308
imp 4294 4309
= 438 2661
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 2659 4315
imp 4316 89
imp 4155 4317
imp 1627 4318
all 4319
spec 4320 5 1622
spec 4310 1 4321
mp 1422 4322 1622
* 277 1659
s 4324
= 7 4325
imp 4326 89
all 4327
imp 4328 89
* 1 4325
+ 4330 5
= 1725 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4329 4336
imp 4337 89
imp 4338 4301
imp 4294 4339
imp 2715 4155
imp 1627 4341
all 4342
spec 4343 5 1622
spec 4340 1 4344
mp 1422 4345 1622
mp 2668 4346 1622
mp 3814 4323 4347
intro 4348
= 25 730
imp 4350 89
all 4351
imp 4352 89
spec 2812 438 2813
spec 2819 438 2820
mp 1034 4355 1622
mp 4353 4354 4356
mp 4290 4357 1622
mp 1422 4349 4358
mp 3682 1622 4359
intro 4360
* 6 1087
s 4362
= 184 4363
imp 4364 89
all 4365
imp 4366 89
* 1 4363
+ 4368 17
= 142 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4367 4374
imp 4375 89
subst 340 5 438 1622 1933
* 1030 1461
s 4378
= 7 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 5
= 1659 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
* 1843 1087
s 4393
= 7 4394
imp 4395 89
all 4396
imp 4397 89
* 1 4394
+ 4399 5
= 142 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4398 4405
imp 4406 89
= 573 4379
imp 4408 89
all 4409
imp 4410 89
+ 4384 142
= 1659 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4411 4417
imp 4418 89
* 1843 1659
s 4420
= 3550 4421
imp 4422 89
all 4423
imp 4424 89
* 1 4421
+ 4426 438
= 1725 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4425 4432
imp 4433 89
= 7 4421
imp 4435 89
all 4436
imp 4437 89
+ 4426 5
= 1725 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4438 4444
imp 4445 89
= 142 1
imp 4446 4447
imp 4434 4448
* 2198 1725
s 4450
= 184 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 17
= 2648 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
= 7 4451
imp 4465 89
all 4466
imp 4467 89
+ 4456 5
= 2648 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
imp 4476 119
imp 4464 4477
all 4478
* 277 2648
s 4480
= 184 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 17
= 2746 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
= 7 4481
imp 4495 89
all 4496
imp 4497 89
+ 4486 5
= 2746 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4498 4504
imp 4505 89
imp 4506 119
imp 4494 4507
all 4508
all 4509
= 2767 898
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 896 4515
imp 4516 89
= 2767 910
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 909 4522
imp 4523 89
imp 4524 119
imp 4517 4525
all 4526
all 4527
all 4528
spec 923 1461 1622
spec 4529 1087 4530
spec 4510 438 4531
spec 4479 127 4532
spec 4449 1 4533
mp 4419 4534 1622
mp 4392 4535 1622
subst 4407 127 1 4536 1622
intro 4537
* 6 1659
s 4539
= 184 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 17
= 1725 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
= 1 730
refl 438
law 4555
subst 4554 438 5 4377 4556
subst 4553 5 438 4557 1622
mp 4392 4538 4558
subst 4376 438 5 4377 4559
mp 3682 1622 4560
intro 4561
mp 4290 4361 4562
intro 4563
dne 4564
intro 4565
intro 4566
gen 4567
gen 4568
mp 4058 4288 4569
intro 4570
intro 4571
mp 4080 1622 1622
intro 4573
intro 4574
mp 4082 1622 4575
intro 4576
dne 4577
mp 4080 4572 4578
intro 4579
mp 4076 1622 1622
intro 4581
intro 4582
mp 4082 1622 4583
intro 4584
dne 4585
mp 4076 4580 4586
intro 4587
mp 4083 4588 1622
mp 4287 1622 4589
intro 4590
gen 4591
mp 4085 4280 4592
intro 4593
dne 4594
mp 4061 1622 4595
intro 4596
gen 4597
mp 4037 4054 4598
intro 4599
dne 4600
mp 4035 1622 4601
intro 4602
gen 4603
mp 3936 4024 4604
intro 4605
dne 4606
intro 4607
= 25 183
imp 4609 89
all 4610
imp 4611 89
imp 201 123
imp 4612 4613
spec 139 208 4222
spec 4614 17 4615
spec 117 1 1622
mp 117 4616 4617
mp 299 4618 1622
mp 1189 4608 4619
intro 4620
intro 4621
gen 4622
mp 3960 4023 4623
mp 3939 3947 4624
intro 4625
intro 4626
intro 4627
gen 4628
gen 4629
gen 4630
gen 4631
mp 1404 3930 4632
intro 4633
mp 873 1622 1622
intro 4635
intro 4636
mp 875 1622 4637
intro 4638
dne 4639
+ 5 868
= 4641 142
spec 4217 868 1622
* 5 892
+ 17 4644
= 4645 1
= 1 438
refl 142
law 4648
subst 4647 142 869 1622 4649
= 25 42
spec 15 5 1622
spec 4651 868 4652
subst 4646 869 142 4650 4653
mp 4642 4643 4654
intro 4655
mp 4219 1622 4656
intro 4657
gen 4658
mp 872 4640 4659
intro 4660
dne 4661
intro 4662
gen 4663
gen 4664
gen 4665
gen 4666
mp 1371 4634 4667
intro 4668
* 6 438
s 4670
* 4671 1
* 4063 17
s 4673
= 4672 4674
imp 4675 89
all 4676
imp 4677 89
imp 540 4678
all 4679
imp 4680 89
all 4681
imp 219 512
imp 269 4683
all 4684
* 6 730
s 4686
* 4687 1
* 2579 17
s 4689
= 4688 4690
imp 4691 89
all 4692
imp 4693 89
imp 299 4694
all 4695
imp 4696 89
all 4697
imp 4698 89
imp 4685 4699
imp 658 4700
spec 1279 17 1622
spec 4701 5 4702
mp 320 4703 1622
mp 1316 4704 1622
= 594 4063
imp 4706 89
all 4707
imp 4708 89
+ 4068 127
= 5 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4709 4715
imp 4716 89
imp 1437 3682
imp 1422 4718
all 4719
all 4720
imp 4721 89
imp 4717 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
* 892 5
s 4728
* 891 438
+ 4730 17
* 4729 4731
+ 438 4732
= 4733 898
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 896 4738
imp 4739 89
* 4094 127
s 4741
* 4093 1035
+ 4743 142
* 4742 4744
+ 1035 4745
= 4746 1335
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 1333 4751
imp 4752 89
imp 1342 4753
imp 1327 4754
all 4755
all 4756
imp 4757 89
imp 4740 4758
imp 4759 89
s 877
* 862 142
+ 4762 5
* 4761 4763
+ 142 4764
spec 4725 4765 1622
= 25 891
imp 4767 89
all 4768
imp 4769 89
imp 136 2818
spec 190 5 1622
spec 4771 862 4772
= 143 891
imp 4774 89
all 4775
imp 4776 89
= 25 142
imp 4778 89
all 4779
imp 4780 89
= 128 438
imp 4782 89
all 4783
imp 4784 89
imp 3451 136
imp 4785 4786
= 143 17
imp 4788 89
all 4789
imp 4790 89
imp 123 1375
imp 4791 4792
all 4793
spec 140 5 1622
spec 4794 127 4795
spec 4787 862 4796
mp 4781 4797 1622
+ 2457 1
= 4799 891
imp 4800 89
all 4801
imp 4802 89
= 143 2457
imp 4804 89
all 4805
imp 4806 89
* 51 438
= 3447 4808
imp 4809 89
all 4810
imp 4811 89
+ 4808 1
= 4813 5
imp 4814 89
all 4815
imp 4816 89
imp 4817 3451
imp 4812 4818
= 3459 17
imp 4820 89
all 4821
imp 4822 89
imp 123 3463
imp 4823 4824
all 4825
spec 140 127 1622
spec 4826 2434 4827
spec 4819 862 4828
= 127 2434
imp 4447 3451
spec 125 127 1622
spec 4831 2434 4832
= 1 2457
spec 56 127 1622
refl 2434
law 4836
subst 4834 2434 127 4835 4837
mp 4830 4833 4838
mp 4807 4829 4839
= 143 142
imp 4841 89
all 4842
imp 4843 89
= 265 277
imp 4845 89
all 4846
imp 4847 89
= 265 572
imp 4849 89
all 4850
imp 4851 89
= 4813 579
imp 4853 89
all 4854
imp 4855 89
imp 3451 4856
imp 4852 4857
= 265 574
imp 4859 89
all 4860
imp 4861 89
+ 2472 1
= 4863 1107
imp 4864 89
all 4865
imp 4866 89
imp 123 4867
imp 4862 4868
all 4869
= 4863 163
imp 4871 89
all 4872
imp 4873 89
imp 123 4874
imp 320 4875
all 4876
all 4877
spec 172 51 1622
spec 4878 183 4879
spec 4870 127 4880
spec 4858 127 4881
spec 275 17 1622
mp 4848 4882 4883
spec 107 127 1622
mp 4844 4884 4885
mp 4803 4840 4886
mp 4777 4798 4887
mp 4770 4773 4888
mp 896 1622 4889
* 1 4763
+ 4891 142
* 4892 863
+ 4893 5
= 4765 4894
spec 4735 4892 1622
s 1294
* 4897 4731
+ 438 4898
* 1 4731
+ 4900 438
* 4901 892
+ 4902 17
= 4899 4903
* 4063 1
s 4905
* 4062 730
+ 4907 5
* 4906 4908
+ 730 4909
* 1 4908
+ 4911 730
* 4912 4063
+ 4913 5
= 4910 4914
all 4915
* 4094 1
s 4917
* 4093 17
+ 4919 5
* 4918 4920
+ 17 4921
* 1 4920
+ 4923 17
* 4924 4094
+ 4925 5
= 4922 4926
all 4927
all 4928
spec 1292 862 1622
spec 4929 142 4930
spec 4916 5 4931
spec 4904 1 4932
mp 4895 4896 4933
intro 4934
mp 4737 4890 4935
intro 4936
mp 4740 1622 4937
* 1329 1
= 4939 4745
imp 4940 89
all 4941
imp 4942 89
* 3158 1
= 4944 5
imp 4945 89
all 4946
imp 4947 89
+ 1087 5
= 4949 3195
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 3194 4954
imp 4955 89
imp 4948 4956
imp 3202 4957
+ 4907 127
* 4674 4959
= 184 3204
imp 4961 89
all 4962
imp 4963 89
+ 3209 17
= 1461 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4964 4970
imp 4971 89
* 3204 1
= 4973 5
imp 4974 89
all 4975
imp 4976 89
+ 1461 5
= 4978 4965
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4964 4983
imp 4984 89
imp 4977 4985
imp 4972 4986
all 4987
= 184 3822
imp 4989 89
all 4990
imp 4991 89
+ 3827 17
= 1659 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4992 4998
imp 4999 89
* 3822 1
= 5001 5
imp 5002 89
all 5003
imp 5004 89
+ 1659 5
= 5006 4993
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 4992 5011
imp 5012 89
imp 5005 5013
imp 5000 5014
all 5015
all 5016
= 1725 898
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 896 5022
imp 5023 89
+ 1725 5
= 5025 898
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 896 5030
imp 5031 89
imp 1298 5032
imp 5024 5033
all 5034
all 5035
all 5036
spec 1312 730 1622
spec 5037 438 5038
spec 5017 5 5039
spec 4988 1 5040
spec 4958 4960 5041
mp 1342 5042 1622
= 4939 4742
imp 5044 89
all 5045
imp 5046 89
* 1030 1035
s 5048
* 5049 142
s 5050
= 4944 5051
imp 5052 89
all 5053
imp 5054 89
* 5051 5
= 4944 5056
imp 5057 89
all 5058
imp 5059 89
imp 5055 5060
= 4973 17
imp 5062 89
all 5063
imp 5064 89
= 4973 69
imp 5066 89
all 5067
imp 5068 89
imp 5065 5069
all 5070
spec 800 4671 1622
spec 5071 4674 5072
spec 5061 4959 5073
= 7 730
imp 5075 89
all 5076
imp 5077 89
* 6 1035
s 5079
* 5080 1
= 5081 5051
imp 5082 89
all 5083
imp 5084 89
imp 5078 5085
spec 5086 5 1622
mp 1327 5087 1622
mp 5047 5074 5088
mp 4943 5043 5089
intro 5090
intro 5091
gen 5092
gen 5093
mp 4757 4938 5094
intro 5095
mp 4760 4766 5096
intro 5097
mp 4727 1622 5098
intro 5099
gen 5100
mp 4682 4705 5101
intro 5102
dne 5103
intro 5104
intro 5105
intro 5106
gen 5107
gen 5108
gen 5109
gen 5110
mp 1366 4669 5111
intro 5112
mp 896 1622 1622
intro 5114
intro 5115
mp 904 1622 5116
intro 5117
dne 5118
mp 896 1622 5119
mp 902 1622 1622
intro 5121
intro 5122
mp 904 1622 5123
intro 5124
dne 5125
+ 730 17
= 5127 4710
imp 5128 89
all 5129
imp 5130 89
= 4905 17
imp 5132 89
all 5133
+ 1035 127
+ 4099 142
= 5135 5136
imp 5137 89
all 5138
imp 5139 89
* 8 4063
+ 5141 127
= 5127 5142
spec 5138 8 1622
* 18 4094
+ 5145 142
= 3736 5146
* 5 4063
+ 5148 127
= 1 1035
refl 730
law 5151
subst 5150 730 5149 1622 5152
* 17 4094
+ 5154 142
+ 5155 1
= 5156 5146
* 4094 5
= 1 5158
refl 4905
law 5160
subst 5159 4905 17 1622 5161
refl 17
law 5163
subst 315 17 4905 5162 5164
+ 5155 5158
= 5166 1
* 142 438
* 1 5168
* 5 5168
+ 1146 127
+ 5170 5171
+ 5 5172
+ 1916 5173
+ 5169 5174
+ 1 5175
= 1 5146
= 5146 1
+ 5170 1146
+ 5 5179
+ 1916 5180
+ 5169 5181
+ 1 5182
+ 5183 127
* 438 730
* 5 5185
* 17 5185
* 17 730
+ 5187 5188
+ 17 5189
+ 946 5190
+ 5186 5191
+ 5 5192
+ 5193 142
= 5194 1
+ 5182 127
+ 1 5196
+ 5192 142
+ 5 5198
= 5199 8
= 5198 1
+ 5181 127
+ 5169 5202
+ 5191 142
+ 5186 5204
+ 5186 1
= 5205 5206
= 5204 1
+ 5180 127
+ 1916 5209
+ 5190 142
+ 946 5211
+ 946 1
= 5212 5213
= 5211 1
+ 5179 127
+ 5 5216
+ 5189 142
+ 17 5218
= 5219 25
+ 5189 1
+ 5188 1
+ 5187 5222
= 5221 5223
* 730 1035
* 127 5225
+ 5226 5
+ 5227 1
+ 5226 8
= 5228 5229
all 5230
spec 23 5170 1622
spec 5231 1146 5232
spec 5224 127 5233
refl 5217
law 5235
subst 5220 5216 5172 5234 5236
+ 5190 1
+ 17 5221
= 5238 5239
+ 127 8
= 174 5241
all 5242
spec 23 5 1622
spec 5243 5179 5244
spec 5240 127 5245
subst 5215 5217 5173 5237 5246
refl 5210
law 5248
subst 5214 5209 5173 5247 5249
+ 5191 1
+ 946 5238
= 5251 5252
* 17 1035
+ 5254 5
+ 5255 1
+ 5254 8
= 5256 5257
all 5258
spec 23 1916 1622
spec 5259 5180 5260
spec 5253 127 5261
subst 5208 5210 5174 5250 5262
refl 5203
law 5264
subst 5207 5202 5174 5263 5265
+ 5192 1
+ 5186 5251
= 5267 5268
* 17 5225
+ 5270 5
+ 5271 1
+ 5270 8
= 5272 5273
all 5274
spec 23 5169 1622
spec 5275 5181 5276
spec 5269 127 5277
subst 5201 5203 5175 5266 5278
refl 5197
law 5280
subst 5200 5196 5175 5279 5281
+ 5193 1
+ 5 5267
= 5283 5284
spec 23 1 1622
spec 22 5182 5286
spec 5285 127 5287
subst 5195 5197 5176 5282 5288
+ 1 142
= 5146 5290
= 5145 1
+ 5168 438
+ 51 5293
* 13 5294
+ 5 17
+ 5185 730
+ 51 5297
* 5296 5298
= 5299 1
+ 5169 1916
+ 1 5301
+ 5302 5180
+ 5186 946
+ 5 5304
+ 5305 5190
= 5306 1
+ 5301 5180
+ 1 5308
+ 5304 5190
+ 5 5310
= 5311 8
+ 5304 1
+ 5186 5213
= 5313 5314
spec 5275 1916 5276
spec 5315 5180 5316
refl 5309
law 5318
subst 5312 5308 5182 5317 5319
+ 5305 1
+ 5 5313
= 5321 5322
spec 22 5301 5286
spec 5323 5180 5324
subst 5307 5309 5183 5320 5325
* 1 5294
* 5 5294
+ 5327 5328
* 5 5298
* 17 5298
+ 5330 5331
= 5332 1
+ 5302 5328
+ 5305 5331
= 5335 5321
= 5331 1
* 5 51
* 5 5293
+ 5338 5339
* 17 51
* 17 5297
+ 5341 5342
= 5343 1
+ 5 5339
+ 17 5342
= 5346 25
+ 5185 1
* 17 5348
+ 5187 70
= 5349 5350
* 127 8
+ 163 321
= 5352 5353
all 5354
spec 74 5 1622
spec 5355 5168 5356
spec 5351 438 5357
refl 5345
law 5359
subst 5347 5339 5179 5358 5360
+ 1 5342
= 5343 5362
spec 53 5 1622
refl 5340
law 5365
subst 5363 5338 5 5364 5366
subst 5344 5345 5180 5361 5367
* 17 265
+ 5341 70
= 5369 5370
spec 5355 51 5356
spec 5371 5293 5372
subst 5337 5340 5180 5368 5373
refl 5334
law 5375
subst 5336 5328 5180 5374 5376
+ 1 5331
= 5332 5378
= 5330 1
* 1 5293
+ 52 5381
* 5 5297
+ 5338 5383
= 5384 1
+ 1 5381
+ 5 5383
= 5387 8
* 5 5348
+ 5186 59
= 5389 5390
spec 74 1 1622
spec 73 5168 5392
spec 5391 438 5393
refl 5386
law 5395
subst 5388 5381 5301 5394 5396
+ 1 5383
= 5384 5398
spec 53 1 1622
refl 5382
law 5401
subst 5399 52 1 5400 5402
subst 5385 5386 5302 5397 5403
* 5 265
+ 5338 59
= 5405 5406
spec 73 51 5392
spec 5407 5293 5408
subst 5380 5382 5302 5404 5409
refl 5329
law 5411
subst 5379 5327 5302 5410 5412
subst 5333 5334 5303 5377 5413
* 5296 1
+ 59 70
= 5415 5416
spec 80 1 1622
spec 79 5 5418
spec 5417 5294 5419
subst 5300 5329 5303 5414 5420
subst 5300 5303 5183 5326 5421
* 13 4063
* 5296 4094
= 5424 5415
= 4094 1
+ 5293 51
+ 5297 51
= 5428 1
+ 51 438
+ 5168 5430
+ 5185 265
+ 51 5348
= 5432 5433
+ 5225 8
+ 5225 1
+ 5 5436
= 5435 5437
all 5438
spec 34 5168 1622
spec 5439 51 5440
spec 5434 438 5441
+ 438 51
+ 5168 5443
+ 730 51
+ 5185 5445
= 5446 5348
+ 1 730
= 3459 5448
spec 15 438 1622
spec 5449 51 5450
refl 5444
law 5452
subst 5447 5443 5430 5451 5453
+ 5297 1
+ 5185 3459
= 5455 5456
+ 5225 5
+ 5458 1
= 5459 5435
all 5460
spec 23 5168 1622
spec 5461 438 5462
spec 5457 51 5463
subst 5429 5444 5431 5454 5464
subst 5429 5431 5294 5442 5465
s 5293
= 1 5428
+ 5293 0
s 5469
+ 5297 0
s 5471
= 5472 208
add0 5293
law 5474
refl 5470
law 5476
subst 5473 5469 5293 5475 5477
addS 5293 0
law 5479
subst 5429 5470 5467 5478 5480
refl 5427
law 5482
subst 5468 5427 5467 5481 5483
= 4094 208
= 4093 1
+ 51 142
* 5487 438
* 5430 730
= 5489 1
+ 438 5168
spec 5449 5168 5450
+ 4808 5168
* 51 730
+ 5494 5185
+ 1 5185
= 5495 5496
spec 56 438 1622
refl 5493
law 5499
subst 5497 4808 438 5498 5500
* 5430 1
+ 55 441
= 5502 5503
+ 51 5
* 5505 1
+ 55 59
= 5506 5507
all 5508
spec 80 51 1622
spec 5509 142 5510
spec 5504 438 5511
subst 5490 5493 5491 5501 5512
subst 5490 5491 5293 5492 5513
* 1 730
= 4093 5515
= 574 1
+ 142 51
+ 1 438
= 3447 5519
spec 15 142 1622
spec 5520 51 5521
= 1 5443
= 5443 1
+ 142 0
s 5525
+ 438 0
s 5527
= 5528 208
add0 142
law 5530
refl 5526
law 5532
subst 5529 5525 142 5531 5533
addS 142 0
law 5535
subst 5524 5526 572 5534 5536
refl 5518
law 5538
subst 5523 5518 572 5537 5539
subst 5517 5518 5487 5522 5540
refl 4062
law 5542
subst 5516 572 5487 5541 5543
subst 5486 5488 5293 5514 5544
refl 4063
law 5546
subst 5485 4062 5293 5545 5547
subst 5426 5467 5427 5484 5548
subst 5426 5427 5294 5466 5549
refl 5423
law 5551
subst 5425 4063 5294 5550 5552
= 5145 4099
spec 4651 1 4652
refl 5141
law 5556
subst 5554 8 13 5555 5557
subst 5292 5423 5295 5553 5558
subst 5292 5295 5183 5422 5559
refl 5142
law 5561
subst 5291 5141 5183 5560 5562
subst 5178 5184 5176 5289 5563
subst 5177 5142 5176 5564 5562
+ 5173 5302
+ 5188 142
+ 5187 5567
+ 17 5568
+ 5569 5305
= 5570 1
+ 1916 5172
+ 5169 5572
+ 1 5573
+ 5 5574
+ 946 5568
+ 5186 5576
+ 5 5577
+ 17 5578
= 5579 1
+ 5 5573
+ 1 5581
+ 17 5577
+ 5 5583
= 5584 8
= 5583 1
+ 5 5572
+ 5169 5587
+ 17 5576
+ 5186 5589
= 5590 5206
+ 17 5213
+ 946 25
= 5592 5593
+ 5 128
= 5241 5595
all 5596
spec 34 5 1622
spec 5597 1916 5598
spec 5594 5172 5599
refl 5588
law 5601
subst 5591 5587 5174 5600 5602
+ 17 5206
+ 5186 25
= 5604 5605
spec 5597 5169 5598
spec 5606 5572 5607
subst 5586 5588 5175 5603 5608
refl 5582
law 5610
subst 5585 5581 5175 5609 5611
spec 5597 1 5598
spec 32 5573 5613
subst 5580 5582 5176 5612 5614
+ 5172 5302
+ 5 5616
+ 5568 5305
+ 17 5618
= 5619 25
= 5618 1
+ 1916 5171
+ 5169 5622
+ 1 5623
+ 5170 5624
+ 946 5567
+ 5186 5626
+ 5 5627
+ 5187 5628
= 5629 1
+ 5170 5623
+ 1 5631
+ 5187 5627
+ 5 5633
= 5634 8
= 5633 1
+ 5170 5622
+ 5169 5637
+ 5187 5626
+ 5186 5639
= 5640 5206
+ 5187 5213
+ 5187 1
+ 946 5643
= 5642 5644
+ 5226 1
+ 5 5646
= 5229 5647
all 5648
spec 34 5170 1622
spec 5649 1916 5650
spec 5645 5171 5651
refl 5638
law 5653
subst 5641 5637 5572 5652 5654
+ 5187 5206
+ 5186 5643
= 5656 5657
spec 5649 5169 5650
spec 5658 5622 5659
subst 5636 5638 5573 5655 5660
refl 5632
law 5662
subst 5635 5631 5573 5661 5663
+ 5187 8
+ 5 5643
= 5665 5666
spec 5649 1 5650
spec 5667 5623 5668
subst 5630 5632 5574 5664 5669
+ 5171 5302
+ 5170 5671
+ 5567 5305
+ 5187 5673
= 5674 5643
= 5673 1
+ 1916 127
+ 5169 5677
+ 1 5678
+ 1146 5679
+ 946 142
+ 5186 5681
+ 5 5682
+ 5188 5683
= 5684 1
+ 1146 5678
+ 1 5686
+ 5188 5682
+ 5 5688
= 5689 8
= 5688 1
+ 1146 5677
+ 5169 5692
+ 5188 5681
+ 5186 5694
= 5695 5206
+ 5188 5213
+ 946 5222
= 5697 5698
+ 2124 8
+ 2124 1
+ 5 5701
= 5700 5702
all 5703
spec 34 1146 1622
spec 5704 1916 5705
spec 5699 127 5706
refl 5693
law 5708
subst 5696 5692 5622 5707 5709
+ 5188 5206
+ 5186 5222
= 5711 5712
spec 5704 5169 5705
spec 5713 5677 5714
subst 5691 5693 5623 5710 5715
refl 5687
law 5717
subst 5690 5686 5623 5716 5718
+ 5188 8
+ 5 5222
= 5720 5721
spec 5704 1 5705
spec 5722 5678 5723
subst 5685 5687 5624 5719 5724
+ 127 5302
+ 1146 5726
+ 142 5305
+ 5188 5728
= 5729 5222
= 5728 1
+ 127 5301
+ 1 5732
+ 142 5304
+ 5 5734
= 5735 8
= 5734 1
+ 127 1916
+ 5169 5738
+ 142 946
+ 5186 5740
= 5741 5206
= 143 5290
spec 15 127 1622
spec 5743 1916 5744
refl 5739
law 5746
subst 5742 5738 5677 5745 5747
+ 142 5206
+ 5186 143
= 5749 5750
+ 438 8
+ 5 3447
= 5752 5753
all 5754
spec 34 127 1622
spec 5755 5169 5756
spec 5751 1916 5757
subst 5737 5739 5678 5748 5758
refl 5733
law 5760
subst 5736 5732 5678 5759 5761
+ 142 8
+ 5 143
= 5763 5764
spec 5755 1 5756
spec 5765 5301 5766
subst 5731 5733 5679 5762 5767
refl 5727
law 5769
subst 5730 5726 5679 5768 5770
+ 5567 1
+ 5188 143
= 5772 5773
+ 2124 5
+ 5775 1
= 5776 5700
all 5777
spec 23 1146 1622
spec 5778 127 5779
spec 5774 5302 5780
subst 5676 5727 5680 5771 5781
subst 5676 5680 5624 5725 5782
refl 5672
law 5784
subst 5675 5671 5624 5783 5785
+ 5568 1
+ 5187 5772
= 5787 5788
spec 5231 5171 5232
spec 5789 5302 5790
subst 5621 5672 5625 5786 5791
subst 5621 5625 5574 5670 5792
refl 5617
law 5794
subst 5620 5616 5574 5793 5795
+ 5569 1
+ 17 5787
= 5797 5798
spec 5243 5172 5244
spec 5799 5302 5800
subst 5571 5617 5575 5796 5801
subst 5571 5575 5176 5615 5802
+ 5173 4905
+ 5569 5158
= 5805 5797
= 5158 1
* 5294 1
* 5298 5
= 5809 1
* 5293 1
+ 55 5811
* 5297 5
+ 927 5813
= 5814 1
+ 1 5811
+ 5 5813
= 5817 8
= 5813 1
* 5168 1
+ 5820 441
* 5185 5
* 730 5
+ 5822 5823
= 5824 1
+ 5169 441
+ 5186 5823
= 5827 5206
* 730 1
= 5829 5515
spec 66 438 1622
spec 5830 1 5831
refl 5826
law 5833
subst 5828 441 1916 5832 5834
+ 1 5823
= 5824 5836
= 5822 1
* 142 1916
* 438 946
= 5840 1
* 1879 438
* 1146 1
* 5 441
= 5843 5844
spec 86 1 1622
spec 85 142 5846
spec 5845 438 5847
* 474 438
* 439 730
= 5850 5515
= 441 1916
spec 66 142 1622
spec 5852 1 5853
refl 5849
law 5855
subst 5851 474 1879 5854 5856
= 1 5850
* 439 1
* 438 59
= 5859 5860
* 5823 1
* 730 59
= 5862 5863
all 5864
spec 86 142 1622
spec 5865 1 5866
spec 5861 438 5867
subst 5858 5849 5839 5868 5856
subst 5841 5849 5842 5857 5869
subst 5841 5842 5169 5848 5870
* 142 441
* 438 5823
= 5873 441
refl 5872
law 5875
subst 5874 441 1916 5832 5876
* 5185 1
* 438 5829
= 5878 5879
spec 5865 438 5866
spec 5880 1 5881
subst 5838 5872 5839 5877 5882
subst 5838 5839 5169 5871 5883
refl 5821
law 5885
subst 5837 5820 5169 5884 5886
subst 5825 5826 5301 5835 5887
* 5297 1
+ 5878 5829
= 5889 5890
* 5458 1
* 5225 1
+ 5893 59
= 5892 5894
all 5895
spec 80 5168 1622
spec 5896 438 5897
spec 5891 1 5898
subst 5819 5821 5301 5888 5899
refl 5816
law 5901
subst 5818 5811 5301 5900 5902
+ 1 5813
= 5814 5904
spec 56 1 1622
refl 5812
law 5907
subst 5905 55 1 5906 5908
subst 5815 5816 5302 5903 5909
* 5298 1
+ 55 5889
= 5911 5912
spec 5509 5293 5510
spec 5913 1 5914
subst 5810 5812 5302 5910 5915
= 5158 64
subst 5917 4063 5294 5550 5161
subst 5807 5808 5302 5916 5918
refl 5804
law 5920
subst 5806 4905 5302 5919 5921
+ 1 5158
= 5166 5923
= 5155 1
= 5155 5290
= 5154 1
= 5154 70
refl 5148
law 5929
subst 5928 4063 5294 5550 5930
subst 5927 5328 5180 5374 5931
refl 5149
law 5933
subst 5926 5148 5180 5932 5934
subst 5925 5209 5173 5247 5935
+ 5149 4905
refl 5937
law 5938
subst 5924 5149 5173 5936 5939
subst 5167 5804 5566 5922 5940
subst 5167 5566 5176 5803 5941
subst 5167 5176 5142 5565 5942
subst 5157 4905 17 5165 5943
subst 5147 5149 730 5153 5944
mp 5143 5144 5945
intro 5946
mp 5140 1622 5947
intro 5948
gen 5949
mp 5134 1622 5950
intro 5951
dne 5952
mp 5131 1622 5953
intro 5954
gen 5955
mp 901 5126 5956
intro 5957
dne 5958
mp 1303 5120 5959
intro 5960
intro 5961
intro 5962
gen 5963
gen 5964
gen 5965
gen 5966
gen 5967
mp 1313 5113 5968
intro 5969
* 1405 600
+ 127 5971
= 5972 1
* 5 127
* 1 5974
* 1 754
* 127 127
* 17 5977
* 1 5978
+ 17 754
+ 5 5980
+ 5979 5981
+ 5976 5982
+ 5975 5983
+ 64 5984
* 5 600
+ 5986 127
* 5987 572
+ 5988 17
= 1 5989
= 5989 1
+ 5979 5980
+ 5976 5992
+ 5975 5993
+ 64 5994
+ 5995 5
* 5 17
* 5 749
* 127 142
* 5 5999
* 142 142
* 127 6001
* 5 6002
+ 127 5999
+ 6003 6004
+ 6000 6005
+ 5998 6006
+ 5997 6007
+ 6008 17
= 6009 1
+ 5994 5
+ 64 6011
+ 6007 17
+ 5997 6013
+ 5997 1
= 6014 6015
= 6013 1
+ 5993 5
+ 5975 6018
+ 6006 17
+ 5998 6020
+ 5998 1
= 6021 6022
= 6020 1
+ 5992 5
+ 5976 6025
+ 6005 17
+ 6000 6027
+ 6000 1
= 6028 6029
= 6027 1
+ 5980 5
+ 5979 6032
+ 6004 17
+ 6003 6034
+ 6003 1
= 6035 6036
= 6034 1
+ 5 754
+ 17 6039
+ 127 25
+ 17 128
= 6041 6042
all 5765
spec 34 17 1622
spec 6044 5 6045
spec 6043 754 6046
+ 754 5
+ 17 6048
+ 5999 17
+ 127 6050
= 6051 128
+ 5999 1
+ 1 5999
= 6053 6054
spec 15 754 1622
spec 6055 5 6056
refl 6049
law 6058
subst 6052 6048 6039 6057 6059
+ 6004 1
+ 127 6053
= 6061 6062
+ 3537 1
= 6064 5763
all 6065
spec 23 17 1622
spec 6066 754 6067
spec 6063 5 6068
subst 6038 6049 6040 6060 6069
subst 6038 6040 5981 6047 6070
refl 6033
law 6072
subst 6037 6032 5981 6071 6073
+ 6005 1
+ 6003 6061
= 6075 6076
* 438 438
* 142 6078
* 17 6079
+ 6080 5
+ 6081 1
+ 6080 8
= 6082 6083
all 6084
spec 23 5979 1622
spec 6085 5980 6086
spec 6077 5 6087
subst 6031 6033 5982 6074 6088
refl 6026
law 6090
subst 6030 6025 5982 6089 6091
+ 6006 1
+ 6000 6075
= 6093 6094
* 17 5168
+ 6096 5
+ 6097 1
+ 6096 8
= 6098 6099
all 6100
spec 23 5976 1622
spec 6101 5992 6102
spec 6095 5 6103
subst 6024 6026 5983 6092 6104
refl 6019
law 6106
subst 6023 6018 5983 6105 6107
+ 6007 1
+ 5998 6093
= 6109 6110
* 17 1511
+ 6112 5
+ 6113 1
+ 6112 8
= 6114 6115
all 6116
spec 23 5975 1622
spec 6117 5993 6118
spec 6111 5 6119
subst 6017 6019 5984 6108 6120
refl 6012
law 6122
subst 6016 6011 5984 6121 6123
+ 6008 1
+ 5997 6109
= 6125 6126
+ 6048 1
+ 754 8
= 6128 6129
all 6130
spec 23 64 1622
spec 6131 5994 6132
spec 6127 5 6133
subst 6010 6012 5985 6124 6134
= 5989 42
= 5988 1
+ 5976 17
+ 64 6138
+ 51 127
* 6139 6140
+ 6000 127
+ 5997 6142
* 6143 5487
= 6144 1
+ 64 5975
+ 6146 5993
+ 5997 5998
+ 6148 1
+ 5997 6022
= 6149 6150
spec 6131 5975 6132
spec 6151 5993 6152
* 64 6140
* 6138 6140
+ 6154 6155
* 5997 5487
* 6142 5487
+ 6157 6158
= 6159 1
+ 6146 6155
+ 6148 6158
= 6162 6149
= 6158 1
+ 5976 5979
+ 6165 5980
+ 6000 6003
+ 6167 1
+ 6000 6036
= 6168 6169
spec 6101 5979 6102
spec 6170 5980 6171
* 5976 6140
* 17 6140
+ 6173 6174
* 6000 5487
* 127 5487
+ 6176 6177
= 6178 1
+ 6165 6174
+ 6167 6177
= 6181 6168
= 6177 1
+ 5341 754
* 127 51
+ 6185 5999
= 6186 6054
spec 53 17 1622
refl 6184
law 6189
subst 6187 5341 17 6188 6190
* 127 265
+ 6185 321
= 6192 6193
* 142 8
+ 472 474
= 6195 6196
all 6197
spec 74 17 1622
spec 6198 51 6199
spec 6194 127 6200
subst 6183 6184 5980 6191 6201
refl 6180
law 6203
subst 6182 6174 5980 6202 6204
+ 1 6177
= 6178 6206
= 6176 1
* 5976 51
* 5976 127
+ 6209 6210
* 6000 51
* 6000 142
+ 6212 6213
= 6214 1
+ 5976 6210
+ 6000 6213
= 6217 6029
= 6213 1
* 754 127
* 1 6220
* 5999 142
* 5 6222
= 6223 59
* 5999 1
* 127 474
= 6225 6226
* 472 1
* 142 59
= 6228 6229
all 6230
spec 86 17 1622
spec 6231 127 6232
spec 6227 127 6233
refl 6221
law 6235
subst 6224 6220 5978 6234 6236
* 6000 1
* 5 6225
= 6238 6239
spec 85 754 5846
spec 6240 127 6241
subst 6219 6221 5979 6237 6242
refl 6216
law 6244
subst 6218 6210 5979 6243 6245
+ 1 6213
= 6214 6247
spec 53 5976 1622
refl 6211
law 6250
subst 6248 6209 5976 6249 6251
subst 6215 6216 6165 6246 6252
* 6000 265
+ 6212 6238
= 6254 6255
* 6096 8
* 6096 5
* 6096 1
+ 6258 6259
= 6257 6260
all 6261
spec 74 5976 1622
spec 6262 51 6263
spec 6256 127 6264
subst 6208 6211 6165 6253 6265
refl 6175
law 6267
subst 6207 6173 6165 6266 6268
subst 6179 6180 6166 6205 6269
* 6142 1
+ 6238 321
= 6271 6272
* 6097 1
+ 6259 59
= 6274 6275
all 6276
spec 80 5976 1622
spec 6277 17 6278
spec 6273 6140 6279
subst 6164 6175 6166 6270 6280
subst 6164 6166 5993 6172 6281
refl 6161
law 6283
subst 6163 6155 5993 6282 6284
+ 1 6158
= 6159 6286
= 6157 1
* 64 51
* 64 127
+ 6289 6290
* 5997 51
* 5997 142
+ 6292 6293
= 6294 1
+ 64 6290
+ 5997 6293
= 6297 6015
* 5997 1
* 5 70
= 6299 6300
spec 85 5 5846
spec 6301 127 6302
refl 6296
law 6304
subst 6298 6290 5975 6303 6305
+ 1 6293
= 6294 6307
spec 53 64 1622
refl 6291
law 6310
subst 6308 6289 64 6309 6311
subst 6295 6296 6146 6306 6312
* 5997 265
+ 6292 6299
= 6314 6315
* 754 8
* 754 5
* 754 1
+ 6318 6319
= 6317 6320
all 6321
spec 74 64 1622
spec 6322 51 6323
spec 6316 127 6324
subst 6288 6291 6146 6313 6325
refl 6156
law 6327
subst 6287 6154 6146 6326 6328
subst 6160 6161 6147 6285 6329
* 6143 1
+ 6299 6271
= 6331 6332
* 6048 1
+ 6319 59
= 6334 6335
all 6336
spec 80 64 1622
spec 6337 6138 6338
spec 6333 6140 6339
subst 6145 6156 6147 6330 6340
subst 6145 6147 5995 6153 6341
* 6139 277
* 6143 572
= 6344 6331
= 572 1
+ 127 51
spec 5743 51 5744
= 1 5518
= 5518 1
+ 127 0
s 6351
= 5526 208
add0 127
law 6354
refl 6352
law 6356
subst 6353 6351 127 6355 6357
addS 127 0
law 6359
subst 6350 6352 277 6358 6360
refl 6347
law 6362
subst 6349 6347 277 6361 6363
subst 6346 6347 6140 6348 6364
refl 6343
law 6366
subst 6345 277 6140 6365 6367
* 1 572
= 5988 6369
= 5987 1
+ 64 5976
+ 6372 17
+ 5997 6000
+ 6374 1
+ 5997 6029
= 6375 6376
spec 6131 5976 6132
spec 6377 17 6378
= 5987 3736
= 5986 1
* 1 6039
* 5 25
+ 5997 59
= 6383 6384
spec 73 5 5392
spec 6385 754 6386
= 5986 59
= 600 1
= 600 42
= 474 1879
spec 66 127 1622
spec 6391 17 6392
refl 1282
law 6394
subst 6390 541 754 6393 6395
subst 6389 6048 6039 6057 6396
refl 1285
law 6398
subst 6388 1282 6039 6397 6399
subst 6381 6382 6372 6387 6400
refl 1286
law 6402
subst 6380 1285 6372 6401 6403
subst 6371 6373 6139 6379 6404
refl 1287
law 6406
subst 6370 1286 6139 6405 6407
subst 6137 6343 6141 6368 6408
subst 6137 6141 5995 6342 6409
refl 1288
law 6411
subst 6136 1287 5995 6410 6412
subst 5991 5996 5985 6135 6413
subst 5990 1288 5985 6414 6412
+ 5979 6039
+ 5976 6416
+ 5975 6417
+ 64 6418
+ 17 6419
+ 17 5999
+ 6003 6421
+ 6000 6422
+ 5998 6423
+ 5997 6424
+ 127 6425
= 6426 1
+ 17 6418
+ 64 6428
+ 127 6424
+ 5997 6430
= 6431 6015
= 6430 1
+ 17 6417
+ 5975 6434
+ 127 6423
+ 5998 6436
= 6437 6022
= 6436 1
+ 17 6416
+ 5976 6440
+ 127 6422
+ 6000 6442
= 6443 6029
= 6442 1
+ 5979 6040
+ 127 6421
+ 6003 6447
= 6448 6036
refl 6446
law 6450
subst 6449 6040 5981 6047 6451
+ 127 6036
+ 6003 128
= 6453 6454
spec 6044 5979 6045
spec 6455 6039 6456
subst 6445 6446 5982 6452 6457
refl 6441
law 6459
subst 6444 6440 5982 6458 6460
+ 127 6029
+ 6000 128
= 6462 6463
spec 6044 5976 6045
spec 6464 6416 6465
subst 6439 6441 5983 6461 6466
refl 6435
law 6468
subst 6438 6434 5983 6467 6469
+ 127 6022
+ 5998 128
= 6471 6472
spec 6044 5975 6045
spec 6473 6417 6474
subst 6433 6435 5984 6470 6475
refl 6429
law 6477
subst 6432 6428 5984 6476 6478
+ 127 6015
+ 5997 128
= 6480 6481
spec 6044 64 6045
spec 6482 6418 6483
subst 6427 6429 5985 6479 6484
= 5972 128
= 5971 1
+ 1 1134
+ 51 6488
* 6489 6039
* 5 142
+ 5 6491
+ 51 6492
* 6493 6421
= 6494 1
+ 5975 6165
+ 64 6496
+ 6039 6497
+ 5998 6167
+ 5997 6499
+ 6421 6500
= 6501 1
+ 5979 754
+ 5976 6503
+ 5975 6504
+ 64 6505
+ 5 6506
+ 6003 5999
+ 6000 6508
+ 5998 6509
+ 5997 6510
+ 17 6511
= 6512 1
+ 5 6505
+ 64 6514
+ 17 6510
+ 5997 6516
= 6517 6015
= 6516 1
+ 5 6504
+ 5975 6520
+ 17 6509
+ 5998 6522
= 6523 6022
= 6522 1
+ 5 6503
+ 5976 6526
+ 17 6508
+ 6000 6528
= 6529 6029
+ 17 6036
+ 6003 25
= 6531 6532
spec 5597 5979 5598
spec 6533 754 6534
refl 6527
law 6536
subst 6530 6526 6416 6535 6537
+ 17 6029
+ 6000 25
= 6539 6540
spec 5597 5976 5598
spec 6541 6503 6542
subst 6525 6527 6417 6538 6543
refl 6521
law 6545
subst 6524 6520 6417 6544 6546
+ 17 6022
+ 5998 25
= 6548 6549
spec 5597 5975 5598
spec 6550 6504 6551
subst 6519 6521 6418 6547 6552
refl 6515
law 6554
subst 6518 6514 6418 6553 6555
+ 17 6015
+ 5997 25
= 6557 6558
spec 5597 64 5598
spec 6559 6505 6560
subst 6513 6515 6419 6556 6561
+ 754 6497
+ 5 6563
+ 5999 6500
+ 17 6565
= 6566 25
= 6565 1
+ 754 6496
+ 64 6569
+ 5999 6499
+ 5997 6571
= 6572 6015
= 6571 1
+ 754 6165
+ 5975 6575
+ 5999 6167
+ 5998 6577
= 6578 6022
= 6577 1
+ 754 5979
+ 5976 6581
+ 5999 6003
+ 6000 6583
= 6584 6029
spec 6055 5979 6056
refl 6582
law 6587
subst 6585 6581 6503 6586 6588
+ 5999 6029
+ 6000 6053
= 6590 6591
+ 5168 8
+ 5168 1
+ 5 6594
= 6593 6595
all 6596
spec 34 754 1622
spec 6597 5976 6598
spec 6592 5979 6599
subst 6580 6582 6504 6589 6600
refl 6576
law 6602
subst 6579 6575 6504 6601 6603
+ 5999 6022
+ 5998 6053
= 6605 6606
spec 6597 5975 6598
spec 6607 6165 6608
subst 6574 6576 6505 6604 6609
refl 6570
law 6611
subst 6573 6569 6505 6610 6612
+ 5999 6015
+ 5997 6053
= 6614 6615
spec 6597 64 6598
spec 6616 6496 6617
subst 6568 6570 6506 6613 6618
refl 6564
law 6620
subst 6567 6563 6506 6619 6621
+ 6421 1
+ 17 6053
= 6623 6624
spec 5243 754 5244
spec 6625 6497 6626
subst 6502 6564 6507 6622 6627
subst 6502 6507 6419 6562 6628
* 51 6039
* 6488 6039
+ 6630 6631
* 51 6421
* 6492 6421
+ 6633 6634
= 6635 1
+ 6039 6631
+ 6421 6634
= 6638 6623
= 6634 1
+ 5975 5979
+ 6372 6641
+ 5998 6003
+ 6374 6643
= 6644 1
+ 5976 6641
+ 64 6646
+ 6000 6643
+ 5997 6648
= 6649 6015
+ 6000 6022
+ 5998 6029
= 6651 6652
+ 6096 1
+ 5 6654
= 6099 6655
all 6656
spec 34 5976 1622
spec 6657 5975 6658
spec 6653 5979 6659
refl 6647
law 6661
subst 6650 6646 6496 6660 6662
spec 6377 6641 6378
subst 6645 6647 6497 6663 6664
* 1134 6039
+ 6382 6666
* 5 6421
* 6491 6421
+ 6668 6669
= 6670 1
+ 6372 6666
+ 6374 6669
= 6673 6375
= 6669 1
* 1134 5
* 1134 754
+ 6676 6677
* 6491 17
* 6491 5999
+ 6679 6680
= 6681 1
+ 5975 6677
+ 5998 6680
= 6684 6022
= 6680 1
* 127 754
* 1 6687
* 142 5999
* 5 6689
= 6690 59
= 6689 1
* 541 127
* 599 142
= 6694 1879
refl 6693
law 6696
subst 6695 541 754 6393 6697
= 1 6694
* 599 1
* 142 321
= 6700 6701
all 5861
spec 86 127 1622
spec 6703 17 6704
spec 6702 127 6705
subst 6699 6693 6687 6706 6697
subst 6692 6693 6220 6698 6707
subst 6692 6220 5978 6234 6708
refl 6688
law 6710
subst 6691 6687 5978 6709 6711
* 6491 1
* 5 474
= 6713 6714
spec 85 127 5846
spec 6715 754 6716
subst 6686 6688 5979 6712 6717
refl 6683
law 6719
subst 6685 6677 5979 6718 6720
+ 1 6680
= 6681 6722
= 6679 1
* 1 163
* 5 161
= 6726 59
spec 6391 5 6392
refl 6725
law 6729
subst 6727 163 5974 6728 6730
spec 6715 5 6716
subst 6724 6725 5975 6731 6732
refl 6678
law 6734
subst 6723 6676 5975 6733 6735
subst 6682 6683 6641 6721 6736
* 6491 25
+ 6679 6713
= 6738 6739
* 744 8
* 744 5
* 744 1
+ 6742 6743
= 6741 6744
all 6745
spec 74 1134 1622
spec 6746 5 6747
spec 6740 754 6748
subst 6675 6678 6641 6737 6749
refl 6672
law 6751
subst 6674 6666 6641 6750 6752
+ 1 6669
= 6670 6754
refl 6667
law 6756
subst 6755 6382 6372 6387 6757
subst 6671 6672 6642 6753 6758
* 6492 1
+ 59 6713
= 6760 6761
spec 79 1134 5418
spec 6762 6039 6763
subst 6640 6667 6642 6759 6764
subst 6640 6642 6497 6665 6765
refl 6637
law 6767
subst 6639 6631 6497 6766 6768
+ 1 6634
= 6635 6770
= 6633 1
* 51 754
+ 927 6773
* 51 5999
+ 2472 6775
= 6776 1
+ 5 6773
+ 17 6775
= 6779 25
spec 56 754 1622
refl 6778
law 6782
subst 6780 6773 754 6781 6783
+ 1 6775
= 6776 6785
spec 56 5 1622
refl 6774
law 6788
subst 6786 927 5 6787 6789
subst 6777 6778 6039 6784 6790
* 51 25
+ 2472 55
= 6792 6793
* 51 8
+ 927 55
= 6795 6796
all 6797
spec 74 51 1622
spec 6798 5 6799
spec 6794 754 6800
subst 6772 6774 6039 6791 6801
refl 6632
law 6803
subst 6771 6630 6039 6802 6804
subst 6636 6637 6498 6769 6805
* 6493 1
+ 55 6760
= 6807 6808
spec 5509 6488 5510
spec 6809 6039 6810
subst 6495 6632 6498 6806 6811
subst 6495 6498 6419 6629 6812
* 6489 1282
* 6493 600
= 6815 6807
refl 6814
law 6817
subst 6816 1282 6039 6397 6818
* 1 600
= 5971 6820
= 1405 1
+ 6488 51
+ 6492 51
= 6824 1
+ 51 1134
+ 1 6826
+ 5 265
+ 51 8
= 6828 6829
spec 34 1 1622
spec 33 51 6831
spec 6830 1134 6832
+ 1134 51
+ 1 6834
+ 6491 51
+ 5 6836
= 6837 8
+ 6491 1
+ 1 6491
= 6839 6840
spec 15 1134 1622
spec 6841 51 6842
refl 6835
law 6844
subst 6838 6834 6826 6843 6845
+ 6492 1
+ 5 6839
= 6847 6848
spec 22 1134 5286
spec 6849 51 6850
subst 6825 6835 6827 6846 6851
subst 6825 6827 6489 6833 6852
s 6488
= 1 6824
+ 6488 0
s 6856
+ 6492 0
s 6858
= 6859 208
add0 6488
law 6861
refl 6857
law 6863
subst 6860 6856 6488 6862 6864
addS 6488 0
law 6866
subst 6825 6857 6854 6865 6867
refl 6823
law 6869
subst 6855 6823 6854 6868 6870
= 1405 208
= 579 1
* 6140 1
* 5487 5
= 6875 1
+ 55 321
+ 927 472
= 6878 1
+ 1 321
+ 5 472
= 6881 8
spec 6391 1 6392
refl 6880
law 6884
subst 6882 321 1134 6883 6885
+ 1 472
= 6878 6887
refl 6877
law 6889
subst 6888 55 1 5906 6890
subst 6879 6880 6488 6886 6891
* 5487 1
+ 55 474
= 6893 6894
spec 5509 127 5510
spec 6895 1 6896
subst 6876 6877 6488 6892 6897
= 579 64
refl 282
law 6900
subst 6899 277 6140 6365 6901
subst 6873 6874 6488 6898 6902
refl 1281
law 6904
subst 6872 282 6488 6903 6905
subst 6822 6854 6823 6871 6906
subst 6822 6823 6489 6853 6907
refl 1283
law 6909
subst 6821 1281 6489 6908 6910
subst 6487 6814 6490 6819 6911
subst 6487 6490 6419 6813 6912
refl 1284
law 6914
subst 6486 1283 6419 6913 6915
subst 5973 6420 5985 6485 6916
subst 5973 5985 1288 6415 6917
gen 6918
gen 6919
gen 6920
gen 6921
mp 1293 5970 6922
intro 6923
imp 299 4678
all 6925
imp 6926 89
all 6927
imp 6928 89
imp 219 6929
all 6930
spec 6930 1 1622
spec 107 1 1622
mp 107 6932 6933
intro 6934
imp 281 4678
all 6936
imp 6937 89
all 6938
imp 6939 89
imp 349 6940
imp 6930 6941
all 6942
= 7 0
imp 6944 89
all 6945
imp 6946 89
imp 6947 1271
all 6948
imp 6949 89
all 6950
imp 6951 89
imp 112 6952
ind 6930
* 6 127
s 6955
* 6956 1
* 863 0
s 6958
= 6957 6959
imp 6960 89
all 6961
imp 6962 89
imp 6947 6963
all 6964
spec 6950 0 1622
spec 196 1 1622
imp 112 201
imp 945 6968
= 594 17
imp 6970 89
all 6971
imp 6972 89
imp 123 2564
imp 6973 6974
all 6975
spec 140 208 1622
spec 6976 0 6977
spec 6969 1 6978
mp 6947 6979 1622
spec 112 1 1622
mp 112 6980 6981
mp 195 6967 6982
intro 6983
dne 6984
intro 6985
gen 6986
mp 6965 6966 6987
intro 6988
intro 6989
mp 6953 6954 6990
spec 4614 5 4615
mp 117 6992 4617
mp 349 6993 1622
mp 219 1622 6994
= 7 572
imp 6996 89
all 6997
imp 6998 89
* 4094 17
s 7000
= 4688 7001
imp 7002 89
all 7003
imp 7004 89
imp 6999 7005
all 7006
imp 7007 89
all 7008
imp 7009 89
* 1231 5
= 7011 4906
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
= 128 127
imp 7018 89
all 7019
imp 7020 89
* 1329 5
= 7022 4918
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 540 7029
imp 4844 7030
imp 4092 7031
imp 4089 7032
imp 3620 1759
imp 269 7034
all 7035
* 1424 5
s 4944
= 7037 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 349 7045
imp 4219 7046
imp 7036 7047
imp 4138 7048
all 7049
= 265 1035
imp 7051 89
all 7052
imp 7053 89
imp 1223 1769
imp 269 7055
all 7056
* 1456 5
* 3303 1
s 7059
= 7058 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 349 7067
imp 692 7068
imp 7057 7069
imp 7054 7070
all 7071
all 7072
spec 1247 127 1622
spec 7073 17 7074
spec 7050 17 7075
spec 7033 5 7076
mp 658 7077 1622
mp 1226 7078 1622
spec 107 17 1622
mp 7021 7079 7080
mp 1478 7081 1622
= 7 574
imp 7083 89
all 7084
imp 7085 89
* 5049 17
s 7087
= 5081 7088
imp 7089 89
all 7090
imp 7091 89
imp 7086 7092
all 7093
imp 7094 89
all 7095
imp 7096 89
= 7 1030
imp 7098 89
all 7099
imp 7100 89
* 4363 1
* 4394 17
s 7103
= 7102 7104
imp 7105 89
all 7106
imp 7107 89
imp 7101 7108
all 7109
imp 7110 89
all 7111
imp 7112 89
* 142 7088
+ 7114 17
* 5049 7115
s 7116
= 5081 7117
imp 7118 89
all 7119
imp 7120 89
imp 7086 7121
all 7122
* 17 4906
+ 7124 1
spec 7111 7125 1622
* 1456 1
= 7127 5
imp 7128 89
all 7129
imp 7130 89
s 5158
* 4742 7132
* 127 7132
+ 7134 5
* 4094 7135
s 7136
= 1 7117
* 5049 1
s 7139
* 142 7140
+ 7141 1
* 5049 7142
s 7143
* 5051 7140
= 7144 7145
* 4394 1
s 7147
* 5 7148
+ 7149 1
* 4394 7150
s 7151
* 4394 5
s 7153
* 7154 7148
= 7152 7155
all 7156
spec 1258 4094 1622
spec 7157 127 7158
spec 7146 5 7159
refl 7137
law 7161
subst 7138 7137 7133 7160 7162
= 1 142
imp 7164 89
* 5051 7088
= 5081 7166
imp 7167 89
all 7168
imp 7169 89
* 4394 438
s 7171
= 7127 7172
imp 7173 89
all 7174
imp 7175 89
* 7172 5
= 7127 7177
imp 7178 89
all 7179
imp 7180 89
imp 7176 7181
= 5001 17
imp 7183 89
all 7184
imp 7185 89
= 5001 69
imp 7187 89
all 7188
imp 7189 89
imp 7186 7190
all 7191
* 208 730
s 7193
spec 800 7194 1622
spec 7192 4742 7195
spec 7182 7132 7196
= 7102 7172
imp 7198 89
all 7199
imp 7200 89
imp 5078 7201
spec 7202 1 1622
spec 225 1 1622
spec 224 142 7204
spec 368 1 1622
spec 367 142 7206
mp 7086 7207 1622
mp 3455 7205 7208
mp 7165 7209 1622
mp 608 7203 7210
mp 5085 7197 7211
mp 7170 1622 7212
intro 7213
* 4394 127
s 7215
* 7172 7216
= 7102 7217
imp 7218 89
all 7219
imp 7220 89
subst 1812 1 142 1622 1832
* 1030 1087
s 7223
* 7224 1
= 7225 5
imp 7226 89
all 7227
imp 7228 89
* 7132 4742
= 1 7166
* 5051 1
* 1 5051
= 7232 7233
spec 66 4742 1622
spec 7234 7132 7235
refl 7133
law 7237
subst 7231 7133 7230 7236 7238
* 3273 1
= 7240 7088
imp 7241 89
all 7242
imp 7243 89
= 7225 7216
imp 7245 89
all 7246
imp 7247 89
* 7216 5
= 7225 7249
imp 7250 89
all 7251
imp 7252 89
imp 7248 7253
* 1843 1461
s 7255
* 7256 1
= 7257 17
imp 7258 89
all 7259
imp 7260 89
= 7257 69
imp 7262 89
all 7263
imp 7264 89
imp 7261 7265
all 7266
spec 800 3244 1622
spec 7267 7132 7268
spec 7254 4742 7269
* 3244 17
= 7271 7132
spec 7242 17 1622
mp 7272 7273 1622
intro 7274
mp 7244 7270 7275
subst 7229 7230 7133 7239 7276
subst 7221 142 1 7222 7277
mp 7170 1622 7278
intro 7279
mp 7165 7214 7280
intro 7281
dne 7282
subst 7131 7133 7137 7163 7283
intro 7284
gen 7285
mp 7123 7126 7286
intro 7287
mp 7113 1622 7288
intro 7289
gen 7290
mp 7014 1622 7291
intro 7292
dne 7293
mp 7097 1622 7294
intro 7295
gen 7296
mp 7017 7082 7297
intro 7298
dne 7299
mp 7010 1622 7300
intro 7301
gen 7302
mp 6928 6995 7303
intro 7304
dne 7305
intro 7306
intro 7307
gen 7308
mp 6943 6991 7309
mp 6931 6935 7310
intro 7311
intro 7312
gen 7313
gen 7314
mp 1280 6924 7315
intro 7316
s 163
* 17 7318
+ 7319 5
* 127 7320
s 7321
= 7322 1
* 17 17
* 5 7324
* 1 7325
+ 2080 5997
+ 7326 7327
+ 51 7328
s 541
* 7330 7318
= 1 7331
= 7331 1
+ 51 5997
+ 51 2080
* 7334 7335
+ 51 754
+ 51 5974
* 7337 7338
= 7339 1
+ 7326 5997
+ 7335 7341
* 5 5978
+ 7343 754
+ 7338 7344
= 7345 1
+ 2080 7341
+ 51 7347
+ 5974 7344
+ 51 7349
= 7350 265
+ 7343 1
+ 5974 7352
+ 5974 1
+ 7343 7354
= 7353 7355
+ 749 8
+ 749 1
+ 5 7358
= 7357 7359
all 7360
spec 34 2080 1622
spec 7361 7326 7362
spec 7356 5997 7363
refl 7348
law 7365
subst 7351 7347 7328 7364 7366
+ 7338 1
+ 51 7354
= 7368 7369
+ 5505 1
= 7371 6829
all 7372
spec 23 51 1622
spec 7373 2080 7374
spec 7370 7341 7375
subst 7346 7348 7329 7367 7376
* 51 7335
* 5997 7335
+ 7378 7379
* 51 7338
* 754 7338
+ 7381 7382
= 7383 1
+ 7335 7379
+ 7338 7382
= 7386 7368
= 7382 1
+ 5997 7326
+ 754 1
+ 1 754
= 7390 7391
spec 15 5997 1622
spec 7392 7326 7393
* 5997 2080
+ 6292 7395
* 754 51
* 754 5974
+ 7397 7398
= 7399 1
+ 5997 7395
+ 754 7398
= 7402 7390
= 7398 1
* 1 7324
* 5 7405
* 5 5977
* 17 7407
= 7408 1
* 64 7324
spec 6301 7324 6302
* 59 7324
* 69 5977
* 1 5977
= 7413 7414
= 70 2080
spec 66 5 1622
spec 7416 1 7417
refl 7412
law 7419
subst 7415 59 64 7418 7420
= 1 7413
* 163 1
* 127 59
= 7423 7424
all 7425
spec 86 5 1622
spec 7426 1 7427
spec 84 7324 7428
subst 7422 7412 7406 7429 7420
subst 7409 7412 7410 7421 7430
subst 7409 7410 7326 7411 7431
* 17 2080
* 5 7433
* 127 5974
* 17 7435
= 7436 70
= 7435 1
* 2080 17
* 5974 1
* 5 321
= 7440 7441
spec 85 17 5846
spec 7442 17 7443
* 70 17
* 163 127
= 7446 1134
= 321 1134
spec 66 17 1622
spec 7448 1 7449
refl 7445
law 7451
subst 7447 70 2080 7450 7452
= 1 7446
spec 6231 1 6232
spec 7425 17 7455
subst 7454 7445 7433 7456 7452
subst 7438 7445 7439 7453 7457
subst 7438 7439 7405 7444 7458
refl 7434
law 7460
subst 7437 7433 7405 7459 7461
* 17 321
= 6319 7463
spec 7426 17 7427
spec 7464 2080 7465
subst 7404 7434 7406 7462 7466
subst 7404 7406 7326 7432 7467
refl 7401
law 7469
subst 7403 7395 7326 7468 7470
+ 1 7398
= 7399 7472
spec 53 5997 1622
refl 7396
law 7475
subst 7473 6292 5997 7474 7476
subst 7400 7401 7389 7471 7477
* 754 265
+ 7397 6319
= 7479 7480
* 5999 8
* 5999 5
+ 7483 6225
= 7482 7484
all 7485
spec 74 5997 1622
spec 7486 51 7487
spec 7481 2080 7488
subst 7388 7396 7389 7478 7489
subst 7388 7389 7341 7394 7490
refl 7385
law 7492
subst 7387 7379 7341 7491 7493
+ 1 7382
= 7383 7495
= 7381 1
* 51 51
* 51 2080
+ 7498 7499
* 51 5974
+ 7498 7501
= 7502 1
+ 51 7499
+ 51 7501
= 7505 265
spec 56 2080 1622
refl 7504
law 7508
subst 7506 7499 2080 7507 7509
+ 1 7501
= 7502 7511
spec 56 51 1622
refl 7500
law 7514
subst 7512 7498 51 7513 7515
subst 7503 7504 7335 7510 7516
* 51 265
+ 7498 55
= 7518 7519
spec 6798 51 6799
spec 7520 2080 7521
subst 7497 7500 7335 7517 7522
refl 7380
law 7524
subst 7496 7378 7335 7523 7525
subst 7384 7385 7342 7494 7526
* 7337 1
+ 55 6319
= 7528 7529
spec 5509 5997 5510
spec 7530 7335 7531
subst 7340 7380 7342 7527 7532
subst 7340 7342 7329 7377 7533
* 7334 1249
* 7337 7318
= 7536 7528
= 7318 1
+ 2080 51
+ 1 5974
= 7354 7540
spec 15 2080 1622
spec 7541 51 7542
s 2080
+ 5974 51
= 1 7545
= 7545 1
+ 2080 0
s 7548
+ 5974 0
s 7550
= 7551 208
add0 2080
law 7553
refl 7549
law 7555
subst 7552 7548 2080 7554 7556
addS 2080 0
law 7558
subst 7547 7549 7544 7557 7559
refl 7539
law 7561
subst 7546 7539 7544 7560 7562
= 7318 208
refl 1249
law 7565
subst 7564 70 2080 7450 7566
subst 7538 7544 7539 7563 7567
subst 7538 7539 7335 7543 7568
refl 7535
law 7570
subst 7537 1249 7335 7569 7571
* 1 7318
= 7331 7573
= 7330 1
+ 5997 51
spec 7392 51 7393
s 5997
+ 754 51
= 1 7579
= 7579 1
+ 5997 0
s 7582
+ 754 0
s 7584
= 7585 208
add0 5997
law 7587
refl 7583
law 7589
subst 7586 7582 5997 7588 7590
addS 5997 0
law 7592
subst 7581 7583 7578 7591 7593
refl 7576
law 7595
subst 7580 7576 7578 7594 7596
= 7330 208
spec 7448 5 7449
refl 1254
law 7600
subst 7598 69 5997 7599 7601
subst 7575 7578 7576 7597 7602
subst 7575 7576 7334 7577 7603
refl 1255
law 7605
subst 7574 1254 7334 7604 7606
subst 7333 7535 7336 7572 7607
subst 7333 7336 7329 7534 7608
subst 7332 1255 7329 7609 7606
+ 7328 51
+ 5974 754
+ 7343 7612
+ 7613 51
= 7614 1
+ 51 7327
+ 7326 7616
+ 7343 265
+ 51 7352
= 7618 7619
* 17 6002
+ 7621 8
+ 7621 1
+ 5 7623
= 7622 7624
all 7625
spec 34 7326 1622
spec 7626 51 7627
spec 7620 7327 7628
+ 7327 51
+ 7326 7630
+ 7612 51
+ 7343 7632
= 7633 7352
= 7632 1
+ 2080 7334
+ 5974 265
= 7637 7369
spec 7361 51 7362
spec 7638 5997 7639
+ 2080 7576
+ 5974 7579
= 7642 7354
refl 7641
law 7644
subst 7643 7576 7334 7577 7645
+ 7612 1
+ 5974 7390
= 7647 7648
+ 749 5
+ 7650 1
= 7651 7357
all 7652
spec 23 2080 1622
spec 7653 5997 7654
spec 7649 51 7655
subst 7635 7641 7636 7646 7656
subst 7635 7636 7616 7640 7657
refl 7631
law 7659
subst 7634 7630 7616 7658 7660
+ 7613 1
+ 7343 7647
= 7662 7663
+ 7621 5
+ 7665 1
= 7666 7622
all 7667
spec 23 7326 1622
spec 7668 7327 7669
spec 7664 51 7670
subst 7615 7631 7617 7661 7671
subst 7615 7617 7329 7629 7672
s 7328
= 1 7614
+ 7328 0
s 7676
+ 7613 0
s 7678
= 7679 208
add0 7328
law 7681
refl 7677
law 7683
subst 7680 7676 7328 7682 7684
addS 7328 0
law 7686
subst 7615 7677 7674 7685 7687
refl 7611
law 7689
subst 7675 7611 7674 7688 7690
= 7322 208
= 7321 1
* 1 5997
+ 7694 5
+ 1 7695
* 17 7696
* 5 754
+ 7698 17
+ 5 7699
* 127 7700
= 7701 1
* 17 7695
+ 70 7703
* 127 7699
+ 163 7705
= 7706 1
+ 2080 7703
+ 5974 7705
= 7709 7354
= 7705 1
* 17 7694
+ 7712 69
* 127 7698
+ 7714 541
= 7715 1
+ 7326 69
+ 7343 541
= 7718 7352
refl 7717
law 7720
subst 7719 69 5997 7599 7721
+ 1 541
= 7715 7723
= 7714 1
* 17 5997
* 1 7726
* 5 6687
= 7728 59
= 6687 1
* 5997 17
spec 7464 17 7465
* 69 17
= 6693 1134
refl 7733
law 7735
subst 7734 69 5997 7599 7736
= 1 6693
* 127 70
= 707 7739
spec 6231 5 6232
spec 7740 17 7741
subst 7738 7733 7726 7742 7736
subst 7730 7733 7731 7737 7743
subst 7730 7731 7325 7732 7744
refl 7727
law 7746
subst 7729 7726 7325 7745 7747
* 2080 5997
spec 7442 5997 7443
* 70 5997
* 163 754
= 7752 5976
refl 7751
law 7754
subst 7753 70 2080 7450 7755
= 1 7752
spec 7425 5997 7455
subst 7757 7751 7712 7758 7755
subst 7725 7751 7749 7756 7759
subst 7725 7749 7727 7750 7760
subst 7725 7727 7326 7748 7761
refl 7713
law 7763
subst 7724 7712 7326 7762 7764
subst 7716 7717 7341 7722 7765
+ 7698 1
* 127 7767
+ 7714 321
= 7768 7769
spec 6198 7694 6199
spec 7770 5 7771
subst 7711 7713 7341 7766 7772
refl 7708
law 7774
subst 7710 7703 7341 7773 7775
+ 1 7705
= 7706 7777
refl 7704
law 7779
subst 7778 70 2080 7450 7780
subst 7707 7708 7347 7776 7781
spec 6198 1 6199
spec 5354 7695 7783
subst 7702 7704 7347 7782 7784
subst 7702 7347 7328 7364 7785
= 7321 321
= 7320 1
+ 7695 1
+ 7699 5
= 7790 1
+ 7694 13
+ 7698 8
+ 5 7767
= 7793 7794
* 17 5999
+ 7796 8
+ 7796 1
+ 5 7798
= 7797 7799
all 7800
spec 34 7694 1622
spec 7801 1 7802
spec 7795 5 7803
+ 7694 8
+ 7698 18
= 7806 7767
refl 7805
law 7808
subst 7807 8 13 5555 7809
+ 7699 1
+ 7698 25
= 7811 7812
+ 7796 5
+ 7814 1
= 7815 7797
all 7816
spec 23 7694 1622
spec 7817 5 7818
spec 7813 1 7819
subst 7791 7805 7792 7810 7820
subst 7791 7792 7696 7804 7821
= 7320 13
= 7319 1
* 5 7335
* 17 7338
= 7826 1
+ 5 7694
spec 4651 7694 4652
* 5 2080
+ 5338 7830
* 17 5974
+ 5341 7832
= 7833 1
+ 5 7830
+ 17 7832
= 7836 25
= 7832 1
* 64 17
spec 6301 17 6302
* 59 17
* 69 127
= 7842 1134
refl 7841
law 7844
subst 7843 59 64 7418 7845
= 1 7842
spec 84 17 7428
subst 7847 7841 7830 7848 7845
subst 7838 7841 7839 7846 7849
subst 7838 7839 7694 7840 7850
refl 7835
law 7852
subst 7837 7830 7694 7851 7853
+ 1 7832
= 7833 7855
refl 7831
law 7857
subst 7856 5338 5 5364 7858
subst 7834 7835 7828 7854 7859
spec 5371 2080 5372
subst 7827 7831 7828 7860 7861
subst 7827 7828 7695 7829 7862
= 7319 70
refl 1250
law 7865
subst 7864 1249 7335 7569 7866
subst 7824 7825 7695 7863 7867
refl 1251
law 7869
subst 7823 1250 7695 7868 7870
subst 7788 7789 7696 7822 7871
refl 1252
law 7873
subst 7787 1251 7696 7872 7874
subst 7693 7697 7328 7786 7875
refl 1253
law 7877
subst 7692 1252 7328 7876 7878
subst 7323 7674 7611 7691 7879
subst 7323 7611 7329 7673 7880
subst 7323 7329 1255 7610 7881
gen 7882
gen 7883
gen 7884
mp 1259 7317 7885
intro 7886
* 2579 5
* 3244 1
s 7889
= 7888 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
= 58 438
imp 7898 89
all 7899
spec 4091 208 1622
spec 275 1 1622
mp 275 7901 7902
= 128 142
imp 7904 89
all 7905
imp 7906 89
imp 1375 201
imp 662 7908
spec 6976 17 6977
spec 7909 127 7910
+ 208 5
= 7912 17
spec 297 5 1622
+ 6 17
= 7915 1
+ 51 13
+ 183 5
= 1 7918
= 7918 1
+ 51 17
+ 7921 5
= 7922 1
+ 51 18
= 7924 265
refl 6829
law 7926
subst 7925 8 13 5555 7927
+ 7921 1
+ 51 25
= 7929 7930
spec 7373 5 7374
spec 7931 1 7932
subst 7923 6829 7917 7928 7933
= 7918 13
= 183 1
+ 5 51
spec 4651 51 4652
+ 17 51
= 1 7939
= 7939 1
+ 5 0
s 7942
+ 17 0
s 7944
= 7945 208
add0 5
law 7947
refl 7943
law 7949
subst 7946 7942 5 7948 7950
addS 5 0
law 7952
subst 7941 7943 6 7951 7953
refl 7937
law 7955
subst 7940 7937 6 7954 7956
subst 7936 7937 5505 7938 7957
refl 7
law 7959
subst 7935 6 5505 7958 7960
subst 7920 7371 7917 7934 7961
subst 7919 7 7917 7962 7960
+ 265 5
spec 7373 1 7374
spec 7372 5 7965
= 7915 42
= 6 1
+ 1 51
spec 15 1 1622
spec 14 51 7970
= 1 7937
= 7937 1
+ 1 0
s 7974
= 7943 208
add0 1
law 7977
refl 7975
law 7979
subst 7976 7974 1 7978 7980
addS 1 0
law 7982
subst 7973 7975 208 7981 7983
refl 7969
law 7985
subst 7972 7969 208 7984 7986
subst 7968 7969 265 7971 7987
refl 7912
law 7989
subst 7967 208 265 7988 7990
subst 7916 7964 7917 7966 7991
subst 7916 7917 7 7963 7992
subst 7916 7 17 1622 7993
mp 7913 7914 7994
intro 7995
mp 299 7911 7996
mp 7907 7997 1622
mp 540 7903 7998
* 4241 5
s 7240
= 8000 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
* 2579 1
* 2578 2578
* 2578 8010
s 8011
= 8009 8012
imp 8013 89
all 8014
= 265 2578
imp 8016 89
all 8017
imp 8018 89
spec 1211 1227 1622
= 265 579
imp 8021 89
all 8022
imp 8023 89
imp 269 8024
imp 4852 8025
spec 1184 183 1622
spec 8026 438 8027
mp 4848 8028 4883
mp 4138 8029 1622
mp 8019 8020 8030
* 574 1087
s 8032
* 8033 5
s 7225
= 8034 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
* 572 17
* 572 4240
* 8043 8044
+ 8045 5
* 4241 8046
= 8047 8001
imp 8048 89
all 8049
imp 8050 89
* 277 5
* 277 2578
* 8052 8053
+ 8054 1
spec 8040 8055 1622
* 2579 8055
* 3244 8054
s 8058
= 8057 8059
spec 8049 8054 1622
= 8047 1
* 2579 8054
+ 8063 8009
* 4241 8045
+ 8065 8000
= 8066 1
+ 8063 8012
* 4240 4240
* 4240 8069
s 8070
+ 8065 8071
= 8072 1
* 1328 8054
s 8074
+ 8063 8075
* 3157 8045
s 8077
+ 8065 8078
= 8079 1
+ 2579 1328
* 8081 8054
s 8082
+ 4241 3157
* 8084 8045
s 8085
* 1 8045
s 8087
= 8086 8088
= 1 3273
= 3273 1
+ 277 183
* 8092 730
s 8093
+ 572 277
* 8095 1035
s 8096
= 8097 1
+ 2578 1328
s 8099
= 1 8084
+ 4241 1
+ 4240 1
s 8103
= 8102 8104
spec 11 2578 1622
spec 8105 1328 8106
refl 8081
law 8108
subst 8101 8081 8100 8107 8109
= 8097 208
* 8095 1
+ 582 282
= 8112 8113
+ 574 5
* 8115 1
* 574 1
+ 8117 59
= 8116 8118
all 8119
spec 80 277 1622
spec 8120 183 8121
spec 8114 730 8122
refl 8094
law 8124
subst 8111 8093 8099 8123 8125
subst 8098 8100 8081 8110 8126
* 1 1035
s 8128
= 3273 8129
+ 277 17
s 8131
= 1 8095
addS 277 17
law 8134
refl 8092
law 8136
subst 8133 8092 8132 8135 8137
= 574 208
+ 572 127
= 1 8140
refl 8131
law 8142
subst 8141 8131 142 1622 8143
refl 572
law 8145
subst 8139 142 8131 8144 8146
subst 5517 8132 8092 8138 8147
refl 3244
law 8149
subst 8130 572 8092 8148 8150
subst 8091 8094 8081 8127 8151
subst 8090 3244 8081 8152 8150
refl 8083
law 8154
subst 8089 8081 3244 8153 8155
+ 8063 8074
s 8157
+ 8065 8077
s 8159
= 8160 208
= 1 8085
* 8084 1
* 4241 1
* 3157 1
+ 8164 8165
= 8163 8166
+ 8033 5
* 8168 1
* 8033 1
+ 8170 59
= 8169 8171
all 8172
spec 80 2579 1622
spec 8173 1328 8174
spec 8167 8054 8175
refl 8082
law 8177
subst 8162 8082 8157 8176 8178
refl 8158
law 8180
subst 8161 8157 8082 8179 8181
addS 8063 8074
law 8183
subst 8080 8158 8083 8182 8184
subst 8080 8083 8059 8156 8185
+ 8065 208
= 8072 8187
= 1 8077
= 8077 1
* 183 8052
* 730 8053
* 8191 8192
* 1035 8044
* 1 8194
= 8195 8070
* 277 8043
= 1 8197
= 8197 1
* 183 5
* 277 8200
* 277 17
* 572 8202
= 8203 582
refl 8201
law 8205
subst 8204 8200 730 1622 8206
+ 7698 5974
+ 5997 8208
+ 5 8209
= 1 8203
= 8203 1
+ 5 5997
* 6140 8213
* 5487 5980
= 8215 1
+ 8213 8208
+ 5980 1
+ 17 7390
= 8218 8219
spec 5243 5997 5244
spec 8220 8208 8221
* 51 8213
* 127 8213
+ 8223 8224
* 51 5980
* 142 5980
+ 8226 8227
= 8228 1
+ 8213 8224
+ 5980 8227
= 8231 8218
= 8227 1
+ 5974 7698
+ 1 749
= 7358 8235
spec 15 5974 1622
spec 8236 7698 8237
* 127 5997
+ 163 8239
* 142 754
+ 161 8241
= 8242 1
+ 5974 8239
+ 749 8241
= 8245 7358
= 8241 1
* 5 541
* 17 599
= 8249 70
refl 8248
law 8251
subst 8250 541 754 6393 8252
* 5974 17
* 749 1
* 17 474
= 8255 8256
spec 7426 127 7427
spec 8257 17 8258
* 163 17
* 161 127
= 8261 1134
refl 8260
law 8263
subst 8262 163 5974 6728 8264
= 1 8261
* 161 1
* 142 70
= 8267 8268
spec 6703 5 6704
spec 8269 17 8270
subst 8266 8260 8239 8271 8264
subst 8247 8260 8254 8265 8272
subst 8247 8254 8248 8259 8273
subst 8247 8248 7698 8253 8274
refl 8244
law 8276
subst 8246 8239 7698 8275 8277
+ 1 8241
= 8242 8279
refl 8240
law 8281
subst 8280 163 5974 6728 8282
subst 8243 8244 8234 8278 8283
* 142 25
+ 161 474
= 8285 8286
* 438 8
+ 439 441
= 8288 8289
all 8290
spec 74 127 1622
spec 8291 5 8292
spec 8287 5997 8293
subst 8233 8240 8234 8284 8294
subst 8233 8234 8208 8238 8295
refl 8230
law 8297
subst 8232 8224 8208 8296 8298
+ 1 8227
= 8228 8300
= 8226 1
* 51 5997
+ 927 8303
+ 2472 6773
= 8305 1
+ 5 8303
+ 17 6773
= 8308 25
spec 56 5997 1622
refl 8307
law 8311
subst 8309 8303 5997 8310 8312
+ 1 6773
= 8305 8314
refl 8304
law 8316
subst 8315 927 5 6787 8317
subst 8306 8307 8213 8313 8318
spec 6794 5997 6800
subst 8302 8304 8213 8319 8320
refl 8225
law 8322
subst 8301 8223 8213 8321 8323
subst 8229 8230 8217 8299 8324
spec 6895 8213 6896
subst 8216 8225 8217 8325 8326
subst 8216 8217 8210 8222 8327
* 6140 8200
* 5487 8202
= 8330 6893
= 8202 1
* 7921 5
* 6140 17
= 8334 1
+ 927 69
+ 2472 541
= 8337 1
+ 5 69
+ 17 541
= 8340 25
refl 8339
law 8342
subst 8341 69 5997 7599 8343
= 8337 7723
refl 8336
law 8346
subst 8345 927 5 6787 8347
subst 8338 8339 8213 8344 8348
= 6874 6877
spec 5509 17 5510
spec 8350 5 8351
subst 8335 8336 8213 8349 8352
= 8202 2080
= 277 1
spec 3737 51 3738
= 1 6347
= 6347 1
= 6352 208
add0 17
law 8360
refl 7945
law 8362
subst 8359 7944 17 8361 8363
addS 17 0
law 8365
subst 8358 7945 183 8364 8366
refl 7939
law 8368
subst 8357 7939 183 8367 8369
subst 8355 7939 7921 8356 8370
refl 8200
law 8372
subst 8354 183 7921 8371 8373
subst 8332 8333 8213 8353 8374
refl 8329
law 8376
subst 8331 8200 8213 8375 8377
* 1 8202
= 8203 8379
subst 8380 277 6140 6365 8206
subst 8212 8329 8214 8378 8381
subst 8212 8214 8210 8328 8382
subst 8211 8201 8210 8383 8206
+ 5 5974
* 7921 8385
+ 17 749
* 6140 8387
= 8388 1
+ 5997 7698
+ 8385 8390
+ 754 7796
+ 8387 8392
= 8393 1
+ 5974 8390
+ 5 8395
+ 749 8392
+ 17 8397
= 8398 25
= 8397 1
+ 5997 8234
+ 749 7796
+ 754 8402
= 8403 7390
refl 8401
law 8405
subst 8404 8234 8208 8238 8406
+ 749 7390
+ 754 7358
= 8408 8409
+ 1511 8
+ 1511 1
+ 5 8412
= 8411 8413
all 8414
spec 34 5974 1622
spec 8415 5997 8416
spec 8410 7698 8417
subst 8400 8401 8209 8407 8418
refl 8396
law 8420
subst 8399 8395 8209 8419 8421
+ 8387 1
+ 17 7358
= 8423 8424
spec 5243 5974 5244
spec 8425 8390 8426
subst 8394 8396 8210 8422 8427
* 51 8385
* 17 8385
+ 8429 8430
* 51 8387
* 127 8387
+ 8432 8433
= 8434 1
+ 8385 8430
+ 8387 8433
= 8437 8423
= 8433 1
+ 69 7832
* 127 749
+ 541 8441
= 8442 1
+ 5997 7832
+ 754 8441
= 8445 7390
= 8441 1
* 5997 127
spec 7464 127 7465
* 541 142
= 8450 1879
refl 7842
law 8452
subst 8451 69 5997 7599 8453
= 1 8450
spec 7740 127 7741
subst 8455 7842 7832 8456 8453
subst 8447 7842 8448 8454 8457
subst 8447 8448 7698 8449 8458
refl 8444
law 8460
subst 8446 7832 7698 8459 8461
+ 1 8441
= 8442 8463
refl 8440
law 8465
subst 8464 69 5997 7599 8466
subst 8443 8444 8390 8462 8467
* 127 25
+ 541 321
= 8469 8470
spec 6198 5 6199
spec 8471 5974 8472
subst 8439 8440 8390 8468 8473
refl 8436
law 8475
subst 8438 8430 8390 8474 8476
+ 1 8433
= 8434 8478
= 8432 1
+ 927 7501
* 51 749
+ 2472 8482
= 8483 1
+ 5 7501
+ 17 8482
= 8486 25
spec 56 5974 1622
refl 8485
law 8489
subst 8487 7501 5974 8488 8490
+ 1 8482
= 8483 8492
refl 8481
law 8494
subst 8493 927 5 6787 8495
subst 8484 8485 8385 8491 8496
spec 6794 5974 6800
subst 8480 8481 8385 8497 8498
refl 8431
law 8500
subst 8479 8429 8385 8499 8501
subst 8435 8436 8391 8477 8502
spec 8350 8385 8351
subst 8389 8431 8391 8503 8504
subst 8389 8391 8210 8428 8505
* 7921 8052
* 6140 8043
= 8508 6874
= 8043 1
* 6140 5
* 5487 17
= 8512 1
+ 927 163
+ 2472 161
= 8515 1
+ 5 163
+ 17 161
= 8518 25
refl 8517
law 8520
subst 8519 163 5974 6728 8521
+ 1 161
= 8515 8523
refl 8514
law 8525
subst 8524 927 5 6787 8526
subst 8516 8517 8385 8522 8527
spec 6895 5 6896
subst 8513 8514 8385 8528 8529
= 8043 2080
refl 8052
law 8532
subst 8531 277 6140 6365 8533
subst 8510 8511 8385 8530 8534
refl 8507
law 8536
subst 8509 8052 8385 8535 8537
* 1 8043
= 8197 8539
refl 8191
law 8541
subst 8540 183 7921 8371 8542
subst 8199 8507 8386 8538 8543
subst 8199 8386 8210 8506 8544
subst 8199 8210 8201 8384 8545
subst 8199 8201 2578 8207 8546
subst 8198 8191 2578 8547 8542
* 4240 1
= 8549 8070
= 1 8194
= 8194 1
* 730 277
* 8553 2578
* 1035 572
* 8555 4240
* 1 4240
= 8556 8557
* 1035 1
= 8559 8128
spec 66 730 1622
spec 8560 277 8561
refl 8554
law 8563
subst 8558 8553 2578 8562 8564
= 1 8556
* 8555 1
* 1035 582
= 8567 8568
* 1087 5
* 8570 1
* 1087 59
= 8571 8572
all 8573
spec 86 730 1622
spec 8574 277 8575
spec 8569 2578 8576
subst 8566 8554 8192 8577 8564
subst 8552 8554 8010 8565 8578
refl 8192
law 8580
subst 8551 8192 8010 8579 8581
refl 8011
law 8583
subst 8550 8010 8192 8582 8584
subst 8196 2578 8191 8548 8585
* 8043 1
* 3157 8587
* 8197 8559
= 8588 8589
* 3203 59
* 1087 1
* 579 8592
= 8591 8593
all 8594
* 574 17
* 8596 59
* 1107 70
= 8597 8598
all 8599
all 8600
spec 1218 183 1622
spec 8601 730 8602
spec 8595 8052 8603
spec 8590 8053 8604
subst 8190 8193 8011 8586 8605
refl 8074
law 8607
subst 8189 8074 8011 8606 8608
refl 8068
law 8610
subst 8188 8011 8074 8609 8611
subst 8073 8076 8059 8186 8612
+ 8065 1
= 8066 8614
refl 8064
law 8616
subst 8615 8009 8012 1622 8617
subst 8067 8068 8059 8613 8618
+ 8045 1
* 4241 8620
+ 8065 8164
= 8621 8622
* 8033 8
+ 8034 8170
= 8624 8625
all 8626
spec 74 2579 1622
spec 8627 8054 8628
spec 8623 1 8629
subst 8062 8064 8059 8619 8630
mp 8060 8061 8631
intro 8632
mp 8051 8056 8633
intro 8634
mp 8042 1622 8635
intro 8636
gen 8637
mp 8015 8031 8638
intro 8639
dne 8640
mp 8008 1622 8641
intro 8642
gen 8643
mp 7900 7999 8644
intro 8645
dne 8646
mp 7897 1622 8647
intro 8648
gen 8649
mp 348 1622 8650
intro 8651
dne 8652
intro 8653
intro 8654
intro 8655
intro 8656
gen 8657
gen 8658
gen 8659
gen 8660
mp 1248 7887 8661
intro 8662
* 599 69
= 8664 1
* 127 83
* 127 69
* 142 8667
= 8668 1
* 127 6300
* 161 163
= 1 8671
spec 8269 70 8270
refl 1214
law 8674
subst 8672 1214 8670 8673 8675
= 8668 474
= 8667 1
* 17 163
= 1 8679
= 8679 1
= 8679 70
refl 6300
law 8683
subst 8682 70 2080 7450 8684
subst 8681 7830 7694 7851 8685
subst 8680 6300 7694 8686 8684
* 17 64
= 8239 1
* 1 69
= 8248 59
refl 8690
law 8692
subst 8691 69 5997 7599 8693
* 2080 5
spec 7442 5 7443
* 70 5
= 8260 2080
refl 8697
law 8699
subst 8698 70 2080 7450 8700
= 1 8260
spec 7425 5 7455
subst 8702 8697 8688 8703 8700
subst 8689 8697 8695 8701 8704
subst 8689 8695 8690 8696 8705
subst 8689 8690 7694 8694 8706
= 8667 321
refl 83
law 8709
subst 8708 59 64 7418 8710
subst 8678 8688 7694 8707 8711
subst 8678 7694 6300 8687 8712
refl 8666
law 8714
subst 8677 83 6300 8713 8715
subst 8669 8670 1214 8676 8716
spec 6702 59 6705
subst 8665 8666 1214 8717 8718
gen 8719
gen 8720
gen 8721
gen 8722
mp 1219 8663 8723
intro 8724
spec 270 1 1622
mp 269 8726 1622
* 183 1
* 17 7324
s 8729
= 8728 8730
imp 8731 89
all 8732
imp 8733 89
s 59
* 6 8735
= 8736 1206
spec 8732 8735 1622
s 64
* 208 8739
* 1 1
* 1 8741
s 8742
= 8740 8743
subst 340 5 208 1622 1933
* 6 5
s 8746
* 2831 8747
= 8748 1
+ 8741 8742
+ 8741 8750
+ 8741 8751
+ 1 8752
+ 1 8753
+ 1 8754
+ 51 8755
+ 51 8756
* 208 208
* 208 8758
s 8759
* 6 6
* 6 8761
s 8762
= 1 8763
= 8763 1
+ 8756 51
+ 1204 1205
+ 1204 8767
+ 1204 8768
+ 5 8769
+ 5 8770
+ 5 8771
+ 51 8772
+ 8773 51
= 8774 1
+ 8755 51
+ 51 8776
+ 8772 51
+ 51 8778
= 8779 265
= 8778 1
+ 51 8754
+ 1 8782
spec 6830 8754 6832
+ 8754 51
+ 1 8785
+ 8771 51
+ 5 8787
= 8788 8
= 8787 1
+ 51 8753
+ 1 8791
spec 6830 8753 6832
+ 8753 51
+ 1 8794
+ 8770 51
+ 5 8796
= 8797 8
= 8796 1
+ 51 8752
+ 1 8800
spec 6830 8752 6832
+ 8752 51
+ 1 8803
+ 8769 51
+ 5 8805
= 8806 8
= 8805 1
+ 51 8751
+ 8741 8809
+ 1204 265
+ 1204 1
+ 51 8812
= 8811 8813
+ 7324 8
+ 7324 1
+ 5 8816
= 8815 8817
all 8818
spec 34 8741 1622
spec 8819 51 8820
spec 8814 8751 8821
+ 8751 51
+ 8741 8823
+ 8768 51
+ 1204 8825
= 8826 8812
= 8825 1
+ 51 8750
+ 8741 8829
spec 8814 8750 8821
+ 8750 51
+ 8741 8832
+ 8767 51
+ 1204 8834
= 8835 8812
= 8834 1
+ 51 8742
+ 8741 8838
spec 8814 8742 8821
+ 8742 51
+ 8741 8841
+ 1205 51
+ 1204 8843
= 8844 8812
+ 1205 1
+ 1 1205
= 8846 8847
spec 15 8742 1622
spec 8848 51 8849
refl 8842
law 8851
subst 8845 8841 8838 8850 8852
+ 8767 1
+ 1204 8846
= 8854 8855
+ 7324 5
+ 8857 1
= 8858 8815
all 8859
spec 23 8741 1622
spec 8860 8742 8861
spec 8856 51 8862
subst 8837 8842 8839 8853 8863
subst 8837 8839 8829 8840 8864
refl 8833
law 8866
subst 8836 8832 8829 8865 8867
+ 8768 1
+ 1204 8854
= 8869 8870
spec 8860 8750 8861
spec 8871 51 8872
subst 8828 8833 8830 8868 8873
subst 8828 8830 8809 8831 8874
refl 8824
law 8876
subst 8827 8823 8809 8875 8877
+ 8769 1
+ 1204 8869
= 8879 8880
spec 8860 8751 8861
spec 8881 51 8882
subst 8808 8824 8810 8878 8883
subst 8808 8810 8800 8822 8884
refl 8804
law 8886
subst 8807 8803 8800 8885 8887
+ 8770 1
+ 5 8879
= 8889 8890
spec 22 8752 5286
spec 8891 51 8892
subst 8799 8804 8801 8888 8893
subst 8799 8801 8791 8802 8894
refl 8795
law 8896
subst 8798 8794 8791 8895 8897
+ 8771 1
+ 5 8889
= 8899 8900
spec 22 8753 5286
spec 8901 51 8902
subst 8790 8795 8792 8898 8903
subst 8790 8792 8782 8793 8904
refl 8786
law 8906
subst 8789 8785 8782 8905 8907
+ 8772 1
+ 5 8899
= 8909 8910
spec 22 8754 5286
spec 8911 51 8912
subst 8781 8786 8783 8908 8913
subst 8781 8783 8756 8784 8914
refl 8777
law 8916
subst 8780 8776 8756 8915 8917
+ 8773 1
+ 51 8909
= 8919 8920
spec 7373 8755 7374
spec 8921 51 8922
subst 8775 8777 8757 8918 8923
s 8756
= 1 8774
+ 8756 0
s 8927
+ 8773 0
s 8929
= 8930 208
add0 8756
law 8932
refl 8928
law 8934
subst 8931 8927 8756 8933 8935
addS 8756 0
law 8937
subst 8775 8928 8925 8936 8938
refl 8766
law 8940
subst 8926 8766 8925 8939 8941
= 8763 208
= 8762 1
+ 1 8741
+ 1 8945
+ 51 8946
* 265 8947
+ 5 1204
+ 5 8949
+ 51 8950
* 5505 8951
= 8952 1
+ 1 8751
+ 8947 8954
+ 5 8768
+ 8951 8956
= 8957 1
+ 8946 8954
+ 51 8959
+ 8950 8956
+ 51 8961
= 8962 265
= 8961 1
+ 8945 8954
+ 1 8965
+ 8949 8956
+ 5 8967
= 8968 8
= 8967 1
+ 8741 8954
+ 1 8971
+ 1204 8956
+ 5 8973
= 8974 8
+ 1204 8
+ 5 8812
= 8976 8977
spec 8819 1 8820
spec 8978 8751 8979
refl 8972
law 8981
subst 8975 8971 8753 8980 8982
+ 8949 1
= 8984 8977
spec 22 8741 5286
spec 8985 8954 8986
subst 8970 8972 8754 8983 8987
refl 8966
law 8989
subst 8969 8965 8754 8988 8990
+ 8950 1
+ 5 8984
= 8992 8993
spec 22 8945 5286
spec 8994 8954 8995
subst 8964 8966 8755 8991 8996
refl 8960
law 8998
subst 8963 8959 8755 8997 8999
+ 8951 1
+ 51 8992
= 9001 9002
spec 7373 8946 7374
spec 9003 8954 9004
subst 8958 8960 8756 9000 9005
* 51 8947
* 1 8947
+ 9007 9008
* 51 8951
* 5 8951
+ 9010 9011
= 9012 1
+ 8947 9008
+ 8951 9011
= 9015 9001
= 9011 1
* 1 8946
+ 52 9018
* 5 8950
+ 5338 9020
= 9021 1
+ 1 9018
+ 5 9020
= 9024 8
= 9020 1
* 1 8945
+ 8741 9027
* 5 8949
+ 1204 9029
= 9030 8812
* 5 8
+ 1204 59
= 9032 9033
spec 73 1 5392
spec 9034 8741 9035
refl 9028
law 9037
subst 9031 9027 8750 9036 9038
spec 9034 8945 9035
subst 9026 9028 8751 9039 9040
refl 9023
law 9042
subst 9025 9018 8751 9041 9043
+ 1 9020
= 9021 9045
refl 9019
law 9047
subst 9046 52 1 5400 9048
subst 9022 9023 8954 9044 9049
spec 5407 8946 5408
subst 9017 9019 8954 9050 9051
refl 9014
law 9053
subst 9016 9008 8954 9052 9054
+ 1 9011
= 9012 9056
= 9010 1
* 51 8946
+ 7498 9059
* 51 8950
+ 7498 9061
= 9062 1
+ 51 9059
+ 51 9061
= 9065 265
= 9061 1
* 51 8945
+ 55 9068
* 51 8949
+ 927 9070
= 9071 1
+ 1 9068
+ 5 9070
= 9074 8
= 9070 1
* 51 8741
+ 55 9077
* 51 1204
+ 927 9079
= 9080 1
+ 1 9077
+ 5 9079
= 9083 8
spec 56 8741 1622
refl 9082
law 9086
subst 9084 9077 8741 9085 9087
+ 1 9079
= 9080 9089
refl 9078
law 9091
subst 9090 55 1 5906 9092
subst 9081 9082 8945 9088 9093
spec 6798 1 6799
spec 6797 8741 9095
subst 9076 9078 8945 9094 9096
refl 9073
law 9098
subst 9075 9068 8945 9097 9099
+ 1 9070
= 9071 9101
refl 9069
law 9103
subst 9102 55 1 5906 9104
subst 9072 9073 8946 9100 9105
spec 6797 8945 9095
subst 9067 9069 8946 9106 9107
refl 9064
law 9109
subst 9066 9059 8946 9108 9110
+ 1 9061
= 9062 9112
refl 9060
law 9114
subst 9113 7498 51 7513 9115
subst 9063 9064 8947 9111 9116
spec 7520 8946 7521
subst 9058 9060 8947 9117 9118
refl 9009
law 9120
subst 9057 9007 8947 9119 9121
subst 9013 9014 8955 9055 9122
spec 5509 1 5510
spec 5508 8947 9124
subst 8953 9009 8955 9123 9125
subst 8953 8955 8756 9006 9126
* 265 8758
* 5505 8761
= 9129 5506
= 8761 1
* 265 265
* 5505 5505
= 9133 1
+ 265 8945
spec 7372 8945 7965
* 1 265
+ 7518 9137
* 51 5505
* 5 5505
+ 9139 9140
= 9141 1
+ 265 9137
+ 5505 9140
= 9144 7371
= 9140 1
+ 52 8741
+ 5338 1204
+ 1 1204
= 9148 9149
refl 9147
law 9151
subst 9150 52 1 5400 9152
spec 5407 1 5408
subst 9146 9147 8945 9153 9154
refl 9143
law 9156
subst 9145 9137 8945 9155 9157
+ 1 9140
= 9141 9159
= 9139 1
+ 7498 927
= 9162 1
+ 51 55
+ 51 927
= 9165 265
refl 9164
law 9167
subst 9166 55 1 5906 9168
+ 1 927
= 9162 9170
refl 7519
law 9172
subst 9171 7498 51 7513 9173
subst 9163 9164 265 9169 9174
spec 7520 1 7521
subst 9161 7519 265 9175 9176
refl 9138
law 9178
subst 9160 7518 265 9177 9179
subst 9142 9143 9135 9158 9180
spec 5508 265 9124
subst 9134 9138 9135 9181 9182
subst 9134 9135 8947 9136 9183
* 265 208
* 5505 6
= 9186 5506
refl 9185
law 9188
subst 9187 208 265 7988 9189
* 1 6
= 8761 9191
refl 8758
law 9193
subst 9192 208 265 7988 9194
subst 9131 9185 9132 9190 9195
subst 9131 9132 8947 9184 9196
refl 9128
law 9198
subst 9130 8758 8947 9197 9199
* 1 8761
= 8762 9201
refl 8759
law 9203
subst 9202 208 265 7988 9204
subst 8944 9128 8948 9200 9205
subst 8944 8948 8756 9127 9206
refl 8760
law 9208
subst 8943 8759 8756 9207 9209
subst 8765 8925 8766 8942 9210
subst 8765 8766 8757 8924 9211
subst 8764 8760 8757 9212 9209
+ 51 265
+ 51 8945
* 9214 9215
+ 51 5505
+ 51 8949
* 9217 9218
= 9219 1
+ 1 8954
+ 51 9221
+ 9215 9222
+ 5 8956
+ 51 9224
+ 9218 9225
= 9226 1
+ 8945 9222
+ 51 9228
+ 8949 9225
+ 51 9230
= 9231 265
= 9230 1
+ 8741 9222
+ 1 9234
+ 1204 9225
+ 5 9236
= 9237 8
= 9236 1
+ 8741 9221
+ 51 9240
+ 1204 9224
+ 51 9242
= 9243 265
= 9242 1
spec 8978 8954 8979
subst 9245 8972 8754 8983 9246
refl 9241
law 9248
subst 9244 9240 8754 9247 9249
spec 8814 9221 8821
subst 9239 9241 8782 9250 9251
refl 9235
law 9253
subst 9238 9234 8782 9252 9254
spec 8985 9222 8986
subst 9233 9235 8783 9255 9256
subst 9233 8783 8756 8784 9257
refl 9229
law 9259
subst 9232 9228 8756 9258 9260
+ 9218 1
+ 51 8984
= 9262 9263
spec 7373 8945 7374
spec 9264 9222 9265
subst 9227 9229 8757 9261 9266
* 51 9215
* 265 9215
+ 9268 9269
* 51 9218
* 5505 9218
+ 9271 9272
= 9273 1
+ 9215 9269
+ 9218 9272
= 9276 9262
= 9272 1
+ 1 8750
+ 9215 9279
+ 5 8767
+ 9218 9281
= 9282 1
+ 8945 9279
+ 51 9284
+ 8949 9281
+ 51 9286
= 9287 265
= 9286 1
+ 8741 9279
+ 1 9290
+ 1204 9281
+ 5 9292
= 9293 8
spec 8978 8750 8979
refl 9291
law 9296
subst 9294 9290 8954 9295 9297
spec 8985 9279 8986
subst 9289 9291 9221 9298 9299
refl 9285
law 9301
subst 9288 9284 9221 9300 9302
spec 9264 9279 9265
subst 9283 9285 9222 9303 9304
* 1 9215
+ 9268 9306
* 5 9218
+ 9271 9308
= 9309 1
+ 9215 9306
+ 9218 9308
= 9312 9262
= 9308 1
+ 52 9027
+ 5338 9029
= 9316 1
+ 1 9027
+ 5 9029
= 9319 8
refl 9318
law 9321
subst 9320 9027 8750 9036 9322
+ 1 9029
= 9316 9324
refl 9315
law 9326
subst 9325 52 1 5400 9327
subst 9317 9318 9279 9323 9328
spec 5407 8945 5408
subst 9314 9315 9279 9329 9330
refl 9311
law 9332
subst 9313 9306 9279 9331 9333
+ 1 9308
= 9309 9335
= 9271 1
+ 7498 9068
+ 7498 9070
= 9339 1
+ 51 9068
+ 51 9070
= 9342 265
refl 9341
law 9344
subst 9343 9068 8945 9097 9345
= 9339 9101
refl 9338
law 9348
subst 9347 7498 51 7513 9349
subst 9340 9341 9215 9346 9350
spec 7520 8945 7521
subst 9337 9338 9215 9351 9352
refl 9307
law 9354
subst 9336 9268 9215 9353 9355
subst 9310 9311 9280 9334 9356
spec 5508 9215 9124
subst 9278 9307 9280 9357 9358
subst 9278 9280 9222 9305 9359
refl 9275
law 9361
subst 9277 9269 9222 9360 9362
+ 1 9272
= 9273 9364
refl 9270
law 9366
subst 9365 9268 9215 9353 9367
subst 9274 9275 9223 9363 9368
* 9217 1
+ 55 5506
= 9370 9371
spec 5509 265 5510
spec 9372 9215 9373
subst 9220 9270 9223 9369 9374
subst 9220 9223 8757 9267 9375
* 208 1
s 9377
* 9214 9378
* 9217 8747
= 9380 9370
= 8747 1
+ 8945 51
+ 8949 51
= 9384 1
+ 51 8741
+ 1 9386
spec 6830 8741 6832
+ 8741 51
+ 1 9389
+ 1204 51
+ 5 9391
= 9392 8
= 8812 9149
spec 15 8741 1622
spec 9394 51 9395
refl 9390
law 9397
subst 9393 9389 9386 9396 9398
spec 8985 51 8986
subst 9385 9390 9387 9399 9400
subst 9385 9387 9215 9388 9401
s 8945
= 1 9384
+ 8945 0
s 9405
+ 8949 0
s 9407
= 9408 208
add0 8945
law 9410
refl 9406
law 9412
subst 9409 9405 8945 9411 9413
addS 8945 0
law 9415
subst 9385 9406 9403 9414 9416
refl 9383
law 9418
subst 9404 9383 9403 9417 9419
= 8747 208
= 8746 1
* 265 1
* 5505 5
= 9424 1
+ 55 8741
+ 927 1204
= 9427 9149
refl 9426
law 9429
subst 9428 55 1 5906 9430
spec 5508 1 9124
subst 9425 9426 8945 9431 9432
= 8746 64
refl 9377
law 9435
subst 9434 208 265 7988 9436
subst 9422 9423 8945 9433 9437
refl 9378
law 9439
subst 9421 9377 8945 9438 9440
subst 9382 9403 9383 9420 9441
subst 9382 9383 9215 9402 9442
refl 9379
law 9444
subst 9381 9378 9215 9443 9445
* 1 8747
= 8748 9447
s 208
= 2831 1
+ 265 51
+ 5505 51
= 9452 1
+ 51 7969
+ 51 7937
= 9455 265
refl 9454
law 9457
subst 9456 7969 265 7971 9458
spec 7372 51 7965
subst 9453 9454 9214 9459 9460
s 265
= 1 9452
+ 265 0
s 9464
+ 5505 0
s 9466
= 9467 208
add0 265
law 9469
refl 9465
law 9471
subst 9468 9464 265 9470 9472
addS 265 0
law 9474
subst 9453 9465 9462 9473 9475
refl 9451
law 9477
subst 9463 9451 9462 9476 9478
= 2831 208
refl 9449
law 9481
subst 9480 208 265 7988 9482
subst 9450 9462 9451 9479 9483
subst 9450 9451 9214 9461 9484
* 9449 9378
refl 9486
law 9487
subst 9448 9449 9214 9485 9488
subst 8749 9379 9216 9446 9489
subst 8749 9216 8757 9376 9490
subst 8749 8757 8760 9213 9491
subst 8744 208 5 8745 9492
mp 8737 8738 9493
intro 9494
mp 8734 1622 9495
intro 9496
gen 9497
mp 211 8727 9498
intro 9499
dne 9500
intro 9501
gen 9502
mp 1212 8725 9503
intro 9504
= 8 277
imp 9506 89
all 9507
imp 9508 89
imp 9509 254
imp 269 9510
all 9511
imp 9512 1193
imp 9513 89
imp 9514 89
imp 269 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 1201 9520
all 9521
imp 248 254
imp 269 9523
all 9524
imp 9525 215
imp 9526 89
imp 9527 89
imp 269 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
ind 1201
= 59 183
imp 9535 89
all 9536
imp 9537 89
imp 248 9538
imp 269 9539
all 9540
imp 117 89
imp 9541 9542
imp 9543 89
imp 9544 89
imp 275 9545
imp 9546 89
spec 9531 208 1622
mp 275 1622 7902
= 265 0
imp 9550 89
all 9551
imp 9552 89
spec 196 0 1622
imp 123 269
imp 345 9555
all 9556
spec 140 51 1622
spec 9557 1 9558
spec 9556 0 9559
mp 269 9560 1622
mp 248 9561 1622
mp 9553 9554 9562
intro 9563
dne 9564
intro 9565
intro 9566
gen 9567
mp 9541 1622 9568
mp 117 9569 4617
intro 9570
mp 9544 9549 9571
intro 9572
mp 9547 9548 9573
intro 9574
mp 9533 9534 9575
= 8 572
imp 9577 89
all 9578
imp 9579 89
imp 9580 254
imp 269 9581
all 9582
imp 1375 89
imp 9583 9584
imp 9585 89
imp 9586 89
imp 269 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
* 5 183
= 265 9593
imp 9594 89
all 9595
imp 9596 89
* 17 277
= 59 9598
imp 9599 89
all 9600
imp 9601 89
imp 9509 9602
imp 269 9603
all 9604
= 128 9593
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 9605 9610
imp 9611 89
imp 9612 89
imp 9597 9613
imp 9614 89
spec 9590 9191 1622
= 265 183
imp 9617 89
all 9618
imp 9619 89
spec 1184 1 1622
spec 1183 6 9621
mp 269 9622 1622
spec 275 5 1622
mp 9620 9623 9624
mp 9597 1622 9625
= 1 183
imp 9627 89
= 70 127
imp 9629 89
all 9630
imp 9631 89
= 70 163
imp 9633 89
all 9634
imp 9635 89
imp 9632 9636
spec 800 1 1622
spec 799 5 9638
spec 9637 183 9639
imp 1223 373
imp 269 9641
spec 9642 1 1622
mp 269 9643 1622
spec 367 17 7206
spec 224 183 7204
mp 9509 9646 1622
mp 9628 9647 1622
mp 281 9645 9648
mp 1189 9644 9649
mp 254 9640 9650
mp 9602 1622 9651
intro 9652
= 64 9593
spec 9600 5 1622
= 2080 9598
subst 1812 1 183 1622 1832
* 1 277
= 282 9658
spec 66 183 1622
spec 9659 5 9660
subst 9656 183 1 9657 9661
mp 9654 9655 9662
intro 9663
mp 9602 1622 9664
intro 9665
mp 9628 9653 9666
intro 9667
dne 9668
intro 9669
intro 9670
gen 9671
mp 9605 1622 9672
= 8 9593
imp 9674 89
all 9675
imp 9676 89
spec 3729 1 3730
spec 4793 9191 9678
mp 136 9679 1622
spec 1001 1 1622
spec 1000 6 9681
mp 9620 9682 9624
mp 9677 9680 9683
mp 9609 9673 9684
intro 9685
mp 9612 9626 9686
intro 9687
mp 9615 9616 9688
intro 9689
intro 9690
mp 136 1622 1622
intro 9692
intro 9693
mp 1194 1622 9694
intro 9695
dne 9696
mp 136 9691 9697
intro 9698
mp 1192 1622 1622
intro 9700
intro 9701
mp 1194 1622 9702
intro 9703
dne 9704
mp 1192 9699 9705
intro 9706
mp 1195 1622 1622
intro 9708
intro 9709
mp 1197 1622 9710
intro 9711
dne 9712
mp 1195 9707 9713
intro 9714
mp 1197 1622 3912
intro 9716
dne 9717
mp 269 9715 9718
intro 9719
mp 1198 9720 1622
mp 9592 1622 9721
intro 9722
gen 9723
mp 1200 1622 9724
intro 9725
dne 9726
intro 9727
gen 9728
mp 9522 9576 9729
gen 9730
mp 1203 9505 9731
intro 9732
+ 7498 1
= 9734 69
imp 9735 89
all 9736
imp 9737 89
= 265 7498
imp 9739 89
all 9740
imp 9741 89
= 9734 5
imp 9743 89
all 9744
imp 9745 89
imp 9746 269
imp 9742 9747
spec 9557 7498 9558
spec 9748 59 9749
= 51 7498
= 51 1
imp 9752 269
spec 125 51 1622
spec 9753 7498 9754
= 1 7498
refl 7498
law 9757
subst 9756 7498 51 7513 9758
mp 9751 9755 9759
mp 9742 9750 9760
= 9734 163
imp 9762 89
all 9763
imp 9764 89
imp 269 9765
imp 320 9766
= 4863 472
imp 9768 89
all 9769
imp 9770 89
imp 123 9771
imp 658 9772
all 9773
spec 4878 5 4879
spec 9774 51 9775
spec 9767 1 9776
mp 345 9777 1622
mp 269 9778 1622
mp 9738 9761 9779
intro 9780
intro 9781
gen 9782
gen 9783
mp 1185 9733 9784
intro 9785
= 51 934
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 932 9791
imp 9792 89
= 51 869
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 867 9798
imp 9799 89
s 6491
+ 9801 1
= 9802 951
imp 9803 89
all 9804
imp 9805 89
+ 956 6491
= 51 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 9806 9812
imp 9813 89
imp 9800 9814
imp 945 9815
all 9816
all 9817
imp 9793 89
imp 9818 9819
imp 9820 89
imp 9821 89
imp 9793 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
spec 1174 51 1622
s 7498
= 926 9829
imp 9830 89
all 9831
imp 9832 89
* 1 9829
+ 9834 51
= 51 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9833 9840
imp 9841 89
* 183 51
s 9843
= 7 9844
imp 9845 89
all 9846
imp 9847 89
* 1 9844
+ 9849 5
= 51 9850
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 9848 9855
imp 9856 89
s 5974
+ 9858 1
* 949 51
s 9860
= 9859 9861
imp 9862 89
all 9863
imp 9864 89
* 1 9861
+ 9866 5974
= 51 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9865 9872
imp 9873 89
imp 9857 9874
imp 945 9875
all 9876
all 9877
imp 9842 89
imp 9878 9879
imp 9880 89
imp 9881 89
imp 9842 9882
imp 9883 89
spec 9825 51 1622
+ 925 0
= 9886 9829
spec 9831 0 1622
= 9886 1
+ 51 51
= 1 9829
= 9829 1
= 1 9890
= 9890 1
+ 51 0
s 9895
= 9896 208
add0 51
law 9898
refl 9896
law 9900
subst 9897 9895 51 9899 9901
addS 51 0
law 9903
subst 9894 9896 925 9902 9904
refl 9890
law 9906
subst 9893 9890 925 9905 9907
= 9829 208
refl 9829
law 9910
subst 9909 7498 51 7513 9911
subst 9892 925 9890 9908 9912
subst 9891 9829 9890 9913 9911
+ 9890 0
add0 9890
law 9916
= 9886 7974
refl 9886
law 9919
subst 9918 925 9890 9908 9920
subst 9889 9915 9890 9917 9921
subst 9889 9890 9829 9914 9922
mp 9887 9888 9923
intro 9924
mp 9833 1622 9925
* 0 9829
+ 9927 51
= 51 9928
spec 9837 0 1622
= 1 9928
= 9928 1
+ 0 51
spec 3 51 1622
= 9928 7969
= 9927 1
* 0 9890
spec 49 9890 1622
= 9927 48
refl 9927
law 9940
subst 9939 9829 9890 9913 9941
subst 9936 9937 0 9938 9942
refl 9928
law 9944
subst 9935 9927 0 9943 9945
subst 9932 9933 51 9934 9946
subst 9931 9928 51 9947 9945
mp 9929 9930 9948
intro 9949
mp 9839 9926 9950
intro 9951
mp 9842 1622 9952
mp 9878 1622 4019
mp 9842 9954 9952
intro 9955
mp 9881 9953 9956
intro 9957
mp 9884 9885 9958
intro 9959
mp 9827 9828 9960
intro 9961
gen 9962
mp 1177 9786 9963
intro 9964
= 17 1879
imp 9966 89
imp 1657 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 3764 1675
all 9973
all 9974
= 594 3747
imp 9976 89
all 9977
imp 9978 89
+ 3752 127
= 17 9980
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 9979 9985
imp 9986 89
imp 9987 89
imp 9975 9988
imp 9989 89
imp 9990 89
imp 941 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
= 127 1916
imp 10000 89
imp 9999 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
s 8596
= 7 10007
imp 10008 89
all 10009
imp 10010 89
* 1 10007
+ 10012 5
= 127 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
imp 10011 10018
imp 10019 89
imp 10020 89
all 10021
imp 2404 89
all 10023
imp 10024 89
all 10025
spec 1028 5 1622
spec 10026 1 10027
spec 1026 127 10028
imp 2610 1741
all 10030
all 10031
* 2198 5
s 10033
= 594 10034
imp 10035 89
all 10036
imp 10037 89
* 1 10034
+ 10039 127
= 17 10040
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 10038 10045
imp 10046 89
imp 10047 89
imp 10032 10048
imp 10049 89
imp 10050 89
imp 941 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
= 142 5515
imp 10060 89
imp 10059 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
spec 10064 1 1622
= 142 934
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 932 10072
imp 10073 89
= 730 869
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 867 10079
imp 10080 89
= 730 1578
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 1577 10086
imp 10087 89
imp 10081 10088
imp 1627 10089
all 10090
all 10091
= 184 1632
imp 10093 89
all 10094
imp 10095 89
+ 1637 17
= 142 10097
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10096 10102
imp 10103 89
imp 10104 89
imp 10092 10105
imp 10106 89
imp 10107 89
imp 10074 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
spec 9997 17 1622
= 926 2473
imp 10115 89
all 10116
imp 10117 89
+ 2478 51
= 127 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10118 10124
imp 10125 89
* 949 142
s 10127
= 1090 10128
imp 10129 89
all 10130
imp 10131 89
* 1 10128
+ 10133 1088
= 438 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10132 10139
imp 10140 89
imp 1485 10141
imp 1086 10142
all 10143
all 10144
imp 10145 10021
imp 10146 89
imp 10147 89
imp 10126 10148
imp 10149 89
spec 10111 5 1622
mp 10126 1622 1622
= 594 2198
imp 10153 89
all 10154
imp 10155 89
* 2517 438
s 10157
= 1573 10158
imp 10159 89
all 10160
imp 10161 89
* 1 10158
+ 10163 1571
= 730 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10162 10169
imp 10170 89
imp 3242 10171
imp 10156 10172
* 949 730
s 10174
= 1662 10175
imp 10176 89
all 10177
imp 10178 89
* 1 10175
+ 10180 1660
= 1035 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10179 10186
imp 10187 89
imp 1342 10188
imp 2282 10189
all 10190
spec 10191 5 1622
spec 10173 1 10192
= 3474 1843
imp 10194 89
all 10195
imp 10196 89
imp 3494 2564
imp 3791 10198
spec 4006 730 4007
spec 10199 1030 10200
mp 1086 10201 1622
spec 117 730 1622
mp 10197 10202 10203
mp 1847 10193 10204
mp 1485 10205 1622
intro 10206
intro 10207
gen 10208
gen 10209
mp 10145 1622 10210
mp 10020 10211 1622
intro 10212
mp 10147 10152 10213
intro 10214
mp 10150 10151 10215
intro 10216
mp 10113 10114 10217
intro 10218
mp 9999 1622 10219
* 1851 17
s 10221
= 948 10222
imp 10223 89
all 10224
imp 10225 89
* 1 10222
+ 10227 946
= 127 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10226 10233
imp 10234 89
= 573 10222
imp 10236 89
all 10237
imp 10238 89
+ 10227 142
= 127 10240
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10239 10245
imp 10246 89
* 2209 127
s 10248
= 3550 10249
imp 10250 89
all 10251
imp 10252 89
* 1 10249
+ 10254 438
= 142 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10253 10260
imp 10261 89
= 7 10249
imp 10263 89
all 10264
imp 10265 89
+ 10254 5
= 142 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10266 10272
imp 10273 89
imp 10274 4447
imp 10262 10275
* 2262 142
s 10277
= 184 10278
imp 10279 89
all 10280
imp 10281 89
* 1 10278
+ 10283 17
= 438 10284
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 10282 10289
imp 10290 89
= 7 10278
imp 10292 89
all 10293
imp 10294 89
+ 10283 5
= 438 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10295 10301
imp 10302 89
imp 10303 119
imp 10291 10304
all 10305
imp 3242 119
imp 3230 10307
all 10308
all 10309
= 1035 898
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
imp 896 10315
imp 10316 89
= 1035 910
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 909 10322
imp 10323 89
imp 10324 119
imp 10317 10325
all 10326
all 10327
all 10328
spec 923 17 1622
spec 10329 5 10330
spec 10310 572 10331
spec 10306 127 10332
spec 10276 1916 10333
mp 10247 10334 1622
= 3550 574
imp 10336 89
all 10337
imp 10338 89
= 3745 1030
imp 10340 89
all 10341
imp 10342 89
* 1030 127
s 10344
= 7 10345
imp 10346 89
all 10347
imp 10348 89
* 1 10345
+ 10350 5
= 142 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10349 10356
imp 10357 89
= 1038 10249
imp 10359 89
all 10360
imp 10361 89
+ 10254 1036
= 142 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10362 10368
imp 10369 89
imp 10358 10370
imp 10343 10371
imp 1847 10142
all 10373
spec 10374 142 1622
spec 10372 1 10375
spec 107 572 1622
mp 10339 10376 10377
mp 10020 10378 1622
mp 10235 10335 10379
mp 10000 10220 10380
intro 10381
mp 10003 10067 10382
intro 10383
mp 10066 1622 10384
intro 10385
gen 10386
mp 10022 10029 10387
intro 10388
dne 10389
intro 10390
mp 1070 1622 1622
intro 10392
intro 10393
mp 1072 1622 10394
intro 10395
dne 10396
mp 1070 10391 10397
intro 10398
mp 1054 1622 1622
intro 10400
intro 10401
mp 1072 1622 10402
intro 10403
dne 10404
mp 1054 10399 10405
intro 10406
mp 1073 1622 1622
intro 10408
intro 10409
mp 1075 1622 10410
intro 10411
dne 10412
mp 1073 10407 10413
intro 10414
mp 1075 1622 3132
intro 10416
dne 10417
mp 941 10415 10418
intro 10419
mp 1076 10420 1622
mp 10006 1622 10421
intro 10422
gen 10423
mp 1078 1622 10424
intro 10425
dne 10426
mp 9972 1622 10427
intro 10428
gen 10429
mp 1081 1622 10430
intro 10431
dne 10432
intro 10433
gen 10434
gen 10435
gen 10436
mp 1145 9965 10437
intro 10438
imp 885 89
all 10440
+ 1294 5
= 10442 17
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 909 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
* 208 5
spec 294 10453 1622
spec 10452 17 10454
imp 917 89
all 10456
imp 10457 89
spec 10456 1 1622
= 10442 438
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 909 10464
imp 10465 89
imp 10466 917
* 1228 1
+ 10468 5
= 10469 730
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 2240 10474
imp 10475 89
imp 10476 2249
all 10477
= 878 1035
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 867 10483
imp 10484 89
= 1035 869
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 867 10490
imp 10491 89
imp 10485 10492
all 10493
all 10494
spec 1022 127 1622
spec 10495 17 10496
spec 10478 5 10497
spec 10467 1 10498
mp 885 10499 1622
mp 876 10459 10500
intro 10501
mp 10458 1622 10502
intro 10503
gen 10504
mp 10441 10455 10505
intro 10506
dne 10507
gen 10508
gen 10509
gen 10510
mp 1029 10439 10511
intro 10512
mp 867 1622 1622
intro 10514
intro 10515
mp 884 1622 10516
intro 10517
dne 10518
mp 867 1622 10519
mp 882 1622 1622
intro 10521
intro 10522
mp 884 1622 10523
intro 10524
dne 10525
spec 900 1 1622
= 438 1
+ 4728 17
= 10529 42
= 1294 897
spec 66 863 1622
spec 10531 1 10532
refl 878
law 10534
subst 10530 877 868 10533 10535
= 1 10529
subst 10537 878 142 1622 10535
subst 10528 878 869 10536 10538
mp 870 10527 10539
intro 10540
mp 902 1622 10541
intro 10542
gen 10543
mp 881 10526 10544
intro 10545
dne 10546
mp 873 10520 10547
intro 10548
intro 10549
gen 10550
gen 10551
gen 10552
gen 10553
mp 1023 10513 10554
intro 10555
spec 1015 1 1622
spec 1014 51 10557
mp 781 10558 1622
spec 97 1 1622
mp 97 10559 10560
intro 10561
gen 10562
mp 1018 10556 10563
intro 10564
imp 339 89
imp 1189 615
imp 136 10567
spec 229 5 1622
spec 10568 1 10569
imp 207 136
imp 411 10571
spec 1005 5 1622
spec 10572 1 10573
mp 434 10574 1622
mp 207 10575 1622
mp 123 10570 10576
spec 1005 1 1622
spec 1004 5 10578
mp 254 10579 1622
mp 10566 10580 1622
mp 219 10577 10581
mp 119 1622 10582
intro 10583
subst 340 5 0 1622 1933
subst 119 0 5 10585 1622
intro 10586
= 48 17
imp 10588 89
all 10589
imp 10590 89
spec 1011 5 1622
subst 373 1 0 1622 1622
mp 10591 10592 10593
mp 339 10587 10594
subst 1812 1 5 10595 1832
mp 119 1622 10596
intro 10597
mp 207 10584 10598
intro 10599
dne 10600
mp 119 1622 10601
intro 10602
subst 1812 1 0 1622 1832
subst 615 0 1 10604 1622
intro 10605
spec 1011 1 1622
subst 254 5 0 1622 1622
mp 1010 10607 10608
mp 206 10606 10609
mp 119 1622 10610
intro 10611
mp 10566 10603 10612
intro 10613
dne 10614
intro 10615
intro 10616
gen 10617
gen 10618
mp 1016 10565 10619
intro 10620
spec 49 1 1622
* 0 5
= 1 10623
refl 48
law 10625
subst 10624 48 5 1622 10626
subst 615 48 0 10622 10627
mp 339 1622 10628
intro 10629
gen 10630
mp 1009 1622 10631
intro 10632
dne 10633
intro 10634
gen 10635
mp 1012 10621 10636
intro 10637
+ 163 1
= 10639 17
imp 10640 89
all 10641
imp 10642 89
= 128 163
imp 10644 89
all 10645
imp 10646 89
= 143 161
imp 10648 89
all 10649
imp 10650 89
= 162 5
imp 10652 89
all 10653
imp 10654 89
imp 10655 1375
imp 10651 10656
spec 3729 70 3730
spec 10657 5 10658
= 143 472
imp 10660 89
all 10661
imp 10662 89
imp 269 10663
spec 1001 17 1622
spec 10664 1 10665
= 0 1
imp 10667 89
imp 10668 269
imp 112 10669
spec 225 0 1622
spec 10670 1 10671
mp 112 10672 6981
refl 0
law 10674
subst 206 0 1 1622 10675
mp 206 1622 10676
intro 10677
mp 10668 10673 10678
mp 269 10666 10679
mp 10647 10659 10680
= 163 1
imp 10682 10655
spec 125 70 1622
spec 10683 5 10684
mp 431 10685 1622
mp 10643 10681 10686
intro 10687
* 17 0
mul0 17
law 10690
= 163 321
refl 70
law 10693
subst 10692 1 0 1622 10694
subst 10682 10689 0 10691 10695
= 1 163
subst 10697 70 5 1622 10694
subst 615 70 0 10696 10698
mp 339 1622 10699
intro 10700
mp 207 10688 10701
mp 132 1622 10702
intro 10703
gen 10704
mp 433 1622 10705
intro 10706
dne 10707
intro 10708
intro 10709
gen 10710
gen 10711
mp 1006 10638 10712
intro 10713
+ 5341 1
= 10715 69
imp 10716 89
all 10717
imp 10718 89
= 25 5341
imp 10720 89
all 10721
imp 10722 89
= 128 6185
imp 10724 89
all 10725
imp 10726 89
+ 6185 1
= 10728 5
imp 10729 89
all 10730
imp 10731 89
imp 10732 136
imp 10727 10733
spec 4794 5338 4795
spec 10734 59 10735
= 5 5338
imp 615 136
spec 125 5 1622
spec 10738 5338 10739
= 1 5341
refl 5338
law 10742
subst 10741 5338 5 5364 10743
mp 10737 10740 10744
mp 10723 10736 10745
= 10728 163
imp 10747 89
all 10748
imp 10749 89
imp 269 10750
imp 7021 10751
= 162 472
imp 10753 89
all 10754
imp 10755 89
imp 123 10756
imp 4844 10757
all 10758
= 3447 127
imp 10760 89
all 10761
imp 10762 89
+ 2005 1
= 10764 163
imp 10765 89
all 10766
imp 10767 89
imp 123 10768
imp 10763 10769
all 10770
all 10771
spec 172 5 1622
spec 10772 5 10773
spec 10759 51 10774
spec 10752 1 10775
mp 3943 10776 3945
mp 269 10777 1622
mp 10719 10746 10778
intro 10779
gen 10780
gen 10781
mp 1002 10714 10782
intro 10783
= 5 51
= 17 51
= 573 2473
imp 10787 89
all 10788
imp 10789 89
+ 2478 142
= 127 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10790 10796
imp 10797 89
= 127 1
imp 2486 10799
imp 10798 10800
= 184 2435
imp 10802 89
all 10803
imp 10804 89
+ 2440 17
= 142 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
= 7 2435
imp 10814 89
all 10815
imp 10816 89
+ 2440 5
= 142 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10817 10823
imp 10824 89
imp 10825 119
imp 10813 10826
all 10827
= 730 898
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 896 10833
imp 10834 89
= 730 910
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 909 10840
imp 10841 89
imp 10842 119
imp 10835 10843
all 10844
all 10845
all 10846
spec 923 5 1622
spec 10847 1 10848
spec 921 0 10849
spec 10828 17 10850
spec 10801 51 10851
mp 980 10852 1622
mp 941 10853 1622
intro 10854
mp 980 1622 1622
intro 10856
intro 10857
mp 982 1622 10858
intro 10859
dne 10860
mp 980 10855 10861
intro 10862
mp 968 1622 1622
intro 10864
intro 10865
mp 982 1622 10866
intro 10867
dne 10868
mp 968 10863 10869
intro 10870
mp 983 1622 1622
intro 10872
intro 10873
mp 985 1622 10874
intro 10875
dne 10876
mp 983 10871 10877
intro 10878
mp 985 1622 3132
intro 10880
dne 10881
mp 941 10879 10882
intro 10883
mp 986 10884 1622
mp 10786 1622 10885
intro 10886
gen 10887
mp 988 1622 10888
intro 10889
dne 10890
mp 10785 1622 10891
intro 10892
gen 10893
mp 991 1622 10894
intro 10895
dne 10896
intro 10897
gen 10898
gen 10899
mp 995 10784 10900
intro 10901
+ 1294 17
= 10903 438
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 896 10908
imp 10909 89
+ 4905 127
= 10911 730
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 4709 10916
imp 10917 89
= 7 4063
imp 10919 89
all 10920
imp 10921 89
+ 4905 5
= 10923 730
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10922 10928
imp 10929 89
imp 10930 615
imp 10918 10931
+ 4917 17
= 10933 1035
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 4098 10938
imp 10939 89
= 7 4094
imp 10941 89
all 10942
imp 10943 89
+ 4917 5
= 10945 1035
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10944 10950
imp 10951 89
imp 10952 119
imp 10940 10953
all 10954
= 841 1087
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 840 10960
imp 10961 89
= 283 1087
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 281 10967
imp 10968 89
imp 10969 119
imp 10962 10970
all 10971
all 10972
spec 860 142 1622
spec 10973 862 10974
spec 10955 5 10975
spec 10932 1 10976
+ 4068 5
= 730 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10922 10983
imp 10984 89
imp 10985 10930
+ 4939 5
= 10987 1035
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 1333 10992
imp 10993 89
imp 1342 10994
all 10995
= 1087 869
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 867 11001
imp 11002 89
= 878 1087
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 867 11008
imp 11009 89
imp 11003 11010
all 11011
all 11012
spec 889 142 1622
spec 11013 127 11014
spec 10996 17 11015
spec 10986 5 11016
mp 905 11017 1622
mp 10910 10977 11018
spec 10986 1 11016
mp 917 11020 1622
mp 10466 11019 11021
intro 11022
intro 11023
gen 11024
gen 11025
gen 11026
gen 11027
gen 11028
mp 924 10902 11029
intro 11030
mp 875 1622 10516
intro 11032
dne 11033
mp 867 1622 11034
spec 10905 1 1622
= 10529 1
subst 11037 869 142 4650 10536
mp 879 11036 11038
intro 11039
mp 10907 1622 11040
intro 11041
gen 11042
mp 872 4640 11043
intro 11044
dne 11045
mp 882 11035 11046
intro 11047
intro 11048
gen 11049
gen 11050
gen 11051
gen 11052
mp 890 11031 11053
intro 11054
imp 584 89
all 11056
= 127 17
+ 579 17
= 580 11059
= 5290 3736
= 142 127
imp 11061 11062
= 5519 13
= 438 5
imp 11064 11065
all 11066
spec 46 127 1622
spec 11067 17 11068
spec 11063 579 11069
+ 8596 142
= 11071 1
= 730 1
+ 8117 127
+ 8596 127
= 11074 11075
= 594 574
imp 11077 89
all 11078
imp 11079 89
= 573 1030
imp 11081 89
all 11082
imp 11083 89
+ 1107 127
= 11085 730
+ 8117 142
= 11087 730
imp 11088 219
imp 11086 11089
imp 11084 11090
= 3550 1843
imp 11092 89
all 11093
imp 11094 89
+ 1631 142
= 11096 1035
* 1030 1
+ 11098 438
= 11099 1035
imp 11100 219
imp 11097 11101
imp 11095 11102
all 11103
= 3745 2198
imp 11105 89
all 11106
imp 11107 89
+ 3746 438
= 11109 1087
* 1843 1
+ 11111 17
= 11112 1087
imp 11113 219
imp 11110 11114
imp 11108 11115
all 11116
all 11117
= 573 2278
imp 11119 89
all 11120
imp 11121 89
+ 10033 127
= 11123 1461
* 2198 1
+ 11125 17
= 11126 1461
imp 11127 219
imp 11124 11128
imp 11122 11129
all 11130
all 11131
all 11132
= 580 1659
= 583 1659
imp 11135 219
imp 11134 11136
imp 578 11137
all 11138
all 11139
all 11140
all 11141
spec 592 438 1622
spec 11142 142 11143
spec 11133 17 11144
spec 11118 127 11145
spec 11104 1 11146
spec 11091 5 11147
mp 11080 11148 1622
mp 584 11149 1622
mp 581 11150 1622
mp 123 10570 11151
= 3550 1030
imp 11153 89
all 11154
imp 11155 89
= 11071 730
= 11074 730
imp 11158 1189
imp 11157 11159
imp 11156 11160
= 3745 1843
imp 11162 89
all 11163
imp 11164 89
+ 1631 438
= 11166 1035
+ 11098 142
= 11168 1035
imp 11169 219
imp 11167 11170
imp 11165 11171
all 11172
= 2879 2198
imp 11174 89
all 11175
imp 11176 89
+ 3746 730
= 11178 1087
imp 11179 11114
imp 11177 11180
all 11181
all 11182
spec 11133 127 11144
spec 11183 17 11184
spec 11173 5 11185
spec 11161 1 11186
mp 578 11187 1622
mp 581 11188 1622
mp 584 11189 1622
mp 219 11152 11190
subst 340 5 1 11191 1933
subst 1812 1 5 11192 1832
refl 11059
law 11194
subst 11076 5 1 11193 11195
= 1 11085
refl 583
law 11198
subst 11197 583 438 1622 11199
subst 11073 583 11059 11196 11200
subst 11072 438 11059 11201 1622
mp 11060 11070 11202
mp 11058 1622 11203
intro 11204
gen 11205
mp 11057 1622 11206
intro 11207
dne 11208
mp 37 1622 11209
intro 11210
gen 11211
mp 844 1622 11212
intro 11213
dne 11214
intro 11215
mp 852 1622 1622
intro 11217
intro 11218
mp 854 1622 11219
intro 11220
dne 11221
mp 852 11216 11222
intro 11223
mp 281 1622 1622
intro 11225
intro 11226
mp 854 1622 11227
intro 11228
dne 11229
mp 281 11224 11230
intro 11231
mp 855 11232 1622
intro 11233
mp 845 1622 1622
intro 11235
intro 11236
mp 847 1622 11237
intro 11238
dne 11239
mp 845 11234 11240
intro 11241
mp 840 1622 1622
intro 11243
intro 11244
mp 847 1622 11245
intro 11246
dne 11247
mp 840 11242 11248
intro 11249
mp 848 11250 1622
intro 11251
intro 11252
gen 11253
gen 11254
gen 11255
gen 11256
mp 861 11055 11257
intro 11258
= 441 5
imp 11260 89
all 11261
imp 11262 89
imp 11263 434
imp 2025 11264
spec 705 1 1622
spec 704 127 11266
spec 11265 17 11267
mp 377 11268 1622
mp 499 11269 1622
mp 373 2052 11270
mp 254 11271 1622
intro 11272
intro 11273
gen 11274
intro 11275
intro 11276
gen 11277
gen 11278
gen 11279
mp 836 11259 11280
intro 11281
imp 758 254
imp 254 758
imp 11284 89
imp 11283 11285
= 59 5999
imp 11287 89
all 11288
imp 11289 89
imp 11290 373
imp 373 11290
imp 11292 89
imp 11291 11293
imp 11294 89
imp 1994 11295
= 59 161
imp 11297 89
all 11298
imp 11299 89
imp 11300 377
imp 377 11300
imp 11302 89
imp 11301 11303
imp 11304 89
imp 804 11305
all 11306
spec 816 5 1622
spec 11307 17 11308
spec 11296 1 11309
mp 820 11310 1622
mp 11283 1622 1622
intro 11312
intro 11313
mp 11286 11311 11314
intro 11315
dne 11316
subst 434 69 5997 7599 1622
mp 758 11317 11318
intro 11319
mp 821 1622 11320
= 1 541
refl 69
law 11323
subst 11322 69 5997 7599 11324
spec 9637 17 9639
mp 254 11326 1622
subst 434 5997 69 11325 11327
intro 11328
mp 822 11321 11329
intro 11330
intro 11331
gen 11332
gen 11333
gen 11334
mp 829 11282 11335
intro 11336
= 59 163
imp 11338 89
all 11339
imp 11340 89
imp 373 781
imp 254 11342
all 11343
imp 11344 89
imp 777 11345
imp 11346 89
imp 11347 89
imp 97 11348
imp 11349 89
= 55 127
imp 11351 89
all 11352
imp 11353 89
imp 377 781
imp 373 11355
all 11356
imp 11357 89
imp 11354 11358
imp 11359 89
imp 11360 89
imp 777 11361
imp 11362 89
* 142 51
= 59 11364
imp 11365 89
all 11366
imp 11367 89
imp 1998 11368
imp 11300 11369
imp 11363 11370
= 55 142
imp 11372 89
all 11373
imp 11374 89
imp 512 781
imp 377 11376
all 11377
imp 11378 89
imp 11375 11379
imp 11380 89
imp 11381 89
imp 11354 11382
imp 11383 89
= 59 5341
imp 11385 89
all 11386
imp 11387 89
imp 753 11388
imp 758 11389
imp 11384 11390
all 11391
imp 734 377
imp 512 11393
all 11394
imp 11395 89
imp 725 11396
imp 11397 89
imp 11398 89
imp 729 11399
imp 11400 89
imp 748 758
imp 753 11402
imp 11401 11403
all 11404
all 11405
spec 765 1 1622
spec 764 5 11407
spec 11406 51 11408
spec 11392 17 11409
spec 11371 1 11410
spec 792 1 1622
spec 791 5 11412
mp 804 11413 1622
mp 11350 11411 11414
= 2080 70
spec 11339 17 1622
subst 10697 70 2080 7450 10694
mp 11416 11417 11418
intro 11419
mp 11341 11415 11420
mp 808 11421 1622
subst 434 5341 17 6188 11422
intro 11423
mp 809 1622 11424
= 70 142
imp 11426 89
all 11427
imp 11428 89
= 70 472
imp 11430 89
all 11431
imp 11432 89
imp 11429 11433
spec 799 17 9638
spec 11434 5 11435
mp 373 11436 1622
intro 11437
mp 810 11425 11438
intro 11439
intro 11440
gen 11441
gen 11442
gen 11443
mp 817 11337 11444
intro 11445
= 474 541
imp 11447 89
all 11448
imp 11449 89
* 127 64
= 11451 69
spec 11448 64 1622
* 142 5997
= 11454 1
* 321 5
* 472 17
= 11457 2080
refl 11456
law 11459
subst 11458 321 17 1622 11460
= 1 11457
spec 6703 1 6704
spec 6230 5 11463
subst 11462 11456 11451 11464 11460
subst 11455 11456 69 11461 11465
mp 11452 11453 11466
intro 11467
mp 11450 1622 11468
intro 11469
gen 11470
mp 402 1622 11471
intro 11472
dne 11473
intro 11474
gen 11475
gen 11476
gen 11477
mp 801 11446 11478
intro 11479
spec 97 5 1622
mp 777 1622 11481
mp 97 1622 10560
spec 768 1 1622
spec 767 51 11484
mp 770 11485 2054
intro 11486
intro 11487
gen 11488
mp 784 11483 11489
intro 11490
mp 787 11482 11491
intro 11492
intro 11493
gen 11494
gen 11495
mp 793 11480 11496
intro 11497
spec 92 5 1622
subst 411 5 1 1622 11499
intro 11500
gen 11501
gen 11502
mp 769 11498 11503
intro 11504
= 59 2082
imp 11506 89
all 11507
imp 11508 89
= 59 1511
imp 11510 89
all 11511
imp 11512 89
* 142 1035
= 59 11514
imp 11515 89
all 11516
imp 11517 89
= 59 2171
imp 11519 89
all 11520
imp 11521 89
imp 11522 254
imp 11518 11523
all 11524
imp 11525 89
imp 11513 11526
imp 11527 89
imp 11528 89
imp 11509 11529
imp 11530 89
imp 11531 89
all 11532
* 438 1087
= 59 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 378
all 11539
imp 11540 89
imp 254 11541
imp 11542 89
imp 11543 89
imp 11518 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
spec 700 6491 1622
spec 11549 5974 11550
= 70 5999
imp 11552 89
all 11553
imp 11554 89
= 321 1511
imp 11556 89
all 11557
imp 11558 89
= 321 2082
imp 11560 89
all 11561
imp 11562 89
mp 11528 1622 1622
intro 11564
intro 11565
mp 11530 1622 11566
intro 11567
dne 11568
mp 11525 1622 1622
intro 11570
intro 11571
mp 11527 11569 11572
intro 11573
dne 11574
spec 11524 17 11575
= 744 744
spec 11561 438 1622
refl 744
law 11579
mp 11577 11578 11580
intro 11581
mp 11563 11576 11582
= 749 749
spec 11557 142 1622
refl 749
law 11586
mp 11584 11585 11587
intro 11588
mp 11559 11583 11589
= 321 5168
imp 11591 89
all 11592
imp 11593 89
= 70 5168
imp 11595 89
all 11596
imp 11597 89
= 474 5
imp 11599 89
all 11600
imp 11601 89
imp 411 11602
imp 499 11603
= 441 17
imp 11605 89
all 11606
imp 11607 89
imp 434 11263
imp 11608 11609
all 11610
spec 705 17 1622
spec 11611 5 11612
spec 11604 5999 11613
= 321 2171
imp 11615 89
all 11616
imp 11617 89
= 321 11514
imp 11619 89
all 11620
imp 11621 89
= 59 2206
imp 11623 89
all 11624
imp 11625 89
imp 11626 373
imp 11538 11627
= 70 2171
imp 11629 89
all 11630
imp 11631 89
all 11628
imp 11633 89
imp 11632 11634
= 70 11514
imp 11636 89
all 11637
imp 11638 89
imp 11635 89
imp 11640 89
imp 11639 11641
mp 11640 1622 1622
intro 11643
intro 11644
mp 11642 1622 11645
intro 11646
dne 11647
mp 11633 1622 1622
intro 11649
intro 11650
mp 11635 11648 11651
intro 11652
dne 11653
spec 11628 17 11654
mp 11622 11655 1622
mp 11618 11656 1622
mp 403 11614 11657
= 59 5185
imp 11659 89
all 11660
imp 11661 89
* 2005 1
= 11663 439
imp 11664 89
all 11665
imp 11666 89
imp 434 11667
* 730 17
* 11669 1
= 11670 5823
imp 11671 89
all 11672
imp 11673 89
imp 434 11674
all 11675
spec 714 127 1622
spec 11676 1 11677
spec 11668 142 11678
imp 1759 734
imp 1769 11680
= 441 730
imp 11682 89
all 11683
imp 11684 89
all 11681
imp 11686 89
imp 11685 11687
= 441 1035
imp 11689 89
all 11690
imp 11691 89
imp 11688 89
imp 11693 89
imp 11692 11694
mp 11693 1622 1622
intro 11696
intro 11697
mp 11695 1622 11698
intro 11699
dne 11700
mp 11686 1622 1622
intro 11702
intro 11703
mp 11688 11701 11704
intro 11705
dne 11706
spec 11681 1 11707
= 6228 11514
imp 11709 89
all 11710
imp 11711 89
imp 652 89
= 142 0
imp 11714 89
imp 11667 434
imp 11715 11716
= 438 0
imp 11718 89
imp 11674 434
imp 11719 11720
all 11721
spec 720 127 1622
spec 11722 1 11723
spec 11717 730 11724
mp 11713 11725 1622
= 1 472
refl 321
law 11728
subst 11727 321 5 1622 11729
mp 11639 1622 1622
intro 11731
intro 11732
mp 11642 1622 11733
intro 11734
dne 11735
subst 11538 5 321 11730 11736
mp 11712 11726 11737
mp 1759 11708 11738
= 6228 2171
imp 11740 89
all 11741
imp 11742 89
spec 11717 438 11724
mp 11713 11744 1622
mp 11632 1622 1622
intro 11746
intro 11747
mp 11635 11648 11748
intro 11749
dne 11750
subst 11626 5 321 11730 11751
mp 11743 11745 11752
mp 734 11739 11753
mp 512 11679 11754
subst 11662 321 5 1622 11755
mp 11598 11658 11756
mp 11594 1622 11757
intro 11758
gen 11759
mp 410 11590 11760
intro 11761
dne 11762
mp 11555 1622 11763
intro 11764
gen 11765
mp 11533 11551 11766
intro 11767
dne 11768
mp 758 1622 11769
intro 11770
= 1 754
= 1134 0
spec 49 17 1622
subst 11773 0 5 10585 11774
refl 5997
law 11776
subst 11772 5997 0 11775 11777
spec 102 1 1622
subst 434 0 5997 11778 11779
mp 758 1622 11780
intro 11781
mp 10566 11771 11782
intro 11783
dne 11784
intro 11785
intro 11786
intro 11787
gen 11788
gen 11789
gen 11790
gen 11791
gen 11792
mp 766 11505 11793
intro 11794
spec 401 1 1622
= 142 208
imp 11797 89
all 11798
spec 213 127 1622
mp 11713 11800 1622
= 163 17
* 163 208
= 11803 235
* 161 208
* 127 208
= 11805 11806
= 161 127
imp 11807 11808
* 438 127
* 11810 208
= 11811 236
= 11810 5
imp 11812 11813
all 11814
spec 244 163 1622
spec 11815 17 11816
spec 11809 1 11817
= 8267 321
* 161 438
= 11820 1
* 599 5
* 438 142
* 11823 17
= 11824 1
spec 5852 17 5853
subst 11825 161 749 11826 1622
= 1 11824
* 5168 17
= 11829 1
* 127 6491
* 142 744
= 11832 1
* 5974 142
spec 8257 142 8258
* 163 142
= 11820 1916
refl 11836
law 11838
subst 11837 163 5974 6728 11839
= 1 11820
spec 8269 142 8270
subst 11841 11836 11831 11842 11839
subst 11833 11836 11834 11840 11843
subst 11833 11834 6000 11835 11844
* 127 472
* 142 2005
= 11847 474
spec 5852 5 5853
refl 11846
law 11850
subst 11848 472 6491 11849 11851
= 5820 5872
spec 6703 142 6704
spec 11853 5 11854
subst 11830 11846 11831 11852 11855
subst 11830 11831 6000 11845 11856
= 11824 2080
spec 5852 127 5853
refl 11822
law 11860
subst 11858 599 5999 11859 11861
subst 11825 7483 6000 11857 11862
subst 11828 11822 6000 11863 11861
subst 11821 11834 6000 11835 11840
subst 11821 6000 11822 11864 11865
subst 11821 11822 749 11827 11866
subst 11819 142 208 1622 11867
mp 11804 11818 11868
mp 11802 1622 11869
intro 11870
gen 11871
mp 11799 11801 11872
intro 11873
dne 11874
mp 431 11796 11875
intro 11876
mp 403 1622 11877
intro 11878
gen 11879
mp 710 1622 11880
intro 11881
dne 11882
intro 11883
intro 11884
gen 11885
gen 11886
gen 11887
mp 721 11795 11888
intro 11889
= 6700 161
imp 11891 89
all 11892
imp 11893 89
spec 11892 1 1622
= 11822 1
* 142 163
= 11897 474
refl 7739
law 11899
subst 11898 70 5 1622 11900
= 1 11897
= 11897 1
* 127 2080
* 142 5974
= 11905 1
* 1 541
* 5 599
= 11908 59
refl 11907
law 11910
subst 11909 541 754 6393 11911
* 1134 17
spec 6715 17 6716
* 321 17
* 472 127
= 11916 1134
refl 11915
law 11918
subst 11917 321 1134 6883 11919
= 1 11916
spec 6230 17 11463
subst 11921 11915 11904 11922 11919
subst 11906 11915 11913 11920 11923
subst 11906 11913 11907 11914 11924
subst 11906 11907 5976 11912 11925
subst 11898 70 2080 7450 11900
subst 11903 11904 5976 11926 11927
subst 11902 7739 5976 11928 11900
= 7483 1
* 17 1134
= 11831 1
* 2080 127
spec 7442 127 7443
* 70 127
= 11836 1879
refl 11935
law 11937
subst 11936 70 2080 7450 11938
= 1 11836
spec 7425 127 7455
subst 11940 11935 11931 11941 11938
subst 11932 11935 11933 11939 11942
subst 11932 11933 5976 11934 11943
= 11846 321
refl 7463
law 11946
subst 11945 321 1134 6883 11947
spec 6227 1 6233
subst 11930 7463 11931 11948 11949
subst 11930 11931 5976 11944 11950
= 11822 64
refl 707
law 11953
subst 11952 541 754 6393 11954
subst 11896 6319 5976 11951 11955
subst 11896 5976 7739 11929 11956
subst 11896 7739 163 11901 11957
mp 708 11895 11958
intro 11959
mp 11894 1622 11960
intro 11961
gen 11962
mp 433 1622 11963
intro 11964
dne 11965
intro 11966
gen 11967
gen 11968
gen 11969
mp 715 11890 11970
intro 11971
= 474 17
imp 11973 89
all 11974
imp 11975 89
= 441 127
imp 11977 89
all 11978
imp 11979 89
= 6229 17
spec 11978 59 1622
* 438 69
= 11983 1
* 2005 5
= 11985 1
= 11985 64
refl 6228
law 11988
subst 11987 472 127 1622 11989
subst 11986 321 17 1622 11990
= 1 11985
* 438 70
= 11663 11993
spec 5865 5 5866
spec 11994 1 11995
subst 11992 6228 6229 11996 11989
subst 11984 6228 17 11991 11997
mp 11981 11982 11998
intro 11999
mp 11980 1622 12000
intro 12001
gen 12002
mp 402 1622 12003
intro 12004
dne 12005
mp 11976 1622 12006
intro 12007
gen 12008
mp 402 1622 12009
intro 12010
dne 12011
intro 12012
intro 12013
gen 12014
gen 12015
gen 12016
mp 706 11972 12017
intro 12018
imp 512 378
all 12020
imp 12021 89
imp 254 12022
imp 12023 89
imp 12024 89
imp 377 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 7021 12030
imp 4781 695
all 12032
spec 698 5 1622
spec 12033 5 12034
spec 12031 1 12035
mp 3943 12036 3945
gen 12037
gen 12038
mp 701 12019 12039
intro 12040
= 25 277
imp 12042 89
all 12043
imp 12044 89
imp 12045 695
all 12046
all 12047
imp 698 12048
all 12049
= 25 0
imp 12051 89
all 12052
imp 12053 89
imp 12054 695
all 12055
all 12056
ind 698
imp 373 255
all 12059
imp 12060 89
imp 92 12061
imp 12062 89
imp 12063 89
imp 254 12064
imp 12065 89
spec 693 1 1622
= 70 17
imp 12068 89
all 12069
imp 12070 89
imp 373 373
imp 254 12072
all 12073
imp 12074 89
imp 12071 12075
imp 12076 89
imp 12077 89
imp 434 12078
imp 12079 89
spec 249 5 1622
mp 12054 12081 1622
subst 340 5 0 12082 1933
spec 263 1 1622
subst 12080 0 5 12083 12084
mp 12066 12067 12085
intro 12086
intro 12087
gen 12088
gen 12089
mp 12057 12058 12090
imp 314 1812
= 322 17
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
imp 299 12097
imp 12098 89
imp 320 12099
imp 12100 89
imp 12092 12101
imp 12102 89
imp 12103 89
all 12104
spec 365 1 1622
spec 364 5 12106
imp 682 89
all 12108
imp 12109 89
imp 529 89
all 12111
imp 4219 695
imp 4353 695
all 12114
spec 12115 1 1622
spec 12113 17 12116
spec 367 127 7206
= 128 572
imp 12119 89
all 12120
imp 12121 89
spec 7909 277 7910
mp 12100 1622 1622
intro 12124
intro 12125
mp 12102 1622 12126
intro 12127
dne 12128
= 0 17
imp 12130 89
= 2 127
imp 12132 89
all 12133
imp 12134 89
spec 10670 17 10671
spec 112 17 1622
mp 12135 12136 12137
subst 206 0 17 1622 10675
mp 314 1622 12139
intro 12140
mp 12131 12138 12141
mp 320 12129 12142
mp 299 1622 1622
intro 12144
intro 12145
mp 12098 12143 12146
intro 12147
dne 12148
mp 299 12123 12149
mp 12122 12150 1622
mp 6999 12118 12151
mp 1223 12117 12152
imp 734 513
all 12154
imp 12155 89
imp 377 12156
imp 12157 89
imp 12158 89
imp 512 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
spec 12162 1 1622
= 17 127
imp 11714 12166
+ 441 127
= 12168 142
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 598 12173
imp 12174 89
imp 4089 12175
imp 12176 89
imp 12167 12177
imp 12178 89
imp 734 254
imp 377 12180
all 12181
imp 12182 89
imp 512 12183
imp 12184 89
imp 12185 89
imp 373 12186
imp 12187 89
imp 12188 12161
imp 12179 12189
= 5 142
imp 11718 12191
+ 5829 17
= 12193 438
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 1422 12198
imp 12199 89
imp 4138 12200
imp 12201 89
imp 12192 12202
imp 12203 89
imp 1759 254
imp 373 12205
all 12206
imp 12207 89
imp 734 12208
imp 12209 89
imp 12210 89
imp 254 12211
imp 12212 89
imp 1759 12180
all 12214
imp 12215 89
imp 512 12216
imp 12217 89
imp 12218 89
imp 734 12219
imp 12220 89
imp 12213 12221
imp 12204 12222
all 12223
= 730 0
imp 12225 653
+ 8559 17
= 12227 127
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 1086 12232
imp 12233 89
imp 7054 12234
imp 12235 89
imp 12226 12236
imp 12237 89
imp 1769 254
imp 373 12239
all 12240
imp 12241 89
imp 1759 12242
imp 12243 89
imp 12244 89
imp 254 12245
imp 12246 89
imp 1769 387
all 12248
imp 12249 89
imp 373 12250
imp 12251 89
imp 12252 89
imp 1759 12253
imp 12254 89
imp 12247 12255
imp 12238 12256
all 12257
all 12258
spec 687 127 1622
spec 12259 17 12260
spec 12224 5 12261
spec 12190 1 12262
mp 674 12263 1622
mp 529 12264 1622
mp 682 12165 12265
intro 12266
mp 12164 1622 12267
intro 12268
gen 12269
mp 12112 12153 12270
intro 12271
dne 12272
mp 12110 1622 12273
intro 12274
gen 12275
mp 12105 12107 12276
intro 12277
dne 12278
mp 695 1622 12279
intro 12280
subst 12080 0 5 10585 12084
mp 12066 12067 12282
intro 12283
mp 695 1622 12284
intro 12285
mp 10566 12281 12286
intro 12287
dne 12288
intro 12289
gen 12290
gen 12291
intro 12292
gen 12293
mp 12050 12091 12294
mp 699 12041 12295
intro 12296
imp 512 12180
all 12298
imp 12299 89
imp 512 12300
imp 12301 89
imp 12302 89
imp 377 12303
imp 12304 89
imp 12305 12161
imp 734 378
all 12307
imp 12308 89
imp 254 12309
imp 12310 89
imp 12311 89
imp 512 12312
imp 12313 89
imp 373 12180
all 12315
imp 12316 89
imp 512 12317
imp 12318 89
imp 12319 89
imp 254 12320
imp 12321 89
imp 12314 12322
all 12323
spec 398 17 1622
spec 12324 127 12325
spec 12306 1 12326
+ 142 441
= 450 12328
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
+ 142 5823
+ 438 5829
= 12336 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12188 12305
imp 12344 12345
* 1035 5
+ 438 12347
+ 127 8559
= 12348 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 512 12205
all 12357
imp 12358 89
imp 734 12359
imp 12360 89
imp 12361 89
imp 377 12362
imp 12363 89
imp 12364 12213
imp 12356 12365
all 12366
+ 142 8570
+ 127 8592
= 12368 12369
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 377 12239
all 12377
imp 12378 89
imp 1759 12379
imp 12380 89
imp 12381 89
imp 373 12382
imp 12383 89
imp 12384 12247
imp 12376 12385
all 12386
all 12387
spec 534 127 1622
spec 12388 5 12389
spec 12367 17 12390
spec 12346 1 12391
imp 11714 315
+ 441 5
= 12394 142
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 608 12399
imp 12400 89
imp 4089 12401
imp 12402 89
imp 12393 12403
imp 12404 89
+ 17 5823
= 12406 12337
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12405 12413
imp 339 7164
= 350 438
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 349 12420
imp 12421 89
imp 345 12422
imp 12423 89
imp 12415 12424
imp 12425 89
+ 730 321
= 422 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12426 12434
all 12435
spec 650 17 1622
spec 12436 127 12437
spec 12414 5 12438
mp 674 12439 1622
mp 12335 12392 12440
mp 529 12441 1622
mp 521 12327 12442
intro 12443
intro 12444
gen 12445
gen 12446
gen 12447
gen 12448
mp 688 12297 12449
intro 12450
imp 314 206
= 10639 142
imp 12453 89
imp 540 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 320 12459
imp 12460 89
imp 12452 12461
imp 12462 89
imp 12463 89
all 12464
= 300 438
imp 12466 89
imp 299 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 345 12472
imp 12473 89
imp 559 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
spec 567 17 1622
spec 12479 5 12480
+ 438 474
= 473 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
spec 12487 1 1622
+ 5 70
+ 127 10689
= 12491 12492
spec 642 0 1622
= 422 1
+ 163 17
= 12496 1
* 127 0
+ 142 12498
= 1 12499
= 12499 1
= 12499 143
refl 12492
law 12503
subst 12502 10689 0 10691 12504
subst 12501 6351 127 6355 12505
subst 12500 12492 127 12506 12504
= 5 127
imp 314 12508
+ 321 17
= 12510 142
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 1478 12515
imp 12516 89
imp 320 12517
imp 12518 89
imp 12509 12519
imp 12520 89
imp 652 339
= 162 438
imp 12523 89
imp 608 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 658 12529
imp 12530 89
imp 12522 12531
imp 12532 89
imp 652 7164
+ 474 5
= 12535 438
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
imp 540 12540
imp 12541 89
imp 658 12542
imp 12543 89
imp 12534 12544
imp 12545 89
imp 12546 12453
imp 12533 12547
imp 11714 339
= 10764 730
imp 12550 89
imp 5078 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 4089 12556
imp 12557 89
imp 12549 12558
imp 12559 89
imp 11714 4647
= 12394 730
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 608 12566
imp 12567 89
imp 4089 12568
imp 12569 89
imp 12561 12570
imp 12571 89
imp 12572 610
imp 12560 12573
all 12574
= 542 1035
imp 12576 89
imp 540 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 320 12582
imp 12583 89
imp 536 12584
imp 12585 89
imp 314 4554
= 322 1035
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 299 12592
imp 12593 89
imp 320 12594
imp 12595 89
imp 12587 12596
imp 12597 89
= 300 730
imp 12598 12599
imp 12586 12600
all 12601
all 12602
spec 638 127 1622
spec 12603 17 12604
spec 12575 1 12605
spec 12548 5 12606
mp 12463 12607 1622
mp 12521 12608 1622
subst 12497 127 12492 12507 12609
+ 2080 5
= 1 12496
= 12496 42
refl 350
law 12614
subst 12613 70 2080 7450 12615
subst 12612 350 12611 12616 12615
+ 5 2080
spec 4651 2080 4652
= 422 25
refl 12491
law 12621
subst 12620 70 2080 7450 12622
subst 12495 12618 12611 12619 12623
subst 12495 12611 350 12617 12624
subst 12495 350 12492 12610 12625
mp 12493 12494 12626
intro 12627
mp 644 12490 12628
intro 12629
mp 12489 1622 12630
intro 12631
gen 12632
mp 12465 12481 12633
intro 12634
dne 12635
intro 12636
gen 12637
gen 12638
gen 12639
mp 651 12451 12640
intro 12641
imp 652 314
+ 599 1
= 12644 438
imp 12645 89
imp 608 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 658 12651
imp 12652 89
imp 12643 12653
imp 12654 89
imp 12546 546
imp 12655 12656
imp 658 12657
imp 12572 613
imp 12560 12659
imp 4089 12660
all 12661
imp 12599 89
imp 299 12663
imp 12664 89
imp 12598 12665
imp 12586 12666
imp 320 12667
all 12668
all 12669
spec 632 127 1622
spec 12670 17 12671
spec 12662 5 12672
spec 12658 1 12673
mp 320 12674 12142
mp 553 12675 1622
mp 333 12676 1622
mp 301 1622 1622
intro 12678
intro 12679
mp 303 12677 12680
intro 12681
dne 12682
mp 301 1622 12683
intro 12684
= 1282 1
mp 316 1622 1622
intro 12687
intro 12688
mp 332 1622 12689
intro 12690
dne 12691
mp 314 12692 1622
spec 3 1 1622
= 1282 13
= 541 1
spec 49 5 1622
= 541 2080
subst 12698 17 0 1622 11324
subst 12696 10623 0 12697 12699
refl 300
law 12701
subst 12695 69 0 12700 12702
subst 12686 2 1 12694 12703
subst 12686 1 127 12693 12704
mp 301 1622 12705
intro 12706
mp 716 12685 12707
intro 12708
dne 12709
intro 12710
intro 12711
gen 12712
gen 12713
gen 12714
gen 12715
mp 639 12642 12716
intro 12717
mp 550 1622 1622
intro 12719
intro 12720
mp 552 1622 12721
intro 12722
dne 12723
mp 320 12724 1622
= 1282 142
imp 12726 89
imp 662 12727
imp 12728 89
= 663 438
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 662 12734
imp 12735 89
imp 598 12731
imp 12737 89
+ 11823 1
= 12739 730
imp 12740 89
imp 5078 12741
imp 12742 89
imp 653 89
imp 10799 12744
+ 599 5
= 12746 438
imp 12747 89
imp 1327 12748
imp 12749 89
= 594 730
imp 12751 89
all 12752
imp 12753 89
+ 11823 17
= 12755 730
imp 12756 89
imp 12754 12757
imp 12758 89
+ 439 1
= 12760 730
imp 12761 89
imp 5078 12762
imp 12763 89
= 142 5
imp 12765 616
imp 12766 89
imp 12764 12767
imp 12759 12768
= 573 1035
imp 12770 89
all 12771
imp 12772 89
* 730 438
+ 12774 127
= 12775 1035
imp 12776 89
imp 12773 12777
imp 12778 89
= 7 1035
imp 12780 89
all 12781
imp 12782 89
+ 5823 1
= 12784 1035
imp 12785 89
imp 12783 12786
imp 12787 89
imp 10799 89
imp 11065 12789
imp 12790 89
imp 12788 12791
imp 12779 12792
all 12793
* 1035 730
+ 12795 17
= 12796 1087
imp 12797 89
imp 3791 12798
imp 12799 89
= 7 1087
imp 12801 89
all 12802
imp 12803 89
+ 12347 1
= 12805 1087
imp 12806 89
imp 12804 12807
imp 12808 89
= 730 5
imp 12810 616
imp 12811 89
imp 12809 12812
imp 12800 12813
all 12814
all 12815
* 1087 127
+ 12817 17
= 12818 1461
imp 12819 89
imp 2577 12820
imp 12821 89
= 7 1461
imp 12823 89
all 12824
imp 12825 89
+ 8570 1
= 12827 1461
imp 12828 89
imp 12826 12829
imp 12830 89
imp 12831 618
imp 12822 12832
all 12833
all 12834
all 12835
= 600 1659
imp 12837 89
imp 598 12838
imp 12839 89
= 609 1659
imp 12841 89
imp 608 12842
imp 12843 89
imp 12844 618
imp 12840 12845
all 12846
all 12847
all 12848
all 12849
spec 625 438 1622
spec 12850 142 12851
spec 12836 127 12852
spec 12816 5 12853
spec 12794 1 12854
spec 12769 17 12855
mp 12750 12856 1622
mp 12738 12857 1622
mp 653 1622 1622
intro 12859
intro 12860
mp 12745 12858 12861
intro 12862
dne 12863
subst 12743 5 17 12864 1622
intro 12865
mp 598 1622 1622
mp 12730 12867 1622
intro 12868
mp 12738 12866 12869
mp 604 1622 12870
intro 12871
gen 12872
mp 12732 1622 12873
intro 12874
dne 12875
intro 12876
mp 12733 1622 1622
intro 12878
intro 12879
mp 12735 1622 12880
intro 12881
dne 12882
mp 12733 12877 12883
intro 12884
mp 662 1622 1622
intro 12886
intro 12887
mp 12735 1622 12888
intro 12889
dne 12890
mp 662 12885 12891
intro 12892
imp 652 12191
imp 658 12736
imp 12895 89
imp 12894 12896
mp 12895 1622 1622
intro 12898
intro 12899
mp 12897 1622 12900
intro 12901
dne 12902
mp 658 12903 1622
mp 12736 12893 12904
intro 12905
mp 543 1622 1622
intro 12907
intro 12908
mp 545 1622 12909
intro 12910
dne 12911
mp 543 12906 12912
intro 12913
mp 540 1622 1622
intro 12915
intro 12916
mp 545 1622 12917
intro 12918
dne 12919
mp 540 12914 12920
intro 12921
mp 546 12922 1622
mp 12729 1622 12923
intro 12924
gen 12925
mp 548 12725 12926
intro 12927
dne 12928
intro 12929
intro 12930
intro 12931
gen 12932
gen 12933
gen 12934
gen 12935
mp 633 12718 12936
intro 12937
= 438 208
imp 12939 89
all 12940
spec 270 142 1622
imp 4003 269
imp 4852 12943
spec 9557 183 9558
spec 12944 142 12945
imp 112 275
spec 190 0 1622
spec 12947 17 12948
mp 12135 12949 12137
mp 4848 12946 12950
intro 12867
intro 12952
mp 603 1622 12953
intro 12954
dne 12955
mp 598 12951 12956
mp 4089 12942 12957
= 142 17
imp 614 89
imp 12959 12960
imp 12961 89
= 573 6
imp 12963 89
all 12964
imp 12965 89
* 208 142
+ 12967 127
= 12968 730
imp 12969 89
imp 12966 12970
imp 12971 89
* 208 17
+ 12973 5
= 12974 730
imp 12975 89
imp 188 12976
imp 12977 89
imp 3620 10528
imp 3463 12979
spec 229 142 1622
spec 12980 17 12981
= 594 183
imp 12983 89
all 12984
imp 12985 89
+ 6955 17
= 12987 1035
+ 58 142
= 12989 1035
imp 12990 1223
imp 12988 12991
imp 12986 12992
= 573 277
imp 12994 89
all 12995
imp 12996 89
+ 8200 127
= 12998 1087
+ 8728 438
= 13000 1087
imp 13001 219
imp 12999 13002
imp 12997 13003
all 13004
= 3550 572
imp 13006 89
all 13007
imp 13008 89
+ 8052 142
= 13010 1461
= 841 1461
imp 13012 219
imp 13011 13013
imp 13009 13014
all 13015
all 13016
= 580 1725
= 583 1725
imp 13019 219
imp 13018 13020
imp 578 13021
all 13022
all 13023
all 13024
all 13025
spec 592 730 1622
spec 13026 1 13027
spec 11141 5 13028
spec 13017 127 13029
spec 13005 17 13030
spec 12993 142 13031
mp 188 13032 1622
mp 12975 13033 1622
mp 12969 13034 1622
mp 10763 12982 13035
= 3550 183
imp 13037 89
all 13038
imp 13039 89
+ 4670 142
= 13041 1035
+ 58 17
= 13043 1035
imp 13044 3620
imp 13042 13045
imp 13040 13046
= 3745 277
imp 13048 89
all 13049
imp 13050 89
+ 8200 438
= 13052 1087
+ 8728 127
= 13054 1087
imp 13055 219
imp 13053 13056
imp 13051 13057
all 13058
= 2879 572
imp 13060 89
all 13061
imp 13062 89
+ 8052 730
= 13064 1461
imp 13065 13013
imp 13063 13066
all 13067
all 13068
spec 11141 127 13028
spec 13069 5 13070
spec 13059 142 13071
spec 13047 17 13072
mp 12966 13073 1622
mp 12969 13074 1622
mp 12975 13075 1622
mp 4785 13036 13076
mp 12959 1622 13077
+ 12967 5
= 12968 13079
= 5290 42
imp 13081 12959
spec 11067 5 11068
spec 13082 12967 13083
= 13041 1
= 12987 13043
subst 4647 142 17 13077 4649
refl 12974
law 13088
subst 13086 17 142 13087 13089
= 1 12987
subst 13091 12974 730 1622 13089
subst 2920 12974 13079 13090 13092
subst 13085 730 13079 13093 1622
mp 13080 13084 13094
mp 614 13078 13095
intro 13096
intro 13097
mp 12975 1622 1622
intro 13099
intro 13100
mp 12977 1622 13101
intro 13102
dne 13103
mp 12975 13098 13104
intro 13105
mp 188 1622 1622
intro 13107
intro 13108
mp 12977 1622 13109
intro 13110
dne 13111
mp 188 13106 13112
intro 13113
+ 1134 17
= 13115 1035
imp 13116 89
imp 2564 13117
imp 13118 89
subst 13119 438 208 1622 1622
mp 12978 13114 13120
intro 13121
mp 12969 1622 1622
intro 13123
intro 13124
mp 12971 1622 13125
intro 13126
dne 13127
mp 12969 13122 13128
intro 13129
mp 12966 1622 1622
intro 13131
intro 13132
mp 12971 1622 13133
intro 13134
dne 13135
mp 12966 13130 13136
intro 13137
= 3550 5
imp 13139 89
all 13140
imp 13141 89
+ 1916 142
= 13143 1035
imp 13144 89
imp 13142 13145
imp 13146 89
subst 13147 438 208 1622 1622
mp 12972 13138 13148
mp 12962 1622 13149
intro 13150
gen 13151
mp 12941 12958 13152
intro 13153
dne 13154
intro 13155
intro 13156
gen 13157
gen 13158
gen 13159
gen 13160
gen 13161
gen 13162
mp 626 12938 13163
intro 13164
s 11071
+ 13166 1
= 13167 11071
imp 13168 89
all 13169
imp 13170 89
spec 196 580 1622
+ 11085 1
= 13173 11071
imp 13174 89
all 13175
imp 13176 89
= 13167 11085
imp 13178 89
all 13179
imp 13180 89
+ 10344 438
s 13182
+ 13183 1
* 1030 17
+ 13185 142
= 13184 13186
imp 13187 89
all 13188
imp 13189 89
+ 13186 1
= 13191 5
imp 13192 89
all 13193
imp 13194 89
= 13184 5
imp 13196 89
all 13197
imp 13198 89
imp 13195 13199
imp 13190 13200
* 1843 142
+ 13202 730
s 13203
+ 13204 1
= 13205 17
imp 13206 89
all 13207
imp 13208 89
= 13205 5
imp 13210 89
all 13211
imp 13212 89
imp 123 13213
imp 13209 13214
all 13215
s 580
spec 140 13217 1622
spec 13216 583 13218
spec 13201 580 13219
+ 8596 574
+ 13221 1
= 13222 11085
imp 13223 89
all 13224
imp 13225 89
= 13167 13221
imp 13227 89
all 13228
imp 13229 89
+ 10344 1030
= 13184 13231
imp 13232 89
all 13233
imp 13234 89
+ 13231 1
= 13236 5
imp 13237 89
all 13238
imp 13239 89
imp 13240 13199
imp 13235 13241
+ 579 572
spec 13216 13243 13218
spec 13242 583 13244
+ 8596 572
+ 13246 1
= 13247 13221
imp 13248 89
all 13249
imp 13250 89
= 13167 13246
imp 13252 89
all 13253
imp 13254 89
+ 10344 574
= 13184 13256
imp 13257 89
all 13258
imp 13259 89
+ 13256 1
= 13261 5
imp 13262 89
all 13263
imp 13264 89
imp 13265 13199
imp 13260 13266
+ 579 277
spec 13216 13268 13218
spec 13267 13243 13269
= 13217 13268
= 13166 1
imp 13272 13199
spec 125 13217 1622
spec 13273 13268 13274
= 1 13246
addS 579 127
law 13277
refl 13268
law 13279
subst 13276 13268 13217 13278 13280
mp 13271 13275 13281
mp 13255 13270 13282
+ 8596 1
= 13284 8596
imp 13285 89
all 13286
imp 13287 89
+ 10344 1
= 13289 10344
imp 13290 89
all 13291
imp 13292 89
+ 10344 5
= 13261 13294
imp 13295 89
all 13296
imp 13297 89
imp 13142 13298
imp 13293 13299
+ 13202 1
= 13301 13202
imp 13302 89
all 13303
imp 13304 89
+ 13202 17
+ 13306 1
+ 13202 5
= 13307 13308
imp 13309 89
all 13310
imp 13311 89
imp 123 13312
imp 13305 13313
all 13314
+ 2993 1
= 13316 127
imp 13317 89
all 13318
imp 13319 89
+ 2993 17
+ 13321 1
= 13322 150
imp 13323 89
all 13324
imp 13325 89
imp 123 13326
imp 13320 13327
all 13328
all 13329
spec 159 579 1622
spec 13330 579 13331
spec 13315 277 13332
spec 13300 572 13333
spec 107 579 1622
mp 13288 13334 13335
mp 578 13336 1622
mp 13251 13283 13337
mp 13230 13245 13338
+ 1107 1
= 13340 11085
imp 13341 89
all 13342
imp 13343 89
= 13222 1107
imp 13345 89
all 13346
imp 13347 89
= 13236 13185
imp 13349 89
all 13350
imp 13351 89
+ 13185 1
= 13353 5
imp 13354 89
all 13355
imp 13356 89
imp 13357 13240
imp 13352 13358
+ 13202 1843
+ 13360 1
= 13361 17
imp 13362 89
all 13363
imp 13364 89
= 13361 5
imp 13366 89
all 13367
imp 13368 89
imp 123 13369
imp 13365 13370
all 13371
spec 140 13243 1622
spec 13372 582 13373
spec 13359 583 13374
* 574 183
+ 13376 1
= 13377 1107
imp 13378 89
all 13379
imp 13380 89
= 13222 13376
imp 13382 89
all 13383
imp 13384 89
* 1030 277
= 13236 13386
imp 13387 89
all 13388
imp 13389 89
+ 13386 1
= 13391 5
imp 13392 89
all 13393
imp 13394 89
imp 13395 13240
imp 13390 13396
* 572 6
spec 13372 13398 13373
spec 13397 582 13399
= 13243 13398
= 13221 1
imp 13402 13240
spec 125 13243 1622
spec 13403 13398 13404
= 1 13376
mulS 572 5
law 13407
refl 13398
law 13409
subst 13406 13398 13243 13408 13410
mp 13401 13405 13411
mp 13385 13400 13412
= 13391 1631
imp 13414 89
all 13415
imp 13416 89
imp 2564 13417
imp 10343 13418
= 2879 1843
imp 13420 89
all 13421
imp 13422 89
* 1843 17
+ 13424 1
= 13425 3746
imp 13426 89
all 13427
imp 13428 89
imp 123 13429
imp 13423 13430
all 13431
= 2892 127
imp 13433 89
all 13434
imp 13435 89
* 2198 17
+ 13437 1
= 13438 163
imp 13439 89
all 13440
imp 13441 89
imp 123 13442
imp 13436 13443
all 13444
all 13445
spec 172 572 1622
spec 13446 572 13447
spec 13432 6 13448
spec 13419 1 13449
mp 10339 13450 10377
mp 201 13451 1622
mp 13381 13413 13452
mp 13348 13375 13453
= 583 583
spec 13342 17 1622
mp 13455 13456 11199
intro 13457
mp 13344 13454 13458
mp 13226 13339 13459
mp 13181 13220 13460
= 583 580
= 11085 1
imp 13463 13195
spec 125 583 1622
spec 13464 580 13465
= 1 11071
refl 580
law 13468
subst 13467 580 438 1622 13469
subst 13463 438 580 13470 1622
mp 13462 13466 13471
mp 13177 13461 13472
mp 13171 13172 13473
intro 13474
imp 219 89
spec 570 1 1622
spec 569 5 13477
mp 13476 13478 1622
mp 201 13475 13479
intro 13480
dne 13481
intro 13482
intro 13483
intro 13484
gen 13485
gen 13486
gen 13487
gen 13488
gen 13489
gen 13490
mp 593 13165 13491
intro 13492
imp 1812 89
spec 224 5 7204
imp 1193 1189
spec 221 5 1622
spec 13496 1 13497
mp 215 13498 1622
mp 219 13495 13499
spec 10738 1 10739
subst 1812 1 5 1622 1832
mp 119 13501 13502
mp 123 1622 13503
intro 13504
mp 13494 13500 13505
intro 13506
gen 13507
gen 13508
mp 571 13493 13509
intro 13510
= 300 142
imp 13512 89
imp 299 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 269 13521
spec 312 5 1622
spec 13522 1 13523
mp 269 13524 10679
imp 12465 89
imp 652 206
imp 613 89
all 13528
imp 13529 89
imp 658 13530
imp 13531 89
imp 13527 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
spec 13535 5 1622
imp 546 12655
imp 613 12560
all 13540
imp 12665 12586
all 13542
all 13543
spec 557 127 1622
spec 13544 17 13545
spec 13541 5 13546
spec 13539 1 13547
mp 304 13548 1622
mp 553 13538 13549
intro 13550
mp 13537 1622 13551
intro 13552
gen 13553
mp 306 1622 13554
intro 13555
dne 13556
mp 13526 1622 13557
intro 13558
gen 13559
mp 309 13525 13560
intro 13561
dne 13562
mp 566 1622 13563
intro 13564
= 0 0
imp 206 13566
* 5 0
+ 13568 1
= 13569 17
imp 13570 89
imp 349 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 269 13576
imp 13577 89
imp 13567 13578
imp 13579 89
spec 564 0 1622
intro 10675
mp 13567 1622 13582
imp 269 10668
spec 204 0 1622
spec 13584 1 13585
mp 269 13586 1622
mp 10667 13587 10604
intro 13588
dne 13589
intro 13590
mp 13577 13583 13591
intro 13592
mp 13580 13581 13593
intro 13594
mp 566 1622 13595
intro 13596
mp 207 13565 13597
intro 13598
dne 13599
gen 13600
gen 13601
mp 568 13511 13602
intro 13603
spec 13584 17 13585
imp 201 269
imp 9620 13606
spec 9557 208 9558
spec 13607 17 13608
spec 12947 1 12948
mp 112 13610 6981
mp 275 13609 13611
mp 303 1622 12146
intro 13613
dne 13614
mp 299 13612 13615
mp 320 13605 13616
subst 315 17 0 1622 5164
mp 12130 13617 13618
intro 13619
dne 13620
intro 13621
mp 536 1622 13622
spec 547 1 1622
mp 304 13624 1622
intro 13625
intro 13626
mp 550 13623 13627
intro 13628
intro 13629
gen 13630
gen 13631
gen 13632
gen 13633
mp 558 13604 13634
intro 13635
+ 127 69
+ 0 70
= 13637 13638
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
spec 436 1 1622
spec 435 5 13646
+ 142 69
= 13648 13638
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
+ 142 70
= 13637 13656
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
+ 142 163
+ 438 321
= 13664 13665
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
+ 438 163
+ 17 321
= 13673 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
= 13664 13674
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13681 13688
imp 13672 13689
+ 438 472
= 13691 484
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
= 13691 475
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 482 13705
imp 13698 13706
all 13707
spec 470 1 1622
spec 469 5 13709
spec 13708 17 13710
spec 13690 0 13711
+ 127 70
= 13648 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
= 422 13665
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13681 13727
spec 494 1 1622
spec 493 17 13729
spec 13728 5 13730
+ 438 5823
+ 17 5829
= 13732 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 13681
imp 2025 13741
= 321 730
imp 13743 89
all 13744
imp 13745 89
+ 127 12347
+ 17 8559
= 13747 13748
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 482
imp 13746 13756
all 13757
spec 504 1 1622
spec 503 127 13759
spec 13758 17 13760
spec 13742 5 13761
mp 518 1622 1622
intro 13763
intro 13764
mp 520 1622 13765
intro 13766
dne 13767
mp 377 1622 1622
intro 13769
intro 13770
mp 517 13768 13771
intro 13772
dne 13773
mp 377 13762 13774
mp 449 13775 1622
mp 13720 13731 13776
mp 13663 13712 13777
spec 507 1 1622
spec 506 17 13779
mp 373 1622 1622
intro 13781
intro 13782
mp 520 1622 13783
intro 13784
dne 13785
mp 373 13780 13786
mp 13655 13778 13787
mp 13645 13647 13788
mp 254 1622 13789
mp 377 1622 13774
imp 734 373
imp 512 13792
all 13793
imp 13794 89
imp 2025 13795
imp 13796 89
imp 13797 89
imp 11429 13798
mp 13797 1622 1622
intro 13800
intro 13801
mp 13799 1622 13802
intro 13803
dne 13804
mp 13794 1622 1622
intro 13806
intro 13807
mp 13796 13805 13808
intro 13809
dne 13810
spec 13793 1 13811
+ 438 69
= 13813 13638
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
spec 435 127 13646
= 13813 13656
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
+ 730 163
= 13829 13665
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
= 13829 13674
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 13681 13843
imp 13836 13844
+ 1035 472
= 13846 484
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
= 13846 475
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 482 13860
imp 13853 13861
all 13862
spec 469 127 13709
spec 13863 17 13864
spec 13845 0 13865
+ 438 70
= 13648 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
spec 13728 127 13730
= 70 730
imp 13876 89
all 13877
imp 13878 89
= 12348 13748
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 13681
imp 13879 13887
= 321 1035
imp 13889 89
all 13890
imp 13891 89
+ 127 8570
+ 17 8592
= 13893 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 482
imp 13892 13902
all 13903
spec 503 142 13759
spec 13904 17 13905
spec 13888 127 13906
mp 512 13907 1622
+ 142 5829
= 13732 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
+ 730 12347
= 13917 13748
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
+ 17 12347
+ 730 8559
= 13925 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13924 13933
+ 17 8570
= 13935 12369
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13901 13942
all 13943
spec 494 142 1622
spec 13944 127 13945
spec 13934 17 13946
mp 13916 13947 1622
mp 12344 13908 13948
mp 13874 13875 13949
mp 13828 13866 13950
mp 373 13780 1622
mp 13655 13951 13952
mp 13820 13821 13953
mp 377 13812 13954
mp 512 13955 1622
intro 13956
intro 13957
gen 13958
mp 523 13791 13959
intro 13960
mp 526 13790 13961
intro 13962
intro 13963
intro 13964
gen 13965
gen 13966
gen 13967
gen 13968
mp 535 13636 13969
intro 13970
+ 0 474
= 473 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
+ 17 12498
= 13980 423
imp 13981 89
all 13982
imp 13983 89
spec 13977 0 1622
+ 5 10689
= 13986 13638
spec 13982 1 1622
= 13980 1
+ 0 163
= 1 13990
= 13990 1
+ 0 2080
spec 3 2080 1622
= 13990 2
refl 13638
law 13996
subst 13995 70 2080 7450 13997
subst 13992 13993 2080 13994 13998
subst 13991 13638 2080 13999 13997
subst 10682 2080 13638 14000 7450
subst 615 70 13638 14001 10698
= 13980 25
refl 13986
law 14004
subst 14003 10689 0 10691 14005
subst 13989 7942 5 7948 14006
subst 13989 5 13638 14002 14007
mp 13987 13988 14008
intro 14009
mp 13984 13985 14010
intro 14011
mp 13979 1622 14012
intro 14013
gen 14014
mp 433 1622 14015
intro 14016
dne 14017
intro 14018
gen 14019
gen 14020
mp 508 13971 14021
intro 14022
+ 127 5829
= 12336 14024
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
+ 142 8559
= 12348 14032
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
+ 730 8570
+ 438 8592
= 14040 14041
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
* 1035 541
+ 438 14049
= 14050 14032
imp 14051 89
all 14052
imp 14053 89
spec 14046 69 1622
* 730 69
+ 142 14056
* 730 70
+ 127 14058
= 14057 14059
spec 14052 70 1622
= 14050 1
* 11669 5
+ 142 14063
* 1035 127
* 14065 17
+ 438 14066
= 14067 1
+ 438 11669
= 14069 1
= 12336 1
+ 127 11670
* 14065 5
+ 142 14073
= 14074 1
* 1 5188
+ 14076 127
* 1035 163
+ 142 14078
= 1 14079
= 14079 1
+ 127 14076
spec 5743 14076 5744
= 14079 143
= 14078 1
* 730 2080
* 1035 5974
= 14087 1
* 1 11669
* 5 14065
= 14090 59
spec 8560 17 8561
refl 14089
law 14093
subst 14091 11669 5188 14092 14094
* 5515 17
* 1036 1
* 5 8559
= 14097 14098
spec 85 730 5846
spec 14099 17 14100
* 5829 17
* 12347 127
= 14103 1134
spec 8560 1 8561
refl 14102
law 14106
subst 14104 5829 5515 14105 14107
= 1 14103
* 12347 1
* 1035 59
= 14110 14111
spec 8574 1 8575
spec 14112 17 14113
subst 14109 14102 14086 14114 14107
subst 14088 14102 14096 14108 14115
subst 14088 14096 14089 14101 14116
subst 14088 14089 14076 14095 14117
= 14078 8559
refl 14058
law 14120
subst 14119 70 2080 7450 14121
subst 14085 14086 14076 14118 14122
refl 14059
law 14124
subst 14084 14058 14076 14123 14125
subst 14081 14082 14077 14083 14126
subst 14080 14059 14077 14127 14125
= 14074 143
= 14073 1
* 5188 1
* 2124 5
= 14132 1
* 17 5515
* 127 1036
= 14135 1
* 2080 730
spec 7442 730 7443
* 70 730
* 163 1035
= 14140 8128
refl 14139
law 14142
subst 14141 70 2080 7450 14143
= 1 14140
spec 7425 730 7455
subst 14145 14139 14134 14146 14143
subst 14136 14139 14137 14144 14147
subst 14136 14137 14076 14138 14148
* 17 5829
* 127 12347
= 14151 321
refl 14150
law 14153
subst 14152 5829 5515 14105 14154
* 2124 1
* 127 8559
= 14156 14157
spec 6231 730 6232
spec 14158 1 14159
subst 14133 14150 14134 14155 14160
subst 14133 14134 14076 14149 14161
= 14073 64
refl 11670
law 14164
subst 14163 11669 5188 14092 14165
subst 14130 14131 14076 14162 14166
refl 14072
law 14168
subst 14129 11670 14076 14167 14169
subst 14075 14082 14077 14083 14170
subst 14075 14077 14059 14128 14171
+ 142 64
= 12336 14173
= 1 14065
refl 11669
law 14176
subst 14175 11669 438 1622 14177
refl 442
law 14179
subst 14174 438 11669 14178 14180
subst 14071 14072 14059 14172 14181
subst 14070 442 14059 14182 1622
+ 438 2080
= 14067 14184
refl 14064
law 14186
subst 14185 11669 438 1622 14187
subst 14068 440 14059 14183 14188
* 5 5188
+ 14190 142
= 1 14067
+ 142 14190
spec 5520 14190 5521
= 14067 3447
= 14066 1
* 5188 5
* 2124 17
= 14198 1
* 17 946
* 127 5254
= 14201 1
* 5997 730
spec 7464 730 7465
* 69 730
* 541 1035
= 14206 8128
refl 14205
law 14208
subst 14207 69 5997 7599 14209
= 1 14206
spec 7740 730 7741
subst 14211 14205 14200 14212 14209
subst 14202 14205 14203 14210 14213
subst 14202 14203 14190 14204 14214
* 17 5823
* 1035 17
* 127 14217
= 14218 321
spec 8560 5 8561
refl 14216
law 14221
subst 14219 5823 946 14220 14222
spec 14158 5 14159
subst 14199 14216 14200 14223 14224
subst 14199 14200 14190 14215 14225
= 14066 2080
refl 14063
law 14228
subst 14227 11669 5188 14092 14229
subst 14196 14197 14190 14226 14230
subst 14195 14063 14190 14231 14187
subst 14068 14193 14191 14194 14232
subst 14192 14064 14191 14233 14187
= 14050 3447
= 14049 1
* 730 5997
* 1035 754
= 14238 1
* 5 11669
* 17 14065
= 14241 70
refl 14240
law 14243
subst 14242 11669 5188 14092 14244
* 946 17
* 5254 1
* 17 8559
= 14247 14248
spec 7426 730 7427
spec 14249 17 14250
* 5823 17
* 14217 127
= 14253 1134
refl 14252
law 14255
subst 14254 5823 946 14220 14256
= 1 14253
* 14217 1
* 1035 70
= 14259 14260
spec 8574 5 8575
spec 14261 17 14262
subst 14258 14252 14237 14263 14256
subst 14239 14252 14246 14257 14264
subst 14239 14246 14240 14251 14265
subst 14239 14240 14190 14245 14266
= 14049 8559
refl 14056
law 14269
subst 14268 69 5997 7599 14270
subst 14236 14237 14190 14267 14271
refl 14057
law 14273
subst 14235 14056 14190 14272 14274
subst 14062 14193 14191 14194 14275
subst 14062 14191 14064 14234 14276
subst 14062 14064 14059 14189 14277
mp 14060 14061 14278
intro 14279
mp 14054 14055 14280
intro 14281
mp 14048 1622 14282
intro 14283
gen 14284
mp 445 1622 14285
intro 14286
dne 14287
mp 14039 1622 14288
intro 14289
gen 14290
mp 448 1622 14291
intro 14292
dne 14293
mp 14031 1622 14294
intro 14295
gen 14296
mp 498 1622 14297
intro 14298
dne 14299
intro 14300
intro 14301
gen 14302
gen 14303
gen 14304
gen 14305
mp 505 14023 14306
intro 14307
spec 12342 1 1622
= 475 473
spec 12330 5 1622
+ 142 2005
= 1 14312
refl 473
law 14314
subst 14313 473 475 1622 14315
mp 14310 14311 14316
intro 14317
mp 12332 14309 14318
intro 14319
mp 12344 1622 14320
intro 14321
gen 14322
mp 478 1622 14323
intro 14324
dne 14325
mp 12335 1622 14326
intro 14327
gen 14328
mp 481 1622 14329
intro 14330
dne 14331
intro 14332
gen 14333
gen 14334
gen 14335
mp 495 14308 14336
intro 14337
= 13732 14024
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
= 13917 14032
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
+ 1035 8570
= 14353 14041
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
* 1461 5
+ 1087 14361
* 1461 1
+ 730 14363
= 14362 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
* 1087 148
+ 1035 14372
= 14373 14041
imp 14374 89
all 14375
imp 14376 89
spec 14369 150 1622
* 1035 150
+ 730 14379
* 1035 25
+ 142 14381
= 14380 14382
spec 14375 25 1622
= 14373 1
+ 730 14065
+ 14386 12347
* 1087 142
+ 1035 14388
* 1087 17
+ 14389 14390
= 14391 1
+ 438 14217
+ 14393 12347
+ 730 12817
+ 14395 14390
= 14396 1
+ 12348 14217
+ 730 14390
+ 14399 12817
= 14400 1
+ 14032 14217
+ 438 8570
+ 14403 12817
= 14404 1
+ 5254 142
+ 8128 14406
* 1087 150
+ 438 14408
= 1 14409
= 14409 1
+ 8128 5254
+ 142 14412
* 127 1087
+ 1088 14414
+ 438 14415
= 14416 1
+ 142 5254
+ 8128 14418
+ 438 14414
+ 1088 14420
+ 1088 1
= 14421 14422
spec 5520 5254 5521
refl 14419
law 14425
subst 14423 14418 14406 14424 14426
+ 438 14422
+ 1088 3447
= 14428 14429
+ 730 8
+ 5 3459
= 14431 14432
all 14433
spec 34 142 1622
spec 14434 8128 14435
spec 14430 5254 14436
subst 14417 14419 14407 14427 14437
= 14409 3447
= 14408 1
* 1035 42
+ 5 127
* 1087 14442
= 14443 1
+ 8559 14217
+ 8570 12817
= 14446 1
+ 8128 14217
+ 1088 12817
= 14449 14422
= 8592 2555
spec 66 1035 1622
spec 14451 17 14452
refl 14448
law 14454
subst 14450 14217 5254 14453 14455
+ 1 12817
= 14446 14457
spec 14451 1 14452
refl 14445
law 14460
subst 14458 8559 8128 14459 14461
subst 14447 14448 14412 14456 14462
* 1087 8
+ 8570 8592
= 14464 14465
* 1461 8
+ 14361 14363
= 14467 14468
all 14469
spec 74 1035 1622
spec 14470 1 14471
spec 14466 17 14472
subst 14444 14445 14412 14463 14473
= 14408 8592
spec 3737 1 3738
refl 14381
law 14477
subst 14475 25 42 14476 14478
subst 14440 14441 14412 14474 14479
refl 14382
law 14481
subst 14439 14381 14412 14480 14482
subst 14411 14413 14407 14438 14483
subst 14410 14382 14407 14484 14482
+ 8128 142
+ 14486 5254
+ 1088 438
+ 14488 14414
= 14489 1
+ 14488 1
= 14491 14429
* 17 1461
+ 14493 5
+ 14494 1
+ 14493 8
= 14495 14496
all 14497
spec 23 8128 1622
spec 14498 142 14499
spec 14492 5254 14500
subst 14490 14419 14407 14427 14501
+ 14486 14217
+ 14488 12817
= 14504 14491
refl 14503
law 14506
subst 14505 14217 5254 14453 14507
= 14404 14457
= 14403 1
+ 142 8128
spec 5520 8128 5521
= 14403 3447
refl 14032
law 14514
subst 14513 8559 8128 14459 14515
subst 14510 14511 14486 14512 14516
refl 14402
law 14518
subst 14509 14032 14486 14517 14519
subst 14405 14503 14487 14508 14520
subst 14405 14487 14407 14502 14521
subst 14405 14407 14382 14485 14522
= 14400 14457
refl 14398
law 14525
subst 14524 12348 14032 1622 14526
subst 14401 14402 14382 14523 14527
+ 5254 438
+ 1036 14529
= 1 14400
+ 1036 438
+ 14532 5254
* 17 1087
+ 14534 730
+ 14535 14414
= 14536 1
+ 438 5254
+ 1036 14538
+ 730 14414
+ 14534 14540
+ 14534 1
= 14541 14542
spec 5449 5254 5450
refl 14539
law 14545
subst 14543 14538 14529 14544 14546
+ 14535 1
+ 14534 3459
= 14548 14549
* 127 1461
+ 14551 5
+ 14552 1
+ 14551 8
= 14553 14554
all 14555
spec 23 1036 1622
spec 14556 438 14557
spec 14550 5254 14558
subst 14537 14539 14530 14547 14559
+ 14532 14217
+ 14535 12817
= 14562 14548
refl 14561
law 14564
subst 14563 14217 5254 14453 14565
= 14399 1
+ 438 1036
spec 5449 1036 5450
= 14399 3459
spec 14451 5 14452
refl 12348
law 14572
subst 14570 12347 1036 14571 14573
subst 14567 14568 14532 14569 14574
subst 14524 12348 14532 14575 14526
subst 14401 14561 14533 14566 14576
subst 14401 14533 14530 14560 14577
subst 14531 14398 14530 14578 14526
+ 14529 1036
+ 14414 730
+ 14581 14534
= 14582 1
+ 5254 14532
+ 14414 14542
+ 14414 1
+ 14534 14586
= 14585 14587
* 142 1461
+ 14589 8
+ 14589 1
+ 5 14591
= 14590 14592
all 14593
spec 34 5254 1622
spec 14594 1036 14595
spec 14588 438 14596
+ 5254 14568
+ 730 14534
+ 14414 14599
= 14600 14586
refl 14598
law 14602
subst 14601 14568 14532 14569 14603
+ 14581 1
+ 14414 3459
= 14605 14606
+ 14589 5
+ 14608 1
= 14609 14590
all 14610
spec 23 5254 1622
spec 14611 438 14612
spec 14607 1036 14613
subst 14583 14598 14584 14604 14614
subst 14583 14584 14530 14597 14615
+ 14529 12347
+ 14581 14390
= 14618 14605
refl 14617
law 14620
subst 14619 12347 1036 14571 14621
+ 1 14390
= 14396 14623
= 14395 1
= 14395 3459
refl 14393
law 14627
subst 14626 14217 5254 14453 14628
subst 14625 14538 14529 14544 14629
refl 14394
law 14631
subst 14624 14393 14529 14630 14632
subst 14397 14617 14580 14622 14633
subst 14397 14580 14530 14616 14634
subst 14397 14530 14398 14579 14635
subst 14397 14398 14382 14528 14636
= 14391 14623
refl 14387
law 14639
subst 14638 14386 14393 1622 14640
subst 14392 14394 14382 14637 14641
+ 2124 730
+ 1036 14643
= 1 14391
+ 14643 1036
* 142 1087
+ 14647 1035
+ 14648 14534
= 14649 1
+ 1036 730
+ 2124 14651
+ 14647 14542
+ 14647 1
+ 14534 14654
= 14653 14655
* 438 1461
+ 14657 8
+ 14657 1
+ 5 14659
= 14658 14660
all 14661
spec 34 2124 1622
spec 14662 1036 14663
spec 14656 730 14664
+ 730 1036
+ 2124 14666
+ 1035 14534
+ 14647 14668
= 14669 14654
+ 1 1035
= 3474 14671
spec 15 730 1622
spec 14672 1036 14673
refl 14667
law 14675
subst 14670 14666 14651 14674 14676
+ 14648 1
+ 14647 3474
= 14678 14679
+ 14657 5
+ 14681 1
= 14682 14658
all 14683
spec 23 2124 1622
spec 14684 730 14685
spec 14680 1036 14686
subst 14650 14667 14652 14677 14687
subst 14650 14652 14644 14665 14688
+ 14643 12347
+ 14648 14390
= 14691 14678
refl 14690
law 14693
subst 14692 12347 1036 14571 14694
= 14389 1
+ 730 2124
spec 14672 2124 14673
= 14389 3474
spec 14451 127 14452
refl 14386
law 14701
subst 14699 14065 2124 14700 14702
subst 14696 14697 14643 14698 14703
subst 14638 14386 14643 14704 14640
subst 14392 14690 14646 14695 14705
subst 14392 14646 14644 14689 14706
subst 14645 14387 14644 14707 14640
+ 1036 2124
+ 730 14709
+ 14534 14647
+ 1035 14711
= 14712 1
+ 1036 14697
+ 1035 14647
+ 14534 14715
= 14716 14542
refl 14714
law 14718
subst 14717 14697 14643 14698 14719
+ 1035 14542
+ 14534 3474
= 14721 14722
+ 1087 8
+ 5 3490
= 14724 14725
all 14726
spec 34 730 1622
spec 14727 1036 14728
spec 14723 2124 14729
subst 14713 14714 14644 14720 14730
= 14373 3474
= 14372 1
* 1035 14442
+ 17 142
* 1087 14735
= 14736 1
+ 12347 14065
+ 14390 14388
= 14739 1
+ 1036 14065
+ 14534 14388
= 14742 14542
refl 14741
law 14744
subst 14743 14065 2124 14700 14745
+ 1 14388
= 14739 14747
refl 14738
law 14749
subst 14748 12347 1036 14571 14750
subst 14740 14741 14709 14746 14751
* 1087 25
+ 14390 8592
= 14753 14754
spec 14470 5 14471
spec 14755 127 14756
subst 14737 14738 14709 14752 14757
= 14372 8592
spec 5743 5 5744
refl 14379
law 14761
subst 14759 150 14442 14760 14762
subst 14733 14734 14709 14758 14763
refl 14380
law 14765
subst 14732 14379 14709 14764 14766
subst 14385 14710 14644 14731 14767
subst 14385 14644 14387 14708 14768
subst 14385 14387 14382 14642 14769
mp 14383 14384 14770
intro 14771
mp 14377 14378 14772
intro 14773
mp 14371 1622 14774
intro 14775
gen 14776
mp 14035 1622 14777
intro 14778
dne 14779
mp 14360 1622 14780
intro 14781
gen 14782
mp 14038 1622 14783
intro 14784
dne 14785
mp 14352 1622 14786
intro 14787
gen 14788
mp 445 1622 14789
intro 14790
dne 14791
mp 14345 1622 14792
intro 14793
gen 14794
mp 448 1622 14795
intro 14796
dne 14797
intro 14798
intro 14799
gen 14800
gen 14801
gen 14802
gen 14803
mp 471 14338 14804
intro 14805
+ 127 161
= 474 14807
imp 14808 89
all 14809
imp 14810 89
= 474 161
imp 14812 89
all 14813
imp 14814 89
= 441 3537
imp 14816 89
all 14817
imp 14818 89
= 441 142
imp 14820 89
all 14821
imp 14822 89
imp 14819 14823
imp 11263 14824
= 5829 5
imp 14826 89
all 14827
imp 14828 89
= 5829 18
imp 14830 89
all 14831
imp 14832 89
= 5829 17
imp 14834 89
all 14835
imp 14836 89
imp 14833 14837
imp 14829 14838
all 14839
spec 420 127 1622
spec 14840 17 14841
spec 14825 163 14842
= 163 163
spec 14813 5 1622
refl 163
law 14846
mp 14844 14845 14847
intro 14848
mp 14815 14843 14849
= 321 422
spec 14809 1 1622
= 472 1
= 1 14807
refl 422
law 14855
subst 14854 422 423 1622 14856
+ 0 472
= 1 14858
= 14858 1
+ 0 1134
spec 3 1134 1622
= 14858 2
refl 423
law 14864
subst 14863 321 1134 6883 14865
subst 14860 14861 1134 14862 14866
subst 14859 423 1134 14867 14865
subst 14853 1134 423 14868 6883
subst 14853 423 422 14857 14869
mp 14851 14852 14870
intro 14871
mp 14811 14850 14872
mp 499 1622 14873
intro 14874
gen 14875
mp 426 1622 14876
intro 14877
dne 14878
mp 403 1622 14879
intro 14880
gen 14881
mp 429 1622 14882
intro 14883
dne 14884
intro 14885
gen 14886
gen 14887
mp 437 14806 14888
intro 14889
= 321 5296
imp 14891 89
all 14892
imp 14893 89
= 474 18
imp 14895 89
all 14896
imp 14897 89
imp 14898 11602
imp 11976 14899
= 441 18
imp 14901 89
all 14902
imp 14903 89
imp 14904 11263
imp 11608 14905
all 14906
spec 415 17 1622
spec 14907 1 14908
spec 14900 5 14909
mp 411 14910 1622
subst 11602 8 13 5555 1622
mp 14894 14911 14912
intro 14913
intro 14914
gen 14915
gen 14916
gen 14917
mp 421 14890 14918
intro 14919
+ 127 17
= 474 14921
imp 14922 89
all 14923
+ 142 127
+ 14925 1
= 14926 142
imp 14927 89
all 14928
imp 14929 89
spec 102 142 1622
subst 14829 0 17 13618 14931
intro 14932
= 128 0
imp 14934 89
all 14935
imp 14936 89
spec 249 17 1622
+ 127 142
+ 14939 1
+ 0 142
= 14940 14941
imp 14942 89
all 14943
imp 14944 89
+ 0 5
= 6064 14946
imp 14947 89
all 14948
imp 14949 89
= 143 0
imp 14951 89
all 14952
imp 14953 89
imp 14950 14954
+ 1299 1
= 14956 18
imp 14957 89
all 14958
imp 14959 89
imp 14960 3726
all 14961
spec 181 17 1622
spec 14962 0 14963
spec 14955 127 14964
= 14926 14941
imp 14966 89
all 14967
imp 14968 89
= 14940 14925
imp 14970 89
all 14971
imp 14972 89
+ 142 438
+ 14974 1
+ 438 142
= 14975 14976
imp 14977 89
all 14978
imp 14979 89
+ 14976 1
= 14981 5
imp 14982 89
all 14983
imp 14984 89
= 14975 5
imp 14986 89
all 14987
imp 14988 89
imp 14985 14989
imp 14980 14990
+ 0 127
+ 438 730
+ 14993 1
= 14994 17
imp 14995 89
all 14996
imp 14997 89
= 14994 5
imp 14999 89
all 15000
imp 15001 89
imp 123 15002
imp 14998 15003
all 15004
+ 17 127
spec 140 15006 1622
spec 15005 14921 15007
spec 14991 14992 15008
= 15006 14921
= 14939 1
imp 15011 14989
spec 125 15006 1622
spec 15012 14921 15013
= 1 14925
spec 5743 17 5744
refl 14921
law 15017
subst 15015 14921 15006 15016 15018
mp 15010 15014 15019
mp 14973 15009 15020
= 143 14941
imp 15022 89
all 15023
imp 15024 89
= 14981 438
imp 15026 89
all 15027
imp 15028 89
imp 3451 14985
imp 15029 15030
+ 730 438
+ 15032 1
= 15033 17
imp 15034 89
all 15035
imp 15036 89
= 15033 5
imp 15038 89
all 15039
imp 15040 89
imp 123 15041
imp 15037 15042
all 15043
spec 140 14921 1622
spec 15044 127 15045
spec 15031 14992 15046
mp 14930 15047 1622
= 127 14992
spec 4831 14992 4832
= 1 14941
spec 3 127 1622
refl 14992
law 15053
subst 15051 14992 127 15052 15054
mp 15049 15050 15055
mp 15025 15048 15056
mp 14969 15021 15057
mp 14945 14965 15058
mp 14937 14938 15059
mp 314 14933 15060
intro 15061
= 12760 142
imp 15063 89
all 15064
imp 15065 89
= 14926 439
imp 15067 89
all 15068
imp 15069 89
= 14981 11669
imp 15071 89
all 15072
imp 15073 89
+ 11669 1
= 15075 5
imp 15076 89
all 15077
imp 15078 89
imp 15079 14985
imp 15074 15080
spec 15044 474 15045
spec 15081 127 15082
= 14921 474
= 14925 1
imp 15085 14985
spec 125 14921 1622
spec 15086 474 15087
= 1 439
refl 474
law 15090
subst 15089 474 14921 1622 15091
mp 15084 15088 15092
mp 15070 15083 15093
= 10764 142
imp 15095 89
all 15096
imp 15097 89
= 12760 2005
imp 15099 89
all 15100
imp 15101 89
* 730 127
= 15075 15103
imp 15104 89
all 15105
imp 15106 89
+ 15103 1
= 15108 5
imp 15109 89
all 15110
imp 15111 89
imp 15112 15079
imp 15107 15113
+ 14065 1
= 15115 17
imp 15116 89
all 15117
imp 15118 89
= 15115 5
imp 15120 89
all 15121
imp 15122 89
imp 123 15123
imp 15119 15124
all 15125
spec 140 474 1622
spec 15126 472 15127
spec 15114 127 15128
= 3447 438
imp 15130 89
all 15131
imp 15132 89
= 3459 730
imp 15134 89
all 15135
imp 15136 89
= 15075 5823
imp 15138 89
all 15139
imp 15140 89
imp 123 15141
imp 15137 15142
= 3474 1035
imp 15144 89
all 15145
imp 15146 89
+ 14217 1
= 15148 12347
imp 15149 89
all 15150
imp 15151 89
imp 123 15152
imp 15147 15153
all 15154
= 3490 127
imp 15156 89
all 15157
imp 15158 89
+ 14390 1
= 15160 163
imp 15161 89
all 15162
imp 15163 89
imp 123 15164
imp 15159 15165
all 15166
all 15167
spec 172 142 1622
spec 15168 142 15169
spec 15155 1 15170
spec 15143 5 15171
spec 107 142 1622
mp 15133 15172 15173
mp 219 15174 13499
mp 15102 15129 15175
= 472 127
= 2005 1
imp 15178 15112
spec 125 472 1622
spec 15179 127 15180
mp 15177 15181 1622
mp 15098 15176 15182
mp 15066 15094 15183
mp 14930 15062 15184
mp 11980 1622 15185
intro 15186
= 5829 142
imp 15188 89
all 15189
imp 15190 89
spec 15189 1 1622
= 12328 14925
= 5836 5290
= 5823 142
imp 15194 15195
+ 1 14217
= 15197 13
= 14217 5
imp 15198 15199
all 15200
spec 46 441 1622
spec 15201 127 15202
spec 15196 142 15203
= 13732 1
+ 2005 441
+ 15103 5823
= 15207 1
* 438 25
* 730 150
= 15210 1
= 15210 5829
refl 15209
law 15213
subst 15212 25 5 1622 15214
subst 15211 439 14925 1622 15215
= 1 15210
* 730 128
+ 15103 5829
= 15218 15219
* 1035 8
+ 12347 8559
= 15221 15222
all 15223
spec 74 438 1622
spec 15224 17 15225
spec 15220 1 15226
subst 15217 15209 15206 15227 15214
subst 15208 15209 14925 15216 15228
= 13732 5836
= 1 15103
refl 2005
law 15232
subst 15231 2005 142 1622 15233
refl 12328
law 15235
subst 15230 142 2005 15234 15236
subst 15205 15206 14925 15229 15237
mp 15193 15204 15238
mp 11977 15192 15239
intro 15240
mp 15191 1622 15241
intro 15242
gen 15243
mp 122 1622 15244
intro 15245
dne 15246
mp 11980 1622 15247
intro 15248
mp 215 15187 15249
intro 15250
dne 15251
mp 11980 1622 15252
intro 15253
gen 15254
mp 14924 1622 15255
intro 15256
dne 15257
mp 11976 1622 15258
intro 15259
gen 15260
mp 402 1622 15261
intro 15262
dne 15263
intro 15264
intro 15265
gen 15266
gen 15267
gen 15268
mp 416 14920 15269
intro 15270
mp 383 1622 1622
intro 15272
intro 15273
mp 385 1622 15274
intro 15275
dne 15276
mp 254 1622 1622
intro 15278
intro 15279
mp 382 15277 15280
intro 15281
dne 15282
mp 254 1622 15283
mp 385 1622 13783
intro 15285
dne 15286
mp 373 1622 15287
imp 377 373
imp 512 15289
all 15290
imp 15291 89
imp 9632 15292
imp 15293 89
imp 15294 89
imp 11429 15295
mp 15294 1622 1622
intro 15297
intro 15298
mp 15296 1622 15299
intro 15300
dne 15301
mp 15291 1622 1622
intro 15303
intro 15304
mp 15293 15302 15305
intro 15306
dne 15307
spec 15290 1 15308
mp 377 15309 1622
mp 373 15310 1622
intro 15311
intro 15312
gen 15313
mp 389 15288 15314
intro 15315
mp 392 15284 15316
intro 15317
intro 15318
gen 15319
gen 15320
gen 15321
mp 399 15271 15322
intro 15323
+ 7939 1
= 15325 7937
imp 15326 89
all 15327
imp 15328 89
= 6064 18
imp 15330 89
all 15331
imp 15332 89
imp 15333 4791
all 15334
spec 181 5 1622
spec 15335 1 15336
spec 179 51 15337
= 184 7937
imp 15339 89
all 15340
imp 15341 89
= 15325 183
imp 15343 89
all 15344
imp 15345 89
+ 6347 1
= 15347 277
imp 15348 89
all 15349
imp 15350 89
= 15347 5
imp 15352 89
all 15353
imp 15354 89
imp 2564 15355
imp 15351 15356
+ 5518 1
= 15358 17
imp 15359 89
all 15360
imp 15361 89
= 15358 5
imp 15363 89
all 15364
imp 15365 89
imp 123 15366
imp 15362 15367
all 15368
spec 140 7937 1622
spec 15369 6 15370
spec 15357 7969 15371
= 7937 6
imp 7941 15355
spec 125 7937 1622
spec 15374 6 15375
refl 6
law 15377
subst 9627 6 5505 7958 15378
subst 7941 5505 6 15379 7938
mp 15373 15376 15380
mp 15346 15372 15381
= 7 7937
imp 15383 89
all 15384
imp 15385 89
imp 201 2564
imp 12986 15387
spec 4006 208 4007
spec 15388 7969 15389
mp 188 15390 1622
= 208 7969
imp 7968 201
spec 125 208 1622
spec 15393 7969 15394
subst 7972 7969 265 7971 7986
subst 7968 265 7969 15396 7988
mp 15392 15395 15397
mp 15386 15391 15398
mp 15342 15382 15399
mp 15329 15338 15400
intro 15401
gen 15402
gen 15403
mp 369 15324 15404
intro 15405
imp 333 89
all 15407
imp 15408 89
imp 12546 89
all 15410
imp 15411 89
spec 15410 1 1622
imp 546 12546
imp 613 12572
all 15415
imp 12665 12598
all 15417
all 15418
spec 337 127 1622
spec 15419 17 15420
spec 15416 5 15421
spec 15414 1 15422
mp 304 15423 1622
mp 333 15413 15424
intro 15425
mp 15412 1622 15426
intro 15427
gen 15428
mp 306 1622 15429
intro 15430
dne 15431
mp 15409 1622 15432
intro 15433
gen 15434
mp 309 13525 15435
intro 15436
dne 15437
mp 364 1622 15438
intro 15439
= 5 5
imp 206 15441
+ 59 17
= 15443 17
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 201 15448
imp 15449 89
imp 269 15450
imp 15451 89
imp 15442 15452
imp 15453 89
spec 362 5 1622
intro 1933
mp 15442 1622 15456
mp 15451 15457 13591
intro 15458
mp 15454 15455 15459
intro 15460
mp 364 1622 15461
intro 15462
mp 207 15440 15463
intro 15464
dne 15465
gen 15466
gen 15467
mp 366 15406 15468
intro 15469
mp 316 1622 13622
mp 299 1622 13615
spec 324 5 1622
mp 303 1622 12680
intro 15474
dne 15475
mp 301 15473 15476
intro 15477
mp 326 15472 15478
intro 15479
intro 15480
mp 330 15471 15481
intro 15482
intro 15483
gen 15484
gen 15485
gen 15486
gen 15487
mp 338 15470 15488
intro 15489
imp 12459 89
all 15491
imp 15492 89
imp 12472 89
all 15494
imp 15495 89
= 7 183
imp 15497 89
all 15498
imp 15499 89
+ 8728 5
= 15501 142
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
imp 15500 15506
imp 15507 89
imp 15508 89
all 15509
spec 294 1 1622
spec 293 17 15511
+ 8052 1
= 15513 438
imp 15514 89
imp 6999 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
+ 579 1
= 15524 730
imp 15525 89
imp 7086 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
spec 15532 1 1622
imp 840 15503
imp 15536 89
spec 15518 5 1622
mp 15502 11243 1622
intro 15539
mp 15537 15538 15540
intro 15541
mp 15520 15535 15542
intro 15543
mp 15534 1622 15544
intro 15545
gen 15546
mp 15504 1622 15547
intro 15548
dne 15549
intro 15550
mp 15505 1622 1622
intro 15552
intro 15553
mp 15507 1622 15554
intro 15555
dne 15556
mp 15505 15551 15557
intro 15558
mp 15500 1622 1622
intro 15560
intro 15561
mp 15507 1622 15562
intro 15563
dne 15564
mp 15500 15559 15565
intro 15566
mp 15508 15567 1622
mp 15523 1622 15568
intro 15569
gen 15570
mp 15510 15512 15571
intro 15572
dne 15573
subst 15496 208 5 8745 15574
mp 15493 1622 15575
intro 15576
gen 15577
mp 211 8727 15578
intro 15579
dne 15580
intro 15581
gen 15582
gen 15583
mp 313 15490 15584
intro 15585
= 283 183
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 281 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 293 15596
all 15597
= 15501 0
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15500 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
ind 293
+ 58 0
= 15610 0
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 275 15615
imp 15616 89
spec 15606 0 1622
* 208 0
+ 15619 0
= 15620 0
spec 15612 0 1622
* 6 0
+ 15623 0
= 15624 1
mul0 208
law 15626
add0 15619
law 15628
subst 15625 15619 0 15627 15629
mp 15621 15622 15630
intro 15631
mp 15614 9549 15632
intro 15633
mp 15617 15618 15634
intro 15635
mp 15608 15609 15636
+ 582 5
= 15638 277
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 6999 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
mp 287 1622 1622
intro 15649
intro 15650
mp 289 1622 15651
intro 15652
dne 15653
+ 8117 5
= 15655 572
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 7086 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
= 6 277
imp 15666 89
= 2512 572
imp 15668 89
all 15669
imp 15670 89
+ 582 183
= 15672 277
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 15671 15677
imp 15678 89
spec 15663 6 1622
imp 7936 89
= 2518 5
imp 15682 89
all 15683
imp 15684 89
imp 15681 15685
imp 2564 15686
spec 225 6 1622
spec 15687 277 15688
mp 3951 15689 1622
mp 15667 15690 1622
mp 15671 1622 15691
+ 282 6
= 15693 183
spec 15674 1 1622
+ 579 183
= 15696 1
s 283
s 11059
= 15699 208
refl 15698
law 15701
subst 15700 283 17 1622 15702
addS 282 5
law 15704
subst 15697 15698 183 15703 15705
mp 15694 15695 15706
intro 15707
mp 15676 15692 15708
intro 15709
mp 15679 15680 15710
intro 15711
mp 15665 1622 15712
intro 15713
+ 582 0
= 15715 277
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 4852 15720
imp 15721 89
spec 15663 0 1622
spec 275 127 1622
mp 4852 1622 15724
* 277 208
+ 15726 0
= 15727 183
spec 15717 208 1622
+ 13398 0
= 15730 1
+ 282 277
= 13243 1
+ 64 1
+ 64 183
= 15734 15735
= 1 572
subst 9627 6 277 1622 15378
refl 277
law 15739
subst 15737 277 6 15738 15740
+ 58 6
refl 15742
law 15743
subst 15736 6 277 15741 15744
subst 15733 15693 183 15706 15745
mulS 277 1
law 15747
add0 15726
law 15749
subst 15731 15726 15732 15748 15750
subst 15731 15732 183 15746 15751
mp 15728 15729 15752
intro 15753
mp 15719 15725 15754
intro 15755
mp 15722 15723 15756
intro 15757
mp 15665 1622 15758
intro 15759
mp 15667 15714 15760
intro 15761
dne 15762
mp 15665 1622 15763
intro 15764
gen 15765
mp 286 15654 15766
intro 15767
dne 15768
intro 15769
mp 289 1622 11227
intro 15771
dne 15772
mp 281 15770 15773
mp 15648 1622 15774
intro 15775
gen 15776
mp 292 1622 15777
intro 15778
dne 15779
intro 15780
gen 15781
mp 15598 15637 15782
gen 15783
mp 295 15586 15784
intro 15785
gen 13611
mp 276 15786 15787
intro 15788
spec 213 1 1622
mp 207 15790 13589
intro 15791
gen 15792
mp 271 15789 15793
intro 15794
mp 102 1622 11779
spec 92 1 1622
mp 92 1622 15797
intro 1622
intro 15799
gen 15800
mp 257 15798 15801
intro 15802
mp 260 15796 15803
intro 15804
gen 15805
mp 264 15795 15806
intro 15807
spec 229 1 1622
spec 228 0 15809
mp 248 15810 1622
mp 112 15811 6981
intro 15812
gen 15813
mp 250 15808 15814
intro 15815
imp 132 89
= 236 235
= 235 11806
imp 15819 12166
imp 7907 15820
= 11806 236
imp 15822 614
imp 4791 15823
all 15824
spec 241 5 1622
spec 15825 17 15826
spec 15821 1 15827
imp 9584 1223
spec 221 17 1622
spec 15829 5 15830
mp 15817 15831 1622
mp 692 15828 15832
* 127 6
= 1 15834
refl 235
law 15836
subst 15835 235 236 1622 15837
mp 15818 15833 15838
subst 340 5 17 15839 1933
mp 37 1622 15840
intro 15841
= 11806 235
imp 15843 11058
imp 147 15844
* 142 208
= 15846 236
imp 15847 12765
imp 3726 15848
all 15849
spec 241 17 1622
spec 15850 5 15851
spec 15845 1 15852
mp 132 15853 1622
mp 237 15854 1622
mp 37 1622 15855
intro 15856
mp 15817 15842 15857
intro 15858
dne 15859
intro 15860
gen 15861
gen 15862
gen 15863
mp 245 15816 15864
intro 15865
= 9191 0
= 142 143
= 1 5525
refl 6351
law 15870
subst 15869 6351 127 6355 15871
subst 15868 0 1 10604 15872
subst 4447 128 17 1622 15873
intro 15874
= 15734 0
= 6015 0
imp 15877 206
spec 233 64 1622
spec 15878 1 15879
+ 5997 5
= 15881 1
= 1 9593
mulS 1 5
law 15884
refl 9191
law 15886
subst 15883 9191 15734 15885 15887
subst 15882 9191 0 1622 15888
mp 15876 15880 15889
mp 206 15875 15890
intro 15891
+ 15834 9191
+ 15834 0
= 15893 15894
+ 1 9593
= 15896 7974
= 9593 0
imp 15897 15898
+ 1 9598
= 15900 13
= 9598 5
imp 15901 15902
all 15903
spec 46 9191 1622
spec 15904 0 15905
spec 15899 15834 15906
* 142 183
+ 15908 9593
= 15909 1
* 128 6
* 3537 183
= 15912 1
* 17 6
* 127 183
= 15915 1
+ 15908 0
= 1 15917
add0 15834
law 15919
refl 15894
law 15921
subst 15918 15894 15834 15920 15922
= 1 15908
refl 15834
law 15925
subst 15924 15834 15914 1622 15926
subst 15916 15834 15894 15923 15927
* 1 183
= 15912 15929
refl 15911
law 15931
subst 15930 128 17 1622 15932
subst 15913 15914 15894 15928 15933
+ 5974 127
+ 64 15935
+ 1 15936
= 1 15912
* 3736 5505
+ 5 142
* 15940 7921
= 15941 1
+ 1 64
+ 15943 15935
+ 8213 1
+ 5 6015
= 15945 15946
spec 22 64 5286
spec 15947 15935 15948
* 1 5505
* 127 5505
+ 15950 15951
* 5 7921
* 142 7921
+ 15953 15954
= 15955 1
+ 15943 15951
+ 8213 15954
= 15958 15945
= 15954 1
+ 127 5974
spec 5743 5974 5744
+ 6185 163
+ 11364 161
= 15964 1
+ 127 163
+ 142 161
= 15967 143
refl 15966
law 15969
subst 15968 163 5974 6728 15970
= 15964 8523
spec 53 127 1622
refl 15963
law 15974
subst 15972 6185 127 15973 15975
subst 15965 15966 15961 15971 15976
* 142 265
+ 11364 474
= 15978 15979
spec 8291 51 8292
spec 15980 5 15981
subst 15960 15963 15961 15977 15982
subst 15960 15961 15935 15962 15983
refl 15957
law 15985
subst 15959 15951 15935 15984 15986
+ 1 15954
= 15955 15988
= 15953 1
+ 52 64
+ 5338 5997
+ 1 5997
= 15992 15993
refl 15991
law 15995
subst 15994 52 1 5400 15996
spec 5407 5 5408
subst 15990 15991 15943 15997 15998
refl 15952
law 16000
subst 15989 15950 15943 15999 16001
subst 15956 15957 15944 15987 16002
* 15940 1
+ 59 474
= 16004 16005
spec 79 127 5418
spec 16006 5505 16007
subst 15942 15952 15944 16003 16008
subst 15942 15944 15937 15949 16009
* 3736 6
* 15940 183
= 16012 16004
refl 16011
law 16014
subst 16013 6 5505 7958 16015
spec 5743 1 5744
subst 15930 128 3736 16017 15932
subst 15913 16011 15939 16016 16018
subst 15913 15939 15937 16010 16019
subst 15938 15911 15937 16020 15932
+ 15935 15943
+ 749 142
+ 16023 8213
= 16024 1
+ 64 127
+ 1 16026
+ 5974 16027
+ 5997 142
+ 5 16029
+ 749 16030
= 16031 1
+ 5974 16026
+ 1 16033
+ 749 16029
+ 5 16035
= 16036 8
+ 749 6015
+ 5997 7358
= 16038 16039
spec 8415 64 8416
spec 16040 127 16041
refl 16034
law 16043
subst 16037 16033 15936 16042 16044
spec 8415 1 8416
spec 7360 16026 16046
subst 16032 16034 15937 16045 16047
+ 127 15943
+ 5974 16049
+ 142 8213
+ 749 16051
= 16052 7358
= 16051 1
+ 127 64
+ 1 16055
+ 142 5997
+ 5 16057
= 16058 8
spec 5743 64 5744
refl 16056
law 16061
subst 16059 16055 16026 16060 16062
spec 5765 64 5766
subst 16054 16056 16027 16063 16064
refl 16050
law 16066
subst 16053 16049 16027 16065 16067
+ 16023 1
+ 749 143
= 16069 16070
+ 1511 5
+ 16072 1
= 16073 8411
all 16074
spec 23 5974 1622
spec 16075 127 16076
spec 16071 15943 16077
subst 16025 16050 16028 16068 16078
subst 16025 16028 15937 16048 16079
+ 15935 9191
+ 16023 9593
= 16082 16069
= 9593 1
= 9593 59
subst 16085 6 5505 7958 15887
subst 16084 15950 15943 15999 16086
refl 16081
law 16088
subst 16083 9191 15943 16087 16089
= 15909 15896
= 15908 1
= 15908 474
subst 16093 6 5505 7958 15926
subst 16092 15951 15935 15984 16094
refl 15893
law 16096
subst 16091 15834 15935 16095 16097
subst 15910 16081 16022 16090 16098
subst 15910 16022 15937 16080 16099
subst 15910 15937 15911 16021 16100
subst 15910 15911 15894 15934 16101
mp 15895 15907 16102
mp 15867 15892 16103
mp 11058 1622 16104
intro 16105
gen 16106
mp 131 1622 16107
intro 16108
dne 16109
intro 16110
intro 16111
gen 16112
gen 16113
gen 16114
mp 242 15866 16115
intro 16116
+ 5 208
= 16118 0
= 208 0
imp 16119 16120
imp 232 16121
all 16122
= 7974 0
imp 16124 13566
ind 232
mp 16125 16126 13582
= 9 0
nz 8
law 16129
s 18
= 16131 1
+ 17 6
= 1 16133
addS 5 1
law 16135
refl 16118
law 16137
subst 16134 16118 9 16136 16138
subst 16132 16118 0 1622 16139
mp 16128 16130 16140
intro 16141
dne 16142
intro 16143
intro 16144
gen 16145
mp 16123 16127 16146
gen 16147
mp 234 16117 16148
intro 16149
spec 4006 1 4007
spec 6975 5 16151
spec 2812 1 2813
mp 123 16153 1622
mp 202 16154 1622
mp 201 16152 16155
mp 219 16156 1622
mp 3988 3989 16157
intro 16158
dne 16159
intro 16160
intro 16161
gen 16162
gen 16163
mp 230 16150 16164
intro 16165
mp 207 15790 1622
= 573 127
imp 16168 89
all 16169
imp 16170 89
spec 16169 1 1622
+ 572 5
= 16173 1
= 1 148
refl 150
law 16176
subst 16175 150 17 1622 16177
subst 315 17 150 16178 5164
= 16173 143
+ 51 3736
+ 127 208
+ 142 6
= 1 16183
= 16183 1
+ 127 265
+ 142 5505
= 16187 1
+ 51 128
+ 51 3537
= 16190 265
refl 16189
law 16192
subst 16191 128 3736 16017 16193
+ 142 265
+ 51 143
= 16195 16196
spec 5755 51 5756
spec 16197 1 16198
subst 16188 16189 16181 16194 16199
= 16183 143
refl 16182
law 16202
subst 16201 208 265 7988 16203
subst 16185 16186 16181 16200 16204
subst 16184 16182 16181 16205 16203
+ 6140 1
+ 5487 5
= 16208 1
+ 5487 1
= 16210 16196
spec 7373 127 7374
spec 16211 1 16212
subst 16209 16189 16181 16194 16213
= 16173 13
refl 594
law 16216
subst 16215 277 6140 6365 16217
subst 16174 16207 16181 16214 16218
subst 16174 16181 16182 16206 16219
subst 16180 208 5 8745 16220
subst 16174 150 17 16179 16221
mp 6970 16172 16222
intro 16223
mp 16171 1622 16224
intro 16225
gen 16226
mp 211 16167 16227
intro 16228
dne 16229
mp 6973 1622 16230
intro 16231
= 127 128
= 1 6351
refl 7944
law 16235
subst 16234 7944 17 8361 16236
subst 16233 0 1 10604 16237
subst 10799 25 5 1622 16238
mp 37 1622 16239
intro 16240
dne 16241
mp 6973 1622 16242
intro 16243
mp 207 16232 16244
intro 16245
dne 16246
mp 6973 1622 16247
intro 16248
gen 16249
mp 122 1622 16250
intro 16251
dne 16252
intro 16253
intro 16254
gen 16255
gen 16256
mp 226 16166 16257
intro 16258
imp 201 89
= 8 183
imp 16261 89
all 16262
imp 16263 89
imp 16260 16264
all 16265
imp 221 16266
all 16267
imp 112 89
imp 16269 248
all 16270
ind 221
mp 112 1622 6981
intro 16273
dne 16274
intro 16275
gen 16276
mp 16271 16272 16277
spec 190 1 1622
spec 189 17 16279
spec 15829 1 1622
imp 1375 12966
spec 190 17 1622
spec 16282 1 16283
mp 136 16284 1622
subst 4003 208 5 8745 16285
mp 6973 1622 16286
intro 16287
mp 1193 16281 16288
mp 1189 16280 16289
subst 9580 208 5 8745 16290
mp 12045 1622 16291
intro 16292
gen 16293
mp 211 16167 16294
intro 16295
dne 16296
mp 16264 1622 16297
intro 16298
spec 112 6 1622
subst 9509 0 1 10604 16300
mp 16264 1622 16301
intro 16302
mp 207 16299 16303
intro 16304
dne 16305
intro 16306
gen 16307
intro 16308
gen 16309
mp 16268 16278 16310
mp 222 16259 16311
intro 16312
imp 16120 89
= 6 208
imp 16315 89
all 16316
imp 16317 89
imp 16314 16318
imp 213 16319
all 16320
imp 13566 89
= 0 208
imp 16323 89
all 16324
imp 16325 89
imp 16322 16326
ind 213
mp 13566 1622 10675
intro 16329
dne 16330
intro 16331
mp 16327 16328 16332
= 208 208
spec 16316 1 1622
refl 208
law 16336
mp 16334 16335 16337
intro 16338
intro 16339
intro 16340
gen 16341
mp 16321 16333 16342
mp 214 16313 16343
intro 16344
mp 201 16152 1622
spec 125 1 1622
spec 124 5 16347
subst 340 5 1 1622 1933
mp 1812 16348 16349
mp 219 16346 16350
mp 3988 3989 16351
intro 16352
intro 16353
gen 16354
gen 16355
mp 205 16345 16356
intro 16357
nz 1
law 16359
= 16118 7942
+ 1 6
= 16362 7974
= 6 0
imp 16363 16364
+ 1 183
= 16366 13
= 183 5
imp 16367 16368
all 16369
spec 46 208 1622
spec 16370 0 16371
spec 16365 5 16372
= 16133 1
= 1 7944
refl 7942
law 16376
subst 16375 7942 5 7948 16377
subst 7920 5 7942 16378 1622
+ 17 5505
= 16380 1
+ 17 265
= 16382 7930
spec 5597 51 5598
spec 16383 1 16384
subst 16381 6829 7917 7928 16385
= 16133 25
subst 16387 208 265 7988 16138
subst 16374 6828 7917 16386 16388
subst 16374 7917 7 7963 16389
subst 16374 7 7942 16379 16390
mp 16361 16373 16391
mp 16120 16360 16392
mp 89 1622 16393
intro 16394
gen 16395
mp 194 1622 16396
intro 16397
dne 16398
intro 16399
gen 16400
mp 197 16358 16401
intro 16402
spec 12984 1 1622
+ 277 5
= 16405 208
= 1 150
refl 25
law 16408
subst 16407 25 5 1622 16409
subst 340 5 25 16410 1933
= 16405 1
+ 51 42
s 25
s 150
= 1 16415
= 16415 1
+ 42 51
+ 14442 51
= 16419 1
+ 1 7921
spec 6830 17 6832
+ 1 7939
+ 5 6347
= 16424 8
refl 16423
law 16426
subst 16425 7939 7921 8356 16427
+ 14442 1
= 16429 5595
spec 22 17 5286
spec 16430 51 16431
subst 16420 16423 16421 16428 16432
subst 16420 16421 16413 16422 16433
s 42
= 1 16419
+ 42 0
s 16437
+ 14442 0
s 16439
= 16440 208
add0 42
law 16442
refl 16438
law 16444
subst 16441 16437 42 16443 16445
addS 42 0
law 16447
subst 16420 16438 16435 16446 16448
refl 16418
law 16450
subst 16436 16418 16435 16449 16451
= 16415 208
refl 16414
law 16454
subst 16453 25 42 14476 16455
subst 16417 16435 16418 16452 16456
subst 16417 16418 16413 16434 16457
subst 16416 16414 16413 16458 16455
+ 6140 5
= 16460 1
+ 51 150
= 16462 265
refl 7930
law 16464
subst 16463 25 42 14476 16465
= 16207 16189
spec 7373 17 7374
spec 16467 1 16468
subst 16461 7930 16413 16466 16469
= 16405 13
refl 184
law 16472
subst 16471 183 7921 8371 16473
subst 16412 7929 16413 16470 16474
subst 16412 16413 16414 16459 16475
subst 16406 25 5 16411 16476
mp 185 16404 16477
intro 16478
mp 12986 1622 16479
intro 16480
gen 16481
mp 122 1622 16482
intro 16483
dne 16484
intro 16485
gen 16486
gen 16487
mp 191 16403 16488
intro 16489
spec 145 1 1622
+ 128 5
= 16492 18
= 6064 128
= 3537 127
imp 16494 16495
= 3398 8
= 3397 5
imp 16497 16498
all 16499
spec 40 128 1622
spec 16500 17 16501
spec 16496 5 16502
+ 3537 17
= 16504 1
+ 1 14442
+ 148 5
= 1 16507
= 16507 1
+ 14735 5
= 16510 1
+ 5 3736
spec 32 127 5613
+ 17 3537
= 16514 25
refl 5595
law 16516
subst 16515 128 3736 16017 16517
+ 14735 1
+ 17 143
= 16519 16520
spec 5243 127 5244
spec 16521 1 16522
subst 16511 5595 16512 16518 16523
subst 16511 16512 16506 16513 16524
= 16507 13
refl 174
law 16527
subst 16526 150 14442 14760 16528
subst 16509 16429 16506 16525 16529
subst 16508 174 16506 16530 16528
+ 3736 5
+ 15940 17
= 16533 1
+ 1 150
+ 5 148
= 16536 8
refl 16535
law 16538
subst 16537 150 14442 14760 16539
+ 15940 1
= 16541 5764
spec 22 127 5286
spec 16542 5 16543
subst 16534 16535 16506 16540 16544
= 16504 42
refl 16492
law 16547
subst 16546 128 3736 16017 16548
subst 16505 16532 16506 16545 16549
subst 16505 16506 174 16531 16550
subst 16505 174 18 1622 16551
mp 16493 16503 16552
mp 129 16491 16553
intro 16554
mp 147 1622 16555
intro 16556
gen 16557
mp 177 1622 16558
intro 16559
dne 16560
intro 16561
gen 16562
gen 16563
gen 16564
mp 182 16490 16565
intro 16566
+ 11810 1
= 16568 161
imp 16569 89
all 16570
imp 16571 89
* 730 142
+ 16573 1
= 16574 11810
imp 16575 89
all 16576
imp 16577 89
+ 5974 474
+ 11810 16579
= 16580 161
spec 16576 16579 1622
+ 749 64
+ 16573 16583
= 16584 1134
= 1 5127
refl 1299
law 16587
subst 16586 1299 142 1622 16588
subst 4647 142 1299 16589 4649
* 5127 5
+ 749 16591
+ 16573 16592
* 5127 1
= 16593 16594
= 1 3537
refl 128
law 16597
subst 16596 128 17 1622 16598
subst 315 17 128 16599 5164
= 16593 1
+ 5974 1511
+ 1916 16602
+ 64 16603
* 1299 128
* 5127 3537
= 1 16606
= 16606 1
+ 5 438
* 16609 3736
+ 17 730
* 16611 15940
= 16612 1
+ 64 5974
+ 1916 1511
+ 16614 16615
+ 5997 749
+ 946 2171
+ 16617 16618
= 16619 1
+ 5974 16615
+ 64 16621
+ 749 16618
+ 5997 16623
= 16624 6015
+ 749 5213
+ 946 7358
= 16626 16627
spec 8415 1916 8416
spec 16628 1511 16629
refl 16622
law 16631
subst 16625 16621 16603 16630 16632
+ 16617 1
= 16634 16039
spec 6131 5974 6132
spec 16635 16615 16636
subst 16620 16622 16604 16633 16637
* 5 3736
* 438 3736
+ 16639 16640
* 17 15940
* 730 15940
+ 16642 16643
= 16644 1
+ 16614 16640
+ 16617 16643
= 16647 16634
= 16643 1
+ 441 11810
+ 5823 16573
= 16651 1
+ 1916 11810
+ 946 16573
= 16654 5213
spec 5830 127 5831
refl 16653
law 16657
subst 16655 11810 1511 16656 16658
+ 1 16573
= 16651 16660
refl 16650
law 16662
subst 16661 441 1916 5832 16663
subst 16652 16653 16615 16659 16664
* 730 8
+ 5823 5829
= 16666 16667
spec 15224 1 15225
spec 16668 127 16669
subst 16649 16650 16615 16665 16670
refl 16646
law 16672
subst 16648 16640 16615 16671 16673
+ 1 16643
= 16644 16675
= 16642 1
+ 59 5974
+ 69 749
= 16679 8235
refl 16678
law 16681
subst 16680 59 64 7418 16682
spec 5355 1 5356
spec 72 127 16684
subst 16677 16678 16614 16683 16685
refl 16641
law 16687
subst 16676 16639 16614 16686 16688
subst 16645 16646 16616 16674 16689
* 16611 1
+ 70 5829
= 16691 16692
* 150 1
+ 321 59
= 16694 16695
all 16696
spec 80 5 1622
spec 16697 438 16698
spec 16693 3736 16699
subst 16613 16641 16616 16690 16700
subst 16613 16616 16604 16638 16701
* 16609 128
* 16611 3537
= 16704 16691
refl 16703
law 16706
subst 16705 128 3736 16017 16707
* 1 3537
= 16606 16709
spec 5449 5 5450
refl 16605
law 16712
subst 16710 1299 16609 16711 16713
subst 16608 16703 16610 16708 16714
subst 16608 16610 16604 16702 16715
subst 16607 16605 16604 16716 16713
+ 1916 5974
+ 64 16718
+ 1511 16719
+ 946 749
+ 5997 16721
+ 2171 16722
= 16723 1
+ 1511 16718
+ 64 16725
+ 2171 16721
+ 5997 16727
= 16728 6015
= 16727 1
+ 1511 5974
+ 1916 16731
+ 2171 749
+ 946 16733
= 16734 5213
+ 2171 1
+ 1 2171
= 16736 16737
spec 15 1511 1622
spec 16738 5974 16739
refl 16732
law 16741
subst 16735 16731 16602 16740 16742
+ 2171 5213
+ 946 16736
= 16744 16745
+ 2206 8
+ 2206 1
+ 5 16748
= 16747 16749
all 16750
spec 34 1511 1622
spec 16751 1916 16752
spec 16746 5974 16753
subst 16730 16732 16603 16743 16754
refl 16726
law 16756
subst 16729 16725 16603 16755 16757
+ 2171 6015
+ 5997 16736
= 16759 16760
spec 16751 64 16752
spec 16761 16718 16762
subst 16724 16726 16604 16758 16763
* 1299 1
+ 5974 16765
+ 1511 16766
+ 2171 16592
= 16768 16736
= 16592 1
+ 64 1916
+ 5974 16771
+ 5997 946
+ 749 16773
= 16774 1
+ 5974 1916
+ 64 16776
+ 749 946
+ 5997 16778
= 16779 6015
spec 8236 1916 8237
refl 16777
law 16782
subst 16780 16776 16718 16781 16783
spec 16040 1916 16041
subst 16775 16777 16719 16784 16785
= 16592 7358
= 16591 1
* 16609 1
* 16611 5
= 16790 1
+ 59 441
+ 69 5823
= 16793 1
+ 64 441
+ 5997 5823
= 16796 6015
refl 16795
law 16798
subst 16797 441 1916 5832 16799
= 16793 5836
refl 16792
law 16802
subst 16801 59 64 7418 16803
subst 16794 16795 16771 16800 16804
spec 16693 1 16699
subst 16791 16792 16771 16805 16806
= 16591 64
refl 16765
law 16809
subst 16808 1299 16609 16711 16810
subst 16788 16789 16771 16807 16811
refl 16766
law 16813
subst 16787 16765 16771 16812 16814
subst 16770 16772 16719 16786 16815
refl 16767
law 16817
subst 16769 16766 16719 16816 16818
+ 1 16592
= 16593 16820
+ 11810 16766
refl 16822
law 16823
subst 16821 11810 1511 16656 16824
subst 16601 16767 16720 16819 16825
subst 16601 16720 16604 16764 16826
subst 16601 16604 16605 16717 16827
subst 16595 128 17 16600 16828
subst 16585 1299 142 16590 16829
mp 16581 16582 16830
intro 16831
mp 16578 1622 16832
intro 16833
gen 16834
mp 131 1622 16835
intro 16836
dne 16837
mp 16572 1622 16838
intro 16839
gen 16840
mp 146 1622 16841
intro 16842
dne 16843
intro 16844
intro 16845
gen 16846
gen 16847
gen 16848
gen 16849
mp 173 16567 16850
intro 16851
+ 438 127
+ 16853 1
= 16854 148
imp 16855 89
all 16856
imp 16857 89
+ 730 142
+ 16859 1
= 16860 16853
imp 16861 89
all 16862
imp 16863 89
+ 16853 8
= 16865 148
spec 16862 8 1622
+ 16859 18
= 16868 3736
+ 5127 1
= 16868 16870
= 16868 1
+ 127 438
+ 5 16873
+ 1 16874
+ 1299 128
+ 5127 3537
= 1 16877
= 16877 1
+ 16609 3736
+ 16611 15940
= 16881 1
+ 1 16873
+ 5 16883
spec 32 16873 5613
+ 438 3736
+ 5 16886
+ 730 15940
+ 17 16888
= 16889 25
= 16888 1
+ 1 16853
+ 5 16859
= 16893 8
spec 5449 127 5450
refl 16892
law 16896
subst 16894 16853 16873 16895 16897
+ 1035 8
+ 5 3474
= 16899 16900
all 16901
spec 34 438 1622
spec 16902 1 16903
spec 14433 127 16904
subst 16891 16892 16883 16898 16905
refl 16887
law 16907
subst 16890 16886 16883 16906 16908
+ 16611 1
+ 17 3459
= 16910 16911
spec 5243 438 5244
spec 16912 3736 16913
subst 16882 16887 16884 16909 16914
subst 16882 16884 16875 16885 16915
+ 16609 128
+ 16611 3537
= 16918 16910
refl 16917
law 16920
subst 16919 128 3736 16017 16921
+ 1 3537
= 16877 16923
refl 16876
law 16925
subst 16924 1299 16609 16711 16926
subst 16879 16917 16880 16922 16927
subst 16879 16880 16875 16916 16928
subst 16878 16876 16875 16929 16926
+ 16873 13
+ 142 730
+ 16932 5296
= 16933 1
+ 1 16609
+ 127 16935
+ 5 16611
+ 142 16937
= 16938 1
+ 127 16609
+ 1 16940
+ 142 16611
+ 5 16942
= 16943 8
+ 142 25
= 16945 16520
spec 5755 5 5756
spec 16946 438 16947
refl 16941
law 16949
subst 16944 16940 16874 16948 16950
spec 5765 16609 5766
subst 16939 16941 16875 16951 16952
+ 438 13
+ 127 16954
+ 730 5296
+ 142 16956
= 16957 143
= 16956 1
+ 1 1299
+ 5 5127
= 16961 8
refl 16960
law 16963
subst 16962 1299 16609 16711 16964
spec 14433 5 16904
subst 16959 16960 16935 16965 16966
refl 16955
law 16968
subst 16958 16954 16935 16967 16969
+ 16932 1
+ 142 3459
= 16971 16972
= 14956 5752
all 16974
spec 23 127 1622
spec 16975 438 16976
spec 16973 13 16977
subst 16934 16955 16936 16970 16978
subst 16934 16936 16875 16953 16979
+ 16873 8
+ 16932 18
= 16982 16971
refl 16981
law 16984
subst 16983 8 13 5555 16985
+ 1 18
= 16868 16987
refl 16865
law 16989
subst 16988 16853 16873 16895 16990
subst 16872 16981 16931 16986 16991
subst 16872 16931 16875 16980 16992
subst 16872 16875 16876 16930 16993
subst 16871 128 17 16600 16994
subst 16869 1299 142 16590 16995
mp 16866 16867 16996
intro 16997
mp 16864 1622 16998
intro 16999
gen 17000
mp 131 1622 17001
intro 17002
dne 17003
mp 16858 1622 17004
intro 17005
gen 17006
mp 146 1622 17007
intro 17008
dne 17009
intro 17010
intro 17011
gen 17012
gen 17013
gen 17014
gen 17015
mp 160 16852 17016
intro 17017
= 5763 17
spec 10761 8 1622
+ 438 18
= 17021 1
= 17021 13
= 1 3397
subst 17024 3537 127 1622 3544
refl 127
law 17026
subst 7164 127 3537 17025 17027
+ 1 15940
+ 3397 5
= 1 17030
= 17030 1
+ 3733 5
= 17033 1
+ 5 5290
spec 32 142 5613
+ 17 1299
= 17037 25
spec 5520 1 5521
refl 5764
law 17040
subst 17038 143 5290 17039 17041
+ 3733 1
+ 17 3447
= 17043 17044
spec 5243 142 5244
spec 17045 1 17046
subst 17034 5764 17035 17042 17047
subst 17034 17035 17029 17036 17048
= 17030 13
spec 5520 5 5521
refl 6064
law 17052
subst 17050 3537 15940 17051 17053
subst 17032 16541 17029 17049 17054
subst 17031 6064 17029 17055 17053
+ 142 13
+ 438 5296
= 17058 1
+ 5 3397
= 17060 8
refl 16923
law 17062
subst 17061 3537 15940 17051 17063
spec 14434 1 14435
spec 5754 5 17065
subst 17059 16923 17029 17064 17066
= 17021 3447
refl 5763
law 17069
subst 17068 8 13 5555 17070
subst 17022 17057 17029 17067 17071
subst 17022 17029 6064 17056 17072
subst 17023 3537 127 17028 17073
subst 17022 128 17 16600 17074
mp 17019 17020 17075
intro 17076
mp 10763 1622 17077
intro 17078
gen 17079
mp 131 1622 17080
intro 17081
dne 17082
mp 4791 1622 17083
intro 17084
gen 17085
mp 131 1622 17086
intro 17087
dne 17088
intro 17089
intro 17090
gen 17091
gen 17092
gen 17093
mp 141 17018 17094
intro 17095
= 7942 1
spec 121 0 1622
= 7944 1
subst 17099 5 1 1622 7948
mp 17097 17098 17100
intro 17101
intro 17102
gen 17103
gen 17104
mp 126 17096 17105
intro 17106
= 7969 208
spec 115 51 1622
= 1 6
subst 17110 208 265 7988 16337
subst 7973 265 208 17111 7971
mp 17108 17109 17112
intro 17113
gen 17114
mp 118 17107 17115
intro 17116
spec 110 1 1622
mp 3 17118 12694
intro 17119
gen 17120
mp 113 17117 17121
intro 17122
= 7974 1
spec 105 0 1622
mp 17124 17125 7978
intro 17126
gen 17127
mp 108 17123 17128
intro 17129
* 1 0
= 17131 0
spec 100 0 1622
mul0 1
law 17134
mp 17132 17133 17135
intro 17136
gen 17137
mp 103 17130 17138
intro 17139
spec 95 1 1622
mp 56 17141 5906
intro 17142
gen 17143
mp 98 17140 17144
intro 17145
spec 90 51 1622
mp 53 17147 5400
intro 17148
gen 17149
mp 93 17146 17150
intro 17151
* 69 208
* 17 236
= 17153 17154
imp 84 17155
all 17156
* 59 0
* 5 17131
= 17158 17159
ind 84
* 69 0
= 17162 1
= 10689 70
= 1 13568
refl 17131
law 17166
subst 17165 17131 0 17135 17167
refl 13568
law 17169
subst 17164 0 17131 17168 17170
= 1 10689
mul0 5
law 17173
subst 17172 13568 0 17174 17170
subst 10667 13568 17159 17171 17175
mul0 59
law 17177
subst 17163 0 17159 17176 17178
mp 17160 17161 17179
* 541 6
= 17181 1
+ 82 69
* 541 5
+ 17184 541
= 17185 1
+ 83 69
+ 8667 541
= 17188 1
+ 59 5
* 17 17190
+ 69 17
* 127 17192
= 17193 321
= 1 15914
mulS 5 1
law 17196
refl 236
law 17198
subst 17195 236 17190 17197 17199
refl 17191
law 17201
subst 17194 17190 236 17200 17202
= 1 17193
* 127 300
+ 8667 321
= 17205 17206
spec 6198 59 6199
spec 17207 5 17208
subst 17204 17191 17187 17209 17202
subst 17189 17191 17154 17203 17210
= 17185 7723
refl 17183
law 17213
subst 17212 82 83 1622 17214
subst 17186 17187 17154 17211 17215
mulS 69 1
law 17217
subst 17182 17183 17154 17216 17218
intro 17219
gen 17220
mp 17157 17180 17221
gen 17222
gen 17223
mp 87 17152 17224
intro 17225
* 14921 5
= 17227 1
* 1 18
* 5 14921
= 17230 1
+ 2080 64
+ 5974 5997
= 17233 1
+ 70 64
+ 163 5997
= 17236 10639
spec 66 1 1622
spec 65 5 17238
refl 17235
law 17240
subst 17237 64 59 17239 17241
= 17233 15993
spec 65 17 17238
refl 17232
law 17245
subst 17243 2080 70 17244 17246
subst 17234 17235 77 17242 17247
* 5 128
+ 5974 59
= 17249 17250
spec 73 17 5392
spec 17251 5 17252
subst 17231 17232 77 17248 17253
* 14921 1
* 1 14921
= 17255 17256
spec 66 18 1622
spec 17257 1 17258
subst 17228 17229 77 17254 17259
gen 17260
gen 17261
gen 17262
mp 81 17226 17263
intro 17264
* 17 16118
+ 69 235
= 17266 17267
imp 72 17268
all 17269
* 5 7974
+ 59 13568
= 17271 17272
ind 72
* 17 7942
= 17275 1
= 69 1
+ 59 0
+ 69 0
= 17279 300
refl 17278
law 17281
subst 17280 0 13568 17175 17282
= 1 17279
add0 59
law 17285
subst 17284 17278 59 17286 17282
subst 17277 17278 17272 17283 17287
= 17275 70
refl 17271
law 17290
subst 17289 7974 1 7978 17291
subst 17276 59 17272 17288 17292
mp 17273 17274 17293
* 127 16133
= 17295 1
* 17 9
* 127 16131
= 17298 1
+ 68 17
* 127 18
+ 17301 127
= 17302 1
+ 71 17
+ 541 163
+ 17305 127
= 17306 1
+ 70 17
+ 69 17308
+ 163 127
+ 541 17310
= 17311 542
mulS 17 1
law 17313
subst 15835 235 17308 17314 15837
refl 17309
law 17316
subst 17312 17308 235 17315 17317
+ 17305 1
+ 541 10639
= 17319 17320
+ 12746 1
+ 599 8
= 17322 17323
all 17324
spec 23 69 1622
spec 17325 70 17326
spec 17321 17 17327
subst 17307 17309 17267 17318 17328
= 17302 3736
refl 17300
law 17331
subst 17330 68 71 1622 17332
subst 17303 17304 17267 17329 17333
mulS 17 8
law 17335
subst 17299 17300 17267 17334 17336
= 17295 321
refl 17266
law 17339
subst 17338 16118 9 16136 17340
subst 17296 17297 17267 17337 17341
intro 17342
gen 17343
mp 17270 17294 17344
gen 17345
gen 17346
mp 75 17265 17347
intro 17348
= 236 10453
imp 65 17350
all 17351
= 17131 48
ind 65
= 13568 1
subst 10624 48 0 10622 10626
subst 17355 0 48 17356 17135
mp 17353 17354 17357
= 15914 1
= 17192 1
+ 64 5
* 6 17
= 1 17362
spec 62 1 1622
spec 61 5 17364
refl 10453
law 17366
subst 17363 10453 17361 17365 17367
= 17192 42
refl 17190
law 17370
subst 17369 59 64 1622 17371
subst 17360 17361 10453 17368 17372
subst 17359 17190 10453 17373 17197
intro 17374
gen 17375
mp 17352 17358 17376
gen 17377
mp 67 17349 17378
intro 17379
* 6 208
+ 236 208
= 17381 17382
imp 61 17383
all 17384
+ 17131 0
= 15619 17386
ind 61
= 15623 1
+ 13568 0
= 1 17390
add0 17131
law 17392
refl 17386
law 17394
subst 17391 17386 17131 17393 17395
subst 10667 17131 17386 17396 17168
subst 17389 0 17386 17397 15627
mp 17387 17388 17398
* 183 6
= 17400 1
+ 8200 183
= 17402 1
+ 60 6
+ 69 5
+ 17405 183
= 17406 1
+ 60 5
s 17408
+ 17405 17
s 17410
= 17411 1
+ 17190 1
s 17413
+ 17192 5
s 17415
= 17416 1
+ 17190 208
+ 17192 6
= 17419 16362
refl 17418
law 17421
subst 17420 17190 236 17200 17422
= 1 17419
addS 17190 1
law 17425
subst 17424 17418 17414 17426 17422
subst 17417 17418 17382 17423 17427
= 17411 208
+ 17405 1
+ 300 5
= 17430 17431
+ 1282 1
+ 542 5
= 17433 17434
all 17435
spec 29 59 1622
spec 17436 1 17437
spec 17432 5 17438
refl 17409
law 17440
subst 17429 17408 17413 17439 17441
subst 17412 17414 17382 17428 17442
addS 60 5
law 17444
subst 17407 17409 17382 17443 17445
= 17402 16366
subst 17447 58 60 1622 15744
subst 17403 17404 17382 17446 17448
mulS 6 1
law 17450
subst 17401 15742 17382 17449 17451
intro 17452
gen 17453
mp 17385 17399 17454
gen 17455
mp 63 17380 17456
intro 17457
* 51 208
= 17459 208
imp 56 17460
all 17461
* 51 0
= 17463 0
ind 56
mul0 51
law 17466
mp 17464 17465 17467
* 51 6
= 17469 1
+ 55 51
+ 927 51
= 17472 1
+ 55 0
s 17474
+ 927 0
s 17476
= 17477 1
s 55
= 928 208
refl 17479
law 17481
subst 17480 55 1 1622 17482
= 17477 208
add0 55
law 17485
refl 17475
law 17487
subst 17484 17474 55 17486 17488
subst 17478 17479 208 17483 17489
addS 55 0
law 17491
subst 17473 17475 208 17490 17492
mulS 51 1
law 17494
subst 17470 17471 208 17493 17495
intro 17496
gen 17497
mp 17462 17468 17498
mp 57 17458 17499
intro 17500
= 5338 1
+ 17131 1
+ 13568 5
= 17504 1
= 17504 13
refl 17503
law 17507
subst 17506 17131 0 17135 17508
subst 17505 2 1 12694 17509
mulS 1 0
law 17511
subst 17502 17503 1 17510 17512
gen 17513
mp 54 17501 17514
intro 17515
* 0 208
= 17517 0
imp 49 17518
all 17519
* 0 0
= 17521 0
ind 49
mul0 0
law 17524
mp 17522 17523 17525
* 0 6
= 17527 1
+ 48 0
+ 10623 0
= 17530 1
add0 48
law 17532
subst 17531 48 0 1622 17533
mulS 0 1
law 17535
subst 17528 17529 0 17534 17536
intro 17537
gen 17538
mp 17520 17526 17539
mp 50 17516 17540
intro 17541
= 128 25
imp 17543 11058
= 143 8
imp 17545 12765
all 17546
spec 40 17 1622
spec 17547 5 17548
spec 17544 1 17549
= 150 1
= 14442 1
spec 14 5 7970
subst 17552 13 8 17553 1622
subst 17551 42 8 17554 14476
mp 36 17550 17555
intro 17556
gen 17557
gen 17558
gen 17559
mp 47 17542 17560
intro 17561
+ 17 208
= 17563 16118
imp 17564 37
imp 38 17565
all 17566
= 7942 7974
imp 17568 119
ind 38
subst 17099 7974 1 7978 1622
subst 615 7942 1 17571 16378
intro 17572
mp 17569 17570 17573
= 16414 9
inj 25 8
law 17576
+ 127 6
= 17578 1
subst 17579 16118 9 16136 1622
= 1 17578
addS 17 1
law 17582
refl 17563
law 17584
subst 17581 17563 16414 17583 17585
subst 16417 17563 9 17580 17586
mp 17575 17577 17587
mp 36 1622 17588
intro 17589
intro 17590
gen 17591
mp 17567 17574 17592
gen 17593
gen 17594
mp 41 17562 17595
intro 17596
+ 127 18
= 17598 1
+ 14921 5
= 17600 1
+ 5296 1
+ 15006 1
= 17603 6042
spec 5243 17 5244
spec 17604 1 17605
= 17600 13
spec 3737 5 3738
refl 19
law 17609
subst 17607 18 5296 17608 17610
subst 17601 17602 31 17606 17611
= 1 17600
+ 14921 1
= 17614 6041
spec 6066 5 6067
spec 17615 1 17616
subst 17613 19 20 17617 17610
subst 17599 19 31 17612 17618
gen 17619
gen 17620
gen 17621
mp 35 17597 17622
intro 17623
+ 17 13
+ 150 17
= 1 17626
spec 6066 1 6067
spec 5242 5 17628
refl 26
law 17630
subst 17627 26 17625 17629 17631
= 17598 128
refl 20
law 17634
subst 17633 8 13 5555 17635
subst 17599 17625 26 17632 17636
subst 17601 20 26 17637 17617
gen 17638
gen 17639
gen 17640
mp 30 17624 17641
intro 17642
+ 18 208
+ 17 16118
= 17644 17645
imp 21 17646
all 17647
+ 8 0
+ 5 7974
= 17649 17650
ind 21
+ 18 0
= 17653 1
= 18 25
= 1 7942
refl 7974
law 17657
subst 17656 7974 1 7978 17658
refl 8
law 17660
subst 17655 1 7974 17659 17661
add0 8
law 17663
subst 17654 8 17650 17662 17664
mp 17651 17652 17665
+ 14921 6
= 17667 1
s 19
s 17600
= 17670 1
s 20
s 17598
= 17673 1
+ 17 9
+ 127 16131
= 17676 128
refl 17675
law 17678
subst 17677 9 16118 16139 17679
= 1 17676
addS 17 8
law 17682
subst 17681 17675 17672 17683 17679
subst 17674 17675 17645 17680 17684
= 17670 208
refl 17669
law 17687
subst 17686 19 20 1622 17688
subst 17671 17672 17645 17685 17689
addS 18 1
law 17691
subst 17668 17669 17645 17690 17692
intro 17693
gen 17694
mp 17648 17666 17695
gen 17696
gen 17697
mp 24 17643 17698
intro 17699
= 16118 7912
imp 14 17701
all 17702
= 7974 2
ind 14
= 1 14946
refl 2
law 17707
subst 17706 2 1 12694 17708
subst 17097 1 2 17709 7978
mp 17704 17705 17710
s 13
= 1 7915
spec 11 1 1622
spec 10 5 17714
subst 17713 7912 17712 17715 7990
= 16131 208
refl 9
law 17718
subst 17717 8 13 1622 17719
subst 16132 17712 7912 17716 17720
subst 16374 9 7912 17721 16136
intro 17722
gen 17723
mp 17703 17711 17724
gen 17725
mp 16 17700 17726
intro 17727
+ 6 208
s 16118
= 17729 17730
imp 10 17731
all 17732
+ 208 0
= 17734 7975
ind 10
+ 6 0
= 17737 1
subst 16315 1 7974 17659 16337
add0 208
law 17740
subst 17738 208 7975 17739 17741
mp 17735 17736 17742
+ 183 6
= 17744 1
s 7
s 7918
= 17747 1
s 9
s 16131
= 17750 208
refl 17749
law 17752
subst 17751 9 16118 16139 17753
= 17747 208
refl 17746
law 17756
subst 17755 7 9 1622 17757
subst 17748 17749 17730 17754 17758
addS 6 1
law 17760
subst 17745 17746 17730 17759 17761
intro 17762
gen 17763
mp 17733 17743 17764
gen 17765
mp 12 17728 17766
intro 17767
+ 0 208
= 17769 208
imp 3 17770
all 17771
+ 0 0
= 17773 0
ind 3
add0 0
law 17776
mp 17774 17775 17777
+ 0 6
= 17779 1
s 2
s 14946
= 17782 208
refl 17781
law 17784
subst 17783 2 1 1622 17785
addS 0 1
law 17787
subst 17780 17781 208 17786 17788
intro 17789
gen 17790
mp 17772 17778 17791
mp 4 17768 17792"
open CloudPowKernel.ReplayBlock
theorem goalOk : allowed CloudPowKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take CloudPowKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take CloudPowKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take CloudPowKernel.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take CloudPowKernel.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take CloudPowKernel.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take CloudPowKernel.Theory.pa part4.rest 14
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take CloudPowKernel.Theory.pa part5.rest 12
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take CloudPowKernel.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take CloudPowKernel.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take CloudPowKernel.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take CloudPowKernel.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take CloudPowKernel.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take CloudPowKernel.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take CloudPowKernel.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done CloudPowKernel.Theory.pa target part13.rest := by decide +kernel
theorem verified : CloudPowKernel.accept CloudPowKernel.Theory.pa target certificate := 
  finish CloudPowKernel.Theory.pa target certificate goalOk
    (link CloudPowKernel.Theory.pa target (start certificate) 24 result0
    (link CloudPowKernel.Theory.pa target part0.rest 11 result1
    (link CloudPowKernel.Theory.pa target part1.rest 12 result2
    (link CloudPowKernel.Theory.pa target part2.rest 7 result3
    (link CloudPowKernel.Theory.pa target part3.rest 8 result4
    (link CloudPowKernel.Theory.pa target part4.rest 14 result5
    (link CloudPowKernel.Theory.pa target part5.rest 12 result6
    (link CloudPowKernel.Theory.pa target part6.rest 3 result7
    (link CloudPowKernel.Theory.pa target part7.rest 2 result8
    (link CloudPowKernel.Theory.pa target part8.rest 2 result9
    (link CloudPowKernel.Theory.pa target part9.rest 2 result10
    (link CloudPowKernel.Theory.pa target part10.rest 3 result11
    (link CloudPowKernel.Theory.pa target part11.rest 7 result12
    (link CloudPowKernel.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))))))))))) → False)) → False) :=
  CloudPowKernel.export_negative verified CloudPowKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0)))))))))))))) :=
  CloudPowKernel.export_correct verified CloudPowKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end CloudPowReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace CloudPowReplay
open CloudPowKernel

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

end CloudPowReplay
