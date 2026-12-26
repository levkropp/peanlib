-- Self-contained CardPAKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CardPAKernel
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

end CardPAKernel



namespace CardPAKernel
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

end CardPAKernel



namespace CardPAKernel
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

end CardPAKernel



namespace CardPAKernel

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

end CardPAKernel



namespace CardPAKernel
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

end CardPAKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CardPAKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CardPAKernel.Term.var
  | "z" => some ``CardPAKernel.Term.zero
  | "s" => some ``CardPAKernel.Term.succ
  | "+" => some ``CardPAKernel.Term.add
  | "*" => some ``CardPAKernel.Term.mul
  | "bot" => some ``CardPAKernel.Form.bot
  | "=" => some ``CardPAKernel.Form.eq
  | "in" => some ``CardPAKernel.Form.mem
  | "imp" => some ``CardPAKernel.Form.imp
  | "all" => some ``CardPAKernel.Form.allN
  | "allS" => some ``CardPAKernel.Form.allS
  | "refl" => some ``CardPAKernel.Law.refl
  | "inj" => some ``CardPAKernel.Law.injective
  | "nz" => some ``CardPAKernel.Law.nonzero
  | "add0" => some ``CardPAKernel.Law.addZero
  | "addS" => some ``CardPAKernel.Law.addSucc
  | "mul0" => some ``CardPAKernel.Law.mulZero
  | "mulS" => some ``CardPAKernel.Law.mulSucc
  | "?" => some ``CardPAKernel.Proof.hole
  | "hyp" => some ``CardPAKernel.Proof.hyp
  | "law" => some ``CardPAKernel.Proof.law
  | "intro" => some ``CardPAKernel.Proof.intro
  | "mp" => some ``CardPAKernel.Proof.app
  | "dne" => some ``CardPAKernel.Proof.dne
  | "gen" => some ``CardPAKernel.Proof.genN
  | "genS" => some ``CardPAKernel.Proof.genS
  | "spec" => some ``CardPAKernel.Proof.specN
  | "specS" => some ``CardPAKernel.Proof.specS
  | "subst" => some ``CardPAKernel.Proof.subst
  | "ind" => some ``CardPAKernel.Proof.ind
  | "comp" => some ``CardPAKernel.Proof.comp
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

end CardPAKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace CardPAKernel.ReplayBlock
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

end CardPAKernel.ReplayBlock


namespace CardReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CardPAKernel.Form :=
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
z
s 82
s 83
+ 84 2
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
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
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
* 83 107
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 26 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
* 24 107
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 26 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 3 107
imp 314 10
all 315
imp 316 10
* 1 40
s 318
= 25 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 14
= 151 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
= 32 118
imp 333 10
all 334
imp 335 10
+ 123 6
= 33 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 336 342
imp 343 10
* 6 14
s 345
+ 346 2
s 1
* 348 40
s 349
= 347 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 345
= 151 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
imp 344 363
imp 332 364
imp 317 365
all 366
all 367
all 368
= 25 4
imp 370 10
all 371
imp 372 10
* 6 2
= 374 0
imp 375 10
all 376
imp 377 10
imp 313 378
imp 373 379
all 380
all 381
imp 369 382
imp 313 383
imp 298 384
all 385
all 386
all 387
all 388
all 389
all 390
* 84 2
= 392 6
imp 393 10
all 394
imp 395 10
imp 396 10
= 85 6
imp 398 10
all 399
imp 400 10
s 84
= 32 402
imp 403 10
all 404
imp 405 10
= 374 14
imp 407 10
all 408
imp 409 10
imp 410 10
imp 406 411
imp 401 412
all 413
imp 397 414
all 415
= 85 84
imp 417 10
all 418
imp 419 10
= 32 84
imp 421 10
all 422
imp 423 10
imp 424 411
imp 401 425
all 426
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 420 431
imp 432 10
imp 396 433
all 434
* 84 14
+ 436 83
= 32 437
imp 438 10
all 439
imp 440 10
imp 378 10
imp 441 442
imp 401 443
all 444
* 84 6
+ 446 83
* 447 2
= 448 14
imp 449 10
all 450
imp 451 10
imp 452 10
= 392 14
imp 454 10
all 455
imp 456 10
imp 457 10
s 437
s 459
= 32 460
imp 461 10
all 462
imp 463 10
imp 464 442
imp 401 465
all 466
imp 458 467
imp 453 468
imp 445 469
all 470
all 471
= 85 14
imp 473 10
all 474
imp 475 10
* 6 6
= 25 477
imp 478 10
all 479
imp 480 10
= 32 14
imp 482 10
all 483
imp 484 10
imp 485 442
imp 401 486
all 487
= 208 14
imp 489 10
all 490
imp 491 10
imp 194 442
imp 401 493
all 494
imp 495 10
imp 492 496
imp 497 10
imp 498 10
imp 476 499
imp 500 10
imp 488 501
imp 481 502
imp 401 503
imp 476 504
all 505
all 506
imp 488 10
imp 410 508
imp 509 10
imp 510 10
imp 401 511
imp 512 10
= 2 83
imp 514 10
= 2 6
imp 515 516
imp 410 517
all 518
imp 519 10
imp 401 520
imp 521 10
imp 513 522
all 523
all 524
= 2 14
imp 515 526
imp 378 527
all 528
imp 529 10
imp 476 530
imp 531 10
* 348 151
s 533
= 347 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 345
= 158 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 182 547
imp 167 548
imp 150 549
all 550
all 551
all 552
= 25 107
imp 554 10
all 555
imp 556 10
* 24 26
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 33 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 522
imp 557 573
all 574
all 575
= 32 4
imp 577 10
all 578
imp 579 10
* 31 107
s 581
= 3 582
imp 583 10
all 584
imp 585 10
* 2 582
+ 587 0
= 26 588
imp 589 10
all 590
imp 591 10
imp 592 10
imp 586 593
imp 594 10
imp 595 10
imp 580 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 576 601
imp 553 602
imp 212 603
imp 344 604
imp 100 605
imp 532 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
= 186 0
imp 615 10
all 616
imp 617 10
* 14 6
= 619 208
imp 620 271
imp 618 621
all 622
all 623
all 624
= 85 82
imp 626 10
all 627
imp 628 10
imp 629 10
= 85 83
imp 631 10
all 632
imp 633 10
imp 634 10
= 85 0
imp 636 10
all 637
imp 638 10
= 2 82
imp 183 640
+ 619 2
= 642 0
imp 643 10
imp 194 644
imp 645 10
imp 646 10
all 647
imp 648 10
imp 190 649
imp 650 10
imp 641 651
imp 652 10
imp 653 194
imp 476 654
imp 639 655
all 656
all 657
all 658
= 2 2
all 660
imp 661 10
imp 659 662
imp 663 10
imp 664 10
imp 635 665
imp 666 10
imp 667 10
imp 630 668
imp 669 10
imp 670 10
imp 625 671
imp 672 10
imp 673 10
imp 614 674
imp 675 10
imp 676 10
imp 525 677
imp 678 10
imp 679 10
imp 507 680
imp 681 10
imp 682 10
imp 472 683
imp 684 10
imp 685 10
imp 435 686
imp 687 10
imp 688 10
imp 416 689
imp 690 10
imp 691 10
imp 391 692
imp 693 10
imp 694 10
imp 283 695
imp 696 10
imp 697 10
imp 81 698
imp 699 10"
noncomputable def certificate : CardPAKernel.Proof :=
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 695 394
imp 747 89
all 748
imp 749 89
* 142 127
+ 751 17
= 752 394
imp 753 89
imp 750 754
imp 755 89
= 7 394
imp 757 89
all 758
imp 759 89
* 142 5
+ 761 1
= 762 394
imp 763 89
imp 760 764
imp 765 89
= 127 5
= 17 1
imp 768 89
imp 767 769
imp 770 89
imp 766 771
imp 756 772
all 773
all 774
all 775
all 776
all 777
all 778
= 17 0
= 5 0
imp 780 781
= 7 142
imp 783 89
all 784
imp 785 89
+ 378 1
= 787 142
imp 788 89
imp 786 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 523 794
imp 795 89
imp 782 796
imp 797 89
imp 780 206
+ 163 1
= 800 142
imp 801 89
imp 786 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 523 807
imp 808 89
imp 799 809
imp 810 89
imp 811 119
imp 798 812
all 813
all 814
all 815
all 816
+ 69 1
= 818 127
imp 819 89
imp 453 820
imp 821 89
imp 822 798
all 823
all 824
all 825
all 826
= 800 17
imp 828 89
imp 786 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 523 834
imp 835 89
imp 799 836
imp 837 89
= 70 5
imp 838 839
imp 272 840
all 841
all 842
all 843
s 51
+ 845 1
* 51 542
s 847
= 846 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 51
= 549 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 51 142
s 862
= 846 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 51
= 394 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 313 542
s 877
= 184 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 17
= 549 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 695 542
imp 892 89
all 893
imp 894 89
v n9
* 313 896
s 897
= 184 898
imp 899 89
all 900
imp 901 89
v n10
* 1 898
+ 904 17
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
* 313 549
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 720 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 781 780
* 17 127
+ 929 1
= 930 5
imp 931 89
imp 453 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 255 937
imp 938 89
imp 928 939
imp 940 89
imp 839 89
all 942
imp 943 89
* 17 142
s 945
+ 946 1
s 593
v n11
* 948 949
s 950
= 947 951
imp 952 89
all 953
imp 954 89
v n12
* 1 951
+ 957 945
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
* 948 896
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 903 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 944 984
imp 985 89
imp 986 89
imp 941 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 927 995
imp 912 996
imp 895 997
all 998
all 999
all 1000
imp 1001 119
imp 654 1002
imp 891 1003
imp 876 1004
imp 861 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
* 51 394
s 1014
= 846 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 51
= 542 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
= 7 411
imp 1029 89
all 1030
imp 1031 89
* 1 411
+ 1033 5
= 542 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 313 720
s 1042
= 184 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 17
= 896 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
= 7 878
imp 1057 89
all 1058
imp 1059 89
+ 883 5
= 549 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 5 17
s 1069
+ 1070 1
s 313
* 1072 720
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 896 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1068 1087
imp 1056 1088
imp 750 1089
all 1090
all 1091
all 1092
= 184 142
imp 1094 89
all 1095
imp 1096 89
imp 1041 446
imp 1097 1098
all 1099
all 1100
imp 1093 1101
imp 1041 1102
imp 1028 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
* 845 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 846 5
imp 1117 89
all 1118
imp 1119 89
s 845
= 7 1121
imp 1122 89
all 1123
imp 1124 89
imp 298 89
imp 1125 1126
imp 1120 1127
all 1128
imp 1116 1129
all 1130
= 846 845
imp 1132 89
all 1133
imp 1134 89
= 7 845
imp 1136 89
all 1137
imp 1138 89
imp 1139 1126
imp 1120 1140
all 1141
imp 1142 89
imp 1115 1143
imp 1144 89
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1115 1148
all 1149
= 268 5
imp 1151 89
all 1152
imp 1153 89
imp 944 1154
imp 272 1155
all 1156
all 1157
all 1158
imp 201 89
imp 1160 219
all 1161
all 1162
* 845 17
+ 1164 51
= 7 1165
imp 1166 89
all 1167
imp 1168 89
imp 446 89
imp 1169 1170
imp 1120 1171
all 1172
* 845 5
+ 1174 51
* 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
= 1111 17
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
s 1165
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 1170
imp 1120 1193
all 1194
imp 1186 1195
imp 1181 1196
imp 1173 1197
all 1198
all 1199
= 5 51
imp 1201 89
= 1 51
imp 1203 89
= 1 5
imp 1204 1205
imp 298 1206
all 1207
imp 1208 89
imp 1120 1209
imp 1210 89
imp 1211 89
imp 202 1212
imp 1202 1213
imp 944 1214
all 1215
all 1216
= 846 17
imp 1218 89
all 1219
imp 1220 89
imp 201 1212
imp 1221 1222
imp 944 1223
all 1224
all 1225
* 0 0
+ 1227 1
= 1228 0
imp 1229 89
all 1230
imp 1231 89
* 51 51
= 246 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
s 369
+ 1241 1
* 6 6
= 1242 1243
imp 1244 89
all 1245
imp 1246 89
all 1247
+ 369 1
= 1249 369
imp 1250 89
all 1251
imp 1252 89
imp 1247 89
imp 1253 1254
imp 1255 89
all 1256
= 1249 17
imp 1258 89
all 1259
imp 1260 89
= 184 1243
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1261 1266
imp 1267 89
= 1249 313
imp 1269 89
all 1270
imp 1271 89
+ 1072 1
= 1273 1243
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1268 1283
all 1284
all 1285
imp 1268 89
all 1287
imp 1288 89
all 1289
= 592 127
imp 1291 89
all 1292
imp 1293 89
s 161
+ 1295 1
= 1296 163
imp 1297 89
all 1298
imp 1299 89
imp 123 1300
imp 255 1301
imp 1294 1302
all 1303
all 1304
all 1305
all 1306
= 7 369
imp 1308 89
all 1309
imp 1310 89
imp 1120 1311
all 1312
imp 1268 409
imp 1221 1314
all 1315
all 1316
all 1314
imp 1120 1318
all 1319
imp 1205 89
imp 1321 89
imp 1204 1322
imp 1323 89
imp 1324 89
imp 298 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1212 1330
imp 1120 1331
all 1332
= 48 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 206
all 1338
imp 781 89
imp 207 1340
imp 944 1341
all 1342
all 1343
imp 207 123
imp 944 1345
all 1346
all 1347
imp 409 89
imp 1120 1349
imp 1350 89
imp 1351 89
imp 298 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1212 1357
imp 1120 1358
all 1359
* 17 17
+ 1361 1
= 1362 127
imp 1363 89
all 1364
imp 1365 89
= 1249 127
imp 1367 89
all 1368
imp 1369 89
= 695 1243
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
imp 1377 123
imp 1366 1378
all 1379
all 1380
all 1381
all 1378
imp 1383 1126
imp 1120 1384
all 1385
imp 1386 89
imp 1120 1387
imp 1388 89
imp 1211 1389
imp 1389 1211
imp 1391 89
imp 1390 1392
imp 1393 89
all 1394
imp 219 1170
imp 1120 1396
all 1397
= 1 17
imp 1204 1399
imp 446 1400
all 1401
imp 1402 89
imp 1221 1403
imp 1404 89
imp 1398 1405
imp 1265 1406
imp 1221 1407
all 1408
all 1409
= 184 369
imp 1411 89
all 1412
imp 1413 89
imp 409 1170
imp 1120 1415
all 1416
imp 1417 1405
imp 1414 1418
imp 1120 1419
imp 1221 1420
all 1421
all 1422
= 70 17
imp 1424 89
all 1425
imp 1426 89
imp 453 1170
imp 1120 1428
all 1429
imp 1430 89
imp 1427 1431
imp 1432 89
imp 1433 89
imp 1221 1434
imp 1435 89
imp 1417 1436
imp 1414 1437
imp 1120 1438
imp 1221 1439
all 1440
all 1441
imp 409 1126
imp 1120 1443
all 1444
imp 1445 89
imp 1120 1446
imp 1447 89
imp 1211 1448
imp 1448 1211
imp 1450 89
imp 1449 1451
imp 1452 89
all 1453
imp 1417 89
imp 298 1455
imp 1456 89
imp 1457 89
imp 1120 1458
imp 1459 89
imp 1460 1211
all 1461
all 1462
imp 298 119
imp 944 1464
all 1465
all 1466
= 59 51
imp 1468 89
all 1469
imp 1470 89
imp 1471 1203
all 1472
imp 1471 89
imp 1211 1474
all 1475
imp 231 89
all 1477
imp 1478 89
imp 1479 206
all 1480
imp 298 298
imp 102 1482
all 1483
imp 1484 89
imp 92 1485
imp 1486 89
imp 1487 89
imp 102 1488
imp 1489 89
all 1490
imp 822 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 259 1497
all 1498
all 1499
= 1 127
imp 780 1501
+ 268 5
= 1503 142
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 453 1508
imp 1509 89
imp 523 1510
imp 1511 89
imp 1502 1512
imp 1513 89
imp 822 1514
all 1515
all 1516
all 1517
all 1518
imp 781 1399
+ 70 5
= 1521 127
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 409 1526
imp 1527 89
imp 255 1528
imp 1529 89
imp 1520 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
all 1535
all 1536
imp 446 298
imp 527 1538
all 1539
imp 1540 89
imp 298 1541
imp 1542 89
imp 1543 89
imp 446 1544
imp 1545 89
imp 527 298
imp 446 1547
all 1548
imp 1549 89
imp 446 1550
imp 1551 89
imp 1552 89
imp 298 1553
imp 1554 89
imp 1546 1555
all 1556
all 1557
all 1558
= 268 18
imp 1560 89
all 1561
imp 1562 89
imp 1563 1154
imp 272 1564
all 1565
all 1566
all 1567
imp 1563 272
imp 1154 1569
all 1570
all 1571
all 1572
+ 17 163
+ 0 268
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 944
all 1583
all 1584
* 394 5
+ 142 1586
* 394 1
+ 127 1588
= 1587 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 127 1586
+ 17 1588
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1587 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1605 1612
imp 1596 1613
all 1614
all 1615
all 1616
all 1617
+ 127 761
* 142 1
+ 17 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 17 761
+ 127 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
all 1638
all 1639
all 1640
= 1620 127
imp 1642 89
all 1643
imp 1644 89
imp 1628 1605
imp 1645 1646
all 1647
all 1648
all 1649
all 1650
imp 944 1582
all 1652
all 1653
imp 398 298
imp 527 1655
all 1656
imp 1657 89
imp 527 1658
imp 1659 89
imp 1660 89
imp 446 1661
imp 1662 89
imp 446 1655
all 1664
imp 1665 89
imp 527 1666
imp 1667 89
imp 1668 89
imp 298 1669
imp 1670 89
imp 1663 1671
imp 1596 1672
all 1673
all 1674
all 1675
all 1676
imp 781 206
imp 255 1494
imp 1679 89
imp 1678 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1514 822
imp 798 1688
imp 523 1689
all 1690
all 1691
all 1692
all 1693
imp 1514 819
imp 798 1695
all 1696
all 1697
all 1698
all 1699
+ 142 268
= 1574 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1532 1708
all 1709
all 1710
all 1711
= 127 0
= 5 17
imp 1713 1714
+ 1620 17
= 1716 127
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1097 1721
imp 1722 89
imp 389 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 398 1547
all 1728
imp 1729 89
imp 446 1730
imp 1731 89
imp 1732 89
imp 527 1733
imp 1734 89
imp 1671 1735
imp 1727 1736
all 1737
all 1738
all 1739
all 1740
imp 1546 89
all 1742
imp 1743 89
imp 405 1744
all 1745
all 1746
all 1747
all 1744
all 1749
* 378 1
= 1751 163
imp 1752 89
all 1753
imp 1754 89
imp 944 1755
all 1756
all 1757
all 1758
imp 780 89
imp 1755 944
imp 1760 1761
all 1762
all 1763
all 1764
= 268 394
imp 1766 89
all 1767
imp 1768 89
= 268 142
imp 1770 89
all 1771
imp 1772 89
= 59 542
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 1777 1778
all 1779
imp 1780 89
imp 1773 1781
imp 1782 89
imp 1783 89
imp 1769 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
= 59 945
imp 1792 89
all 1793
imp 1794 89
= 59 929
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1791 1800
imp 1786 1801
all 1802
all 1803
all 1804
all 1805
all 1806
imp 119 944
all 1808
all 1809
imp 298 1203
imp 446 1811
all 1812
= 55 17
imp 1814 89
all 1815
imp 1816 89
imp 298 1471
imp 446 1818
all 1819
imp 1820 89
imp 97 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1813 1826
all 1827
all 1828
imp 446 1203
imp 298 1830
all 1831
= 59 378
imp 1833 89
all 1834
imp 1835 89
imp 1836 446
imp 446 1836
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1832 1841
all 1842
all 1843
all 1844
imp 527 1203
imp 298 1846
all 1847
imp 1836 298
imp 298 1836
imp 1850 89
imp 1849 1851
imp 1852 89
imp 1848 1853
all 1854
all 1855
all 1856
= 846 127
imp 1858 89
all 1859
imp 1860 89
imp 1204 1501
imp 527 1862
all 1863
imp 1864 89
imp 1861 1865
imp 1866 89
imp 272 89
imp 1868 1154
imp 276 1869
imp 1869 276
imp 1871 89
imp 1870 1872
imp 1873 89
imp 1867 1874
all 1875
all 1876
all 1877
imp 944 119
imp 1808 89
imp 1879 1880
imp 1881 89
imp 1211 1882
imp 1405 1883
all 1884
all 1885
* 1072 896
s 1887
= 1071 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1069
= 903 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 927 1901
imp 912 1902
imp 895 1903
all 1904
all 1905
all 1906
imp 558 1211
imp 541 1908
all 1909
all 1910
* 6 394
s 1912
= 695 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 542 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 786 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1907 1933
imp 944 1934
imp 1068 1935
imp 861 1936
imp 1405 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
= 69 70
imp 1946 119
imp 523 1947
all 1948
all 1949
all 1950
= 846 0
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
= 846 51
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 820
imp 1962 89
imp 1682 1963
all 1964
all 1965
all 1966
imp 1682 453
imp 1221 1968
imp 1861 1969
all 1970
all 1971
all 1972
= 1 1
all 1974
imp 1975 89
imp 1973 1976
imp 1977 89
imp 1978 89
imp 1961 1979
imp 1980 89
imp 1981 89
imp 1956 1982
imp 1983 89
imp 1984 89
imp 1951 1985
imp 1986 89
imp 1987 89
imp 1945 1988
imp 1989 89
imp 1990 89
imp 1463 1991
imp 1992 89
imp 1993 89
imp 1442 1994
imp 1995 89
imp 1996 89
imp 1200 1997
imp 1998 89
imp 1999 89
imp 1150 2000
imp 2001 89
imp 2002 89
imp 1131 2003
imp 2004 89
imp 2005 89
imp 1110 2006
imp 2007 89
imp 2008 89
imp 1013 2009
imp 2010 89
hyp
mp 746 2012 2012
mp 1013 2012 2012
mp 1110 2012 2012
mp 1131 2012 2012
mp 1150 2012 2012
mp 1200 2012 2012
mp 1442 2012 2012
mp 1463 2012 2012
mp 1945 2012 2012
mp 1951 2012 2012
mp 1956 2012 2012
mp 1961 2012 2012
mp 1973 2012 2012
mp 1975 2025 2012
intro 2026
mp 1978 2024 2027
intro 2028
mp 1981 2023 2029
intro 2030
mp 1984 2022 2031
intro 2032
mp 1987 2021 2033
intro 2034
mp 1990 2020 2035
intro 2036
mp 1993 2019 2037
intro 2038
mp 1996 2018 2039
intro 2040
mp 1999 2017 2041
intro 2042
mp 2002 2016 2043
intro 2044
mp 2005 2015 2045
intro 2046
mp 2008 2014 2047
intro 2048
mp 2011 2013 2049
intro 2050
intro 2051
refl 1
law 2053
gen 2054
mp 1975 2052 2055
intro 2056
imp 665 89
imp 2058 786
spec 589 17 2012
spec 2059 1 2060
= 695 127
imp 2062 89
all 2063
imp 2064 89
spec 196 17 2012
= 695 69
imp 2067 89
all 2068
imp 2069 89
= 592 378
imp 2071 89
all 2072
imp 2073 89
= 787 5
imp 2075 89
all 2076
imp 2077 89
= 592 5
imp 2079 89
all 2080
imp 2081 89
imp 2078 2082
imp 2074 2083
+ 593 1
= 2085 17
imp 2086 89
all 2087
imp 2088 89
= 2085 5
imp 2090 89
all 2091
imp 2092 89
imp 123 2093
imp 2089 2094
all 2095
spec 140 183 2012
spec 2096 59 2097
spec 2084 17 2098
* 51 127
s 2100
+ 2101 1
= 2102 69
imp 2103 89
all 2104
imp 2105 89
= 695 2101
imp 2107 89
all 2108
imp 2109 89
= 592 863
imp 2111 89
all 2112
imp 2113 89
+ 863 1
= 2115 5
imp 2116 89
all 2117
imp 2118 89
imp 2119 2082
imp 2114 2120
* 51 17
s 2122
spec 2096 2123 2097
spec 2121 59 2124
= 183 2123
= 313 1
imp 2127 2082
spec 125 183 2012
spec 2128 2123 2129
+ 51 17
= 1 2101
= 2101 1
+ 17 51
+ 1 127
= 128 2135
spec 15 17 2012
spec 2136 51 2137
+ 127 51
= 1 2139
= 2139 1
+ 17 0
s 2142
+ 127 0
s 2144
= 2145 208
add0 17
law 2147
refl 2143
law 2149
subst 2146 2142 17 2148 2150
addS 17 0
law 2152
subst 2141 2143 183 2151 2153
refl 2134
law 2155
subst 2140 2134 183 2154 2156
= 2101 208
spec 56 17 2012
refl 2123
law 2160
subst 2158 2122 17 2159 2161
subst 2133 183 2134 2157 2162
subst 2133 2134 2131 2138 2163
subst 2132 2123 2131 2164 2161
subst 2127 2134 2131 2138 2157
subst 2127 2131 2123 2165 2166
mp 2126 2130 2167
mp 2110 2125 2168
= 818 69
imp 2170 89
all 2171
imp 2172 89
= 2115 378
imp 2174 89
all 2175
imp 2176 89
imp 2078 2119
imp 2177 2178
+ 1015 1
= 2180 17
imp 2181 89
all 2182
imp 2183 89
= 2180 5
imp 2185 89
all 2186
imp 2187 89
imp 123 2188
imp 2184 2189
all 2190
spec 140 2123 2012
spec 2191 59 2192
spec 2179 59 2193
= 2115 163
imp 2195 89
all 2196
imp 2197 89
imp 665 2198
imp 389 2199
imp 1861 2200
= 846 142
imp 2202 89
all 2203
imp 2204 89
+ 2123 1
= 2206 761
imp 2207 89
all 2208
imp 2209 89
imp 123 2210
imp 255 2211
imp 2205 2212
all 2213
= 2206 163
imp 2215 89
all 2216
imp 2217 89
imp 123 2218
imp 255 2219
imp 1861 2220
all 2221
all 2222
spec 1306 51 2012
spec 2223 5 2224
spec 2214 17 2225
spec 2201 1 2226
mp 1221 2227 2012
= 246 51
imp 2229 89
all 2230
imp 2231 89
imp 259 259
imp 2232 2233
imp 123 259
imp 255 2235
all 2236
spec 140 51 2012
spec 2237 51 2238
spec 2234 17 2239
spec 107 51 2012
mp 2232 2240 2241
= 246 845
imp 2243 89
all 2244
imp 2245 89
imp 1120 259
imp 2246 2247
spec 2237 845 2238
spec 2248 17 2249
spec 117 51 2012
mp 2246 2250 2251
mp 1861 2252 2012
mp 523 2242 2253
mp 523 2228 2254
mp 136 2255 2012
mp 2106 2194 2256
= 59 59
= 69 1
imp 2259 2078
spec 125 59 2012
spec 2260 59 2261
refl 59
law 2263
mp 2258 2262 2264
mp 2173 2257 2265
mp 2106 2169 2266
mp 2070 2099 2267
all 802
imp 2269 89
imp 811 2270
= 818 394
imp 2272 89
imp 453 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 255 2278
imp 2279 89
imp 1678 2280
imp 2281 89
all 2273
imp 2283 89
imp 2282 2284
all 2285
spec 1966 17 2012
spec 2286 5 2287
spec 2271 1 2288
mp 1682 2289 2012
mp 1963 2268 2290
mp 2065 2066 2291
intro 2292
mp 302 2061 2293
intro 2294
intro 2295
intro 2296
gen 2297
gen 2298
gen 2299
mp 1973 2057 2300
intro 2301
imp 1514 89
all 2303
= 1 142
imp 781 2305
= 1521 394
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 409 2311
imp 2312 89
imp 255 2313
imp 2314 89
imp 2306 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
spec 1536 17 2012
spec 2320 5 2321
all 789
imp 2323 89
spec 789 1 2012
imp 1713 780
+ 751 1
= 2327 394
imp 2328 89
imp 760 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 389 2334
imp 2335 89
imp 2326 2336
imp 2337 89
imp 1713 2305
+ 1620 5
= 2340 394
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 786 2345
imp 2346 89
imp 389 2347
imp 2348 89
imp 2339 2349
imp 2350 89
imp 2351 788
imp 2338 2352
= 142 0
imp 2354 781
= 246 394
imp 2356 89
all 2357
imp 2358 89
= 7 542
imp 2360 89
all 2361
imp 2362 89
* 394 17
+ 2364 1
= 2365 542
imp 2366 89
imp 2363 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2359 2372
imp 2373 89
imp 2355 2374
imp 2375 89
= 1 394
imp 2354 2377
+ 1588 5
= 2379 542
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 760 2384
imp 2385 89
imp 2359 2386
imp 2387 89
imp 2378 2388
imp 2389 89
imp 2390 763
imp 2376 2391
all 2392
= 787 549
imp 2394 89
imp 786 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 523 2400
imp 2401 89
imp 782 2402
imp 2403 89
= 1 542
imp 780 2405
= 1503 549
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 453 2411
imp 2412 89
imp 523 2413
imp 2414 89
imp 2406 2415
imp 2416 89
= 818 542
imp 2417 2418
imp 2404 2419
all 2420
all 2421
spec 1699 127 2012
spec 2422 17 2423
spec 2393 5 2424
spec 2353 1 2425
mp 798 2426 2012
mp 1514 2427 2012
mp 819 2325 2428
intro 2429
mp 2324 2012 2430
intro 2431
gen 2432
mp 2304 2322 2433
intro 2434
dne 2435
intro 2436
gen 2437
gen 2438
gen 2439
mp 1967 2302 2440
intro 2441
spec 196 51 2012
mp 1960 2443 2012
intro 2444
mp 1961 2442 2445
intro 2446
= 2 51
imp 2448 89
all 2449
imp 2450 89
imp 112 1120
imp 1955 2452
imp 123 1120
imp 1221 2454
all 2455
spec 140 845 2012
spec 2456 0 2457
spec 2453 51 2458
mp 1955 2459 2012
spec 112 51 2012
mp 2451 2460 2461
mp 1960 2443 2462
intro 2463
mp 1956 2447 2464
intro 2465
= 127 208
imp 2467 89
all 2468
spec 213 17 2012
= 0 17
= 0 1
imp 2472 89
imp 259 2473
spec 204 0 2012
spec 2474 17 2475
mp 523 2476 2012
refl 17
law 2478
subst 1501 17 0 2012 2479
mp 2471 2477 2480
intro 2481
mp 1760 2470 2482
* 127 208
= 2484 235
= 127 17
imp 2485 2486
* 142 208
= 2488 236
= 142 5
imp 2489 2490
all 2491
spec 244 17 2012
spec 2492 5 2493
spec 2487 1 2494
= 268 70
* 127 142
= 2497 1
* 5 127
= 751 1
* 1 142
= 1620 2501
spec 66 127 2012
spec 2502 5 2503
subst 2500 163 2499 2504 2012
= 1 751
spec 2502 17 2503
refl 378
law 2508
subst 2506 378 929 2507 2509
subst 2498 378 2499 2505 2510
subst 2496 127 208 2012 2511
mp 237 2495 2512
mp 37 2012 2513
intro 2514
gen 2515
mp 2469 2483 2516
intro 2517
dne 2518
intro 2519
intro 2520
gen 2521
gen 2522
gen 2523
mp 1951 2466 2524
intro 2525
* 183 720
s 2527
= 7 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 5
= 896 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
= 1620 5
imp 2542 89
all 2543
imp 2544 89
* 6 549
s 2546
= 2085 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 394
= 720 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
imp 2560 89
imp 453 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2545 2566
imp 2541 2567
all 2568
imp 393 2569
all 2570
* 591 549
s 2572
= 7 2573
imp 2574 89
all 2575
imp 2576 89
* 1 2573
+ 2578 5
= 720 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
* 6 542
s 2587
= 592 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 142
= 549 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 89
imp 760 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 1154 2607
imp 2586 2608
= 128 127
imp 2610 89
all 2611
imp 2612 89
spec 2570 17 2012
spec 107 17 2012
mp 2613 2614 2615
spec 2609 1 2616
mp 1068 2617 2012
mp 944 2618 2012
intro 2619
s 183
* 2621 720
s 2622
= 7 2623
imp 2624 89
all 2625
imp 2626 89
* 1 2623
+ 2628 5
= 896 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2627 2634
imp 2635 89
imp 317 2561
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2545 2641
imp 2636 2642
all 2643
imp 786 2644
imp 2570 2645
all 2646
= 2 127
imp 2648 89
all 2649
imp 2650 89
* 51 549
s 2652
= 7 2653
imp 2654 89
all 2655
imp 2656 89
* 1 2653
+ 2658 5
= 720 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2657 2664
imp 2665 89
= 7 0
imp 2667 89
all 2668
imp 2669 89
imp 2670 2602
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 1154 2675
imp 2666 2676
all 2677
imp 2651 2678
ind 2570
= 268 51
imp 2681 89
all 2682
imp 2683 89
spec 1475 17 2012
mp 1867 2685 2012
= 846 2653
imp 2687 89
all 2688
imp 2689 89
+ 2658 51
= 720 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2690 2696
imp 2697 89
* 51 720
s 2699
= 184 2700
imp 2701 89
all 2702
imp 2703 89
* 1 2700
+ 2705 17
= 896 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2704 2711
imp 2712 89
= 7 2700
imp 2714 89
all 2715
imp 2716 89
+ 2705 5
= 896 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2717 2723
imp 2724 89
imp 2725 119
imp 2713 2726
* 51 896
s 2728
= 184 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 17
= 903 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
= 7 2729
imp 2743 89
all 2744
imp 2745 89
+ 2734 5
= 903 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2746 2752
imp 2753 89
imp 2754 119
imp 2742 2755
all 2756
* 313 903
s 2758
= 184 2759
imp 2760 89
all 2761
imp 2762 89
* 1 2759
+ 2764 17
= 949 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2763 2770
imp 2771 89
= 7 2759
imp 2773 89
all 2774
imp 2775 89
+ 2764 5
= 949 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2776 2782
imp 2783 89
imp 2784 119
imp 2772 2785
all 2786
all 2787
= 956 492
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 490 2793
imp 2794 89
= 956 647
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 646 2800
imp 2801 89
imp 2802 119
imp 2795 2803
all 2804
all 2805
all 2806
spec 660 549 2012
spec 2807 542 2808
spec 2788 0 2809
spec 2757 1 2810
spec 2727 51 2811
mp 2666 2812 2012
mp 2698 2813 2012
subst 2545 1 51 2814 2012
mp 2684 2686 2815
intro 2816
dne 2817
intro 2818
intro 2819
gen 2820
intro 2821
mp 2679 2680 2822
= 7 898
imp 2824 89
all 2825
imp 2826 89
+ 904 5
= 903 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
all 2836
* 183 903
s 2838
= 7 2839
imp 2840 89
all 2841
imp 2842 89
* 1 2839
+ 2844 5
= 949 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2843 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
= 956 348
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 337 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
all 2865
spec 365 720 2012
spec 2866 549 2867
spec 2855 5 2868
= 7 591
imp 2870 89
all 2871
imp 2872 89
s 542
+ 2874 1
* 6 720
s 2876
= 2875 2877
imp 2878 89
all 2879
imp 2880 89
* 1 2877
+ 2882 542
= 896 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2881 2888
imp 2889 89
imp 2890 89
imp 2873 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
* 591 720
s 2897
= 7 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 5
= 896 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
imp 2911 89
all 2912
* 183 896
s 2914
= 7 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 5
= 903 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
= 949 348
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 337 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
all 2941
spec 365 549 2012
spec 2942 542 2943
spec 2931 17 2944
= 7 593
imp 2946 89
all 2947
imp 2948 89
s 549
+ 2950 1
* 6 896
s 2952
= 2951 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 549
= 903 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
imp 2966 89
imp 2949 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
* 542 1
= 2973 5
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 760 2967
imp 2979 89
imp 2980 89
all 2981
= 2973 17
imp 2983 89
all 2984
imp 2985 89
* 591 903
s 2987
= 184 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 17
= 949 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
* 593 949
s 3002
= 7 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 5
= 956 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
* 549 1
= 3017 5
imp 3018 89
all 3019
imp 3020 89
s 720
+ 3022 1
* 6 903
s 3024
= 3023 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 720
= 949 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
imp 3038 89
imp 2363 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3021 3044
imp 3016 3045
= 143 549
imp 3047 89
all 3048
imp 3049 89
= 592 549
imp 3051 89
all 3052
imp 3053 89
= 143 591
imp 3055 89
all 3056
imp 3057 89
+ 394 1
= 3059 593
imp 3060 89
all 3061
imp 3062 89
= 3059 5
imp 3064 89
all 3065
imp 3066 89
imp 2093 3067
imp 3063 3068
+ 542 1
= 3070 17
imp 3071 89
all 3072
imp 3073 89
= 3070 5
imp 3075 89
all 3076
imp 3077 89
imp 123 3078
imp 3074 3079
all 3080
spec 140 127 2012
spec 3081 313 3082
spec 3069 542 3083
spec 117 127 2012
mp 3058 3084 3085
mp 3054 3086 2012
mp 3050 2012 3087
spec 3046 5 3088
mp 3001 3089 2012
= 2973 1069
imp 3091 89
all 3092
imp 3093 89
imp 2978 2986
imp 3094 3095
imp 3095 3094
imp 3097 89
imp 3096 3098
= 846 542
imp 3100 89
all 3101
imp 3102 89
= 59 549
imp 3104 89
all 3105
imp 3106 89
imp 1204 2405
imp 3107 3108
all 3109
imp 3110 89
imp 3103 3111
imp 3112 89
= 846 549
imp 3114 89
all 3115
imp 3116 89
= 59 720
imp 3118 89
all 3119
imp 3120 89
= 1 549
imp 1204 3122
imp 3121 3123
all 3124
imp 3125 89
imp 3117 3126
imp 3127 89
= 3017 69
imp 3129 89
all 3130
imp 3131 89
= 3017 17
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3137 3021
imp 3132 3138
imp 3138 3132
imp 3140 89
imp 3139 3141
imp 3142 89
imp 3128 3143
= 846 720
imp 3145 89
all 3146
imp 3147 89
= 59 896
imp 3149 89
all 3150
imp 3151 89
= 1 720
imp 1204 3153
imp 3152 3154
all 3155
imp 3156 89
imp 3148 3157
imp 3158 89
* 720 1
= 3160 69
imp 3161 89
all 3162
imp 3163 89
= 3160 17
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
= 3160 5
imp 3170 89
all 3171
imp 3172 89
imp 3169 3173
imp 3164 3174
imp 3174 3164
imp 3176 89
imp 3175 3177
imp 3178 89
imp 3159 3179
all 3180
spec 1877 394 2012
spec 3181 1 3182
spec 3144 5 3183
mp 3113 3184 2012
mp 3096 2012 2012
intro 3186
intro 3187
mp 3099 3185 3188
intro 3189
dne 3190
= 1 1069
s 591
* 3193 903
s 3194
= 695 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 127
= 949 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
= 1071 3195
imp 3209 89
all 3210
imp 3211 89
+ 3200 1069
= 949 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
s 929
+ 3221 1
= 3222 951
imp 3223 89
all 3224
imp 3225 89
+ 957 929
= 956 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3226 3232
imp 3233 89
= 7 951
imp 3235 89
all 3236
imp 3237 89
+ 957 5
= 956 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3238 3244
imp 3245 89
= 1069 1
imp 3246 3247
imp 3234 3248
s 2874
* 3250 956
s 3251
= 184 3252
imp 3253 89
all 3254
imp 3255 89
v n13
* 1 3252
+ 3258 17
= 3257 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3256 3264
imp 3265 89
= 7 3252
imp 3267 89
all 3268
imp 3269 89
+ 3258 5
= 3257 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
imp 3278 119
imp 3266 3279
all 3280
* 313 3257
s 3282
= 184 3283
imp 3284 89
all 3285
imp 3286 89
v n14
* 1 3283
+ 3289 17
= 3288 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3287 3295
imp 3296 89
= 7 3283
imp 3298 89
all 3299
imp 3300 89
+ 3289 5
= 3288 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3301 3307
imp 3308 89
imp 3309 119
imp 3297 3310
all 3311
all 3312
v n15
= 3314 492
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 490 3319
imp 3320 89
= 3314 647
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 646 3326
imp 3327 89
imp 3328 119
imp 3321 3329
all 3330
all 3331
all 3332
spec 660 903 2012
spec 3333 896 3334
spec 3313 313 3335
spec 3281 64 3336
spec 3249 17 3337
= 2085 720
imp 3339 89
all 3340
imp 3341 89
= 695 3003
imp 3343 89
all 3344
imp 3345 89
+ 3008 127
= 956 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
* 593 896
s 3355
= 7 3356
imp 3357 89
all 3358
imp 3359 89
* 1 3356
+ 3361 5
= 903 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
s 2499
+ 3370 1
= 3371 951
imp 3372 89
all 3373
imp 3374 89
+ 957 2499
= 956 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 3369 3383
imp 3354 3384
imp 3342 3385
= 2875 896
imp 3387 89
all 3388
imp 3389 89
* 2874 956
s 3391
= 184 3392
imp 3393 89
all 3394
imp 3395 89
* 1 3392
+ 3397 17
= 3257 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
* 2874 903
s 3406
= 7 3407
imp 3408 89
all 3409
imp 3410 89
* 1 3407
+ 3412 5
= 949 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3411 3418
imp 3419 89
= 1071 3252
imp 3421 89
all 3422
imp 3423 89
+ 3258 1069
= 3257 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3424 3430
imp 3431 89
imp 3420 3432
imp 3405 3433
imp 3390 3434
all 3435
= 695 903
imp 3437 89
all 3438
imp 3439 89
* 313 949
s 3441
= 7 3442
imp 3443 89
all 3444
imp 3445 89
* 1 3442
+ 3447 5
= 956 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3446 3453
imp 3454 89
* 1072 3257
s 3456
= 1071 3457
imp 3458 89
all 3459
imp 3460 89
* 1 3457
+ 3462 1069
= 3288 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3461 3468
imp 3469 89
imp 3455 3470
imp 3297 3471
imp 3440 3472
all 3473
all 3474
spec 3475 127 2012
spec 3436 5 3476
spec 3386 1 3477
mp 3054 3478 2012
mp 3001 3479 2012
mp 2911 3480 2012
mp 3220 3338 3481
mp 3208 3482 2012
refl 64
law 3484
subst 3192 64 17 3483 3485
subst 3021 17 64 3486 2012
mp 3094 3191 3487
mp 2978 3488 2012
mp 2986 3090 3489
= 7 2874
imp 3491 89
all 3492
imp 3493 89
imp 3494 3039
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
spec 3497 1 2012
imp 3078 201
imp 713 3501
= 695 17
imp 3503 89
all 3504
imp 3505 89
= 695 5
imp 3507 89
all 3508
imp 3509 89
imp 123 3510
imp 3506 3511
all 3512
spec 140 208 2012
spec 3513 142 3514
spec 3502 591 3515
mp 760 3516 2012
spec 117 142 2012
mp 3063 3517 3518
mp 2949 2012 3519
mp 2966 3520 2012
intro 3521
mp 2969 3500 3522
intro 3523
intro 3524
mp 2966 2012 2012
intro 3526
intro 3527
mp 2979 2012 3528
intro 3529
dne 3530
mp 2966 3525 3531
intro 3532
mp 760 2012 2012
intro 3534
intro 3535
mp 2979 2012 3536
intro 3537
dne 3538
mp 760 3533 3539
intro 3540
mp 2980 3541 2012
mp 3499 2012 3542
intro 3543
gen 3544
mp 2982 3490 3545
intro 3546
dne 3547
mp 2972 2012 3548
intro 3549
= 592 591
imp 3551 89
all 3552
imp 3553 89
= 2875 2898
imp 3555 89
all 3556
imp 3557 89
+ 2903 542
= 896 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
imp 3566 89
imp 3554 3567
imp 3568 89
spec 2970 127 2012
spec 107 313 2012
mp 3554 2012 3571
= 394 1
imp 2977 3573
imp 3573 2977
imp 3575 89
imp 3574 3576
= 542 1
imp 3021 3578
imp 3578 3021
imp 3580 89
imp 3579 3581
imp 3582 89
imp 1211 3583
imp 3128 3584
spec 1885 394 2012
spec 3585 1 3586
mp 3113 3587 2012
imp 3369 1211
imp 3342 3589
= 184 896
imp 3591 89
all 3592
imp 3593 89
imp 2852 1211
imp 3594 3595
all 3596
spec 3597 127 2012
spec 3590 1 3598
mp 3054 3599 2012
mp 2911 3600 2012
mp 1211 3588 3601
mp 3574 2012 2012
intro 3603
intro 3604
mp 3577 3602 3605
intro 3606
dne 3607
mp 2977 3608 2012
refl 394
law 3610
subst 2405 394 1 3609 3611
subst 3369 1 394 3612 2012
mp 3566 3572 3613
intro 3614
mp 3569 3570 3615
intro 3616
mp 2972 2012 3617
intro 3618
mp 2978 3550 3619
intro 3620
dne 3621
mp 2972 2012 3622
intro 3623
gen 3624
mp 2913 2945 3625
intro 3626
dne 3627
mp 2896 2012 3628
intro 3629
gen 3630
mp 2837 2869 3631
intro 3632
dne 3633
intro 3634
intro 3635
gen 3636
intro 3637
intro 3638
gen 3639
mp 2647 2823 3640
mp 2571 2620 3641
intro 3642
intro 3643
intro 3644
intro 3645
intro 3646
intro 3647
gen 3648
gen 3649
gen 3650
gen 3651
gen 3652
gen 3653
gen 3654
mp 1945 2526 3655
intro 3656
mp 1208 2012 2012
intro 3658
intro 3659
mp 1210 2012 3660
intro 3661
dne 3662
spec 1207 5 3663
mp 944 3664 2012
= 51 5
= 51 1
imp 3667 89
imp 1120 3668
spec 204 51 2012
spec 3669 5 3670
mp 1221 2012 2012
intro 3672
intro 3673
mp 1404 2012 3674
intro 3675
dne 3676
mp 1221 3671 3677
refl 5
law 3679
subst 1399 5 51 2012 3680
mp 3666 3678 3681
intro 3682
mp 1202 3665 3683
intro 3684
mp 1879 2012 3685
spec 92 5 2012
subst 1154 5 1 2012 3687
intro 3688
mp 1808 3686 3689
intro 3690
intro 3691
intro 3692
gen 3693
gen 3694
mp 1886 3657 3695
intro 3696
imp 276 1154
imp 1154 276
imp 3699 89
imp 3698 3700
imp 527 1830
all 3702
imp 398 1203
imp 298 3704
all 3705
= 59 161
imp 3707 89
all 3708
imp 3709 89
imp 3710 298
imp 298 3710
imp 3712 89
imp 3711 3713
imp 3714 89
imp 3706 3715
all 3716
spec 1856 5 2012
spec 3717 1 3718
spec 1854 17 3719
imp 1204 2305
imp 398 3721
all 3722
imp 3723 89
imp 2205 3724
mp 3723 2012 2012
intro 3726
intro 3727
mp 3725 2012 3728
intro 3729
dne 3730
spec 3722 1 3731
mp 527 3732 2012
mp 1204 3733 2012
subst 527 1 127 3734 2012
mp 1645 2012 3735
intro 3736
dne 3737
intro 3738
intro 3739
gen 3740
mp 3703 3720 3741
mp 3698 2012 2012
intro 3743
intro 3744
mp 3701 3742 3745
intro 3746
dne 3747
mp 276 3748 2012
intro 3749
intro 3750
mp 1870 2012 3751
= 1 69
* 1 17
= 70 3754
spec 66 5 2012
spec 3755 1 3756
subst 3753 59 64 3757 2264
= 1620 17
imp 3759 89
all 3760
imp 3761 89
= 1620 69
imp 3763 89
all 3764
imp 3765 89
imp 3762 3766
= 1588 17
imp 3768 89
all 3769
imp 3770 89
= 1588 69
imp 3772 89
all 3773
imp 3774 89
imp 3771 3775
all 3776
spec 279 17 2012
spec 3777 1 3778
spec 3767 5 3779
mp 1868 2012 2012
mp 1154 3780 3781
subst 2545 64 59 3758 3782
mp 276 2012 3783
intro 3784
= 1620 163
imp 3786 89
all 3787
imp 3788 89
imp 1645 3789
spec 3777 5 3778
spec 3790 1 3791
mp 272 3792 2012
mp 276 2012 3793
intro 3794
mp 1868 3785 3795
intro 3796
dne 3797
intro 3798
mp 1871 3752 3799
intro 3800
intro 3801
gen 3802
gen 3803
gen 3804
mp 1878 3697 3805
intro 3806
imp 1799 298
imp 298 1799
imp 3809 89
imp 3808 3810
= 59 2497
imp 3812 89
all 3813
imp 3814 89
imp 3815 446
imp 446 3815
imp 3817 89
imp 3816 3818
imp 3819 89
imp 3706 3820
imp 3710 527
imp 527 3710
imp 3823 89
imp 3822 3824
imp 3825 89
imp 1832 3826
all 3827
spec 1844 5 2012
spec 3828 17 3829
spec 3821 1 3830
mp 1848 3831 2012
mp 3808 2012 2012
intro 3833
intro 3834
mp 3811 3832 3835
intro 3836
dne 3837
* 1 127
= 268 3839
spec 66 17 2012
spec 3840 5 3841
subst 944 69 1069 3842 2012
mp 1799 3838 3843
intro 3844
mp 1849 2012 3845
= 1 378
refl 69
law 3848
subst 3847 69 1069 3842 3849
= 70 127
imp 3851 89
all 3852
imp 3853 89
= 70 163
imp 3855 89
all 3856
imp 3857 89
imp 3854 3858
spec 279 1 2012
spec 278 5 3860
spec 3859 17 3861
mp 298 3862 2012
subst 944 1069 69 3850 3863
intro 3864
mp 1850 3846 3865
intro 3866
intro 3867
gen 3868
gen 3869
gen 3870
mp 1857 3807 3871
intro 3872
* 17 51
spec 53 17 2012
= 59 163
imp 3876 89
all 3877
imp 3878 89
imp 446 1471
imp 298 3880
all 3881
imp 3882 89
imp 1817 3883
imp 3884 89
imp 3885 89
imp 97 3886
imp 3887 89
= 55 127
imp 3889 89
all 3890
imp 3891 89
imp 527 1471
imp 446 3893
all 3894
imp 3895 89
imp 3892 3896
imp 3897 89
imp 3898 89
imp 1817 3899
imp 3900 89
= 59 751
imp 3902 89
all 3903
imp 3904 89
* 142 51
= 59 3906
imp 3907 89
all 3908
imp 3909 89
imp 3905 3910
imp 3710 3911
imp 3901 3912
= 55 142
imp 3914 89
all 3915
imp 3916 89
imp 398 1471
imp 527 3918
all 3919
imp 3920 89
imp 3917 3921
imp 3922 89
imp 3923 89
imp 3892 3924
imp 3925 89
= 59 3874
imp 3927 89
all 3928
imp 3929 89
imp 1795 3930
imp 1799 3931
imp 3926 3932
all 3933
imp 1777 527
imp 398 3935
all 3936
imp 3937 89
imp 1769 3938
imp 3939 89
imp 3940 89
imp 1773 3941
imp 3942 89
imp 1791 1799
imp 1795 3944
imp 3943 3945
all 3946
all 3947
spec 1806 1 2012
spec 1805 5 3949
spec 3948 51 3950
spec 3934 17 3951
spec 3913 1 3952
spec 1828 1 2012
spec 1827 5 3954
mp 1832 3955 2012
mp 3888 3953 3956
= 3754 70
spec 3877 17 2012
= 1 163
spec 3840 1 3841
refl 70
law 3962
subst 3960 70 3754 3961 3963
mp 3958 3959 3964
intro 3965
mp 3879 3957 3966
mp 1836 3967 2012
subst 944 3874 17 3875 3968
intro 3969
mp 1837 2012 3970
= 70 142
imp 3972 89
all 3973
imp 3974 89
= 70 761
imp 3976 89
all 3977
imp 3978 89
imp 3975 3979
spec 278 17 3860
spec 3980 5 3981
mp 446 3982 2012
intro 3983
mp 1838 3971 3984
intro 3985
intro 3986
gen 3987
gen 3988
gen 3989
mp 1845 3873 3990
intro 3991
spec 97 5 2012
mp 1817 2012 3993
spec 97 1 2012
mp 97 2012 3995
spec 1809 1 2012
spec 1808 51 3997
spec 3702 1 2012
mp 446 3999 2012
mp 298 4000 2012
mp 1203 3998 4001
intro 4002
intro 4003
gen 4004
mp 1820 3996 4005
intro 4006
mp 1823 3994 4007
intro 4008
intro 4009
gen 4010
gen 4011
mp 1829 3992 4012
intro 4013
gen 3689
gen 4015
mp 1810 4014 4016
intro 4017
* 127 542
= 59 4019
imp 4020 89
all 4021
imp 4022 89
* 127 394
= 59 4024
imp 4025 89
all 4026
imp 4027 89
* 142 549
= 59 4029
imp 4030 89
all 4031
imp 4032 89
* 142 542
= 59 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 298
imp 4033 4039
all 4040
imp 4041 89
imp 4028 4042
imp 4043 89
imp 4044 89
imp 4023 4045
imp 4046 89
imp 4047 89
all 4048
* 394 720
= 59 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 1538
all 4055
imp 4056 89
imp 298 4057
imp 4058 89
imp 4059 89
imp 4033 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
* 5 142
spec 1749 4066 2012
spec 4065 2499 4067
= 70 2497
imp 4069 89
all 4070
imp 4071 89
= 268 4024
imp 4073 89
all 4074
imp 4075 89
= 268 4019
imp 4077 89
all 4078
imp 4079 89
mp 4044 2012 2012
intro 4081
intro 4082
mp 4046 2012 4083
intro 4084
dne 4085
mp 4041 2012 2012
intro 4087
intro 4088
mp 4043 4086 4089
intro 4090
dne 4091
spec 4040 17 4092
= 1787 1787
spec 4078 394 2012
refl 1787
law 4096
mp 4094 4095 4097
intro 4098
mp 4080 4093 4099
= 945 945
spec 4074 142 2012
refl 945
law 4103
mp 4101 4102 4104
intro 4105
mp 4076 4100 4106
* 142 394
= 268 4108
imp 4109 89
all 4110
imp 4111 89
= 70 4108
imp 4113 89
all 4114
imp 4115 89
imp 1154 2545
imp 1645 4117
= 1588 5
imp 4119 89
all 4120
imp 4121 89
imp 944 4122
imp 3771 4123
all 4124
spec 1158 17 2012
spec 4125 5 4126
spec 4118 2497 4127
= 268 4034
imp 4129 89
all 4130
imp 4131 89
= 268 4029
imp 4133 89
all 4134
imp 4135 89
* 394 549
= 59 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 446
imp 4054 4142
= 70 4034
imp 4144 89
all 4145
imp 4146 89
all 4143
imp 4148 89
imp 4147 4149
= 70 4029
imp 4151 89
all 4152
imp 4153 89
imp 4150 89
imp 4155 89
imp 4154 4156
mp 4155 2012 2012
intro 4158
intro 4159
mp 4157 2012 4160
intro 4161
dne 4162
mp 4148 2012 2012
intro 4164
intro 4165
mp 4150 4163 4166
intro 4167
dne 4168
spec 4143 17 4169
mp 4136 4170 2012
mp 4132 4171 2012
mp 272 4128 4172
* 394 542
= 59 4174
imp 4175 89
all 4176
imp 4177 89
* 2364 1
= 4179 1586
imp 4180 89
all 4181
imp 4182 89
imp 944 4183
* 542 17
* 4185 1
* 542 5
= 4186 4187
imp 4188 89
all 4189
imp 4190 89
imp 944 4191
all 4192
spec 1758 127 2012
spec 4193 1 4194
spec 4184 142 4195
imp 3107 1777
imp 3121 4197
= 1588 542
imp 4199 89
all 4200
imp 4201 89
all 4198
imp 4203 89
imp 4202 4204
= 1588 549
imp 4206 89
all 4207
imp 4208 89
imp 4205 89
imp 4210 89
imp 4209 4211
mp 4210 2012 2012
intro 4213
intro 4214
mp 4212 2012 4215
intro 4216
dne 4217
mp 4203 2012 2012
intro 4219
intro 4220
mp 4205 4218 4221
intro 4222
dne 4223
spec 4198 1 4224
* 761 1
= 4226 4029
imp 4227 89
all 4228
imp 4229 89
imp 1713 89
imp 2354 89
imp 4183 944
imp 4232 4233
= 394 0
imp 4235 89
imp 4191 944
imp 4236 4237
all 4238
spec 1764 127 2012
spec 4239 1 4240
spec 4234 542 4241
mp 4231 4242 2012
= 1 761
refl 268
law 4245
subst 4244 268 5 2012 4246
mp 4154 2012 2012
intro 4248
intro 4249
mp 4157 2012 4250
intro 4251
dne 4252
subst 4054 5 268 4247 4253
mp 4230 4243 4254
mp 3107 4225 4255
= 4226 4034
imp 4257 89
all 4258
imp 4259 89
spec 4234 394 4241
mp 4231 4261 2012
mp 4147 2012 2012
intro 4263
intro 4264
mp 4150 4163 4265
intro 4266
dne 4267
subst 4141 5 268 4247 4268
mp 4260 4262 4269
mp 1777 4256 4270
mp 398 4196 4271
subst 4178 268 5 2012 4272
mp 4116 4173 4273
mp 4112 2012 4274
intro 4275
gen 4276
mp 1153 4107 4277
intro 4278
dne 4279
mp 4072 2012 4280
intro 4281
gen 4282
mp 4049 4068 4283
intro 4284
dne 4285
mp 1799 2012 4286
intro 4287
= 1 929
= 3839 0
subst 1399 5 0 2012 3680
spec 49 17 2012
subst 4290 0 5 4291 4292
refl 1069
law 4294
subst 4289 1069 0 4293 4295
spec 102 1 2012
subst 944 0 1069 4296 4297
mp 1799 2012 4298
intro 4299
mp 1340 4288 4300
intro 4301
dne 4302
intro 4303
intro 4304
intro 4305
gen 4306
gen 4307
gen 4308
gen 4309
gen 4310
mp 1807 4018 4311
intro 4312
spec 270 1 2012
= 142 208
imp 4315 89
all 4316
spec 213 127 2012
mp 4231 4318 2012
= 163 17
* 163 208
= 4321 235
* 161 208
= 4323 2484
= 161 127
imp 4324 4325
* 394 127
* 4327 208
= 4328 236
= 4327 5
imp 4329 4330
all 4331
spec 244 163 2012
spec 4332 17 4333
spec 4326 1 4334
* 161 1
= 4336 268
* 161 394
= 4338 1
* 751 5
* 394 142
* 4341 17
= 4342 1
* 1 394
= 1588 4344
spec 66 142 2012
spec 4345 17 4346
subst 4343 161 945 4347 2012
* 5 2497
= 1 4342
* 2497 5
* 4108 17
= 4352 1
* 127 4066
* 142 1787
= 4355 1
* 2499 142
* 945 1
* 17 1620
= 4358 4359
* 163 1
* 127 59
= 4361 4362
all 4363
spec 86 5 2012
spec 4364 127 4365
spec 4360 142 4366
* 163 142
= 4338 4344
refl 4368
law 4370
subst 4369 163 2499 2504 4371
= 1 4338
* 142 70
= 4336 4374
* 1586 1
* 394 59
= 4376 4377
all 4378
spec 86 127 2012
spec 4379 5 4380
spec 4375 142 4381
subst 4373 4368 4354 4382 4371
subst 4356 4368 4357 4372 4383
subst 4356 4357 4349 4367 4384
* 127 761
* 142 2364
= 4387 1620
spec 4345 5 4346
refl 4386
law 4390
subst 4388 761 4066 4389 4391
* 4108 1
* 142 1588
= 4393 4394
spec 4379 142 4380
spec 4395 5 4396
subst 4353 4386 4354 4392 4397
subst 4353 4354 4349 4385 4398
= 4342 3754
spec 4345 127 4346
refl 4340
law 4402
subst 4400 751 2497 4401 4403
subst 4343 4351 4349 4399 4404
subst 4350 4340 4349 4405 4403
subst 4339 4357 4349 4367 4372
subst 4339 4349 4340 4406 4407
subst 4339 4340 945 4348 4408
subst 4337 142 208 2012 4409
mp 4322 4335 4410
mp 4320 2012 4411
intro 4412
gen 4413
mp 4317 4319 4414
intro 4415
dne 4416
mp 839 4314 4417
intro 4418
mp 272 2012 4419
intro 4420
gen 4421
mp 1754 2012 4422
intro 4423
dne 4424
intro 4425
intro 4426
gen 4427
gen 4428
gen 4429
mp 1765 4313 4430
intro 4431
* 751 1
= 4433 161
imp 4434 89
all 4435
imp 4436 89
spec 4435 1 2012
= 4340 1
* 127 70
* 142 163
= 4441 1620
refl 4440
law 4443
subst 4442 70 5 2012 4444
* 1 929
= 1 4441
= 4441 1
* 127 3754
* 142 2499
= 4450 1
* 1 378
* 5 751
= 4453 59
refl 4452
law 4455
subst 4454 378 929 2507 4456
* 3839 17
* 4066 1
* 5 1620
= 4459 4460
spec 86 1 2012
spec 85 127 4462
spec 4461 17 4463
* 268 17
* 761 127
= 4466 3839
spec 2502 1 2503
refl 4465
law 4469
subst 4467 268 3839 4468 4470
= 1 4466
* 142 59
= 4226 4473
spec 4379 1 4380
spec 4474 17 4475
subst 4472 4465 4449 4476 4470
subst 4451 4465 4458 4471 4477
subst 4451 4458 4452 4464 4478
subst 4451 4452 4446 4457 4479
subst 4442 70 3754 3961 4444
subst 4448 4449 4446 4480 4481
subst 4447 4440 4446 4482 4444
* 929 1
= 4351 1
* 17 3839
= 4354 1
* 3754 127
* 2499 1
* 5 268
= 4489 4490
spec 85 17 4462
spec 4491 127 4492
* 70 127
= 4368 2501
refl 4494
law 4496
subst 4495 70 3754 3961 4497
= 1 4368
all 4474
spec 86 17 2012
spec 4500 1 4501
spec 4363 127 4502
subst 4499 4494 4486 4503 4497
subst 4487 4494 4488 4498 4504
subst 4487 4488 4446 4493 4505
* 17 268
= 4386 268
refl 4507
law 4509
subst 4508 268 3839 4468 4510
* 2497 1
* 127 1620
= 4512 4513
spec 4500 127 4501
spec 4514 1 4515
subst 4485 4507 4486 4511 4516
subst 4485 4486 4446 4506 4517
= 4340 64
refl 1751
law 4520
subst 4519 378 929 2507 4521
subst 4439 4484 4446 4518 4522
subst 4439 4446 4440 4483 4523
subst 4439 4440 163 4445 4524
mp 1752 4438 4525
intro 4526
mp 4437 2012 4527
intro 4528
gen 4529
mp 943 2012 4530
intro 4531
dne 4532
intro 4533
gen 4534
gen 4535
gen 4536
mp 1759 4432 4537
intro 4538
= 25 17
imp 4540 89
all 4541
imp 4542 89
imp 398 1538
all 4544
imp 4545 89
imp 298 4546
imp 4547 89
imp 4548 89
imp 527 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 2613 4554
= 25 142
imp 4556 89
all 4557
imp 4558 89
imp 4559 1744
all 4560
spec 1747 5 2012
spec 4561 5 4562
spec 4555 1 4563
spec 107 5 2012
mp 4543 4564 4565
gen 4566
gen 4567
mp 1750 4539 4568
intro 4569
= 25 313
imp 4571 89
all 4572
imp 4573 89
imp 4574 1744
all 4575
all 4576
imp 1747 4577
all 4578
= 25 0
imp 4580 89
all 4581
imp 4582 89
imp 4583 1744
all 4584
all 4585
ind 1747
imp 446 1482
all 4588
imp 4589 89
imp 92 4590
imp 4591 89
imp 4592 89
imp 298 4593
imp 4594 89
spec 1742 1 2012
imp 446 446
imp 298 4597
all 4598
imp 4599 89
imp 1427 4600
imp 4601 89
imp 4602 89
imp 944 4603
imp 4604 89
spec 1480 5 2012
mp 4583 4606 2012
subst 1399 5 0 4607 3680
spec 1490 1 2012
subst 4605 0 5 4608 4609
mp 4595 4596 4610
intro 4611
intro 4612
gen 4613
gen 4614
mp 4586 4587 4615
imp 780 1205
= 1503 17
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 453 4622
imp 4623 89
imp 523 4624
imp 4625 89
imp 4617 4626
imp 4627 89
imp 4628 89
all 4629
spec 1536 1 2012
spec 1535 5 4631
imp 1735 89
all 4633
imp 4634 89
imp 1671 89
all 4636
= 25 394
imp 4638 89
all 4639
imp 4640 89
imp 4641 1744
= 25 542
imp 4643 89
all 4644
imp 4645 89
imp 4646 1744
all 4647
spec 4648 1 2012
spec 4642 17 4649
spec 282 1 2012
spec 281 127 4651
= 128 591
imp 4653 89
all 4654
imp 4655 89
imp 665 201
imp 1097 4657
spec 3513 17 3514
spec 4658 313 4659
mp 4625 2012 2012
intro 4661
intro 4662
mp 4627 2012 4663
intro 4664
dne 4665
imp 2471 89
imp 2473 259
imp 112 4668
spec 225 0 2012
spec 4669 17 4670
spec 112 17 2012
mp 2651 4671 4672
refl 0
law 4674
subst 206 0 17 2012 4675
mp 780 2012 4676
intro 4677
mp 4667 4673 4678
mp 523 4666 4679
mp 453 2012 2012
intro 4681
intro 4682
mp 4623 4680 4683
intro 4684
dne 4685
mp 453 4660 4686
mp 4656 4687 2012
mp 2873 4652 4688
mp 393 4650 4689
imp 1777 1655
all 4691
imp 4692 89
imp 527 4693
imp 4694 89
imp 4695 89
imp 398 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
spec 4699 1 2012
= 17 127
imp 2354 4703
+ 1588 127
= 4705 142
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 750 4710
imp 4711 89
imp 2359 4712
imp 4713 89
imp 4704 4714
imp 4715 89
imp 1777 298
imp 527 4717
all 4718
imp 4719 89
imp 398 4720
imp 4721 89
imp 4722 89
imp 446 4723
imp 4724 89
imp 4725 4698
imp 4716 4726
= 5 142
imp 4235 4728
= 246 542
imp 4730 89
all 4731
imp 4732 89
+ 2973 17
= 4734 394
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 713 4739
imp 4740 89
imp 4733 4741
imp 4742 89
imp 4729 4743
imp 4744 89
imp 3107 298
imp 446 4746
all 4747
imp 4748 89
imp 1777 4749
imp 4750 89
imp 4751 89
imp 298 4752
imp 4753 89
imp 3107 4717
all 4755
imp 4756 89
imp 398 4757
imp 4758 89
imp 4759 89
imp 1777 4760
imp 4761 89
imp 4754 4762
imp 4745 4763
all 4764
= 542 0
imp 4766 1714
= 246 549
imp 4768 89
all 4769
imp 4770 89
= 184 549
imp 4772 89
all 4773
imp 4774 89
+ 3017 17
= 4776 127
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4775 4781
imp 4782 89
imp 4771 4783
imp 4784 89
imp 4767 4785
imp 4786 89
imp 3121 298
imp 446 4788
all 4789
imp 4790 89
imp 3107 4791
imp 4792 89
imp 4793 89
imp 298 4794
imp 4795 89
imp 3121 1547
all 4797
imp 4798 89
imp 446 4799
imp 4800 89
imp 4801 89
imp 3107 4802
imp 4803 89
imp 4796 4804
imp 4787 4805
all 4806
all 4807
spec 1740 127 2012
spec 4808 17 4809
spec 4765 5 4810
spec 4727 1 4811
mp 1727 4812 2012
mp 1671 4813 2012
mp 1735 4702 4814
intro 4815
mp 4701 2012 4816
intro 4817
gen 4818
mp 4637 4690 4819
intro 4820
dne 4821
mp 4635 2012 4822
intro 4823
gen 4824
mp 4630 4632 4825
intro 4826
dne 4827
mp 1744 2012 4828
intro 4829
subst 4605 0 5 4291 4609
mp 4595 4596 4831
intro 4832
mp 1744 2012 4833
intro 4834
mp 1340 4830 4835
intro 4836
dne 4837
intro 4838
gen 4839
gen 4840
intro 4841
gen 4842
mp 4579 4616 4843
mp 1748 4570 4844
intro 4845
imp 398 4717
all 4847
imp 4848 89
imp 398 4849
imp 4850 89
imp 4851 89
imp 527 4852
imp 4853 89
imp 4854 4698
imp 1777 1538
all 4856
imp 4857 89
imp 298 4858
imp 4859 89
imp 4860 89
imp 398 4861
imp 4862 89
imp 446 4717
all 4864
imp 4865 89
imp 398 4866
imp 4867 89
imp 4868 89
imp 298 4869
imp 4870 89
imp 4863 4871
all 4872
spec 1558 17 2012
spec 4873 127 4874
spec 4855 1 4875
+ 142 1588
= 1597 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
+ 142 4187
+ 394 2973
= 4885 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4725 4854
imp 4893 4894
* 549 5
+ 394 4896
+ 127 3017
= 4897 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 398 4746
all 4906
imp 4907 89
imp 1777 4908
imp 4909 89
imp 4910 89
imp 527 4911
imp 4912 89
imp 4913 4754
imp 4905 4914
all 4915
* 720 5
+ 142 4917
+ 127 3160
= 4918 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 527 4788
all 4927
imp 4928 89
imp 3107 4929
imp 4930 89
imp 4931 89
imp 446 4932
imp 4933 89
imp 4934 4796
imp 4926 4935
all 4936
all 4937
spec 1676 127 2012
spec 4938 5 4939
spec 4916 17 4940
spec 4895 1 4941
imp 2354 1501
= 2379 142
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 760 4948
imp 4949 89
imp 2359 4950
imp 4951 89
imp 4943 4952
imp 4953 89
+ 17 4187
= 4955 4886
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4954 4962
+ 542 268
= 1574 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 2317 4971
all 4972
spec 1711 17 2012
spec 4973 127 4974
spec 4963 5 4975
mp 1727 4976 2012
mp 4884 4942 4977
mp 1671 4978 2012
mp 1663 4876 4979
intro 4980
intro 4981
gen 4982
gen 4983
gen 4984
gen 4985
mp 1741 4846 4986
intro 4987
imp 811 89
all 4989
imp 2282 89
all 4991
imp 4992 89
spec 1686 17 2012
spec 4993 5 4994
+ 394 1620
= 1619 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
spec 5001 1 2012
+ 5 70
* 17 0
+ 127 5006
= 5005 5007
spec 1703 0 2012
= 1574 1
+ 163 17
= 5011 1
* 127 0
+ 142 5013
= 1 5014
= 5014 1
add0 127
law 5017
= 5014 143
mul0 17
law 5020
refl 5007
law 5022
subst 5019 5006 0 5021 5023
subst 5016 2144 127 5018 5024
subst 5015 5007 127 5025 5023
= 5 127
imp 780 5027
= 184 127
imp 5029 89
all 5030
imp 5031 89
+ 268 17
= 5033 142
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5032 5038
imp 5039 89
imp 523 5040
imp 5041 89
imp 5028 5042
imp 5043 89
imp 1713 781
= 162 394
imp 5046 89
imp 760 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 389 5052
imp 5053 89
imp 5045 5054
imp 5055 89
imp 2351 801
imp 5056 5057
spec 2393 1 2424
spec 5058 5 5059
mp 811 5060 2012
mp 5044 5061 2012
subst 5012 127 5007 5026 5062
+ 3754 5
= 1 5011
= 5011 42
refl 1521
law 5067
subst 5066 70 3754 3961 5068
subst 5065 1521 5064 5069 5068
+ 5 3754
= 25 42
spec 15 5 2012
spec 5072 3754 5073
= 1574 25
refl 5005
law 5076
subst 5075 70 3754 3961 5077
subst 5010 5071 5064 5074 5078
subst 5010 5064 1521 5070 5079
subst 5010 1521 5007 5063 5080
mp 5008 5009 5081
intro 5082
mp 1705 5004 5083
intro 5084
mp 5003 2012 5085
intro 5086
gen 5087
mp 4990 4995 5088
intro 5089
dne 5090
intro 5091
gen 5092
gen 5093
gen 5094
mp 1712 4988 5095
intro 5096
imp 2351 791
imp 2338 5098
imp 389 5099
imp 2390 766
imp 2376 5101
imp 2359 5102
all 5103
imp 2418 89
imp 453 5105
imp 5106 89
imp 2417 5107
imp 2404 5108
imp 523 5109
all 5110
all 5111
spec 1693 127 2012
spec 5112 17 5113
spec 5104 5 5114
spec 5100 1 5115
mp 523 5116 4679
mp 798 5117 2012
mp 1514 5118 2012
mp 819 2012 2012
intro 5120
intro 5121
mp 821 5119 5122
intro 5123
dne 5124
mp 819 2012 5125
intro 5126
= 475 1
mp 1502 2012 2012
intro 5129
intro 5130
mp 1513 2012 5131
intro 5132
dne 5133
mp 780 5134 2012
spec 3 1 2012
= 475 13
= 378 1
* 0 5
spec 49 5 2012
= 378 3754
subst 5141 17 0 2012 3849
subst 5138 5139 0 5140 5142
refl 818
law 5144
subst 5137 69 0 5143 5145
subst 5128 2 1 5136 5146
subst 5128 1 127 5135 5147
mp 819 2012 5148
intro 5149
mp 1760 5127 5150
intro 5151
dne 5152
intro 5153
intro 5154
gen 5155
gen 5156
gen 5157
gen 5158
mp 1700 5097 5159
intro 5160
mp 795 2012 2012
intro 5162
intro 5163
mp 797 2012 5164
intro 5165
dne 5166
mp 523 5167 2012
= 475 142
imp 5169 89
imp 1097 5170
imp 5171 89
= 1716 394
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 1097 5177
imp 5178 89
imp 750 5174
imp 5180 89
+ 4341 1
= 5182 542
imp 5183 89
imp 2363 5184
imp 5185 89
= 127 1
imp 1714 89
imp 5187 5188
+ 751 5
= 5190 394
imp 5191 89
imp 541 5192
imp 5193 89
+ 4341 17
= 5195 542
imp 5196 89
imp 895 5197
imp 5198 89
+ 1586 1
= 5200 542
imp 5201 89
imp 2363 5202
imp 5203 89
imp 2490 769
imp 5205 89
imp 5204 5206
imp 5199 5207
* 542 394
+ 5209 127
= 5210 549
imp 5211 89
imp 3054 5212
imp 5213 89
= 7 549
imp 5215 89
all 5216
imp 5217 89
+ 4187 1
= 5219 549
imp 5220 89
imp 5218 5221
imp 5222 89
= 394 5
imp 5187 89
imp 5224 5225
imp 5226 89
imp 5223 5227
imp 5214 5228
all 5229
= 695 720
imp 5231 89
all 5232
imp 5233 89
* 549 542
+ 5235 17
= 5236 720
imp 5237 89
imp 5234 5238
imp 5239 89
= 7 720
imp 5241 89
all 5242
imp 5243 89
+ 4896 1
= 5245 720
imp 5246 89
imp 5244 5247
imp 5248 89
= 542 5
imp 5250 769
imp 5251 89
imp 5249 5252
imp 5240 5253
all 5254
all 5255
= 695 896
imp 5257 89
all 5258
imp 5259 89
* 720 127
+ 5261 17
= 5262 896
imp 5263 89
imp 5260 5264
imp 5265 89
= 7 896
imp 5267 89
all 5268
imp 5269 89
+ 4917 1
= 5271 896
imp 5272 89
imp 5270 5273
imp 5274 89
imp 5275 771
imp 5266 5276
all 5277
all 5278
all 5279
= 752 903
imp 5281 89
imp 750 5282
imp 5283 89
= 762 903
imp 5285 89
imp 760 5286
imp 5287 89
imp 5288 771
imp 5284 5289
all 5290
all 5291
all 5292
all 5293
spec 778 394 2012
spec 5294 142 5295
spec 5280 127 5296
spec 5256 5 5297
spec 5230 1 5298
spec 5208 17 5299
mp 5194 5300 2012
mp 5181 5301 2012
mp 1714 2012 2012
intro 5303
intro 5304
mp 5189 5302 5305
intro 5306
dne 5307
subst 5186 5 17 5308 2012
intro 5309
mp 750 2012 2012
mp 5173 5311 2012
intro 5312
mp 5181 5310 5313
mp 756 2012 5314
intro 5315
gen 5316
mp 5175 2012 5317
intro 5318
dne 5319
intro 5320
mp 5176 2012 2012
intro 5322
intro 5323
mp 5178 2012 5324
intro 5325
dne 5326
mp 5176 5321 5327
intro 5328
mp 1097 2012 2012
intro 5330
intro 5331
mp 5178 2012 5332
intro 5333
dne 5334
mp 1097 5329 5335
intro 5336
imp 1713 4728
imp 389 5179
imp 5339 89
imp 5338 5340
mp 5339 2012 2012
intro 5342
intro 5343
mp 5341 2012 5344
intro 5345
dne 5346
mp 389 5347 2012
mp 5179 5337 5348
intro 5349
mp 788 2012 2012
intro 5351
intro 5352
mp 790 2012 5353
intro 5354
dne 5355
mp 788 5350 5356
intro 5357
mp 786 2012 2012
intro 5359
intro 5360
mp 790 2012 5361
intro 5362
dne 5363
mp 786 5358 5364
intro 5365
mp 791 5366 2012
mp 5172 2012 5367
intro 5368
gen 5369
mp 793 5168 5370
intro 5371
dne 5372
intro 5373
intro 5374
intro 5375
gen 5376
gen 5377
gen 5378
gen 5379
mp 1694 5161 5380
intro 5381
= 818 142
imp 5383 89
imp 453 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 259 5392
spec 1499 5 2012
spec 5393 1 5394
spec 4669 1 4670
spec 112 1 2012
mp 112 5396 5397
subst 206 0 1 2012 4675
mp 206 2012 5399
intro 5400
mp 2473 5398 5401
mp 259 5395 5402
imp 4990 89
imp 1713 206
imp 766 89
all 5406
imp 5407 89
imp 389 5408
imp 5409 89
imp 5405 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
spec 5413 5 2012
imp 791 2338
imp 766 2376
all 5418
imp 5107 2404
all 5420
all 5421
spec 826 127 2012
spec 5422 17 5423
spec 5419 5 5424
spec 5417 1 5425
mp 822 5426 2012
mp 798 5416 5427
intro 5428
mp 5415 2012 5429
intro 5430
gen 5431
mp 1493 2012 5432
intro 5433
dne 5434
mp 5404 2012 5435
intro 5436
gen 5437
mp 1496 5403 5438
intro 5439
dne 5440
mp 1685 2012 5441
intro 5442
= 0 0
imp 206 5444
* 5 0
+ 5446 1
= 5447 17
imp 5448 89
imp 409 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 259 5454
imp 5455 89
imp 5445 5456
imp 5457 89
spec 1683 0 2012
intro 4675
mp 5445 2012 5460
spec 2474 1 2475
mp 259 5462 2012
subst 1205 1 0 2012 2054
mp 2472 5463 5464
intro 5465
dne 5466
intro 5467
mp 5455 5461 5468
intro 5469
mp 5458 5459 5470
intro 5471
mp 1685 2012 5472
intro 5473
mp 207 5443 5474
intro 5475
dne 5476
gen 5477
gen 5478
mp 1687 5382 5479
intro 5480
+ 127 69
+ 0 70
= 5482 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
spec 1584 1 2012
spec 1583 5 5491
+ 142 69
= 5493 5483
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
+ 142 70
= 5482 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
+ 142 163
+ 394 268
= 5509 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
+ 394 163
+ 17 268
= 5518 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
= 5509 5519
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5526 5533
imp 5517 5534
+ 394 761
= 5536 1630
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
= 5536 1621
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 1628 5550
imp 5543 5551
all 5552
spec 1617 1 2012
spec 1616 5 5554
spec 5553 17 5555
spec 5535 0 5556
+ 127 70
= 5493 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
= 1574 5510
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5526 5572
spec 1640 1 2012
spec 1639 17 5574
spec 5573 5 5575
= 70 394
imp 5577 89
all 5578
imp 5579 89
+ 394 4187
+ 17 2973
= 5581 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 5526
imp 5580 5590
= 268 542
imp 5592 89
all 5593
imp 5594 89
+ 127 4896
+ 17 3017
= 5596 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 1628
imp 5595 5605
all 5606
spec 1650 1 2012
spec 1649 127 5608
spec 5607 17 5609
spec 5591 5 5610
mp 1660 2012 2012
intro 5612
intro 5613
mp 1662 2012 5614
intro 5615
dne 5616
mp 527 2012 2012
intro 5618
intro 5619
mp 1659 5617 5620
intro 5621
dne 5622
mp 527 5611 5623
mp 1596 5624 2012
mp 5565 5576 5625
mp 5508 5557 5626
spec 1653 1 2012
spec 1652 17 5628
mp 446 2012 2012
intro 5630
intro 5631
mp 1662 2012 5632
intro 5633
dne 5634
mp 446 5629 5635
mp 5500 5627 5636
mp 5490 5492 5637
mp 298 2012 5638
mp 527 2012 5623
imp 1777 446
imp 398 5641
all 5642
imp 5643 89
imp 5580 5644
imp 5645 89
imp 5646 89
imp 3975 5647
mp 5646 2012 2012
intro 5649
intro 5650
mp 5648 2012 5651
intro 5652
dne 5653
mp 5643 2012 2012
intro 5655
intro 5656
mp 5645 5654 5657
intro 5658
dne 5659
spec 5642 1 5660
+ 394 69
= 5662 5483
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
spec 1583 127 5491
= 5662 5501
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
+ 542 163
= 5678 5510
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
= 5678 5519
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5526 5692
imp 5685 5693
+ 549 761
= 5695 1630
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
= 5695 1621
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 1628 5709
imp 5702 5710
all 5711
spec 1616 127 5554
spec 5712 17 5713
spec 5694 0 5714
+ 394 70
= 5493 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
spec 5573 127 5575
= 70 542
imp 5725 89
all 5726
imp 5727 89
= 4897 5597
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 5526
imp 5728 5736
= 268 549
imp 5738 89
all 5739
imp 5740 89
+ 127 4917
+ 17 3160
= 5742 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 1628
imp 5741 5751
all 5752
spec 1649 142 5608
spec 5753 17 5754
spec 5737 127 5755
mp 398 5756 2012
+ 142 2973
= 5581 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
+ 542 4896
= 5766 5597
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
+ 17 4896
+ 542 3017
= 5774 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5773 5782
+ 17 4917
= 5784 4919
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5750 5791
all 5792
spec 1640 142 2012
spec 5793 127 5794
spec 5783 17 5795
mp 5765 5796 2012
mp 4893 5757 5797
mp 5723 5724 5798
mp 5677 5715 5799
mp 446 5629 2012
mp 5500 5800 5801
mp 5669 5670 5802
mp 527 5661 5803
mp 398 5804 2012
intro 5805
intro 5806
gen 5807
mp 1665 5640 5808
intro 5809
mp 1668 5639 5810
intro 5811
intro 5812
intro 5813
gen 5814
gen 5815
gen 5816
gen 5817
mp 1677 5481 5818
intro 5819
+ 0 1620
= 1619 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
+ 17 5013
= 5829 1575
imp 5830 89
all 5831
imp 5832 89
spec 5826 0 2012
+ 5 5006
= 5835 5483
spec 5831 1 2012
= 5829 1
= 163 1
+ 0 163
= 1 5840
= 5840 1
+ 0 3754
spec 3 3754 2012
= 5840 2
refl 5483
law 5846
subst 5845 70 3754 3961 5847
subst 5842 5843 3754 5844 5848
subst 5841 5483 3754 5849 5847
subst 5839 3754 5483 5850 3961
subst 3960 70 5 2012 3963
subst 768 70 5483 5851 5852
+ 5 0
add0 5
law 5855
= 5829 25
refl 5835
law 5858
subst 5857 5006 0 5021 5859
subst 5838 5854 5 5856 5860
subst 5838 5 5483 5853 5861
mp 5836 5837 5862
intro 5863
mp 5833 5834 5864
intro 5865
mp 5828 2012 5866
intro 5867
gen 5868
mp 943 2012 5869
intro 5870
dne 5871
intro 5872
gen 5873
gen 5874
mp 1654 5820 5875
intro 5876
+ 127 2973
= 4885 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
+ 142 3017
= 4897 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
+ 542 4917
+ 394 3160
= 5894 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
* 549 378
+ 394 5903
= 5904 5886
imp 5905 89
all 5906
imp 5907 89
spec 5900 69 2012
* 542 69
+ 142 5910
* 542 70
+ 127 5912
= 5911 5913
spec 5906 70 2012
= 5904 1
* 4185 5
+ 142 5917
* 549 127
* 5919 17
+ 394 5920
= 5921 1
+ 394 4185
= 5923 1
= 4885 1
+ 127 4186
* 5919 5
+ 142 5927
= 5928 1
* 17 542
* 1 5930
+ 5931 127
* 549 163
+ 142 5933
= 1 5934
= 5934 1
+ 127 5931
+ 1 142
= 143 5938
spec 15 127 2012
spec 5939 5931 5940
= 5934 143
= 5933 1
* 542 3754
* 549 2499
= 5945 1
* 1 4185
* 5 5919
= 5948 59
* 1 549
= 3017 5950
spec 66 542 2012
spec 5951 17 5952
refl 5947
law 5954
subst 5949 4185 5930 5953 5955
* 1 542
* 5957 17
* 5 549
* 5959 1
* 5 3017
= 5960 5961
spec 85 542 4462
spec 5962 17 5963
* 2973 17
* 4896 127
= 5966 3839
spec 5951 1 5952
refl 5965
law 5969
subst 5967 2973 5957 5968 5970
= 1 5966
* 4896 1
* 549 59
= 5973 5974
* 4917 1
* 720 59
= 5976 5977
all 5978
spec 86 542 2012
spec 5979 1 5980
spec 5975 17 5981
subst 5972 5965 5944 5982 5970
subst 5946 5965 5958 5971 5983
subst 5946 5958 5947 5964 5984
subst 5946 5947 5931 5956 5985
= 5933 3017
refl 5912
law 5988
subst 5987 70 3754 3961 5989
subst 5943 5944 5931 5986 5990
refl 5913
law 5992
subst 5942 5912 5931 5991 5993
subst 5936 5937 5932 5941 5994
subst 5935 5913 5932 5995 5993
= 5928 143
= 5927 1
* 5930 1
* 127 549
* 6000 5
= 6001 1
* 17 5957
* 127 5959
= 6004 1
* 3754 542
spec 4491 542 4492
* 70 542
* 163 549
= 6009 5950
refl 6008
law 6011
subst 6010 70 3754 3961 6012
= 1 6009
spec 4363 542 4502
subst 6014 6008 6003 6015 6012
subst 6005 6008 6006 6013 6016
subst 6005 6006 5931 6007 6017
* 17 2973
* 127 4896
= 6020 268
refl 6019
law 6022
subst 6021 2973 5957 5968 6023
* 6000 1
* 127 3017
= 6025 6026
spec 4500 542 4501
spec 6027 1 6028
subst 6002 6019 6003 6024 6029
subst 6002 6003 5931 6018 6030
= 5927 64
refl 4186
law 6033
subst 6032 4185 5930 5953 6034
subst 5998 5999 5931 6031 6035
refl 5926
law 6037
subst 5997 4186 5931 6036 6038
subst 5929 5937 5932 5941 6039
subst 5929 5932 5913 5996 6040
+ 142 64
= 4885 6042
= 1 5919
refl 4185
law 6045
subst 6044 4185 394 2012 6046
refl 1589
law 6048
subst 6043 394 4185 6047 6049
subst 5925 5926 5913 6041 6050
subst 5924 1589 5913 6051 2012
+ 394 3754
= 5921 6053
refl 5918
law 6055
subst 6054 4185 394 2012 6056
subst 5922 1587 5913 6052 6057
* 5 5930
+ 6059 142
= 1 5921
+ 142 6059
+ 1 394
= 3059 6063
spec 15 142 2012
spec 6064 6059 6065
= 5921 3059
= 5920 1
* 5930 5
* 6000 17
= 6070 1
* 5 542
* 17 6072
* 17 549
* 127 6074
= 6075 1
* 1069 542
= 4484 4507
spec 4364 17 4365
spec 6078 542 6079
* 69 542
* 378 549
= 6082 5950
refl 6081
law 6084
subst 6083 69 1069 3842 6085
= 1 6082
= 1751 4440
spec 4500 5 4501
spec 6088 542 6089
subst 6087 6081 6073 6090 6085
subst 6076 6081 6077 6086 6091
subst 6076 6077 6059 6080 6092
* 17 4187
* 549 17
* 127 6095
= 6096 268
spec 5951 5 5952
refl 6094
law 6099
subst 6097 4187 6072 6098 6100
spec 6027 5 6028
subst 6071 6094 6073 6101 6102
subst 6071 6073 6059 6093 6103
= 5920 3754
refl 5917
law 6106
subst 6105 4185 5930 5953 6107
subst 6068 6069 6059 6104 6108
subst 6067 5917 6059 6109 6056
subst 5922 6062 6060 6066 6110
subst 6061 5918 6060 6111 6056
= 5904 3059
= 5903 1
* 542 1069
* 549 929
= 6116 1
* 5 4185
* 17 5919
= 6119 70
refl 6118
law 6121
subst 6120 4185 5930 5953 6122
* 6072 17
* 6074 1
* 17 3017
= 6125 6126
spec 4364 542 4365
spec 6127 17 6128
* 4187 17
* 6095 127
= 6131 3839
refl 6130
law 6133
subst 6132 4187 6072 6098 6134
= 1 6131
* 6095 1
* 549 70
= 6137 6138
spec 5979 5 5980
spec 6139 17 6140
subst 6136 6130 6115 6141 6134
subst 6117 6130 6124 6135 6142
subst 6117 6124 6118 6129 6143
subst 6117 6118 6059 6123 6144
= 5903 3017
refl 5910
law 6147
subst 6146 69 1069 3842 6148
subst 6114 6115 6059 6145 6149
refl 5911
law 6151
subst 6113 5910 6059 6150 6152
subst 5916 6062 6060 6066 6153
subst 5916 6060 5918 6112 6154
subst 5916 5918 5913 6058 6155
mp 5914 5915 6156
intro 6157
mp 5908 5909 6158
intro 6159
mp 5902 2012 6160
intro 6161
gen 6162
mp 1592 2012 6163
intro 6164
dne 6165
mp 5893 2012 6166
intro 6167
gen 6168
mp 1595 2012 6169
intro 6170
dne 6171
mp 5885 2012 6172
intro 6173
gen 6174
mp 1644 2012 6175
intro 6176
dne 6177
intro 6178
intro 6179
gen 6180
gen 6181
gen 6182
gen 6183
mp 1651 5877 6184
intro 6185
spec 4891 1 2012
= 1621 1619
spec 4879 5 2012
+ 142 2364
= 1 6190
refl 1619
law 6192
subst 6191 1619 1621 2012 6193
mp 6188 6189 6194
intro 6195
mp 4881 6187 6196
intro 6197
mp 4893 2012 6198
intro 6199
gen 6200
mp 1624 2012 6201
intro 6202
dne 6203
mp 4884 2012 6204
intro 6205
gen 6206
mp 1627 2012 6207
intro 6208
dne 6209
intro 6210
gen 6211
gen 6212
gen 6213
mp 1641 6186 6214
intro 6215
= 5581 5878
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
= 5766 5886
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
+ 549 4917
= 6231 5895
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
* 896 5
+ 720 6239
* 896 1
+ 542 6241
= 6240 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
* 720 148
+ 549 6250
= 6251 5895
imp 6252 89
all 6253
imp 6254 89
spec 6247 150 2012
* 549 150
+ 542 6257
* 549 25
+ 142 6259
= 6258 6260
spec 6253 25 2012
= 6251 1
+ 542 5919
+ 6264 4896
* 720 142
+ 549 6266
* 720 17
+ 6267 6268
= 6269 1
+ 394 6095
+ 6271 4896
+ 542 5261
+ 6273 6268
= 6274 1
+ 4897 6095
+ 542 6268
+ 6277 5261
= 6278 1
+ 5886 6095
+ 394 4917
+ 6281 5261
= 6282 1
+ 6074 142
+ 5950 6284
* 720 150
+ 394 6286
= 1 6287
= 6287 1
+ 5950 6074
+ 142 6290
* 5 720
* 127 720
+ 6292 6293
+ 394 6294
= 6295 1
+ 142 6074
+ 5950 6297
+ 394 6293
+ 6292 6299
+ 6292 1
= 6300 6301
spec 6064 6074 6065
refl 6298
law 6304
subst 6302 6297 6284 6303 6305
+ 394 6301
+ 6292 3059
= 6307 6308
+ 542 8
+ 5 3070
= 6310 6311
all 6312
spec 34 142 2012
spec 6313 5950 6314
spec 6309 6074 6315
subst 6296 6298 6285 6306 6316
= 6287 3059
= 6286 1
* 549 42
+ 5 127
* 720 6321
= 6322 1
+ 3017 6095
+ 4917 5261
= 6325 1
+ 5950 6095
+ 6292 5261
= 6328 6301
* 1 720
= 3160 6330
spec 66 549 2012
spec 6331 17 6332
refl 6327
law 6334
subst 6329 6095 6074 6333 6335
+ 1 5261
= 6325 6337
spec 6331 1 6332
refl 6324
law 6340
subst 6338 3017 5950 6339 6341
subst 6326 6327 6290 6336 6342
* 720 8
+ 4917 3160
= 6344 6345
* 896 8
+ 6239 6241
= 6347 6348
all 6349
spec 74 549 2012
spec 6350 1 6351
spec 6346 17 6352
subst 6323 6324 6290 6343 6353
= 6286 3160
spec 2136 1 2137
refl 6259
law 6357
subst 6355 25 42 6356 6358
subst 6319 6320 6290 6354 6359
refl 6260
law 6361
subst 6318 6259 6290 6360 6362
subst 6289 6291 6285 6317 6363
subst 6288 6260 6285 6364 6362
+ 5950 142
+ 6366 6074
+ 6292 394
+ 6368 6293
= 6369 1
+ 6368 1
= 6371 6308
* 17 896
+ 6373 5
+ 6374 1
+ 6373 8
= 6375 6376
all 6377
spec 23 5950 2012
spec 6378 142 6379
spec 6372 6074 6380
subst 6370 6298 6285 6306 6381
+ 6366 6095
+ 6368 5261
= 6384 6371
refl 6383
law 6386
subst 6385 6095 6074 6333 6387
= 6282 6337
= 6281 1
+ 142 5950
spec 6064 5950 6065
= 6281 3059
refl 5886
law 6394
subst 6393 3017 5950 6339 6395
subst 6390 6391 6366 6392 6396
refl 6280
law 6398
subst 6389 5886 6366 6397 6399
subst 6283 6383 6367 6388 6400
subst 6283 6367 6285 6382 6401
subst 6283 6285 6260 6365 6402
= 6278 6337
refl 6276
law 6405
subst 6404 4897 5886 2012 6406
subst 6279 6280 6260 6403 6407
+ 6074 394
+ 5959 6409
= 1 6278
+ 5959 394
+ 6412 6074
* 17 720
+ 6414 542
+ 6415 6293
= 6416 1
+ 394 6074
+ 5959 6418
+ 542 6293
+ 6414 6420
+ 6414 1
= 6421 6422
+ 1 542
= 3070 6424
spec 15 394 2012
spec 6425 6074 6426
refl 6419
law 6428
subst 6423 6418 6409 6427 6429
+ 6415 1
+ 6414 3070
= 6431 6432
* 127 896
+ 6434 5
+ 6435 1
+ 6434 8
= 6436 6437
all 6438
spec 23 5959 2012
spec 6439 394 6440
spec 6433 6074 6441
subst 6417 6419 6410 6430 6442
+ 6412 6095
+ 6415 5261
= 6445 6431
refl 6444
law 6447
subst 6446 6095 6074 6333 6448
= 6277 1
+ 394 5959
spec 6425 5959 6426
= 6277 3070
spec 6331 5 6332
refl 4897
law 6455
subst 6453 4896 5959 6454 6456
subst 6450 6451 6412 6452 6457
subst 6404 4897 6412 6458 6406
subst 6279 6444 6413 6449 6459
subst 6279 6413 6410 6443 6460
subst 6411 6276 6410 6461 6406
+ 6409 5959
+ 6293 542
+ 6464 6414
= 6465 1
+ 6074 6412
+ 6293 6422
+ 6293 1
+ 6414 6469
= 6468 6470
* 142 896
+ 6472 8
+ 6472 1
+ 5 6474
= 6473 6475
all 6476
spec 34 6074 2012
spec 6477 5959 6478
spec 6471 394 6479
+ 6074 6451
+ 542 6414
+ 6293 6482
= 6483 6469
refl 6481
law 6485
subst 6484 6451 6412 6452 6486
+ 6464 1
+ 6293 3070
= 6488 6489
+ 6472 5
+ 6491 1
= 6492 6473
all 6493
spec 23 6074 2012
spec 6494 394 6495
spec 6490 5959 6496
subst 6466 6481 6467 6487 6497
subst 6466 6467 6410 6480 6498
+ 6409 4896
+ 6464 6268
= 6501 6488
refl 6500
law 6503
subst 6502 4896 5959 6454 6504
+ 1 6268
= 6274 6506
= 6273 1
= 6273 3070
refl 6271
law 6510
subst 6509 6095 6074 6333 6511
subst 6508 6418 6409 6427 6512
refl 6272
law 6514
subst 6507 6271 6409 6513 6515
subst 6275 6500 6463 6505 6516
subst 6275 6463 6410 6499 6517
subst 6275 6410 6276 6462 6518
subst 6275 6276 6260 6408 6519
= 6269 6506
refl 6265
law 6522
subst 6521 6264 6271 2012 6523
subst 6270 6272 6260 6520 6524
+ 6000 542
+ 5959 6526
= 1 6269
+ 6526 5959
* 142 720
+ 6530 549
+ 6531 6414
= 6532 1
+ 5959 542
+ 6000 6534
+ 6530 6422
+ 6530 1
+ 6414 6537
= 6536 6538
* 394 896
+ 6540 8
+ 6540 1
+ 5 6542
= 6541 6543
all 6544
spec 34 6000 2012
spec 6545 5959 6546
spec 6539 542 6547
+ 542 5959
+ 6000 6549
+ 549 6414
+ 6530 6551
= 6552 6537
+ 549 1
+ 1 549
= 6554 6555
spec 15 542 2012
spec 6556 5959 6557
refl 6550
law 6559
subst 6553 6549 6534 6558 6560
+ 6531 1
+ 6530 6554
= 6562 6563
+ 6540 5
+ 6565 1
= 6566 6541
all 6567
spec 23 6000 2012
spec 6568 542 6569
spec 6564 5959 6570
subst 6533 6550 6535 6561 6571
subst 6533 6535 6527 6548 6572
+ 6526 4896
+ 6531 6268
= 6575 6562
refl 6574
law 6577
subst 6576 4896 5959 6454 6578
= 6267 1
+ 542 6000
spec 6556 6000 6557
= 6267 6554
spec 6331 127 6332
refl 6264
law 6585
subst 6583 5919 6000 6584 6586
subst 6580 6581 6526 6582 6587
subst 6521 6264 6526 6588 6523
subst 6270 6574 6529 6579 6589
subst 6270 6529 6527 6573 6590
subst 6528 6265 6527 6591 6523
+ 5959 6000
+ 542 6593
+ 6414 6530
+ 549 6595
= 6596 1
+ 5959 6581
+ 549 6530
+ 6414 6599
= 6600 6422
refl 6598
law 6602
subst 6601 6581 6526 6582 6603
+ 549 6422
+ 6414 6554
= 6605 6606
+ 720 8
+ 720 1
+ 5 6609
= 6608 6610
all 6611
spec 34 542 2012
spec 6612 5959 6613
spec 6607 6000 6614
subst 6597 6598 6527 6604 6615
= 6251 6554
= 6250 1
* 549 6321
+ 17 142
* 720 6620
= 6621 1
+ 4896 5919
+ 6268 6266
= 6624 1
+ 5959 5919
+ 6414 6266
= 6627 6422
refl 6626
law 6629
subst 6628 5919 6000 6584 6630
+ 1 6266
= 6624 6632
refl 6623
law 6634
subst 6633 4896 5959 6454 6635
subst 6625 6626 6593 6631 6636
* 720 25
+ 6268 3160
= 6638 6639
spec 6350 5 6351
spec 6640 127 6641
subst 6622 6623 6593 6637 6642
= 6250 3160
spec 5939 5 5940
refl 6257
law 6646
subst 6644 150 6321 6645 6647
subst 6618 6619 6593 6643 6648
refl 6258
law 6650
subst 6617 6257 6593 6649 6651
subst 6263 6594 6527 6616 6652
subst 6263 6527 6265 6592 6653
subst 6263 6265 6260 6525 6654
mp 6261 6262 6655
intro 6656
mp 6255 6256 6657
intro 6658
mp 6249 2012 6659
intro 6660
gen 6661
mp 5889 2012 6662
intro 6663
dne 6664
mp 6238 2012 6665
intro 6666
gen 6667
mp 5892 2012 6668
intro 6669
dne 6670
mp 6230 2012 6671
intro 6672
gen 6673
mp 1592 2012 6674
intro 6675
dne 6676
mp 6223 2012 6677
intro 6678
gen 6679
mp 1595 2012 6680
intro 6681
dne 6682
intro 6683
intro 6684
gen 6685
gen 6686
gen 6687
gen 6688
mp 1618 6216 6689
intro 6690
+ 127 161
= 1620 6692
imp 6693 89
all 6694
imp 6695 89
= 1620 161
imp 6697 89
all 6698
imp 6699 89
+ 142 5
= 1588 6701
imp 6702 89
all 6703
imp 6704 89
= 1588 142
imp 6706 89
all 6707
imp 6708 89
imp 6705 6709
imp 4122 6710
= 2973 18
imp 6712 89
all 6713
imp 6714 89
imp 6715 2986
imp 2977 6716
all 6717
spec 1572 127 2012
spec 6718 17 6719
spec 6711 163 6720
= 163 163
spec 6698 5 2012
refl 163
law 6724
mp 6722 6723 6725
intro 6726
mp 6700 6721 6727
= 268 1574
spec 6694 1 2012
= 761 1
= 1 6692
refl 1574
law 6733
subst 6732 1574 1575 2012 6734
+ 0 761
= 1 6736
= 6736 1
+ 0 3839
spec 3 3839 2012
= 6736 2
refl 1575
law 6742
subst 6741 268 3839 4468 6743
subst 6738 6739 3839 6740 6744
subst 6737 1575 3839 6745 6743
subst 6731 3839 1575 6746 4468
subst 6731 1575 1574 6735 6747
mp 6729 6730 6748
intro 6749
mp 6696 6728 6750
mp 1645 2012 6751
intro 6752
gen 6753
mp 1578 2012 6754
intro 6755
dne 6756
mp 272 2012 6757
intro 6758
gen 6759
mp 1581 2012 6760
intro 6761
dne 6762
intro 6763
gen 6764
gen 6765
mp 1585 6691 6766
intro 6767
+ 5 17
= 268 6769
imp 6770 89
all 6771
imp 6772 89
= 1620 18
imp 6774 89
all 6775
imp 6776 89
imp 6777 2545
imp 3762 6778
= 1588 18
imp 6780 89
all 6781
imp 6782 89
imp 6783 4122
imp 3771 6784
all 6785
spec 1567 17 2012
spec 6786 1 6787
spec 6779 5 6788
mp 1154 6789 2012
spec 5072 1 5073
subst 2545 8 13 6791 2012
mp 6773 6790 6792
intro 6793
intro 6794
gen 6795
gen 6796
gen 6797
mp 1573 6768 6798
intro 6799
+ 127 17
= 1620 6801
imp 6802 89
all 6803
= 1588 127
imp 6805 89
all 6806
imp 6807 89
+ 142 127
+ 6809 1
= 6810 142
imp 6811 89
all 6812
imp 6813 89
spec 102 142 2012
subst 2977 0 17 2480 6815
intro 6816
= 128 0
imp 6818 89
all 6819
imp 6820 89
spec 1480 17 2012
+ 127 142
+ 6823 1
+ 0 142
= 6824 6825
imp 6826 89
all 6827
imp 6828 89
+ 6701 1
+ 0 5
= 6830 6831
imp 6832 89
all 6833
imp 6834 89
= 143 0
imp 6836 89
all 6837
imp 6838 89
imp 6835 6839
+ 505 1
= 6841 18
imp 6842 89
all 6843
imp 6844 89
= 3059 17
imp 6846 89
all 6847
imp 6848 89
imp 6845 6849
all 6850
spec 181 17 2012
spec 6851 0 6852
spec 6840 127 6853
= 6810 6825
imp 6855 89
all 6856
imp 6857 89
= 6824 6809
imp 6859 89
all 6860
imp 6861 89
+ 142 394
+ 6863 1
+ 394 142
= 6864 6865
imp 6866 89
all 6867
imp 6868 89
+ 6865 1
= 6870 5
imp 6871 89
all 6872
imp 6873 89
= 6864 5
imp 6875 89
all 6876
imp 6877 89
imp 6874 6878
imp 6869 6879
+ 0 127
+ 394 542
+ 6882 1
= 6883 17
imp 6884 89
all 6885
imp 6886 89
= 6883 5
imp 6888 89
all 6889
imp 6890 89
imp 123 6891
imp 6887 6892
all 6893
+ 17 127
spec 140 6895 2012
spec 6894 6801 6896
spec 6880 6881 6897
= 6895 6801
= 6823 1
imp 6900 6878
spec 125 6895 2012
spec 6901 6801 6902
= 1 6809
spec 5939 17 5940
refl 6801
law 6906
subst 6904 6801 6895 6905 6907
mp 6899 6903 6908
mp 6862 6898 6909
= 143 6825
imp 6911 89
all 6912
imp 6913 89
= 6870 394
imp 6915 89
all 6916
imp 6917 89
imp 3067 6874
imp 6918 6919
+ 542 394
+ 6921 1
= 6922 17
imp 6923 89
all 6924
imp 6925 89
= 6922 5
imp 6927 89
all 6928
imp 6929 89
imp 123 6930
imp 6926 6931
all 6932
spec 140 6801 2012
spec 6933 127 6934
spec 6920 6881 6935
mp 6814 6936 2012
= 127 6881
= 142 1
imp 6939 3067
spec 125 127 2012
spec 6940 6881 6941
= 1 6825
spec 3 127 2012
refl 6881
law 6945
subst 6943 6881 127 6944 6946
mp 6938 6942 6947
mp 6914 6937 6948
mp 6858 6910 6949
mp 6829 6854 6950
mp 6821 6822 6951
mp 780 6817 6952
intro 6953
= 5200 142
imp 6955 89
all 6956
imp 6957 89
= 6810 1586
imp 6959 89
all 6960
imp 6961 89
= 6870 4185
imp 6963 89
all 6964
imp 6965 89
+ 4185 1
= 6967 5
imp 6968 89
all 6969
imp 6970 89
imp 6971 6874
imp 6966 6972
spec 6933 1620 6934
spec 6973 127 6974
= 6801 1620
= 6809 1
imp 6977 6874
spec 125 6801 2012
spec 6978 1620 6979
= 1 1586
refl 1620
law 6982
subst 6981 1620 6801 2012 6983
mp 6976 6980 6984
mp 6962 6975 6985
= 2365 142
imp 6987 89
all 6988
imp 6989 89
= 5200 2364
imp 6991 89
all 6992
imp 6993 89
* 542 127
= 6967 6995
imp 6996 89
all 6997
imp 6998 89
+ 6995 1
= 7000 5
imp 7001 89
all 7002
imp 7003 89
imp 7004 6971
imp 6999 7005
+ 5919 1
= 7007 17
imp 7008 89
all 7009
imp 7010 89
= 7007 5
imp 7012 89
all 7013
imp 7014 89
imp 123 7015
imp 7011 7016
all 7017
spec 140 1620 2012
spec 7018 761 7019
spec 7006 127 7020
= 3059 394
imp 7022 89
all 7023
imp 7024 89
= 3070 542
imp 7026 89
all 7027
imp 7028 89
= 6967 4187
imp 7030 89
all 7031
imp 7032 89
imp 123 7033
imp 7029 7034
= 6554 549
imp 7036 89
all 7037
imp 7038 89
+ 6095 1
= 7040 4896
imp 7041 89
all 7042
imp 7043 89
imp 123 7044
imp 7039 7045
all 7046
= 6609 127
imp 7048 89
all 7049
imp 7050 89
+ 6268 1
= 7052 163
imp 7053 89
all 7054
imp 7055 89
imp 123 7056
imp 7051 7057
all 7058
all 7059
spec 172 142 2012
spec 7060 142 7061
spec 7047 1 7062
spec 7035 5 7063
spec 107 142 2012
mp 7025 7064 7065
imp 302 294
spec 221 5 2012
spec 7067 1 7068
mp 215 7069 2012
mp 219 7066 7070
mp 6994 7021 7071
= 761 127
= 2364 1
imp 7074 7004
spec 125 761 2012
spec 7075 127 7076
mp 7073 7077 2012
mp 6990 7072 7078
mp 6958 6986 7079
mp 6814 6954 7080
mp 6808 2012 7081
intro 7082
= 2973 142
imp 7084 89
all 7085
imp 7086 89
spec 7085 1 2012
= 4877 6809
+ 1 4187
= 7090 5938
= 4187 142
imp 7091 7092
+ 1 6095
= 7094 13
= 6095 5
imp 7095 7096
all 7097
spec 46 1588 2012
spec 7098 127 7099
spec 7093 142 7100
= 5581 1
+ 2364 1588
+ 6995 4187
= 7104 1
* 394 25
* 542 150
= 7107 1
= 7107 2973
refl 7106
law 7110
subst 7109 25 5 2012 7111
subst 7108 1586 6809 2012 7112
= 1 7107
* 542 128
+ 6995 2973
= 7115 7116
* 549 8
+ 4896 3017
= 7118 7119
all 7120
spec 74 394 2012
spec 7121 17 7122
spec 7117 1 7123
subst 7114 7106 7103 7124 7111
subst 7105 7106 6809 7113 7125
= 5581 7090
= 1 6995
refl 2364
law 7129
subst 7128 2364 142 2012 7130
refl 4877
law 7132
subst 7127 142 2364 7131 7133
subst 7102 7103 6809 7126 7134
mp 7089 7101 7135
mp 6805 7088 7136
intro 7137
mp 7087 2012 7138
intro 7139
gen 7140
mp 122 2012 7141
intro 7142
dne 7143
mp 6808 2012 7144
intro 7145
mp 215 7083 7146
intro 7147
dne 7148
mp 6808 2012 7149
intro 7150
gen 7151
mp 6804 2012 7152
intro 7153
dne 7154
mp 3762 2012 7155
intro 7156
gen 7157
mp 271 2012 7158
intro 7159
dne 7160
intro 7161
intro 7162
gen 7163
gen 7164
gen 7165
mp 1568 6800 7166
intro 7167
mp 1543 2012 2012
intro 7169
intro 7170
mp 1545 2012 7171
intro 7172
dne 7173
mp 298 2012 2012
intro 7175
intro 7176
mp 1542 7174 7177
intro 7178
dne 7179
mp 298 2012 7180
mp 1545 2012 5632
intro 7182
dne 7183
mp 446 2012 7184
imp 527 446
imp 398 7186
all 7187
imp 7188 89
imp 3854 7189
imp 7190 89
imp 7191 89
imp 3975 7192
mp 7191 2012 2012
intro 7194
intro 7195
mp 7193 2012 7196
intro 7197
dne 7198
mp 7188 2012 2012
intro 7200
intro 7201
mp 7190 7199 7202
intro 7203
dne 7204
spec 7187 1 7205
mp 527 7206 2012
mp 446 7207 2012
intro 7208
intro 7209
gen 7210
mp 1549 7185 7211
intro 7212
mp 1552 7181 7213
intro 7214
intro 7215
gen 7216
gen 7217
gen 7218
mp 1559 7168 7219
intro 7220
imp 2304 89
imp 2351 89
all 7223
imp 7224 89
spec 7223 1 2012
imp 791 2351
imp 766 2390
all 7228
imp 5107 2417
all 7230
all 7231
spec 1518 127 2012
spec 7232 17 7233
spec 7229 5 7234
spec 7227 1 7235
mp 822 7236 2012
mp 1514 7226 7237
intro 7238
mp 7225 2012 7239
intro 7240
gen 7241
mp 1493 2012 7242
intro 7243
dne 7244
mp 7222 2012 7245
intro 7246
gen 7247
mp 1496 5403 7248
intro 7249
dne 7250
mp 1535 2012 7251
intro 7252
= 5 5
imp 206 7254
+ 59 17
= 7256 17
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 201 7261
imp 7262 89
imp 259 7263
imp 7264 89
imp 7255 7265
imp 7266 89
spec 1533 5 2012
intro 3680
mp 7255 2012 7269
mp 7264 7270 5468
intro 7271
mp 7267 7268 7272
intro 7273
mp 1535 2012 7274
intro 7275
mp 207 7253 7276
intro 7277
dne 7278
gen 7279
gen 7280
mp 1537 7221 7281
intro 7282
= 246 183
imp 7284 89
all 7285
imp 7286 89
imp 201 259
imp 7287 7288
spec 2237 208 2238
spec 7289 17 7290
imp 112 250
spec 190 0 2012
spec 7292 1 7293
mp 112 7294 5397
mp 250 7291 7295
mp 821 2012 4683
intro 7297
dne 7298
mp 453 7296 7299
mp 523 2476 7300
mp 2471 7301 2480
intro 7302
dne 7303
intro 7304
mp 1502 2012 7305
mp 453 2012 7299
spec 1505 5 2012
mp 821 2012 5122
intro 7309
dne 7310
mp 819 7308 7311
intro 7312
mp 1507 7307 7313
intro 7314
intro 7315
mp 1511 7306 7316
intro 7317
intro 7318
gen 7319
gen 7320
gen 7321
gen 7322
mp 1519 7283 7323
intro 7324
spec 367 1 2012
mp 259 7326 2012
imp 807 89
all 7328
imp 7329 89
imp 2278 89
all 7331
imp 7332 89
subst 1399 5 208 2012 3680
= 7 183
imp 7335 89
all 7336
imp 7337 89
* 183 1
+ 7339 5
= 7340 142
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
imp 7347 89
all 7348
spec 330 1 2012
spec 329 17 7350
* 313 5
+ 7352 1
= 7353 394
imp 7354 89
imp 2873 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
+ 598 1
= 7364 542
imp 7365 89
imp 2949 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
spec 7372 1 2012
imp 616 7342
imp 7376 89
spec 7358 5 2012
mp 616 2012 2012
mp 7341 7379 2012
intro 7380
mp 7377 7378 7381
intro 7382
mp 7360 7375 7383
intro 7384
mp 7374 2012 7385
intro 7386
gen 7387
mp 7343 2012 7388
intro 7389
dne 7390
intro 7391
mp 7344 2012 2012
intro 7393
intro 7394
mp 7346 2012 7395
intro 7396
dne 7397
mp 7344 7392 7398
intro 7399
mp 7338 2012 2012
intro 7401
intro 7402
mp 7346 2012 7403
intro 7404
dne 7405
mp 7338 7400 7406
intro 7407
mp 7347 7408 2012
mp 7363 2012 7409
intro 7410
gen 7411
mp 7349 7351 7412
intro 7413
dne 7414
subst 7333 208 5 7334 7415
mp 7330 2012 7416
intro 7417
gen 7418
mp 211 7327 7419
intro 7420
dne 7421
intro 7422
gen 7423
gen 7424
mp 1500 7325 7425
intro 7426
mp 102 2012 4297
spec 92 1 2012
mp 92 2012 7429
intro 2012
intro 7431
gen 7432
mp 1484 7430 7433
intro 7434
mp 1487 7428 7435
intro 7436
gen 7437
mp 1491 7427 7438
intro 7439
spec 229 1 2012
spec 228 0 7441
mp 1479 7442 2012
mp 112 7443 5397
intro 7444
gen 7445
mp 1481 7440 7446
intro 7447
spec 3669 1 3670
mp 1120 2012 2012
intro 7450
intro 7451
mp 1210 2012 7452
intro 7453
dne 7454
mp 1120 7449 7455
subst 1205 1 51 2012 2054
mp 3667 7456 7457
intro 7458
spec 1472 1 2012
mp 1471 7460 2012
mp 1203 7459 7461
intro 7462
intro 7463
gen 7464
mp 1476 7448 7465
intro 7466
spec 1466 1 2012
spec 1465 51 7468
mp 1471 7469 2012
mp 97 7470 3995
intro 7471
gen 7472
mp 1473 7467 7473
intro 7474
imp 294 768
imp 136 7476
spec 229 5 2012
spec 7477 1 7478
imp 207 136
imp 1154 7480
spec 1347 5 2012
spec 7481 1 7482
mp 944 7483 2012
mp 207 7484 2012
mp 123 7479 7485
spec 1347 1 2012
spec 1346 5 7487
mp 298 7488 2012
mp 1340 7489 2012
mp 219 7486 7490
mp 119 2012 7491
intro 7492
subst 119 0 5 4291 2012
intro 7494
= 48 17
imp 7496 89
all 7497
imp 7498 89
spec 1338 5 2012
subst 446 1 0 2012 2012
mp 7499 7500 7501
mp 781 7495 7502
subst 1205 1 5 7503 2054
mp 119 2012 7504
intro 7505
mp 207 7493 7506
intro 7507
dne 7508
mp 119 2012 7509
intro 7510
subst 768 0 1 5464 2012
intro 7512
spec 1338 1 2012
subst 298 5 0 2012 2012
mp 1337 7514 7515
mp 206 7513 7516
mp 119 2012 7517
intro 7518
mp 1340 7511 7519
intro 7520
dne 7521
intro 7522
intro 7523
gen 7524
gen 7525
mp 1467 7475 7526
intro 7527
spec 1453 1 2012
mp 1450 2012 2012
intro 7530
intro 7531
mp 1452 7529 7532
intro 7533
dne 7534
imp 527 89
imp 453 7536
imp 1120 7537
spec 7538 1 2012
mp 1120 7539 2012
mp 409 7540 2012
imp 1154 944
imp 3854 7542
spec 1158 1 2012
spec 1157 5 7544
spec 7543 17 7545
mp 298 7546 2012
mp 3854 7547 2012
mp 446 7541 7548
intro 7549
intro 7550
intro 7551
gen 7552
mp 1445 7450 7553
intro 7554
mp 1448 7535 7555
intro 7556
mp 1417 2012 2012
intro 7558
intro 7559
mp 1456 2012 7560
intro 7561
dne 7562
mp 1417 7557 7563
intro 7564
mp 1456 2012 7177
intro 7566
dne 7567
mp 298 7565 7568
intro 7569
mp 1457 2012 2012
intro 7571
intro 7572
mp 1459 2012 7573
intro 7574
dne 7575
mp 1457 7570 7576
intro 7577
mp 1459 2012 7452
intro 7579
dne 7580
mp 1120 7578 7581
intro 7582
mp 1460 7583 2012
intro 7584
gen 7585
gen 7586
mp 1463 7528 7587
intro 7588
mp 1120 2012 7455
spec 1225 1 2012
spec 1224 5 7591
mp 298 7592 2012
mp 1120 7593 2012
mp 409 7594 2012
mp 1405 7595 2012
intro 7596
intro 7597
intro 7598
gen 7599
mp 1445 7590 7600
intro 7601
intro 7602
mp 1449 2012 7603
spec 1359 1 2012
mp 1120 7605 2012
mp 1212 7606 2012
spec 1429 1 2012
mp 1120 7608 2012
mp 409 7609 2012
mp 298 7610 2012
intro 7611
mp 409 2012 2012
intro 7613
intro 7614
mp 1350 2012 7615
intro 7616
dne 7617
mp 409 7612 7618
intro 7619
mp 1350 2012 7452
intro 7621
dne 7622
mp 1120 7620 7623
intro 7624
mp 1351 2012 2012
intro 7626
intro 7627
mp 1353 2012 7628
intro 7629
dne 7630
mp 1351 7625 7631
intro 7632
mp 1353 2012 7177
intro 7634
dne 7635
mp 298 7633 7636
intro 7637
mp 1354 7638 2012
mp 89 2012 7639
intro 7640
gen 7641
mp 1356 7607 7642
intro 7643
dne 7644
intro 7645
dne 7646
intro 7647
mp 1445 2012 2012
intro 7649
intro 7650
mp 1447 2012 7651
intro 7652
dne 7653
mp 1445 7648 7654
intro 7655
mp 1447 2012 7452
intro 7657
dne 7658
mp 1120 7656 7659
intro 7660
mp 1448 7661 2012
intro 7662
mp 1450 7604 7663
intro 7664
gen 7665
mp 1454 7589 7666
intro 7667
mp 1427 2012 3687
spec 1224 17 7591
mp 446 7670 2012
mp 1120 7671 2012
mp 453 7672 2012
all 7538
= 695 1361
imp 7675 89
all 7676
imp 7677 89
= 592 369
imp 7679 89
all 7680
imp 7681 89
imp 398 89
imp 409 7683
imp 1120 7684
all 7685
imp 3725 89
imp 7686 7687
imp 7682 7688
imp 1120 7689
imp 2205 7690
spec 1422 17 2012
spec 7691 5 7692
mp 1861 7693 2012
mp 1221 7694 2012
mp 7678 7695 2012
mp 7674 7696 2012
mp 1867 7673 7697
intro 7698
intro 7699
intro 7700
gen 7701
mp 1430 7669 7702
intro 7703
mp 1433 3672 7704
intro 7705
intro 7706
intro 7707
intro 7708
intro 7709
gen 7710
gen 7711
mp 1442 7668 7712
intro 7713
spec 2248 1 2249
mp 2246 7715 2251
mp 1120 7716 2012
mp 259 7326 7717
imp 219 7536
imp 1120 7719
all 7720
= 592 1243
imp 7722 89
all 7723
imp 7724 89
imp 219 7683
imp 1120 7726
all 7727
imp 7728 7687
imp 7725 7729
imp 2205 7730
spec 1409 17 2012
spec 7731 1 7732
mp 1861 7733 2012
subst 7682 5 208 2012 2012
mp 1374 7734 7735
imp 786 7683
imp 1120 7737
spec 7738 1 2012
mp 1120 7739 2012
subst 1501 17 6 2012 2479
spec 190 1 2012
spec 189 5 7742
mp 219 7743 2012
subst 201 6 17 7741 7744
mp 453 7740 7745
intro 7746
intro 7747
gen 7748
mp 7721 7736 7749
mp 1867 2012 7750
intro 7751
gen 7752
mp 211 7718 7753
intro 7754
dne 7755
intro 7756
intro 7757
intro 7758
intro 7759
gen 7760
gen 7761
mp 1423 7714 7762
intro 7763
= 1249 142
imp 7765 89
all 7766
imp 7767 89
imp 7725 89
imp 7768 7769
imp 7770 89
imp 7771 123
all 7772
imp 7773 1170
imp 1120 7774
all 7775
imp 7776 89
imp 1221 7777
imp 7778 89
imp 1405 7779
imp 7779 1405
imp 7781 89
imp 7780 7782
spec 1394 5 2012
mp 7781 2012 2012
intro 7785
intro 7786
mp 7783 7784 7787
intro 7788
dne 7789
imp 294 7536
imp 1120 7791
spec 7792 1 2012
mp 1120 7793 2012
imp 3510 89
imp 7795 294
spec 1162 5 2012
spec 7796 1 7797
imp 7771 89
all 7799
spec 1289 17 2012
= 592 142
imp 7802 89
all 7803
imp 7804 89
spec 196 127 2012
* 313 313
+ 7807 1
= 7808 142
imp 7809 89
all 7810
imp 7811 89
= 592 7807
imp 7813 89
all 7814
imp 7815 89
* 591 591
= 2085 7817
imp 7818 89
all 7819
imp 7820 89
+ 7817 1
= 7822 5
imp 7823 89
all 7824
imp 7825 89
imp 7826 2093
imp 7821 7827
= 2875 17
imp 7829 89
all 7830
imp 7831 89
= 2875 5
imp 7833 89
all 7834
imp 7835 89
imp 123 7836
imp 7832 7837
all 7838
* 183 183
spec 140 313 2012
spec 7839 7840 7841
spec 7828 127 7842
mp 7816 7843 2012
= 7808 369
imp 7845 89
all 7846
imp 7847 89
= 7822 1361
imp 7849 89
all 7850
imp 7851 89
= 1362 5
imp 7853 89
all 7854
imp 7855 89
imp 7856 7826
imp 7852 7857
* 593 593
+ 7859 1
= 7860 17
imp 7861 89
all 7862
imp 7863 89
= 7860 5
imp 7865 89
all 7866
imp 7867 89
imp 123 7868
imp 7864 7869
all 7870
* 1 1
spec 140 7840 2012
spec 7871 7872 7873
spec 7858 127 7874
= 592 17
imp 7876 89
all 7877
imp 7878 89
= 7822 69
imp 7880 89
all 7881
imp 7882 89
imp 2082 7883
imp 7879 7884
= 2085 127
imp 7886 89
all 7887
imp 7888 89
* 593 17
+ 7890 1
= 7891 163
imp 7892 89
all 7893
imp 7894 89
imp 123 7895
imp 7889 7896
all 7897
= 2875 127
imp 7899 89
all 7900
imp 7901 89
* 2874 17
+ 7903 1
= 7904 163
imp 7905 89
all 7906
imp 7907 89
imp 123 7908
imp 7902 7909
all 7910
all 7911
spec 172 183 2012
spec 7912 1 7913
spec 7898 183 7914
spec 7885 1 7915
imp 136 2082
imp 1294 7917
spec 2096 5 2097
spec 7918 1 7919
mp 3506 7920 2012
= 1249 394
imp 7922 89
all 7923
imp 7924 89
= 2085 1243
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7925 7930
imp 7931 89
imp 7932 136
spec 7933 1 2012
mp 7771 7934 2012
mp 123 7921 7935
mp 3510 7916 7936
mp 3510 7937 7936
mp 7848 7875 7938
mp 7768 2012 2012
intro 7940
intro 7941
mp 7770 2012 7942
intro 7943
dne 7944
mp 7768 7939 7945
mp 7812 7844 7946
mp 7805 7806 7947
mp 89 2012 7948
intro 7949
gen 7950
mp 7800 7801 7951
intro 7952
dne 7953
intro 7954
mp 1160 7798 7955
mp 219 7794 7956
mp 446 7957 2012
intro 7958
intro 7959
intro 7960
gen 7961
mp 7776 3672 7962
intro 7963
mp 7779 7790 7964
intro 7965
intro 7966
intro 7967
gen 7968
gen 7969
mp 1410 7764 7970
intro 7971
imp 1377 89
all 7973
spec 1289 5 2012
imp 3510 1212
imp 1861 7976
imp 1154 7977
spec 1225 5 2012
spec 7978 17 7979
mp 3854 7980 2012
mp 1221 7981 2012
= 695 183
imp 7983 89
all 7984
imp 7985 89
imp 201 3510
imp 7986 7987
imp 123 2082
imp 7879 7989
all 7990
spec 140 6 2012
spec 7991 208 7992
spec 7988 17 7993
= 695 6
imp 7995 89
all 7996
imp 7997 89
imp 136 7998
spec 190 5 2012
spec 7999 1 8000
imp 7771 136
spec 8002 1 2012
mp 1377 8003 2012
mp 123 8001 8004
mp 188 7994 8005
imp 7771 786
spec 1319 17 2012
mp 1861 2012 2012
intro 8009
intro 8010
mp 1866 2012 8011
intro 8012
dne 8013
mp 1861 8008 8014
spec 8007 1 8015
mp 1377 8016 2012
mp 453 8006 8017
mp 5032 7982 8018
mp 1867 8019 2012
mp 89 2012 8020
intro 8021
gen 8022
mp 7974 7975 8023
intro 8024
dne 8025
intro 8026
intro 8027
intro 8028
gen 8029
mp 1386 7590 8030
intro 8031
intro 8032
mp 1390 2012 8033
imp 7932 123
all 8035
imp 8036 7536
imp 1120 8037
spec 8038 1 2012
imp 3668 1120
imp 259 8040
spec 225 51 2012
spec 8041 1 8042
spec 1343 1 2012
spec 1342 17 8044
= 64 17
spec 444 5 2012
subst 3247 59 17 2012 3758
mp 8046 8047 8048
intro 8049
mp 446 8045 8050
mp 523 2476 2253
mp 2471 8052 2480
intro 8053
mp 1760 8051 8054
mp 206 8055 5399
intro 8056
mp 2473 5398 8057
mp 259 8043 8058
imp 3510 769
spec 204 5 2012
spec 8060 17 8061
mp 5032 8062 2012
spec 53 5 2012
subst 1424 51 1 7457 8064
subst 3753 59 5 8065 2264
subst 768 59 17 2012 8066
mp 1714 8063 8067
intro 8068
refl 51
law 8070
subst 1203 51 1 2012 8071
mp 1203 8069 8072
intro 8073
mp 3668 8059 8074
mp 1120 8039 8075
= 1362 142
imp 8077 89
all 8078
imp 8079 89
* 127 127
+ 8081 1
= 8082 394
imp 8083 89
all 8084
imp 8085 89
imp 8086 7933
= 1362 542
imp 8088 89
all 8089
imp 8090 89
= 1249 542
imp 8092 89
all 8093
imp 8094 89
= 2875 1243
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8095 8100
imp 8101 89
imp 8102 123
imp 8091 8103
all 8104
spec 1381 127 2012
spec 8105 5 8106
spec 8087 1 8107
= 1362 378
imp 8109 89
all 8110
imp 8111 89
= 8082 751
imp 8113 89
all 8114
imp 8115 89
= 2327 5
imp 8117 89
all 8118
imp 8119 89
= 8082 5
imp 8121 89
all 8122
imp 8123 89
imp 8120 8124
imp 8116 8125
* 142 142
+ 8127 1
= 8128 17
imp 8129 89
all 8130
imp 8131 89
= 8128 5
imp 8133 89
all 8134
imp 8135 89
imp 123 8136
imp 8132 8137
all 8138
spec 140 369 2012
spec 8139 69 8140
spec 8126 127 8141
= 128 142
imp 8143 89
all 8144
imp 8145 89
= 8082 761
imp 8147 89
all 8148
imp 8149 89
imp 136 8150
imp 8146 8151
= 143 394
imp 8153 89
all 8154
imp 8155 89
= 162 1586
imp 8157 89
all 8158
imp 8159 89
imp 123 8160
imp 8156 8161
all 8162
= 3059 127
imp 8164 89
all 8165
imp 8166 89
= 2365 163
imp 8168 89
all 8169
imp 8170 89
imp 123 8171
imp 8167 8172
all 8173
all 8174
spec 172 5 2012
spec 8175 17 8176
spec 8163 5 8177
spec 8152 5 8178
imp 132 89
imp 2058 393
spec 221 17 2012
spec 8181 5 8182
mp 8180 8183 2012
mp 405 8179 8184
mp 4543 8185 4565
mp 8112 8142 8186
= 69 127
imp 5138 8120
spec 125 69 2012
spec 8189 127 8190
mp 8188 8191 2012
mp 2324 8187 8192
mp 8080 8108 8193
mp 7771 8194 2012
intro 8195
gen 8196
mp 7773 8076 8197
mp 446 8198 8050
mp 89 2012 8199
intro 8200
all 8002
spec 8038 5 2012
mp 1221 8203 2012
= 8082 142
imp 8205 89
all 8206
imp 8207 89
= 8128 394
imp 8209 89
all 8210
imp 8211 89
imp 7932 665
imp 8212 8213
spec 8105 17 8106
spec 8214 1 8215
= 8082 378
imp 8217 89
all 8218
imp 8219 89
= 8128 751
imp 8221 89
all 8222
imp 8223 89
imp 8120 8136
imp 8224 8225
* 394 394
+ 8227 1
= 8228 17
imp 8229 89
all 8230
imp 8231 89
= 8228 5
imp 8233 89
all 8234
imp 8235 89
imp 123 8236
imp 8232 8237
all 8238
spec 140 1361 2012
spec 8239 69 8240
spec 8226 127 8241
= 143 142
imp 8243 89
all 8244
imp 8245 89
= 8128 761
imp 8247 89
all 8248
imp 8249 89
imp 665 8250
imp 8246 8251
= 2365 1586
imp 8253 89
all 8254
imp 8255 89
imp 123 8256
imp 7025 8257
all 8258
= 3070 127
imp 8260 89
all 8261
imp 8262 89
= 6967 163
imp 8264 89
all 8265
imp 8266 89
imp 123 8267
imp 8263 8268
all 8269
all 8270
spec 172 17 2012
spec 8271 17 8272
spec 8259 17 8273
spec 8252 5 8274
mp 2613 8275 2615
mp 132 8276 2012
mp 8220 8242 8277
mp 2324 8278 8192
mp 8208 8216 8279
mp 7771 8280 2012
intro 8281
gen 8282
mp 8202 8204 8283
mp 3854 8284 2012
mp 89 2012 8285
intro 8286
mp 215 8201 8287
intro 8288
dne 8289
mp 89 2012 8290
intro 8291
gen 8292
mp 297 2012 8293
intro 8294
dne 8295
intro 8296
mp 409 8297 7618
intro 8298
mp 1120 8299 7623
intro 8300
mp 1351 8301 7631
intro 8302
mp 298 8303 7636
intro 8304
mp 1354 8305 2012
mp 89 2012 8306
intro 8307
gen 8308
mp 1356 7607 8309
intro 8310
dne 8311
intro 8312
dne 8313
intro 8314
mp 1386 2012 2012
intro 8316
intro 8317
mp 1388 2012 8318
intro 8319
dne 8320
mp 1386 8315 8321
intro 8322
mp 1388 2012 7452
intro 8324
dne 8325
mp 1120 8323 8326
intro 8327
mp 1389 8328 2012
intro 8329
mp 1391 8034 8330
intro 8331
gen 8332
mp 1395 7972 8333
intro 8334
spec 1162 1 2012
spec 1161 5 8336
+ 1243 1
= 8338 127
imp 8339 89
all 8340
imp 8341 89
= 592 7840
imp 8343 89
all 8344
imp 8345 89
+ 7840 1
= 8347 5
imp 8348 89
all 8349
imp 8350 89
imp 8351 2082
imp 8346 8352
* 208 208
spec 2096 8354 2097
spec 8353 17 8355
mp 1374 2012 2012
intro 8357
intro 8358
mp 1376 2012 8359
intro 8360
dne 8361
mp 1374 8356 8362
= 8338 1361
imp 8364 89
all 8365
imp 8366 89
= 8347 8081
imp 8368 89
all 8369
imp 8370 89
imp 8124 8351
imp 8371 8372
= 7808 17
imp 8374 89
all 8375
imp 8376 89
= 7808 5
imp 8378 89
all 8379
imp 8380 89
imp 123 8381
imp 8377 8382
all 8383
spec 140 8354 2012
spec 8384 369 8385
spec 8373 17 8386
= 8347 163
imp 8388 89
all 8389
imp 8390 89
imp 201 8391
imp 5032 8392
= 695 142
imp 8394 89
all 8395
imp 8396 89
* 313 17
+ 8398 1
= 8399 761
imp 8400 89
all 8401
imp 8402 89
imp 123 8403
imp 8397 8404
all 8405
* 591 17
+ 8407 1
= 8408 163
imp 8409 89
all 8410
imp 8411 89
imp 123 8412
imp 1294 8413
all 8414
all 8415
spec 172 208 2012
spec 8416 5 8417
spec 8406 208 8418
spec 8393 5 8419
mp 409 8420 2012
mp 409 8421 2012
mp 8367 8387 8422
mp 1366 8423 2012
mp 8342 8363 8424
mp 2065 2066 8425
intro 8426
mp 1349 8337 8427
intro 8428
intro 8429
gen 8430
gen 8431
gen 8432
mp 1382 8335 8433
intro 8434
spec 1332 1 2012
mp 1120 8436 2012
mp 1212 8437 2012
imp 453 89
imp 1120 8439
imp 8440 89
imp 8441 89
imp 446 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
spec 8445 1 2012
spec 1342 5 8044
mp 298 8449 2012
= 0 5
spec 2474 5 2475
spec 2248 5 2249
mp 2246 8453 2251
mp 1221 8454 2012
mp 255 8452 8455
mp 8451 8456 4291
intro 8457
mp 1340 8450 8458
mp 206 8459 5399
intro 8460
mp 2473 5398 8461
mp 259 8043 8462
mp 1203 2012 8072
intro 8464
mp 3668 8463 8465
mp 1120 2012 8466
spec 225 1 2012
spec 224 5 8468
mp 1340 7489 8458
mp 219 8469 8470
mp 1321 8471 2012
mp 409 8467 8472
intro 8473
mp 1351 7175 8474
intro 8475
mp 1354 8448 8476
intro 8477
intro 8478
mp 1321 2012 2012
intro 8480
intro 8481
mp 1323 2012 8482
intro 8483
dne 8484
mp 1321 8479 8485
intro 8486
mp 1204 2012 2012
intro 8488
intro 8489
mp 1323 2012 8490
intro 8491
dne 8492
mp 1204 8487 8493
intro 8494
mp 1324 2012 2012
intro 8496
intro 8497
mp 1326 2012 8498
intro 8499
dne 8500
mp 1324 8495 8501
intro 8502
mp 1326 2012 7177
intro 8504
dne 8505
mp 298 8503 8506
intro 8507
mp 1327 8508 2012
mp 8447 2012 8509
intro 8510
gen 8511
mp 1329 8438 8512
intro 8513
dne 8514
intro 8515
intro 8516
gen 8517
mp 1360 8435 8518
intro 8519
all 829
imp 8521 89
= 128 163
imp 8523 89
all 8524
imp 8525 89
= 143 161
imp 8527 89
all 8528
imp 8529 89
= 162 5
imp 8531 89
all 8532
imp 8533 89
imp 8534 665
imp 8530 8535
imp 123 3067
imp 6849 8537
all 8538
spec 140 17 2012
spec 8539 70 8540
spec 8536 5 8541
= 143 761
imp 8543 89
all 8544
imp 8545 89
imp 259 8546
spec 289 17 2012
spec 8547 1 8548
mp 259 8549 5402
mp 8526 8542 8550
imp 5839 8534
spec 125 70 2012
spec 8552 5 8553
mp 839 8554 2012
mp 8522 8551 8555
intro 8556
= 163 268
subst 8558 1 0 2012 3963
subst 5839 5006 0 5021 8559
subst 768 70 0 8560 5852
mp 781 2012 8561
intro 8562
mp 207 8557 8563
mp 132 2012 8564
intro 8565
gen 8566
mp 943 2012 8567
intro 8568
dne 8569
intro 8570
intro 8571
gen 8572
gen 8573
mp 1348 8520 8574
intro 8575
mp 206 2012 7516
intro 8577
intro 8578
intro 8579
gen 8580
gen 8581
mp 1344 8576 8582
intro 8583
spec 49 1 2012
= 1 5139
refl 48
law 8587
subst 8586 48 5 2012 8588
subst 768 48 0 8585 8589
mp 781 2012 8590
intro 8591
gen 8592
mp 1336 2012 8593
intro 8594
dne 8595
intro 8596
gen 8597
mp 1339 8584 8598
intro 8599
imp 1399 89
imp 8601 89
imp 1204 8602
imp 8603 89
imp 8604 89
imp 446 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
spec 8608 1 2012
mp 1321 8488 2012
intro 8612
mp 1324 7175 8613
intro 8614
mp 1327 8611 8615
intro 8616
mp 8610 2012 8617
intro 8618
dne 8619
intro 8620
intro 8621
gen 8622
mp 1208 7450 8623
intro 8624
mp 1211 2012 8625
intro 8626
dne 8627
intro 8628
intro 8629
gen 8630
mp 1333 8600 8631
intro 8632
imp 1377 453
imp 1861 8634
spec 1316 5 2012
spec 8635 1 8636
mp 1221 8637 2012
mp 1268 8638 2012
intro 8639
gen 8640
intro 8641
gen 8642
mp 1320 8633 8643
intro 8644
imp 302 453
spec 589 5 2012
spec 8646 1 8647
= 184 17
imp 8649 89
all 8650
imp 8651 89
spec 196 5 2012
= 1362 17
imp 8654 89
all 8655
imp 8656 89
= 184 1361
imp 8658 89
all 8659
imp 8660 89
= 695 8081
imp 8662 89
all 8663
imp 8664 89
imp 8124 3510
imp 8665 8666
spec 7991 369 7992
spec 8667 5 8668
spec 1312 5 2012
mp 1221 8670 2012
mp 8661 8669 8671
= 1362 369
imp 8673 89
all 8674
imp 8675 89
= 8082 1361
imp 8677 89
all 8678
imp 8679 89
imp 7856 8124
imp 8680 8681
spec 8139 7872 8140
spec 8682 5 8683
= 8082 69
imp 8685 89
all 8686
imp 8687 89
imp 136 8688
imp 132 8689
spec 8175 1 8176
spec 170 5 8691
spec 8690 1 8692
mp 123 8693 2012
mp 123 8694 2012
mp 8676 8684 8695
mp 1261 2012 2012
intro 8697
intro 8698
mp 1267 2012 8699
intro 8700
dne 8701
mp 1261 8696 8702
mp 8657 8672 8703
mp 8652 8653 8704
intro 8705
mp 215 8648 8706
intro 8707
intro 8708
gen 8709
gen 8710
mp 1317 8645 8711
intro 8712
* 51 5
s 8714
+ 8715 1
= 8716 369
imp 8717 89
all 8718
imp 8719 89
= 7 8715
imp 8721 89
all 8722
imp 8723 89
= 184 2123
imp 8725 89
all 8726
imp 8727 89
= 2206 5
imp 8729 89
all 8730
imp 8731 89
imp 8732 201
imp 8728 8733
s 55
spec 3513 8735 3514
spec 8734 7872 8736
= 208 8735
= 6 1
imp 8739 201
spec 125 208 2012
spec 8740 8735 8741
= 1 8715
= 8715 1
+ 1 51
spec 15 1 2012
spec 14 51 8746
+ 5 51
= 1 8748
= 8748 1
+ 1 0
s 8751
s 5854
= 8753 208
add0 1
law 8755
refl 8752
law 8757
subst 8754 8751 1 8756 8758
addS 1 0
law 8760
subst 8750 8752 208 8759 8761
refl 8745
law 8763
subst 8749 8745 208 8762 8764
= 8715 208
spec 56 1 2012
refl 8735
law 8768
subst 8766 55 1 8767 8769
subst 8744 208 8745 8765 8770
subst 8744 8745 246 8747 8771
subst 8743 8735 246 8772 8769
subst 8739 8745 246 8747 8765
subst 8739 246 8735 8773 8774
mp 8738 8742 8775
mp 8724 8737 8776
= 2206 1361
imp 8778 89
all 8779
imp 8780 89
imp 7856 8732
imp 8781 8782
= 2102 17
imp 8784 89
all 8785
imp 8786 89
= 2102 5
imp 8788 89
all 8789
imp 8790 89
imp 123 8791
imp 8787 8792
all 8793
spec 140 8735 2012
spec 8794 7872 8795
spec 8783 7872 8796
= 2206 69
imp 8798 89
all 8799
imp 8800 89
imp 123 8801
imp 255 8802
imp 1221 8803
spec 2223 1 2224
spec 2222 1 8805
spec 8804 1 8806
mp 1120 8807 2012
mp 259 8808 7717
spec 107 1 2012
mp 107 8809 8810
mp 8720 8797 8811
= 7872 7872
= 369 1
imp 8814 7856
spec 125 7872 2012
spec 8815 7872 8816
refl 7872
law 8818
mp 8813 8817 8819
mp 1253 8812 8820
mp 8720 8777 8821
intro 8822
gen 8823
mp 1313 8713 8824
intro 8825
= 1296 8407
imp 8827 89
all 8828
imp 8829 89
s 4327
+ 8831 1
* 593 127
= 8832 8833
imp 8834 89
all 8835
imp 8836 89
+ 8833 1
= 8838 5
imp 8839 89
all 8840
imp 8841 89
= 8832 5
imp 8843 89
all 8844
imp 8845 89
imp 8842 8846
imp 8837 8847
* 542 142
s 8849
+ 8850 1
= 8851 17
imp 8852 89
all 8853
imp 8854 89
= 8851 5
imp 8856 89
all 8857
imp 8858 89
imp 123 8859
imp 8855 8860
all 8861
s 163
spec 140 8863 2012
spec 8862 7352 8864
spec 8848 70 8865
+ 161 51
+ 8867 1
= 8868 8407
imp 8869 89
all 8870
imp 8871 89
= 1296 8867
imp 8873 89
all 8874
imp 8875 89
+ 4327 51
= 8832 8877
imp 8878 89
all 8879
imp 8880 89
+ 8877 1
= 8882 5
imp 8883 89
all 8884
imp 8885 89
imp 8886 8846
imp 8881 8887
+ 163 51
spec 8862 8889 8864
spec 8888 7352 8890
= 8863 8889
= 1295 1
imp 8893 8846
spec 125 8863 2012
spec 8894 8889 8895
+ 51 2499
= 1 8867
= 8867 1
+ 2499 51
+ 945 1
+ 1 945
= 8901 8902
spec 15 2499 2012
spec 8903 51 8904
= 8867 8745
refl 8889
law 8907
subst 8906 163 2499 2504 8908
subst 8899 8900 8897 8905 8909
subst 8898 8889 8897 8910 8908
+ 945 51
= 1 8912
= 8912 1
+ 2499 0
s 8915
+ 945 0
s 8917
= 8918 208
add0 2499
law 8920
refl 8916
law 8922
subst 8919 8915 2499 8921 8923
addS 2499 0
law 8925
subst 8914 8916 3370 8924 8926
refl 8900
law 8928
subst 8913 8900 3370 8927 8929
= 1295 208
refl 8863
law 8932
subst 8931 163 2499 2504 8933
subst 8893 3370 8900 8930 8934
subst 8893 8900 8897 8905 8935
subst 8893 8897 8889 8911 8936
mp 8892 8896 8937
mp 8876 8891 8938
+ 161 17
+ 8940 1
= 8941 8407
imp 8942 89
all 8943
imp 8944 89
= 8868 8940
imp 8946 89
all 8947
imp 8948 89
+ 4327 127
= 8882 8950
imp 8951 89
all 8952
imp 8953 89
+ 8950 1
= 8955 5
imp 8956 89
all 8957
imp 8958 89
imp 8959 8886
imp 8954 8960
+ 8849 51
+ 8962 1
= 8963 17
imp 8964 89
all 8965
imp 8966 89
= 8963 5
imp 8968 89
all 8969
imp 8970 89
imp 123 8971
imp 8967 8972
all 8973
+ 163 5
spec 140 8889 2012
spec 8974 8975 8976
spec 8961 7352 8977
= 162 161
imp 8979 89
all 8980
imp 8981 89
+ 4327 1
= 8983 4327
imp 8984 89
all 8985
imp 8986 89
+ 4327 5
= 8882 8988
imp 8989 89
all 8990
imp 8991 89
imp 259 8992
imp 8987 8993
+ 8849 1
= 8995 8849
imp 8996 89
all 8997
imp 8998 89
+ 8849 17
+ 9000 1
+ 8849 5
= 9001 9002
imp 9003 89
all 9004
imp 9005 89
imp 123 9006
imp 8999 9007
all 9008
* 549 394
+ 9010 1
= 9011 127
imp 9012 89
all 9013
imp 9014 89
+ 9010 17
+ 9016 1
= 9017 150
imp 9018 89
all 9019
imp 9020 89
imp 123 9021
imp 9015 9022
all 9023
all 9024
spec 159 163 2012
spec 9025 163 9026
spec 9009 51 9027
spec 8994 5 9028
spec 107 163 2012
mp 8982 9029 9030
mp 255 9031 2012
mp 8949 8978 9032
= 8975 7352
= 8940 1
imp 9035 8959
spec 125 8975 2012
spec 9036 7352 9037
+ 5 2499
= 1 8407
= 8407 1
+ 51 127
* 9042 5
+ 51 142
* 9044 17
= 9045 1
+ 8714 163
+ 2122 161
= 9048 1
+ 5 163
+ 17 161
= 9051 25
refl 9050
law 9053
subst 9052 163 2499 2504 9054
+ 1 161
= 9048 9056
spec 56 5 2012
refl 9047
law 9059
subst 9057 8714 5 9058 9060
subst 9049 9050 9039 9055 9061
* 9044 1
+ 55 1620
= 9063 9064
+ 51 5
* 9066 1
+ 55 59
= 9067 9068
all 9069
spec 80 51 2012
spec 9070 127 9071
spec 9065 5 9072
subst 9046 9047 9039 9062 9073
= 8407 3754
= 591 1
spec 5939 51 5940
+ 142 51
= 1 9078
= 9078 1
+ 142 0
s 9081
= 9082 208
refl 2145
law 9084
subst 9083 2144 127 5018 9085
addS 127 0
law 9087
subst 9080 2145 313 9086 9088
refl 2139
law 9090
subst 9079 2139 313 9089 9091
subst 9076 2139 9042 9077 9092
refl 7352
law 9094
subst 9075 313 9042 9093 9095
subst 9041 9043 9039 9074 9096
subst 9040 7352 9039 9097 9095
+ 2499 5
spec 8903 5 8904
= 8940 42
refl 8975
law 9102
subst 9101 163 2499 2504 9103
subst 9035 9099 9039 9100 9104
subst 9035 9039 7352 9098 9105
mp 9034 9038 9106
mp 8945 9033 9107
mp 8872 8939 9108
mp 8830 8866 9109
= 2085 142
imp 9111 89
all 9112
imp 9113 89
= 8838 761
imp 9115 89
all 9116
imp 9117 89
imp 136 9118
imp 9114 9119
= 2875 394
imp 9121 89
all 9122
imp 9123 89
= 7904 1586
imp 9125 89
all 9126
imp 9127 89
imp 123 9128
imp 9124 9129
all 9130
= 2951 127
imp 9132 89
all 9133
imp 9134 89
* 2950 17
+ 9136 1
= 9137 163
imp 9138 89
all 9139
imp 9140 89
imp 123 9141
imp 9135 9142
all 9143
all 9144
spec 172 313 2012
spec 9145 17 9146
spec 9131 5 9147
spec 9120 1 9148
mp 1294 9149 2012
mp 123 9150 2012
mp 8412 9110 9151
intro 9152
intro 9153
intro 9154
gen 9155
gen 9156
gen 9157
gen 9158
mp 1307 8826 9159
intro 9160
= 1249 183
imp 9162 89
all 9163
imp 9164 89
+ 2621 1
= 9166 1243
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 9165 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 1289 9176
all 9177
= 1249 0
imp 9179 89
all 9180
imp 9181 89
= 246 1243
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9182 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
ind 1289
spec 9190 0 2012
mp 1240 9194 2012
intro 9195
mp 9192 9193 9196
= 1249 591
imp 9198 89
all 9199
imp 9200 89
+ 3193 1
= 9202 1243
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 9201 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 1377 9212
spec 1285 5 2012
spec 9213 1 9214
mp 1268 9215 2012
mp 1283 2012 9216
intro 9217
gen 9218
mp 1288 2012 9219
intro 9220
dne 9221
intro 9222
gen 9223
mp 9178 9197 9224
mp 1290 9161 9225
intro 9226
= 8338 183
imp 9228 89
all 9229
imp 9230 89
s 6
* 9232 9232
= 9166 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 9231 9238
imp 9239 89
spec 1281 208 2012
* 2621 2621
= 7 9242
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 8351 9247
imp 9248 89
= 8 7840
imp 9250 89
all 9251
imp 9252 89
= 1243 1
imp 9253 9254
imp 8351 9255
spec 229 8354 2012
spec 9256 6 9257
= 1273 5
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
= 8 313
imp 9264 89
all 9265
imp 9266 89
imp 9263 9267
spec 1162 6 2012
spec 9268 8354 9269
mp 9171 9270 2012
mp 9231 9258 9271
mp 1265 2012 2012
intro 9273
intro 9274
mp 1267 2012 9275
intro 9276
dne 9277
mp 1265 9272 9278
spec 1256 208 2012
subst 9249 8354 6 9279 9280
mp 9240 9241 9281
intro 9282
mp 1283 2012 9283
intro 9284
spec 1281 1 2012
= 25 183
imp 9287 89
all 9288
imp 9289 89
imp 136 7856
imp 1366 9291
= 8082 17
imp 9293 89
all 9294
imp 9295 89
imp 123 8124
imp 9296 9297
all 9298
spec 140 7872 2012
spec 9299 5 9300
spec 9292 6 9301
mp 1261 9302 8702
spec 117 5 2012
mp 9290 9303 9304
mp 9165 2012 9305
mp 9170 9306 2012
intro 9307
mp 9173 9286 9308
intro 9309
mp 1283 2012 9310
intro 9311
mp 9171 9285 9312
intro 9313
dne 9314
intro 9315
gen 9316
gen 9317
mp 1286 9227 9318
intro 9319
spec 107 7872 2012
mp 1253 2012 9321
spec 1247 1 2012
mp 1247 9322 9323
intro 9324
gen 9325
mp 1257 9320 9326
intro 9327
s 7872
+ 1 1
+ 9329 9330
= 9331 8354
spec 1245 9330 2012
+ 5 5
+ 1241 9334
= 9335 1
+ 1 7872
+ 1 9337
+ 51 9338
= 1 1243
* 246 246
* 9066 9066
= 9342 1
+ 246 9337
+ 9066 1
+ 51 8
= 9345 9346
all 9347
spec 23 51 2012
spec 9348 1 9349
spec 9347 9337 9350
* 51 246
* 1 246
+ 9352 9353
* 51 9066
* 5 9066
+ 9355 9356
= 9357 1
+ 246 9353
+ 9066 9356
= 9360 9345
= 9356 1
+ 52 7872
* 5 51
+ 9364 369
+ 1 369
= 9365 9366
spec 53 1 2012
refl 9363
law 9369
subst 9367 52 1 9368 9370
* 5 246
+ 9364 59
= 9372 9373
spec 74 1 2012
spec 73 51 9375
spec 9374 1 9376
subst 9362 9363 9337 9371 9377
refl 9359
law 9379
subst 9361 9353 9337 9378 9380
+ 1 9356
= 9357 9382
= 9355 1
+ 1233 55
+ 1233 8714
= 9386 1
+ 51 55
+ 51 8714
= 9389 246
refl 9388
law 9391
subst 9390 55 1 8767 9392
+ 1 8714
= 9386 9394
spec 56 51 2012
refl 9385
law 9397
subst 9395 1233 51 9396 9398
subst 9387 9388 246 9393 9399
= 9352 9385
* 51 8
+ 8714 55
= 9402 9403
all 9404
spec 74 51 2012
spec 9405 51 9406
spec 9401 1 9407
subst 9384 9385 246 9400 9408
refl 9354
law 9410
subst 9383 9352 246 9409 9411
subst 9358 9359 9344 9381 9412
spec 9070 1 9071
spec 9069 246 9414
subst 9343 9354 9344 9413 9415
subst 9343 9344 9339 9351 9416
* 246 208
* 9066 6
= 9419 9067
refl 9418
law 9421
subst 9420 208 246 8774 9422
* 1 6
= 1243 9424
refl 8354
law 9426
subst 9425 208 246 8774 9427
subst 9254 9418 9341 9423 9428
subst 9254 9341 9339 9417 9429
subst 9340 8354 9339 9430 9427
+ 51 7872
+ 9432 9330
+ 51 369
+ 9434 9334
= 9435 1
+ 7872 9330
+ 51 9437
+ 369 9334
+ 51 9439
= 9440 246
= 9439 1
+ 7872 1
+ 1 9443
+ 369 5
+ 5 9445
= 9446 8
= 1249 9366
spec 15 7872 2012
spec 9448 1 9449
refl 9444
law 9451
subst 9447 9443 9337 9450 9452
+ 369 8
+ 5 1249
= 9454 9455
+ 1361 8
+ 5 1362
= 9457 9458
all 9459
spec 34 7872 2012
spec 9460 1 9461
spec 9456 1 9462
subst 9442 9444 9338 9453 9463
refl 9438
law 9465
subst 9441 9437 9338 9464 9466
+ 9434 1
+ 51 1249
= 9468 9469
spec 9348 7872 9349
spec 9470 9330 9471
subst 9436 9438 9339 9467 9472
+ 1 9334
= 9335 9474
= 1241 1
+ 7872 51
spec 9448 51 9449
+ 369 51
= 1 9479
= 9479 1
+ 7872 0
s 9482
+ 369 0
s 9484
= 9485 208
add0 7872
law 9487
refl 9483
law 9489
subst 9486 9482 7872 9488 9490
addS 7872 0
law 9492
subst 9481 9483 9329 9491 9493
refl 9477
law 9495
subst 9480 9477 9329 9494 9496
subst 9476 9477 9432 9478 9497
refl 9331
law 9499
subst 9475 9329 9432 9498 9500
subst 9336 9433 9339 9473 9501
subst 9336 9339 8354 9431 9502
mp 9332 9333 9503
intro 9504
gen 9505
mp 1248 9328 9506
intro 9507
+ 1227 0
= 9509 0
spec 1230 0 2012
= 9509 1
+ 0 0
add0 0
law 9514
= 9509 8751
mul0 0
law 9517
refl 9509
law 9519
subst 9516 1227 0 9518 9520
subst 9512 9513 0 9515 9521
mp 9510 9511 9522
intro 9523
mp 1232 2012 9524
+ 51 0
= 9526 1233
spec 1235 0 2012
= 9526 1
= 1 1233
refl 1233
law 9531
subst 9530 1233 51 9396 9532
add0 51
law 9534
subst 9529 51 1233 9533 9535
mp 9527 9528 9536
intro 9537
mp 1237 9525 9538
intro 9539
mp 1240 9508 9540
intro 9541
= 17 51
imp 9543 89
imp 769 1212
imp 9544 9545
imp 1154 9546
spec 1216 5 2012
spec 9547 1 9548
mp 944 9549 2012
mp 1221 3671 2012
mp 3666 9551 3681
intro 9552
mp 1202 9550 9553
spec 8060 1 8061
mp 201 9555 2012
mp 202 9554 9556
intro 9557
intro 9558
intro 9559
gen 9560
gen 9561
mp 1226 9542 9562
intro 9563
mp 1202 3665 2012
mp 119 2012 9565
intro 9566
intro 9567
intro 9568
intro 9569
gen 9570
gen 9571
mp 1217 9564 9572
intro 9573
imp 1169 89
= 1 1175
imp 9576 89
= 1111 127
imp 9578 89
all 9579
imp 9580 89
imp 944 1115
imp 1185 9582
all 9583
spec 1158 845 2012
spec 9584 1 9585
spec 9583 17 9586
* 845 6
= 9588 1
spec 1113 6 2012
* 845 183
= 9591 1
s 1175
+ 1187 1
= 9594 5
imp 9595 89
all 9596
imp 9597 89
= 8 1187
imp 9599 89
all 9600
imp 9601 89
spec 228 9593 7441
spec 281 9593 4651
mp 1192 9604 2012
mp 9602 9603 9605
= 1175 1
imp 9607 89
+ 1165 1
= 9609 5
imp 9610 89
all 9611
imp 9612 89
* 845 127
+ 9614 51
+ 9615 1
= 9616 5
imp 9617 89
all 9618
imp 9619 89
= 1165 1
imp 9621 89
s 9615
+ 9623 1
= 9624 5
imp 9625 89
all 9626
imp 9627 89
imp 9622 9628
imp 9620 9629
spec 225 1175 2012
spec 9630 1 9631
spec 1161 1175 8336
mp 9575 9633 2012
mp 9613 9632 9634
= 1 1165
refl 1175
law 9637
subst 9636 1175 1 2012 9638
mp 9576 2012 9639
intro 9640
mp 9608 9635 9641
mp 9598 9606 9642
subst 1205 1 9593 9643 2054
+ 51 9334
+ 51 9645
= 1 1187
= 1187 1
+ 9645 51
+ 17 17
+ 51 9650
+ 9651 51
= 9652 1
+ 9334 51
+ 51 9654
+ 9650 51
+ 51 9656
= 9657 246
= 9656 1
+ 5 9066
+ 17 246
+ 51 25
= 9661 9662
+ 127 8
+ 5 128
= 9664 9665
all 9666
spec 34 5 2012
spec 9667 51 9668
spec 9663 5 9669
+ 5 8748
+ 17 2134
= 9672 25
spec 5072 51 5073
refl 9671
law 9675
subst 9673 8748 9066 9674 9676
+ 9650 1
+ 17 25
= 9678 9679
= 174 9664
all 9681
spec 23 5 2012
spec 9682 5 9683
spec 9680 51 9684
subst 9659 9671 9660 9677 9685
subst 9659 9660 9645 9670 9686
refl 9655
law 9688
subst 9658 9654 9645 9687 9689
+ 9651 1
+ 51 9678
= 9691 9692
spec 9348 9334 9349
spec 9693 51 9694
subst 9653 9655 9646 9690 9695
s 9645
= 1 9652
+ 9645 0
s 9699
+ 9651 0
s 9701
= 9702 208
add0 9645
law 9704
refl 9700
law 9706
subst 9703 9699 9645 9705 9707
addS 9645 0
law 9709
subst 9653 9700 9697 9708 9710
refl 9649
law 9712
subst 9698 9649 9697 9711 9713
= 1187 208
= 1165 8745
= 1164 1
+ 51 51
* 9718 5
* 9718 17
= 9720 1
+ 8714 8714
+ 2122 2122
= 9723 1
+ 5 8714
+ 17 2122
= 9726 25
refl 9725
law 9728
subst 9727 8714 5 9058 9729
+ 1 2122
= 9723 9731
refl 9722
law 9733
subst 9732 8714 5 9058 9734
subst 9724 9725 9334 9730 9735
* 9718 1
+ 55 55
= 9737 9738
spec 9070 51 9071
spec 9739 5 9740
subst 9721 9722 9334 9736 9741
= 1164 3754
= 1 9718
= 9718 1
s 9526
= 9746 208
refl 9746
law 9748
subst 9747 9526 51 9535 9749
addS 51 0
law 9751
subst 9745 9746 845 9750 9752
refl 9718
law 9754
subst 9744 9718 845 9753 9755
refl 1174
law 9757
subst 9743 845 9718 9756 9758
subst 9717 9719 9334 9742 9759
subst 9716 1174 9334 9760 9638
subst 9621 9654 9645 9687 9761
refl 9593
law 9763
subst 9715 1175 9645 9762 9764
subst 9648 9697 9649 9714 9765
subst 9648 9649 9646 9696 9766
subst 9647 9593 9646 9767 9764
* 9718 9066
* 9718 2131
= 9770 1
+ 9066 9066
+ 2131 2131
= 9773 1
+ 51 9660
+ 17 2131
+ 51 9776
= 9777 246
refl 9775
law 9779
subst 9778 9660 9645 9670 9780
+ 2131 1
= 9782 9662
spec 9348 5 9349
spec 9783 9066 9784
subst 9774 9775 9646 9781 9785
+ 9355 9355
* 51 2131
+ 9788 9788
= 9789 1
+ 9066 9355
+ 2131 9788
= 9792 9782
= 9788 1
+ 1233 2122
= 9795 1
+ 51 2122
= 9797 246
refl 9389
law 9799
subst 9798 8714 5 9058 9800
= 9795 9731
refl 9386
law 9803
subst 9802 1233 51 9396 9804
subst 9796 9389 9066 9801 9805
spec 9401 5 9407
subst 9794 9386 9066 9806 9807
refl 9791
law 9809
subst 9793 9355 9066 9808 9810
+ 1 9788
= 9789 9812
refl 9787
law 9814
subst 9813 9355 9066 9808 9815
subst 9790 9791 9772 9811 9816
spec 9739 9066 9740
subst 9771 9787 9772 9817 9818
subst 9771 9772 9646 9786 9819
* 9718 6
* 9718 183
= 9822 9737
= 183 1
= 1 2134
= 2134 1
= 2143 208
refl 8753
law 9828
subst 9827 5854 5 5856 9829
addS 5 0
law 9831
subst 9826 8753 6 9830 9832
refl 8748
law 9834
subst 9825 8748 6 9833 9835
subst 9824 8748 9066 9674 9836
refl 9821
law 9838
subst 9823 6 9066 9837 9839
* 1 183
= 9591 9841
refl 9588
law 9843
subst 9842 845 9718 9756 9844
subst 9592 9821 9769 9840 9845
subst 9592 9769 9646 9820 9846
subst 9592 9646 9593 9768 9847
subst 9592 9593 1 9644 9848
mp 9589 9590 9849
intro 9850
mp 1115 9587 9851
mp 446 9852 2012
mp 9581 2012 9853
intro 9854
mp 1170 2012 9855
intro 9856
subst 1205 1 1175 2012 2054
subst 7536 1175 1 9858 2012
mp 1170 2012 9859
intro 9860
mp 9577 9857 9861
intro 9862
dne 9863
mp 1170 2012 9864
intro 9865
= 7 9615
imp 9867 89
all 9868
imp 9869 89
imp 9870 7536
imp 1120 9871
spec 9872 1 2012
mp 1120 9873 2012
mp 1169 9874 2012
mp 1170 2012 9875
intro 9876
mp 9575 9866 9877
intro 9878
dne 9879
intro 9880
intro 9881
gen 9882
intro 9883
intro 9884
intro 9885
gen 9886
gen 9887
mp 1200 9574 9888
intro 9889
imp 219 89
spec 589 1 2012
spec 588 5 9892
mp 9891 9893 2012
mp 201 2012 9894
intro 9895
dne 9896
intro 9897
gen 9898
gen 9899
mp 1163 9890 9900
intro 9901
= 4473 17
spec 6806 59 2012
* 394 69
= 9905 1
* 2364 5
= 9907 1
= 9907 64
refl 4226
law 9910
subst 9909 761 127 2012 9911
subst 9908 268 17 2012 9912
= 1 9907
* 394 70
= 4179 9915
* 4187 1
* 542 59
= 9917 9918
all 9919
spec 86 142 2012
spec 9920 5 9921
spec 9916 1 9922
subst 9914 4226 4473 9923 9911
subst 9906 4226 17 9913 9924
mp 9903 9904 9925
intro 9926
mp 6808 2012 9927
intro 9928
gen 9929
mp 271 2012 9930
intro 9931
dne 9932
mp 3762 2012 9933
intro 9934
gen 9935
mp 271 2012 9936
intro 9937
dne 9938
intro 9939
intro 9940
gen 9941
gen 9942
gen 9943
mp 1159 9902 9944
intro 9945
spec 107 845 2012
mp 1135 2012 9947
mp 1115 2012 2012
spec 196 1 2012
= 184 845
imp 9951 89
all 9952
imp 9953 89
imp 1120 201
imp 9954 9955
spec 3513 845 3514
spec 9956 1 9957
mp 1139 9958 2012
mp 1120 9959 2012
mp 195 9950 9960
intro 9961
dne 9962
intro 9963
intro 9964
gen 9965
mp 1142 9949 9966
intro 9967
mp 1145 9948 9968
intro 9969
intro 9970
gen 9971
mp 1150 9946 9972
intro 9973
= 8 845
imp 9975 89
all 9976
imp 9977 89
spec 228 845 7441
spec 281 845 4651
mp 1125 9980 2012
mp 9978 9979 9981
mp 1120 9982 2012
subst 1205 1 845 9983 2054
subst 1170 845 1 9984 2012
intro 9985
intro 9986
gen 9987
intro 9988
gen 9989
mp 1131 9974 9990
intro 9991
imp 729 446
imp 1097 9993
all 9994
all 9995
imp 729 9996
all 9997
imp 294 9998
all 9999
imp 558 446
imp 541 10001
all 10002
all 10003
imp 1068 10004
spec 9999 5 2012
mp 4543 10006 4565
spec 10005 1 10007
mp 1041 10008 2012
intro 10009
* 2621 549
s 10011
= 7 10012
imp 10013 89
all 10014
imp 10015 89
* 1 10012
+ 10017 5
= 720 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10016 10023
imp 10024 89
= 184 591
imp 10026 89
all 10027
imp 10028 89
imp 10029 9993
all 10030
all 10031
imp 10025 10032
all 10033
imp 453 10034
imp 9999 10035
all 10036
= 2 17
imp 10038 89
all 10039
imp 10040 89
= 7 848
imp 10042 89
all 10043
imp 10044 89
+ 853 5
= 549 10046
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 10045 10051
imp 10052 89
= 184 0
imp 10054 89
all 10055
imp 10056 89
imp 10057 10001
all 10058
all 10059
imp 10053 10060
all 10061
imp 10041 10062
ind 9999
= 695 0
imp 10065 89
all 10066
imp 10067 89
imp 112 3510
imp 10068 10069
spec 7991 0 7992
spec 10070 5 10071
mp 10057 10072 2012
spec 112 5 2012
mp 10041 10073 10074
mp 8652 8653 10075
intro 10076
dne 10077
intro 10078
intro 10079
gen 10080
gen 10081
intro 10082
gen 10083
intro 10084
mp 10063 10064 10085
* 593 903
s 10087
= 7 10088
imp 10089 89
all 10090
imp 10091 89
* 1 10088
+ 10093 5
= 949 10094
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 10092 10099
imp 10100 89
imp 10101 89
all 10102
* 183 949
s 10104
= 7 10105
imp 10106 89
all 10107
imp 10108 89
* 1 10105
+ 10110 5
= 956 10111
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10109 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
= 3257 348
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 337 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
all 10131
spec 365 896 2012
spec 10132 720 10133
spec 10121 127 10134
* 2874 896
s 10136
= 7 10137
imp 10138 89
all 10139
imp 10140 89
* 1 10137
+ 10142 5
= 903 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 10141 10148
imp 10149 89
imp 10150 89
all 10151
spec 2855 142 2868
= 127 394
imp 10154 89
* 3250 949
s 10156
= 2085 10157
imp 10158 89
all 10159
imp 10160 89
* 1 10157
+ 10162 394
= 956 10163
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
imp 10161 10168
imp 10169 89
= 1071 10157
imp 10171 89
all 10172
imp 10173 89
+ 10162 1069
= 956 10175
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 10174 10180
imp 10181 89
s 2950
* 10183 956
s 10184
= 3222 10185
imp 10186 89
all 10187
imp 10188 89
* 1 10185
+ 10190 929
= 3257 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 10189 10196
imp 10197 89
= 7 10185
imp 10199 89
all 10200
imp 10201 89
+ 10190 5
= 3257 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 10202 10208
imp 10209 89
imp 10210 3247
imp 10198 10211
s 3022
* 10213 3257
s 10214
= 184 10215
imp 10216 89
all 10217
imp 10218 89
* 1 10215
+ 10220 17
= 3288 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10219 10226
imp 10227 89
= 7 10215
imp 10229 89
all 10230
imp 10231 89
+ 10220 5
= 3288 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10232 10238
imp 10239 89
imp 10240 119
imp 10228 10241
all 10242
* 313 3288
s 10244
= 184 10245
imp 10246 89
all 10247
imp 10248 89
* 1 10245
+ 10250 17
= 3314 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10249 10256
imp 10257 89
= 7 10245
imp 10259 89
all 10260
imp 10261 89
+ 10250 5
= 3314 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10262 10268
imp 10269 89
imp 10270 119
imp 10258 10271
all 10272
all 10273
v n16
= 10275 492
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 490 10280
imp 10281 89
= 10275 647
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 646 10287
imp 10288 89
imp 10289 119
imp 10282 10290
all 10291
all 10292
all 10293
spec 660 949 2012
spec 10294 903 10295
spec 10274 593 10296
spec 10243 64 10297
spec 10212 142 10298
* 2874 949
s 10300
= 184 10301
imp 10302 89
all 10303
imp 10304 89
* 1 10301
+ 10306 17
= 956 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
imp 10305 10312
imp 10313 89
= 2875 720
imp 10315 89
all 10316
imp 10317 89
= 2951 896
imp 10319 89
all 10320
imp 10321 89
* 2950 956
s 10323
= 695 10324
imp 10325 89
all 10326
imp 10327 89
* 1 10324
+ 10329 127
= 3257 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 10328 10335
imp 10336 89
* 2950 903
s 10338
= 7 10339
imp 10340 89
all 10341
imp 10342 89
* 1 10339
+ 10344 5
= 949 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 10343 10350
imp 10351 89
= 3371 10185
imp 10353 89
all 10354
imp 10355 89
+ 10190 2499
= 3257 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10356 10362
imp 10363 89
imp 10352 10364
imp 10337 10365
imp 10322 10366
= 3023 903
imp 10368 89
all 10369
imp 10370 89
* 3022 3257
s 10372
= 184 10373
imp 10374 89
all 10375
imp 10376 89
* 1 10373
+ 10378 17
= 3288 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10377 10384
imp 10385 89
* 3022 949
s 10387
= 7 10388
imp 10389 89
all 10390
imp 10391 89
* 1 10388
+ 10393 5
= 956 10394
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 10392 10399
imp 10400 89
= 1071 10215
imp 10402 89
all 10403
imp 10404 89
+ 10220 1069
= 3288 10406
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 10405 10411
imp 10412 89
imp 10401 10413
imp 10386 10414
imp 10371 10415
all 10416
= 695 949
imp 10418 89
all 10419
imp 10420 89
* 313 956
s 10422
= 7 10423
imp 10424 89
all 10425
imp 10426 89
* 1 10423
+ 10428 5
= 3257 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10427 10434
imp 10435 89
* 1072 3288
s 10437
= 1071 10438
imp 10439 89
all 10440
imp 10441 89
* 1 10438
+ 10443 1069
= 3314 10444
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 10442 10449
imp 10450 89
imp 10436 10451
imp 10258 10452
imp 10421 10453
all 10454
all 10455
spec 10456 394 2012
spec 10417 5 10457
spec 10367 1 10458
mp 10318 10459 2012
mp 10314 10460 2012
mp 10150 10461 2012
mp 10182 10299 10462
mp 10170 10463 2012
* 591 896
s 10465
= 695 10466
imp 10467 89
all 10468
imp 10469 89
* 1 10466
+ 10471 127
= 903 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10470 10477
imp 10478 89
= 592 542
imp 10480 89
all 10481
imp 10482 89
= 2085 549
imp 10484 89
all 10485
imp 10486 89
imp 10101 446
imp 10487 10488
= 184 720
imp 10490 89
all 10491
imp 10492 89
imp 10118 527
imp 10493 10494
all 10495
= 7 10324
imp 10497 89
all 10498
imp 10499 89
+ 10329 5
= 3257 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 10500 10506
imp 10507 89
* 183 956
s 10509
= 7 10510
imp 10511 89
all 10512
imp 10513 89
* 1 10510
+ 10515 5
= 3257 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 10514 10521
imp 10522 89
imp 10523 446
imp 3594 10524
all 10525
all 10526
imp 10508 10527
= 3070 720
imp 10529 89
all 10530
imp 10531 89
= 3070 2874
imp 10533 89
all 10534
imp 10535 89
= 6554 2950
imp 10537 89
all 10538
imp 10539 89
= 2951 5
imp 10541 89
all 10542
imp 10543 89
= 6554 5
imp 10545 89
all 10546
imp 10547 89
imp 10544 10548
imp 10540 10549
= 6609 17
imp 10551 89
all 10552
imp 10553 89
= 6609 5
imp 10555 89
all 10556
imp 10557 89
imp 123 10558
imp 10554 10559
all 10560
spec 140 394 2012
spec 10561 593 10562
spec 10550 549 10563
spec 117 394 2012
mp 10536 10564 10565
mp 10318 10566 2012
mp 10532 2012 10567
spec 10528 5 10568
mp 10314 10569 2012
spec 10496 127 10570
spec 10489 17 10571
= 143 542
imp 10573 89
all 10574
imp 10575 89
imp 6939 89
imp 10577 2093
imp 3067 10578
spec 225 127 2012
spec 10579 394 10580
= 592 2874
imp 10582 89
all 10583
imp 10584 89
= 2085 6
imp 10586 89
all 10587
imp 10588 89
imp 10589 3067
spec 282 127 2012
spec 10590 394 10591
mp 10585 10592 2012
mp 10576 10581 10593
mp 10155 10594 2012
mp 10483 10572 10595
mp 10479 10596 2012
mp 272 3792 10597
subst 2545 59 64 3757 10598
subst 2545 64 142 10464 10599
mp 1769 2012 10600
intro 10601
= 695 10137
imp 10603 89
all 10604
imp 10605 89
+ 10142 127
= 903 10607
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 10606 10612
imp 10613 89
= 592 10339
imp 10615 89
all 10616
imp 10617 89
+ 10344 142
= 949 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10618 10624
imp 10625 89
imp 10352 5187
imp 10626 10627
= 184 10388
imp 10629 89
all 10630
imp 10631 89
+ 10393 17
= 956 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10632 10638
imp 10639 89
imp 10401 119
imp 10640 10641
all 10642
= 184 10423
imp 10644 89
all 10645
imp 10646 89
+ 10428 17
= 3257 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
imp 10436 119
imp 10655 10656
all 10657
all 10658
= 3288 492
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
imp 490 10664
imp 10665 89
= 3288 647
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 646 10671
imp 10672 89
imp 10673 119
imp 10666 10674
all 10675
all 10676
all 10677
spec 660 896 2012
spec 10678 720 10679
spec 10659 394 10680
spec 10643 17 10681
spec 10628 1 10682
= 592 3025
imp 10684 89
all 10685
imp 10686 89
+ 3030 142
= 949 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10687 10693
imp 10694 89
subst 10695 127 394 2012 2012
mp 10614 10683 10696
mp 10150 10697 2012
subst 1501 17 1 10698 2479
= 64 64
= 59 1069
imp 10701 89
spec 10702 5 2012
mp 10700 10703 3485
intro 10704
subst 944 64 142 10464 10705
subst 1777 1 17 10699 10706
mp 1769 2012 10707
intro 10708
mp 10155 10602 10709
intro 10710
dne 10711
mp 1769 2012 10712
intro 10713
gen 10714
mp 10152 10153 10715
intro 10716
dne 10717
mp 3975 2012 10718
intro 10719
gen 10720
mp 10103 10135 10721
intro 10722
dne 10723
intro 10724
intro 10725
gen 10726
gen 10727
intro 10728
gen 10729
intro 10730
intro 10731
gen 10732
mp 10037 10086 10733
mp 10000 10010 10734
intro 10735
intro 10736
intro 10737
gen 10738
gen 10739
gen 10740
gen 10741
gen 10742
gen 10743
mp 1110 9992 10744
intro 10745
imp 927 119
imp 912 10747
all 10748
all 10749
imp 393 10750
all 10751
= 695 2573
imp 10753 89
all 10754
imp 10755 89
+ 2578 127
= 720 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10756 10762
imp 10763 89
* 591 394
s 10765
= 7 10766
imp 10767 89
all 10768
imp 10769 89
* 1 10766
+ 10771 5
= 542 10772
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 10770 10777
imp 10778 89
imp 10779 768
imp 10764 10780
* 593 720
s 10782
= 184 10783
imp 10784 89
all 10785
imp 10786 89
* 1 10783
+ 10788 17
= 896 10789
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
imp 10787 10794
imp 10795 89
* 593 542
s 10797
= 7 10798
imp 10799 89
all 10800
imp 10801 89
* 1 10798
+ 10803 5
= 549 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10802 10809
imp 10810 89
imp 10811 119
imp 10796 10812
all 10813
spec 10751 17 2012
mp 2613 10815 2615
spec 10814 5 10816
spec 10781 1 10817
mp 891 10818 2012
mp 654 10819 2012
intro 10820
= 184 1888
imp 10822 89
all 10823
imp 10824 89
+ 1893 17
= 903 10826
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 10825 10831
imp 10832 89
* 1072 549
s 10834
= 7 10835
imp 10836 89
all 10837
imp 10838 89
* 1 10835
+ 10840 5
= 720 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10839 10846
imp 10847 89
imp 10848 119
imp 10833 10849
all 10850
all 10851
imp 786 10852
imp 10751 10853
all 10854
imp 10053 119
imp 2713 10856
all 10857
all 10858
imp 2651 10859
ind 10751
= 184 2653
imp 10862 89
all 10863
imp 10864 89
+ 2658 17
= 720 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10865 10871
imp 10872 89
imp 2666 119
imp 10873 10874
all 2727
imp 2835 119
imp 912 10877
all 10878
all 10879
= 949 492
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 490 10885
imp 10886 89
= 949 647
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 646 10892
imp 10893 89
imp 10894 119
imp 10887 10895
all 10896
all 10897
all 10898
spec 660 542 2012
spec 10899 394 10900
spec 10880 0 10901
spec 10876 1 10902
spec 10875 51 10903
mp 10053 10904 2012
mp 861 10905 2012
subst 1205 1 51 10906 2054
= 846 2700
imp 10908 89
all 10909
imp 10910 89
+ 2705 51
= 896 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10911 10917
imp 10918 89
= 695 2729
imp 10920 89
all 10921
imp 10922 89
+ 2734 127
= 903 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10923 10929
imp 10930 89
imp 2754 768
imp 10931 10932
* 51 903
s 10934
= 184 10935
imp 10936 89
all 10937
imp 10938 89
* 1 10935
+ 10940 17
= 949 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10939 10946
imp 10947 89
= 7 10935
imp 10949 89
all 10950
imp 10951 89
+ 10940 5
= 949 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10952 10958
imp 10959 89
imp 10960 119
imp 10948 10961
all 10962
= 184 3442
imp 10964 89
all 10965
imp 10966 89
+ 3447 17
= 956 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10967 10973
imp 10974 89
imp 3455 119
imp 10975 10976
all 10977
all 10978
= 3257 492
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
imp 490 10984
imp 10985 89
= 3257 647
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 646 10991
imp 10992 89
imp 10993 119
imp 10986 10994
all 10995
all 10996
all 10997
spec 660 720 2012
spec 10998 549 10999
spec 10979 0 11000
spec 10963 5 11001
spec 10933 51 11002
mp 2713 11003 2012
mp 10919 11004 2012
subst 768 51 1 10907 11005
intro 11006
intro 11007
gen 11008
gen 11009
intro 11010
mp 10860 10861 11011
= 7 2988
imp 11013 89
all 11014
imp 11015 89
+ 2993 5
= 949 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11016 11022
imp 11023 89
imp 11024 89
all 11025
spec 10121 17 10134
imp 3369 89
all 11028
spec 2855 127 2868
* 10183 3257
s 11031
= 947 11032
imp 11033 89
all 11034
imp 11035 89
* 1 11032
+ 11037 945
= 3288 11038
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 11036 11043
imp 11044 89
* 10183 949
s 11046
= 7 11047
imp 11048 89
all 11049
imp 11050 89
* 1 11047
+ 11052 5
= 956 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11051 11058
imp 11059 89
imp 11060 89
imp 11045 11061
imp 11062 89
imp 11063 89
imp 944 11064
imp 11065 89
imp 11066 89
imp 941 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
all 11073
= 184 3003
imp 11075 89
all 11076
imp 11077 89
+ 3008 17
= 956 11079
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 11078 11084
imp 11085 89
= 695 3392
imp 11087 89
all 11088
imp 11089 89
+ 3397 127
= 3257 11091
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 11090 11096
imp 11097 89
s 1787
+ 11099 1
* 10213 3288
s 11101
= 11100 11102
imp 11103 89
all 11104
imp 11105 89
* 1 11102
+ 11107 1787
= 3314 11108
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
imp 11106 11113
imp 11114 89
* 10213 956
s 11116
= 7 11117
imp 11118 89
all 11119
imp 11120 89
* 1 11117
+ 11122 5
= 3257 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 11121 11128
imp 11129 89
imp 11130 89
imp 11115 11131
imp 11132 89
imp 11133 89
imp 944 11134
imp 11135 89
imp 11136 89
imp 941 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 3420 11145
imp 11098 11146
imp 3390 11147
= 2951 903
imp 11149 89
all 11150
imp 11151 89
* 2950 3257
s 11153
= 184 11154
imp 11155 89
all 11156
imp 11157 89
* 1 11154
+ 11159 17
= 3288 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 11158 11165
imp 11166 89
* 2950 949
s 11168
= 7 11169
imp 11170 89
all 11171
imp 11172 89
* 1 11169
+ 11174 5
= 956 11175
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
imp 11173 11180
imp 11181 89
s 896
s 11183
* 11184 3314
s 11185
= 947 11186
imp 11187 89
all 11188
imp 11189 89
* 1 11186
+ 11191 945
= 10275 11192
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 11190 11197
imp 11198 89
* 11184 3257
s 11200
= 7 11201
imp 11202 89
all 11203
imp 11204 89
* 1 11201
+ 11206 5
= 3288 11207
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 11205 11212
imp 11213 89
imp 11214 89
imp 11199 11215
imp 11216 89
imp 11217 89
imp 944 11218
imp 11219 89
imp 11220 89
imp 941 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11182 11229
imp 11167 11230
imp 11152 11231
all 11232
* 948 10275
s 11234
= 947 11235
imp 11236 89
all 11237
imp 11238 89
v n17
* 1 11235
+ 11241 945
= 11240 11242
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 11239 11247
imp 11248 89
* 948 3288
s 11250
= 7 11251
imp 11252 89
all 11253
imp 11254 89
* 1 11251
+ 11256 5
= 3314 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 11255 11262
imp 11263 89
imp 11264 89
imp 11249 11265
imp 11266 89
imp 11267 89
imp 944 11268
imp 11269 89
imp 11270 89
imp 941 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 10436 11279
imp 10258 11280
imp 10421 11281
all 11282
all 11283
spec 11284 142 2012
spec 11233 5 11285
spec 11148 1 11286
mp 3342 11287 2012
mp 11086 11288 2012
mp 3369 11289 2012
= 142 127
= 394 142
= 945 1
= 929 1
= 2085 11047
imp 11295 89
all 11296
imp 11297 89
+ 11052 394
= 956 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11298 11304
imp 11305 89
= 184 11117
imp 11307 89
all 11308
imp 11309 89
+ 11122 17
= 3257 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 11310 11316
imp 11317 89
imp 11130 119
imp 11318 11319
= 184 11201
imp 11321 89
all 11322
imp 11323 89
+ 11206 17
= 3288 11325
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 11324 11330
imp 11331 89
imp 11214 119
imp 11332 11333
all 11334
spec 10274 2874 10296
spec 11335 1 11336
spec 11320 142 11337
mp 11060 11338 2012
mp 11306 11339 2012
= 762 17
imp 11341 89
imp 760 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 389 11347
imp 11348 89
imp 5405 11349
imp 11350 89
imp 11351 1151
imp 3762 11352
all 11353
spec 843 5 2012
spec 11354 1 11355
spec 841 17 11356
mp 944 11357 2012
mp 941 11358 2012
subst 11294 1 142 11340 11359
= 70 929
= 695 11169
imp 11362 89
all 11363
imp 11364 89
+ 11174 127
= 956 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11365 11371
imp 11372 89
= 592 11154
imp 11374 89
all 11375
imp 11376 89
+ 11159 142
= 3288 11378
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
imp 11377 11383
imp 11384 89
* 3022 3288
s 11386
= 2085 11387
imp 11388 89
all 11389
imp 11390 89
* 1 11387
+ 11392 394
= 3314 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11391 11398
imp 11399 89
* 3022 956
s 11401
= 7 11402
imp 11403 89
all 11404
imp 11405 89
* 1 11402
+ 11407 5
= 3257 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
imp 11406 11413
imp 11414 89
imp 11415 6939
imp 11400 11416
* 11183 3314
s 11418
= 184 11419
imp 11420 89
all 11421
imp 11422 89
* 1 11419
+ 11424 17
= 10275 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11423 11430
imp 11431 89
* 11183 3257
s 11433
= 7 11434
imp 11435 89
all 11436
imp 11437 89
* 1 11434
+ 11439 5
= 3288 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11438 11445
imp 11446 89
imp 11447 119
imp 11432 11448
all 11449
= 6554 903
imp 11451 89
all 11452
imp 11453 89
= 6609 3022
imp 11455 89
all 11456
imp 11457 89
= 3023 5
imp 11459 89
all 11460
imp 11461 89
imp 11462 10558
imp 11458 11463
+ 896 1
= 11465 17
imp 11466 89
all 11467
imp 11468 89
= 11465 5
imp 11470 89
all 11471
imp 11472 89
imp 123 11473
imp 11469 11474
all 11475
spec 140 542 2012
spec 11476 2874 11477
spec 11464 896 11478
spec 117 542 2012
mp 10540 11479 11480
mp 11152 11481 2012
mp 11454 2012 11482
spec 11450 127 11483
spec 11417 17 11484
mp 11385 11485 2012
mp 11373 11486 2012
refl 127
law 11488
subst 2305 127 17 11487 11489
subst 11361 17 127 11490 4295
subst 11293 1069 142 11360 11491
= 2875 11032
imp 11493 89
all 11494
imp 11495 89
+ 11037 542
= 3288 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 11496 11502
imp 11503 89
= 2951 11102
imp 11505 89
all 11506
imp 11507 89
+ 11107 549
= 3314 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11508 11514
imp 11515 89
= 7 11102
imp 11517 89
all 11518
imp 11519 89
+ 11107 5
= 3314 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11520 11526
imp 11527 89
imp 11528 3578
imp 11516 11529
= 184 11186
imp 11531 89
all 11532
imp 11533 89
+ 11191 17
= 10275 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11534 11540
imp 11541 89
= 7 11186
imp 11543 89
all 11544
imp 11545 89
+ 11191 5
= 10275 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11546 11552
imp 11553 89
imp 11554 119
imp 11542 11555
all 11556
* 313 10275
s 11558
= 184 11559
imp 11560 89
all 11561
imp 11562 89
* 1 11559
+ 11564 17
= 11240 11565
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11563 11570
imp 11571 89
= 7 11559
imp 11573 89
all 11574
imp 11575 89
+ 11564 5
= 11240 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11576 11582
imp 11583 89
imp 11584 119
imp 11572 11585
all 11586
all 11587
v n18
= 11589 492
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 490 11594
imp 11595 89
= 11589 647
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 646 11601
imp 11602 89
imp 11603 119
imp 11596 11604
all 11605
all 11606
all 11607
spec 660 3257 2012
spec 11608 956 11609
spec 11588 2874 11610
spec 11557 394 11611
spec 11530 2499 11612
mp 11504 11613 2012
mp 11045 11614 2012
subst 3578 2499 142 11492 11615
intro 11616
mp 11060 2012 2012
intro 11618
intro 11619
mp 11062 2012 11620
intro 11621
dne 11622
mp 11060 11617 11623
intro 11624
mp 11045 2012 2012
intro 11626
intro 11627
mp 11062 2012 11628
intro 11629
dne 11630
mp 11045 11625 11631
intro 11632
mp 11063 2012 2012
intro 11634
intro 11635
mp 11065 2012 11636
intro 11637
dne 11638
mp 11063 11633 11639
intro 11640
mp 944 2012 2012
intro 11642
intro 11643
mp 11065 2012 11644
intro 11645
dne 11646
mp 944 11641 11647
intro 11648
mp 11066 2012 2012
intro 11650
intro 11651
mp 11068 2012 11652
intro 11653
dne 11654
mp 11066 11649 11655
intro 11656
mp 941 2012 2012
intro 11658
intro 11659
mp 11068 2012 11660
intro 11661
dne 11662
mp 941 11657 11663
intro 11664
mp 11069 11665 2012
mp 11292 2012 11666
intro 11667
gen 11668
mp 11071 2012 11669
intro 11670
dne 11671
mp 11291 2012 11672
intro 11673
gen 11674
mp 11074 11290 11675
intro 11676
dne 11677
mp 2486 2012 11678
intro 11679
gen 11680
mp 11029 11030 11681
intro 11682
dne 11683
mp 37 2012 11684
intro 11685
gen 11686
mp 11026 11027 11687
intro 11688
dne 11689
intro 11690
intro 11691
gen 11692
gen 11693
intro 11694
intro 11695
gen 11696
mp 10855 11012 11697
mp 10752 10821 11698
intro 11699
intro 11700
intro 11701
intro 11702
intro 11703
gen 11704
gen 11705
gen 11706
gen 11707
gen 11708
gen 11709
gen 11710
mp 1013 10746 11711
intro 11712
= 161 1
= 161 1620
= 762 127
imp 11716 89
imp 760 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 389 11722
imp 11723 89
imp 5405 11724
imp 11725 89
= 162 127
imp 11727 89
imp 760 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 389 11733
imp 11734 89
imp 5045 11735
imp 11736 89
imp 2354 780
= 8983 142
imp 11739 89
imp 2363 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 2359 11745
imp 11746 89
imp 11738 11747
imp 11748 89
imp 2354 206
imp 2363 6956
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 2359 11755
imp 11756 89
imp 11750 11757
imp 11758 89
imp 11759 768
imp 11749 11760
imp 4235 781
= 6967 394
imp 11763 89
imp 5218 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 4733 11769
imp 11770 89
imp 11762 11771
imp 11772 89
imp 4235 206
= 5219 394
imp 11775 89
imp 5218 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 4733 11781
imp 11782 89
imp 11774 11783
imp 11784 89
imp 11785 119
imp 11773 11786
all 11787
= 787 542
imp 11789 89
imp 786 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 523 11795
imp 11796 89
imp 782 11797
imp 11798 89
= 800 542
imp 11800 89
imp 786 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 523 11806
imp 11807 89
imp 799 11808
imp 11809 89
imp 11810 119
imp 11799 11811
all 11812
all 11813
spec 816 17 2012
spec 11814 127 11815
spec 11788 5 11816
spec 11761 1 11817
mp 11737 11818 2012
+ 268 0
= 11820 17
imp 11821 89
imp 389 11822
imp 11823 89
imp 2363 6988
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 2359 11829
imp 11830 89
imp 2355 11831
imp 11832 89
imp 11719 11833
imp 11752 11773
all 11835
imp 2275 11799
all 11837
all 11838
spec 826 17 2012
spec 11839 127 11840
spec 11836 1 11841
spec 11834 0 11842
= 0 127
imp 11844 89
= 2 142
imp 11846 89
all 11847
imp 11848 89
spec 4669 127 4670
spec 112 127 2012
mp 11849 11850 11851
subst 206 0 127 2012 4675
mp 1713 2012 11853
intro 11854
mp 11845 11852 11855
mp 389 2012 11856
+ 761 0
= 11858 1
subst 4244 268 3839 4468 4246
+ 3839 0
add0 3839
law 11862
= 11858 8751
refl 11820
law 11865
subst 11864 268 3839 4468 11866
subst 11859 11861 3839 11863 11867
subst 11859 3839 268 11860 11868
subst 11859 268 17 2012 11869
mp 11821 11857 11870
intro 11871
mp 11824 11843 11872
mp 11726 11819 11873
subst 11715 5 1 11874 6725
subst 11714 268 17 2012 11875
mp 4320 2012 11876
intro 11877
* 0 17
= 11879 1
= 5139 1
= 5139 64
subst 2305 127 0 2012 11489
subst 11882 0 127 11883 8588
subst 11881 268 17 2012 11884
subst 8586 48 0 8585 8588
subst 11880 0 48 11886 5140
subst 11880 48 17 11885 11887
= 161 3754
subst 11889 127 0 2012 6725
subst 11714 5139 17 11888 11890
mp 4320 2012 11891
intro 11892
mp 4231 11878 11893
intro 11894
dne 11895
mp 4320 2012 11896
intro 11897
gen 11898
mp 271 2012 11899
intro 11900
dne 11901
intro 11902
intro 11903
gen 11904
gen 11905
gen 11906
mp 844 11713 11907
intro 11908
mp 782 2012 7305
spec 792 1 2012
mp 822 11911 2012
intro 11912
intro 11913
mp 795 11910 11914
intro 11915
intro 11916
gen 11917
gen 11918
gen 11919
gen 11920
mp 827 11909 11921
intro 11922
mp 523 5167 4679
mp 5053 2012 2012
intro 11925
intro 11926
mp 5055 2012 11927
intro 11928
dne 11929
mp 389 11930 11856
imp 2486 202
= 8983 542
imp 11933 89
imp 2363 11934
imp 11935 89
imp 11291 769
imp 11937 89
imp 11936 11938
imp 5199 11939
spec 5230 17 5298
spec 11940 1 11941
mp 5194 11942 2012
mp 5049 11943 2012
mp 2486 2012 2012
intro 11945
intro 11946
mp 11932 11944 11947
intro 11948
dne 11949
intro 11950
mp 5046 2012 2012
intro 11952
intro 11953
mp 5048 2012 11954
intro 11955
dne 11956
mp 5046 11951 11957
intro 11958
mp 5048 2012 3536
intro 11960
dne 11961
mp 760 11959 11962
intro 11963
mp 5049 11964 2012
mp 2486 2012 11965
intro 11966
gen 11967
mp 5051 11931 11968
intro 11969
dne 11970
intro 11971
mp 788 11972 5356
intro 11973
mp 786 11974 5364
intro 11975
mp 791 11976 2012
mp 37 2012 11977
intro 11978
gen 11979
mp 793 11924 11980
intro 11981
dne 11982
mp 119 2012 11983
intro 11984
mp 799 2012 2012
intro 11986
intro 11987
mp 810 2012 11988
intro 11989
dne 11990
mp 780 11991 2012
subst 1205 1 0 11992 2054
mp 782 2012 2012
intro 11994
intro 11995
mp 797 2012 11996
intro 11997
dne 11998
mp 780 11999 2012
subst 768 0 1 11993 12000
mp 119 2012 12001
intro 12002
mp 1760 11985 12003
intro 12004
dne 12005
intro 12006
intro 12007
gen 12008
gen 12009
gen 12010
gen 12011
mp 817 11923 12012
intro 12013
= 394 208
imp 12015 89
all 12016
spec 367 142 2012
= 246 313
imp 12019 89
all 12020
imp 12021 89
= 246 591
imp 12023 89
all 12024
imp 12025 89
imp 2082 259
imp 12026 12027
spec 2237 183 2238
spec 12028 142 12029
spec 7292 17 7293
mp 2651 12031 4672
mp 12022 12030 12032
intro 5311
intro 12034
mp 755 2012 12035
intro 12036
dne 12037
mp 750 12033 12038
mp 2359 12018 12039
= 142 17
imp 767 89
imp 12041 12042
imp 12043 89
= 592 6
imp 12045 89
all 12046
imp 12047 89
* 208 142
+ 12049 127
= 12050 542
imp 12051 89
imp 12048 12052
imp 12053 89
* 208 17
+ 12055 5
= 12056 542
imp 12057 89
imp 188 12058
imp 12059 89
= 128 394
imp 12061 89
all 12062
imp 12063 89
= 8 542
imp 12065 89
all 12066
imp 12067 89
imp 12068 3573
imp 3078 12069
spec 229 142 2012
spec 12070 17 12071
* 6 127
+ 12073 17
= 12074 549
+ 58 142
= 12076 549
imp 12077 393
imp 12075 12078
imp 7986 12079
= 592 313
imp 12081 89
all 12082
imp 12083 89
* 183 5
+ 12085 127
= 12086 720
+ 7339 394
= 12088 720
imp 12089 219
imp 12087 12090
imp 12084 12091
all 12092
= 2085 591
imp 12094 89
all 12095
imp 12096 89
+ 7352 142
= 12098 896
= 617 896
imp 12100 219
imp 12099 12101
imp 12097 12102
all 12103
all 12104
= 599 903
= 602 903
imp 12107 219
imp 12106 12108
imp 597 12109
all 12110
all 12111
all 12112
= 599 949
= 602 949
imp 12115 219
imp 12114 12116
imp 597 12117
all 12118
all 12119
all 12120
all 12121
spec 611 542 2012
spec 12122 1 12123
spec 12113 5 12124
spec 12105 127 12125
spec 12093 17 12126
spec 12080 142 12127
mp 188 12128 2012
mp 12057 12129 2012
mp 12051 12130 2012
mp 8167 12072 12131
= 2085 183
imp 12133 89
all 12134
imp 12135 89
+ 1912 142
= 12137 549
+ 58 17
= 12139 549
imp 12140 12068
imp 12138 12141
imp 12136 12142
= 2875 313
imp 12144 89
all 12145
imp 12146 89
+ 12085 394
= 12148 720
+ 7339 127
= 12150 720
imp 12151 219
imp 12149 12152
imp 12147 12153
all 12154
= 2951 591
imp 12156 89
all 12157
imp 12158 89
+ 7352 542
= 12160 896
imp 12161 12101
imp 12159 12162
all 12163
all 12164
spec 12113 127 12124
spec 12165 5 12166
spec 12155 142 12167
spec 12143 17 12168
mp 12048 12169 2012
mp 12051 12170 2012
mp 12057 12171 2012
mp 12064 12132 12172
mp 12041 2012 12173
+ 12049 5
= 12050 12175
= 5938 42
imp 12177 12041
= 6063 13
imp 12179 5224
all 12180
spec 46 127 2012
spec 12181 5 12182
spec 12178 12049 12183
= 12137 1
= 549 1
= 12074 12139
refl 142
law 12188
subst 2377 142 17 12173 12189
refl 12056
law 12191
subst 12187 17 142 12190 12192
= 1 12074
subst 12194 12056 542 2012 12192
subst 12186 12056 12175 12193 12195
subst 12185 542 12175 12196 2012
mp 12176 12184 12197
mp 767 12174 12198
intro 12199
intro 12200
mp 12057 2012 2012
intro 12202
intro 12203
mp 12059 2012 12204
intro 12205
dne 12206
mp 12057 12201 12207
intro 12208
mp 188 2012 2012
intro 12210
intro 12211
mp 12059 2012 12212
intro 12213
dne 12214
mp 188 12209 12215
intro 12216
+ 3839 17
= 12218 549
imp 12219 89
imp 3510 12220
imp 12221 89
subst 12222 394 208 2012 2012
mp 12060 12217 12223
intro 12224
mp 12051 2012 2012
intro 12226
intro 12227
mp 12053 2012 12228
intro 12229
dne 12230
mp 12051 12225 12231
intro 12232
mp 12048 2012 2012
intro 12234
intro 12235
mp 12053 2012 12236
intro 12237
dne 12238
mp 12048 12233 12239
intro 12240
+ 4344 142
= 12242 549
imp 12243 89
imp 2093 12244
imp 12245 89
subst 12246 394 208 2012 2012
mp 12054 12241 12247
mp 12044 2012 12248
intro 12249
gen 12250
mp 12017 12040 12251
intro 12252
dne 12253
intro 12254
intro 12255
gen 12256
gen 12257
gen 12258
gen 12259
gen 12260
gen 12261
mp 779 12014 12262
intro 12263
imp 393 298
imp 259 12265
all 12266
+ 394 17
+ 12268 1
= 12269 5
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12267 12274
imp 12275 89
imp 12276 89
imp 259 12277
imp 12278 89
imp 12279 89
all 12280
+ 542 127
+ 12282 1
= 12283 5
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 301 12288
imp 12289 89
imp 12290 89
imp 259 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
spec 311 128 2012
spec 12296 5 12297
* 593 5
s 12299
= 592 12300
imp 12301 89
all 12302
imp 12303 89
* 1 12300
+ 12305 142
= 17 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12304 12311
imp 12312 89
imp 2541 355
imp 4775 12314
all 12315
all 12316
imp 12317 89
imp 12313 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 729 680
imp 713 12327
all 12328
all 12329
imp 12330 89
all 12331
= 8 394
imp 12333 89
all 12334
imp 12335 89
imp 12336 298
imp 259 12337
all 12338
imp 2541 680
imp 4775 12340
all 12341
all 12342
imp 12343 89
all 12344
imp 12345 89
imp 3078 12346
imp 12339 12347
imp 259 12348
imp 2928 680
imp 541 12350
all 12351
all 12352
imp 12353 89
all 12354
imp 12355 89
imp 10548 12356
imp 301 12357
imp 259 12358
all 12359
= 949 551
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 548 12365
imp 12366 89
imp 12367 680
imp 541 12368
all 12369
all 12370
imp 12371 89
all 12372
imp 12373 89
imp 10558 12374
imp 301 12375
imp 259 12376
all 12377
all 12378
spec 693 142 2012
spec 12379 127 12380
spec 12360 17 12381
spec 12349 1 12382
mp 259 12383 2012
mp 12267 12384 2012
= 3059 12268
imp 12386 89
all 12387
imp 12388 89
= 3070 12282
imp 12390 89
all 12391
imp 12392 89
imp 12287 3078
imp 12393 12394
= 6554 17
imp 12396 89
all 12397
imp 12398 89
imp 123 10548
imp 12399 12400
all 12401
spec 140 142 2012
spec 12402 6701 12403
spec 12395 1 12404
= 6701 6701
spec 12387 5 2012
refl 6701
law 12408
mp 12406 12407 12409
intro 12410
mp 12389 12405 12411
mp 12273 12412 2012
mp 3067 12385 12413
* 2874 5
s 12415
= 2085 12416
imp 12417 89
all 12418
imp 12419 89
* 1 12416
+ 12421 394
= 17 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 12420 12427
imp 12428 89
imp 2928 355
imp 10493 12430
all 12431
all 12432
imp 12433 89
imp 12429 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
s 8833
= 592 12443
imp 12444 89
all 12445
imp 12446 89
* 1 12443
+ 12448 142
= 5 12449
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 12447 12454
imp 12455 89
= 142 1034
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
imp 1032 12461
imp 12462 89
= 127 1034
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 1032 12468
imp 12469 89
imp 12463 12470
imp 4775 12471
all 12472
all 12473
imp 12474 89
imp 12456 12475
imp 12476 89
imp 12477 89
all 12478
imp 12336 446
imp 259 12480
all 12481
imp 12068 527
imp 259 12483
all 12484
* 2874 142
s 12486
= 184 12487
imp 12488 89
all 12489
imp 12490 89
* 1 12487
+ 12492 17
= 5 12493
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 12491 12498
imp 12499 89
= 394 551
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 548 12505
imp 12506 89
imp 12507 565
imp 10493 12508
all 12509
all 12510
imp 12511 89
imp 12500 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 294 12517
imp 12485 12518
imp 523 12519
imp 294 398
imp 259 12521
all 12522
= 184 414
imp 12524 89
all 12525
imp 12526 89
* 1 414
+ 12528 17
= 5 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
imp 12527 12534
imp 12535 89
= 542 722
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 719 12541
imp 12542 89
= 127 722
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 719 12548
imp 12549 89
imp 12543 12550
imp 541 12551
all 12552
all 12553
imp 12554 89
imp 12536 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 393 12560
imp 12523 12561
imp 389 12562
all 12563
spec 581 1 2012
spec 580 5 12565
spec 12564 127 12566
spec 12520 17 12567
mp 255 12568 2012
mp 12482 12569 2012
= 12283 17
imp 12571 89
all 12572
imp 12573 89
= 128 12282
imp 12575 89
all 12576
imp 12577 89
+ 549 142
= 143 12579
imp 12580 89
all 12581
imp 12582 89
+ 12579 1
= 12584 5
imp 12585 89
all 12586
imp 12587 89
imp 12588 665
imp 12583 12589
spec 8539 12268 8540
spec 12590 5 12591
+ 17 394
= 12593 12268
spec 12576 394 2012
spec 2136 394 2137
mp 12594 12595 12596
intro 12597
mp 12578 12592 12598
mp 12574 12599 2012
mp 132 12570 12600
* 2950 5
s 12602
= 2875 12603
imp 12604 89
all 12605
imp 12606 89
* 1 12603
+ 12608 542
= 17 12609
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
imp 12607 12614
imp 12615 89
imp 2852 355
imp 3594 12617
all 12618
all 12619
imp 12620 89
imp 12616 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
spec 12627 1 2012
imp 2541 12470
imp 4775 12631
all 12632
all 12633
imp 12634 89
imp 12456 12635
imp 12636 89
spec 12437 17 2012
mp 12456 2012 2012
= 394 1061
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 1060 12644
imp 12645 89
= 142 1061
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 1060 12651
imp 12652 89
imp 12646 12653
imp 5234 12654
= 394 722
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 719 12660
imp 12661 89
imp 12543 12662
imp 3594 12663
all 12664
spec 12665 5 2012
spec 12655 1 12666
mp 4775 12667 2012
imp 2835 12646
imp 5234 12669
imp 2852 12543
imp 3594 12671
all 12672
spec 12673 5 2012
spec 12670 1 12674
mp 4775 12675 2012
mp 2541 12676 2012
mp 12463 12668 12677
intro 12678
intro 12679
gen 12680
gen 12681
mp 12634 12639 12682
intro 12683
mp 12637 12638 12684
intro 12685
mp 12439 12630 12686
intro 12687
intro 12688
mp 12474 2012 2012
intro 12690
intro 12691
mp 12476 2012 12692
intro 12693
dne 12694
mp 12474 12689 12695
intro 12696
intro 12639
intro 12698
mp 12476 2012 12699
intro 12700
dne 12701
mp 12456 12697 12702
intro 12703
mp 12477 12704 2012
mp 12629 2012 12705
intro 12706
gen 12707
mp 12479 12601 12708
intro 12709
dne 12710
mp 12442 2012 12711
intro 12712
gen 12713
mp 12332 12414 12714
intro 12715
dne 12716
intro 12717
mp 12273 2012 2012
intro 12719
intro 12720
mp 12275 2012 12721
intro 12722
dne 12723
mp 12273 12718 12724
intro 12725
mp 12267 2012 2012
intro 12727
intro 12728
mp 12275 2012 12729
intro 12730
dne 12731
mp 12267 12726 12732
intro 12733
mp 12276 2012 2012
intro 12735
intro 12736
mp 12278 2012 12737
intro 12738
dne 12739
mp 12276 12734 12740
intro 12741
mp 259 2012 2012
intro 12743
intro 12744
mp 12278 2012 12745
intro 12746
dne 12747
mp 259 12742 12748
intro 12749
mp 12279 12750 2012
mp 12326 2012 12751
intro 12752
gen 12753
mp 12281 12298 12754
intro 12755
dne 12756
gen 12757
gen 12758
gen 12759
gen 12760
mp 746 12264 12761
intro 12762
imp 729 12470
imp 1097 12764
all 12765
all 12766
imp 12767 89
all 12768
imp 12769 89
imp 294 12770
all 12771
spec 12771 5 2012
mp 4543 12773 4565
intro 12774
imp 10029 12764
all 12776
all 12777
imp 12778 89
all 12779
imp 12780 89
imp 453 12781
imp 12771 12782
all 12783
imp 10057 681
all 12785
all 12786
imp 12787 89
all 12788
imp 12789 89
imp 10041 12790
ind 12771
= 0 348
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 337 12797
imp 12798 89
imp 1041 12799
imp 10057 12800
all 12801
all 12802
spec 12788 0 2012
mp 12803 12804 10082
intro 12805
intro 12806
mp 12791 12792 12807
mp 294 2012 2012
= 184 593
imp 12810 89
all 12811
imp 12812 89
imp 2541 565
imp 12813 12814
all 12815
all 12816
imp 12817 89
all 12818
imp 12819 89
imp 1068 89
all 12821
imp 729 89
all 12823
imp 12824 89
= 896 348
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 337 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
all 12835
spec 365 394 2012
spec 12836 142 12837
spec 12825 5 12838
= 184 2874
imp 12840 89
all 12841
imp 12842 89
imp 2928 12550
imp 12843 12844
all 12845
all 12846
imp 12847 89
all 12848
imp 12849 89
= 184 10766
imp 12851 89
all 12852
imp 12853 89
+ 10771 17
= 5 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12854 12860
imp 12861 89
imp 12662 12550
imp 713 12863
all 12864
all 12865
imp 12866 89
imp 12862 12867
imp 12868 89
imp 12869 89
all 12870
imp 12336 1777
imp 259 12872
all 12873
= 184 10798
imp 12875 89
all 12876
imp 12877 89
+ 10803 17
= 5 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 12878 12884
imp 12885 89
= 542 2534
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
imp 2532 12891
imp 12892 89
= 127 2534
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
imp 2532 12898
imp 12899 89
imp 12893 12900
imp 4775 12901
all 12902
all 12903
imp 12904 89
imp 12886 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12336 12910
imp 12874 12911
imp 2359 12912
imp 294 3107
imp 259 12914
all 12915
= 184 914
imp 12917 89
all 12918
imp 12919 89
+ 919 17
= 5 12921
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
imp 12920 12926
imp 12927 89
= 549 2921
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 2919 12933
imp 12934 89
= 127 2921
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 2919 12940
imp 12941 89
imp 12935 12942
imp 541 12943
all 12944
all 12945
imp 12946 89
imp 12928 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12068 12952
imp 12916 12953
imp 4733 12954
all 12955
= 720 551
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
imp 548 12961
imp 12962 89
imp 12963 565
imp 541 12964
all 12965
all 12966
imp 12967 89
imp 537 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 294 12973
imp 530 12974
imp 523 12975
all 12976
all 12977
spec 581 5 2012
spec 12978 127 12979
spec 12956 17 12980
spec 12913 1 12981
mp 389 12982 2012
= 8 549
imp 12984 89
all 12985
imp 12986 89
imp 12987 1777
imp 259 12988
spec 12989 1 2012
mp 259 12990 2012
imp 3067 123
imp 4641 12992
spec 140 1 2012
spec 139 127 12994
spec 12993 394 12995
mp 393 12996 2012
mp 10576 12997 2012
mp 12068 12991 12998
intro 12999
intro 13000
gen 13001
mp 401 12983 13002
= 6554 142
imp 13004 89
all 13005
imp 13006 89
= 25 720
imp 13008 89
all 13009
imp 13010 89
imp 10558 123
imp 13011 13012
spec 139 542 12994
spec 13013 127 13014
= 8 720
imp 13016 89
all 13017
imp 13018 89
imp 2586 13019
= 8 896
imp 13021 89
all 13022
imp 13023 89
imp 2541 13024
all 13025
= 903 348
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 337 13031
imp 13032 89
= 8 903
imp 13034 89
all 13035
imp 13036 89
imp 13033 13037
all 13038
all 13039
spec 586 542 2012
spec 13040 394 13041
spec 13026 17 13042
spec 13020 1 13043
mp 1068 13044 2012
mp 12987 13015 13045
mp 13007 13046 2012
mp 393 13003 13047
= 184 2950
imp 13049 89
all 13050
imp 13051 89
imp 2852 12900
imp 13052 13053
all 13054
all 13055
imp 13056 89
all 13057
imp 13058 89
spec 13057 1 2012
= 5 394
imp 13061 89
= 695 549
imp 13063 89
all 13064
imp 13065 89
= 7 1043
imp 13067 89
all 13068
imp 13069 89
+ 1048 5
= 542 13071
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 13070 13076
imp 13077 89
= 142 13071
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13070 13083
imp 13084 89
imp 13078 13085
imp 13066 13086
= 394 2921
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 2919 13092
imp 13093 89
imp 12935 13094
imp 10493 13095
all 13096
spec 13097 5 2012
spec 13087 1 13098
mp 713 13099 2012
imp 2784 13078
imp 13066 13101
imp 10118 12935
imp 10493 13103
all 13104
spec 13105 5 2012
spec 13102 1 13106
mp 713 13107 2012
mp 2928 13108 2012
mp 12662 13100 13109
intro 13110
imp 769 3510
imp 136 13112
spec 225 5 2012
spec 13113 394 13114
imp 7998 136
spec 282 5 2012
spec 13116 394 13117
mp 12843 13118 2012
mp 4646 13115 13119
mp 13062 13120 2012
mp 713 13111 13121
mp 12550 2012 13122
intro 13123
= 184 2877
imp 13125 89
all 13126
imp 13127 89
+ 2882 17
= 142 13129
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
imp 13128 13134
imp 13135 89
subst 1399 5 394 2012 3680
* 2950 720
s 13138
= 7 13139
imp 13140 89
all 13141
imp 13142 89
* 1 13139
+ 13144 5
= 142 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13143 13150
imp 13151 89
= 592 10137
imp 13153 89
all 13154
imp 13155 89
+ 10142 142
= 903 13157
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 13156 13162
imp 13163 89
= 2085 10339
imp 13165 89
all 13166
imp 13167 89
+ 10344 394
= 949 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 13168 13174
imp 13175 89
imp 10352 6939
imp 13176 13177
spec 10643 127 10681
spec 13178 1 13179
mp 13164 13180 2012
mp 10150 13181 2012
subst 13152 127 1 13182 2012
intro 13183
= 184 3025
imp 13185 89
all 13186
imp 13187 89
+ 3030 17
= 949 13189
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
imp 13188 13194
imp 13195 89
subst 2405 394 5 13137 3611
subst 13196 5 394 13197 2012
mp 10150 13184 13198
subst 13136 394 5 13137 13199
mp 12550 2012 13200
intro 13201
mp 13062 13124 13202
intro 13203
dne 13204
intro 13205
intro 13206
gen 13207
gen 13208
mp 12847 13060 13209
intro 13210
intro 13211
mp 12866 2012 2012
intro 13213
intro 13214
mp 12868 2012 13215
intro 13216
dne 13217
mp 12866 13212 13218
intro 13219
mp 12862 2012 2012
intro 13221
intro 13222
mp 12868 2012 13223
intro 13224
dne 13225
mp 12862 13220 13226
intro 13227
mp 12869 13228 2012
mp 13059 2012 13229
intro 13230
gen 13231
mp 12871 13048 13232
intro 13233
dne 13234
mp 12850 2012 13235
intro 13236
gen 13237
mp 12822 12839 13238
intro 13239
dne 13240
mp 12820 2012 13241
intro 13242
gen 13243
mp 12769 12809 13244
intro 13245
dne 13246
intro 13247
imp 201 123
imp 9290 13249
spec 139 208 12994
spec 13250 17 13251
spec 117 1 2012
mp 117 13252 13253
mp 453 13254 2012
mp 294 13248 13255
intro 13256
intro 13257
gen 13258
mp 12784 12808 13259
mp 12772 12775 13260
intro 13261
intro 13262
intro 13263
gen 13264
gen 13265
gen 13266
gen 13267
mp 694 12763 13268
intro 13269
+ 500 5
= 13271 394
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 646 13276
imp 13277 89
+ 500 17
= 13279 394
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 490 13284
imp 13285 89
= 695 10766
imp 13287 89
all 13288
imp 13289 89
* 10766 1
+ 13291 127
= 13292 542
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 13290 13297
imp 13298 89
+ 13291 5
= 13300 542
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 10770 13305
imp 13306 89
imp 13307 768
imp 13299 13308
* 10798 1
+ 13310 17
= 13311 549
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 12878 13316
imp 13317 89
+ 13310 5
= 13319 549
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 10802 13324
imp 13325 89
imp 13326 119
imp 13318 13327
all 13328
= 617 720
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 616 13334
imp 13335 89
= 319 720
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 317 13341
imp 13342 89
imp 13343 119
imp 13336 13344
all 13345
all 13346
spec 636 142 2012
spec 13347 332 13348
spec 13329 5 13349
spec 13309 1 13350
imp 10779 13307
* 544 1
+ 13353 5
= 13354 549
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 548 13359
imp 13360 89
imp 558 13361
all 13362
= 720 348
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
imp 337 13368
imp 13369 89
= 339 720
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 337 13375
imp 13376 89
imp 13370 13377
all 13378
all 13379
spec 641 142 2012
spec 13380 127 13381
spec 13363 17 13382
spec 13352 5 13383
mp 499 13384 2012
mp 13286 13351 13385
spec 13352 1 13383
mp 654 13387 2012
mp 13278 13386 13388
intro 13389
intro 13390
gen 13391
gen 13392
gen 13393
gen 13394
gen 13395
mp 661 13270 13396
intro 13397
mp 337 2012 2012
intro 13399
intro 13400
mp 354 2012 13401
intro 13402
dne 13403
mp 337 2012 13404
mp 352 2012 2012
intro 13406
intro 13407
mp 354 2012 13408
intro 13409
dne 13410
spec 13281 1 2012
* 458 5
+ 13413 17
= 13414 1
subst 2377 142 348 2012 12189
= 13414 42
= 500 491
spec 66 333 2012
spec 13418 1 13419
refl 339
law 13421
subst 13417 338 347 13420 13422
subst 13415 348 142 13416 13423
mp 340 13412 13424
intro 13425
mp 13283 2012 13426
intro 13427
gen 13428
mp 351 13411 13429
intro 13430
dne 13431
mp 343 13405 13432
intro 13433
intro 13434
gen 13435
gen 13436
gen 13437
gen 13438
mp 642 13398 13439
intro 13440
imp 603 89
all 13442
+ 598 17
= 599 13444
= 5938 2135
imp 13446 11291
spec 12181 17 12182
spec 13447 598 13448
+ 7890 142
= 13450 1
* 593 1
+ 13452 127
+ 7890 127
= 13453 13454
= 695 593
imp 13456 89
all 13457
imp 13458 89
+ 12299 127
= 13460 542
+ 13452 142
= 13462 542
imp 13463 219
imp 13461 13464
imp 10585 13465
= 2085 2950
imp 13467 89
all 13468
imp 13469 89
+ 12415 142
= 13471 549
* 2874 1
+ 13473 394
= 13474 549
imp 13475 219
imp 13472 13476
imp 13470 13477
all 13478
= 2875 3022
imp 13480 89
all 13481
imp 13482 89
+ 12602 394
= 13484 720
* 2950 1
+ 13486 17
= 13487 720
imp 13488 219
imp 13485 13489
imp 13483 13490
all 13491
all 13492
= 592 11183
imp 13494 89
all 13495
imp 13496 89
* 3022 5
+ 13498 127
= 13499 896
* 3022 1
+ 13501 17
= 13502 896
imp 13503 219
imp 13500 13504
imp 13497 13505
all 13506
all 13507
all 13508
all 12113
spec 611 394 2012
spec 13510 142 13511
spec 13509 17 13512
spec 13493 127 13513
spec 13479 1 13514
spec 13466 5 13515
mp 13459 13516 2012
mp 603 13517 2012
mp 600 13518 2012
mp 123 7479 13519
= 2085 2874
imp 13521 89
all 13522
imp 13523 89
= 13450 542
= 13453 542
imp 13526 294
imp 13525 13527
imp 13524 13528
= 2875 2950
imp 13530 89
all 13531
imp 13532 89
+ 12415 394
= 13534 549
+ 13473 142
= 13536 549
imp 13537 219
imp 13535 13538
imp 13533 13539
all 13540
= 2951 3022
imp 13542 89
all 13543
imp 13544 89
+ 12602 542
= 13546 720
imp 13547 13489
imp 13545 13548
all 13549
all 13550
spec 13509 127 13512
spec 13551 17 13552
spec 13541 5 13553
spec 13529 1 13554
mp 597 13555 2012
mp 600 13556 2012
mp 603 13557 2012
mp 219 13520 13558
subst 1399 5 1 13559 3680
subst 1205 1 5 13560 2054
refl 13444
law 13562
subst 13455 5 1 13561 13563
= 1 13460
refl 602
law 13566
subst 13565 602 394 2012 13567
subst 3578 602 13444 13564 13568
subst 13451 394 13444 13569 2012
mp 13445 13449 13570
mp 2486 2012 13571
intro 13572
gen 13573
mp 13443 2012 13574
intro 13575
dne 13576
mp 37 2012 13577
intro 13578
gen 13579
mp 620 2012 13580
intro 13581
dne 13582
intro 13583
mp 628 2012 2012
intro 13585
intro 13586
mp 630 2012 13587
intro 13588
dne 13589
mp 628 13584 13590
intro 13591
mp 317 2012 2012
intro 13593
intro 13594
mp 630 2012 13595
intro 13596
dne 13597
mp 317 13592 13598
intro 13599
mp 631 13600 2012
intro 13601
mp 621 2012 2012
intro 13603
intro 13604
mp 623 2012 13605
intro 13606
dne 13607
mp 621 13602 13608
intro 13609
intro 7379
intro 13611
mp 623 2012 13612
intro 13613
dne 13614
mp 616 13610 13615
intro 13616
mp 624 13617 2012
intro 13618
intro 13619
gen 13620
gen 13621
gen 13622
gen 13623
mp 637 13441 13624
intro 13625
s 13450
+ 13627 1
= 13628 13450
imp 13629 89
all 13630
imp 13631 89
spec 196 599 2012
+ 13460 1
= 13634 13450
imp 13635 89
all 13636
imp 13637 89
= 13628 13460
imp 13639 89
all 13640
imp 13641 89
* 2874 127
+ 13643 394
s 13644
+ 13645 1
+ 7903 142
= 13646 13647
imp 13648 89
all 13649
imp 13650 89
+ 13647 1
= 13652 5
imp 13653 89
all 13654
imp 13655 89
= 13646 5
imp 13657 89
all 13658
imp 13659 89
imp 13656 13660
imp 13651 13661
* 2950 142
+ 13663 542
s 13664
+ 13665 1
= 13666 17
imp 13667 89
all 13668
imp 13669 89
= 13666 5
imp 13671 89
all 13672
imp 13673 89
imp 123 13674
imp 13670 13675
all 13676
s 599
spec 140 13678 2012
spec 13677 602 13679
spec 13662 599 13680
+ 7890 593
+ 13682 1
= 13683 13460
imp 13684 89
all 13685
imp 13686 89
= 13628 13682
imp 13688 89
all 13689
imp 13690 89
+ 13643 2874
= 13646 13692
imp 13693 89
all 13694
imp 13695 89
+ 13692 1
= 13697 5
imp 13698 89
all 13699
imp 13700 89
imp 13701 13660
imp 13696 13702
+ 598 591
spec 13677 13704 13679
spec 13703 602 13705
+ 7890 591
+ 13707 1
= 13708 13682
imp 13709 89
all 13710
imp 13711 89
= 13628 13707
imp 13713 89
all 13714
imp 13715 89
+ 13643 593
= 13646 13717
imp 13718 89
all 13719
imp 13720 89
+ 13717 1
= 13722 5
imp 13723 89
all 13724
imp 13725 89
imp 13726 13660
imp 13721 13727
+ 598 313
spec 13677 13729 13679
spec 13728 13704 13730
= 13678 13729
= 13627 1
imp 13733 13660
spec 125 13678 2012
spec 13734 13729 13735
= 1 13707
addS 598 127
law 13738
refl 13729
law 13740
subst 13737 13729 13678 13739 13741
mp 13732 13736 13742
mp 13716 13731 13743
= 7891 7890
imp 13745 89
all 13746
imp 13747 89
+ 13643 1
= 13749 13643
imp 13750 89
all 13751
imp 13752 89
+ 13643 5
= 13722 13754
imp 13755 89
all 13756
imp 13757 89
imp 2093 13758
imp 13753 13759
+ 13663 1
= 13761 13663
imp 13762 89
all 13763
imp 13764 89
+ 13663 17
+ 13766 1
+ 13663 5
= 13767 13768
imp 13769 89
all 13770
imp 13771 89
imp 123 13772
imp 13765 13773
all 13774
* 3022 394
+ 13776 1
= 13777 127
imp 13778 89
all 13779
imp 13780 89
+ 13776 17
+ 13782 1
= 13783 150
imp 13784 89
all 13785
imp 13786 89
imp 123 13787
imp 13781 13788
all 13789
all 13790
spec 159 598 2012
spec 13791 598 13792
spec 13775 313 13793
spec 13760 591 13794
spec 107 598 2012
mp 13748 13795 13796
mp 597 13797 2012
mp 13712 13744 13798
mp 13691 13706 13799
+ 12299 1
= 13801 13460
imp 13802 89
all 13803
imp 13804 89
= 13683 12299
imp 13806 89
all 13807
imp 13808 89
= 13697 7903
imp 13810 89
all 13811
imp 13812 89
= 7904 5
imp 13814 89
all 13815
imp 13816 89
imp 13817 13701
imp 13813 13818
+ 13663 2950
+ 13820 1
= 13821 17
imp 13822 89
all 13823
imp 13824 89
= 13821 5
imp 13826 89
all 13827
imp 13828 89
imp 123 13829
imp 13825 13830
all 13831
spec 140 13704 2012
spec 13832 601 13833
spec 13819 602 13834
* 593 183
+ 13836 1
= 13837 12299
imp 13838 89
all 13839
imp 13840 89
= 13683 13836
imp 13842 89
all 13843
imp 13844 89
* 2874 313
= 13697 13846
imp 13847 89
all 13848
imp 13849 89
+ 13846 1
= 13851 5
imp 13852 89
all 13853
imp 13854 89
imp 13855 13701
imp 13850 13856
* 591 6
spec 13832 13858 13833
spec 13857 601 13859
= 13704 13858
= 13682 1
imp 13862 13701
spec 125 13704 2012
spec 13863 13858 13864
= 1 13836
mulS 591 5
law 13867
refl 13858
law 13869
subst 13866 13858 13704 13868 13870
mp 13861 13865 13871
mp 13845 13860 13872
= 2085 593
imp 13874 89
all 13875
imp 13876 89
= 2875 2874
imp 13878 89
all 13879
imp 13880 89
= 13851 12415
imp 13882 89
all 13883
imp 13884 89
imp 3510 13885
imp 13881 13886
= 2951 2950
imp 13888 89
all 13889
imp 13890 89
= 9137 12602
imp 13892 89
all 13893
imp 13894 89
imp 123 13895
imp 13891 13896
all 13897
= 3023 127
imp 13899 89
all 13900
imp 13901 89
* 3022 17
+ 13903 1
= 13904 163
imp 13905 89
all 13906
imp 13907 89
imp 123 13908
imp 13902 13909
all 13910
all 13911
spec 172 591 2012
spec 13912 591 13913
spec 13898 6 13914
spec 13887 1 13915
spec 107 591 2012
mp 13877 13916 13917
mp 201 13918 2012
mp 13841 13873 13919
mp 13809 13835 13920
= 602 602
spec 13803 17 2012
mp 13922 13923 13567
intro 13924
mp 13805 13921 13925
mp 13687 13800 13926
mp 13642 13681 13927
= 602 599
= 13460 1
imp 13930 13656
spec 125 602 2012
spec 13931 599 13932
= 1 13450
refl 599
law 13935
subst 13934 599 394 2012 13936
subst 13930 394 599 13937 2012
mp 13929 13933 13938
mp 13638 13928 13939
mp 13632 13633 13940
intro 13941
mp 201 13942 9894
intro 13943
dne 13944
intro 13945
intro 13946
intro 13947
gen 13948
gen 13949
gen 13950
gen 13951
gen 13952
gen 13953
mp 612 13626 13954
intro 13955
mp 219 8469 7070
imp 768 136
spec 125 5 2012
spec 13958 1 13959
subst 1205 1 5 2012 2054
mp 119 13960 13961
mp 123 2012 13962
intro 13963
mp 1321 13957 13964
intro 13965
gen 13966
gen 13967
mp 590 13956 13968
intro 13969
+ 5 347
= 13971 142
spec 4639 347 2012
* 5 458
+ 17 13974
= 13975 1
spec 5072 347 5073
subst 13976 348 142 13416 13977
mp 13972 13973 13978
intro 13979
mp 4641 2012 13980
intro 13981
gen 13982
mp 351 13411 13983
intro 13984
dne 13985
intro 13986
gen 13987
gen 13988
gen 13989
gen 13990
mp 587 13970 13991
intro 13992
* 1913 1
* 10766 17
s 13995
= 13994 13996
imp 13997 89
all 13998
imp 13999 89
imp 786 14000
all 14001
imp 14002 89
all 14003
imp 219 398
imp 259 14005
all 14006
* 2588 1
* 878 17
s 14009
= 14008 14010
imp 14011 89
all 14012
imp 14013 89
imp 453 14014
all 14015
imp 14016 89
all 14017
imp 14018 89
imp 14007 14019
imp 389 14020
spec 472 17 2012
spec 14021 5 14022
mp 523 14023 2012
mp 530 14024 2012
+ 10771 127
= 5 14026
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 13290 14031
imp 14032 89
imp 729 12550
imp 713 14034
all 14035
all 14036
imp 14037 89
imp 14033 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
s 13413
* 457 394
+ 14045 17
* 14044 14046
+ 394 14047
= 14048 492
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 490 14053
imp 14054 89
* 10798 127
s 14056
* 10797 549
+ 14058 142
* 14057 14059
+ 549 14060
= 14061 551
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 548 14066
imp 14067 89
imp 558 14068
imp 541 14069
all 14070
all 14071
imp 14072 89
imp 14055 14073
imp 14074 89
s 338
* 332 142
+ 14077 5
* 14076 14078
+ 142 14079
spec 14041 14080 2012
= 25 457
imp 14082 89
all 14083
imp 14084 89
spec 7999 332 8000
= 143 457
imp 14087 89
all 14088
imp 14089 89
imp 3067 136
imp 12064 14091
= 143 17
imp 14093 89
all 14094
imp 14095 89
imp 123 665
imp 14096 14097
all 14098
spec 140 5 2012
spec 14099 127 14100
spec 14092 332 14101
mp 4559 14102 2012
+ 862 1
= 14104 457
imp 14105 89
all 14106
imp 14107 89
= 143 862
imp 14109 89
all 14110
imp 14111 89
= 3059 1014
imp 14113 89
all 14114
imp 14115 89
+ 1014 1
= 14117 5
imp 14118 89
all 14119
imp 14120 89
imp 14121 3067
imp 14116 14122
spec 3081 2100 3082
spec 14123 332 14124
= 127 2100
spec 6940 2100 6941
= 1 862
spec 56 127 2012
refl 2100
law 14130
subst 14128 2100 127 14129 14131
mp 14126 14127 14132
mp 14112 14125 14133
= 14117 598
imp 14135 89
all 14136
imp 14137 89
imp 3067 14138
imp 12026 14139
= 246 593
imp 14141 89
all 14142
imp 14143 89
+ 2122 1
= 14145 12299
imp 14146 89
all 14147
imp 14148 89
imp 123 14149
imp 14144 14150
all 14151
= 14145 163
imp 14153 89
all 14154
imp 14155 89
imp 123 14156
imp 523 14157
all 14158
all 14159
spec 172 51 2012
spec 14160 183 14161
spec 14152 127 14162
spec 14140 127 14163
spec 250 17 2012
mp 12022 14164 14165
spec 107 127 2012
mp 8246 14166 14167
mp 14108 14134 14168
mp 14090 14103 14169
mp 14085 14086 14170
mp 490 2012 14171
* 1 14078
+ 14173 142
* 14174 333
+ 14175 5
= 14080 14176
spec 14050 14174 2012
s 500
* 14179 14046
+ 394 14180
* 1 14046
+ 14182 394
* 14183 458
+ 14184 17
= 14181 14185
s 13291
* 10765 542
+ 14188 5
* 14187 14189
+ 542 14190
* 1 14189
+ 14192 542
* 14193 10766
+ 14194 5
= 14191 14195
all 14196
s 13310
* 10797 17
+ 14199 5
* 14198 14200
+ 17 14201
* 1 14200
+ 14203 17
* 14204 10798
+ 14205 5
= 14202 14206
all 14207
all 14208
spec 485 332 2012
spec 14209 142 14210
spec 14197 5 14211
spec 14186 1 14212
mp 14177 14178 14213
intro 14214
mp 14052 14172 14215
intro 14216
mp 14055 2012 14217
= 13353 14060
imp 14219 89
all 14220
imp 14221 89
= 720 12921
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 12920 14227
imp 14228 89
* 914 1
= 14230 5
imp 14231 89
all 14232
imp 14233 89
+ 720 5
= 14235 12921
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 12920 14240
imp 14241 89
imp 14234 14242
imp 14229 14243
+ 14188 127
* 13996 14245
= 184 2898
imp 14247 89
all 14248
imp 14249 89
+ 2903 17
= 896 14251
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
imp 14250 14256
imp 14257 89
* 2898 1
= 14259 5
imp 14260 89
all 14261
imp 14262 89
+ 896 5
= 14264 14251
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14250 14269
imp 14270 89
imp 14263 14271
imp 14258 14272
all 14273
* 898 1
= 14275 5
imp 14276 89
all 14277
imp 14278 89
+ 903 5
= 14280 905
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 902 14285
imp 14286 89
imp 14279 14287
imp 912 14288
all 14289
all 14290
+ 949 5
= 14292 492
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 490 14297
imp 14298 89
imp 504 14299
imp 10887 14300
all 14301
all 14302
all 14303
spec 518 542 2012
spec 14304 394 14305
spec 14291 5 14306
spec 14274 1 14307
spec 14244 14246 14308
mp 558 14309 2012
= 13353 14057
imp 14311 89
all 14312
imp 14313 89
* 2874 549
s 14315
* 14316 142
s 14317
= 14230 14318
imp 14319 89
all 14320
imp 14321 89
* 14318 5
= 14230 14323
imp 14324 89
all 14325
imp 14326 89
imp 14322 14327
= 14259 17
imp 14329 89
all 14330
imp 14331 89
= 14259 69
imp 14333 89
all 14334
imp 14335 89
imp 14332 14336
all 14337
spec 279 1913 2012
spec 14338 13996 14339
spec 14328 14245 14340
* 2547 1
= 14342 14318
imp 14343 89
all 14344
imp 14345 89
imp 2363 14346
spec 14347 5 2012
mp 541 14348 2012
mp 14314 14341 14349
mp 14222 14310 14350
intro 14351
intro 14352
gen 14353
gen 14354
mp 14072 14218 14355
intro 14356
mp 14075 14081 14357
intro 14358
mp 14043 2012 14359
intro 14360
gen 14361
mp 14004 14025 14362
intro 14363
dne 14364
intro 14365
intro 14366
intro 14367
gen 14368
gen 14369
gen 14370
gen 14371
mp 582 13993 14372
intro 14373
mp 490 2012 2012
intro 14375
intro 14376
mp 498 2012 14377
intro 14378
dne 14379
mp 490 2012 14380
mp 496 2012 2012
intro 14382
intro 14383
mp 498 2012 14384
intro 14385
dne 14386
+ 542 17
= 14388 14026
imp 14389 89
all 14390
imp 14391 89
= 13291 17
imp 14393 89
all 14394
+ 549 127
+ 10803 142
= 14396 14397
imp 14398 89
all 14399
imp 14400 89
* 8 10766
+ 14402 127
= 14388 14403
spec 14399 8 2012
* 18 10798
+ 14406 142
= 2135 14407
* 5 10766
+ 14409 127
refl 542
law 14411
subst 3122 542 14410 2012 14412
* 17 10798
+ 14414 142
+ 14415 1
= 14416 14407
* 10798 5
= 1 14418
refl 13291
law 14420
subst 14419 13291 17 2012 14421
subst 1501 17 13291 14422 2479
+ 14415 14418
= 14424 1
* 1 4108
* 5 4108
* 5 394
+ 14428 127
+ 14427 14429
+ 5 14430
+ 4344 14431
+ 14426 14432
+ 1 14433
= 1 14407
= 14407 1
+ 14427 14428
+ 5 14437
+ 4344 14438
+ 14426 14439
+ 1 14440
+ 14441 127
* 5 4174
* 17 4174
+ 14444 5930
+ 17 14445
+ 6072 14446
+ 14443 14447
+ 5 14448
+ 14449 142
= 14450 1
+ 14440 127
+ 1 14452
+ 14448 142
+ 5 14454
= 14455 8
= 14454 1
+ 14439 127
+ 14426 14458
+ 14447 142
+ 14443 14460
+ 14443 1
= 14461 14462
= 14460 1
+ 14438 127
+ 4344 14465
+ 14446 142
+ 6072 14467
+ 6072 1
= 14468 14469
= 14467 1
+ 14437 127
+ 5 14472
+ 14445 142
+ 17 14474
= 14475 25
+ 14445 1
+ 5930 1
+ 14444 14478
= 14477 14479
* 542 549
* 127 14481
+ 14482 5
+ 14483 1
+ 14482 8
= 14484 14485
all 14486
spec 23 14427 2012
spec 14487 14428 14488
spec 14480 127 14489
refl 14473
law 14491
subst 14476 14472 14430 14490 14492
+ 14446 1
+ 17 14477
= 14494 14495
spec 9682 14437 9683
spec 14496 127 14497
subst 14471 14473 14431 14493 14498
refl 14466
law 14500
subst 14470 14465 14431 14499 14501
+ 14447 1
+ 6072 14494
= 14503 14504
+ 6074 5
+ 14506 1
+ 6074 8
= 14507 14508
all 14509
spec 23 4344 2012
spec 14510 14438 14511
spec 14505 127 14512
subst 14464 14466 14432 14502 14513
refl 14459
law 14515
subst 14463 14458 14432 14514 14516
+ 14448 1
+ 14443 14503
= 14518 14519
* 17 14481
+ 14521 5
+ 14522 1
+ 14521 8
= 14523 14524
all 14525
spec 23 14426 2012
spec 14526 14439 14527
spec 14520 127 14528
subst 14457 14459 14433 14517 14529
refl 14453
law 14531
subst 14456 14452 14433 14530 14532
+ 14449 1
+ 5 14518
= 14534 14535
spec 23 1 2012
spec 22 14440 14537
spec 14536 127 14538
subst 14451 14453 14434 14533 14539
= 14407 5938
= 14406 1
+ 4108 394
+ 51 14543
* 13 14544
+ 4174 542
+ 51 14546
* 6769 14547
= 14548 1
+ 14426 4344
+ 1 14550
+ 14551 14438
+ 14443 6072
+ 5 14553
+ 14554 14446
= 14555 1
+ 14550 14438
+ 1 14557
+ 14553 14446
+ 5 14559
= 14560 8
+ 14553 1
+ 14443 14469
= 14562 14563
spec 14526 4344 14527
spec 14564 14438 14565
refl 14558
law 14567
subst 14561 14557 14440 14566 14568
+ 14554 1
+ 5 14562
= 14570 14571
spec 22 14550 14537
spec 14572 14438 14573
subst 14556 14558 14441 14569 14574
* 1 14544
* 5 14544
+ 14576 14577
* 5 14547
* 17 14547
+ 14579 14580
= 14581 1
+ 14551 14577
+ 14554 14580
= 14584 14570
= 14580 1
* 5 14543
+ 9364 14587
* 17 14546
+ 3874 14589
= 14590 1
+ 5 14587
+ 17 14589
= 14593 25
+ 4174 1
* 17 14595
+ 14444 70
= 14596 14597
* 127 8
+ 163 268
= 14599 14600
all 14601
spec 74 5 2012
spec 14602 4108 14603
spec 14598 394 14604
refl 14592
law 14606
subst 14594 14587 14437 14605 14607
+ 1 14589
= 14590 14609
refl 14588
law 14611
subst 14610 9364 5 8064 14612
subst 14591 14592 14438 14608 14613
* 17 246
+ 3874 70
= 14615 14616
spec 14602 51 14603
spec 14617 14543 14618
subst 14586 14588 14438 14614 14619
refl 14583
law 14621
subst 14585 14577 14438 14620 14622
+ 1 14580
= 14581 14624
= 14579 1
* 1 14543
+ 52 14627
* 5 14546
+ 9364 14629
= 14630 1
+ 1 14627
+ 5 14629
= 14633 8
* 5 14595
+ 14443 59
= 14635 14636
spec 73 4108 9375
spec 14637 394 14638
refl 14632
law 14640
subst 14634 14627 14550 14639 14641
+ 1 14629
= 14630 14643
refl 14628
law 14645
subst 14644 52 1 9368 14646
subst 14631 14632 14551 14642 14647
spec 9374 14543 9376
subst 14626 14628 14551 14648 14649
refl 14578
law 14651
subst 14625 14576 14551 14650 14652
subst 14582 14583 14552 14623 14653
* 6769 1
+ 59 70
= 14655 14656
spec 80 1 2012
spec 79 5 14658
spec 14657 14544 14659
subst 14549 14578 14552 14654 14660
subst 14549 14552 14441 14575 14661
* 13 10766
* 6769 10798
= 14664 14655
= 10798 1
+ 14543 51
+ 14546 51
= 14668 1
+ 51 394
+ 4108 14670
+ 4174 246
+ 51 14595
= 14672 14673
+ 14481 8
+ 14481 1
+ 5 14676
= 14675 14677
all 14678
spec 34 4108 2012
spec 14679 51 14680
spec 14674 394 14681
+ 394 51
+ 4108 14683
+ 542 51
+ 4174 14685
= 14686 14595
spec 6425 51 6426
refl 14684
law 14689
subst 14687 14683 14670 14688 14690
+ 14546 1
+ 4174 3070
= 14692 14693
+ 14481 5
+ 14695 1
= 14696 14675
all 14697
spec 23 4108 2012
spec 14698 394 14699
spec 14694 51 14700
subst 14669 14684 14671 14691 14701
subst 14669 14671 14544 14682 14702
s 14543
= 1 14668
+ 14543 0
s 14706
+ 14546 0
s 14708
= 14709 208
add0 14543
law 14711
refl 14707
law 14713
subst 14710 14706 14543 14712 14714
addS 14543 0
law 14716
subst 14669 14707 14704 14715 14717
refl 14667
law 14719
subst 14705 14667 14704 14718 14720
= 10798 208
= 10797 1
* 9044 394
* 14670 542
= 14725 1
+ 394 4108
spec 6425 4108 6426
+ 1014 4108
+ 847 4174
+ 1 4174
= 14730 14731
spec 56 394 2012
refl 14729
law 14734
subst 14732 1014 394 14733 14735
* 14670 1
+ 55 1588
= 14737 14738
spec 9070 142 9071
spec 14739 394 14740
subst 14726 14729 14727 14736 14741
subst 14726 14727 14543 14728 14742
= 10797 5957
= 593 1
spec 6064 51 6065
= 1 14683
= 14683 1
+ 394 0
s 14749
= 14750 208
add0 142
law 14752
refl 9082
law 14754
subst 14751 9081 142 14753 14755
addS 142 0
law 14757
subst 14748 9082 591 14756 14758
refl 9078
law 14760
subst 14747 9078 591 14759 14761
subst 14745 9078 9044 14746 14762
refl 10765
law 14764
subst 14744 591 9044 14763 14765
subst 14723 14724 14543 14743 14766
refl 10766
law 14768
subst 14722 10765 14543 14767 14769
subst 14666 14704 14667 14721 14770
subst 14666 14667 14544 14703 14771
refl 14663
law 14773
subst 14665 10766 14544 14772 14774
= 14406 10803
refl 14402
law 14777
subst 14776 8 13 6791 14778
subst 14542 14663 14545 14775 14779
subst 14542 14545 14441 14662 14780
refl 14403
law 14782
subst 14541 14402 14441 14781 14783
subst 14436 14442 14434 14540 14784
subst 14435 14403 14434 14785 14783
+ 14431 14551
+ 5930 142
+ 14444 14788
+ 17 14789
+ 14790 14554
= 14791 1
+ 4344 14430
+ 14426 14793
+ 1 14794
+ 5 14795
+ 6072 14789
+ 14443 14797
+ 5 14798
+ 17 14799
= 14800 1
+ 5 14794
+ 1 14802
+ 17 14798
+ 5 14804
= 14805 8
= 14804 1
+ 5 14793
+ 14426 14808
+ 17 14797
+ 14443 14810
= 14811 14462
+ 17 14469
+ 6072 25
= 14813 14814
spec 9667 4344 9668
spec 14815 14430 14816
refl 14809
law 14818
subst 14812 14808 14432 14817 14819
+ 17 14462
+ 14443 25
= 14821 14822
spec 9667 14426 9668
spec 14823 14793 14824
subst 14807 14809 14433 14820 14825
refl 14803
law 14827
subst 14806 14802 14433 14826 14828
spec 9667 1 9668
spec 32 14794 14830
subst 14801 14803 14434 14829 14831
+ 14430 14551
+ 5 14833
+ 14789 14554
+ 17 14835
= 14836 25
= 14835 1
+ 4344 14429
+ 14426 14839
+ 1 14840
+ 14427 14841
+ 6072 14788
+ 14443 14843
+ 5 14844
+ 14444 14845
= 14846 1
+ 14427 14840
+ 1 14848
+ 14444 14844
+ 5 14850
= 14851 8
= 14850 1
+ 14427 14839
+ 14426 14854
+ 14444 14843
+ 14443 14856
= 14857 14462
+ 14444 14469
+ 14444 1
+ 6072 14860
= 14859 14861
+ 14482 1
+ 5 14863
= 14485 14864
all 14865
spec 34 14427 2012
spec 14866 4344 14867
spec 14862 14429 14868
refl 14855
law 14870
subst 14858 14854 14793 14869 14871
+ 14444 14462
+ 14443 14860
= 14873 14874
spec 14866 14426 14867
spec 14875 14839 14876
subst 14853 14855 14794 14872 14877
refl 14849
law 14879
subst 14852 14848 14794 14878 14880
+ 14444 8
+ 5 14860
= 14882 14883
spec 14866 1 14867
spec 14884 14840 14885
subst 14847 14849 14795 14881 14886
+ 14429 14551
+ 14427 14888
+ 14788 14554
+ 14444 14890
= 14891 14860
= 14890 1
+ 4344 127
+ 14426 14894
+ 1 14895
+ 14428 14896
+ 6072 142
+ 14443 14898
+ 5 14899
+ 5930 14900
= 14901 1
+ 14428 14895
+ 1 14903
+ 5930 14899
+ 5 14905
= 14906 8
= 14905 1
+ 14428 14894
+ 14426 14909
+ 5930 14898
+ 14443 14911
= 14912 14462
+ 5930 14469
+ 6072 14478
= 14914 14915
+ 6000 8
+ 6000 1
+ 5 14918
= 14917 14919
all 14920
spec 34 14428 2012
spec 14921 4344 14922
spec 14916 127 14923
refl 14910
law 14925
subst 14913 14909 14839 14924 14926
+ 5930 14462
+ 14443 14478
= 14928 14929
spec 14921 14426 14922
spec 14930 14894 14931
subst 14908 14910 14840 14927 14932
refl 14904
law 14934
subst 14907 14903 14840 14933 14935
+ 5930 8
+ 5 14478
= 14937 14938
spec 14921 1 14922
spec 14939 14895 14940
subst 14902 14904 14841 14936 14941
+ 127 14551
+ 14428 14943
+ 142 14554
+ 5930 14945
= 14946 14478
= 14945 1
+ 127 14550
+ 1 14949
+ 142 14553
+ 5 14951
= 14952 8
= 14951 1
+ 127 4344
+ 14426 14955
+ 142 6072
+ 14443 14957
= 14958 14462
spec 5939 4344 5940
refl 14956
law 14961
subst 14959 14955 14894 14960 14962
+ 142 14462
+ 14443 143
= 14964 14965
+ 394 8
+ 5 3059
= 14967 14968
all 14969
spec 34 127 2012
spec 14970 14426 14971
spec 14966 4344 14972
subst 14954 14956 14895 14963 14973
refl 14950
law 14975
subst 14953 14949 14895 14974 14976
+ 142 8
+ 5 143
= 14978 14979
spec 14970 1 14971
spec 14980 14550 14981
subst 14948 14950 14896 14977 14982
refl 14944
law 14984
subst 14947 14943 14896 14983 14985
+ 14788 1
+ 5930 143
= 14987 14988
+ 6000 5
+ 14990 1
= 14991 14917
all 14992
spec 23 14428 2012
spec 14993 127 14994
spec 14989 14551 14995
subst 14893 14944 14897 14986 14996
subst 14893 14897 14841 14942 14997
refl 14889
law 14999
subst 14892 14888 14841 14998 15000
+ 14789 1
+ 14444 14987
= 15002 15003
spec 14487 14429 14488
spec 15004 14551 15005
subst 14838 14889 14842 15001 15006
subst 14838 14842 14795 14887 15007
refl 14834
law 15009
subst 14837 14833 14795 15008 15010
+ 14790 1
+ 17 15002
= 15012 15013
spec 9682 14430 9683
spec 15014 14551 15015
subst 14792 14834 14796 15011 15016
subst 14792 14796 14434 14832 15017
+ 14431 13291
+ 14790 14418
= 15020 15012
= 14418 1
* 14544 1
* 14547 5
= 15024 1
* 14543 1
+ 55 15026
* 14546 5
+ 8714 15028
= 15029 1
+ 1 15026
+ 5 15028
= 15032 8
= 15028 1
+ 4393 1588
* 4174 5
+ 15036 4187
= 15037 1
+ 14426 1588
+ 14443 4187
= 15040 14462
= 2973 5957
spec 66 394 2012
spec 15042 1 15043
refl 15039
law 15045
subst 15041 1588 4344 15044 15046
= 15037 7090
= 15036 1
* 142 4344
* 394 6072
= 15051 1
* 2501 394
* 14428 1
* 5 1588
= 15054 15055
spec 85 142 4462
spec 15056 394 15057
* 1620 394
* 1586 542
= 15060 5957
spec 4345 1 4346
refl 15059
law 15063
subst 15061 1620 2501 15062 15064
= 1 15060
spec 9920 1 9921
spec 4378 394 15067
subst 15066 15059 15050 15068 15064
subst 15052 15059 15053 15065 15069
subst 15052 15053 14426 15058 15070
* 394 4187
= 15072 1588
refl 4394
law 15074
subst 15073 1588 4344 15044 15075
* 4174 1
* 394 2973
= 15077 15078
spec 9920 394 9921
spec 15079 1 15080
subst 15049 4394 15050 15076 15081
subst 15049 15050 14426 15071 15082
refl 15035
law 15084
subst 15048 4393 14426 15083 15085
subst 15038 15039 14550 15047 15086
* 14546 1
+ 15077 2973
= 15088 15089
* 14695 1
* 14481 1
+ 15092 59
= 15091 15093
all 15094
spec 80 4108 2012
spec 15095 394 15096
spec 15090 1 15097
subst 15034 15035 14550 15087 15098
refl 15031
law 15100
subst 15033 15026 14550 15099 15101
+ 1 15028
= 15029 15103
refl 15027
law 15105
subst 15104 55 1 8767 15106
subst 15030 15031 14551 15102 15107
* 14547 1
+ 55 15088
= 15109 15110
spec 9070 14543 9071
spec 15111 1 15112
subst 15025 15027 14551 15108 15113
= 14418 64
subst 15115 10766 14544 14772 14421
subst 15022 15023 14551 15114 15116
refl 15019
law 15118
subst 15021 13291 14551 15117 15119
+ 1 14418
= 14424 15121
= 14415 1
= 14415 5938
= 14414 1
= 14414 70
refl 14409
law 15127
subst 15126 10766 14544 14772 15128
subst 15125 14577 14438 14620 15129
refl 14410
law 15131
subst 15124 14409 14438 15130 15132
subst 15123 14465 14431 14499 15133
+ 14410 13291
refl 15135
law 15136
subst 15122 14410 14431 15134 15137
subst 14425 15019 14787 15120 15138
subst 14425 14787 14434 15018 15139
subst 14425 14434 14403 14786 15140
subst 14417 13291 17 14423 15141
subst 14408 14410 542 14413 15142
mp 14404 14405 15143
intro 15144
mp 14401 2012 15145
intro 15146
gen 15147
mp 14395 2012 15148
intro 15149
dne 15150
mp 14392 2012 15151
intro 15152
gen 15153
mp 495 14387 15154
intro 15155
dne 15156
mp 509 14381 15157
intro 15158
intro 15159
intro 15160
gen 15161
gen 15162
gen 15163
gen 15164
gen 15165
mp 519 14374 15166
intro 15167
* 696 752
+ 127 15169
= 15170 1
* 1 2499
* 17 8081
* 1 15173
+ 17 929
+ 5 15175
+ 15174 15176
+ 4446 15177
+ 15172 15178
+ 64 15179
* 5 752
+ 15181 127
* 15182 591
+ 15183 17
= 1 15184
= 15184 1
+ 15174 15175
+ 4446 15187
+ 15172 15188
+ 64 15189
+ 15190 5
* 5 945
* 127 8127
* 5 15193
+ 127 2497
+ 15194 15195
+ 4349 15196
+ 15192 15197
+ 1069 15198
+ 15199 17
= 15200 1
+ 15189 5
+ 64 15202
+ 15198 17
+ 1069 15204
+ 1069 1
= 15205 15206
= 15204 1
+ 15188 5
+ 15172 15209
+ 15197 17
+ 15192 15211
+ 15192 1
= 15212 15213
= 15211 1
+ 15187 5
+ 4446 15216
+ 15196 17
+ 4349 15218
+ 4349 1
= 15219 15220
= 15218 1
+ 15175 5
+ 15174 15223
+ 15195 17
+ 15194 15225
+ 15194 1
= 15226 15227
= 15225 1
+ 5 929
+ 17 15230
+ 127 25
+ 17 128
= 15232 15233
all 14980
spec 34 17 2012
spec 15235 5 15236
spec 15234 929 15237
+ 929 5
+ 17 15239
+ 2497 17
+ 127 15241
= 15242 128
+ 2497 1
+ 1 2497
= 15244 15245
spec 15 929 2012
spec 15246 5 15247
refl 15240
law 15249
subst 15243 15239 15230 15248 15250
+ 15195 1
+ 127 15244
= 15252 15253
= 6830 14978
all 15255
spec 23 17 2012
spec 15256 929 15257
spec 15254 5 15258
subst 15229 15240 15231 15251 15259
subst 15229 15231 15176 15238 15260
refl 15224
law 15262
subst 15228 15223 15176 15261 15263
+ 15196 1
+ 15194 15252
= 15265 15266
* 142 8227
* 17 15268
+ 15269 5
+ 15270 1
+ 15269 8
= 15271 15272
all 15273
spec 23 15174 2012
spec 15274 15175 15275
spec 15267 5 15276
subst 15222 15224 15177 15264 15277
refl 15217
law 15279
subst 15221 15216 15177 15278 15280
+ 15197 1
+ 4349 15265
= 15282 15283
* 17 4108
+ 15285 5
+ 15286 1
+ 15285 8
= 15287 15288
all 15289
spec 23 4446 2012
spec 15290 15187 15291
spec 15284 5 15292
subst 15215 15217 15178 15281 15293
refl 15210
law 15295
subst 15214 15209 15178 15294 15296
+ 15198 1
+ 15192 15282
= 15298 15299
* 17 4024
+ 15301 5
+ 15302 1
+ 15301 8
= 15303 15304
all 15305
spec 23 15172 2012
spec 15306 15188 15307
spec 15300 5 15308
subst 15208 15210 15179 15297 15309
refl 15203
law 15311
subst 15207 15202 15179 15310 15312
+ 15199 1
+ 1069 15298
= 15314 15315
+ 15239 1
+ 929 8
= 15317 15318
all 15319
spec 23 64 2012
spec 15320 15189 15321
spec 15316 5 15322
subst 15201 15203 15180 15313 15323
= 15184 42
= 15183 1
+ 4446 17
+ 64 15327
* 15328 9042
+ 4349 127
+ 1069 15330
* 15331 9044
= 15332 1
+ 64 15172
+ 15334 15188
+ 1069 15192
+ 15336 1
+ 1069 15213
= 15337 15338
spec 15320 15172 15321
spec 15339 15188 15340
* 64 9042
* 15327 9042
+ 15342 15343
* 1069 9044
* 15330 9044
+ 15345 15346
= 15347 1
+ 15334 15343
+ 15336 15346
= 15350 15337
= 15346 1
+ 4446 15174
+ 15353 15175
+ 4349 15194
+ 15355 1
+ 4349 15227
= 15356 15357
spec 15290 15174 15291
spec 15358 15175 15359
* 4446 9042
* 17 9042
+ 15361 15362
* 4349 9044
* 127 9044
+ 15364 15365
= 15366 1
+ 15353 15362
+ 15355 15365
= 15369 15356
= 15365 1
+ 3874 929
* 127 51
+ 15373 2497
= 15374 15245
refl 15372
law 15376
subst 15375 3874 17 3875 15377
* 127 246
+ 15373 268
= 15379 15380
* 142 8
+ 761 1620
= 15382 15383
all 15384
spec 74 17 2012
spec 15385 51 15386
spec 15381 127 15387
subst 15371 15372 15175 15378 15388
refl 15368
law 15390
subst 15370 15362 15175 15389 15391
+ 1 15365
= 15366 15393
= 15364 1
* 4446 51
* 4446 127
+ 15396 15397
* 4349 51
* 4349 142
+ 15399 15400
= 15401 1
+ 4446 15397
+ 4349 15400
= 15404 15220
= 15400 1
* 929 127
* 1 15407
* 2497 142
* 5 15409
= 15410 59
spec 4514 127 4515
refl 15408
law 15413
subst 15411 15407 15173 15412 15414
* 4349 1
* 5 4512
= 15416 15417
spec 85 929 4462
spec 15418 127 15419
subst 15406 15408 15174 15415 15420
refl 15403
law 15422
subst 15405 15397 15174 15421 15423
+ 1 15400
= 15401 15425
spec 53 4446 2012
refl 15398
law 15428
subst 15426 15396 4446 15427 15429
subst 15402 15403 15353 15424 15430
* 4349 246
+ 15399 15416
= 15432 15433
* 15285 8
* 15285 5
* 15285 1
+ 15436 15437
= 15435 15438
all 15439
spec 74 4446 2012
spec 15440 51 15441
spec 15434 127 15442
subst 15395 15398 15353 15431 15443
refl 15363
law 15445
subst 15394 15361 15353 15444 15446
subst 15367 15368 15354 15392 15447
* 15330 1
+ 15416 268
= 15449 15450
* 15286 1
+ 15437 59
= 15452 15453
all 15454
spec 80 4446 2012
spec 15455 17 15456
spec 15451 9042 15457
subst 15352 15363 15354 15448 15458
subst 15352 15354 15188 15360 15459
refl 15349
law 15461
subst 15351 15343 15188 15460 15462
+ 1 15346
= 15347 15464
= 15345 1
* 64 51
* 64 127
+ 15467 15468
* 1069 51
* 1069 142
+ 15470 15471
= 15472 1
+ 64 15468
+ 1069 15471
= 15475 15206
* 1069 1
* 5 70
= 15477 15478
spec 85 5 4462
spec 15479 127 15480
refl 15474
law 15482
subst 15476 15468 15172 15481 15483
+ 1 15471
= 15472 15485
spec 53 64 2012
refl 15469
law 15488
subst 15486 15467 64 15487 15489
subst 15473 15474 15334 15484 15490
* 1069 246
+ 15470 15477
= 15492 15493
* 929 8
* 929 5
+ 15496 4484
= 15495 15497
all 15498
spec 74 64 2012
spec 15499 51 15500
spec 15494 127 15501
subst 15466 15469 15334 15491 15502
refl 15344
law 15504
subst 15465 15342 15334 15503 15505
subst 15348 15349 15335 15463 15506
* 15331 1
+ 15477 15449
= 15508 15509
* 15239 1
+ 4484 59
= 15511 15512
all 15513
spec 80 64 2012
spec 15514 15327 15515
spec 15510 9042 15516
subst 15333 15344 15335 15507 15517
subst 15333 15335 15190 15341 15518
* 15328 313
* 15331 591
= 15521 15508
refl 15520
law 15523
subst 15522 313 9042 9093 15524
* 1 591
= 15183 15526
= 15182 1
+ 64 4446
+ 15529 17
+ 1069 4349
+ 15531 1
+ 1069 15220
= 15532 15533
spec 15320 4446 15321
spec 15534 17 15535
= 15182 2135
= 15181 1
* 1 15230
* 5 25
+ 1069 59
= 15540 15541
spec 73 5 9375
spec 15542 929 15543
= 15181 59
= 752 1
= 752 42
refl 475
law 15548
subst 15547 378 929 2507 15549
subst 15546 15239 15230 15248 15550
refl 478
law 15552
subst 15545 475 15230 15551 15553
subst 15538 15539 15529 15544 15554
refl 479
law 15556
subst 15537 478 15529 15555 15557
subst 15528 15530 15328 15536 15558
refl 480
law 15560
subst 15527 479 15328 15559 15561
subst 15326 15520 15329 15525 15562
subst 15326 15329 15190 15519 15563
refl 481
law 15565
subst 15325 480 15190 15564 15566
subst 15186 15191 15180 15324 15567
subst 15185 481 15180 15568 15566
+ 15174 15230
+ 4446 15570
+ 15172 15571
+ 64 15572
+ 17 15573
+ 17 2497
+ 15194 15575
+ 4349 15576
+ 15192 15577
+ 1069 15578
+ 127 15579
= 15580 1
+ 17 15572
+ 64 15582
+ 127 15578
+ 1069 15584
= 15585 15206
= 15584 1
+ 17 15571
+ 15172 15588
+ 127 15577
+ 15192 15590
= 15591 15213
= 15590 1
+ 17 15570
+ 4446 15594
+ 127 15576
+ 4349 15596
= 15597 15220
= 15596 1
+ 15174 15231
+ 127 15575
+ 15194 15601
= 15602 15227
refl 15600
law 15604
subst 15603 15231 15176 15238 15605
+ 127 15227
+ 15194 128
= 15607 15608
spec 15235 15174 15236
spec 15609 15230 15610
subst 15599 15600 15177 15606 15611
refl 15595
law 15613
subst 15598 15594 15177 15612 15614
+ 127 15220
+ 4349 128
= 15616 15617
spec 15235 4446 15236
spec 15618 15570 15619
subst 15593 15595 15178 15615 15620
refl 15589
law 15622
subst 15592 15588 15178 15621 15623
+ 127 15213
+ 15192 128
= 15625 15626
spec 15235 15172 15236
spec 15627 15571 15628
subst 15587 15589 15179 15624 15629
refl 15583
law 15631
subst 15586 15582 15179 15630 15632
+ 127 15206
+ 1069 128
= 15634 15635
spec 15235 64 15236
spec 15636 15572 15637
subst 15581 15583 15180 15633 15638
= 15170 128
= 15169 1
+ 1 3839
+ 51 15642
* 15643 15230
+ 5 4066
+ 51 15645
* 15646 15575
= 15647 1
+ 15172 15353
+ 64 15649
+ 15230 15650
+ 15192 15355
+ 1069 15652
+ 15575 15653
= 15654 1
+ 15174 929
+ 4446 15656
+ 15172 15657
+ 64 15658
+ 5 15659
+ 15194 2497
+ 4349 15661
+ 15192 15662
+ 1069 15663
+ 17 15664
= 15665 1
+ 5 15658
+ 64 15667
+ 17 15663
+ 1069 15669
= 15670 15206
= 15669 1
+ 5 15657
+ 15172 15673
+ 17 15662
+ 15192 15675
= 15676 15213
= 15675 1
+ 5 15656
+ 4446 15679
+ 17 15661
+ 4349 15681
= 15682 15220
+ 17 15227
+ 15194 25
= 15684 15685
spec 9667 15174 9668
spec 15686 929 15687
refl 15680
law 15689
subst 15683 15679 15570 15688 15690
+ 17 15220
+ 4349 25
= 15692 15693
spec 9667 4446 9668
spec 15694 15656 15695
subst 15678 15680 15571 15691 15696
refl 15674
law 15698
subst 15677 15673 15571 15697 15699
+ 17 15213
+ 15192 25
= 15701 15702
spec 9667 15172 9668
spec 15703 15657 15704
subst 15672 15674 15572 15700 15705
refl 15668
law 15707
subst 15671 15667 15572 15706 15708
+ 17 15206
+ 1069 25
= 15710 15711
spec 9667 64 9668
spec 15712 15658 15713
subst 15666 15668 15573 15709 15714
+ 929 15650
+ 5 15716
+ 2497 15653
+ 17 15718
= 15719 25
= 15718 1
+ 929 15649
+ 64 15722
+ 2497 15652
+ 1069 15724
= 15725 15206
= 15724 1
+ 929 15353
+ 15172 15728
+ 2497 15355
+ 15192 15730
= 15731 15213
= 15730 1
+ 929 15174
+ 4446 15734
+ 2497 15194
+ 4349 15736
= 15737 15220
spec 15246 15174 15247
refl 15735
law 15740
subst 15738 15734 15656 15739 15741
+ 2497 15220
+ 4349 15244
= 15743 15744
+ 4108 8
+ 4108 1
+ 5 15747
= 15746 15748
all 15749
spec 34 929 2012
spec 15750 4446 15751
spec 15745 15174 15752
subst 15733 15735 15657 15742 15753
refl 15729
law 15755
subst 15732 15728 15657 15754 15756
+ 2497 15213
+ 15192 15244
= 15758 15759
spec 15750 15172 15751
spec 15760 15353 15761
subst 15727 15729 15658 15757 15762
refl 15723
law 15764
subst 15726 15722 15658 15763 15765
+ 2497 15206
+ 1069 15244
= 15767 15768
spec 15750 64 15751
spec 15769 15649 15770
subst 15721 15723 15659 15766 15771
refl 15717
law 15773
subst 15720 15716 15659 15772 15774
+ 15575 1
+ 17 15244
= 15776 15777
spec 9682 929 9683
spec 15778 15650 15779
subst 15655 15717 15660 15775 15780
subst 15655 15660 15573 15715 15781
* 51 15230
* 15642 15230
+ 15783 15784
* 51 15575
* 15645 15575
+ 15786 15787
= 15788 1
+ 15230 15784
+ 15575 15787
= 15791 15776
= 15787 1
+ 15172 15174
+ 15529 15794
+ 15192 15194
+ 15531 15796
= 15797 1
+ 4446 15794
+ 64 15799
+ 4349 15796
+ 1069 15801
= 15802 15206
+ 4349 15213
+ 15192 15220
= 15804 15805
+ 15285 1
+ 5 15807
= 15288 15808
all 15809
spec 34 4446 2012
spec 15810 15172 15811
spec 15806 15174 15812
refl 15800
law 15814
subst 15803 15799 15649 15813 15815
spec 15534 15794 15535
subst 15798 15800 15650 15816 15817
* 3839 15230
+ 15539 15819
* 5 15575
* 4066 15575
+ 15821 15822
= 15823 1
+ 15529 15819
+ 15531 15822
= 15826 15532
= 15822 1
* 3839 5
* 3839 929
+ 15829 15830
* 4066 17
* 4066 2497
+ 15832 15833
= 15834 1
+ 15172 15830
+ 15192 15833
= 15837 15213
= 15833 1
* 127 929
* 1 15840
* 142 2497
* 5 15842
= 15843 59
= 15842 1
* 378 127
* 751 142
= 15847 2501
refl 15846
law 15849
subst 15848 378 929 2507 15850
= 1 15847
* 142 268
= 4433 15853
spec 4379 17 4380
spec 15854 127 15855
subst 15852 15846 15840 15856 15850
subst 15845 15846 15407 15851 15857
subst 15845 15407 15173 15412 15858
refl 15841
law 15860
subst 15844 15840 15173 15859 15861
spec 4461 929 4463
subst 15839 15841 15174 15862 15863
refl 15836
law 15865
subst 15838 15830 15174 15864 15866
+ 1 15833
= 15834 15868
= 15832 1
* 1 163
* 5 161
= 15872 59
refl 15871
law 15874
subst 15873 163 2499 2504 15875
spec 4461 5 4463
subst 15870 15871 15172 15876 15877
refl 15831
law 15879
subst 15869 15829 15172 15878 15880
subst 15835 15836 15794 15867 15881
* 4066 25
+ 15832 4459
= 15883 15884
* 1787 8
* 1787 5
* 1787 1
+ 15887 15888
= 15886 15889
all 15890
spec 74 3839 2012
spec 15891 5 15892
spec 15885 929 15893
subst 15828 15831 15794 15882 15894
refl 15825
law 15896
subst 15827 15819 15794 15895 15897
+ 1 15822
= 15823 15899
refl 15820
law 15901
subst 15900 15539 15529 15544 15902
subst 15824 15825 15795 15898 15903
* 15645 1
+ 59 4459
= 15905 15906
spec 79 3839 14658
spec 15907 15230 15908
subst 15793 15820 15795 15904 15909
subst 15793 15795 15650 15818 15910
refl 15790
law 15912
subst 15792 15784 15650 15911 15913
+ 1 15787
= 15788 15915
= 15786 1
* 51 929
+ 8714 15918
* 51 2497
+ 2122 15920
= 15921 1
+ 5 15918
+ 17 15920
= 15924 25
spec 56 929 2012
refl 15923
law 15927
subst 15925 15918 929 15926 15928
+ 1 15920
= 15921 15930
refl 15919
law 15932
subst 15931 8714 5 9058 15933
subst 15922 15923 15230 15929 15934
* 51 25
+ 2122 55
= 15936 15937
spec 9405 5 9406
spec 15938 929 15939
subst 15917 15919 15230 15935 15940
refl 15785
law 15942
subst 15916 15783 15230 15941 15943
subst 15789 15790 15651 15914 15944
* 15646 1
+ 55 15905
= 15946 15947
spec 9070 15642 9071
spec 15948 15230 15949
subst 15648 15785 15651 15945 15950
subst 15648 15651 15573 15782 15951
* 15643 475
* 15646 752
= 15954 15946
refl 15953
law 15956
subst 15955 475 15230 15551 15957
* 1 752
= 15169 15959
= 696 1
+ 15642 51
+ 15645 51
= 15963 1
+ 51 3839
+ 1 15965
+ 5 246
= 15967 9346
spec 34 1 2012
spec 33 51 15969
spec 15968 3839 15970
+ 3839 51
+ 1 15972
+ 4066 51
+ 5 15974
= 15975 8
+ 4066 1
+ 1 4066
= 15977 15978
spec 15 3839 2012
spec 15979 51 15980
refl 15973
law 15982
subst 15976 15972 15965 15981 15983
+ 15645 1
+ 5 15977
= 15985 15986
spec 22 3839 14537
spec 15987 51 15988
subst 15964 15973 15966 15984 15989
subst 15964 15966 15643 15971 15990
s 15642
= 1 15963
+ 15642 0
s 15994
+ 15645 0
s 15996
= 15997 208
add0 15642
law 15999
refl 15995
law 16001
subst 15998 15994 15642 16000 16002
addS 15642 0
law 16004
subst 15964 15995 15992 16003 16005
refl 15962
law 16007
subst 15993 15962 15992 16006 16008
= 696 208
= 598 1
* 9042 1
* 9044 5
= 16013 1
+ 55 268
+ 8714 761
= 16016 1
+ 1 268
+ 5 761
= 16019 8
refl 16018
law 16021
subst 16020 268 3839 4468 16022
+ 1 761
= 16016 16024
refl 16015
law 16026
subst 16025 55 1 8767 16027
subst 16017 16018 15642 16023 16028
spec 9065 1 9072
subst 16014 16015 15642 16029 16030
= 598 64
refl 318
law 16033
subst 16032 313 9042 9093 16034
subst 16011 16012 15642 16031 16035
refl 474
law 16037
subst 16010 318 15642 16036 16038
subst 15961 15992 15962 16009 16039
subst 15961 15962 15643 15991 16040
refl 476
law 16042
subst 15960 474 15643 16041 16043
subst 15641 15953 15644 15958 16044
subst 15641 15644 15573 15952 16045
refl 477
law 16047
subst 15640 476 15573 16046 16048
subst 15171 15574 15180 15639 16049
subst 15171 15180 481 15569 16050
gen 16051
gen 16052
gen 16053
gen 16054
mp 486 15168 16055
intro 16056
imp 453 14000
all 16058
imp 16059 89
all 16060
imp 16061 89
imp 219 16062
all 16063
spec 16063 1 2012
mp 107 16065 8810
intro 16066
imp 317 14000
all 16068
imp 16069 89
all 16070
imp 16071 89
imp 409 16072
imp 16063 16073
all 16074
imp 2670 464
all 16076
imp 16077 89
all 16078
imp 16079 89
imp 112 16080
ind 16063
s 12073
* 16083 1
* 333 0
s 16085
= 16084 16086
imp 16087 89
all 16088
imp 16089 89
imp 2670 16090
all 16091
spec 16078 0 2012
imp 112 201
imp 10057 16094
spec 3513 0 3514
spec 16095 1 16096
mp 2670 16097 2012
mp 112 16098 5397
mp 195 9950 16099
intro 16100
dne 16101
intro 16102
gen 16103
mp 16092 16093 16104
intro 16105
intro 16106
mp 16081 16082 16107
spec 13250 5 13251
mp 117 16109 13253
mp 409 16110 2012
mp 219 2012 16111
* 10798 17
s 16113
= 14008 16114
imp 16115 89
all 16116
imp 16117 89
imp 2873 16118
all 16119
imp 16120 89
all 16121
imp 16122 89
* 414 5
= 16124 14187
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
* 544 5
= 16131 14198
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 786 16138
imp 8246 16139
imp 12874 16140
imp 2359 16141
imp 12068 3107
imp 259 16143
all 16144
* 715 5
s 14230
= 16146 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 409 16154
imp 4641 16155
imp 16145 16156
imp 4733 16157
all 16158
imp 393 3121
imp 259 16160
all 16161
* 2528 5
* 1043 1
s 16164
= 16163 16165
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 409 16172
imp 405 16173
imp 16162 16174
imp 4771 16175
all 16176
all 16177
spec 430 127 2012
spec 16178 17 16179
spec 16159 17 16180
spec 16142 5 16181
mp 389 16182 2012
mp 401 16183 2012
mp 2613 16184 2615
mp 5032 16185 2012
* 14316 17
s 16187
= 14342 16188
imp 16189 89
all 16190
imp 16191 89
imp 2949 16192
all 16193
imp 16194 89
all 16195
imp 16196 89
* 2877 1
* 13139 17
s 16199
= 16198 16200
imp 16201 89
all 16202
imp 16203 89
imp 3494 16204
all 16205
imp 16206 89
all 16207
imp 16208 89
* 142 16188
+ 16210 17
* 14316 16211
s 16212
= 14342 16213
imp 16214 89
all 16215
imp 16216 89
imp 2949 16217
all 16218
* 17 14187
+ 16220 1
spec 16207 16221 2012
* 2528 1
= 16223 5
imp 16224 89
all 16225
imp 16226 89
s 14418
* 14057 16228
* 127 16228
+ 16230 5
* 10798 16231
s 16232
= 1 16213
* 14316 1
s 16235
* 142 16236
+ 16237 1
* 14316 16238
s 16239
* 14318 16236
= 16240 16241
* 13139 1
s 16243
* 5 16244
+ 16245 1
* 13139 16246
s 16247
* 13139 5
s 16249
* 16250 16244
= 16248 16251
all 16252
spec 441 10798 2012
spec 16253 127 16254
spec 16242 5 16255
refl 16233
law 16257
subst 16234 16233 16229 16256 16258
imp 2305 89
* 14318 16188
= 14342 16261
imp 16262 89
all 16263
imp 16264 89
* 13139 394
s 16266
= 16223 16267
imp 16268 89
all 16269
imp 16270 89
* 16267 5
= 16223 16272
imp 16273 89
all 16274
imp 16275 89
imp 16271 16276
= 14275 17
imp 16278 89
all 16279
imp 16280 89
= 14275 69
imp 16282 89
all 16283
imp 16284 89
imp 16281 16285
all 16286
* 208 542
s 16288
spec 279 16289 2012
spec 16287 14057 16290
spec 16277 16228 16291
= 16198 16267
imp 16293 89
all 16294
imp 16295 89
imp 2363 16296
spec 16297 1 2012
spec 224 142 8468
spec 281 142 4651
mp 2949 16300 2012
mp 12336 16299 16301
mp 16260 16302 2012
mp 760 16298 16303
mp 14346 16292 16304
mp 16265 2012 16305
intro 16306
* 13139 127
s 16308
* 16267 16309
= 16198 16310
imp 16311 89
all 16312
imp 16313 89
subst 1205 1 142 2012 2054
* 2874 720
s 16316
* 16317 1
= 16318 5
imp 16319 89
all 16320
imp 16321 89
* 16228 14057
= 1 16261
* 14318 1
* 1 14318
= 16325 16326
spec 66 14057 2012
spec 16327 16228 16328
refl 16229
law 16330
subst 16324 16229 16323 16329 16331
* 593 549
s 16333
* 16334 1
= 16335 16188
imp 16336 89
all 16337
imp 16338 89
= 16318 16309
imp 16340 89
all 16341
imp 16342 89
* 16309 5
= 16318 16344
imp 16345 89
all 16346
imp 16347 89
imp 16343 16348
* 2950 896
s 16350
* 16351 1
= 16352 17
imp 16353 89
all 16354
imp 16355 89
= 16352 69
imp 16357 89
all 16358
imp 16359 89
imp 16356 16360
all 16361
* 591 542
s 16363
spec 279 16364 2012
spec 16362 16228 16365
spec 16349 14057 16366
* 16364 17
= 16368 16228
spec 16337 17 2012
mp 16369 16370 2012
intro 16371
mp 16339 16367 16372
subst 16322 16323 16229 16332 16373
subst 16314 142 1 16315 16374
mp 16265 2012 16375
intro 16376
mp 16260 16307 16377
intro 16378
dne 16379
subst 16227 16229 16233 16259 16380
intro 16381
gen 16382
mp 16219 16222 16383
intro 16384
mp 16209 2012 16385
intro 16386
gen 16387
mp 16127 2012 16388
intro 16389
dne 16390
mp 16197 2012 16391
intro 16392
gen 16393
mp 16130 16186 16394
intro 16395
dne 16396
mp 16123 2012 16397
intro 16398
gen 16399
mp 16061 16112 16400
intro 16401
dne 16402
intro 16403
intro 16404
gen 16405
mp 16075 16108 16406
mp 16064 16067 16407
intro 16408
intro 16409
gen 16410
gen 16411
mp 473 16057 16412
intro 16413
* 17 8863
+ 16415 5
* 127 16416
s 16417
= 16418 1
* 5 1361
* 1 16420
+ 3754 1069
+ 16421 16422
+ 51 16423
s 378
* 16425 8863
= 1 16426
= 16426 1
+ 51 1069
+ 51 3754
* 16429 16430
+ 51 929
* 16432 8897
= 16433 1
+ 16421 1069
+ 16430 16435
* 5 15173
+ 16437 929
+ 8897 16438
= 16439 1
+ 3754 16435
+ 51 16441
+ 2499 16438
+ 51 16443
= 16444 246
+ 16437 1
+ 2499 16446
+ 2499 1
+ 16437 16448
= 16447 16449
+ 945 8
+ 5 8901
= 16451 16452
all 16453
spec 34 3754 2012
spec 16454 16421 16455
spec 16450 1069 16456
refl 16442
law 16458
subst 16445 16441 16423 16457 16459
+ 8897 1
+ 51 16448
= 16461 16462
spec 9348 3754 9349
spec 16463 16435 16464
subst 16440 16442 16424 16460 16465
* 51 16430
* 1069 16430
+ 16467 16468
* 51 8897
* 929 8897
+ 16470 16471
= 16472 1
+ 16430 16468
+ 8897 16471
= 16475 16461
= 16471 1
+ 1069 16421
+ 1 929
= 930 16479
spec 15 1069 2012
spec 16480 16421 16481
* 1069 3754
+ 15470 16483
* 929 51
* 929 2499
+ 16485 16486
= 16487 1
+ 1069 16483
+ 929 16486
= 16490 930
= 16486 1
* 1 1361
* 5 16493
* 5 8081
* 17 16495
= 16496 1
* 64 1361
spec 15479 1361 15480
* 59 1361
* 69 8081
* 1 8081
= 16501 16502
refl 16500
law 16504
subst 16503 59 64 3757 16505
= 1 16501
spec 4364 1 4365
spec 84 1361 16508
subst 16507 16500 16494 16509 16505
subst 16497 16500 16498 16506 16510
subst 16497 16498 16421 16499 16511
* 17 3754
* 5 16513
* 127 2499
* 17 16515
= 16516 70
= 16515 1
* 3754 17
spec 4491 17 4492
* 70 17
* 163 127
= 16522 3839
refl 16521
law 16524
subst 16523 70 3754 3961 16525
= 1 16522
spec 4363 17 4502
subst 16527 16521 16513 16528 16525
subst 16518 16521 16519 16526 16529
subst 16518 16519 16493 16520 16530
refl 16514
law 16532
subst 16517 16513 16493 16531 16533
spec 6078 3754 6079
subst 16492 16514 16494 16534 16535
subst 16492 16494 16421 16512 16536
refl 16489
law 16538
subst 16491 16483 16421 16537 16539
+ 1 16486
= 16487 16541
spec 53 1069 2012
refl 16484
law 16544
subst 16542 15470 1069 16543 16545
subst 16488 16489 16478 16540 16546
* 929 246
+ 16485 4484
= 16548 16549
* 2497 8
+ 4351 4512
= 16551 16552
all 16553
spec 74 1069 2012
spec 16554 51 16555
spec 16550 3754 16556
subst 16477 16484 16478 16547 16557
subst 16477 16478 16435 16482 16558
refl 16474
law 16560
subst 16476 16468 16435 16559 16561
+ 1 16471
= 16472 16563
= 16470 1
* 51 3754
+ 1233 16566
* 51 2499
+ 1233 16568
= 16569 1
+ 51 16566
+ 51 16568
= 16572 246
spec 56 3754 2012
refl 16571
law 16575
subst 16573 16566 3754 16574 16576
+ 1 16568
= 16569 16578
refl 16567
law 16580
subst 16579 1233 51 9396 16581
subst 16570 16571 16430 16577 16582
spec 9401 3754 9407
subst 16565 16567 16430 16583 16584
refl 16469
law 16586
subst 16564 16467 16430 16585 16587
subst 16473 16474 16436 16562 16588
* 16432 1
+ 55 4484
= 16590 16591
spec 9070 1069 9071
spec 16592 16430 16593
subst 16434 16469 16436 16589 16594
subst 16434 16436 16424 16466 16595
* 16429 432
* 16432 8863
= 16598 16590
= 8863 1
+ 3754 51
+ 1 2499
= 16448 16602
spec 15 3754 2012
spec 16603 51 16604
s 3754
= 1 8900
= 8900 1
+ 3754 0
s 16609
= 8916 208
add0 3754
law 16612
refl 16610
law 16614
subst 16611 16609 3754 16613 16615
addS 3754 0
law 16617
subst 16608 16610 16606 16616 16618
refl 16601
law 16620
subst 16607 16601 16606 16619 16621
= 8863 208
refl 432
law 16624
subst 16623 70 3754 3961 16625
subst 16600 16606 16601 16622 16626
subst 16600 16601 16430 16605 16627
refl 16597
law 16629
subst 16599 432 16430 16628 16630
* 1 8863
= 16426 16632
= 16425 1
+ 1069 51
spec 16480 51 16481
+ 929 51
= 1 16637
= 16637 1
+ 1069 0
s 16640
+ 929 0
s 16642
= 16643 208
add0 1069
law 16645
refl 16641
law 16647
subst 16644 16640 1069 16646 16648
addS 1069 0
law 16650
subst 16639 16641 1070 16649 16651
refl 16635
law 16653
subst 16638 16635 1070 16652 16654
= 16425 208
refl 437
law 16657
subst 16656 69 1069 3842 16658
subst 16634 1070 16635 16655 16659
subst 16634 16635 16429 16636 16660
refl 438
law 16662
subst 16633 437 16429 16661 16663
subst 16428 16597 16431 16631 16664
subst 16428 16431 16424 16596 16665
subst 16427 438 16424 16666 16663
+ 16423 51
+ 2499 929
+ 16437 16669
+ 16670 51
= 16671 1
+ 51 16422
+ 16421 16673
+ 16437 246
+ 51 16446
= 16675 16676
* 17 15193
+ 16678 8
+ 16678 1
+ 5 16680
= 16679 16681
all 16682
spec 34 16421 2012
spec 16683 51 16684
spec 16677 16422 16685
+ 16422 51
+ 16421 16687
+ 16669 51
+ 16437 16689
= 16690 16446
= 16689 1
+ 3754 16429
+ 2499 246
= 16694 16462
spec 16454 51 16455
spec 16695 1069 16696
+ 3754 16635
+ 2499 16637
= 16699 16448
refl 16698
law 16701
subst 16700 16635 16429 16636 16702
+ 16669 1
+ 2499 930
= 16704 16705
+ 945 5
+ 16707 1
= 16708 16451
all 16709
spec 23 3754 2012
spec 16710 1069 16711
spec 16706 51 16712
subst 16692 16698 16693 16703 16713
subst 16692 16693 16673 16697 16714
refl 16688
law 16716
subst 16691 16687 16673 16715 16717
+ 16670 1
+ 16437 16704
= 16719 16720
+ 16678 5
+ 16722 1
= 16723 16679
all 16724
spec 23 16421 2012
spec 16725 16422 16726
spec 16721 51 16727
subst 16672 16688 16674 16718 16728
subst 16672 16674 16424 16686 16729
s 16423
= 1 16671
+ 16423 0
s 16733
+ 16670 0
s 16735
= 16736 208
add0 16423
law 16738
refl 16734
law 16740
subst 16737 16733 16423 16739 16741
addS 16423 0
law 16743
subst 16672 16734 16731 16742 16744
refl 16668
law 16746
subst 16732 16668 16731 16745 16747
= 16418 208
= 16417 1
* 1 1069
+ 16751 5
+ 1 16752
* 17 16753
* 5 929
+ 16755 17
+ 5 16756
* 127 16757
= 16758 1
* 17 16752
+ 70 16760
* 127 16756
+ 163 16762
= 16763 1
+ 3754 16760
+ 2499 16762
= 16766 16448
= 16762 1
* 17 16751
+ 16769 69
* 127 16755
+ 16771 378
= 16772 1
+ 16421 69
+ 16437 378
= 16775 16446
refl 16774
law 16777
subst 16776 69 1069 3842 16778
+ 1 378
= 16772 16780
= 16771 1
* 17 1069
* 1 16783
* 5 15840
= 16785 59
= 15840 1
* 1069 17
spec 6078 17 6079
* 69 17
= 15846 3839
refl 16790
law 16792
subst 16791 69 1069 3842 16793
= 1 15846
spec 6088 17 6089
subst 16795 16790 16783 16796 16793
subst 16787 16790 16788 16794 16797
subst 16787 16788 16420 16789 16798
refl 16784
law 16800
subst 16786 16783 16420 16799 16801
* 3754 1069
spec 4491 1069 4492
* 70 1069
* 163 929
= 16806 4446
refl 16805
law 16808
subst 16807 70 3754 3961 16809
= 1 16806
spec 4363 1069 4502
subst 16811 16805 16769 16812 16809
subst 16782 16805 16803 16810 16813
subst 16782 16803 16784 16804 16814
subst 16782 16784 16421 16802 16815
refl 16770
law 16817
subst 16781 16769 16421 16816 16818
subst 16773 16774 16435 16779 16819
+ 16755 1
* 127 16821
+ 16771 268
= 16822 16823
spec 15385 16751 15386
spec 16824 5 16825
subst 16768 16770 16435 16820 16826
refl 16765
law 16828
subst 16767 16760 16435 16827 16829
+ 1 16762
= 16763 16831
refl 16761
law 16833
subst 16832 70 3754 3961 16834
subst 16764 16765 16441 16830 16835
spec 15385 1 15386
spec 14601 16752 16837
subst 16759 16761 16441 16836 16838
subst 16759 16441 16423 16457 16839
= 16417 268
= 16416 1
+ 16752 1
+ 16756 5
= 16844 1
+ 16751 13
+ 16755 8
+ 5 16821
= 16847 16848
* 17 2497
+ 16850 8
+ 16850 1
+ 5 16852
= 16851 16853
all 16854
spec 34 16751 2012
spec 16855 1 16856
spec 16849 5 16857
+ 16751 8
+ 16755 18
= 16860 16821
refl 16859
law 16862
subst 16861 8 13 6791 16863
+ 16756 1
+ 16755 25
= 16865 16866
+ 16850 5
+ 16868 1
= 16869 16851
all 16870
spec 23 16751 2012
spec 16871 5 16872
spec 16867 1 16873
subst 16845 16859 16846 16864 16874
subst 16845 16846 16753 16858 16875
= 16416 13
= 16415 1
* 5 16430
* 17 8897
= 16880 1
+ 5 16751
spec 5072 16751 5073
* 5 3754
+ 9364 16884
* 17 2499
+ 3874 16886
= 16887 1
+ 5 16884
+ 17 16886
= 16890 25
= 16886 1
* 64 17
spec 15479 17 15480
* 59 17
* 69 127
= 16896 3839
refl 16895
law 16898
subst 16897 59 64 3757 16899
= 1 16896
spec 84 17 16508
subst 16901 16895 16884 16902 16899
subst 16892 16895 16893 16900 16903
subst 16892 16893 16751 16894 16904
refl 16889
law 16906
subst 16891 16884 16751 16905 16907
+ 1 16886
= 16887 16909
refl 16885
law 16911
subst 16910 9364 5 8064 16912
subst 16888 16889 16882 16908 16913
spec 14617 3754 14618
subst 16881 16885 16882 16914 16915
subst 16881 16882 16752 16883 16916
= 16415 70
refl 433
law 16919
subst 16918 432 16430 16628 16920
subst 16878 16879 16752 16917 16921
refl 434
law 16923
subst 16877 433 16752 16922 16924
subst 16842 16843 16753 16876 16925
refl 435
law 16927
subst 16841 434 16753 16926 16928
subst 16750 16754 16423 16840 16929
refl 436
law 16931
subst 16749 435 16423 16930 16932
subst 16419 16731 16668 16748 16933
subst 16419 16668 16424 16730 16934
subst 16419 16424 438 16667 16935
gen 16936
gen 16937
gen 16938
mp 442 16414 16939
intro 16940
* 878 5
* 16364 1
s 16943
= 16942 16944
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
= 58 394
imp 16952 89
all 16953
spec 12873 208 2012
spec 250 1 2012
mp 250 16955 16956
spec 4658 127 4659
+ 208 5
= 16959 17
spec 451 5 2012
+ 6 17
= 16962 1
+ 51 13
+ 183 5
= 1 16965
= 16965 1
+ 2131 5
= 16968 1
+ 51 18
= 16970 246
refl 9346
law 16972
subst 16971 8 13 6791 16973
spec 9783 1 9784
subst 16969 9346 16964 16974 16975
= 16965 13
refl 7
law 16978
subst 16977 6 9066 9837 16979
subst 16967 9345 16964 16976 16980
subst 16966 7 16964 16981 16979
+ 246 5
spec 9347 5 9350
= 16962 42
refl 16959
law 16986
subst 16985 208 246 8774 16987
subst 16963 16983 16964 16984 16988
subst 16963 16964 7 16982 16989
subst 16963 7 17 2012 16990
mp 16960 16961 16991
intro 16992
mp 453 16958 16993
mp 8146 16994 2012
mp 786 16957 16995
* 2573 5
s 16335
= 16997 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
* 878 1
* 877 877
* 877 17007
s 17008
= 17006 17009
imp 17010 89
all 17011
= 246 877
imp 17013 89
all 17014
imp 17015 89
spec 376 410 2012
= 246 598
imp 17018 89
all 17019
imp 17020 89
imp 259 17021
imp 12026 17022
spec 266 183 2012
spec 17023 394 17024
mp 12022 17025 14165
mp 4733 17026 2012
mp 17016 17017 17027
* 10783 5
s 16318
= 17029 17030
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
* 591 2572
* 8407 17038
+ 17039 5
* 2573 17040
= 17041 16998
imp 17042 89
all 17043
imp 17044 89
* 313 877
* 7352 17046
+ 17047 1
spec 17035 17048 2012
* 878 17048
* 16364 17047
s 17051
= 17050 17052
spec 17043 17047 2012
= 17041 1
* 878 17047
+ 17056 17006
* 2573 17039
+ 17058 16997
= 17059 1
+ 17056 17009
* 2572 2572
* 2572 17062
s 17063
+ 17058 17064
= 17065 1
* 543 17047
s 17067
+ 17056 17068
* 913 17039
s 17070
+ 17058 17071
= 17072 1
+ 878 543
* 17074 17047
s 17075
+ 2573 913
* 17077 17039
s 17078
* 1 17039
s 17080
= 17079 17081
= 1 16334
= 16334 1
+ 313 183
* 17085 542
s 17086
+ 591 313
* 17088 549
s 17089
= 17090 1
+ 877 543
s 17092
= 1 17077
+ 2573 1
+ 2572 1
s 17096
= 17095 17097
spec 11 877 2012
spec 17098 543 17099
refl 17074
law 17101
subst 17094 17074 17093 17100 17102
= 17090 208
* 17088 1
+ 601 318
= 17105 17106
+ 593 5
* 17108 1
+ 13452 59
= 17109 17110
all 17111
spec 80 313 2012
spec 17112 183 17113
spec 17107 542 17114
refl 17087
law 17116
subst 17104 17086 17092 17115 17117
subst 17091 17093 17074 17103 17118
s 5950
= 16334 17120
+ 313 17
s 17122
= 1 17088
addS 313 17
law 17125
refl 17085
law 17127
subst 17124 17085 17123 17126 17128
= 593 208
+ 591 127
= 1 17131
refl 17122
law 17133
subst 17132 17122 142 2012 17134
refl 591
law 17136
subst 17130 142 17122 17135 17137
subst 14745 17123 17085 17129 17138
refl 16364
law 17140
subst 17121 591 17085 17139 17141
subst 17084 17087 17074 17119 17142
subst 17083 16364 17074 17143 17141
refl 17076
law 17145
subst 17082 17074 16364 17144 17146
+ 17056 17067
s 17148
+ 17058 17070
s 17150
= 17151 208
= 1 17078
* 17077 1
* 2573 1
* 913 1
+ 17155 17156
= 17154 17157
+ 10783 5
* 17159 1
* 10783 1
+ 17161 59
= 17160 17162
all 17163
spec 80 878 2012
spec 17164 543 17165
spec 17158 17047 17166
refl 17075
law 17168
subst 17153 17075 17148 17167 17169
refl 17149
law 17171
subst 17152 17148 17075 17170 17172
addS 17056 17067
law 17174
subst 17073 17149 17076 17173 17175
subst 17073 17076 17052 17147 17176
+ 17058 208
= 17065 17178
= 1 17070
= 17070 1
* 183 7352
* 542 17046
* 17182 17183
* 549 17038
* 1 17185
= 17186 17063
* 313 8407
= 1 17188
= 17188 1
* 313 12085
* 591 8398
= 17192 601
refl 17191
law 17194
subst 17193 12085 542 2012 17195
+ 16755 2499
+ 1069 17197
+ 5 17198
= 1 17192
= 17192 1
+ 5 1069
* 9042 17202
* 9044 15175
= 17204 1
+ 17202 17197
+ 15175 1
+ 17 930
= 17207 17208
spec 9682 1069 9683
spec 17209 17197 17210
* 51 17202
* 127 17202
+ 17212 17213
* 51 15175
* 142 15175
+ 17215 17216
= 17217 1
+ 17202 17213
+ 15175 17216
= 17220 17207
= 17216 1
+ 2499 16755
spec 8903 16755 8904
* 127 1069
+ 163 17225
* 142 929
+ 161 17227
= 17228 1
+ 2499 17225
+ 945 17227
= 17231 8901
= 17227 1
* 5 378
* 17 751
= 17235 70
refl 17234
law 17237
subst 17236 378 929 2507 17238
* 2499 17
spec 4360 17 4366
* 163 17
* 161 127
= 17243 3839
refl 17242
law 17245
subst 17244 163 2499 2504 17246
= 1 17243
spec 4375 17 4381
subst 17248 17242 17225 17249 17246
subst 17233 17242 17240 17247 17250
subst 17233 17240 17234 17241 17251
subst 17233 17234 16755 17239 17252
refl 17230
law 17254
subst 17232 17225 16755 17253 17255
+ 1 17227
= 17228 17257
refl 17226
law 17259
subst 17258 163 2499 2504 17260
subst 17229 17230 17223 17256 17261
* 142 25
+ 161 1620
= 17263 17264
* 394 8
+ 1586 1588
= 17266 17267
all 17268
spec 74 127 2012
spec 17269 5 17270
spec 17265 1069 17271
subst 17222 17226 17223 17262 17272
subst 17222 17223 17197 17224 17273
refl 17219
law 17275
subst 17221 17213 17197 17274 17276
+ 1 17216
= 17217 17278
= 17215 1
* 51 1069
+ 8714 17281
+ 2122 15918
= 17283 1
+ 5 17281
+ 17 15918
= 17286 25
spec 56 1069 2012
refl 17285
law 17289
subst 17287 17281 1069 17288 17290
+ 1 15918
= 17283 17292
refl 17282
law 17294
subst 17293 8714 5 9058 17295
subst 17284 17285 17202 17291 17296
spec 15938 1069 15939
subst 17280 17282 17202 17297 17298
refl 17214
law 17300
subst 17279 17212 17202 17299 17301
subst 17218 17219 17206 17277 17302
spec 9065 17202 9072
subst 17205 17214 17206 17303 17304
subst 17205 17206 17199 17211 17305
* 9042 12085
* 9044 8398
= 17308 9063
= 8398 1
* 2131 5
* 9042 17
= 17312 1
+ 8714 69
+ 2122 378
= 17315 1
+ 5 69
+ 17 378
= 17318 25
refl 17317
law 17320
subst 17319 69 1069 3842 17321
= 17315 16780
refl 17314
law 17324
subst 17323 8714 5 9058 17325
subst 17316 17317 17202 17322 17326
= 16012 16015
spec 9070 17 9071
spec 17328 5 17329
subst 17313 17314 17202 17327 17330
= 8398 3754
refl 12085
law 17333
subst 17332 183 2131 2166 17334
subst 17310 17311 17202 17331 17335
refl 17307
law 17337
subst 17309 12085 17202 17336 17338
* 1 8398
= 17192 17340
subst 17341 313 9042 9093 17195
subst 17201 17307 17203 17339 17342
subst 17201 17203 17199 17306 17343
subst 17200 17191 17199 17344 17195
* 2131 9039
+ 17 945
* 9042 17347
= 17348 1
+ 1069 16755
+ 9039 17350
+ 929 16850
+ 17347 17352
= 17353 1
+ 2499 17350
+ 5 17355
+ 945 17352
+ 17 17357
= 17358 25
= 17357 1
+ 1069 17223
+ 945 16850
+ 929 17362
= 17363 930
refl 17361
law 17365
subst 17364 17223 17197 17224 17366
+ 945 930
+ 929 8901
= 17368 17369
+ 4024 8
+ 4024 1
+ 5 17372
= 17371 17373
all 17374
spec 34 2499 2012
spec 17375 1069 17376
spec 17370 16755 17377
subst 17360 17361 17198 17367 17378
refl 17356
law 17380
subst 17359 17355 17198 17379 17381
+ 17347 1
+ 17 8901
= 17383 17384
spec 9682 2499 9683
spec 17385 17350 17386
subst 17354 17356 17199 17382 17387
* 51 9039
* 17 9039
+ 17389 17390
* 51 17347
* 127 17347
+ 17392 17393
= 17394 1
+ 9039 17390
+ 17347 17393
= 17397 17383
= 17393 1
+ 69 16886
* 127 945
+ 378 17401
= 17402 1
+ 1069 16886
+ 929 17401
= 17405 930
= 17401 1
* 1069 127
spec 6078 127 6079
* 378 142
= 17410 2501
refl 16896
law 17412
subst 17411 69 1069 3842 17413
= 1 17410
spec 6088 127 6089
subst 17415 16896 16886 17416 17413
subst 17407 16896 17408 17414 17417
subst 17407 17408 16755 17409 17418
refl 17404
law 17420
subst 17406 16886 16755 17419 17421
+ 1 17401
= 17402 17423
refl 17400
law 17425
subst 17424 69 1069 3842 17426
subst 17403 17404 17350 17422 17427
* 127 25
+ 378 268
= 17429 17430
spec 15385 5 15386
spec 17431 2499 17432
subst 17399 17400 17350 17428 17433
refl 17396
law 17435
subst 17398 17390 17350 17434 17436
+ 1 17393
= 17394 17438
= 17392 1
+ 8714 16568
* 51 945
+ 2122 17442
= 17443 1
+ 5 16568
+ 17 17442
= 17446 25
spec 56 2499 2012
refl 17445
law 17449
subst 17447 16568 2499 17448 17450
+ 1 17442
= 17443 17452
refl 17441
law 17454
subst 17453 8714 5 9058 17455
subst 17444 17445 9039 17451 17456
spec 15938 2499 15939
subst 17440 17441 9039 17457 17458
refl 17391
law 17460
subst 17439 17389 9039 17459 17461
subst 17395 17396 17351 17437 17462
spec 17328 9039 17329
subst 17349 17391 17351 17463 17464
subst 17349 17351 17199 17388 17465
* 2131 7352
* 9042 8407
= 17468 16012
refl 17467
law 17470
subst 17469 7352 9039 9097 17471
* 1 8407
= 17188 17473
refl 17182
law 17475
subst 17474 183 2131 2166 17476
subst 17190 17467 17346 17472 17477
subst 17190 17346 17199 17466 17478
subst 17190 17199 17191 17345 17479
subst 17190 17191 877 17196 17480
subst 17189 17182 877 17481 17476
* 2572 1
= 17483 17063
= 1 17185
= 17185 1
* 542 313
* 17487 877
* 549 591
* 17489 2572
* 1 2572
= 17490 17491
spec 5951 313 5952
refl 17488
law 17494
subst 17492 17487 877 17493 17495
= 1 17490
* 17489 1
* 549 601
= 17498 17499
spec 5979 313 5980
spec 17500 877 17501
subst 17497 17488 17183 17502 17495
subst 17486 17488 17007 17496 17503
refl 17183
law 17505
subst 17485 17183 17007 17504 17506
refl 17008
law 17508
subst 17484 17007 17183 17507 17509
subst 17187 877 17182 17482 17510
* 8407 1
* 913 17512
* 17188 3017
= 17513 17514
* 2897 59
* 598 3160
= 17516 17517
all 17518
* 7890 59
* 12299 70
= 17520 17521
all 17522
all 17523
spec 384 183 2012
spec 17524 542 17525
spec 17519 7352 17526
spec 17515 17046 17527
subst 17181 17184 17008 17511 17528
refl 17067
law 17530
subst 17180 17067 17008 17529 17531
refl 17061
law 17533
subst 17179 17008 17067 17532 17534
subst 17066 17069 17052 17177 17535
+ 17058 1
= 17059 17537
refl 17057
law 17539
subst 17538 17006 17009 2012 17540
subst 17060 17061 17052 17536 17541
+ 17039 1
* 2573 17543
+ 17058 17155
= 17544 17545
* 10783 8
+ 17029 17161
= 17547 17548
all 17549
spec 74 878 2012
spec 17550 17047 17551
spec 17546 1 17552
subst 17055 17057 17052 17542 17553
mp 17053 17054 17554
intro 17555
mp 17045 17049 17556
intro 17557
mp 17037 2012 17558
intro 17559
gen 17560
mp 17012 17028 17561
intro 17562
dne 17563
mp 17005 2012 17564
intro 17565
gen 17566
mp 16954 16996 17567
intro 17568
dne 17569
mp 16951 2012 17570
intro 17571
gen 17572
mp 408 2012 17573
intro 17574
dne 17575
intro 17576
intro 17577
intro 17578
intro 17579
gen 17580
gen 17581
gen 17582
gen 17583
mp 431 16941 17584
intro 17585
* 751 69
= 17587 1
* 127 83
* 127 69
* 142 17590
= 17591 1
* 127 15478
* 161 163
= 1 17594
spec 4375 70 4381
refl 380
law 17597
subst 17595 380 17593 17596 17598
= 17591 1620
= 17590 1
* 17 163
= 1 17602
= 17602 1
= 17602 70
refl 15478
law 17606
subst 17605 70 3754 3961 17607
subst 17604 16884 16751 16905 17608
subst 17603 15478 16751 17609 17607
* 17 64
= 17225 1
* 1 69
= 17234 59
refl 17613
law 17615
subst 17614 69 1069 3842 17616
* 3754 5
spec 4491 5 4492
* 70 5
= 17242 3754
refl 17620
law 17622
subst 17621 70 3754 3961 17623
= 1 17242
spec 4363 5 4502
subst 17625 17620 17611 17626 17623
subst 17612 17620 17618 17624 17627
subst 17612 17618 17613 17619 17628
subst 17612 17613 16751 17617 17629
= 17590 268
refl 83
law 17632
subst 17631 59 64 3757 17633
subst 17601 17611 16751 17630 17634
subst 17601 16751 15478 17610 17635
refl 17589
law 17637
subst 17600 83 15478 17636 17638
subst 17592 17593 380 17599 17639
spec 15854 59 15855
subst 17588 17589 380 17640 17641
gen 17642
gen 17643
gen 17644
gen 17645
mp 385 17586 17646
intro 17647
* 17 1361
s 17649
= 7339 17650
imp 17651 89
all 17652
imp 17653 89
s 59
* 6 17655
= 17656 371
spec 17652 17655 2012
s 64
* 208 17659
* 1 7872
s 17661
= 17660 17662
* 6 5
s 17664
* 9232 17665
= 17666 1
+ 7872 17661
+ 7872 17668
+ 7872 17669
+ 1 17670
+ 1 17671
+ 1 17672
+ 51 17673
+ 51 17674
* 208 8354
s 17676
* 6 1243
s 17678
= 1 17679
= 17679 1
+ 17674 51
+ 369 370
+ 369 17683
+ 369 17684
+ 5 17685
+ 5 17686
+ 5 17687
+ 51 17688
+ 17689 51
= 17690 1
+ 17673 51
+ 51 17692
+ 17688 51
+ 51 17694
= 17695 246
= 17694 1
+ 51 17672
+ 1 17698
spec 15968 17672 15970
+ 17672 51
+ 1 17701
+ 17687 51
+ 5 17703
= 17704 8
= 17703 1
+ 51 17671
+ 1 17707
spec 15968 17671 15970
+ 17671 51
+ 1 17710
+ 17686 51
+ 5 17712
= 17713 8
= 17712 1
+ 51 17670
+ 1 17716
spec 15968 17670 15970
+ 17670 51
+ 1 17719
+ 17685 51
+ 5 17721
= 17722 8
= 17721 1
+ 51 17669
+ 7872 17725
+ 369 246
= 17727 9469
spec 9460 51 9461
spec 17728 17669 17729
+ 17669 51
+ 7872 17731
+ 17684 51
+ 369 17733
= 17734 1249
= 17733 1
+ 51 17668
+ 7872 17737
spec 17728 17668 17729
+ 17668 51
+ 7872 17740
+ 17683 51
+ 369 17742
= 17743 1249
= 17742 1
+ 51 17661
+ 7872 17746
spec 17728 17661 17729
+ 17661 51
+ 7872 17749
+ 370 51
+ 369 17751
= 17752 1249
+ 370 1
+ 1 370
= 17754 17755
spec 15 17661 2012
spec 17756 51 17757
refl 17750
law 17759
subst 17753 17749 17746 17758 17760
+ 17683 1
+ 369 17754
= 17762 17763
+ 1361 5
+ 17765 1
= 17766 9457
all 17767
spec 23 7872 2012
spec 17768 17661 17769
spec 17764 51 17770
subst 17745 17750 17747 17761 17771
subst 17745 17747 17737 17748 17772
refl 17741
law 17774
subst 17744 17740 17737 17773 17775
+ 17684 1
+ 369 17762
= 17777 17778
spec 17768 17668 17769
spec 17779 51 17780
subst 17736 17741 17738 17776 17781
subst 17736 17738 17725 17739 17782
refl 17732
law 17784
subst 17735 17731 17725 17783 17785
+ 17685 1
+ 369 17777
= 17787 17788
spec 17768 17669 17769
spec 17789 51 17790
subst 17724 17732 17726 17786 17791
subst 17724 17726 17716 17730 17792
refl 17720
law 17794
subst 17723 17719 17716 17793 17795
+ 17686 1
+ 5 17787
= 17797 17798
spec 22 17670 14537
spec 17799 51 17800
subst 17715 17720 17717 17796 17801
subst 17715 17717 17707 17718 17802
refl 17711
law 17804
subst 17714 17710 17707 17803 17805
+ 17687 1
+ 5 17797
= 17807 17808
spec 22 17671 14537
spec 17809 51 17810
subst 17706 17711 17708 17806 17811
subst 17706 17708 17698 17709 17812
refl 17702
law 17814
subst 17705 17701 17698 17813 17815
+ 17688 1
+ 5 17807
= 17817 17818
spec 22 17672 14537
spec 17819 51 17820
subst 17697 17702 17699 17816 17821
subst 17697 17699 17674 17700 17822
refl 17693
law 17824
subst 17696 17692 17674 17823 17825
+ 17689 1
+ 51 17817
= 17827 17828
spec 9348 17673 9349
spec 17829 51 17830
subst 17691 17693 17675 17826 17831
s 17674
= 1 17690
+ 17674 0
s 17835
+ 17689 0
s 17837
= 17838 208
add0 17674
law 17840
refl 17836
law 17842
subst 17839 17835 17674 17841 17843
addS 17674 0
law 17845
subst 17691 17836 17833 17844 17846
refl 17682
law 17848
subst 17834 17682 17833 17847 17849
= 17679 208
= 17678 1
* 246 9339
+ 5 369
+ 5 17854
+ 51 17855
* 9066 17856
= 17857 1
+ 1 17669
+ 9339 17859
+ 5 17684
+ 17856 17861
= 17862 1
+ 9338 17859
+ 51 17864
+ 17855 17861
+ 51 17866
= 17867 246
= 17866 1
+ 9337 17859
+ 1 17870
+ 17854 17861
+ 5 17872
= 17873 8
= 17872 1
+ 7872 17859
+ 1 17876
+ 369 17861
+ 5 17878
= 17879 8
spec 9456 17669 9462
refl 17877
law 17882
subst 17880 17876 17671 17881 17883
+ 17854 1
= 17885 9455
spec 22 7872 14537
spec 17886 17859 17887
subst 17875 17877 17672 17884 17888
refl 17871
law 17890
subst 17874 17870 17672 17889 17891
+ 17855 1
+ 5 17885
= 17893 17894
spec 22 9337 14537
spec 17895 17859 17896
subst 17869 17871 17673 17892 17897
refl 17865
law 17899
subst 17868 17864 17673 17898 17900
+ 17856 1
+ 51 17893
= 17902 17903
spec 9348 9338 9349
spec 17904 17859 17905
subst 17863 17865 17674 17901 17906
* 51 9339
* 1 9339
+ 17908 17909
* 51 17856
* 5 17856
+ 17911 17912
= 17913 1
+ 9339 17909
+ 17856 17912
= 17916 17902
= 17912 1
* 1 9338
+ 52 17919
* 5 17855
+ 9364 17921
= 17922 1
+ 1 17919
+ 5 17921
= 17925 8
= 17921 1
* 1 9337
+ 7872 17928
* 5 17854
+ 369 17930
= 17931 1249
* 5 8
+ 369 59
= 17933 17934
spec 73 1 9375
spec 17935 7872 17936
refl 17929
law 17938
subst 17932 17928 17668 17937 17939
spec 17935 9337 17936
subst 17927 17929 17669 17940 17941
refl 17924
law 17943
subst 17926 17919 17669 17942 17944
+ 1 17921
= 17922 17946
refl 17920
law 17948
subst 17947 52 1 9368 17949
subst 17923 17924 17859 17945 17950
spec 9374 9338 9376
subst 17918 17920 17859 17951 17952
refl 17915
law 17954
subst 17917 17909 17859 17953 17955
+ 1 17912
= 17913 17957
= 17911 1
* 51 9338
+ 1233 17960
* 51 17855
+ 1233 17962
= 17963 1
+ 51 17960
+ 51 17962
= 17966 246
= 17962 1
* 51 9337
+ 55 17969
* 51 17854
+ 8714 17971
= 17972 1
+ 1 17969
+ 5 17971
= 17975 8
= 17971 1
* 51 7872
+ 55 17978
* 51 369
+ 8714 17980
= 17981 1
+ 1 17978
+ 5 17980
= 17984 8
spec 56 7872 2012
refl 17983
law 17987
subst 17985 17978 7872 17986 17988
+ 1 17980
= 17981 17990
refl 17979
law 17992
subst 17991 55 1 8767 17993
subst 17982 17983 9337 17989 17994
spec 9405 1 9406
spec 9404 7872 17996
subst 17977 17979 9337 17995 17997
refl 17974
law 17999
subst 17976 17969 9337 17998 18000
+ 1 17971
= 17972 18002
refl 17970
law 18004
subst 18003 55 1 8767 18005
subst 17973 17974 9338 18001 18006
spec 9404 9337 17996
subst 17968 17970 9338 18007 18008
refl 17965
law 18010
subst 17967 17960 9338 18009 18011
+ 1 17962
= 17963 18013
refl 17961
law 18015
subst 18014 1233 51 9396 18016
subst 17964 17965 9339 18012 18017
spec 9401 9338 9407
subst 17959 17961 9339 18018 18019
refl 17910
law 18021
subst 17958 17908 9339 18020 18022
subst 17914 17915 17860 17956 18023
spec 9069 9339 9414
subst 17858 17910 17860 18024 18025
subst 17858 17860 17674 17907 18026
* 246 8354
* 9066 1243
= 18029 9067
refl 18028
law 18031
subst 18030 8354 9339 9430 18032
* 1 1243
= 17678 18034
refl 17676
law 18036
subst 18035 208 246 8774 18037
subst 17852 18028 17853 18033 18038
subst 17852 17853 17674 18027 18039
refl 17677
law 18041
subst 17851 17676 17674 18040 18042
subst 17681 17833 17682 17850 18043
subst 17681 17682 17675 17832 18044
subst 17680 17677 17675 18045 18042
+ 51 246
+ 51 9337
* 18047 18048
+ 51 9066
+ 51 17854
* 18050 18051
= 18052 1
+ 1 17859
+ 51 18054
+ 18048 18055
+ 5 17861
+ 51 18057
+ 18051 18058
= 18059 1
+ 9337 18055
+ 51 18061
+ 17854 18058
+ 51 18063
= 18064 246
= 18063 1
+ 7872 18055
+ 1 18067
+ 369 18058
+ 5 18069
= 18070 8
= 18069 1
+ 7872 18054
+ 51 18073
+ 369 18057
+ 51 18075
= 18076 246
= 18075 1
spec 9456 17859 9462
subst 18078 17877 17672 17884 18079
refl 18074
law 18081
subst 18077 18073 17672 18080 18082
spec 17728 18054 17729
subst 18072 18074 17698 18083 18084
refl 18068
law 18086
subst 18071 18067 17698 18085 18087
spec 17886 18055 17887
subst 18066 18068 17699 18088 18089
subst 18066 17699 17674 17700 18090
refl 18062
law 18092
subst 18065 18061 17674 18091 18093
+ 18051 1
+ 51 17885
= 18095 18096
spec 9348 9337 9349
spec 18097 18055 18098
subst 18060 18062 17675 18094 18099
* 51 18048
* 246 18048
+ 18101 18102
* 51 18051
* 9066 18051
+ 18104 18105
= 18106 1
+ 18048 18102
+ 18051 18105
= 18109 18095
= 18105 1
+ 1 17668
+ 18048 18112
+ 5 17683
+ 18051 18114
= 18115 1
+ 9337 18112
+ 51 18117
+ 17854 18114
+ 51 18119
= 18120 246
= 18119 1
+ 7872 18112
+ 1 18123
+ 369 18114
+ 5 18125
= 18126 8
spec 9456 17668 9462
refl 18124
law 18129
subst 18127 18123 17859 18128 18130
spec 17886 18112 17887
subst 18122 18124 18054 18131 18132
refl 18118
law 18134
subst 18121 18117 18054 18133 18135
spec 18097 18112 18098
subst 18116 18118 18055 18136 18137
* 1 18048
+ 18101 18139
* 5 18051
+ 18104 18141
= 18142 1
+ 18048 18139
+ 18051 18141
= 18145 18095
= 18141 1
+ 52 17928
+ 9364 17930
= 18149 1
+ 1 17928
+ 5 17930
= 18152 8
refl 18151
law 18154
subst 18153 17928 17668 17937 18155
+ 1 17930
= 18149 18157
refl 18148
law 18159
subst 18158 52 1 9368 18160
subst 18150 18151 18112 18156 18161
spec 9374 9337 9376
subst 18147 18148 18112 18162 18163
refl 18144
law 18165
subst 18146 18139 18112 18164 18166
+ 1 18141
= 18142 18168
= 18104 1
+ 1233 17969
+ 1233 17971
= 18172 1
+ 51 17969
+ 51 17971
= 18175 246
refl 18174
law 18177
subst 18176 17969 9337 17998 18178
= 18172 18002
refl 18171
law 18181
subst 18180 1233 51 9396 18182
subst 18173 18174 18048 18179 18183
spec 9401 9337 9407
subst 18170 18171 18048 18184 18185
refl 18140
law 18187
subst 18169 18101 18048 18186 18188
subst 18143 18144 18113 18167 18189
spec 9069 18048 9414
subst 18111 18140 18113 18190 18191
subst 18111 18113 18055 18138 18192
refl 18108
law 18194
subst 18110 18102 18055 18193 18195
+ 1 18105
= 18106 18197
refl 18103
law 18199
subst 18198 18101 18048 18186 18200
subst 18107 18108 18056 18196 18201
* 18050 1
+ 55 9067
= 18203 18204
spec 9070 246 9071
spec 18205 18048 18206
subst 18053 18103 18056 18202 18207
subst 18053 18056 17675 18100 18208
* 208 1
s 18210
* 18047 18211
* 18050 17665
= 18213 18203
= 17665 1
+ 9337 51
+ 17854 51
= 18217 1
+ 1 9432
spec 15968 7872 15970
+ 1 9477
+ 5 9479
= 18222 8
refl 18221
law 18224
subst 18223 9477 9432 9478 18225
spec 17886 51 17887
subst 18218 18221 18219 18226 18227
subst 18218 18219 18048 18220 18228
s 9337
= 1 18217
+ 9337 0
s 18232
+ 17854 0
s 18234
= 18235 208
add0 9337
law 18237
refl 18233
law 18239
subst 18236 18232 9337 18238 18240
addS 9337 0
law 18242
subst 18218 18233 18230 18241 18243
refl 18216
law 18245
subst 18231 18216 18230 18244 18246
= 17665 208
= 17664 1
* 246 1
* 9066 5
= 18251 1
+ 55 7872
+ 8714 369
= 18254 9366
refl 18253
law 18256
subst 18255 55 1 8767 18257
spec 9069 1 9414
subst 18252 18253 9337 18258 18259
= 17664 64
refl 18210
law 18262
subst 18261 208 246 8774 18263
subst 18249 18250 9337 18260 18264
refl 18211
law 18266
subst 18248 18210 9337 18265 18267
subst 18215 18230 18216 18247 18268
subst 18215 18216 18048 18229 18269
refl 18212
law 18271
subst 18214 18211 18048 18270 18272
* 1 17665
= 17666 18274
s 208
= 9232 1
+ 246 51
+ 9066 51
= 18279 1
+ 51 8745
+ 51 8748
= 18282 246
refl 18281
law 18284
subst 18283 8745 246 8747 18285
spec 9347 51 9350
subst 18280 18281 18047 18286 18287
s 246
= 1 18279
+ 246 0
s 18291
+ 9066 0
s 18293
= 18294 208
add0 246
law 18296
refl 18292
law 18298
subst 18295 18291 246 18297 18299
addS 246 0
law 18301
subst 18280 18292 18289 18300 18302
refl 18278
law 18304
subst 18290 18278 18289 18303 18305
= 9232 208
refl 18276
law 18308
subst 18307 208 246 8774 18309
subst 18277 18289 18278 18306 18310
subst 18277 18278 18047 18288 18311
* 18276 18211
refl 18313
law 18314
subst 18275 18276 18047 18312 18315
subst 17667 18212 18049 18273 18316
subst 17667 18049 17675 18209 18317
subst 17667 17675 17677 18046 18318
subst 17663 208 5 7334 18319
mp 17657 17658 18320
intro 18321
mp 17654 2012 18322
intro 18323
gen 18324
mp 211 7327 18325
intro 18326
dne 18327
intro 18328
gen 18329
mp 377 17648 18330
intro 18331
spec 213 1 2012
mp 207 18333 5466
intro 18334
gen 18335
mp 368 18332 18336
intro 18337
imp 346 89
all 18339
= 13271 17
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
imp 646 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
* 208 5
spec 330 18351 2012
spec 18350 17 18352
imp 654 89
all 18354
imp 18355 89
spec 18354 1 2012
imp 13278 654
* 411 1
+ 18359 5
= 18360 542
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
imp 1032 18365
imp 18366 89
imp 18367 1041
all 18368
= 339 549
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
imp 337 18374
imp 18375 89
= 549 348
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
imp 337 18381
imp 18382 89
imp 18376 18383
all 18384
all 18385
spec 359 127 2012
spec 18386 17 18387
spec 18369 5 18388
spec 18358 1 18389
mp 346 18390 2012
mp 355 18357 18391
intro 18392
mp 18356 2012 18393
intro 18394
gen 18395
mp 18340 18353 18396
intro 18397
dne 18398
gen 18399
gen 18400
gen 18401
mp 366 18338 18402
intro 18403
mp 345 2012 13401
intro 18405
dne 18406
mp 337 2012 18407
mp 343 2012 2012
intro 18409
intro 18410
mp 345 2012 18411
intro 18412
dne 18413
spec 494 1 2012
= 1 13414
subst 18416 339 142 2012 13422
subst 3573 339 348 13423 18417
mp 349 18415 18418
intro 18419
mp 496 2012 18420
intro 18421
gen 18422
mp 342 18414 18423
intro 18424
dne 18425
mp 352 18408 18426
intro 18427
intro 18428
gen 18429
gen 18430
gen 18431
gen 18432
mp 360 18404 18433
intro 18434
= 319 183
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 317 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 329 18445
all 18446
= 7340 0
imp 18448 89
all 18449
imp 18450 89
imp 18451 89
imp 7338 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
ind 329
+ 58 0
= 18459 0
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 250 18464
imp 18465 89
spec 18455 0 2012
mp 250 2012 16956
* 208 0
+ 18469 0
= 18470 0
spec 18461 0 2012
* 6 0
+ 18473 0
= 18474 1
mul0 208
law 18476
add0 18469
law 18478
subst 18475 18469 0 18477 18479
mp 18471 18472 18480
intro 18481
mp 18463 18468 18482
intro 18483
mp 18466 18467 18484
intro 18485
mp 18457 18458 18486
+ 601 5
= 18488 313
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
imp 2873 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
mp 323 2012 2012
intro 18499
intro 18500
mp 325 2012 18501
intro 18502
dne 18503
+ 13452 5
= 18505 591
imp 18506 89
all 18507
imp 18508 89
imp 18509 89
imp 2949 18510
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
= 6 313
imp 18516 89
= 9166 591
imp 18518 89
all 18519
imp 18520 89
+ 601 183
= 18522 313
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 18521 18527
imp 18528 89
spec 18513 6 2012
imp 9824 89
imp 18531 9262
imp 3510 18532
spec 225 6 2012
spec 18533 313 18534
mp 10029 18535 2012
mp 18517 18536 2012
mp 18521 2012 18537
+ 318 6
= 18539 183
spec 18524 1 2012
+ 598 183
= 18542 1
s 319
s 13444
= 18545 208
refl 18544
law 18547
subst 18546 319 17 2012 18548
addS 318 5
law 18550
subst 18543 18544 183 18549 18551
mp 18540 18541 18552
intro 18553
mp 18526 18538 18554
intro 18555
mp 18529 18530 18556
intro 18557
mp 18515 2012 18558
intro 18559
+ 601 0
= 18561 313
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
imp 12026 18566
imp 18567 89
spec 18513 0 2012
spec 250 127 2012
mp 12026 2012 18570
* 313 208
+ 18572 0
= 18573 183
spec 18563 208 2012
+ 13858 0
= 18576 1
+ 318 313
= 13704 1
+ 64 1
+ 64 183
= 18580 18581
= 1 591
= 1 183
refl 6
law 18585
subst 18584 6 313 2012 18586
refl 313
law 18588
subst 18583 313 6 18587 18589
+ 58 6
refl 18591
law 18592
subst 18582 6 313 18590 18593
subst 18579 18539 183 18552 18594
mulS 313 1
law 18596
add0 18572
law 18598
subst 18577 18572 18578 18597 18599
subst 18577 18578 183 18595 18600
mp 18574 18575 18601
intro 18602
mp 18565 18571 18603
intro 18604
mp 18568 18569 18605
intro 18606
mp 18515 2012 18607
intro 18608
mp 18517 18560 18609
intro 18610
dne 18611
mp 18515 2012 18612
intro 18613
gen 18614
mp 322 18504 18615
intro 18616
dne 18617
intro 18618
mp 325 2012 13595
intro 18620
dne 18621
mp 317 18619 18622
mp 18498 2012 18623
intro 18624
gen 18625
mp 328 2012 18626
intro 18627
dne 18628
intro 18629
gen 18630
mp 18447 18487 18631
gen 18632
mp 331 18435 18633
intro 18634
imp 9267 298
imp 259 18636
all 18637
imp 18638 302
imp 18639 89
imp 18640 89
imp 259 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 310 18646
all 18647
imp 1479 298
imp 259 18649
all 18650
imp 18651 215
imp 18652 89
imp 18653 89
imp 259 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
ind 310
= 59 183
imp 18661 89
all 18662
imp 18663 89
imp 1479 18664
imp 259 18665
all 18666
imp 117 89
imp 18667 18668
imp 18669 89
imp 18670 89
imp 250 18671
imp 18672 89
spec 18657 208 2012
= 246 0
imp 18675 89
all 18676
imp 18677 89
spec 196 0 2012
spec 2237 1 2238
spec 2236 0 18680
mp 259 18681 2012
mp 1479 18682 2012
mp 18678 18679 18683
intro 18684
dne 18685
intro 18686
intro 18687
gen 18688
mp 18667 2012 18689
mp 117 18690 13253
intro 18691
mp 18670 18468 18692
intro 18693
mp 18673 18674 18694
intro 18695
mp 18659 18660 18696
= 8 591
imp 18698 89
all 18699
imp 18700 89
imp 18701 298
imp 259 18702
all 18703
imp 18704 2058
imp 18705 89
imp 18706 89
imp 259 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
* 5 183
= 246 18713
imp 18714 89
all 18715
imp 18716 89
* 17 313
= 59 18718
imp 18719 89
all 18720
imp 18721 89
imp 9267 18722
imp 259 18723
all 18724
= 128 18713
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
imp 18725 18730
imp 18731 89
imp 18732 89
imp 18717 18733
imp 18734 89
spec 18710 9424 2012
spec 266 1 2012
spec 265 6 18737
mp 259 18738 2012
spec 250 5 2012
mp 7287 18739 18740
mp 18717 2012 18741
imp 18584 89
spec 3859 183 3861
imp 393 446
imp 259 18745
spec 18746 1 2012
mp 259 18747 2012
spec 281 17 4651
spec 224 183 8468
mp 9267 18750 2012
mp 18743 18751 2012
mp 317 18749 18752
mp 294 18748 18753
mp 298 18744 18754
mp 18722 2012 18755
intro 18756
= 64 18713
spec 18720 5 2012
= 3754 18718
subst 1205 1 183 2012 2054
* 1 313
= 318 18762
spec 66 183 2012
spec 18763 5 18764
subst 18760 183 1 18761 18765
mp 18758 18759 18766
intro 18767
mp 18722 2012 18768
intro 18769
mp 18743 18757 18770
intro 18771
dne 18772
intro 18773
intro 18774
gen 18775
mp 18725 2012 18776
= 8 18713
imp 18778 89
all 18779
imp 18780 89
spec 8539 1 8540
spec 14098 9424 18782
mp 136 18783 2012
spec 289 1 2012
spec 288 6 18785
mp 7287 18786 18740
mp 18781 18784 18787
mp 18729 18777 18788
intro 18789
mp 18732 18742 18790
intro 18791
mp 18735 18736 18792
intro 18793
intro 18794
mp 136 2012 2012
intro 18796
intro 18797
mp 303 2012 18798
intro 18799
dne 18800
mp 136 18795 18801
intro 18802
mp 301 2012 2012
intro 18804
intro 18805
mp 303 2012 18806
intro 18807
dne 18808
mp 301 18803 18809
intro 18810
mp 304 2012 2012
intro 18812
intro 18813
mp 306 2012 18814
intro 18815
dne 18816
mp 304 18811 18817
intro 18818
mp 306 2012 12745
intro 18820
dne 18821
mp 259 18819 18822
intro 18823
mp 307 18824 2012
mp 18712 2012 18825
intro 18826
gen 18827
mp 309 2012 18828
intro 18829
dne 18830
intro 18831
gen 18832
mp 18648 18697 18833
gen 18834
mp 312 18635 18835
intro 18836
+ 3874 1
= 18838 69
imp 18839 89
all 18840
imp 18841 89
= 25 3874
imp 18843 89
all 18844
imp 18845 89
= 128 15373
imp 18847 89
all 18848
imp 18849 89
+ 15373 1
= 18851 5
imp 18852 89
all 18853
imp 18854 89
imp 18855 136
imp 18850 18856
spec 14099 9364 14100
spec 18857 59 18858
= 5 9364
spec 13958 9364 13959
= 1 3874
refl 9364
law 18863
subst 18862 9364 5 8064 18864
mp 18860 18861 18865
mp 18846 18859 18866
= 18851 163
imp 18868 89
all 18869
imp 18870 89
imp 259 18871
imp 2613 18872
= 162 761
imp 18874 89
all 18875
imp 18876 89
imp 123 18877
imp 8246 18878
all 18879
spec 8175 5 8176
spec 18880 51 18881
spec 18873 1 18882
mp 4543 18883 4565
mp 259 18884 2012
mp 18842 18867 18885
intro 18886
gen 18887
gen 18888
mp 290 18837 18889
intro 18890
+ 2134 1
= 18892 8748
imp 18893 89
all 18894
imp 18895 89
= 6830 18
imp 18897 89
all 18898
imp 18899 89
imp 18900 14096
all 18901
spec 181 5 2012
spec 18902 1 18903
spec 179 51 18904
= 184 8748
imp 18906 89
all 18907
imp 18908 89
= 18892 183
imp 18910 89
all 18911
imp 18912 89
+ 2139 1
= 18914 313
imp 18915 89
all 18916
imp 18917 89
= 18914 5
imp 18919 89
all 18920
imp 18921 89
imp 3510 18922
imp 18918 18923
+ 9078 1
= 18925 17
imp 18926 89
all 18927
imp 18928 89
= 18925 5
imp 18930 89
all 18931
imp 18932 89
imp 123 18933
imp 18929 18934
all 18935
spec 140 8748 2012
spec 18936 6 18937
spec 18924 8745 18938
= 8748 6
imp 9826 18922
spec 125 8748 2012
spec 18941 6 18942
subst 18584 6 9066 9837 18586
subst 9826 9066 6 18944 9674
mp 18940 18943 18945
mp 18913 18939 18946
= 7 8748
imp 18948 89
all 18949
imp 18950 89
spec 7988 8745 7993
mp 188 18952 2012
= 208 8745
spec 8740 8745 8741
subst 8749 8745 246 8747 8764
subst 8739 246 8745 18956 8774
mp 18954 18955 18957
mp 18951 18953 18958
mp 18909 18947 18959
mp 18896 18905 18960
intro 18961
gen 18962
gen 18963
mp 283 18891 18964
intro 18965
= 1620 378
imp 18967 89
all 18968
imp 18969 89
* 127 64
= 18971 69
spec 18968 64 2012
* 142 1069
= 18974 1
* 268 5
* 761 17
= 18977 3754
refl 18976
law 18979
subst 18978 268 17 2012 18980
= 1 18977
spec 4474 5 4475
subst 18982 18976 18971 18983 18980
subst 18975 18976 69 18981 18984
mp 18972 18973 18985
intro 18986
mp 18970 2012 18987
intro 18988
gen 18989
mp 271 2012 18990
intro 18991
dne 18992
intro 18993
gen 18994
gen 18995
gen 18996
mp 280 18966 18997
intro 18998
+ 1233 1
= 19000 69
imp 19001 89
all 19002
imp 19003 89
= 19000 5
imp 19005 89
all 19006
imp 19007 89
imp 19008 259
imp 1237 19009
spec 2237 1233 2238
spec 19010 59 19011
= 51 1233
imp 3667 259
spec 125 51 2012
spec 19014 1233 19015
mp 19013 19016 9533
mp 1237 19012 19017
= 19000 163
imp 19019 89
all 19020
imp 19021 89
imp 259 19022
imp 523 19023
= 14145 761
imp 19025 89
all 19026
imp 19027 89
imp 123 19028
imp 389 19029
all 19030
spec 14160 5 14161
spec 19031 51 19032
spec 19024 1 19033
mp 255 19034 2012
mp 259 19035 2012
mp 19004 19018 19036
intro 19037
intro 19038
gen 19039
gen 19040
mp 267 18999 19041
intro 19042
gen 7295
mp 251 19043 19044
intro 19045
= 236 235
= 235 2484
imp 19048 4703
imp 8146 19049
= 2484 236
imp 19051 767
imp 14096 19052
all 19053
spec 241 5 2012
spec 19054 17 19055
spec 19050 1 19056
mp 405 19057 8184
* 127 6
= 1 19059
refl 235
law 19061
subst 19060 235 236 2012 19062
mp 19047 19058 19063
subst 1399 5 17 19064 3680
mp 37 2012 19065
intro 19066
imp 147 2487
imp 6849 2491
all 19069
spec 241 17 2012
spec 19070 5 19071
spec 19068 1 19072
mp 132 19073 2012
mp 237 19074 2012
mp 37 2012 19075
intro 19076
mp 8180 19067 19077
intro 19078
dne 19079
intro 19080
gen 19081
gen 19082
gen 19083
mp 245 19046 19084
intro 19085
= 9424 0
= 142 143
= 1 9081
refl 2144
law 19090
subst 19089 2144 127 5018 19091
subst 19088 0 1 5464 19092
subst 6939 128 17 2012 19093
intro 19094
= 18580 0
= 15206 0
imp 19097 206
spec 233 64 2012
spec 19098 1 19099
+ 1069 5
= 19101 1
= 1 18713
mulS 1 5
law 19104
refl 9424
law 19106
subst 19103 9424 18580 19105 19107
subst 19102 9424 0 2012 19108
mp 19096 19100 19109
mp 206 19095 19110
intro 19111
+ 19059 9424
+ 19059 0
= 19113 19114
+ 1 18713
= 19116 8751
= 18713 0
imp 19117 19118
+ 1 18718
= 19120 13
= 18718 5
imp 19121 19122
all 19123
spec 46 9424 2012
spec 19124 0 19125
spec 19119 19059 19126
* 142 183
+ 19128 18713
= 19129 1
* 128 6
* 6701 183
= 19132 1
* 17 6
* 127 183
= 19135 1
+ 19128 0
= 1 19137
add0 19059
law 19139
refl 19114
law 19141
subst 19138 19114 19059 19140 19142
= 1 19128
refl 19059
law 19145
subst 19144 19059 19134 2012 19146
subst 19136 19059 19114 19143 19147
= 19132 9841
refl 19131
law 19150
subst 19149 128 17 2012 19151
subst 19133 19134 19114 19148 19152
+ 2499 127
+ 64 19154
+ 1 19155
= 1 19132
* 2135 9066
+ 5 142
* 19159 2131
= 19160 1
+ 1 64
+ 19162 19154
+ 17202 1
+ 5 15206
= 19164 19165
spec 22 64 14537
spec 19166 19154 19167
* 1 9066
* 127 9066
+ 19169 19170
* 5 2131
* 142 2131
+ 19172 19173
= 19174 1
+ 19162 19170
+ 17202 19173
= 19177 19164
= 19173 1
+ 127 2499
spec 5939 2499 5940
+ 15373 163
+ 3906 161
= 19183 1
+ 127 163
+ 142 161
= 19186 143
refl 19185
law 19188
subst 19187 163 2499 2504 19189
= 19183 9056
spec 53 127 2012
refl 19182
law 19193
subst 19191 15373 127 19192 19194
subst 19184 19185 19180 19190 19195
* 142 246
+ 3906 1620
= 19197 19198
spec 17269 51 17270
spec 19199 5 19200
subst 19179 19182 19180 19196 19201
subst 19179 19180 19154 19181 19202
refl 19176
law 19204
subst 19178 19170 19154 19203 19205
+ 1 19173
= 19174 19207
= 19172 1
+ 52 64
+ 9364 1069
+ 1 1069
= 19211 19212
refl 19210
law 19214
subst 19213 52 1 9368 19215
spec 9374 5 9376
subst 19209 19210 19162 19216 19217
refl 19171
law 19219
subst 19208 19169 19162 19218 19220
subst 19175 19176 19163 19206 19221
* 19159 1
+ 59 1620
= 19223 19224
spec 79 127 14658
spec 19225 9066 19226
subst 19161 19171 19163 19222 19227
subst 19161 19163 19156 19168 19228
* 2135 6
* 19159 183
= 19231 19223
refl 19230
law 19233
subst 19232 6 9066 9837 19234
spec 5939 1 5940
subst 19149 128 2135 19236 19151
subst 19133 19230 19158 19235 19237
subst 19133 19158 19156 19229 19238
subst 19157 19131 19156 19239 19151
+ 19154 19162
+ 945 142
+ 19242 17202
= 19243 1
+ 64 127
+ 1 19245
+ 2499 19246
+ 1069 142
+ 5 19248
+ 945 19249
= 19250 1
+ 2499 19245
+ 1 19252
+ 945 19248
+ 5 19254
= 19255 8
+ 945 15206
+ 1069 8901
= 19257 19258
spec 17375 64 17376
spec 19259 127 19260
refl 19253
law 19262
subst 19256 19252 19155 19261 19263
spec 17375 1 17376
spec 16453 19245 19265
subst 19251 19253 19156 19264 19266
+ 127 19162
+ 2499 19268
+ 142 17202
+ 945 19270
= 19271 8901
= 19270 1
+ 127 64
+ 1 19274
+ 142 1069
+ 5 19276
= 19277 8
spec 5939 64 5940
refl 19275
law 19280
subst 19278 19274 19245 19279 19281
spec 14980 64 14981
subst 19273 19275 19246 19282 19283
refl 19269
law 19285
subst 19272 19268 19246 19284 19286
+ 19242 1
+ 945 143
= 19288 19289
+ 4024 5
+ 19291 1
= 19292 17371
all 19293
spec 23 2499 2012
spec 19294 127 19295
spec 19290 19162 19296
subst 19244 19269 19247 19287 19297
subst 19244 19247 19156 19267 19298
+ 19154 9424
+ 19242 18713
= 19301 19288
= 18713 1
= 18713 59
subst 19304 6 9066 9837 19107
subst 19303 19169 19162 19218 19305
refl 19300
law 19307
subst 19302 9424 19162 19306 19308
= 19129 19116
= 19128 1
= 19128 1620
subst 19312 6 9066 9837 19146
subst 19311 19170 19154 19203 19313
refl 19113
law 19315
subst 19310 19059 19154 19314 19316
subst 19130 19300 19241 19309 19317
subst 19130 19241 19156 19299 19318
subst 19130 19156 19131 19240 19319
subst 19130 19131 19114 19153 19320
mp 19115 19127 19321
mp 19087 19112 19322
mp 2486 2012 19323
intro 19324
gen 19325
mp 131 2012 19326
intro 19327
dne 19328
intro 19329
intro 19330
gen 19331
gen 19332
gen 19333
mp 242 19086 19334
intro 19335
+ 5 208
= 19337 0
= 208 0
imp 19338 19339
imp 232 19340
all 19341
= 8751 0
imp 19343 5444
ind 232
mp 19344 19345 5460
= 9 0
nz 8
law 19348
s 18
= 19350 1
+ 17 6
= 1 19352
addS 5 1
law 19354
refl 19337
law 19356
subst 19353 19337 9 19355 19357
subst 19351 19337 0 2012 19358
mp 19347 19349 19359
intro 19360
dne 19361
intro 19362
intro 19363
gen 19364
mp 19342 19346 19365
gen 19366
mp 234 19336 19367
intro 19368
spec 7991 1 7992
spec 3512 5 19370
spec 13113 1 13114
mp 123 19372 2012
mp 202 19373 2012
mp 201 19371 19374
mp 219 19375 2012
mp 8652 8653 19376
intro 19377
dne 19378
intro 19379
intro 19380
gen 19381
gen 19382
mp 230 19369 19383
intro 19384
mp 207 18333 2012
spec 1292 1 2012
+ 591 5
= 19388 1
= 1 148
refl 150
law 19391
subst 19390 150 17 2012 19392
subst 1501 17 150 19393 2479
= 19388 143
+ 51 2135
+ 127 208
+ 142 6
= 1 19398
= 19398 1
+ 127 246
+ 142 9066
= 19402 1
+ 51 128
+ 51 6701
= 19405 246
refl 19404
law 19407
subst 19406 128 2135 19236 19408
+ 142 246
+ 51 143
= 19410 19411
spec 14970 51 14971
spec 19412 1 19413
subst 19403 19404 19396 19409 19414
= 19398 143
refl 19397
law 19417
subst 19416 208 246 8774 19418
subst 19400 19401 19396 19415 19419
subst 19399 19397 19396 19420 19418
+ 9042 1
+ 9044 5
= 19423 1
+ 9044 1
= 19425 19411
spec 9348 127 9349
spec 19426 1 19427
subst 19424 19404 19396 19409 19428
= 19388 13
refl 695
law 19431
subst 19430 313 9042 9093 19432
subst 19389 19422 19396 19429 19433
subst 19389 19396 19397 19421 19434
subst 19395 208 5 7334 19435
subst 19389 150 17 19394 19436
mp 3503 19387 19437
intro 19438
mp 1294 2012 19439
intro 19440
gen 19441
mp 211 19386 19442
intro 19443
dne 19444
mp 3506 2012 19445
intro 19446
= 127 128
= 1 2144
refl 2142
law 19450
subst 19449 2142 17 2148 19451
subst 19448 0 1 5464 19452
subst 5187 25 5 2012 19453
mp 37 2012 19454
intro 19455
dne 19456
mp 3506 2012 19457
intro 19458
mp 207 19447 19459
intro 19460
dne 19461
mp 3506 2012 19462
intro 19463
gen 19464
mp 122 2012 19465
intro 19466
dne 19467
intro 19468
intro 19469
gen 19470
gen 19471
mp 226 19385 19472
intro 19473
= 8 183
imp 19475 89
all 19476
imp 19477 89
imp 1160 19478
all 19479
imp 221 19480
all 19481
imp 112 89
imp 19483 1479
all 19484
ind 221
mp 112 2012 5397
intro 19487
dne 19488
intro 19489
gen 19490
mp 19485 19486 19491
spec 189 17 7742
spec 8181 1 2012
imp 665 12048
spec 190 17 2012
spec 19495 1 19496
mp 136 19497 2012
subst 2082 208 5 7334 19498
mp 3506 2012 19499
intro 19500
mp 302 19494 19501
mp 294 19493 19502
subst 18701 208 5 7334 19503
mp 4574 2012 19504
intro 19505
gen 19506
mp 211 19386 19507
intro 19508
dne 19509
mp 19478 2012 19510
intro 19511
spec 112 6 2012
subst 9267 0 1 5464 19513
mp 19478 2012 19514
intro 19515
mp 207 19512 19516
intro 19517
dne 19518
intro 19519
gen 19520
intro 19521
gen 19522
mp 19482 19492 19523
mp 222 19474 19524
intro 19525
imp 19339 89
= 6 208
imp 19528 89
all 19529
imp 19530 89
imp 19527 19531
imp 213 19532
all 19533
imp 5444 89
= 0 208
imp 19536 89
all 19537
imp 19538 89
imp 19535 19539
ind 213
mp 5444 2012 4675
intro 19542
dne 19543
intro 19544
mp 19540 19541 19545
= 208 208
spec 19529 1 2012
refl 208
law 19549
mp 19547 19548 19550
intro 19551
intro 19552
intro 19553
gen 19554
mp 19534 19546 19555
mp 214 19526 19556
intro 19557
mp 201 19371 2012
spec 125 1 2012
spec 124 5 19560
subst 1399 5 1 2012 3680
mp 1205 19561 19562
mp 219 19559 19563
mp 8652 8653 19564
intro 19565
intro 19566
gen 19567
gen 19568
mp 205 19558 19569
intro 19570
nz 1
law 19572
= 19337 5854
+ 1 6
= 19575 8751
= 6 0
imp 19576 19577
+ 1 183
= 19579 13
= 183 5
imp 19580 19581
all 19582
spec 46 208 2012
spec 19583 0 19584
spec 19578 5 19585
= 19352 1
= 1 2142
refl 5854
law 19589
subst 19588 5854 5 5856 19590
subst 16967 5 5854 19591 2012
+ 17 9066
= 19593 1
spec 9663 1 9669
subst 19594 9346 16964 16974 19595
= 19352 25
subst 19597 208 246 8774 19357
subst 19587 15967 16964 19596 19598
subst 19587 16964 7 16982 19599
subst 19587 7 5854 19592 19600
mp 19574 19586 19601
mp 19339 19573 19602
mp 89 2012 19603
intro 19604
gen 19605
mp 194 2012 19606
intro 19607
dne 19608
intro 19609
gen 19610
mp 197 19571 19611
intro 19612
spec 7984 1 2012
+ 313 5
= 19615 208
= 1 150
refl 25
law 19618
subst 19617 25 5 2012 19619
subst 1399 5 25 19620 3680
= 19615 1
+ 51 42
s 25
s 150
= 1 19625
= 19625 1
+ 42 51
+ 6321 51
= 19629 1
+ 1 2131
spec 15968 17 15970
+ 1 2134
+ 5 2139
= 19634 8
refl 19633
law 19636
subst 19635 2134 2131 2138 19637
+ 6321 1
= 19639 9665
spec 22 17 14537
spec 19640 51 19641
subst 19630 19633 19631 19638 19642
subst 19630 19631 19623 19632 19643
s 42
= 1 19629
+ 42 0
s 19647
+ 6321 0
s 19649
= 19650 208
add0 42
law 19652
refl 19648
law 19654
subst 19651 19647 42 19653 19655
addS 42 0
law 19657
subst 19630 19648 19645 19656 19658
refl 19628
law 19660
subst 19646 19628 19645 19659 19661
= 19625 208
refl 19624
law 19664
subst 19663 25 42 6356 19665
subst 19627 19645 19628 19662 19666
subst 19627 19628 19623 19644 19667
subst 19626 19624 19623 19668 19665
+ 9042 5
= 19670 1
+ 51 150
= 19672 246
refl 9662
law 19674
subst 19673 25 42 6356 19675
= 19422 19404
spec 9348 17 9349
spec 19677 1 19678
subst 19671 9662 19623 19676 19679
= 19615 13
refl 184
law 19682
subst 19681 183 2131 2166 19683
subst 19622 9782 19623 19680 19684
subst 19622 19623 19624 19669 19685
subst 19616 25 5 19621 19686
mp 185 19614 19687
intro 19688
mp 7986 2012 19689
intro 19690
gen 19691
mp 122 2012 19692
intro 19693
dne 19694
intro 19695
gen 19696
gen 19697
mp 191 19613 19698
intro 19699
spec 145 1 2012
+ 128 5
= 19702 18
= 6830 128
= 6701 127
imp 19704 19705
= 12269 8
= 12268 5
imp 19707 19708
all 19709
spec 40 128 2012
spec 19710 17 19711
spec 19706 5 19712
+ 6701 17
= 19714 1
+ 1 6321
+ 148 5
= 1 19717
= 19717 1
+ 6620 5
= 19720 1
+ 5 2135
spec 32 127 14830
+ 17 6701
= 19724 25
refl 9665
law 19726
subst 19725 128 2135 19236 19727
+ 6620 1
+ 17 143
= 19729 19730
spec 9682 127 9683
spec 19731 1 19732
subst 19721 9665 19722 19728 19733
subst 19721 19722 19716 19723 19734
= 19717 13
refl 174
law 19737
subst 19736 150 6321 6645 19738
subst 19719 19639 19716 19735 19739
subst 19718 174 19716 19740 19738
+ 2135 5
+ 19159 17
= 19743 1
+ 1 150
+ 5 148
= 19746 8
refl 19745
law 19748
subst 19747 150 6321 6645 19749
+ 19159 1
= 19751 14979
spec 22 127 14537
spec 19752 5 19753
subst 19744 19745 19716 19750 19754
= 19714 42
refl 19702
law 19757
subst 19756 128 2135 19236 19758
subst 19715 19742 19716 19755 19759
subst 19715 19716 174 19741 19760
subst 19715 174 18 2012 19761
mp 19703 19713 19762
mp 129 19701 19763
intro 19764
mp 147 2012 19765
intro 19766
gen 19767
mp 177 2012 19768
intro 19769
dne 19770
intro 19771
gen 19772
gen 19773
gen 19774
mp 182 19700 19775
intro 19776
= 8983 161
imp 19778 89
all 19779
imp 19780 89
= 8995 4327
imp 19782 89
all 19783
imp 19784 89
+ 2499 1620
+ 4327 19786
= 19787 161
spec 19783 19786 2012
+ 945 64
+ 8849 19790
= 19791 3839
= 1 14388
refl 505
law 19794
subst 19793 505 142 2012 19795
subst 2377 142 505 19796 12189
* 14388 5
+ 945 19798
+ 8849 19799
* 14388 1
= 19800 19801
= 1 6701
refl 128
law 19804
subst 19803 128 17 2012 19805
subst 1501 17 128 19806 2479
= 19800 1
+ 2499 4024
+ 4344 19809
+ 64 19810
* 505 128
* 14388 6701
= 1 19813
= 19813 1
+ 5 394
* 19816 2135
+ 17 542
* 19818 19159
= 19819 1
+ 64 2499
+ 4344 4024
+ 19821 19822
+ 1069 945
+ 6072 4034
+ 19824 19825
= 19826 1
+ 2499 19822
+ 64 19828
+ 945 19825
+ 1069 19830
= 19831 15206
+ 945 14469
+ 6072 8901
= 19833 19834
spec 17375 4344 17376
spec 19835 4024 19836
refl 19829
law 19838
subst 19832 19828 19810 19837 19839
+ 19824 1
= 19841 19258
spec 15320 2499 15321
spec 19842 19822 19843
subst 19827 19829 19811 19840 19844
* 5 2135
* 394 2135
+ 19846 19847
* 17 19159
* 542 19159
+ 19849 19850
= 19851 1
+ 19821 19847
+ 19824 19850
= 19854 19841
= 19850 1
+ 1588 4327
+ 4187 8849
= 19858 1
+ 4344 4327
+ 6072 8849
= 19861 14469
spec 15042 127 15043
refl 19860
law 19864
subst 19862 4327 4024 19863 19865
+ 1 8849
= 19858 19867
refl 19857
law 19869
subst 19868 1588 4344 15044 19870
subst 19859 19860 19822 19866 19871
* 542 8
+ 4187 2973
= 19873 19874
spec 7121 1 7122
spec 19875 127 19876
subst 19856 19857 19822 19872 19877
refl 19853
law 19879
subst 19855 19847 19822 19878 19880
+ 1 19850
= 19851 19882
= 19849 1
+ 59 2499
+ 69 945
= 19886 8902
refl 19885
law 19888
subst 19887 59 64 3757 19889
spec 14602 1 14603
spec 72 127 19891
subst 19884 19885 19821 19890 19892
refl 19848
law 19894
subst 19883 19846 19821 19893 19895
subst 19852 19853 19823 19881 19896
* 19818 1
+ 70 2973
= 19898 19899
* 150 1
+ 268 59
= 19901 19902
all 19903
spec 80 5 2012
spec 19904 394 19905
spec 19900 2135 19906
subst 19820 19848 19823 19897 19907
subst 19820 19823 19811 19845 19908
* 19816 128
* 19818 6701
= 19911 19898
refl 19910
law 19913
subst 19912 128 2135 19236 19914
* 1 6701
= 19813 19916
spec 6425 5 6426
refl 19812
law 19919
subst 19917 505 19816 19918 19920
subst 19815 19910 19817 19915 19921
subst 19815 19817 19811 19909 19922
subst 19814 19812 19811 19923 19920
+ 4344 2499
+ 64 19925
+ 4024 19926
+ 6072 945
+ 1069 19928
+ 4034 19929
= 19930 1
+ 4024 19925
+ 64 19932
+ 4034 19928
+ 1069 19934
= 19935 15206
= 19934 1
+ 4024 2499
+ 4344 19938
+ 4034 945
+ 6072 19940
= 19941 14469
+ 4034 1
+ 1 4034
= 19943 19944
spec 15 4024 2012
spec 19945 2499 19946
refl 19939
law 19948
subst 19942 19938 19809 19947 19949
+ 4034 14469
+ 6072 19943
= 19951 19952
+ 4137 8
+ 4137 1
+ 5 19955
= 19954 19956
all 19957
spec 34 4024 2012
spec 19958 4344 19959
spec 19953 2499 19960
subst 19937 19939 19810 19950 19961
refl 19933
law 19963
subst 19936 19932 19810 19962 19964
+ 4034 15206
+ 1069 19943
= 19966 19967
spec 19958 64 19959
spec 19968 19925 19969
subst 19931 19933 19811 19965 19970
* 505 1
+ 2499 19972
+ 4024 19973
+ 4034 19799
= 19975 19943
= 19799 1
+ 64 4344
+ 2499 19978
+ 1069 6072
+ 945 19980
= 19981 1
+ 2499 4344
+ 64 19983
+ 945 6072
+ 1069 19985
= 19986 15206
spec 8903 4344 8904
refl 19984
law 19989
subst 19987 19983 19925 19988 19990
spec 19259 4344 19260
subst 19982 19984 19926 19991 19992
= 19799 8901
= 19798 1
* 19816 1
* 19818 5
= 19997 1
+ 59 1588
+ 69 4187
= 20000 1
+ 64 1588
+ 1069 4187
= 20003 15206
refl 20002
law 20005
subst 20004 1588 4344 15044 20006
= 20000 7090
refl 19999
law 20009
subst 20008 59 64 3757 20010
subst 20001 20002 19978 20007 20011
spec 19900 1 19906
subst 19998 19999 19978 20012 20013
= 19798 64
refl 19972
law 20016
subst 20015 505 19816 19918 20017
subst 19995 19996 19978 20014 20018
refl 19973
law 20020
subst 19994 19972 19978 20019 20021
subst 19977 19979 19926 19993 20022
refl 19974
law 20024
subst 19976 19973 19926 20023 20025
+ 1 19799
= 19800 20027
+ 4327 19973
refl 20029
law 20030
subst 20028 4327 4024 19863 20031
subst 19808 19974 19927 20026 20032
subst 19808 19927 19811 19971 20033
subst 19808 19811 19812 19924 20034
subst 19802 128 17 19807 20035
subst 19792 505 142 19797 20036
mp 19788 19789 20037
intro 20038
mp 19785 2012 20039
intro 20040
gen 20041
mp 131 2012 20042
intro 20043
dne 20044
mp 19781 2012 20045
intro 20046
gen 20047
mp 146 2012 20048
intro 20049
dne 20050
intro 20051
intro 20052
gen 20053
gen 20054
gen 20055
gen 20056
mp 173 19777 20057
intro 20058
+ 394 127
+ 20060 1
= 20061 148
imp 20062 89
all 20063
imp 20064 89
+ 542 142
+ 20066 1
= 20067 20060
imp 20068 89
all 20069
imp 20070 89
+ 20060 8
= 20072 148
spec 20069 8 2012
+ 20066 18
= 20075 2135
+ 14388 1
= 20075 20077
= 20075 1
+ 127 394
+ 5 20080
+ 1 20081
+ 505 128
+ 14388 6701
= 1 20084
= 20084 1
+ 19816 2135
+ 19818 19159
= 20088 1
+ 1 20080
+ 5 20090
spec 32 20080 14830
+ 394 2135
+ 5 20093
+ 542 19159
+ 17 20095
= 20096 25
= 20095 1
+ 1 20060
+ 5 20066
= 20100 8
spec 6425 127 6426
refl 20099
law 20103
subst 20101 20060 20080 20102 20104
+ 549 8
+ 5 6554
= 20106 20107
all 20108
spec 34 394 2012
spec 20109 1 20110
spec 6312 127 20111
subst 20098 20099 20090 20105 20112
refl 20094
law 20114
subst 20097 20093 20090 20113 20115
+ 19818 1
+ 17 3070
= 20117 20118
spec 9682 394 9683
spec 20119 2135 20120
subst 20089 20094 20091 20116 20121
subst 20089 20091 20082 20092 20122
+ 19816 128
+ 19818 6701
= 20125 20117
refl 20124
law 20127
subst 20126 128 2135 19236 20128
+ 1 6701
= 20084 20130
refl 20083
law 20132
subst 20131 505 19816 19918 20133
subst 20086 20124 20087 20129 20134
subst 20086 20087 20082 20123 20135
subst 20085 20083 20082 20136 20133
+ 20080 13
+ 142 542
+ 20139 6769
= 20140 1
+ 1 19816
+ 127 20142
+ 5 19818
+ 142 20144
= 20145 1
+ 127 19816
+ 1 20147
+ 142 19818
+ 5 20149
= 20150 8
+ 142 25
= 20152 19730
spec 14970 5 14971
spec 20153 394 20154
refl 20148
law 20156
subst 20151 20147 20081 20155 20157
spec 14980 19816 14981
subst 20146 20148 20082 20158 20159
+ 394 13
+ 127 20161
+ 542 6769
+ 142 20163
= 20164 143
= 20163 1
+ 1 505
+ 5 14388
= 20168 8
refl 20167
law 20170
subst 20169 505 19816 19918 20171
spec 6312 5 20111
subst 20166 20167 20142 20172 20173
refl 20162
law 20175
subst 20165 20161 20142 20174 20176
+ 20139 1
+ 142 3070
= 20178 20179
= 6841 14967
all 20181
spec 23 127 2012
spec 20182 394 20183
spec 20180 13 20184
subst 20141 20162 20143 20177 20185
subst 20141 20143 20082 20160 20186
+ 20080 8
+ 20139 18
= 20189 20178
refl 20188
law 20191
subst 20190 8 13 6791 20192
+ 1 18
= 20075 20194
refl 20072
law 20196
subst 20195 20060 20080 20102 20197
subst 20079 20188 20138 20193 20198
subst 20079 20138 20082 20187 20199
subst 20079 20082 20083 20137 20200
subst 20078 128 17 19807 20201
subst 20076 505 142 19797 20202
mp 20073 20074 20203
intro 20204
mp 20071 2012 20205
intro 20206
gen 20207
mp 131 2012 20208
intro 20209
dne 20210
mp 20065 2012 20211
intro 20212
gen 20213
mp 146 2012 20214
intro 20215
dne 20216
intro 20217
intro 20218
gen 20219
gen 20220
gen 20221
gen 20222
mp 160 20059 20223
intro 20224
= 14978 17
spec 8165 8 2012
+ 394 18
= 20228 1
= 20228 13
= 1 12268
subst 20231 6701 127 2012 12409
subst 2305 127 6701 20232 11489
+ 1 19159
+ 12268 5
= 1 20235
= 20235 1
+ 12593 5
= 20238 1
+ 5 5938
spec 32 142 14830
+ 17 505
= 20242 25
spec 6064 1 6065
refl 14979
law 20245
subst 20243 143 5938 20244 20246
+ 12593 1
+ 17 3059
= 20248 20249
spec 9682 142 9683
spec 20250 1 20251
subst 20239 14979 20240 20247 20252
subst 20239 20240 20234 20241 20253
= 20235 13
spec 6064 5 6065
refl 6830
law 20257
subst 20255 6701 19159 20256 20258
subst 20237 19751 20234 20254 20259
subst 20236 6830 20234 20260 20258
+ 142 13
+ 394 6769
= 20263 1
+ 5 12268
= 20265 8
refl 20130
law 20267
subst 20266 6701 19159 20256 20268
spec 6313 1 6314
spec 14969 5 20270
subst 20264 20130 20234 20269 20271
= 20228 3059
refl 14978
law 20274
subst 20273 8 13 6791 20275
subst 20229 20262 20234 20272 20276
subst 20229 20234 6830 20261 20277
subst 20230 6701 127 20233 20278
subst 20229 128 17 19807 20279
mp 20226 20227 20280
intro 20281
mp 8167 2012 20282
intro 20283
gen 20284
mp 131 2012 20285
intro 20286
dne 20287
mp 14096 2012 20288
intro 20289
gen 20290
mp 131 2012 20291
intro 20292
dne 20293
intro 20294
intro 20295
gen 20296
gen 20297
gen 20298
mp 141 20225 20299
intro 20300
= 5854 1
spec 121 0 2012
= 2142 1
subst 20304 5 1 2012 5856
mp 20302 20303 20305
intro 20306
intro 20307
gen 20308
gen 20309
mp 126 20301 20310
intro 20311
= 8745 208
spec 115 51 2012
= 1 6
subst 20315 208 246 8774 19550
subst 8750 246 208 20316 8747
mp 20313 20314 20317
intro 20318
gen 20319
mp 118 20312 20320
intro 20321
spec 110 1 2012
mp 3 20323 5136
intro 20324
gen 20325
mp 113 20322 20326
intro 20327
= 8751 1
spec 105 0 2012
mp 20329 20330 8756
intro 20331
gen 20332
mp 108 20328 20333
intro 20334
* 1 0
= 20336 0
spec 100 0 2012
mul0 1
law 20339
mp 20337 20338 20340
intro 20341
gen 20342
mp 103 20335 20343
intro 20344
spec 95 1 2012
mp 56 20346 8767
intro 20347
gen 20348
mp 98 20345 20349
intro 20350
spec 90 51 2012
mp 53 20352 9368
intro 20353
gen 20354
mp 93 20351 20355
intro 20356
* 69 208
* 17 236
= 20358 20359
imp 84 20360
all 20361
* 59 0
* 5 20336
= 20363 20364
ind 84
* 69 0
= 20367 1
= 5006 70
= 1 5446
refl 20336
law 20371
subst 20370 20336 0 20340 20372
refl 5446
law 20374
subst 20369 0 20336 20373 20375
= 1 5006
mul0 5
law 20378
subst 20377 5446 0 20379 20375
subst 2472 5446 20364 20376 20380
mul0 59
law 20382
subst 20368 0 20364 20381 20383
mp 20365 20366 20384
* 378 6
= 20386 1
+ 82 69
* 378 5
+ 20389 378
= 20390 1
+ 83 69
+ 17590 378
= 20393 1
+ 59 5
* 17 20395
+ 69 17
* 127 20397
= 20398 268
= 1 19134
mulS 5 1
law 20401
refl 236
law 20403
subst 20400 236 20395 20402 20404
refl 20396
law 20406
subst 20399 20395 236 20405 20407
= 1 20398
* 127 818
+ 17590 268
= 20410 20411
spec 15385 59 15386
spec 20412 5 20413
subst 20409 20396 20392 20414 20407
subst 20394 20396 20359 20408 20415
= 20390 16780
refl 20388
law 20418
subst 20417 82 83 2012 20419
subst 20391 20392 20359 20416 20420
mulS 69 1
law 20422
subst 20387 20388 20359 20421 20423
intro 20424
gen 20425
mp 20362 20385 20426
gen 20427
gen 20428
mp 87 20357 20429
intro 20430
* 6801 5
= 20432 1
* 1 18
* 5 6801
= 20435 1
+ 3754 64
+ 2499 1069
= 20438 1
+ 70 64
+ 163 1069
= 20441 800
spec 66 1 2012
spec 65 5 20443
refl 20440
law 20445
subst 20442 64 59 20444 20446
= 20438 19212
spec 65 17 20443
refl 20437
law 20450
subst 20448 3754 70 20449 20451
subst 20439 20440 77 20447 20452
* 5 128
+ 2499 59
= 20454 20455
spec 73 17 9375
spec 20456 5 20457
subst 20436 20437 77 20453 20458
* 6801 1
* 1 6801
= 20460 20461
spec 66 18 2012
spec 20462 1 20463
subst 20433 20434 77 20459 20464
gen 20465
gen 20466
gen 20467
mp 81 20431 20468
intro 20469
* 17 19337
+ 69 235
= 20471 20472
imp 72 20473
all 20474
* 5 8751
+ 59 5446
= 20476 20477
ind 72
* 17 5854
= 20480 1
+ 59 0
+ 69 0
= 20483 818
refl 20482
law 20485
subst 20484 0 5446 20380 20486
= 1 20483
add0 59
law 20489
subst 20488 20482 59 20490 20486
subst 2259 20482 20477 20487 20491
= 20480 70
refl 20476
law 20494
subst 20493 8751 1 8756 20495
subst 20481 59 20477 20492 20496
mp 20478 20479 20497
* 127 19352
= 20499 1
* 17 9
* 127 19350
= 20502 1
+ 68 17
* 127 18
+ 20505 127
= 20506 1
+ 71 17
+ 378 163
+ 20509 127
= 20510 1
+ 70 17
+ 69 20512
+ 163 127
+ 378 20514
= 20515 787
mulS 17 1
law 20517
subst 19060 235 20512 20518 19062
refl 20513
law 20520
subst 20516 20512 235 20519 20521
+ 20509 1
+ 378 800
= 20523 20524
+ 5190 1
+ 751 8
= 20526 20527
all 20528
spec 23 69 2012
spec 20529 70 20530
spec 20525 17 20531
subst 20511 20513 20472 20522 20532
= 20506 2135
refl 20504
law 20535
subst 20534 68 71 2012 20536
subst 20507 20508 20472 20533 20537
mulS 17 8
law 20539
subst 20503 20504 20472 20538 20540
= 20499 268
refl 20471
law 20543
subst 20542 19337 9 19355 20544
subst 20500 20501 20472 20541 20545
intro 20546
gen 20547
mp 20475 20498 20548
gen 20549
gen 20550
mp 75 20470 20551
intro 20552
= 236 18351
imp 65 20554
all 20555
= 20336 48
ind 65
= 5446 1
subst 20559 0 48 11886 20340
mp 20557 20558 20560
= 19134 1
= 20397 1
+ 64 5
* 6 17
= 1 20565
spec 62 1 2012
spec 61 5 20567
refl 18351
law 20569
subst 20566 18351 20564 20568 20570
= 20397 42
refl 20395
law 20573
subst 20572 59 64 2012 20574
subst 20563 20564 18351 20571 20575
subst 20562 20395 18351 20576 20402
intro 20577
gen 20578
mp 20556 20561 20579
gen 20580
mp 67 20553 20581
intro 20582
* 6 208
+ 236 208
= 20584 20585
imp 61 20586
all 20587
+ 20336 0
= 18469 20589
ind 61
= 18473 1
+ 5446 0
= 1 20593
add0 20336
law 20595
refl 20589
law 20597
subst 20594 20589 20336 20596 20598
subst 2472 20336 20589 20599 20373
subst 20592 0 20589 20600 18477
mp 20590 20591 20601
* 183 6
= 20603 1
+ 12085 183
= 20605 1
+ 60 6
+ 69 5
+ 20608 183
= 20609 1
+ 60 5
s 20611
+ 20608 17
s 20613
= 20614 1
+ 20395 1
s 20616
+ 20397 5
s 20618
= 20619 1
+ 20395 208
+ 20397 6
= 20622 19575
refl 20621
law 20624
subst 20623 20395 236 20405 20625
= 1 20622
addS 20395 1
law 20628
subst 20627 20621 20617 20629 20625
subst 20620 20621 20585 20626 20630
= 20614 208
+ 20608 1
+ 818 5
= 20633 20634
+ 475 1
+ 787 5
= 20636 20637
all 20638
spec 29 59 2012
spec 20639 1 20640
spec 20635 5 20641
refl 20612
law 20643
subst 20632 20611 20616 20642 20644
subst 20615 20617 20585 20631 20645
addS 60 5
law 20647
subst 20610 20612 20585 20646 20648
= 20605 19579
subst 20650 58 60 2012 18593
subst 20606 20607 20585 20649 20651
mulS 6 1
law 20653
subst 20604 18591 20585 20652 20654
intro 20655
gen 20656
mp 20588 20602 20657
gen 20658
mp 63 20583 20659
intro 20660
* 51 208
= 20662 208
imp 56 20663
all 20664
* 51 0
= 20666 0
ind 56
mul0 51
law 20669
mp 20667 20668 20670
* 51 6
= 20672 1
+ 55 51
+ 8714 51
= 20675 1
+ 55 0
s 20677
+ 8714 0
s 20679
= 20680 1
subst 8766 55 1 2012 8769
= 20680 208
add0 55
law 20684
refl 20678
law 20686
subst 20683 20677 55 20685 20687
subst 20681 8735 208 20682 20688
addS 55 0
law 20690
subst 20676 20678 208 20689 20691
mulS 51 1
law 20693
subst 20673 20674 208 20692 20694
intro 20695
gen 20696
mp 20665 20671 20697
mp 57 20661 20698
intro 20699
= 9364 1
+ 20336 1
+ 5446 5
= 20703 1
= 20703 13
refl 20702
law 20706
subst 20705 20336 0 20340 20707
subst 20704 2 1 5136 20708
mulS 1 0
law 20710
subst 20701 20702 1 20709 20711
gen 20712
mp 54 20700 20713
intro 20714
* 0 208
= 20716 0
imp 49 20717
all 20718
= 1227 0
ind 49
mp 20720 20721 9518
* 0 6
= 20723 1
+ 48 0
+ 5139 0
= 20726 1
add0 48
law 20728
subst 20727 48 0 2012 20729
mulS 0 1
law 20731
subst 20724 20725 0 20730 20732
intro 20733
gen 20734
mp 20719 20722 20735
mp 50 20715 20736
intro 20737
= 128 25
imp 20739 2486
= 143 8
imp 20741 2490
all 20742
spec 40 17 2012
spec 20743 5 20744
spec 20740 1 20745
= 150 1
= 6321 1
spec 14 5 8746
subst 20748 13 8 20749 2012
subst 20747 42 8 20750 6356
mp 36 20746 20751
intro 20752
gen 20753
gen 20754
gen 20755
mp 47 20738 20756
intro 20757
+ 17 208
= 20759 19337
imp 20760 37
imp 38 20761
all 20762
= 5854 8751
imp 20764 119
ind 38
subst 20304 8751 1 8756 2012
subst 768 5854 1 20767 19591
intro 20768
mp 20765 20766 20769
= 19624 9
inj 25 8
law 20772
+ 127 6
= 20774 1
subst 20775 19337 9 19355 2012
= 1 20774
addS 17 1
law 20778
refl 20759
law 20780
subst 20777 20759 19624 20779 20781
subst 19627 20759 9 20776 20782
mp 20771 20773 20783
mp 36 2012 20784
intro 20785
intro 20786
gen 20787
mp 20763 20770 20788
gen 20789
gen 20790
mp 41 20758 20791
intro 20792
+ 127 18
= 20794 1
+ 6801 5
= 20796 1
+ 6769 1
+ 6895 1
= 20799 15233
spec 9682 17 9683
spec 20800 1 20801
= 20796 13
spec 2136 5 2137
refl 19
law 20805
subst 20803 18 6769 20804 20806
subst 20797 20798 31 20802 20807
= 1 20796
+ 6801 1
= 20810 15232
spec 15256 5 15257
spec 20811 1 20812
subst 20809 19 20 20813 20806
subst 20795 19 31 20808 20814
gen 20815
gen 20816
gen 20817
mp 35 20793 20818
intro 20819
+ 17 13
+ 150 17
= 1 20822
spec 15256 1 15257
spec 9681 5 20824
refl 26
law 20826
subst 20823 26 20821 20825 20827
= 20794 128
refl 20
law 20830
subst 20829 8 13 6791 20831
subst 20795 20821 26 20828 20832
subst 20797 20 26 20833 20813
gen 20834
gen 20835
gen 20836
mp 30 20820 20837
intro 20838
+ 18 208
+ 17 19337
= 20840 20841
imp 21 20842
all 20843
+ 8 0
+ 5 8751
= 20845 20846
ind 21
+ 18 0
= 20849 1
= 18 25
= 1 5854
refl 8751
law 20853
subst 20852 8751 1 8756 20854
refl 8
law 20856
subst 20851 1 8751 20855 20857
add0 8
law 20859
subst 20850 8 20846 20858 20860
mp 20847 20848 20861
+ 6801 6
= 20863 1
s 19
s 20796
= 20866 1
s 20
s 20794
= 20869 1
+ 17 9
+ 127 19350
= 20872 128
refl 20871
law 20874
subst 20873 9 19337 19358 20875
= 1 20872
addS 17 8
law 20878
subst 20877 20871 20868 20879 20875
subst 20870 20871 20841 20876 20880
= 20866 208
refl 20865
law 20883
subst 20882 19 20 2012 20884
subst 20867 20868 20841 20881 20885
addS 18 1
law 20887
subst 20864 20865 20841 20886 20888
intro 20889
gen 20890
mp 20844 20862 20891
gen 20892
gen 20893
mp 24 20839 20894
intro 20895
= 19337 16959
imp 14 20897
all 20898
= 8751 2
ind 14
= 1 6831
refl 2
law 20903
subst 20902 2 1 5136 20904
subst 20302 1 2 20905 8756
mp 20900 20901 20906
s 13
= 1 16962
spec 11 1 2012
spec 10 5 20910
subst 20909 16959 20908 20911 16987
= 19350 208
refl 9
law 20914
subst 20913 8 13 2012 20915
subst 19351 20908 16959 20912 20916
subst 19587 9 16959 20917 19355
intro 20918
gen 20919
mp 20899 20907 20920
gen 20921
mp 16 20896 20922
intro 20923
+ 6 208
s 19337
= 20925 20926
imp 10 20927
all 20928
+ 208 0
= 20930 8752
ind 10
+ 6 0
= 20933 1
subst 19528 1 8751 20855 19550
add0 208
law 20936
subst 20934 208 8752 20935 20937
mp 20931 20932 20938
+ 183 6
= 20940 1
s 7
s 16965
= 20943 1
s 9
s 19350
= 20946 208
refl 20945
law 20948
subst 20947 9 19337 19358 20949
= 20943 208
refl 20942
law 20952
subst 20951 7 9 2012 20953
subst 20944 20945 20926 20950 20954
addS 6 1
law 20956
subst 20941 20942 20926 20955 20957
intro 20958
gen 20959
mp 20929 20939 20960
gen 20961
mp 12 20924 20962
intro 20963
+ 0 208
= 20965 208
imp 3 20966
all 20967
= 9513 0
ind 3
mp 20969 20970 9515
+ 0 6
= 20972 1
s 2
s 6831
= 20975 208
refl 20974
law 20977
subst 20976 2 1 2012 20978
addS 0 1
law 20980
subst 20973 20974 208 20979 20981
intro 20982
gen 20983
mp 20968 20971 20984
mp 4 20964 20985"
open CardPAKernel.ReplayBlock
theorem goalOk : allowed CardPAKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take CardPAKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take CardPAKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take CardPAKernel.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take CardPAKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take CardPAKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take CardPAKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take CardPAKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take CardPAKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take CardPAKernel.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take CardPAKernel.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take CardPAKernel.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take CardPAKernel.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take CardPAKernel.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take CardPAKernel.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take CardPAKernel.Theory.pa part13.rest 12
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take CardPAKernel.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done CardPAKernel.Theory.pa target part15.rest := by decide +kernel
theorem verified : CardPAKernel.accept CardPAKernel.Theory.pa target certificate := 
  finish CardPAKernel.Theory.pa target certificate goalOk
    (link CardPAKernel.Theory.pa target (start certificate) 24 result0
    (link CardPAKernel.Theory.pa target part0.rest 11 result1
    (link CardPAKernel.Theory.pa target part1.rest 12 result2
    (link CardPAKernel.Theory.pa target part2.rest 2 result3
    (link CardPAKernel.Theory.pa target part3.rest 2 result4
    (link CardPAKernel.Theory.pa target part4.rest 2 result5
    (link CardPAKernel.Theory.pa target part5.rest 5 result6
    (link CardPAKernel.Theory.pa target part6.rest 6 result7
    (link CardPAKernel.Theory.pa target part7.rest 7 result8
    (link CardPAKernel.Theory.pa target part8.rest 13 result9
    (link CardPAKernel.Theory.pa target part9.rest 9 result10
    (link CardPAKernel.Theory.pa target part10.rest 13 result11
    (link CardPAKernel.Theory.pa target part11.rest 7 result12
    (link CardPAKernel.Theory.pa target part12.rest 10 result13
    (link CardPAKernel.Theory.pa target part13.rest 12 result14
    (link CardPAKernel.Theory.pa target part14.rest 2 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = 0) → False)) → False) → False) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))))) → ((∀ n0 : Nat, (n0 = n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  CardPAKernel.export_negative verified CardPAKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = 0)) → False) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0))) → False) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))) ∧ (∀ n0 : Nat, (n0 = n0))))))))))))))) :=
  CardPAKernel.export_correct verified CardPAKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end CardReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace CardReplay
open CardPAKernel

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

end CardReplay
