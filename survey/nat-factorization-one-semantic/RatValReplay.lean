-- Self-contained RatValKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace RatValKernel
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

end RatValKernel



namespace RatValKernel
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

end RatValKernel



namespace RatValKernel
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

end RatValKernel



namespace RatValKernel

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

end RatValKernel



namespace RatValKernel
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

end RatValKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace RatValKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``RatValKernel.Term.var
  | "z" => some ``RatValKernel.Term.zero
  | "s" => some ``RatValKernel.Term.succ
  | "+" => some ``RatValKernel.Term.add
  | "*" => some ``RatValKernel.Term.mul
  | "bot" => some ``RatValKernel.Form.bot
  | "=" => some ``RatValKernel.Form.eq
  | "in" => some ``RatValKernel.Form.mem
  | "imp" => some ``RatValKernel.Form.imp
  | "all" => some ``RatValKernel.Form.allN
  | "allS" => some ``RatValKernel.Form.allS
  | "refl" => some ``RatValKernel.Law.refl
  | "inj" => some ``RatValKernel.Law.injective
  | "nz" => some ``RatValKernel.Law.nonzero
  | "add0" => some ``RatValKernel.Law.addZero
  | "addS" => some ``RatValKernel.Law.addSucc
  | "mul0" => some ``RatValKernel.Law.mulZero
  | "mulS" => some ``RatValKernel.Law.mulSucc
  | "?" => some ``RatValKernel.Proof.hole
  | "hyp" => some ``RatValKernel.Proof.hyp
  | "law" => some ``RatValKernel.Proof.law
  | "intro" => some ``RatValKernel.Proof.intro
  | "mp" => some ``RatValKernel.Proof.app
  | "dne" => some ``RatValKernel.Proof.dne
  | "gen" => some ``RatValKernel.Proof.genN
  | "genS" => some ``RatValKernel.Proof.genS
  | "spec" => some ``RatValKernel.Proof.specN
  | "specS" => some ``RatValKernel.Proof.specS
  | "subst" => some ``RatValKernel.Proof.subst
  | "ind" => some ``RatValKernel.Proof.ind
  | "comp" => some ``RatValKernel.Proof.comp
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

end RatValKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace RatValKernel.ReplayBlock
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

end RatValKernel.ReplayBlock


namespace RatValReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : RatValKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n8
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
* 43 5
s 52
= 51 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 11
= 13 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
v n9
* 11 67
s 68
+ 69 3
s 43
* 71 5
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 13 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 49 87
all 88
all 89
v n5
s 91
+ 92 3
v n6
s 94
* 95 11
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 91
= 33 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 90 111
imp 112 7
imp 113 7
imp 42 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
v n7
+ 123 3
= 124 1
imp 125 7
all 126
imp 127 7
= 33 0
imp 128 129
= 5 0
imp 131 129
v n12
* 11 133
s 134
+ 135 3
= 136 73
imp 137 7
all 138
imp 139 7
+ 78 134
= 13 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 140 146
imp 147 7
imp 66 148
imp 49 149
all 150
all 151
s 5
+ 153 3
= 154 97
imp 155 7
all 156
imp 157 7
+ 102 5
= 33 159
imp 160 7
all 161
imp 162 7
imp 163 7
imp 158 164
imp 165 7
imp 166 7
imp 152 167
imp 168 7
imp 169 7
imp 42 170
imp 171 7
imp 172 7
all 173
imp 174 7
imp 175 7
all 176
imp 177 7
* 3 11
= 179 13
imp 180 7
imp 178 181
imp 182 7
imp 183 7
all 184
imp 185 7
= 4 123
imp 187 7
all 188
imp 189 7
imp 131 7
* 123 3
= 192 11
imp 193 7
all 194
imp 195 7
imp 196 7
imp 191 197
imp 190 198
imp 199 7
imp 186 200
imp 201 7
imp 202 7
imp 132 203
imp 204 7
imp 205 7
imp 130 206
imp 207 7
imp 208 7
all 209
imp 210 7
= 11 0
imp 128 212
= 91 0
imp 214 212
= 44 123
imp 216 7
all 217
imp 218 7
imp 219 149
all 220
all 221
* 92 11
s 223
= 154 224
imp 225 7
all 226
imp 227 7
* 3 224
+ 229 5
= 33 230
imp 231 7
all 232
imp 233 7
imp 234 7
imp 228 235
imp 236 7
imp 237 7
imp 222 238
imp 239 7
imp 240 7
imp 42 241
imp 242 7
imp 243 7
all 244
imp 245 7
imp 246 7
all 247
imp 248 7
= 179 94
imp 250 7
imp 249 251
imp 252 7
imp 253 7
all 254
imp 255 7
imp 214 7
imp 257 197
imp 190 258
imp 259 7
imp 256 260
imp 261 7
imp 262 7
imp 215 263
imp 264 7
imp 265 7
imp 213 266
imp 267 7
imp 268 7
all 269
imp 270 7
* 5 3
= 11 272
imp 271 273
imp 211 274
imp 122 275
all 276
all 277
all 278
imp 26 279
all 280
all 281
all 282"
noncomputable def certificate : RatValKernel.Proof :=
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
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
= 341 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 345 932
all 933
all 934
all 935
* 5 599
s 937
+ 938 1
= 939 288
imp 940 89
all 941
imp 942 89
+ 293 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 281 951
imp 266 952
all 953
all 954
= 752 249
imp 956 89
all 957
imp 958 89
+ 254 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 955 968
imp 969 89
imp 970 89
imp 262 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
= 752 889
imp 984 89
all 985
imp 986 89
+ 894 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 883 996
imp 997 89
imp 998 89
imp 262 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 606
imp 1008 89
all 1009
imp 1010 89
* 5 777
s 1012
+ 1013 1
= 1014 288
imp 1015 89
all 1016
imp 1017 89
+ 293 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 281 1026
imp 1011 1027
all 1028
all 1029
* 650 5
s 1031
= 752 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 89
imp 1030 1046
imp 1047 89
imp 1048 89
imp 262 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
* 1 127
= 5 1058
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1007 1065
all 1066
all 1067
all 1068
= 649 1032
imp 1070 89
all 1071
imp 1072 89
+ 1037 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1030 1082
imp 1083 89
imp 1084 89
imp 262 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1057 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
* 5 810
s 1100
+ 1101 1
= 1102 288
imp 1103 89
all 1104
imp 1105 89
+ 293 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 281 1114
imp 770 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 262 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 777 599
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 282 127
s 1138
+ 1139 1
+ 599 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 262 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 875 1172
all 1173
all 1174
all 1175
= 184 777
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 876 5
s 1184
= 649 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 262 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1011 1115
all 1211
all 1212
imp 1213 1046
imp 1214 89
imp 1215 89
imp 262 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 927
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 436 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 247 282
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 288
imp 1253 89
all 1254
imp 1255 89
+ 293 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 281 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 262 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 282 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 810
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 606
* 1296 5
s 1297
= 752 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 262 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 584
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 282 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 752 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 262 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 247 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 584
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 247 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 599 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 288
imp 1515 89
all 1516
imp 1517 89
+ 293 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 281 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 262 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1058 282
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 247 599
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 599 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 262 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 282
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 927 89
imp 1444 89
all 1620
imp 1621 89
imp 1622 206
all 1623
imp 1619 1624
all 1625
all 1626
imp 207 123
imp 927 1628
all 1629
all 1630
= 48 5
imp 1632 89
all 1633
imp 1634 89
imp 1635 206
all 1636
imp 371 119
imp 927 1638
all 1639
all 1640
= 59 51
imp 1642 89
all 1643
imp 1644 89
imp 1645 980
all 1646
= 25 51
imp 1648 89
all 1649
imp 1650 89
imp 1651 1624
all 1652
all 1653
= 51 0
imp 1655 1415
= 64 51
imp 1657 89
imp 1057 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1655 89
imp 1664 1482
imp 1480 1665
imp 1666 89
imp 1663 1667
imp 1668 89
imp 1669 89
imp 1656 1670
imp 1671 89
imp 1672 89
imp 1467 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 206
all 1679
all 1680
= 649 127
imp 1682 89
all 1683
imp 1684 89
s 161
+ 1686 1
= 1687 163
imp 1688 89
all 1689
imp 1690 89
imp 123 1691
imp 328 1692
imp 1685 1693
all 1694
all 1695
all 1696
all 1697
imp 1622 89
all 1699
imp 1700 89
all 1701
all 1702
imp 1609 89
all 1704
imp 1705 89
= 1 17
imp 1706 1707
all 1708
imp 1444 1709
all 1710
all 1711
all 1712
all 1713
imp 231 89
all 1715
imp 1716 89
imp 1717 206
all 1718
imp 371 371
imp 102 1720
all 1721
imp 1722 89
imp 92 1723
imp 1724 89
imp 1725 89
imp 102 1726
imp 1727 89
all 1728
+ 69 1
= 1730 127
imp 1731 89
imp 510 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 332 1740
all 1741
all 1742
= 1 127
imp 1233 1744
+ 341 5
= 1746 142
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 510 1751
imp 1752 89
imp 580 1753
imp 1754 89
imp 1745 1755
imp 1756 89
imp 1734 1757
all 1758
all 1759
all 1760
all 1761
imp 1415 1707
+ 70 5
= 1764 127
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 466 1769
imp 1770 89
imp 328 1771
imp 1772 89
imp 1763 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
all 1778
all 1779
imp 503 371
imp 584 1781
all 1782
imp 1783 89
imp 371 1784
imp 1785 89
imp 1786 89
imp 503 1787
imp 1788 89
imp 584 371
imp 503 1790
all 1791
imp 1792 89
imp 503 1793
imp 1794 89
imp 1795 89
imp 371 1796
imp 1797 89
imp 1789 1798
all 1799
all 1800
all 1801
= 341 18
imp 1803 89
all 1804
imp 1805 89
imp 1806 931
imp 345 1807
all 1808
all 1809
all 1810
imp 1806 345
imp 931 1812
all 1813
all 1814
all 1815
+ 17 163
+ 0 341
= 1817 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 927
all 1826
all 1827
* 282 5
+ 142 1829
+ 127 1283
= 1830 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
+ 127 1829
+ 17 1283
= 1839 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
= 1830 1840
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1847 1854
imp 1838 1855
all 1856
all 1857
all 1858
all 1859
* 142 5
+ 127 1861
+ 17 1428
= 1862 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
+ 17 1861
+ 127 1428
= 1871 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1870 1879
all 1880
all 1881
all 1882
= 1428 127
imp 1884 89
all 1885
imp 1886 89
imp 1870 1847
imp 1887 1888
all 1889
all 1890
all 1891
all 1892
imp 927 1825
all 1894
all 1895
imp 455 371
imp 584 1897
all 1898
imp 1899 89
imp 584 1900
imp 1901 89
imp 1902 89
imp 503 1903
imp 1904 89
imp 503 1897
all 1906
imp 1907 89
imp 584 1908
imp 1909 89
imp 1910 89
imp 371 1911
imp 1912 89
imp 1905 1913
imp 1838 1914
all 1915
all 1916
all 1917
all 1918
= 7 142
imp 1920 89
all 1921
imp 1922 89
+ 436 1
= 1924 142
imp 1925 89
imp 1923 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 580 1931
imp 1932 89
imp 1417 1933
imp 1934 89
imp 1734 1935
all 1936
all 1937
all 1938
all 1939
imp 1415 206
imp 328 1737
imp 1942 89
imp 1941 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
all 1948
all 1949
= 752 282
imp 1951 89
all 1952
imp 1953 89
* 142 127
+ 1955 17
= 1956 282
imp 1957 89
imp 1954 1958
imp 1959 89
= 7 282
imp 1961 89
all 1962
imp 1963 89
+ 1861 1
= 1965 282
imp 1966 89
imp 1964 1967
imp 1968 89
= 17 1
imp 1970 89
imp 1610 1971
imp 1972 89
imp 1969 1973
imp 1960 1974
all 1975
all 1976
all 1977
all 1978
all 1979
all 1980
imp 1757 1734
imp 1935 1982
imp 580 1983
all 1984
all 1985
all 1986
all 1987
imp 1757 1731
imp 1935 1989
all 1990
all 1991
all 1992
all 1993
+ 142 341
= 1817 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 1775 2002
all 2003
all 2004
all 2005
= 5 17
imp 1350 2007
= 184 142
imp 2009 89
all 2010
imp 2011 89
+ 1428 17
= 2013 127
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 447 2020
imp 2021 89
imp 2008 2022
imp 2023 89
imp 455 1790
all 2025
imp 2026 89
imp 503 2027
imp 2028 89
imp 2029 89
imp 584 2030
imp 2031 89
imp 1913 2032
imp 2024 2033
all 2034
all 2035
all 2036
all 2037
imp 1789 89
all 2039
imp 2040 89
imp 462 2041
all 2042
all 2043
all 2044
all 2041
all 2046
imp 927 1239
all 2048
all 2049
all 2050
= 341 282
imp 2052 89
all 2053
imp 2054 89
= 341 142
imp 2056 89
all 2057
imp 2058 89
= 59 599
imp 2060 89
all 2061
imp 2062 89
imp 455 584
imp 2063 2064
all 2065
imp 2066 89
imp 2059 2067
imp 2068 89
imp 2069 89
imp 2055 2070
imp 2071 89
* 17 282
= 59 2073
imp 2074 89
all 2075
imp 2076 89
* 17 142
= 59 2078
imp 2079 89
all 2080
imp 2081 89
* 17 127
= 59 2083
imp 2084 89
all 2085
imp 2086 89
imp 2082 2087
imp 2077 2088
imp 2072 2089
all 2090
all 2091
all 2092
all 2093
all 2094
imp 119 927
all 2096
all 2097
imp 371 980
imp 503 2099
all 2100
= 55 17
imp 2102 89
all 2103
imp 2104 89
imp 371 1645
imp 503 2106
all 2107
imp 2108 89
imp 97 2109
imp 2110 89
imp 2111 89
imp 2105 2112
imp 2113 89
imp 2101 2114
all 2115
all 2116
imp 503 980
imp 371 2118
all 2119
= 59 436
imp 2121 89
all 2122
imp 2123 89
imp 2124 503
imp 503 2124
imp 2126 89
imp 2125 2127
imp 2128 89
imp 2120 2129
all 2130
all 2131
all 2132
imp 584 980
imp 371 2134
all 2135
imp 2124 371
imp 371 2124
imp 2138 89
imp 2137 2139
imp 2140 89
imp 2136 2141
all 2142
all 2143
all 2144
imp 980 89
imp 2146 1744
imp 584 2147
all 2148
imp 2149 89
imp 1480 2150
imp 2151 89
imp 345 89
imp 349 89
imp 1482 2154
imp 2153 2155
imp 2152 2156
all 2157
all 2158
all 2159
= 247 606
imp 2161 89
all 2162
imp 2163 89
= 59 777
imp 2165 89
all 2166
imp 2167 89
= 1 606
imp 2146 2169
imp 2168 2170
all 2171
imp 2172 89
imp 2164 2173
imp 2174 89
= 282 0
imp 2176 89
+ 606 1
= 2178 51
imp 2179 89
all 2180
imp 2181 89
imp 2182 1350
imp 2176 1350
v n12
* 5 2185
s 2186
+ 2187 1
= 2188 288
imp 2189 89
all 2190
imp 2191 89
+ 293 2186
= 142 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 281 2200
imp 1292 2201
all 2202
all 2203
imp 2204 1312
imp 2205 89
imp 2206 89
imp 262 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
= 1379 599
imp 2216 89
imp 2215 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
* 606 1
= 2223 17
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2177 2228
imp 2164 2229
imp 2230 89
imp 2222 2231
imp 2232 89
imp 2233 89
imp 2184 2234
imp 2235 89
imp 2236 89
imp 2183 2237
imp 2238 89
imp 2182 1233
imp 1509 1233
imp 1180 2201
all 2242
all 2243
imp 2244 1367
imp 2245 89
imp 2246 89
imp 262 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 1588
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
= 2223 5
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 1553 2265
imp 2164 2266
imp 2267 89
imp 2260 2268
imp 2269 89
imp 2270 89
imp 2241 2271
imp 2272 89
imp 2273 89
imp 2240 2274
imp 2275 89
+ 127 17
= 2277 0
imp 2182 2278
* 282 142
= 2280 0
imp 2281 2278
+ 810 777
= 184 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 2201
all 2288
all 2289
+ 606 599
s 2291
* 2292 5
s 2293
= 752 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 127
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 89
imp 2290 2308
imp 2309 89
imp 2310 89
imp 262 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
* 1 69
* 599 282
= 2320 2321
imp 2322 89
imp 2319 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2281 89
= 2223 69
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2329 2334
imp 2164 2335
imp 2336 89
imp 2328 2337
imp 2338 89
imp 2339 89
imp 2282 2340
imp 2341 89
imp 2342 89
imp 2279 2343
imp 2344 89
imp 2276 2345
imp 2239 2346
imp 1553 2347
imp 2177 2348
imp 2175 2349
all 2350
all 2351
all 2352
all 2353
all 2354
all 2355
all 2356
imp 1415 89
imp 2281 1350
= 64 2321
imp 2360 89
imp 2215 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2329 2265
imp 2164 2367
imp 2368 89
imp 2366 2369
imp 2370 89
imp 2371 89
imp 2359 2372
imp 2373 89
imp 2374 89
imp 2183 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2176 1233
= 64 599
imp 2382 89
imp 2255 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2177 2265
imp 2164 2389
imp 2390 89
imp 2388 2391
imp 2392 89
imp 2393 89
imp 2381 2394
imp 2395 89
imp 2396 89
imp 2240 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2182 1415
imp 1011 2201
all 2404
all 2405
imp 2406 1046
imp 2407 89
imp 2408 89
imp 262 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 1588
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 2268
imp 2423 89
imp 2424 89
imp 1572 2425
imp 2426 89
imp 2427 89
imp 2403 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
= 17 8
imp 2433 2434
imp 2402 2435
imp 2380 2436
all 2437
all 2438
all 2439
imp 207 2440
imp 2358 2441
imp 2152 2442
all 2443
all 2444
all 2445
imp 875 332
all 2447
all 2448
imp 332 2449
all 2450
= 184 1296
imp 2452 89
all 2453
imp 2454 89
imp 2455 1027
all 2456
all 2457
s 650
* 2459 5
s 2460
= 752 2461
imp 2462 89
all 2463
imp 2464 89
* 1 2461
+ 2466 127
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
imp 2474 89
imp 2458 2475
imp 2476 89
imp 2477 89
imp 262 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
* 5 127
= 1 2487
imp 2486 2488
imp 1093 2489
all 2490
all 2491
all 2492
all 2493
imp 1493 89
all 2495
imp 2496 89
imp 2497 206
all 2498
all 2499
* 5 0
s 2501
+ 2502 1
= 2503 288
imp 2504 89
all 2505
imp 2506 89
+ 293 2501
= 142 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
imp 281 2515
imp 880 2516
all 2517
all 2518
imp 2519 996
imp 2520 89
imp 2521 89
imp 262 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 206
all 2531
all 2532
imp 1213 1082
imp 2534 89
imp 2535 89
imp 262 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2417 1418
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 1234 2265
imp 2164 2550
imp 2551 89
imp 2549 2552
imp 2553 89
imp 2554 89
imp 1417 2555
imp 2556 89
imp 2557 89
imp 2403 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
= 1 2083
imp 2563 2564
imp 2544 2565
all 2566
all 2567
all 2568
imp 1622 2569
imp 2152 2570
all 2571
all 2572
all 2573
= 64 142
imp 2575 89
imp 2255 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 1387 2265
imp 2164 2582
imp 2583 89
imp 2581 2584
imp 2585 89
imp 2586 89
imp 1351 2587
imp 2588 89
imp 2589 89
imp 2240 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
+ 650 1
= 2596 1185
imp 2597 89
all 2598
imp 2599 89
+ 1190 282
= 17 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
imp 1183 2609
imp 2610 89
imp 2611 89
imp 262 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
+ 876 1
= 2621 1298
imp 2622 89
all 2623
imp 2624 89
+ 1303 599
= 17 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2625 2631
imp 2632 89
imp 2633 89
imp 1295 2634
imp 2635 89
imp 2636 89
imp 262 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
+ 777 1
= 2646 51
imp 2647 89
all 2648
imp 2649 89
imp 2650 1415
v n13
* 5 2652
s 2653
+ 2654 1
= 2655 288
imp 2656 89
all 2657
imp 2658 89
+ 293 2653
= 142 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2659 2665
imp 2666 89
imp 281 2667
imp 1011 2668
all 2669
all 2670
imp 2671 1046
imp 2672 89
imp 2673 89
imp 262 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 1588
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
= 247 777
imp 2688 89
all 2689
imp 2690 89
* 777 1
= 2692 5
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 1553 2697
imp 2691 2698
imp 2699 89
imp 2687 2700
imp 2701 89
imp 2702 89
imp 1572 2703
imp 2704 89
imp 2705 89
imp 2651 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
= 1 1861
imp 2711 2712
imp 2645 2713
= 184 1249
imp 2715 89
all 2716
imp 2717 89
imp 2718 1527
all 2719
all 2720
s 777
* 2722 5
s 2723
= 649 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 142
= 17 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2737 89
imp 2721 2738
imp 2739 89
imp 2740 89
imp 262 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
+ 810 1
= 2750 51
imp 2751 89
all 2752
imp 2753 89
imp 2754 1415
v n14
* 5 2756
s 2757
+ 2758 1
= 2759 288
imp 2760 89
all 2761
imp 2762 89
+ 293 2757
= 142 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2763 2769
imp 2770 89
imp 281 2771
imp 1011 2772
all 2773
all 2774
imp 2775 1046
imp 2776 89
imp 2777 89
imp 262 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 1418
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
= 247 810
imp 2792 89
all 2793
imp 2794 89
* 810 1
= 2796 5
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 1234 2801
imp 2795 2802
imp 2803 89
imp 2791 2804
imp 2805 89
imp 2806 89
imp 1417 2807
imp 2808 89
imp 2809 89
imp 2755 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
* 282 17
= 1 2816
imp 2815 2817
imp 2749 2818
all 2819
imp 2406 1082
imp 2821 89
imp 2822 89
imp 262 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
+ 1249 1
= 2832 51
imp 2833 89
all 2834
imp 2835 89
imp 2836 1415
v n15
* 5 2838
s 2839
+ 2840 1
= 2841 288
imp 2842 89
all 2843
imp 2844 89
+ 293 2839
= 142 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2845 2851
imp 2852 89
imp 281 2853
imp 1011 2854
all 2855
all 2856
imp 2857 1046
imp 2858 89
imp 2859 89
imp 262 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 1418
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
= 247 1249
imp 2874 89
all 2875
imp 2876 89
* 1249 1
= 2878 5
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 1234 2883
imp 2877 2884
imp 2885 89
imp 2873 2886
imp 2887 89
imp 2888 89
imp 1417 2889
imp 2890 89
imp 2891 89
imp 2837 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 2564
imp 2831 2898
all 2899
all 2900
imp 2176 1415
imp 2417 2383
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 2391
imp 2908 89
imp 2909 89
imp 2902 2910
imp 2911 89
imp 2912 89
imp 2403 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
= 59 606
imp 2919 89
all 2920
imp 2921 89
= 1 599
imp 2146 2923
imp 2922 2924
all 2925
imp 2926 89
imp 1552 2927
imp 2928 89
= 599 0
imp 2930 1415
= 64 606
imp 2932 89
imp 2682 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2930 89
imp 2939 2697
imp 2691 2940
imp 2941 89
imp 2938 2942
imp 2943 89
imp 2944 89
imp 2931 2945
imp 2946 89
imp 2947 89
imp 2651 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2671 1082
imp 2954 89
imp 2955 89
imp 262 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
+ 1511 1
= 2965 51
imp 2966 89
all 2967
imp 2968 89
imp 2969 1415
v n16
* 5 2971
s 2972
+ 2973 1
= 2974 288
imp 2975 89
all 2976
imp 2977 89
+ 293 2972
= 142 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2978 2984
imp 2985 89
imp 281 2986
imp 1011 2987
all 2988
all 2989
imp 2990 1046
imp 2991 89
imp 2992 89
imp 262 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 1418
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
= 247 1511
imp 3007 89
all 3008
imp 3009 89
* 1511 1
= 3011 5
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 1234 3016
imp 3010 3017
imp 3018 89
imp 3006 3019
imp 3020 89
imp 3021 89
imp 1417 3022
imp 3023 89
imp 3024 89
imp 2970 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 2564
imp 2964 3031
all 3032
all 3033
all 3034
imp 2953 3035
imp 2175 3036
= 59 810
imp 3038 89
all 3039
imp 3040 89
= 1 777
imp 2146 3042
imp 3041 3043
all 3044
imp 3045 89
imp 2691 3046
imp 3047 89
+ 2185 1
= 3049 51
imp 3050 89
all 3051
imp 3052 89
imp 3053 1415
v n17
* 5 3055
s 3056
+ 3057 1
= 3058 288
imp 3059 89
all 3060
imp 3061 89
+ 293 3056
= 142 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
imp 281 3070
imp 1011 3071
all 3072
all 3073
imp 3074 1046
imp 3075 89
imp 3076 89
imp 262 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 1418
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
= 247 2185
imp 3091 89
all 3092
imp 3093 89
* 2185 1
= 3095 5
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 1234 3100
imp 3094 3101
imp 3102 89
imp 3090 3103
imp 3104 89
imp 3105 89
imp 1417 3106
imp 3107 89
imp 3108 89
imp 3054 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 2564
imp 2544 3115
all 3116
all 3117
all 3118
imp 2815 3119
imp 3048 3120
all 3121
hyp
spec 2573 282 3123
spec 3122 142 3124
spec 3037 1 3125
mp 2929 3126 3123
mp 2918 3127 3123
spec 2901 127 3128
spec 2820 17 3129
spec 2714 5 3130
mp 2620 3131 3123
mp 2595 3132 3123
intro 3133
intro 3134
intro 3135
gen 3136
gen 3137
gen 3138
intro 3139
gen 3140
gen 3141
gen 3142
intro 3143
imp 2455 1115
all 3145
all 3146
= 649 2461
imp 3148 89
all 3149
imp 3150 89
+ 2466 142
= 17 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 3159 89
imp 3147 3160
imp 3161 89
imp 3162 89
imp 262 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
= 1 267
imp 2563 3172
imp 3171 3173
all 3174
all 3175
imp 2568 3176
all 3177
imp 266 1027
all 3179
all 3180
= 649 249
imp 3182 89
all 3183
imp 3184 89
+ 254 142
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3185 3191
imp 3192 89
imp 3193 89
imp 3181 3194
imp 3195 89
imp 3196 89
imp 262 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 1586 1418
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 1234 1598
imp 1552 3211
imp 3212 89
imp 3210 3213
imp 3214 89
imp 3215 89
imp 1417 3216
imp 3217 89
imp 3218 89
imp 1571 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
* 0 17
= 1 3225
imp 3224 3226
imp 3205 3227
all 3228
all 3229
ind 2568
* 0 127
= 1 3232
spec 49 17 3123
refl 3225
law 3235
subst 3233 3225 0 3234 3236
imp 1586 1658
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 1664 1598
imp 1552 3243
imp 3244 89
imp 3242 3245
imp 3246 89
imp 3247 89
imp 1656 3248
imp 3249 89
imp 3250 89
imp 1571 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 2417 1658
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 1664 2265
imp 2164 3262
imp 3263 89
imp 3261 3264
imp 3265 89
imp 3266 89
imp 1656 3267
imp 3268 89
imp 3269 89
imp 2403 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 206
spec 1680 142 3123
spec 3276 1 3277
imp 1415 1233
= 64 17
imp 3280 89
imp 2255 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 2358 2265
imp 2164 3287
imp 3288 89
imp 3286 3289
imp 3290 89
imp 3291 89
imp 3279 3292
imp 3293 89
imp 3294 89
imp 2240 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 266 1115
all 3301
all 3302
imp 3303 968
imp 3304 89
imp 3305 89
imp 262 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 980
spec 982 127 3123
spec 3315 5 3316
mp 3205 3317 3123
subst 3300 5 51 3318 3123
mp 3256 3278 3319
subst 119 0 3225 3237 3320
intro 3321
intro 3322
gen 3323
gen 3324
mp 3230 3231 3325
imp 1378 89
all 3327
imp 770 1527
all 3329
all 3330
imp 3331 864
imp 3332 89
imp 3333 89
imp 262 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
spec 922 142 3123
spec 3345 17 3346
= 5 514
imp 2815 89
all 3349
imp 2897 89
all 3351
imp 3352 89
spec 1702 599 3123
spec 3353 1 3354
* 648 282
= 17 3356
= 127 1
+ 1 282
+ 5 599
= 3360 1
* 142 282
+ 3362 282
* 650 599
= 1 3364
= 3364 1
+ 51 142
* 3367 282
+ 51 282
* 3369 599
= 3370 1
+ 282 3362
+ 1 599
= 1503 3373
spec 15 282 3123
spec 3374 3362 3375
* 51 282
+ 3377 3362
* 51 599
* 282 599
+ 3379 3380
+ 1 3380
= 3381 3382
spec 56 282 3123
refl 3378
law 3385
subst 3383 3377 282 3384 3386
* 3369 1
+ 55 1283
= 3388 3389
+ 51 5
* 3391 1
+ 55 59
= 3392 3393
all 3394
spec 80 51 3123
spec 3395 142 3396
spec 3390 282 3397
subst 3371 3378 3372 3387 3398
subst 3371 3372 3363 3376 3399
* 1 599
= 3364 3401
= 650 1
+ 142 51
= 1344 3359
spec 15 142 3123
spec 3405 51 3406
+ 282 51
= 1 3408
= 3408 1
+ 142 0
s 3411
+ 282 0
s 3413
= 3414 208
add0 142
law 3416
refl 3412
law 3418
subst 3415 3411 142 3417 3419
addS 142 0
law 3421
subst 3410 3412 648 3420 3422
refl 3404
law 3424
subst 3409 3404 648 3423 3425
subst 3403 3404 3367 3407 3426
refl 3356
law 3428
subst 3402 648 3367 3427 3429
subst 3366 3368 3363 3400 3430
subst 3365 3356 3363 3431 3429
= 3360 3373
= 649 1298
imp 3434 89
all 3435
imp 3436 89
+ 1303 142
= 17 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3437 3443
imp 3444 89
imp 3445 89
imp 1530 3446
imp 3447 89
imp 3448 89
imp 262 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 2718 2201
all 3458
all 3459
= 2596 2724
imp 3461 89
all 3462
imp 3463 89
+ 2729 282
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3464 3470
imp 3471 89
imp 3472 89
imp 3460 3473
imp 3474 89
imp 3475 89
imp 262 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 1350 1415
imp 2868 2576
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 1387 2883
imp 2877 3491
imp 3492 89
imp 3490 3493
imp 3494 89
imp 3495 89
imp 3485 3496
imp 3497 89
imp 3498 89
imp 2837 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
= 1 3380
imp 3504 3505
imp 3484 3506
= 184 1511
imp 3508 89
all 3509
imp 3510 89
imp 3511 2668
all 3512
all 3513
s 810
* 3515 5
s 3516
= 649 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 142
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
imp 3530 89
imp 3514 3531
imp 3532 89
imp 3533 89
imp 262 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
* 599 606
= 1 3543
imp 3030 3544
imp 3542 3545
all 3546
spec 3547 5 3123
spec 3507 1 3548
mp 3457 3549 3123
mp 2815 3550 3123
refl 3359
law 3552
subst 3433 1 3362 3551 3553
subst 3361 3363 3356 3432 3554
imp 2754 2930
= 606 0
imp 3557 2930
= 184 2185
imp 3559 89
all 3560
imp 3561 89
imp 3562 2772
all 3563
all 3564
s 1249
* 3566 5
s 3567
= 752 3568
imp 3569 89
all 3570
imp 3571 89
* 1 3568
+ 3573 127
= 17 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3572 3579
imp 3580 89
imp 3581 89
imp 3565 3582
imp 3583 89
imp 3584 89
imp 262 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
= 64 777
imp 3594 89
imp 3593 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3557 89
imp 3601 2801
imp 2795 3602
imp 3603 89
imp 3600 3604
imp 3605 89
imp 3606 89
imp 3558 3607
imp 3608 89
imp 3609 89
imp 3556 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 2754 1350
* 17 606
= 3617 0
imp 3618 1350
imp 1292 2772
all 3620
all 3621
imp 3622 1312
imp 3623 89
imp 3624 89
imp 262 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
* 127 777
= 64 3634
imp 3635 89
imp 3633 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3618 89
imp 3642 2801
imp 2795 3643
imp 3644 89
imp 3641 3645
imp 3646 89
imp 3647 89
imp 3619 3648
imp 3649 89
imp 3650 89
imp 3616 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 2836 1509
= 3634 0
imp 3658 1509
imp 2718 2854
all 3660
all 3661
= 752 2724
imp 3663 89
all 3664
imp 3665 89
+ 2729 127
= 17 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3666 3672
imp 3673 89
imp 3674 89
imp 3662 3675
imp 3676 89
imp 3677 89
imp 262 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
* 142 810
= 64 3687
imp 3688 89
imp 3686 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3658 89
imp 3695 2883
imp 2877 3696
imp 3697 89
imp 3694 3698
imp 3699 89
imp 3700 89
imp 3659 3701
imp 3702 89
imp 3703 89
imp 3657 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 2836 1233
imp 1180 2854
all 3711
all 3712
imp 3713 1367
imp 3714 89
imp 3715 89
imp 262 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 2576
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 3493
imp 3730 89
imp 3731 89
imp 1351 3732
imp 3733 89
imp 3734 89
imp 3710 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
= 777 0
imp 3741 1415
= 64 810
imp 3743 89
imp 2868 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3741 89
imp 3750 2883
imp 2877 3751
imp 3752 89
imp 3749 3753
imp 3754 89
imp 3755 89
imp 3742 3756
imp 3757 89
imp 3758 89
imp 2837 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
= 127 8
imp 3764 3765
imp 3740 3766
imp 3709 3767
imp 2969 2176
= 3687 0
imp 3770 2176
imp 3511 2987
all 3772
all 3773
= 752 3517
imp 3775 89
all 3776
imp 3777 89
+ 3522 127
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 3774 3787
imp 3788 89
imp 3789 89
imp 262 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
* 282 1249
= 64 3799
imp 3800 89
imp 3798 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3770 89
imp 3807 3016
imp 3010 3808
imp 3809 89
imp 3806 3810
imp 3811 89
imp 3812 89
imp 3771 3813
imp 3814 89
imp 3815 89
imp 3769 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 2969 1233
imp 1180 2987
all 3823
all 3824
imp 3825 1367
imp 3826 89
imp 3827 89
imp 262 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 1588
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 1553 3016
imp 3010 3842
imp 3843 89
imp 3841 3844
imp 3845 89
imp 3846 89
imp 2241 3847
imp 3848 89
imp 3849 89
imp 3822 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
= 810 0
imp 3856 1415
= 64 1249
imp 3858 89
imp 3001 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3856 89
imp 3865 3016
imp 3010 3866
imp 3867 89
imp 3864 3868
imp 3869 89
imp 3870 89
imp 3857 3871
imp 3872 89
imp 3873 89
imp 2970 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
= 142 8
imp 3879 3880
imp 3855 3881
imp 3821 3882
all 3883
imp 3053 1350
= 3799 0
imp 3886 1350
imp 1292 3071
all 3888
all 3889
imp 3890 1312
imp 3891 89
imp 3892 89
imp 262 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
* 599 1511
= 64 3902
imp 3903 89
imp 3901 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3886 89
imp 3910 3100
imp 3094 3911
imp 3912 89
imp 3909 3913
imp 3914 89
imp 3915 89
imp 3887 3916
imp 3917 89
imp 3918 89
imp 3885 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3053 1233
imp 1180 3071
all 3926
all 3927
imp 3928 1367
imp 3929 89
imp 3930 89
imp 262 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 2383
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 2177 3100
imp 3094 3945
imp 3946 89
imp 3944 3947
imp 3948 89
imp 3949 89
imp 2381 3950
imp 3951 89
imp 3952 89
imp 3925 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
= 1249 0
imp 3959 1415
= 64 1511
imp 3961 89
imp 3085 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3959 89
imp 3968 3100
imp 3094 3969
imp 3970 89
imp 3967 3971
imp 3972 89
imp 3973 89
imp 3960 3974
imp 3975 89
imp 3976 89
imp 3054 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 2434
imp 3958 3983
imp 3924 3984
all 3985
all 3986
= 59 1249
imp 3988 89
all 3989
imp 3990 89
= 1 810
imp 2146 3992
imp 3991 3993
all 3994
imp 3995 89
imp 2795 3996
imp 3997 89
+ 2652 1
= 3999 51
imp 4000 89
all 4001
imp 4002 89
imp 4003 1350
* 599 142
= 4005 0
imp 4006 1350
v n18
* 5 4008
s 4009
+ 4010 1
= 4011 288
imp 4012 89
all 4013
imp 4014 89
+ 293 4009
= 142 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4015 4021
imp 4022 89
imp 281 4023
imp 1292 4024
all 4025
all 4026
imp 4027 1312
imp 4028 89
imp 4029 89
imp 262 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
* 606 282
= 64 4039
imp 4040 89
imp 4038 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
= 247 2652
imp 4047 89
all 4048
imp 4049 89
imp 4006 89
* 2652 1
= 4052 5
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4050 4058
imp 4059 89
imp 4046 4060
imp 4061 89
imp 4062 89
imp 4007 4063
imp 4064 89
imp 4065 89
imp 4004 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4003 1233
imp 2930 1233
imp 1180 4024
all 4074
all 4075
imp 4076 1367
imp 4077 89
imp 4078 89
imp 262 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 2933
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 2939 4057
imp 4050 4093
imp 4094 89
imp 4092 4095
imp 4096 89
imp 4097 89
imp 4073 4098
imp 4099 89
imp 4100 89
imp 4072 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4003 1415
imp 1011 4024
all 4108
all 4109
imp 4110 1046
imp 4111 89
imp 4112 89
imp 262 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 1588
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 1553 4057
imp 4050 4127
imp 4128 89
imp 4126 4129
imp 4130 89
imp 4131 89
imp 1572 4132
imp 4133 89
imp 4134 89
imp 4107 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 2434
imp 4106 4141
imp 4071 4142
all 4143
all 4144
all 4145
imp 207 4146
imp 1234 4147
imp 3998 4148
= 59 1511
imp 4150 89
all 4151
imp 4152 89
= 1 1249
imp 2146 4154
imp 4153 4155
all 4156
imp 4157 89
imp 2877 4158
imp 4159 89
+ 2756 1
= 4161 51
imp 4162 89
all 4163
imp 4164 89
imp 4165 1350
v n19
* 5 4167
s 4168
+ 4169 1
= 4170 288
imp 4171 89
all 4172
imp 4173 89
+ 293 4168
= 142 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
imp 281 4182
imp 1292 4183
all 4184
all 4185
imp 4186 1312
imp 4187 89
imp 4188 89
imp 262 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 2361
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 247 2756
imp 4203 89
all 4204
imp 4205 89
* 2756 1
= 4207 5
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 2329 4212
imp 4206 4213
imp 4214 89
imp 4202 4215
imp 4216 89
imp 4217 89
imp 2359 4218
imp 4219 89
imp 4220 89
imp 4166 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4165 1233
imp 1180 4183
all 4228
all 4229
imp 4230 1367
imp 4231 89
imp 4232 89
imp 262 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 2383
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 2177 4212
imp 4206 4247
imp 4248 89
imp 4246 4249
imp 4250 89
imp 4251 89
imp 2381 4252
imp 4253 89
imp 4254 89
imp 4227 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4165 1415
imp 1011 4183
all 4262
all 4263
imp 4264 1046
imp 4265 89
imp 4266 89
imp 262 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 1588
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 1553 4212
imp 4206 4281
imp 4282 89
imp 4280 4283
imp 4284 89
imp 4285 89
imp 1572 4286
imp 4287 89
imp 4288 89
imp 4261 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 2434
imp 4260 4295
imp 4226 4296
all 4297
all 4298
all 4299
imp 207 4300
imp 2358 4301
imp 4160 4302
all 4303
spec 2445 606 3123
spec 4304 5 4305
spec 4149 599 4306
mp 3048 4307 3123
= 0 5
= 0 1
imp 4310 89
imp 332 4311
spec 204 0 3123
spec 4312 5 4313
imp 3460 3675
imp 4315 89
imp 4316 89
imp 262 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 332
imp 770 2668
all 4327
all 4328
imp 4329 864
imp 4330 89
imp 4331 89
imp 262 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 332
all 4341
= 319 606
imp 4343 89
all 4344
imp 4345 89
spec 2450 599 3123
= 0 599
imp 4348 89
= 2 606
imp 4350 89
all 4351
imp 4352 89
imp 4311 332
imp 112 4354
spec 225 0 3123
spec 4355 599 4356
spec 112 599 3123
mp 4353 4357 4358
refl 0
law 4360
subst 206 0 599 3123 4361
mp 2930 3123 4362
intro 4363
mp 4349 4359 4364
mp 4346 4347 4365
spec 4342 142 4366
spec 4326 5 4367
mp 3457 4368 3123
mp 328 4314 4369
refl 5
law 4371
subst 1707 5 0 3123 4372
mp 4309 4370 4373
intro 4374
mp 2358 4308 4375
mp 2939 4376 3123
spec 3987 17 4377
spec 3884 1 4378
spec 3768 282 4379
imp 1415 1509
imp 3686 3281
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 2358 2883
imp 2877 4387
imp 4388 89
imp 4386 4389
imp 4390 89
imp 4391 89
imp 4381 4392
imp 4393 89
imp 4394 89
imp 3657 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
= 184 3515
imp 4401 89
all 4402
imp 4403 89
imp 4404 1527
all 4405
all 4406
s 1296
* 4408 5
s 4409
= 2621 4410
imp 4411 89
all 4412
imp 4413 89
* 1 4410
+ 4415 599
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
imp 4423 89
imp 4407 4424
imp 4425 89
imp 4426 89
imp 262 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
= 184 3566
imp 4436 89
all 4437
imp 4438 89
imp 4439 2201
all 4440
all 4441
s 2722
* 4443 5
s 4444
= 752 4445
imp 4446 89
all 4447
imp 4448 89
* 1 4445
+ 4450 127
= 17 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4449 4456
imp 4457 89
imp 4458 89
imp 4442 4459
imp 4460 89
imp 4461 89
imp 262 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
= 1 3617
imp 4470 4471
imp 3484 4472
s 1511
= 184 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 2668
all 4479
all 4480
s 3515
* 4482 5
s 4483
= 752 4484
imp 4485 89
all 4486
imp 4487 89
* 1 4484
+ 4489 127
= 17 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4488 4495
imp 4496 89
imp 4497 89
imp 4481 4498
imp 4499 89
imp 4500 89
imp 262 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
= 1 1012
imp 4509 4510
imp 3542 4511
all 4512
imp 2775 1082
imp 4514 89
imp 4515 89
imp 262 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 2455 2772
all 4525
all 4526
imp 4527 2475
imp 4528 89
imp 4529 89
imp 262 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
= 1 1100
imp 4538 4539
imp 4524 4540
all 4541
all 4542
spec 2493 599 3123
spec 4543 142 4544
spec 4513 5 4545
spec 4473 127 4546
mp 3457 4547 3123
mp 4435 4548 3123
subst 4400 127 937 4549 3123
mp 3656 4380 4550
mp 2815 4551 3123
mp 3615 4552 3123
subst 3358 3359 3356 3555 4553
mp 3357 3123 4554
intro 4555
gen 4556
mp 3350 3355 4557
intro 4558
dne 4559
mp 3348 3123 4560
intro 4561
gen 4562
mp 3328 3347 4563
intro 4564
dne 4565
mp 3172 3123 4566
intro 4567
* 183 0
* 386 0
= 4570 391
= 1 142
imp 2182 1509
imp 1468 1509
imp 4325 1471
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 1481 2265
imp 2164 4580
imp 4581 89
imp 4579 4582
imp 4583 89
imp 4584 89
imp 4574 4585
imp 4586 89
imp 4587 89
imp 4573 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 2682 1471
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 1481 2697
imp 2691 4599
imp 4600 89
imp 4598 4601
imp 4602 89
imp 4603 89
imp 1469 4604
imp 4605 89
imp 4606 89
imp 2651 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 206
spec 2499 282 3123
spec 4613 127 4614
imp 2650 2176
imp 1415 2176
imp 3514 3787
imp 4618 89
imp 4619 89
imp 262 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 3281
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 2358 2697
imp 2691 4634
imp 4635 89
imp 4633 4636
imp 4637 89
imp 4638 89
imp 4617 4639
imp 4640 89
imp 4641 89
imp 4616 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
subst 4647 142 0 3123 3123
mp 4593 4615 4648
refl 127
law 4650
subst 4572 127 0 4649 4651
refl 4569
law 4653
subst 4571 0 127 4652 4654
= 1 4570
= 4570 1
+ 51 17
* 4658 0
mul0 4658
law 4660
* 1 0
= 4570 4662
= 386 1
+ 17 51
+ 1 127
= 128 4666
spec 15 17 3123
spec 4667 51 4668
+ 127 51
= 1 4670
= 4670 1
+ 17 0
s 4673
+ 127 0
s 4675
= 4676 208
add0 17
law 4678
refl 4674
law 4680
subst 4677 4673 17 4679 4681
addS 17 0
law 4683
subst 4672 4674 183 4682 4684
refl 4665
law 4686
subst 4671 4665 183 4685 4687
subst 4664 4665 4658 4669 4688
subst 4663 183 4658 4689 4654
subst 4657 4659 0 4661 4690
subst 4656 4569 0 4691 4654
subst 4310 4569 267 4655 4692
imp 2417 1471
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 4582
imp 4699 89
imp 4700 89
imp 1469 4701
imp 4702 89
imp 4703 89
imp 2403 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
spec 4613 1 4614
imp 2650 1233
imp 1180 2668
all 4712
all 4713
imp 4714 1367
imp 4715 89
imp 4716 89
imp 262 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 3281
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 4636
imp 4731 89
imp 4732 89
imp 3279 4733
imp 4734 89
imp 4735 89
imp 4711 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 2455 2516
all 4742
all 4743
imp 4744 3160
imp 4745 89
imp 4746 89
imp 262 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
= 184 2722
imp 4756 89
all 4757
imp 4758 89
imp 4759 2516
all 4760
all 4761
s 876
* 4763 5
s 4764
= 752 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 127
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
imp 4778 89
imp 4762 4779
imp 4780 89
imp 4781 89
imp 262 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 206
spec 2532 17 3123
spec 4791 5 4792
imp 4759 302
all 4794
all 4795
= 2596 4765
imp 4797 89
all 4798
imp 4799 89
+ 4770 282
= 17 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4800 4806
imp 4807 89
imp 4808 89
imp 4796 4809
imp 4810 89
imp 4811 89
imp 262 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
subst 4820 142 0 3123 3123
mp 4755 4793 4821
subst 4741 5 0 4822 3123
mp 4709 4710 4823
subst 119 0 267 4693 4824
mp 3172 3123 4825
intro 4826
mp 1553 4568 4827
intro 4828
dne 4829
intro 4830
intro 4831
gen 4832
gen 4833
intro 4834
gen 4835
mp 3178 3326 4836
intro 4837
intro 4838
gen 4839
gen 4840
gen 4841
mp 2574 3144 4842
intro 4843
imp 1011 2516
all 4845
all 4846
imp 4847 1046
imp 4848 89
imp 4849 89
imp 262 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
= 5 4662
imp 4859 89
imp 4858 4860
imp 4861 89
imp 4862 89
all 4863
imp 4744 2475
imp 4865 89
imp 4866 89
imp 262 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 1180 2516
all 4876
all 4877
imp 4878 1367
imp 4879 89
imp 4880 89
imp 262 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 4860
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4875 4894
imp 4864 89
imp 2530 4896
all 4897
spec 1068 0 3123
spec 4898 5 4899
spec 4895 1 4900
mp 2530 4901 3123
mul0 1
law 4903
subst 1970 4662 0 4904 3123
intro 4905
mp 4859 3123 3123
intro 4907
intro 4908
mp 4861 3123 4909
intro 4910
dne 4911
mp 4859 4906 4912
intro 4913
mp 4858 3123 3123
intro 4915
intro 4916
mp 4861 3123 4917
intro 4918
dne 4919
mp 4858 4914 4920
intro 4921
mp 4862 4922 3123
mp 1415 3123 4923
intro 4924
gen 4925
mp 4864 4902 4926
intro 4927
dne 4928
intro 4929
gen 4930
gen 4931
mp 2533 4844 4932
intro 4933
imp 1414 1233
imp 1468 1233
imp 1183 1367
imp 4937 89
imp 4938 89
imp 262 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 1471
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 1481 1433
imp 1427 4953
imp 4954 89
imp 4952 4955
imp 4956 89
imp 4957 89
imp 4936 4958
imp 4959 89
imp 4960 89
imp 4935 4961
imp 4962 89
imp 4963 1233
imp 1348 1415
imp 1279 1471
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 1481 1288
imp 1248 4971
imp 4972 89
imp 4970 4973
imp 4974 89
imp 4975 89
imp 1469 4976
imp 4977 89
imp 4978 89
imp 4965 4979
imp 4980 89
imp 4981 1415
all 4982
spec 1496 17 3123
spec 4983 5 4984
spec 4964 1 4985
mp 1493 4986 3123
mp 1415 3123 4987
intro 4988
gen 4989
mp 2496 3123 4990
intro 4991
dne 4992
intro 4993
gen 4994
gen 4995
mp 2500 4934 4996
intro 4997
* 142 599
s 4999
+ 5000 1
= 5001 2461
imp 5002 89
all 5003
imp 5004 89
+ 2466 4999
= 17 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5005 5011
imp 5012 89
imp 5013 89
imp 2458 5014
imp 5015 89
imp 5016 89
imp 262 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 4759 1115
all 5026
all 5027
= 649 4765
imp 5029 89
all 5030
imp 5031 89
+ 4770 142
= 17 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5032 5038
imp 5039 89
imp 5040 89
imp 5028 5041
imp 5042 89
imp 5043 89
imp 262 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5028 4779
imp 5053 89
imp 5054 89
imp 262 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 119
imp 5052 5064
imp 4404 1265
all 5066
all 5067
= 649 4410
imp 5069 89
all 5070
imp 5071 89
+ 4415 142
= 17 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
imp 5080 89
imp 5068 5081
imp 5082 89
imp 5083 89
imp 262 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
= 752 4410
imp 5093 89
all 5094
imp 5095 89
+ 4415 127
= 17 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5096 5102
imp 5103 89
imp 5104 89
imp 5068 5105
imp 5106 89
imp 5107 89
imp 262 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 119
imp 5092 5117
all 5118
imp 1575 1082
imp 5120 89
imp 5121 89
imp 262 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 1586 119
imp 5130 5131
all 5132
all 5133
spec 1098 127 3123
spec 5134 183 5135
spec 5119 1 5136
spec 5065 2487 5137
mp 2486 5138 3123
* 127 606
s 5140
+ 5141 1
= 5142 4765
imp 5143 89
all 5144
imp 5145 89
+ 4770 5140
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
imp 5154 89
imp 5028 5155
imp 5156 89
imp 5157 89
imp 262 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 4947 5166
imp 770 1265
all 5168
all 5169
imp 5170 864
imp 5171 89
imp 5172 89
imp 262 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 880 1265
all 5182
all 5183
s 3634
+ 5185 1
= 5186 889
imp 5187 89
all 5188
imp 5189 89
+ 894 3634
= 17 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5190 5196
imp 5197 89
imp 5198 89
imp 5184 5199
imp 5200 89
imp 5201 89
imp 262 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5181 5210
all 5211
spec 917 127 3123
spec 5212 17 5213
spec 5167 5 5214
mp 1093 5215 3123
mp 5025 5139 5216
intro 5217
intro 5218
gen 5219
gen 5220
gen 5221
gen 5222
mp 2494 4998 5223
intro 5224
imp 1007 332
all 5226
imp 2448 5227
all 5228
imp 979 332
all 5230
ind 2448
= 1 5
imp 266 860
all 5234
all 5235
imp 5236 968
imp 5237 89
imp 5238 89
imp 262 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 980
spec 982 5 3123
spec 5248 1 5249
mp 979 5250 3123
refl 1
law 5252
subst 5233 1 51 5251 5253
spec 107 51 3123
subst 332 51 1 5254 5255
intro 5256
gen 5257
mp 5231 5232 5258
* 1 142
= 5 5260
imp 5261 89
imp 4947 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 2486 5267
imp 880 1115
all 5269
all 5270
imp 5271 996
imp 5272 89
imp 5273 89
imp 262 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
* 1 282
= 5 5283
imp 5284 89
imp 1279 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5282 5290
all 5291
spec 1068 17 3123
spec 5292 5 5293
spec 5268 1 5294
mp 1007 5295 3123
mp 1059 3123 3123
intro 5297
intro 5298
mp 1061 3123 5299
intro 5300
dne 5301
subst 1707 5 1058 5302 4372
spec 339 1 3123
spec 338 127 5304
imp 4947 332
spec 5306 1 3123
mp 1057 3123 3123
intro 5308
intro 5309
mp 1061 3123 5310
intro 5311
dne 5312
mp 1057 5307 5313
mp 332 5305 5314
mp 447 5315 3123
subst 332 1058 5 5303 5316
mp 328 3123 5317
intro 5318
gen 5319
mp 1064 5296 5320
intro 5321
dne 5322
intro 5323
gen 5324
intro 5325
gen 5326
mp 5229 5259 5327
intro 5328
gen 5329
mp 2451 5225 5330
intro 5331
= 127 18
imp 4725 2383
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 2177 2697
imp 2691 5339
imp 5340 89
imp 5338 5341
imp 5342 89
imp 5343 89
imp 2381 5344
imp 5345 89
imp 5346 89
imp 4711 5347
imp 5348 89
imp 5349 89
all 5350
= 142 2277
imp 2754 2176
* 606 599
= 5354 0
imp 5355 2176
imp 3511 2772
all 5357
all 5358
imp 5359 3787
imp 5360 89
imp 5361 89
imp 262 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
* 777 606
= 64 5371
imp 5372 89
imp 5370 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5355 89
imp 5379 2801
imp 2795 5380
imp 5381 89
imp 5378 5382
imp 5383 89
imp 5384 89
imp 5356 5385
imp 5386 89
imp 5387 89
imp 5353 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
= 5371 0
imp 5394 1415
* 810 777
= 64 5396
imp 5397 89
imp 2868 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5394 89
imp 5404 2883
imp 2877 5405
imp 5406 89
imp 5403 5407
imp 5408 89
imp 5409 89
imp 5395 5410
imp 5411 89
imp 5412 89
imp 2837 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
+ 142 127
= 1 5419
imp 5418 5420
imp 2650 2278
= 2321 0
imp 5423 2278
imp 2287 2668
all 5425
all 5426
imp 5427 2308
imp 5428 89
imp 5429 89
imp 262 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 2320 5354
imp 5439 89
imp 5438 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5423 89
= 2692 69
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5446 5451
imp 2691 5452
imp 5453 89
imp 5445 5454
imp 5455 89
imp 5456 89
imp 5424 5457
imp 5458 89
imp 5459 89
imp 5422 5460
imp 5461 89
= 5419 0
imp 2754 5463
imp 5355 5463
+ 1249 810
= 184 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 2772
all 5471
all 5472
+ 777 606
s 5474
* 5475 5
s 5476
= 752 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 127
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
imp 5490 89
imp 5473 5491
imp 5492 89
imp 5493 89
imp 262 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 5373
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 5382
imp 5508 89
imp 5509 89
imp 5465 5510
imp 5511 89
imp 5512 89
imp 5464 5513
imp 5514 89
= 5396 0
imp 5516 1415
* 1249 810
= 64 5518
imp 5519 89
imp 3001 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5516 89
imp 5526 3016
imp 3010 5527
imp 5528 89
imp 5525 5529
imp 5530 89
imp 5531 89
imp 5517 5532
imp 5533 89
imp 5534 89
imp 2970 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
+ 282 142
= 1 5541
imp 5540 5542
all 5543
imp 5515 5544
= 5518 0
imp 5546 1415
* 1511 1249
= 64 5548
imp 5549 89
imp 3085 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5546 89
imp 5556 3100
imp 3094 5557
imp 5558 89
imp 5555 5559
imp 5560 89
imp 5561 89
imp 5547 5562
imp 5563 89
imp 5564 89
imp 3054 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 1707
all 5571
imp 5415 5572
all 5573
imp 4140 1707
all 5575
imp 3027 5576
all 5577
all 5578
spec 1713 606 3123
spec 5579 2321 5580
spec 5574 2277 5581
spec 5545 59 5582
imp 2650 1350
imp 2930 1350
imp 1292 2668
all 5586
all 5587
imp 5588 1312
imp 5589 89
imp 5590 89
imp 262 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
= 1379 606
imp 5600 89
imp 5599 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
= 2692 17
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 2939 5611
imp 2691 5612
imp 5613 89
imp 5606 5614
imp 5615 89
imp 5616 89
imp 5585 5617
imp 5618 89
imp 5619 89
imp 5584 5620
imp 5621 89
imp 2754 1509
imp 3557 1509
imp 2718 2772
all 5625
all 5626
imp 5627 3675
imp 5628 89
imp 5629 89
imp 262 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
= 1058 777
imp 5639 89
imp 5638 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
= 2796 127
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 3601 5650
imp 2795 5651
imp 5652 89
imp 5645 5653
imp 5654 89
imp 5655 89
imp 5624 5656
imp 5657 89
imp 5658 89
imp 5623 5659
imp 5660 89
imp 3633 2933
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 2939 2801
imp 2795 5667
imp 5668 89
imp 5666 5669
imp 5670 89
imp 5671 89
imp 5585 5672
imp 5673 89
imp 5674 89
imp 3616 5675
imp 5676 89
* 1 163
= 5678 5371
imp 5679 89
imp 5502 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
= 2796 163
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5379 5690
imp 2795 5691
imp 5692 89
imp 5685 5693
imp 5694 89
imp 5695 89
imp 5465 5696
imp 5697 89
imp 5698 89
imp 5464 5699
imp 5700 89
imp 5677 5701
imp 5661 5702
imp 2939 5703
imp 3601 5704
imp 3998 5705
imp 2836 2176
imp 3741 2176
imp 3511 2854
all 5709
all 5710
imp 5711 3787
imp 5712 89
imp 5713 89
imp 262 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
= 1379 810
imp 5723 89
imp 5722 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
= 2878 17
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 3750 5734
imp 2877 5735
imp 5736 89
imp 5729 5737
imp 5738 89
imp 5739 89
imp 5708 5740
imp 5741 89
imp 5742 89
imp 5707 5743
imp 5744 89
imp 3686 3595
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 3601 2883
imp 2877 5751
imp 5752 89
imp 5750 5753
imp 5754 89
imp 5755 89
imp 5624 5756
imp 5757 89
imp 5758 89
imp 3657 5759
imp 5760 89
= 5541 0
imp 2836 5762
imp 5394 5762
+ 1511 1249
= 184 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 2854
all 5770
all 5771
s 2283
* 5773 5
s 5774
= 752 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 127
= 17 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
imp 5788 89
imp 5772 5789
imp 5790 89
imp 5791 89
imp 262 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
= 2320 5396
imp 5801 89
imp 5800 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
= 2878 69
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5404 5812
imp 2877 5813
imp 5814 89
imp 5807 5815
imp 5816 89
imp 5817 89
imp 5764 5818
imp 5819 89
imp 5820 89
imp 5763 5821
imp 5822 89
imp 5761 5823
imp 5745 5824
imp 3601 5825
imp 3750 5826
imp 4160 5827
all 5828
= 59 2185
imp 5830 89
all 5831
imp 5832 89
= 1 1511
imp 2146 5834
imp 5833 5835
all 5836
imp 5837 89
imp 3010 5838
imp 5839 89
imp 2969 2930
imp 3856 2930
imp 3562 2987
all 5843
all 5844
imp 5845 3582
imp 5846 89
imp 5847 89
imp 262 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
= 1379 1249
imp 5857 89
imp 5856 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
= 3011 17
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 3865 5868
imp 3010 5869
imp 5870 89
imp 5863 5871
imp 5872 89
imp 5873 89
imp 5842 5874
imp 5875 89
imp 5876 89
imp 5841 5877
imp 5878 89
imp 3741 1233
imp 3836 3744
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 3750 3016
imp 3010 5886
imp 5887 89
imp 5885 5888
imp 5889 89
imp 5890 89
imp 5880 5891
imp 5892 89
imp 5893 89
imp 3822 5894
imp 5895 89
+ 599 17
= 5897 0
imp 2969 5898
imp 5516 5898
+ 2185 777
= 184 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 2987
all 5906
all 5907
+ 1249 599
s 5909
* 5910 5
s 5911
= 752 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 127
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
imp 5925 89
imp 5908 5926
imp 5927 89
imp 5928 89
imp 262 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
= 2320 5518
imp 5938 89
imp 5937 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
= 3011 69
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5526 5949
imp 3010 5950
imp 5951 89
imp 5944 5952
imp 5953 89
imp 5954 89
imp 5900 5955
imp 5956 89
imp 5957 89
imp 5899 5958
imp 5959 89
imp 5896 5960
imp 5879 5961
imp 3750 5962
imp 3865 5963
imp 5840 5964
all 5965
all 5966
= 59 2652
imp 5968 89
all 5969
imp 5970 89
= 1 2185
imp 2146 5972
imp 5971 5973
all 5974
imp 5975 89
imp 3094 5976
imp 5977 89
imp 3959 1350
= 1379 1511
imp 5980 89
imp 3901 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
= 3095 17
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 3968 5991
imp 3094 5992
imp 5993 89
imp 5986 5994
imp 5995 89
imp 5996 89
imp 5979 5997
imp 5998 89
imp 5999 89
imp 3885 6000
imp 6001 89
imp 3856 1233
imp 3939 3859
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 3865 3100
imp 3094 6009
imp 6010 89
imp 6008 6011
imp 6012 89
imp 6013 89
imp 6003 6014
imp 6015 89
imp 6016 89
imp 3925 6017
imp 6018 89
imp 3053 2278
imp 5546 2278
imp 2287 3071
all 6022
all 6023
imp 6024 2308
imp 6025 89
imp 6026 89
imp 262 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
= 2320 5548
imp 6036 89
imp 6035 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
= 3095 69
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 5556 6047
imp 3094 6048
imp 6049 89
imp 6042 6050
imp 6051 89
imp 6052 89
imp 6021 6053
imp 6054 89
imp 6055 89
imp 6020 6056
imp 6057 89
imp 6019 6058
imp 6002 6059
imp 3865 6060
imp 3968 6061
imp 5978 6062
all 6063
all 6064
all 6065
= 59 2756
imp 6067 89
all 6068
imp 6069 89
= 1 2652
imp 2146 6071
imp 6070 6072
all 6073
imp 6074 89
imp 4050 6075
imp 6076 89
= 1511 0
imp 6078 89
imp 6078 1350
= 1379 2185
imp 6081 89
imp 4038 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
= 4052 17
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6079 6092
imp 4050 6093
imp 6094 89
imp 6087 6095
imp 6096 89
imp 6097 89
imp 6080 6098
imp 6099 89
imp 6100 89
imp 4004 6101
imp 6102 89
imp 4087 1588
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 4129
imp 6109 89
imp 6110 89
imp 2241 6111
imp 6112 89
imp 6113 89
imp 4072 6114
imp 6115 89
imp 4003 2278
* 1511 142
= 6118 0
imp 6119 2278
imp 2287 4024
all 6121
all 6122
imp 6123 2308
imp 6124 89
imp 6125 89
imp 262 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
* 2185 282
= 2320 6135
imp 6136 89
imp 6134 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6119 89
= 4052 69
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6143 6148
imp 4050 6149
imp 6150 89
imp 6142 6151
imp 6152 89
imp 6153 89
imp 6120 6154
imp 6155 89
imp 6156 89
imp 6117 6157
imp 6158 89
imp 6116 6159
imp 6103 6160
imp 1553 6161
imp 6079 6162
imp 6077 6163
all 6164
all 6165
all 6166
all 6167
= 59 2838
imp 6169 89
all 6170
imp 6171 89
= 1 2756
imp 2146 6173
imp 6172 6174
all 6175
imp 6176 89
imp 4206 6177
imp 6178 89
imp 4197 2217
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
= 4207 17
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 2177 6189
imp 4206 6190
imp 6191 89
imp 6184 6192
imp 6193 89
imp 6194 89
imp 2184 6195
imp 6196 89
imp 6197 89
imp 4166 6198
imp 6199 89
imp 4241 1588
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 4283
imp 6206 89
imp 6207 89
imp 2241 6208
imp 6209 89
imp 6210 89
imp 4227 6211
imp 6212 89
imp 4165 2278
imp 2287 4183
all 6215
all 6216
imp 6217 2308
imp 6218 89
imp 6219 89
imp 262 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 2323
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
= 4207 69
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 2329 6238
imp 4206 6239
imp 6240 89
imp 6233 6241
imp 6242 89
imp 6243 89
imp 2282 6244
imp 6245 89
imp 6246 89
imp 6214 6247
imp 6248 89
imp 6213 6249
imp 6200 6250
imp 1553 6251
imp 2177 6252
imp 6179 6253
all 6254
all 6255
all 6256
all 6257
all 6258
spec 2356 606 3123
spec 6259 599 6260
spec 6168 282 6261
spec 6066 127 6262
spec 5967 17 6263
spec 5829 5 6264
spec 5706 1 6265
mp 3048 6266 3123
mp 2939 6267 3123
mp 2177 6268 3123
mp 5622 6269 3123
mp 5349 6270 3123
mp 5462 5583 6271
spec 5421 142 6272
mp 5393 6273 3123
mp 5352 3123 6274
intro 6275
gen 6276
mp 5351 3123 6277
intro 6278
dne 6279
mp 5333 3123 6280
intro 6281
gen 6282
mp 2401 3123 6283
intro 6284
dne 6285
intro 6286
intro 6287
intro 6288
gen 6289
gen 6290
gen 6291
intro 6292
intro 6293
intro 6294
gen 6295
gen 6296
gen 6297
mp 2446 5332 6298
intro 6299
imp 2650 5463
imp 5423 5463
imp 5470 2668
all 6303
all 6304
imp 6305 5491
imp 6306 89
imp 6307 89
imp 262 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
* 1 436
= 6317 5354
imp 6318 89
imp 6316 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
= 2692 436
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 5446 6329
imp 2691 6330
imp 6331 89
imp 6324 6332
imp 6333 89
imp 6334 89
imp 6302 6335
imp 6336 89
imp 6337 89
imp 6301 6338
imp 6339 89
imp 5599 2217
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 2177 5611
imp 2691 6346
imp 6347 89
imp 6345 6348
imp 6349 89
imp 6350 89
imp 2184 6351
imp 6352 89
imp 6353 89
imp 5584 6354
imp 6355 89
imp 2754 5762
imp 5355 5762
imp 5769 2772
all 6359
all 6360
imp 6361 5789
imp 6362 89
imp 6363 89
imp 262 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
* 1 1955
= 6373 5371
imp 6374 89
imp 6372 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
= 2796 1955
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 5379 6385
imp 2795 6386
imp 6387 89
imp 6380 6388
imp 6389 89
imp 6390 89
imp 6358 6391
imp 6392 89
imp 6393 89
imp 6357 6394
imp 6395 89
= 247 51
imp 6397 89
all 6398
imp 6399 89
spec 196 51 3123
= 2832 5
imp 6402 89
all 6403
imp 6404 89
= 247 5
imp 6406 89
all 6407
imp 6408 89
imp 6405 6409
imp 2877 6410
= 247 17
imp 6412 89
all 6413
imp 6414 89
imp 123 6409
imp 6415 6416
all 6417
spec 140 246 3123
spec 6418 777 6419
spec 6411 51 6420
mp 2795 3123 3123
intro 6422
intro 6423
mp 3997 3123 6424
intro 6425
dne 6426
mp 2795 6421 6427
mp 2754 6428 3123
mp 6400 6401 6429
intro 6430
dne 6431
intro 6432
mp 6357 3123 6433
= 0 5354
= 319 5371
imp 6436 89
all 6437
imp 6438 89
spec 4312 5354 4313
= 319 777
imp 6441 89
all 6442
imp 6443 89
= 319 810
imp 6445 89
all 6446
imp 6447 89
* 810 5
= 319 6449
imp 6450 89
all 6451
imp 6452 89
imp 332 6453
imp 6448 6454
spec 339 606 3123
spec 6455 599 6456
= 0 606
imp 6458 89
= 2 777
imp 6460 89
all 6461
imp 6462 89
spec 4355 606 4356
spec 112 606 3123
mp 6463 6464 6465
subst 206 0 606 3123 4361
mp 3557 3123 6467
intro 6468
mp 6459 6466 6469
mp 6444 6457 6470
mp 4346 6471 4365
mp 6439 6440 6472
= 1 5371
refl 5354
law 6475
subst 6474 5354 0 3123 6476
mp 6435 6473 6477
intro 6478
mp 5355 6479 3123
intro 6480
dne 6481
intro 6482
mp 6358 3123 6483
s 1955
+ 6485 1
= 6486 5477
imp 6487 89
all 6488
imp 6489 89
+ 5482 1955
= 17 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6490 6496
imp 6497 89
imp 6498 89
imp 6305 6499
imp 6500 89
imp 6501 89
imp 262 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
* 59 436
= 6511 5354
imp 6512 89
imp 6510 6513
imp 6514 89
spec 6378 59 3123
= 1140 5775
imp 6517 89
all 6518
imp 6519 89
+ 5780 1138
= 17 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6520 6526
imp 6527 89
imp 6528 89
imp 6361 6529
imp 6530 89
imp 6531 89
imp 262 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 5638 6540
imp 770 2854
all 6542
all 6543
imp 6544 864
imp 6545 89
imp 6546 89
imp 262 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
+ 2185 599
= 184 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 2854
all 6561
all 6562
* 599 127
s 6564
+ 6565 1
+ 1249 142
s 6567
* 6568 5
s 6569
= 6566 6570
imp 6571 89
all 6572
imp 6573 89
* 1 6570
+ 6575 6564
= 17 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 6574 6581
imp 6582 89
imp 6583 89
imp 6563 6584
imp 6585 89
imp 6586 89
imp 262 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6555 6595
all 6596
imp 2718 2668
all 6598
all 6599
imp 6600 2738
imp 6601 89
imp 6602 89
imp 262 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 770 2987
all 6612
all 6613
imp 6614 864
imp 6615 89
imp 6616 89
imp 262 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
+ 2652 599
= 184 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 2987
all 6631
all 6632
+ 1511 142
s 6634
* 6635 5
s 6636
= 1140 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 1138
= 17 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
imp 6650 89
imp 6633 6651
imp 6652 89
imp 6653 89
imp 262 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6625 6662
all 6663
all 6664
imp 5370 6665
imp 770 3071
all 6667
all 6668
imp 6669 864
imp 6670 89
imp 6671 89
imp 262 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 1134 3071
all 6681
all 6682
imp 6683 1158
imp 6684 89
imp 6685 89
imp 262 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6680 6694
all 6695
all 6696
imp 6555 6697
all 6698
spec 1175 777 3123
spec 6699 282 6700
spec 6666 5 6701
mp 6611 6702 3123
spec 6597 142 6703
spec 6541 1 6704
mp 5599 6705 3123
mp 6510 3123 6706
* 69 1955
= 6708 1
* 2487 1379
* 2078 2487
= 6711 1
* 606 1379
* 777 2487
= 6714 2692
refl 6713
law 6716
subst 6715 1379 599 3123 6717
* 1 2487
= 6711 6719
refl 6710
law 6721
subst 6720 2487 606 3123 6722
subst 6712 6713 5354 6718 6723
* 5 2083
* 1 6725
= 1 6711
* 1 2083
* 5 6728
* 127 142
* 5 6730
* 17 6731
= 6732 1
* 64 2083
* 5 17
* 6735 1
* 5 70
= 6736 6737
spec 86 1 3123
spec 85 5 6739
spec 6738 2083 6740
* 59 2083
* 69 6730
* 1 6730
= 6743 6744
= 70 1379
spec 66 5 3123
spec 6746 1 6747
refl 6742
law 6749
subst 6745 59 64 6748 6750
= 1 6743
* 163 1
* 127 59
= 6753 6754
all 6755
spec 86 5 3123
spec 6756 1 6757
spec 84 2083 6758
subst 6752 6742 6729 6759 6750
subst 6733 6742 6734 6751 6760
subst 6733 6734 6726 6741 6761
* 127 1379
* 5 6763
* 142 2487
* 17 6765
= 6766 70
= 6765 1
* 5 1955
= 6769 59
= 1428 5260
spec 66 127 3123
spec 6771 17 6772
refl 6317
law 6774
subst 6770 436 2083 6773 6775
* 1058 17
* 5 142
* 6778 1
* 5 1428
= 6779 6780
spec 85 127 6739
spec 6781 17 6782
* 341 17
* 1861 127
= 6785 1058
spec 6771 1 6772
refl 6784
law 6788
subst 6786 341 1058 6787 6789
= 1 6785
* 1861 1
* 142 59
= 6792 6793
* 1829 1
* 282 59
= 6795 6796
all 6797
spec 86 127 3123
spec 6798 1 6799
spec 6794 17 6800
subst 6791 6784 6763 6801 6789
subst 6768 6784 6777 6790 6802
subst 6768 6777 6317 6783 6803
subst 6768 6317 6728 6776 6804
refl 6764
law 6806
subst 6767 6763 6728 6805 6807
* 2078 1
* 17 1428
= 6809 6810
spec 6756 127 6757
spec 6811 1379 6812
subst 6712 6764 6729 6808 6813
subst 6712 6729 6726 6762 6814
subst 6727 6710 6726 6815 6722
* 64 436
* 6735 1955
= 6818 6736
refl 6817
law 6820
subst 6819 436 2083 6773 6821
= 6708 6373
refl 6511
law 6824
subst 6823 59 64 6748 6825
subst 6709 6817 6734 6822 6826
subst 6709 6734 6726 6741 6827
subst 6709 6726 6710 6816 6828
subst 6709 6710 5354 6724 6829
mp 6512 6707 6830
intro 6831
mp 6515 6516 6832
intro 6833
mp 6380 3123 6834
= 2796 142
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
= 2878 282
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
= 2878 1829
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 2883 6850
imp 6845 6851
imp 4160 6852
imp 3016 5949
imp 5868 6854
imp 5840 6855
all 6856
spec 2159 777 3123
spec 6857 127 6858
spec 6853 17 6859
mp 3998 6860 3123
imp 3557 2176
= 5260 777
imp 6863 89
imp 5370 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 3601 6840
imp 2795 6870
imp 6871 89
imp 6869 6872
imp 6873 89
imp 6874 89
imp 6862 6875
imp 6876 89
imp 6877 89
imp 5353 6878
imp 6879 89
imp 2836 2930
imp 3741 2930
imp 3562 2854
all 6883
all 6884
imp 6885 3582
imp 6886 89
imp 6887 89
imp 262 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 3744
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 3753
imp 6902 89
imp 6903 89
imp 6882 6904
imp 6905 89
imp 6906 89
imp 6881 6907
imp 6908 89
imp 6909 3752
imp 3876 3867
all 6911
imp 3111 3102
all 6913
all 6914
spec 1454 777 3123
spec 6915 606 6916
spec 6912 282 6917
spec 6910 127 6918
mp 6880 6919 3123
mp 2795 6920 6427
mp 3601 6921 3123
mp 6840 6861 6922
imp 2930 1509
= 1058 606
imp 6925 89
imp 5638 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 2939 5650
imp 2795 6932
imp 6933 89
imp 6931 6934
imp 6935 89
imp 6936 89
imp 6924 6937
imp 6938 89
imp 6939 89
imp 5623 6940
imp 6941 89
imp 5722 3595
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 5753
imp 6948 89
imp 6949 89
imp 6862 6950
imp 6951 89
imp 6952 89
imp 5707 6953
imp 6954 89
imp 6955 5752
imp 3001 3744
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 5888
imp 6962 89
imp 6963 89
imp 3742 6964
imp 6965 89
imp 6966 89
imp 2970 6967
imp 6968 89
imp 6969 5887
all 6970
spec 6915 599 6916
spec 6971 142 6972
spec 6956 17 6973
mp 6942 6974 3123
mp 2795 6975 6427
mp 2939 6976 3123
mp 5650 6923 6977
intro 6978
intro 6979
mp 6387 6835 6980
intro 6981
mp 6390 6484 6982
intro 6983
mp 6393 6434 6984
intro 6985
intro 6986
mp 2216 3123 3123
intro 6988
intro 6989
mp 6341 3123 6990
intro 6991
dne 6992
mp 2216 6987 6993
intro 6994
mp 5599 3123 3123
intro 6996
intro 6997
mp 6341 3123 6998
intro 6999
dne 7000
mp 5599 6995 7001
intro 7002
mp 6342 7003 3123
mp 6396 3123 7004
intro 7005
gen 7006
mp 6344 3123 7007
intro 7008
dne 7009
intro 7010
mp 6347 3123 3123
intro 7012
intro 7013
mp 6349 3123 7014
intro 7015
dne 7016
mp 6347 7011 7017
intro 7018
mp 6345 3123 3123
intro 7020
intro 7021
mp 6349 3123 7022
intro 7023
dne 7024
mp 6345 7019 7025
intro 7026
mp 6350 3123 3123
intro 7028
intro 7029
mp 6352 3123 7030
intro 7031
dne 7032
mp 6350 7027 7033
intro 7034
mp 2184 3123 3123
intro 7036
intro 7037
mp 6352 3123 7038
intro 7039
dne 7040
mp 2184 7035 7041
intro 7042
mp 6353 3123 3123
intro 7044
intro 7045
mp 6355 3123 7046
intro 7047
dne 7048
mp 6353 7043 7049
intro 7050
mp 5584 3123 3123
intro 7052
intro 7053
mp 6355 3123 7054
intro 7055
dne 7056
mp 5584 7051 7057
intro 7058
mp 6356 7059 3123
intro 7060
mp 2218 3123 6990
intro 7062
dne 7063
mp 2216 7061 7064
intro 7065
mp 2215 3123 3123
intro 7067
intro 7068
mp 2218 3123 7069
intro 7070
dne 7071
mp 2215 7066 7072
intro 7073
mp 2219 7074 3123
mp 6340 3123 7075
intro 7076
gen 7077
mp 2221 3123 7078
intro 7079
dne 7080
intro 7081
mp 2230 3123 3123
intro 7083
intro 7084
mp 2232 3123 7085
intro 7086
dne 7087
mp 2230 7082 7088
intro 7089
mp 2222 3123 3123
intro 7091
intro 7092
mp 2232 3123 7093
intro 7094
dne 7095
mp 2222 7090 7096
intro 7097
mp 2233 3123 3123
intro 7099
intro 7100
mp 2235 3123 7101
intro 7102
dne 7103
mp 2233 7098 7104
intro 7105
mp 2235 3123 7038
intro 7107
dne 7108
mp 2184 7106 7109
intro 7110
mp 2236 3123 3123
intro 7112
intro 7113
mp 2238 3123 7114
intro 7115
dne 7116
mp 2236 7111 7117
intro 7118
mp 2183 3123 3123
intro 7120
intro 7121
mp 2238 3123 7122
intro 7123
dne 7124
mp 2183 7119 7125
intro 7126
mp 2239 7127 3123
intro 7128
intro 7129
intro 7130
intro 7131
intro 7132
gen 7133
gen 7134
gen 7135
gen 7136
gen 7137
gen 7138
gen 7139
mp 2357 6300 7140
intro 7141
imp 349 931
imp 931 349
imp 7144 89
imp 7143 7145
imp 584 2118
all 7147
imp 455 980
imp 371 7149
all 7150
= 59 161
imp 7152 89
all 7153
imp 7154 89
imp 7155 371
imp 371 7155
imp 7157 89
imp 7156 7158
imp 7159 89
imp 7151 7160
all 7161
spec 2144 5 3123
spec 7162 1 7163
spec 2142 17 7164
imp 2146 4572
imp 455 7166
all 7167
imp 7168 89
imp 1427 7169
mp 7168 3123 3123
intro 7171
intro 7172
mp 7170 3123 7173
intro 7174
dne 7175
spec 7167 1 7176
mp 584 7177 3123
mp 2146 7178 3123
subst 584 1 127 7179 3123
mp 1887 3123 7180
intro 7181
dne 7182
intro 7183
intro 7184
gen 7185
mp 7148 7165 7186
mp 7143 3123 3123
intro 7188
intro 7189
mp 7146 7187 7190
intro 7191
dne 7192
mp 349 7193 3123
mp 931 3123 7194
intro 7195
intro 7196
intro 7197
intro 7198
gen 7199
gen 7200
gen 7201
mp 2160 7142 7202
intro 7203
imp 2087 371
imp 371 2087
imp 7206 89
imp 7205 7207
= 59 6730
imp 7209 89
all 7210
imp 7211 89
imp 7212 503
imp 503 7212
imp 7214 89
imp 7213 7215
imp 7216 89
imp 7151 7217
imp 7155 584
imp 584 7155
imp 7220 89
imp 7219 7221
imp 7222 89
imp 2120 7223
all 7224
spec 2132 5 3123
spec 7225 17 7226
spec 7218 1 7227
mp 2136 7228 3123
mp 7205 3123 3123
intro 7230
intro 7231
mp 7208 7229 7232
intro 7233
dne 7234
= 341 1058
spec 66 17 3123
spec 7236 5 7237
subst 927 69 6735 7238 3123
mp 2087 7235 7239
intro 7240
mp 2137 3123 7241
= 1 436
refl 69
law 7244
subst 7243 69 6735 7238 7245
= 70 127
imp 7247 89
all 7248
imp 7249 89
= 70 163
imp 7251 89
all 7252
imp 7253 89
imp 7250 7254
spec 352 1 3123
spec 351 5 7256
spec 7255 17 7257
mp 371 7258 3123
subst 927 6735 69 7246 7259
intro 7260
mp 2138 7242 7261
intro 7262
intro 7263
gen 7264
gen 7265
gen 7266
mp 2145 7204 7267
intro 7268
* 17 51
spec 53 17 3123
= 59 163
imp 7272 89
all 7273
imp 7274 89
imp 503 1645
imp 371 7276
all 7277
imp 7278 89
imp 2105 7279
imp 7280 89
imp 7281 89
imp 97 7282
imp 7283 89
= 55 127
imp 7285 89
all 7286
imp 7287 89
imp 584 1645
imp 503 7289
all 7290
imp 7291 89
imp 7288 7292
imp 7293 89
imp 7294 89
imp 2105 7295
imp 7296 89
= 59 1955
imp 7298 89
all 7299
imp 7300 89
* 142 51
= 59 7302
imp 7303 89
all 7304
imp 7305 89
imp 7301 7306
imp 7155 7307
imp 7297 7308
= 55 142
imp 7310 89
all 7311
imp 7312 89
imp 455 1645
imp 584 7314
all 7315
imp 7316 89
imp 7313 7317
imp 7318 89
imp 7319 89
imp 7288 7320
imp 7321 89
= 59 7270
imp 7323 89
all 7324
imp 7325 89
imp 2082 7326
imp 2087 7327
imp 7322 7328
all 7329
imp 2063 584
imp 455 7331
all 7332
imp 7333 89
imp 2055 7334
imp 7335 89
imp 7336 89
imp 2059 7337
imp 7338 89
imp 2077 2087
imp 2082 7340
imp 7339 7341
all 7342
all 7343
spec 2094 1 3123
spec 2093 5 7345
spec 7344 51 7346
spec 7330 17 7347
spec 7309 1 7348
spec 2116 1 3123
spec 2115 5 7350
mp 2120 7351 3123
mp 7284 7349 7352
= 1379 70
spec 7273 17 3123
= 1 163
spec 7236 1 7237
refl 70
law 7358
subst 7356 70 1379 7357 7359
mp 7354 7355 7360
intro 7361
mp 7275 7353 7362
mp 2124 7363 3123
subst 927 7270 17 7271 7364
intro 7365
mp 2125 3123 7366
= 70 142
imp 7368 89
all 7369
imp 7370 89
= 70 1861
imp 7372 89
all 7373
imp 7374 89
imp 7371 7375
spec 351 17 7256
spec 7376 5 7377
mp 503 7378 3123
intro 7379
mp 2126 7367 7380
intro 7381
intro 7382
gen 7383
gen 7384
gen 7385
mp 2133 7269 7386
intro 7387
spec 97 5 3123
mp 2105 3123 7389
spec 97 1 3123
mp 97 3123 7391
spec 2097 1 3123
spec 2096 51 7393
spec 7147 1 3123
mp 503 7395 3123
mp 371 7396 3123
mp 980 7394 7397
intro 7398
intro 7399
gen 7400
mp 2108 7392 7401
intro 7402
mp 2111 7390 7403
intro 7404
intro 7405
gen 7406
gen 7407
mp 2117 7388 7408
intro 7409
spec 92 5 3123
subst 931 5 1 3123 7411
intro 7412
gen 7413
gen 7414
mp 2098 7410 7415
intro 7416
* 127 599
= 59 7418
imp 7419 89
all 7420
imp 7421 89
= 59 884
imp 7423 89
all 7424
imp 7425 89
* 142 606
= 59 7427
imp 7428 89
all 7429
imp 7430 89
= 59 4999
imp 7432 89
all 7433
imp 7434 89
imp 7435 371
imp 7431 7436
all 7437
imp 7438 89
imp 7426 7439
imp 7440 89
imp 7441 89
imp 7422 7442
imp 7443 89
imp 7444 89
all 7445
* 282 777
= 59 7447
imp 7448 89
all 7449
imp 7450 89
imp 7451 1781
all 7452
imp 7453 89
imp 371 7454
imp 7455 89
imp 7456 89
imp 7431 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
spec 2046 6778 3123
spec 7462 2487 7463
= 70 6730
imp 7465 89
all 7466
imp 7467 89
= 341 884
imp 7469 89
all 7470
imp 7471 89
= 341 7418
imp 7473 89
all 7474
imp 7475 89
mp 7441 3123 3123
intro 7477
intro 7478
mp 7443 3123 7479
intro 7480
dne 7481
mp 7438 3123 3123
intro 7483
intro 7484
mp 7440 7482 7485
intro 7486
dne 7487
spec 7437 17 7488
= 2073 2073
spec 7474 282 3123
refl 2073
law 7492
mp 7490 7491 7493
intro 7494
mp 7476 7489 7495
= 2078 2078
spec 7470 142 3123
refl 2078
law 7499
mp 7497 7498 7500
intro 7501
mp 7472 7496 7502
= 341 3362
imp 7504 89
all 7505
imp 7506 89
= 70 3362
imp 7508 89
all 7509
imp 7510 89
imp 931 1432
imp 1887 7512
imp 927 1287
imp 1391 7514
all 7515
spec 935 17 3123
spec 7516 5 7517
spec 7513 6730 7518
= 341 4999
imp 7520 89
all 7521
imp 7522 89
= 341 7427
imp 7524 89
all 7525
imp 7526 89
* 282 606
= 59 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 503
imp 7451 7533
= 70 4999
imp 7535 89
all 7536
imp 7537 89
all 7534
imp 7539 89
imp 7538 7540
= 70 7427
imp 7542 89
all 7543
imp 7544 89
imp 7541 89
imp 7546 89
imp 7545 7547
mp 7546 3123 3123
intro 7549
intro 7550
mp 7548 3123 7551
intro 7552
dne 7553
mp 7539 3123 3123
intro 7555
intro 7556
mp 7541 7554 7557
intro 7558
dne 7559
spec 7534 17 7560
mp 7527 7561 3123
mp 7523 7562 3123
mp 345 7519 7563
= 59 3380
imp 7565 89
all 7566
imp 7567 89
* 2816 1
= 7569 1829
imp 7570 89
all 7571
imp 7572 89
imp 927 7573
* 599 17
* 7575 1
* 599 5
= 7576 7577
imp 7578 89
all 7579
imp 7580 89
imp 927 7581
all 7582
spec 2050 127 3123
spec 7583 1 7584
spec 7574 142 7585
imp 2922 2063
imp 2168 7587
= 1283 599
imp 7589 89
all 7590
imp 7591 89
all 7588
imp 7593 89
imp 7592 7594
= 1283 606
imp 7596 89
all 7597
imp 7598 89
imp 7595 89
imp 7600 89
imp 7599 7601
mp 7600 3123 3123
intro 7603
intro 7604
mp 7602 3123 7605
intro 7606
dne 7607
mp 7593 3123 3123
intro 7609
intro 7610
mp 7595 7608 7611
intro 7612
dne 7613
spec 7588 1 7614
= 6792 7427
imp 7616 89
all 7617
imp 7618 89
imp 7573 927
imp 1553 7620
imp 7581 927
imp 2177 7622
all 7623
spec 1243 127 3123
spec 7624 1 7625
spec 7621 599 7626
mp 1387 7627 3123
refl 341
law 7629
subst 2712 341 5 3123 7630
mp 7545 3123 3123
intro 7632
intro 7633
mp 7548 3123 7634
intro 7635
dne 7636
subst 7451 5 341 7631 7637
mp 7619 7628 7638
mp 2922 7615 7639
= 6792 4999
imp 7641 89
all 7642
imp 7643 89
spec 7621 282 7626
mp 1387 7645 3123
mp 7538 3123 3123
intro 7647
intro 7648
mp 7541 7554 7649
intro 7650
dne 7651
subst 7532 5 341 7631 7652
mp 7644 7646 7653
mp 2063 7640 7654
mp 455 7586 7655
subst 7568 341 5 3123 7656
mp 7511 7564 7657
mp 7507 3123 7658
intro 7659
gen 7660
mp 930 7503 7661
intro 7662
dne 7663
mp 7468 3123 7664
intro 7665
gen 7666
mp 7446 7464 7667
intro 7668
dne 7669
mp 2087 3123 7670
intro 7671
= 1058 0
subst 7673 0 5 4373 3234
refl 6735
law 7675
subst 2564 6735 0 7674 7676
spec 102 1 3123
subst 927 0 6735 7677 7678
mp 2087 3123 7679
intro 7680
mp 2358 7672 7681
intro 7682
dne 7683
intro 7684
intro 7685
intro 7686
gen 7687
gen 7688
gen 7689
gen 7690
gen 7691
mp 2095 7417 7692
intro 7693
* 1955 1
= 7695 161
imp 7696 89
all 7697
imp 7698 89
spec 7697 1 3123
* 1955 5
= 7701 1
* 127 70
* 142 163
= 7704 1428
refl 7703
law 7706
subst 7705 70 5 3123 7707
= 1 7704
= 7704 1
subst 7705 70 1379 7357 7707
subst 7710 6763 6728 6805 7711
subst 7709 7703 6728 7712 7707
* 2083 1
* 6730 5
= 7715 1
* 17 1058
* 127 6778
= 7718 1
* 1379 127
* 2487 1
* 5 341
= 7721 7722
spec 85 17 6739
spec 7723 127 7724
* 70 127
* 163 142
= 7727 5260
refl 7726
law 7729
subst 7728 70 1379 7357 7730
= 1 7727
all 6794
spec 86 17 3123
spec 7733 1 7734
spec 6755 127 7735
subst 7732 7726 7717 7736 7730
subst 7719 7726 7720 7731 7737
subst 7719 7720 6728 7725 7738
* 17 341
* 127 1861
= 7741 341
refl 7740
law 7743
subst 7742 341 1058 6787 7744
* 6730 1
* 127 1428
= 7746 7747
spec 7733 127 7734
spec 7748 1 7749
subst 7716 7740 7717 7745 7750
subst 7716 7717 6728 7739 7751
= 7701 64
refl 1235
law 7754
subst 7753 436 2083 6773 7755
subst 7702 7714 6728 7752 7756
subst 7702 6728 7703 7713 7757
subst 7702 7703 163 7708 7758
mp 1236 7700 7759
intro 7760
mp 7699 3123 7761
intro 7762
gen 7763
mp 926 3123 7764
intro 7765
dne 7766
intro 7767
gen 7768
gen 7769
gen 7770
mp 2051 7694 7771
intro 7772
= 25 17
imp 7774 89
all 7775
imp 7776 89
= 128 127
imp 7778 89
all 7779
imp 7780 89
imp 455 1781
all 7782
imp 7783 89
imp 371 7784
imp 7785 89
imp 7786 89
imp 584 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7781 7792
= 25 142
imp 7794 89
all 7795
imp 7796 89
imp 7797 2041
all 7798
spec 2044 5 3123
spec 7799 5 7800
spec 7793 1 7801
spec 107 5 3123
mp 7777 7802 7803
gen 7804
gen 7805
mp 2047 7773 7806
intro 7807
= 25 386
imp 7809 89
all 7810
imp 7811 89
imp 7812 2041
all 7813
all 7814
imp 2044 7815
all 7816
= 25 0
imp 7818 89
all 7819
imp 7820 89
imp 7821 2041
all 7822
all 7823
ind 2044
imp 503 1720
all 7826
imp 7827 89
imp 92 7828
imp 7829 89
imp 7830 89
imp 371 7831
imp 7832 89
spec 2039 1 3123
= 70 17
imp 7835 89
all 7836
imp 7837 89
imp 503 503
imp 371 7839
all 7840
imp 7841 89
imp 7838 7842
imp 7843 89
imp 7844 89
imp 927 7845
imp 7846 89
spec 1718 5 3123
mp 7821 7848 3123
subst 1707 5 0 7849 4372
spec 1728 1 3123
subst 7847 0 5 7850 7851
mp 7833 7834 7852
intro 7853
intro 7854
gen 7855
gen 7856
mp 7824 7825 7857
imp 1233 5233
= 1746 17
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 510 7864
imp 7865 89
imp 580 7866
imp 7867 89
imp 7859 7868
imp 7869 89
imp 7870 89
all 7871
spec 1779 1 3123
spec 1778 5 7873
imp 2032 89
all 7875
imp 7876 89
imp 1913 89
all 7878
= 25 282
imp 7880 89
all 7881
imp 7882 89
imp 7883 2041
= 25 599
imp 7885 89
all 7886
imp 7887 89
imp 7888 2041
all 7889
spec 7890 1 3123
spec 7884 17 7891
= 7 648
imp 7893 89
all 7894
imp 7895 89
spec 355 1 3123
spec 354 127 7897
= 128 648
imp 7899 89
all 7900
imp 7901 89
imp 722 201
imp 2012 7903
= 752 17
imp 7905 89
all 7906
imp 7907 89
= 752 5
imp 7909 89
all 7910
imp 7911 89
imp 123 7912
imp 7908 7913
all 7914
spec 140 208 3123
spec 7915 17 7916
spec 7904 386 7917
mp 7867 3123 3123
intro 7919
intro 7920
mp 7869 3123 7921
intro 7922
dne 7923
= 0 17
imp 7925 89
= 2 127
imp 7927 89
all 7928
imp 7929 89
spec 4355 17 4356
spec 112 17 3123
mp 7930 7931 7932
subst 206 0 17 3123 4361
mp 1233 3123 7934
intro 7935
mp 7926 7933 7936
mp 580 7924 7937
mp 510 3123 3123
intro 7939
intro 7940
mp 7865 7938 7941
intro 7942
dne 7943
mp 510 7918 7944
mp 7902 7945 3123
mp 7896 7898 7946
mp 451 7892 7947
imp 2063 1897
all 7949
imp 7950 89
imp 584 7951
imp 7952 89
imp 7953 89
imp 455 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
spec 7957 1 3123
= 17 127
imp 1509 7961
= 319 282
imp 7963 89
all 7964
imp 7965 89
+ 1283 127
= 7967 142
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 1954 7972
imp 7973 89
imp 7966 7974
imp 7975 89
imp 7962 7976
imp 7977 89
imp 2063 371
imp 584 7979
all 7980
imp 7981 89
imp 455 7982
imp 7983 89
imp 7984 89
imp 503 7985
imp 7986 89
imp 7987 7956
imp 7978 7988
= 5 142
imp 2176 7990
= 319 599
imp 7992 89
all 7993
imp 7994 89
+ 1554 17
= 7996 282
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 770 8001
imp 8002 89
imp 7995 8003
imp 8004 89
imp 7991 8005
imp 8006 89
imp 2922 371
imp 503 8008
all 8009
imp 8010 89
imp 2063 8011
imp 8012 89
imp 8013 89
imp 371 8014
imp 8015 89
imp 2922 7979
all 8017
imp 8018 89
imp 455 8019
imp 8020 89
imp 8021 89
imp 2063 8022
imp 8023 89
imp 8016 8024
imp 8007 8025
all 8026
imp 2930 2007
+ 2223 17
= 8029 127
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 1011 8034
imp 8035 89
imp 4346 8036
imp 8037 89
imp 8028 8038
imp 8039 89
imp 2168 371
imp 503 8041
all 8042
imp 8043 89
imp 2922 8044
imp 8045 89
imp 8046 89
imp 371 8047
imp 8048 89
imp 2168 1790
all 8050
imp 8051 89
imp 503 8052
imp 8053 89
imp 8054 89
imp 2922 8055
imp 8056 89
imp 8049 8057
imp 8040 8058
all 8059
all 8060
spec 2037 127 3123
spec 8061 17 8062
spec 8027 5 8063
spec 7989 1 8064
mp 2024 8065 3123
mp 1913 8066 3123
mp 2032 7960 8067
intro 8068
mp 7959 3123 8069
intro 8070
gen 8071
mp 7879 7948 8072
intro 8073
dne 8074
mp 7877 3123 8075
intro 8076
gen 8077
mp 7872 7874 8078
intro 8079
dne 8080
mp 2041 3123 8081
intro 8082
subst 7847 0 5 4373 7851
mp 7833 7834 8084
intro 8085
mp 2041 3123 8086
intro 8087
mp 2358 8083 8088
intro 8089
dne 8090
intro 8091
gen 8092
gen 8093
intro 8094
gen 8095
mp 7817 7858 8096
mp 2045 7808 8097
intro 8098
imp 455 7979
all 8100
imp 8101 89
imp 455 8102
imp 8103 89
imp 8104 89
imp 584 8105
imp 8106 89
imp 8107 7956
imp 2063 1781
all 8109
imp 8110 89
imp 371 8111
imp 8112 89
imp 8113 89
imp 455 8114
imp 8115 89
imp 503 7979
all 8117
imp 8118 89
imp 455 8119
imp 8120 89
imp 8121 89
imp 371 8122
imp 8123 89
imp 8116 8124
all 8125
spec 1801 17 3123
spec 8126 127 8127
spec 8108 1 8128
+ 142 1283
= 1839 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
+ 142 7577
+ 282 1554
= 8138 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 7987 8107
imp 8146 8147
* 606 5
+ 282 8149
+ 127 2223
= 8150 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 455 8008
all 8159
imp 8160 89
imp 2063 8161
imp 8162 89
imp 8163 89
imp 584 8164
imp 8165 89
imp 8166 8016
imp 8158 8167
all 8168
* 777 5
+ 142 8170
+ 127 2692
= 8171 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 584 8041
all 8180
imp 8181 89
imp 2922 8182
imp 8183 89
imp 8184 89
imp 503 8185
imp 8186 89
imp 8187 8049
imp 8179 8188
all 8189
all 8190
spec 1918 127 3123
spec 8191 5 8192
spec 8169 17 8193
spec 8148 1 8194
imp 1509 1744
+ 1283 5
= 8197 142
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 1964 8202
imp 8203 89
imp 7966 8204
imp 8205 89
imp 8196 8206
imp 8207 89
+ 17 7577
= 8209 8139
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8208 8216
imp 1415 4572
= 1764 282
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 466 8223
imp 8224 89
imp 328 8225
imp 8226 89
imp 8218 8227
imp 8228 89
+ 599 341
= 1817 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8229 8237
all 8238
spec 2005 17 3123
spec 8239 127 8240
spec 8217 5 8241
mp 2024 8242 3123
mp 8137 8195 8243
mp 1913 8244 3123
mp 1905 8129 8245
intro 8246
intro 8247
gen 8248
gen 8249
gen 8250
gen 8251
mp 2038 8099 8252
intro 8253
imp 1233 206
+ 163 1
= 8256 142
imp 8257 89
imp 1923 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 580 8263
imp 8264 89
imp 8255 8265
imp 8266 89
imp 8267 89
all 8268
= 1730 282
imp 8270 89
imp 510 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 328 8276
imp 8277 89
imp 1941 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
spec 1949 17 3123
spec 8283 5 8284
+ 282 1428
= 1862 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
spec 8291 1 3123
+ 5 70
* 17 0
+ 127 8296
= 8295 8297
spec 1997 0 3123
= 1817 1
+ 163 17
= 8301 1
* 127 0
+ 142 8303
= 1 8304
= 8304 1
add0 127
law 8307
= 8304 143
mul0 17
law 8310
refl 8297
law 8312
subst 8309 8296 0 8311 8313
subst 8306 4675 127 8308 8314
subst 8305 8297 127 8315 8313
= 5 127
imp 1233 8317
+ 341 17
= 8319 142
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 827 8324
imp 8325 89
imp 580 8326
imp 8327 89
imp 8318 8328
imp 8329 89
= 162 282
imp 8331 89
imp 1964 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 447 8337
imp 8338 89
imp 3485 8339
imp 8340 89
imp 1350 4572
+ 1428 5
= 8343 282
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 1923 8348
imp 8349 89
imp 447 8350
imp 8351 89
imp 8342 8352
imp 8353 89
imp 8354 8257
imp 8341 8355
= 7 599
imp 8357 89
all 8358
imp 8359 89
+ 2816 1
= 8361 599
imp 8362 89
imp 8360 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 7966 8368
imp 8369 89
imp 1572 8370
imp 8371 89
= 1 282
imp 1509 8373
= 8197 599
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 1964 8379
imp 8380 89
imp 7966 8381
imp 8382 89
imp 8374 8383
imp 8384 89
imp 8385 1966
imp 8372 8386
all 8387
= 1924 606
imp 8389 89
imp 1923 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 580 8395
imp 8396 89
imp 1417 8397
imp 8398 89
imp 1233 2923
= 1746 606
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 510 8405
imp 8406 89
imp 580 8407
imp 8408 89
imp 8400 8409
imp 8410 89
= 1730 599
imp 8411 8412
imp 8399 8413
all 8414
all 8415
spec 1993 127 3123
spec 8416 17 8417
spec 8388 1 8418
spec 8356 5 8419
mp 8267 8420 3123
mp 8330 8421 3123
subst 8302 127 8297 8316 8422
+ 1379 5
= 1 8301
= 8301 42
refl 1764
law 8427
subst 8426 70 1379 7357 8428
subst 8425 1764 8424 8429 8428
+ 5 1379
= 25 42
spec 15 5 3123
spec 8432 1379 8433
= 1817 25
refl 8295
law 8436
subst 8435 70 1379 7357 8437
subst 8300 8431 8424 8434 8438
subst 8300 8424 1764 8430 8439
subst 8300 1764 8297 8423 8440
mp 8298 8299 8441
intro 8442
mp 1999 8294 8443
intro 8444
mp 8293 3123 8445
intro 8446
gen 8447
mp 8269 8285 8448
intro 8449
dne 8450
intro 8451
gen 8452
gen 8453
gen 8454
mp 2006 8254 8455
intro 8456
+ 1955 1
= 8458 282
imp 8459 89
imp 1964 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 447 8465
imp 8466 89
imp 1351 8467
imp 8468 89
imp 8354 1928
imp 8469 8470
imp 447 8471
imp 8385 1969
imp 8372 8473
imp 7966 8474
all 8475
imp 8412 89
imp 510 8477
imp 8478 89
imp 8411 8479
imp 8399 8480
imp 580 8481
all 8482
all 8483
spec 1987 127 3123
spec 8484 17 8485
spec 8476 5 8486
spec 8472 1 8487
mp 580 8488 7937
mp 1935 8489 3123
mp 1757 8490 3123
mp 1731 3123 3123
intro 8492
intro 8493
mp 1733 8491 8494
intro 8495
dne 8496
mp 1731 3123 8497
intro 8498
= 532 1
mp 1745 3123 3123
intro 8501
intro 8502
mp 1756 3123 8503
intro 8504
dne 8505
mp 1233 8506 3123
spec 3 1 3123
= 532 13
= 436 1
* 0 5
spec 49 5 3123
= 436 1379
subst 8513 17 0 3123 7245
subst 8510 8511 0 8512 8514
refl 1730
law 8516
subst 8509 69 0 8515 8517
subst 8500 2 1 8508 8518
subst 8500 1 127 8507 8519
mp 1731 3123 8520
intro 8521
mp 1234 8499 8522
intro 8523
dne 8524
intro 8525
intro 8526
gen 8527
gen 8528
gen 8529
gen 8530
mp 1994 8457 8531
intro 8532
mp 1932 3123 3123
intro 8534
intro 8535
mp 1934 3123 8536
intro 8537
dne 8538
mp 580 8539 3123
= 532 142
imp 8541 89
imp 2012 8542
imp 8543 89
= 2013 282
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 2012 8549
imp 8550 89
imp 1954 8546
imp 8552 89
+ 2280 1
= 8554 599
imp 8555 89
imp 8360 8556
imp 8557 89
imp 2007 89
imp 3358 8559
+ 1955 5
= 8561 282
imp 8562 89
imp 598 8563
imp 8564 89
= 752 599
imp 8566 89
all 8567
imp 8568 89
+ 2280 17
= 8570 599
imp 8571 89
imp 8569 8572
imp 8573 89
+ 1829 1
= 8575 599
imp 8576 89
imp 8360 8577
imp 8578 89
= 142 5
imp 8580 1971
imp 8581 89
imp 8579 8582
imp 8574 8583
= 649 606
imp 8585 89
all 8586
imp 8587 89
+ 2321 127
= 8589 606
imp 8590 89
imp 8588 8591
imp 8592 89
= 7 606
imp 8594 89
all 8595
imp 8596 89
+ 7577 1
= 8598 606
imp 8599 89
imp 8597 8600
imp 8601 89
= 282 5
imp 3358 89
imp 8603 8604
imp 8605 89
imp 8602 8606
imp 8593 8607
all 8608
= 752 777
imp 8610 89
all 8611
imp 8612 89
+ 5354 17
= 8614 777
imp 8615 89
imp 8613 8616
imp 8617 89
= 7 777
imp 8619 89
all 8620
imp 8621 89
+ 8149 1
= 8623 777
imp 8624 89
imp 8622 8625
imp 8626 89
= 599 5
imp 8628 1971
imp 8629 89
imp 8627 8630
imp 8618 8631
all 8632
all 8633
= 752 810
imp 8635 89
all 8636
imp 8637 89
* 777 127
+ 8639 17
= 8640 810
imp 8641 89
imp 8638 8642
imp 8643 89
= 7 810
imp 8645 89
all 8646
imp 8647 89
+ 8170 1
= 8649 810
imp 8650 89
imp 8648 8651
imp 8652 89
imp 8653 1973
imp 8644 8654
all 8655
all 8656
all 8657
= 1956 1249
imp 8659 89
imp 1954 8660
imp 8661 89
= 1965 1249
imp 8663 89
imp 1964 8664
imp 8665 89
imp 8666 1973
imp 8662 8667
all 8668
all 8669
all 8670
all 8671
spec 1980 282 3123
spec 8672 142 8673
spec 8658 127 8674
spec 8634 5 8675
spec 8609 1 8676
spec 8584 17 8677
mp 8565 8678 3123
mp 8553 8679 3123
mp 2007 3123 3123
intro 8681
intro 8682
mp 8560 8680 8683
intro 8684
dne 8685
subst 8558 5 17 8686 3123
intro 8687
mp 1954 3123 3123
mp 8545 8689 3123
intro 8690
mp 8553 8688 8691
mp 1960 3123 8692
intro 8693
gen 8694
mp 8547 3123 8695
intro 8696
dne 8697
intro 8698
mp 8548 3123 3123
intro 8700
intro 8701
mp 8550 3123 8702
intro 8703
dne 8704
mp 8548 8699 8705
intro 8706
mp 2012 3123 3123
intro 8708
intro 8709
mp 8550 3123 8710
intro 8711
dne 8712
mp 2012 8707 8713
intro 8714
imp 1350 7990
imp 447 8551
imp 8717 89
imp 8716 8718
mp 8717 3123 3123
intro 8720
intro 8721
mp 8719 3123 8722
intro 8723
dne 8724
mp 447 8725 3123
mp 8551 8715 8726
intro 8727
mp 1925 3123 3123
intro 8729
intro 8730
mp 1927 3123 8731
intro 8732
dne 8733
mp 1925 8728 8734
intro 8735
mp 1923 3123 3123
intro 8737
intro 8738
mp 1927 3123 8739
intro 8740
dne 8741
mp 1923 8736 8742
intro 8743
mp 1928 8744 3123
mp 8544 3123 8745
intro 8746
gen 8747
mp 1930 8540 8748
intro 8749
dne 8750
intro 8751
intro 8752
intro 8753
gen 8754
gen 8755
gen 8756
gen 8757
mp 1988 8533 8758
intro 8759
= 282 208
imp 8761 89
all 8762
spec 425 142 3123
= 319 386
imp 8765 89
all 8766
imp 8767 89
= 319 648
imp 8769 89
all 8770
imp 8771 89
= 649 5
imp 8773 89
all 8774
imp 8775 89
imp 8776 332
imp 8772 8777
imp 123 332
imp 328 8779
all 8780
spec 140 51 3123
spec 8781 183 8782
spec 8778 142 8783
imp 112 323
spec 190 0 3123
spec 8785 17 8786
mp 7930 8787 7932
mp 8768 8784 8788
intro 8689
intro 8790
mp 1959 3123 8791
intro 8792
dne 8793
mp 1954 8789 8794
mp 7966 8764 8795
= 142 17
imp 1610 89
imp 8797 8798
imp 8799 89
= 649 6
imp 8801 89
all 8802
imp 8803 89
* 208 142
+ 8805 127
= 8806 599
imp 8807 89
imp 8804 8808
imp 8809 89
* 208 17
+ 8811 5
= 8812 599
imp 8813 89
imp 188 8814
imp 8815 89
= 128 282
imp 8817 89
all 8818
imp 8819 89
= 1344 127
imp 8821 89
all 8822
imp 8823 89
= 1503 5
imp 8825 89
all 8826
imp 8827 89
= 8 599
imp 8829 89
all 8830
imp 8831 89
= 282 1
imp 8832 8833
imp 8828 8834
spec 229 142 3123
spec 8835 17 8836
= 752 183
imp 8838 89
all 8839
imp 8840 89
* 6 127
+ 8842 17
= 8843 606
+ 58 142
= 8845 606
imp 8846 451
imp 8844 8847
imp 8841 8848
= 649 386
imp 8850 89
all 8851
imp 8852 89
* 183 5
+ 8854 127
= 8855 777
* 183 1
+ 8857 282
= 8858 777
imp 8859 219
imp 8856 8860
imp 8853 8861
all 8862
= 2596 648
imp 8864 89
all 8865
imp 8866 89
* 386 5
+ 8868 142
= 8869 810
= 674 810
imp 8871 219
imp 8870 8872
imp 8867 8873
all 8874
all 8875
= 656 1249
= 659 1249
imp 8878 219
imp 8877 8879
imp 654 8880
all 8881
all 8882
all 8883
= 656 1511
= 659 1511
imp 8886 219
imp 8885 8887
imp 654 8888
all 8889
all 8890
all 8891
all 8892
spec 668 599 3123
spec 8893 1 8894
spec 8884 5 8895
spec 8876 127 8896
spec 8863 17 8897
spec 8849 142 8898
mp 188 8899 3123
mp 8813 8900 3123
mp 8807 8901 3123
mp 8824 8837 8902
= 2596 183
imp 8904 89
all 8905
imp 8906 89
* 6 282
+ 8908 142
= 8909 606
+ 58 17
= 8911 606
imp 8912 8832
imp 8910 8913
imp 8907 8914
= 2621 386
imp 8916 89
all 8917
imp 8918 89
+ 8854 282
= 8920 777
+ 8857 127
= 8922 777
imp 8923 219
imp 8921 8924
imp 8919 8925
all 8926
+ 1296 1
= 8928 648
imp 8929 89
all 8930
imp 8931 89
+ 8868 599
= 8933 810
imp 8934 8872
imp 8932 8935
all 8936
all 8937
spec 8884 127 8895
spec 8938 5 8939
spec 8927 142 8940
spec 8915 17 8941
mp 8804 8942 3123
mp 8807 8943 3123
mp 8813 8944 3123
mp 8820 8903 8945
mp 8797 3123 8946
+ 8805 5
= 8806 8948
+ 1 142
= 8950 42
imp 8951 8797
= 3359 13
imp 8953 8603
all 8954
spec 46 127 3123
spec 8955 5 8956
spec 8952 8805 8957
= 8909 1
= 606 1
= 8843 8911
refl 142
law 8962
subst 8373 142 17 8946 8963
refl 8812
law 8965
subst 8961 17 142 8964 8966
= 1 8843
subst 8968 8812 599 3123 8966
subst 8960 8812 8948 8967 8969
subst 8959 599 8948 8970 3123
mp 8949 8958 8971
mp 1610 8947 8972
intro 8973
intro 8974
mp 8813 3123 3123
intro 8976
intro 8977
mp 8815 3123 8978
intro 8979
dne 8980
mp 8813 8975 8981
intro 8982
mp 188 3123 3123
intro 8984
intro 8985
mp 8815 3123 8986
intro 8987
dne 8988
mp 188 8983 8989
intro 8990
+ 1058 17
= 8992 606
imp 8993 89
imp 7912 8994
imp 8995 89
subst 8996 282 208 3123 3123
mp 8816 8991 8997
intro 8998
mp 8807 3123 3123
intro 9000
intro 9001
mp 8809 3123 9002
intro 9003
dne 9004
mp 8807 8999 9005
intro 9006
mp 8804 3123 3123
intro 9008
intro 9009
mp 8809 3123 9010
intro 9011
dne 9012
mp 8804 9007 9013
intro 9014
= 2596 5
imp 9016 89
all 9017
imp 9018 89
+ 5283 142
= 9020 606
imp 9021 89
imp 9019 9022
imp 9023 89
subst 9024 282 208 3123 3123
mp 8810 9015 9025
mp 8800 3123 9026
intro 9027
gen 9028
mp 8763 8796 9029
intro 9030
dne 9031
intro 9032
intro 9033
gen 9034
gen 9035
gen 9036
gen 9037
gen 9038
gen 9039
mp 1981 8760 9040
intro 9041
= 1730 142
imp 9043 89
imp 510 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 332 9052
spec 1742 5 3123
spec 9053 1 9054
spec 4355 1 4356
spec 112 1 3123
mp 112 9056 9057
subst 206 0 1 3123 4361
mp 206 3123 9059
intro 9060
mp 4311 9058 9061
mp 332 9055 9062
imp 8269 89
imp 1350 206
imp 1969 89
all 9066
imp 9067 89
imp 447 9068
imp 9069 89
imp 9065 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
spec 9073 5 3123
imp 1928 8469
imp 1969 8372
all 9078
imp 8479 8399
all 9080
all 9081
spec 1939 127 3123
spec 9082 17 9083
spec 9079 5 9084
spec 9077 1 9085
mp 1734 9086 3123
mp 1935 9076 9087
intro 9088
mp 9075 3123 9089
intro 9090
gen 9091
mp 1736 3123 9092
intro 9093
dne 9094
mp 9064 3123 9095
intro 9096
gen 9097
mp 1739 9063 9098
intro 9099
dne 9100
mp 1948 3123 9101
intro 9102
imp 206 1468
+ 2501 1
= 9105 17
imp 9106 89
imp 466 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 332 9112
imp 9113 89
imp 9104 9114
imp 9115 89
spec 1946 0 3123
intro 4361
mp 9104 3123 9118
spec 4312 1 4313
mp 332 9120 3123
subst 5233 1 0 3123 5253
mp 4310 9121 9122
intro 9123
dne 9124
intro 9125
mp 9113 9119 9126
intro 9127
mp 9116 9117 9128
intro 9129
mp 1948 3123 9130
intro 9131
mp 207 9103 9132
intro 9133
dne 9134
gen 9135
gen 9136
mp 1950 9042 9137
intro 9138
spec 4312 17 4313
= 319 183
imp 9141 89
all 9142
imp 9143 89
imp 201 332
imp 9144 9145
spec 8781 208 8782
spec 9146 17 9147
spec 8785 1 8786
mp 112 9149 9057
mp 323 9148 9150
mp 1733 3123 7941
intro 9152
dne 9153
mp 510 9151 9154
mp 580 9140 9155
refl 17
law 9157
subst 1744 17 0 3123 9158
mp 7925 9156 9159
intro 9160
dne 9161
intro 9162
mp 1417 3123 9163
spec 1929 1 3123
mp 1734 9165 3123
intro 9166
intro 9167
mp 1932 9164 9168
intro 9169
intro 9170
gen 9171
gen 9172
gen 9173
gen 9174
mp 1940 9139 9175
intro 9176
+ 127 69
+ 0 70
= 9178 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
spec 1827 1 3123
spec 1826 5 9187
+ 142 69
= 9189 9179
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
+ 142 70
= 9178 9197
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
+ 142 163
+ 282 341
= 9205 9206
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
+ 282 163
+ 17 341
= 9214 9215
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
= 9205 9215
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9222 9229
imp 9213 9230
+ 282 1861
= 9232 1872
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
= 9232 1863
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 1870 9246
imp 9239 9247
all 9248
spec 1859 1 3123
spec 1858 5 9250
spec 9249 17 9251
spec 9231 0 9252
+ 127 70
= 9189 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
= 1817 9206
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9222 9268
spec 1882 1 3123
spec 1881 17 9270
spec 9269 5 9271
= 70 282
imp 9273 89
all 9274
imp 9275 89
+ 282 7577
+ 17 1554
= 9277 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 9222
imp 9276 9286
= 341 599
imp 9288 89
all 9289
imp 9290 89
+ 127 8149
+ 17 2223
= 9292 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 1870
imp 9291 9301
all 9302
spec 1892 1 3123
spec 1891 127 9304
spec 9303 17 9305
spec 9287 5 9306
mp 1902 3123 3123
intro 9308
intro 9309
mp 1904 3123 9310
intro 9311
dne 9312
mp 584 3123 3123
intro 9314
intro 9315
mp 1901 9313 9316
intro 9317
dne 9318
mp 584 9307 9319
mp 1838 9320 3123
mp 9261 9272 9321
mp 9204 9253 9322
spec 1895 1 3123
spec 1894 17 9324
mp 503 3123 3123
intro 9326
intro 9327
mp 1904 3123 9328
intro 9329
dne 9330
mp 503 9325 9331
mp 9196 9323 9332
mp 9186 9188 9333
mp 371 3123 9334
mp 584 3123 9319
imp 2063 503
imp 455 9337
all 9338
imp 9339 89
imp 9276 9340
imp 9341 89
imp 9342 89
imp 7371 9343
mp 9342 3123 3123
intro 9345
intro 9346
mp 9344 3123 9347
intro 9348
dne 9349
mp 9339 3123 3123
intro 9351
intro 9352
mp 9341 9350 9353
intro 9354
dne 9355
spec 9338 1 9356
+ 282 69
= 9358 9179
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
spec 1826 127 9187
= 9358 9197
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
+ 599 163
= 9374 9206
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
= 9374 9215
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9222 9388
imp 9381 9389
+ 606 1861
= 9391 1872
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
= 9391 1863
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 1870 9405
imp 9398 9406
all 9407
spec 1858 127 9250
spec 9408 17 9409
spec 9390 0 9410
+ 282 70
= 9189 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
spec 9269 127 9271
= 70 599
imp 9421 89
all 9422
imp 9423 89
= 8150 9293
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 9222
imp 9424 9432
= 341 606
imp 9434 89
all 9435
imp 9436 89
+ 127 8170
+ 17 2692
= 9438 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 1870
imp 9437 9447
all 9448
spec 1891 142 9304
spec 9449 17 9450
spec 9433 127 9451
mp 455 9452 3123
+ 142 1554
= 9277 9454
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
+ 599 8149
= 9462 9293
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
+ 17 8149
+ 599 2223
= 9470 9471
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9469 9478
+ 17 8170
= 9480 8172
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9446 9487
all 9488
spec 1882 142 3123
spec 9489 127 9490
spec 9479 17 9491
mp 9461 9492 3123
mp 8146 9453 9493
mp 9419 9420 9494
mp 9373 9411 9495
mp 503 9325 3123
mp 9196 9496 9497
mp 9365 9366 9498
mp 584 9357 9499
mp 455 9500 3123
intro 9501
intro 9502
gen 9503
mp 1907 9336 9504
intro 9505
mp 1910 9335 9506
intro 9507
intro 9508
intro 9509
gen 9510
gen 9511
gen 9512
gen 9513
mp 1919 9177 9514
intro 9515
+ 0 1428
= 1862 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
+ 17 8303
= 9525 1818
imp 9526 89
all 9527
imp 9528 89
spec 9522 0 3123
+ 5 8296
= 9531 9179
spec 9527 1 3123
= 9525 1
= 163 1
+ 0 163
= 1 9536
= 9536 1
+ 0 1379
spec 3 1379 3123
= 9536 2
refl 9179
law 9542
subst 9541 70 1379 7357 9543
subst 9538 9539 1379 9540 9544
subst 9537 9179 1379 9545 9543
subst 9535 1379 9179 9546 7357
subst 7356 70 5 3123 7359
subst 1970 70 9179 9547 9548
+ 5 0
add0 5
law 9551
= 9525 25
refl 9531
law 9554
subst 9553 8296 0 8311 9555
subst 9534 9550 5 9552 9556
subst 9534 5 9179 9549 9557
mp 9532 9533 9558
intro 9559
mp 9529 9530 9560
intro 9561
mp 9524 3123 9562
intro 9563
gen 9564
mp 926 3123 9565
intro 9566
dne 9567
intro 9568
gen 9569
gen 9570
mp 1896 9516 9571
intro 9572
+ 127 1554
= 8138 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
+ 142 2223
= 8150 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
+ 599 8170
+ 282 2692
= 9590 9591
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
* 606 436
+ 282 9599
= 9600 9582
imp 9601 89
all 9602
imp 9603 89
spec 9596 69 3123
* 599 69
+ 142 9606
* 599 70
+ 127 9608
= 9607 9609
spec 9602 70 3123
= 9600 1
* 7575 5
+ 142 9613
* 606 127
* 9615 17
+ 282 9616
= 9617 1
+ 282 7575
= 9619 1
= 8138 1
+ 127 7576
* 9615 5
+ 142 9623
= 9624 1
* 17 599
* 1 9626
+ 9627 127
* 606 163
+ 142 9629
= 1 9630
= 9630 1
+ 127 9627
= 143 8950
spec 15 127 3123
spec 9634 9627 9635
= 9630 143
= 9629 1
* 599 1379
* 606 2487
= 9640 1
* 1 7575
* 5 9615
= 9643 59
* 1 606
= 2223 9645
spec 66 599 3123
spec 9646 17 9647
refl 9642
law 9649
subst 9644 7575 9626 9648 9650
* 3401 17
* 845 1
* 5 2223
= 9653 9654
spec 85 599 6739
spec 9655 17 9656
* 1554 17
* 8149 127
= 9659 1058
spec 9646 1 9647
refl 9658
law 9662
subst 9660 1554 3401 9661 9663
= 1 9659
* 8149 1
* 606 59
= 9666 9667
* 8170 1
* 777 59
= 9669 9670
all 9671
spec 86 599 3123
spec 9672 1 9673
spec 9668 17 9674
subst 9665 9658 9639 9675 9663
subst 9641 9658 9652 9664 9676
subst 9641 9652 9642 9657 9677
subst 9641 9642 9627 9651 9678
= 9629 2223
refl 9608
law 9681
subst 9680 70 1379 7357 9682
subst 9638 9639 9627 9679 9683
refl 9609
law 9685
subst 9637 9608 9627 9684 9686
subst 9632 9633 9628 9636 9687
subst 9631 9609 9628 9688 9686
= 9624 143
= 9623 1
* 9626 1
* 5140 5
= 9693 1
* 17 3401
* 127 845
= 9696 1
* 1379 599
spec 7723 599 7724
* 70 599
* 163 606
= 9701 9645
refl 9700
law 9703
subst 9702 70 1379 7357 9704
= 1 9701
spec 6755 599 7735
subst 9706 9700 9695 9707 9704
subst 9697 9700 9698 9705 9708
subst 9697 9698 9627 9699 9709
* 17 1554
* 127 8149
= 9712 341
refl 9711
law 9714
subst 9713 1554 3401 9661 9715
* 5140 1
* 127 2223
= 9717 9718
spec 7733 599 7734
spec 9719 1 9720
subst 9694 9711 9695 9716 9721
subst 9694 9695 9627 9710 9722
= 9623 64
refl 7576
law 9725
subst 9724 7575 9626 9648 9726
subst 9691 9692 9627 9723 9727
refl 9622
law 9729
subst 9690 7576 9627 9728 9730
subst 9625 9633 9628 9636 9731
subst 9625 9628 9609 9689 9732
+ 142 64
= 8138 9734
= 1 9615
refl 7575
law 9737
subst 9736 7575 282 3123 9738
refl 1831
law 9740
subst 9735 282 7575 9739 9741
subst 9621 9622 9609 9733 9742
subst 9620 1831 9609 9743 3123
+ 282 1379
= 9617 9745
refl 9614
law 9747
subst 9746 7575 282 3123 9748
subst 9618 1830 9609 9744 9749
* 5 9626
+ 9751 142
= 1 9617
+ 142 9751
spec 3405 9751 3406
= 9617 1344
= 9616 1
* 9626 5
* 5140 17
= 9759 1
* 17 937
* 127 3617
= 9762 1
* 6735 599
= 7714 7740
spec 6756 17 6757
spec 9765 599 9766
* 69 599
* 436 606
= 9769 9645
refl 9768
law 9771
subst 9770 69 6735 7238 9772
= 1 9769
= 1235 7703
spec 7733 5 7734
spec 9775 599 9776
subst 9774 9768 9761 9777 9772
subst 9763 9768 9764 9773 9778
subst 9763 9764 9751 9767 9779
* 17 7577
* 606 17
* 127 9782
= 9783 341
spec 9646 5 9647
refl 9781
law 9786
subst 9784 7577 937 9785 9787
spec 9719 5 9720
subst 9760 9781 9761 9788 9789
subst 9760 9761 9751 9780 9790
= 9616 1379
refl 9613
law 9793
subst 9792 7575 9626 9648 9794
subst 9757 9758 9751 9791 9795
subst 9756 9613 9751 9796 9748
subst 9618 9754 9752 9755 9797
subst 9753 9614 9752 9798 9748
= 9600 1344
= 9599 1
* 599 6735
* 606 2083
= 9803 1
* 5 7575
* 17 9615
= 9806 70
refl 9805
law 9808
subst 9807 7575 9626 9648 9809
* 937 17
* 3617 1
* 17 2223
= 9812 9813
spec 6756 599 6757
spec 9814 17 9815
* 7577 17
* 9782 127
= 9818 1058
refl 9817
law 9820
subst 9819 7577 937 9785 9821
= 1 9818
* 9782 1
* 606 70
= 9824 9825
spec 9672 5 9673
spec 9826 17 9827
subst 9823 9817 9802 9828 9821
subst 9804 9817 9811 9822 9829
subst 9804 9811 9805 9816 9830
subst 9804 9805 9751 9810 9831
= 9599 2223
refl 9606
law 9834
subst 9833 69 6735 7238 9835
subst 9801 9802 9751 9832 9836
refl 9607
law 9838
subst 9800 9606 9751 9837 9839
subst 9612 9754 9752 9755 9840
subst 9612 9752 9614 9799 9841
subst 9612 9614 9609 9750 9842
mp 9610 9611 9843
intro 9844
mp 9604 9605 9845
intro 9846
mp 9598 3123 9847
intro 9848
gen 9849
mp 1834 3123 9850
intro 9851
dne 9852
mp 9589 3123 9853
intro 9854
gen 9855
mp 1837 3123 9856
intro 9857
dne 9858
mp 9581 3123 9859
intro 9860
gen 9861
mp 1886 3123 9862
intro 9863
dne 9864
intro 9865
intro 9866
gen 9867
gen 9868
gen 9869
gen 9870
mp 1893 9573 9871
intro 9872
spec 8144 1 3123
= 1863 1862
spec 8132 5 3123
+ 142 2816
= 1 9877
refl 1862
law 9879
subst 9878 1862 1863 3123 9880
mp 9875 9876 9881
intro 9882
mp 8134 9874 9883
intro 9884
mp 8146 3123 9885
intro 9886
gen 9887
mp 1866 3123 9888
intro 9889
dne 9890
mp 8137 3123 9891
intro 9892
gen 9893
mp 1869 3123 9894
intro 9895
dne 9896
intro 9897
gen 9898
gen 9899
gen 9900
mp 1883 9873 9901
intro 9902
= 9277 9574
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
= 9462 9582
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
+ 606 8170
= 9918 9591
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
+ 777 6449
+ 599 2796
= 9926 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
* 777 148
+ 606 9935
= 9936 9591
imp 9937 89
all 9938
imp 9939 89
spec 9932 150 3123
* 606 150
+ 599 9942
* 606 25
+ 142 9944
= 9943 9945
spec 9938 25 3123
= 9936 1
+ 599 9615
+ 9949 8149
* 777 142
+ 606 9951
* 777 17
+ 9952 9953
= 9954 1
+ 282 9782
+ 9956 8149
+ 599 8639
+ 9958 9953
= 9959 1
+ 8150 9782
+ 599 9953
+ 9962 8639
= 9963 1
+ 9582 9782
+ 282 8170
+ 9966 8639
= 9967 1
+ 3617 142
+ 9645 9969
* 777 150
+ 282 9971
= 1 9972
= 9972 1
+ 9645 3617
+ 142 9975
+ 1012 3634
+ 282 9977
= 9978 1
+ 142 3617
+ 9645 9980
+ 282 3634
+ 1012 9982
+ 1012 1
= 9983 9984
spec 3405 3617 3406
refl 9981
law 9987
subst 9985 9980 9969 9986 9988
+ 282 9984
+ 1012 1344
= 9990 9991
+ 599 8
+ 5 1503
= 9993 9994
all 9995
spec 34 142 3123
spec 9996 9645 9997
spec 9992 3617 9998
subst 9979 9981 9970 9989 9999
= 9972 1344
= 9971 1
* 606 42
+ 5 127
* 777 10004
= 10005 1
+ 2223 9782
+ 8170 8639
= 10008 1
+ 9645 9782
+ 1012 8639
= 10011 9984
* 1 777
= 2692 10013
spec 66 606 3123
spec 10014 17 10015
refl 10010
law 10017
subst 10012 9782 3617 10016 10018
+ 1 8639
= 10008 10020
spec 10014 1 10015
refl 10007
law 10023
subst 10021 2223 9645 10022 10024
subst 10009 10010 9975 10019 10025
* 777 8
+ 8170 2692
= 10027 10028
* 810 8
+ 6449 2796
= 10030 10031
all 10032
spec 74 606 3123
spec 10033 1 10034
spec 10029 17 10035
subst 10006 10007 9975 10026 10036
= 9971 2692
spec 4667 1 4668
refl 9944
law 10040
subst 10038 25 42 10039 10041
subst 10002 10003 9975 10037 10042
refl 9945
law 10044
subst 10001 9944 9975 10043 10045
subst 9974 9976 9970 10000 10046
subst 9973 9945 9970 10047 10045
+ 9645 142
+ 10049 3617
+ 1012 282
+ 10051 3634
= 10052 1
+ 10051 1
= 10054 9991
* 17 810
+ 10056 5
+ 10057 1
+ 10056 8
= 10058 10059
all 10060
spec 23 9645 3123
spec 10061 142 10062
spec 10055 3617 10063
subst 10053 9981 9970 9989 10064
+ 10049 9782
+ 10051 8639
= 10067 10054
refl 10066
law 10069
subst 10068 9782 3617 10016 10070
= 9967 10020
= 9966 1
+ 142 9645
spec 3405 9645 3406
= 9966 1344
refl 9582
law 10077
subst 10076 2223 9645 10022 10078
subst 10073 10074 10049 10075 10079
refl 9965
law 10081
subst 10072 9582 10049 10080 10082
subst 9968 10066 10050 10071 10083
subst 9968 10050 9970 10065 10084
subst 9968 9970 9945 10048 10085
= 9963 10020
refl 9961
law 10088
subst 10087 8150 9582 3123 10089
subst 9964 9965 9945 10086 10090
+ 3617 282
+ 845 10092
= 1 9963
+ 845 282
+ 10095 3617
* 17 777
+ 10097 599
+ 10098 3634
= 10099 1
+ 282 3617
+ 845 10101
+ 599 3634
+ 10097 10103
+ 10097 1
= 10104 10105
spec 3374 3617 3375
refl 10102
law 10108
subst 10106 10101 10092 10107 10109
+ 10098 1
+ 10097 1503
= 10111 10112
* 127 810
+ 10114 5
+ 10115 1
+ 10114 8
= 10116 10117
all 10118
spec 23 845 3123
spec 10119 282 10120
spec 10113 3617 10121
subst 10100 10102 10093 10110 10122
+ 10095 9782
+ 10098 8639
= 10125 10111
refl 10124
law 10127
subst 10126 9782 3617 10016 10128
= 9962 1
+ 282 845
spec 3374 845 3375
= 9962 1503
spec 10014 5 10015
refl 8150
law 10135
subst 10133 8149 845 10134 10136
subst 10130 10131 10095 10132 10137
subst 10087 8150 10095 10138 10089
subst 9964 10124 10096 10129 10139
subst 9964 10096 10093 10123 10140
subst 10094 9961 10093 10141 10089
+ 10092 845
+ 3634 599
+ 10144 10097
= 10145 1
+ 3617 10095
+ 3634 10105
+ 3634 1
+ 10097 10149
= 10148 10150
+ 3687 8
+ 3687 1
+ 5 10153
= 10152 10154
all 10155
spec 34 3617 3123
spec 10156 845 10157
spec 10151 282 10158
+ 3617 10131
+ 599 10097
+ 3634 10161
= 10162 10149
refl 10160
law 10164
subst 10163 10131 10095 10132 10165
+ 10144 1
+ 3634 1503
= 10167 10168
+ 3687 5
+ 10170 1
= 10171 10152
all 10172
spec 23 3617 3123
spec 10173 282 10174
spec 10169 845 10175
subst 10146 10160 10147 10166 10176
subst 10146 10147 10093 10159 10177
+ 10092 8149
+ 10144 9953
= 10180 10167
refl 10179
law 10182
subst 10181 8149 845 10134 10183
+ 1 9953
= 9959 10185
= 9958 1
= 9958 1503
refl 9956
law 10189
subst 10188 9782 3617 10016 10190
subst 10187 10101 10092 10107 10191
refl 9957
law 10193
subst 10186 9956 10092 10192 10194
subst 9960 10179 10143 10184 10195
subst 9960 10143 10093 10178 10196
subst 9960 10093 9961 10142 10197
subst 9960 9961 9945 10091 10198
= 9954 10185
refl 9950
law 10201
subst 10200 9949 9956 3123 10202
subst 9955 9957 9945 10199 10203
+ 5140 599
+ 845 10205
= 1 9954
+ 10205 845
* 142 777
+ 10209 606
+ 10210 10097
= 10211 1
+ 845 599
+ 5140 10213
+ 10209 10105
+ 10209 1
+ 10097 10216
= 10215 10217
* 282 810
+ 10219 8
+ 10219 1
+ 5 10221
= 10220 10222
all 10223
spec 34 5140 3123
spec 10224 845 10225
spec 10218 599 10226
+ 599 845
+ 5140 10228
+ 606 10097
+ 10209 10230
= 10231 10216
+ 1 606
= 2178 10233
spec 15 599 3123
spec 10234 845 10235
refl 10229
law 10237
subst 10232 10228 10213 10236 10238
+ 10210 1
+ 10209 2178
= 10240 10241
+ 10219 5
+ 10243 1
= 10244 10220
all 10245
spec 23 5140 3123
spec 10246 599 10247
spec 10242 845 10248
subst 10212 10229 10214 10239 10249
subst 10212 10214 10206 10227 10250
+ 10205 8149
+ 10210 9953
= 10253 10240
refl 10252
law 10255
subst 10254 8149 845 10134 10256
= 9952 1
+ 599 5140
spec 10234 5140 10235
= 9952 2178
spec 10014 127 10015
refl 9949
law 10263
subst 10261 9615 5140 10262 10264
subst 10258 10259 10205 10260 10265
subst 10200 9949 10205 10266 10202
subst 9955 10252 10208 10257 10267
subst 9955 10208 10206 10251 10268
subst 10207 9950 10206 10269 10202
+ 845 5140
+ 599 10271
+ 10097 10209
+ 606 10273
= 10274 1
+ 845 10259
+ 606 10209
+ 10097 10277
= 10278 10105
refl 10276
law 10280
subst 10279 10259 10205 10260 10281
+ 606 10105
+ 10097 2178
= 10283 10284
+ 777 8
+ 5 2646
= 10286 10287
all 10288
spec 34 599 3123
spec 10289 845 10290
spec 10285 5140 10291
subst 10275 10276 10206 10282 10292
= 9936 2178
= 9935 1
* 606 10004
+ 17 142
* 777 10297
= 10298 1
+ 8149 9615
+ 9953 9951
= 10301 1
+ 845 9615
+ 10097 9951
= 10304 10105
refl 10303
law 10306
subst 10305 9615 5140 10262 10307
+ 1 9951
= 10301 10309
refl 10300
law 10311
subst 10310 8149 845 10134 10312
subst 10302 10303 10271 10308 10313
* 777 25
+ 9953 2692
= 10315 10316
spec 10033 5 10034
spec 10317 127 10318
subst 10299 10300 10271 10314 10319
= 9935 2692
spec 9634 5 9635
refl 9942
law 10323
subst 10321 150 10004 10322 10324
subst 10295 10296 10271 10320 10325
refl 9943
law 10327
subst 10294 9942 10271 10326 10328
subst 9948 10272 10206 10293 10329
subst 9948 10206 9950 10270 10330
subst 9948 9950 9945 10204 10331
mp 9946 9947 10332
intro 10333
mp 9940 9941 10334
intro 10335
mp 9934 3123 10336
intro 10337
gen 10338
mp 9585 3123 10339
intro 10340
dne 10341
mp 9925 3123 10342
intro 10343
gen 10344
mp 9588 3123 10345
intro 10346
dne 10347
mp 9917 3123 10348
intro 10349
gen 10350
mp 1834 3123 10351
intro 10352
dne 10353
mp 9910 3123 10354
intro 10355
gen 10356
mp 1837 3123 10357
intro 10358
dne 10359
intro 10360
intro 10361
gen 10362
gen 10363
gen 10364
gen 10365
mp 1860 9903 10366
intro 10367
+ 127 161
= 1428 10369
imp 10370 89
all 10371
imp 10372 89
= 1428 161
imp 10374 89
all 10375
imp 10376 89
+ 142 5
= 1283 10378
imp 10379 89
all 10380
imp 10381 89
= 1283 142
imp 10383 89
all 10384
imp 10385 89
imp 10382 10386
imp 1287 10387
= 1554 18
imp 10389 89
all 10390
imp 10391 89
= 1554 17
imp 10393 89
all 10394
imp 10395 89
imp 10392 10396
imp 1597 10397
all 10398
spec 1815 127 3123
spec 10399 17 10400
spec 10388 163 10401
= 163 163
spec 10375 5 3123
refl 163
law 10405
mp 10403 10404 10406
intro 10407
mp 10377 10402 10408
= 341 1817
spec 10371 1 3123
= 1861 1
= 1 10369
refl 1817
law 10414
subst 10413 1817 1818 3123 10415
+ 0 1861
= 1 10417
= 10417 1
+ 0 1058
spec 3 1058 3123
= 10417 2
refl 1818
law 10423
subst 10422 341 1058 6787 10424
subst 10419 10420 1058 10421 10425
subst 10418 1818 1058 10426 10424
subst 10412 1058 1818 10427 6787
subst 10412 1818 1817 10416 10428
mp 10410 10411 10429
intro 10430
mp 10373 10409 10431
mp 1887 3123 10432
intro 10433
gen 10434
mp 1821 3123 10435
intro 10436
dne 10437
mp 345 3123 10438
intro 10439
gen 10440
mp 1824 3123 10441
intro 10442
dne 10443
intro 10444
gen 10445
gen 10446
mp 1828 10368 10447
intro 10448
+ 5 17
= 341 10450
imp 10451 89
all 10452
imp 10453 89
= 1428 17
imp 10455 89
all 10456
imp 10457 89
= 1428 18
imp 10459 89
all 10460
imp 10461 89
imp 10462 1432
imp 10458 10463
= 1283 18
imp 10465 89
all 10466
imp 10467 89
imp 10468 1287
imp 1391 10469
all 10470
spec 1810 17 3123
spec 10471 1 10472
spec 10464 5 10473
mp 931 10474 3123
spec 8432 1 8433
subst 1432 8 13 10476 3123
mp 10454 10475 10477
intro 10478
intro 10479
gen 10480
gen 10481
gen 10482
mp 1816 10449 10483
intro 10484
= 1428 2277
imp 10486 89
all 10487
= 1283 127
imp 10489 89
all 10490
imp 10491 89
+ 5419 1
= 10493 142
imp 10494 89
all 10495
imp 10496 89
spec 102 142 3123
subst 1597 0 17 9159 10498
intro 10499
= 128 0
imp 10501 89
all 10502
imp 10503 89
spec 1718 17 3123
+ 127 142
+ 10506 1
+ 0 142
= 10507 10508
imp 10509 89
all 10510
imp 10511 89
+ 10378 1
+ 0 5
= 10513 10514
imp 10515 89
all 10516
imp 10517 89
= 143 0
imp 10519 89
all 10520
imp 10521 89
imp 10518 10522
+ 562 1
= 10524 18
imp 10525 89
all 10526
imp 10527 89
= 1344 17
imp 10529 89
all 10530
imp 10531 89
imp 10528 10532
all 10533
spec 181 17 3123
spec 10534 0 10535
spec 10523 127 10536
= 10493 10508
imp 10538 89
all 10539
imp 10540 89
= 10507 5419
imp 10542 89
all 10543
imp 10544 89
+ 142 282
+ 10546 1
= 10547 5541
imp 10548 89
all 10549
imp 10550 89
+ 5541 1
= 10552 5
imp 10553 89
all 10554
imp 10555 89
= 10547 5
imp 10557 89
all 10558
imp 10559 89
imp 10556 10560
imp 10551 10561
+ 0 127
+ 282 599
+ 10564 1
= 10565 17
imp 10566 89
all 10567
imp 10568 89
= 10565 5
imp 10570 89
all 10571
imp 10572 89
imp 123 10573
imp 10569 10574
all 10575
+ 17 127
spec 140 10577 3123
spec 10576 2277 10578
spec 10562 10563 10579
= 10577 2277
= 10506 1
imp 10582 10560
spec 125 10577 3123
spec 10583 2277 10584
spec 9634 17 9635
refl 2277
law 10587
subst 5420 2277 10577 10586 10588
mp 10581 10585 10589
mp 10545 10580 10590
= 143 10508
imp 10592 89
all 10593
imp 10594 89
= 10552 282
imp 10596 89
all 10597
imp 10598 89
= 1344 5
imp 10600 89
all 10601
imp 10602 89
imp 10603 10556
imp 10599 10604
+ 599 282
+ 10606 1
= 10607 17
imp 10608 89
all 10609
imp 10610 89
= 10607 5
imp 10612 89
all 10613
imp 10614 89
imp 123 10615
imp 10611 10616
all 10617
spec 140 2277 3123
spec 10618 127 10619
spec 10605 10563 10620
mp 10497 10621 3123
= 127 10563
= 142 1
imp 10624 10603
spec 125 127 3123
spec 10625 10563 10626
= 1 10508
spec 3 127 3123
refl 10563
law 10630
subst 10628 10563 127 10629 10631
mp 10623 10627 10632
mp 10595 10622 10633
mp 10541 10591 10634
mp 10512 10537 10635
mp 10504 10505 10636
mp 1233 10500 10637
intro 10638
= 8575 142
imp 10640 89
all 10641
imp 10642 89
= 10493 1829
imp 10644 89
all 10645
imp 10646 89
= 10552 7575
imp 10648 89
all 10649
imp 10650 89
+ 7575 1
= 10652 5
imp 10653 89
all 10654
imp 10655 89
imp 10656 10556
imp 10651 10657
spec 10618 1428 10619
spec 10658 127 10659
= 2277 1428
= 5419 1
imp 10662 10556
spec 125 2277 3123
spec 10663 1428 10664
= 1 1829
refl 1428
law 10667
subst 10666 1428 2277 3123 10668
mp 10661 10665 10669
mp 10647 10660 10670
= 8361 142
imp 10672 89
all 10673
imp 10674 89
= 8575 2816
imp 10676 89
all 10677
imp 10678 89
= 10652 6564
imp 10680 89
all 10681
imp 10682 89
+ 6564 1
= 10684 5
imp 10685 89
all 10686
imp 10687 89
imp 10688 10656
imp 10683 10689
+ 9615 1
= 10691 17
imp 10692 89
all 10693
imp 10694 89
= 10691 5
imp 10696 89
all 10697
imp 10698 89
imp 123 10699
imp 10695 10700
all 10701
spec 140 1428 3123
spec 10702 1861 10703
spec 10690 127 10704
= 1344 282
imp 10706 89
all 10707
imp 10708 89
= 1503 599
imp 10710 89
all 10711
imp 10712 89
= 10652 7577
imp 10714 89
all 10715
imp 10716 89
imp 123 10717
imp 10713 10718
= 2178 606
imp 10720 89
all 10721
imp 10722 89
+ 9782 1
= 10724 8149
imp 10725 89
all 10726
imp 10727 89
imp 123 10728
imp 10723 10729
all 10730
= 2646 127
imp 10732 89
all 10733
imp 10734 89
+ 9953 1
= 10736 163
imp 10737 89
all 10738
imp 10739 89
imp 123 10740
imp 10735 10741
all 10742
all 10743
spec 172 142 3123
spec 10744 142 10745
spec 10731 1 10746
spec 10719 5 10747
spec 107 142 3123
mp 10709 10748 10749
imp 375 367
spec 221 5 3123
spec 10751 1 10752
mp 215 10753 3123
mp 219 10750 10754
mp 10679 10705 10755
= 1861 127
= 2816 1
imp 10758 10688
spec 125 1861 3123
spec 10759 127 10760
mp 10757 10761 3123
mp 10675 10756 10762
mp 10643 10671 10763
mp 10497 10639 10764
mp 10492 3123 10765
intro 10766
= 1554 142
imp 10768 89
all 10769
imp 10770 89
spec 10769 1 3123
= 8130 5419
+ 1 7577
= 10774 8950
= 7577 142
imp 10775 10776
+ 1 9782
= 10778 13
= 9782 5
imp 10779 10780
all 10781
spec 46 1283 3123
spec 10782 127 10783
spec 10777 142 10784
= 9277 1
+ 2816 1283
+ 6564 7577
= 10788 1
* 282 25
* 599 150
= 10791 1
= 10791 1554
refl 10790
law 10794
subst 10793 25 5 3123 10795
subst 10792 1829 5419 3123 10796
= 1 10791
* 599 128
+ 6564 1554
= 10799 10800
* 606 8
+ 8149 2223
= 10802 10803
all 10804
spec 74 282 3123
spec 10805 17 10806
spec 10801 1 10807
subst 10798 10790 10787 10808 10795
subst 10789 10790 5419 10797 10809
= 9277 10774
= 1 6564
refl 2816
law 10813
subst 10812 2816 142 3123 10814
refl 8130
law 10816
subst 10811 142 2816 10815 10817
subst 10786 10787 5419 10810 10818
mp 10773 10785 10819
mp 10489 10772 10820
intro 10821
mp 10771 3123 10822
intro 10823
gen 10824
mp 122 3123 10825
intro 10826
dne 10827
mp 10492 3123 10828
intro 10829
mp 215 10767 10830
intro 10831
dne 10832
mp 10492 3123 10833
intro 10834
gen 10835
mp 10488 3123 10836
intro 10837
dne 10838
mp 10458 3123 10839
intro 10840
gen 10841
mp 344 3123 10842
intro 10843
dne 10844
intro 10845
intro 10846
gen 10847
gen 10848
gen 10849
mp 1811 10485 10850
intro 10851
mp 1786 3123 3123
intro 10853
intro 10854
mp 1788 3123 10855
intro 10856
dne 10857
mp 371 3123 3123
intro 10859
intro 10860
mp 1785 10858 10861
intro 10862
dne 10863
mp 371 3123 10864
mp 1788 3123 9328
intro 10866
dne 10867
mp 503 3123 10868
imp 584 503
imp 455 10870
all 10871
imp 10872 89
imp 7250 10873
imp 10874 89
imp 10875 89
imp 7371 10876
mp 10875 3123 3123
intro 10878
intro 10879
mp 10877 3123 10880
intro 10881
dne 10882
mp 10872 3123 3123
intro 10884
intro 10885
mp 10874 10883 10886
intro 10887
dne 10888
spec 10871 1 10889
mp 584 10890 3123
mp 503 10891 3123
intro 10892
intro 10893
gen 10894
mp 1792 10869 10895
intro 10896
mp 1795 10865 10897
intro 10898
intro 10899
gen 10900
gen 10901
gen 10902
mp 1802 10852 10903
intro 10904
imp 1757 89
all 10906
imp 10907 89
imp 8354 89
all 10909
imp 10910 89
spec 10909 1 3123
imp 1928 8354
imp 1969 8385
all 10914
imp 8479 8411
all 10916
all 10917
spec 1761 127 3123
spec 10918 17 10919
spec 10915 5 10920
spec 10913 1 10921
mp 1734 10922 3123
mp 1757 10912 10923
intro 10924
mp 10911 3123 10925
intro 10926
gen 10927
mp 1736 3123 10928
intro 10929
dne 10930
mp 10908 3123 10931
intro 10932
gen 10933
mp 1739 9063 10934
intro 10935
dne 10936
mp 1778 3123 10937
intro 10938
= 5 5
imp 206 10940
+ 59 17
= 10942 17
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 201 10947
imp 10948 89
imp 332 10949
imp 10950 89
imp 10941 10951
imp 10952 89
spec 1776 5 3123
intro 4372
mp 10941 3123 10955
mp 10950 10956 9126
intro 10957
mp 10953 10954 10958
intro 10959
mp 1778 3123 10960
intro 10961
mp 207 10939 10962
intro 10963
dne 10964
gen 10965
gen 10966
mp 1780 10905 10967
intro 10968
mp 1745 3123 9163
mp 510 3123 9154
spec 1748 5 3123
mp 1733 3123 8494
intro 10973
dne 10974
mp 1731 10972 10975
intro 10976
mp 1750 10971 10977
intro 10978
intro 10979
mp 1754 10970 10980
intro 10981
intro 10982
gen 10983
gen 10984
gen 10985
gen 10986
mp 1762 10969 10987
intro 10988
spec 425 1 3123
mp 332 10990 3123
imp 8263 89
all 10992
imp 10993 89
imp 8276 89
all 10995
imp 10996 89
subst 1707 5 208 3123 4372
= 7 183
imp 10999 89
all 11000
imp 11001 89
+ 8857 5
= 11003 142
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11002 11008
imp 11009 89
imp 11010 89
all 11011
spec 403 1 3123
spec 402 17 11013
+ 8868 1
= 11015 282
imp 11016 89
imp 7896 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
= 7 650
imp 11026 89
all 11027
imp 11028 89
+ 655 1
= 11030 599
imp 11031 89
imp 11029 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
spec 11038 1 3123
imp 673 11005
imp 11042 89
spec 11020 5 3123
mp 673 3123 3123
mp 11004 11045 3123
intro 11046
mp 11043 11044 11047
intro 11048
mp 11022 11041 11049
intro 11050
mp 11040 3123 11051
intro 11052
gen 11053
mp 11006 3123 11054
intro 11055
dne 11056
intro 11057
mp 11007 3123 3123
intro 11059
intro 11060
mp 11009 3123 11061
intro 11062
dne 11063
mp 11007 11058 11064
intro 11065
mp 11002 3123 3123
intro 11067
intro 11068
mp 11009 3123 11069
intro 11070
dne 11071
mp 11002 11066 11072
intro 11073
mp 11010 11074 3123
mp 11025 3123 11075
intro 11076
gen 11077
mp 11012 11014 11078
intro 11079
dne 11080
subst 10997 208 5 10998 11081
mp 10994 3123 11082
intro 11083
gen 11084
mp 211 10991 11085
intro 11086
dne 11087
intro 11088
gen 11089
gen 11090
mp 1743 10989 11091
intro 11092
mp 102 3123 7678
spec 92 1 3123
mp 92 3123 11095
intro 3123
intro 11097
gen 11098
mp 1722 11096 11099
intro 11100
mp 1725 11094 11101
intro 11102
gen 11103
mp 1729 11093 11104
intro 11105
spec 229 1 3123
spec 228 0 11107
mp 1717 11108 3123
mp 112 11109 9057
intro 11110
gen 11111
mp 1719 11106 11112
intro 11113
imp 2255 2217
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 2231
imp 11120 89
imp 11121 89
imp 2381 11122
imp 11123 89
imp 11124 89
imp 2240 11125
imp 11126 89
imp 2176 1509
imp 4325 2383
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 2391
imp 11134 89
imp 11135 89
imp 11128 11136
imp 11137 89
imp 11138 89
imp 4573 11139
imp 11140 89
= 17 142
imp 11141 11142
imp 11127 11143
imp 5599 6926
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
= 2692 127
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 2939 11154
imp 2691 11155
imp 11156 89
imp 11149 11157
imp 11158 89
imp 11159 89
imp 5585 11160
imp 11161 89
imp 11162 89
imp 5584 11163
imp 11164 89
imp 2950 1610
imp 11165 11166
all 11167
imp 3557 1415
imp 2786 3595
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 3604
imp 11175 89
imp 11176 89
imp 11169 11177
imp 11178 89
imp 11179 89
imp 2755 11180
imp 11181 89
imp 11182 8580
imp 5661 11183
all 11184
all 11185
imp 2836 1350
imp 3741 1350
imp 1292 2854
all 11189
all 11190
imp 11191 1312
imp 11192 89
imp 11193 89
imp 262 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
= 1058 810
imp 11203 89
imp 11202 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
= 2878 127
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 3750 11214
imp 2877 11215
imp 11216 89
imp 11209 11217
imp 11218 89
imp 11219 89
imp 11188 11220
imp 11221 89
imp 11222 89
imp 11187 11223
imp 11224 89
imp 3761 1610
imp 11225 11226
all 11227
all 11228
all 11229
imp 2969 1350
imp 1292 2987
all 11232
all 11233
imp 11234 1312
imp 11235 89
imp 11236 89
imp 262 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 1543
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
= 3011 127
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 1553 11255
imp 3010 11256
imp 11257 89
imp 11250 11258
imp 11259 89
imp 11260 89
imp 1510 11261
imp 11262 89
imp 11263 89
imp 11231 11264
imp 11265 89
imp 3001 1588
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 3844
imp 11272 89
imp 11273 89
imp 1572 11274
imp 11275 89
imp 11276 89
imp 2970 11277
imp 11278 89
imp 11279 1610
imp 11266 11280
all 11281
all 11282
all 11283
all 11284
spec 1617 282 3123
spec 11285 142 11286
spec 11230 5 11287
spec 11186 1 11288
spec 11168 127 11289
spec 11144 17 11290
mp 1609 11291 3123
mp 1570 11292 3123
mp 8317 3123 11293
intro 11294
gen 11295
mp 1705 3123 11296
intro 11297
dne 11298
intro 11299
gen 11300
intro 11301
gen 11302
gen 11303
gen 11304
gen 11305
mp 1714 11114 11306
intro 11307
imp 1279 1418
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 1234 1288
imp 1248 11314
imp 11315 89
imp 11313 11316
imp 11317 89
imp 11318 89
imp 1417 11319
imp 11320 89
imp 11321 89
imp 4965 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
spec 1702 5 3123
spec 11330 1 11331
imp 1279 2576
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 1387 1288
imp 1248 11338
imp 11339 89
imp 11337 11340
imp 11341 89
imp 11342 89
imp 3485 11343
imp 11344 89
imp 11345 89
imp 4965 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 1706 89
all 11355
imp 11356 89
imp 1378 2576
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 11340
imp 11363 89
imp 11364 89
imp 1351 11365
imp 11366 89
imp 11367 89
imp 1349 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
spec 11355 5 3123
spec 11371 1 3123
mp 1444 11375 3123
intro 11376
mp 11373 11374 11377
intro 11378
mp 11357 3123 11379
intro 11380
gen 11381
mp 1621 3123 11382
intro 11383
dne 11384
mp 11354 3123 11385
intro 11386
gen 11387
mp 1700 11332 11388
intro 11389
dne 11390
gen 11391
gen 11392
mp 1703 11308 11393
intro 11394
imp 466 11330
all 11396
all 11397
= 7 6
imp 11399 89
all 11400
imp 11401 89
imp 11002 11330
imp 3224 89
all 11404
imp 11405 89
imp 466 11406
all 11407
spec 11408 208 3123
spec 11403 1 11409
spec 107 208 3123
mp 11402 11410 11411
gen 11412
intro 11413
all 11403
imp 11397 11415
all 11416
= 7 0
imp 11418 89
all 11419
imp 11420 89
imp 11421 1701
all 11422
ind 11397
spec 196 1 3123
imp 112 201
imp 266 11426
spec 7915 0 7916
spec 11427 1 11428
mp 11421 11429 3123
mp 112 11430 9057
mp 195 11425 11431
intro 11432
dne 11433
intro 11434
gen 11435
mp 11423 11424 11436
imp 1466 89
imp 1414 1468
imp 1415 1468
imp 3314 3281
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
imp 2358 1433
imp 1427 11446
imp 11447 89
imp 11445 11448
imp 11449 89
imp 11450 89
imp 11440 11451
imp 11452 89
imp 11453 89
imp 11439 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
spec 11328 0 3123
imp 1466 1468
imp 3181 968
imp 11462 89
imp 11463 89
imp 262 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
= 64 5
imp 11473 89
imp 11472 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 207 1482
imp 1480 11480
imp 11481 89
imp 11479 11482
imp 11483 89
imp 11484 89
imp 9104 11485
imp 11486 89
imp 11487 89
imp 11461 11488
imp 11489 89
spec 11457 1 3123
mp 11461 3123 9118
imp 5236 306
imp 11493 89
imp 11494 89
imp 262 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 56 89
imp 11503 11504
imp 11505 89
spec 11477 51 3123
spec 317 17 3123
mp 11503 3123 11508
spec 56 1 3123
mp 56 11509 11510
intro 11511
mp 11506 11507 11512
intro 11513
mp 11479 3123 11514
mp 11481 11515 11098
intro 11516
mp 11484 9119 11517
intro 11518
mp 11487 11492 11519
intro 11520
mp 11490 11491 11521
intro 11522
mp 11459 11460 11523
intro 11524
mp 11330 3123 11525
intro 11526
imp 1586 2576
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 1387 1598
imp 1552 11533
imp 11534 89
imp 11532 11535
imp 11536 89
imp 11537 89
imp 3485 11538
imp 11539 89
imp 11540 89
imp 1571 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 2563 89
all 11550
imp 11551 89
imp 510 11552
spec 11553 1 3123
+ 249 1
= 11555 17
imp 11556 89
all 11557
imp 11558 89
= 7 249
imp 11560 89
all 11561
imp 11562 89
* 51 17
s 11564
= 184 11565
imp 11566 89
all 11567
imp 11568 89
+ 11565 1
= 11570 5
imp 11571 89
all 11572
imp 11573 89
imp 11574 201
imp 11569 11575
s 55
spec 7915 11577 7916
spec 11576 5 11578
= 208 11577
= 6 1
imp 11581 201
spec 125 208 3123
spec 11582 11577 11583
= 1 249
= 249 1
+ 1 51
spec 15 1 3123
spec 14 51 11588
+ 5 51
= 1 11590
= 11590 1
+ 1 0
s 11593
s 9550
= 11595 208
add0 1
law 11597
refl 11594
law 11599
subst 11596 11593 1 11598 11600
addS 1 0
law 11602
subst 11592 11594 208 11601 11603
refl 11587
law 11605
subst 11591 11587 208 11604 11606
= 249 208
refl 11577
law 11609
subst 11608 55 1 11510 11610
subst 11586 208 11587 11607 11611
subst 11586 11587 319 11589 11612
subst 11585 11577 319 11613 11610
subst 11581 11587 319 11589 11607
subst 11581 319 11577 11614 11615
mp 11580 11584 11616
mp 11563 11579 11617
= 1965 17
imp 11619 89
all 11620
imp 11621 89
= 11555 1861
imp 11623 89
all 11624
imp 11625 89
= 11570 2816
imp 11627 89
all 11628
imp 11629 89
= 8361 5
imp 11631 89
all 11632
imp 11633 89
imp 11634 11574
imp 11630 11635
* 51 127
s 11637
+ 11638 1
= 11639 17
imp 11640 89
all 11641
imp 11642 89
= 11639 5
imp 11644 89
all 11645
imp 11646 89
imp 123 11647
imp 11643 11648
all 11649
spec 140 11577 3123
spec 11650 341 11651
spec 11636 5 11652
= 11570 1829
imp 11654 89
all 11655
imp 11656 89
imp 123 11657
imp 328 11658
imp 1248 11659
= 11570 7577
imp 11661 89
all 11662
imp 11663 89
imp 123 11664
imp 328 11665
imp 1552 11666
all 11667
= 11570 163
imp 11669 89
all 11670
imp 11671 89
imp 123 11672
imp 328 11673
imp 1480 11674
all 11675
all 11676
spec 1697 51 3123
spec 11677 127 11678
spec 11668 1 11679
spec 11660 1 11680
imp 1414 89
imp 10603 89
imp 11683 1964
spec 646 127 3123
spec 11684 51 11685
mp 11682 11686 3123
mp 1427 11681 11687
= 1428 0
mul0 127
law 11690
subst 11689 0 1 9122 11691
subst 1970 341 0 11692 7631
mp 1415 3123 11693
intro 11694
mp 206 11695 9059
intro 11696
mp 4311 9058 11697
mp 332 11688 11698
spec 107 1 3123
mp 107 11699 11700
mp 11626 11653 11701
imp 10412 11634
spec 125 341 3123
spec 11703 5 11704
mp 928 11705 3123
mp 11622 11702 11706
mp 11559 11618 11707
mp 466 11554 11708
imp 2433 89
all 11710
imp 11711 89
imp 2682 2383
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 5341
imp 11718 89
imp 11719 89
imp 2902 11720
imp 11721 89
imp 11722 89
imp 2651 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 2786 2933
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 5669
imp 11737 89
imp 11738 89
imp 2931 11739
imp 11740 89
imp 11741 89
imp 2755 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
= 386 0
imp 2650 11751
imp 2176 11751
imp 4404 2668
all 11754
all 11755
imp 11756 5105
imp 11757 89
imp 11758 89
imp 262 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 2383
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 5341
imp 11773 89
imp 11774 89
imp 11753 11775
imp 11776 89
imp 11777 89
imp 11752 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
spec 11748 183 3123
= 183 0
imp 2182 11785
imp 1509 11785
imp 4759 2201
all 11788
all 11789
imp 11790 4779
imp 11791 89
imp 11792 89
imp 262 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
= 1379 282
imp 11802 89
imp 11801 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 1553 2228
imp 2164 11809
imp 11810 89
imp 11808 11811
imp 11812 89
imp 11813 89
imp 11787 11814
imp 11815 89
imp 11816 89
imp 11786 11817
imp 11818 89
spec 11781 5 3123
mp 2182 3123 3123
intro 11821
dne 11822
intro 11823
mp 11786 3123 11824
mp 1509 3123 3123
intro 11826
dne 11827
intro 11828
mp 11787 3123 11829
imp 2455 1527
all 11831
all 11832
s 10114
+ 11834 1
= 11835 2461
imp 11836 89
all 11837
imp 11838 89
+ 2466 10114
= 17 11840
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 11839 11845
imp 11846 89
imp 11847 89
imp 11833 11848
imp 11849 89
imp 11850 89
imp 262 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
* 3401 5
= 11860 142
imp 11861 89
imp 11859 11862
imp 11863 89
spec 11806 3401 3123
* 127 1249
s 11866
+ 11867 1
= 11868 4765
imp 11869 89
all 11870
imp 11871 89
+ 4770 11866
= 17 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11872 11878
imp 11879 89
imp 11880 89
imp 11790 11881
imp 11882 89
imp 11883 89
imp 262 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 2255 11892
imp 880 2668
all 11894
all 11895
* 127 1511
s 11897
+ 11898 1
= 11899 889
imp 11900 89
all 11901
imp 11902 89
+ 894 11897
= 17 11904
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 11903 11909
imp 11910 89
imp 11911 89
imp 11896 11912
imp 11913 89
imp 11914 89
imp 262 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 4340 11923
all 11924
spec 917 599 3123
spec 11925 17 11926
spec 11893 1 11927
mp 1586 11928 3123
mp 11859 3123 11929
* 845 17
= 11931 1
* 599 64
* 606 6735
= 11934 1
= 11934 2223
refl 11933
law 11937
subst 11936 64 127 3123 11938
subst 11935 6564 142 3123 11939
* 1 937
= 1 11934
* 1 7577
* 5 9782
= 11944 59
refl 11943
law 11946
subst 11945 7577 937 9785 11947
spec 9655 5 9656
* 1554 5
* 8149 17
= 11951 1379
refl 11950
law 11953
subst 11952 1554 3401 9661 11954
= 1 11951
spec 9668 5 9674
subst 11956 11950 11933 11957 11954
subst 11935 11950 11860 11955 11958
subst 11935 11860 11943 11949 11959
subst 11935 11943 11941 11948 11960
subst 11942 11933 11941 11961 11938
subst 11932 11943 11941 11948 11949
subst 11932 11941 11933 11962 11963
subst 11932 11933 142 11940 11964
mp 11861 11930 11965
intro 11966
mp 11864 11865 11967
intro 11968
mp 11808 3123 11969
mp 2164 3123 3123
= 2223 0
subst 4572 127 0 3123 4651
mul0 599
law 11974
subst 11972 0 127 11973 11975
* 606 142
= 1 11977
refl 6564
law 11979
subst 11978 6564 142 3123 11980
subst 8833 6564 0 11976 11981
mp 1509 3123 11982
intro 11983
mp 1387 11971 11984
intro 11985
intro 11986
mp 11810 11970 11987
intro 11988
mp 11813 11830 11989
intro 11990
mp 11816 11825 11991
intro 11992
mp 11819 11820 11993
intro 11994
mp 11783 11784 11995
intro 11996
intro 11997
mp 1280 3123 3123
intro 11999
intro 12000
mp 3206 3123 12001
intro 12002
dne 12003
mp 1280 11998 12004
intro 12005
mp 1586 3123 3123
intro 12007
intro 12008
mp 3206 3123 12009
intro 12010
dne 12011
mp 1586 12006 12012
intro 12013
mp 3207 12014 3123
mp 11750 3123 12015
intro 12016
gen 12017
mp 3209 3123 12018
intro 12019
dne 12020
intro 12021
mp 3212 3123 3123
intro 12023
intro 12024
mp 3214 3123 12025
intro 12026
dne 12027
mp 3212 12022 12028
intro 12029
mp 3210 3123 3123
intro 12031
intro 12032
mp 3214 3123 12033
intro 12034
dne 12035
mp 3210 12030 12036
intro 12037
mp 3215 3123 3123
intro 12039
intro 12040
mp 3217 3123 12041
intro 12042
dne 12043
mp 3215 12038 12044
intro 12045
mp 1417 3123 3123
intro 12047
intro 12048
mp 3217 3123 12049
intro 12050
dne 12051
mp 1417 12046 12052
intro 12053
mp 3218 3123 3123
intro 12055
intro 12056
mp 3220 3123 12057
intro 12058
dne 12059
mp 3218 12054 12060
intro 12061
mp 1571 3123 3123
intro 12063
intro 12064
mp 3220 3123 12065
intro 12066
dne 12067
mp 1571 12062 12068
intro 12069
mp 3221 12070 3123
mp 11731 3123 12071
intro 12072
gen 12073
mp 3223 3123 12074
intro 12075
dne 12076
mp 11712 3123 12077
intro 12078
gen 12079
mp 11405 11709 12080
intro 12081
dne 12082
mp 11549 3123 12083
intro 12084
gen 12085
mp 930 3123 12086
intro 12087
dne 12088
mp 11330 3123 12089
intro 12090
mp 1482 11527 12091
intro 12092
dne 12093
mp 11330 3123 12094
intro 12095
mp 206 3123 3123
intro 12097
dne 12098
intro 12099
intro 12100
mp 11481 11515 12101
intro 12102
mp 11484 9119 12103
intro 12104
mp 11487 11492 12105
intro 12106
mp 11490 11491 12107
intro 12108
mp 11459 11460 12109
intro 12110
mp 11330 3123 12111
intro 12112
mp 207 12096 12113
intro 12114
dne 12115
mp 11330 3123 12116
intro 12117
imp 722 6409
imp 1427 12119
spec 6418 17 6419
spec 12120 51 12121
mp 1480 12122 3123
mp 1466 12123 3123
mp 6400 6401 12124
intro 12125
dne 12126
intro 12127
intro 12128
mp 11481 11515 12129
intro 12130
mp 11484 9119 12131
intro 12132
mp 11487 11492 12133
intro 12134
mp 11490 11491 12135
intro 12136
mp 11459 11460 12137
intro 12138
mp 11330 3123 12139
intro 12140
mp 11438 12118 12141
intro 12142
dne 12143
intro 12144
imp 1923 11552
spec 12146 1 3123
imp 136 201
imp 827 12148
spec 7915 5 7916
spec 12149 17 12150
mp 466 12151 3123
= 752 6
imp 12153 89
all 12154
imp 12155 89
imp 12156 136
spec 355 5 3123
spec 12157 17 12158
mp 673 12159 3123
mp 462 12152 12160
mp 510 12147 12161
intro 12162
gen 12163
mp 11408 12145 12164
intro 12165
gen 12166
intro 12167
gen 12168
mp 11417 11437 12169
mp 11398 11414 12170
gen 12171
mp 1703 11395 12172
intro 12173
* 648 17
+ 12175 1
= 12176 163
imp 12177 89
all 12178
imp 12179 89
= 1687 12175
imp 12181 89
all 12182
imp 12183 89
* 650 127
= 1140 12185
imp 12186 89
all 12187
imp 12188 89
+ 12185 1
= 12190 5
imp 12191 89
all 12192
imp 12193 89
= 1140 5
imp 12195 89
all 12196
imp 12197 89
imp 12194 12198
imp 12189 12199
s 4005
+ 12201 1
= 12202 17
imp 12203 89
all 12204
imp 12205 89
= 12202 5
imp 12207 89
all 12208
imp 12209 89
imp 123 12210
imp 12206 12211
all 12212
s 163
spec 140 12214 3123
spec 12213 8868 12215
spec 12200 70 12216
+ 161 51
+ 12218 1
= 12219 12175
imp 12220 89
all 12221
imp 12222 89
= 1687 12218
imp 12224 89
all 12225
imp 12226 89
+ 1138 51
= 1140 12228
imp 12229 89
all 12230
imp 12231 89
+ 12228 1
= 12233 5
imp 12234 89
all 12235
imp 12236 89
imp 12237 12198
imp 12232 12238
+ 163 51
spec 12213 12240 12215
spec 12239 8868 12241
= 12214 12240
= 1686 1
imp 12244 12198
spec 125 12214 3123
spec 12245 12240 12246
+ 51 2487
= 1 12218
= 12218 1
+ 2487 51
+ 2078 1
+ 1 2078
= 12252 12253
spec 15 2487 3123
spec 12254 51 12255
= 12218 11587
spec 6771 5 6772
refl 12240
law 12259
subst 12257 163 2487 12258 12260
subst 12250 12251 12248 12256 12261
subst 12249 12240 12248 12262 12260
s 2487
+ 2078 51
= 1 12265
= 12265 1
+ 2487 0
s 12268
+ 2078 0
s 12270
= 12271 208
add0 2487
law 12273
refl 12269
law 12275
subst 12272 12268 2487 12274 12276
addS 2487 0
law 12278
subst 12267 12269 12264 12277 12279
refl 12251
law 12281
subst 12266 12251 12264 12280 12282
= 1686 208
refl 12214
law 12285
subst 12284 163 2487 12258 12286
subst 12244 12264 12251 12283 12287
subst 12244 12251 12248 12256 12288
subst 12244 12248 12240 12263 12289
mp 12243 12247 12290
mp 12227 12242 12291
+ 161 17
+ 12293 1
= 12294 12175
imp 12295 89
all 12296
imp 12297 89
= 12219 12293
imp 12299 89
all 12300
imp 12301 89
+ 1138 127
= 12233 12303
imp 12304 89
all 12305
imp 12306 89
+ 12303 1
= 12308 5
imp 12309 89
all 12310
imp 12311 89
imp 12312 12237
imp 12307 12313
+ 4005 51
+ 12315 1
= 12316 17
imp 12317 89
all 12318
imp 12319 89
= 12316 5
imp 12321 89
all 12322
imp 12323 89
imp 123 12324
imp 12320 12325
all 12326
+ 163 5
spec 140 12240 3123
spec 12327 12328 12329
spec 12314 8868 12330
= 162 161
imp 12332 89
all 12333
imp 12334 89
+ 1138 1
= 12336 1138
imp 12337 89
all 12338
imp 12339 89
+ 1138 5
= 12233 12341
imp 12342 89
all 12343
imp 12344 89
imp 332 12345
imp 12340 12346
+ 4005 1
= 12348 4005
imp 12349 89
all 12350
imp 12351 89
+ 4005 17
+ 12353 1
+ 4005 5
= 12354 12355
imp 12356 89
all 12357
imp 12358 89
imp 123 12359
imp 12352 12360
all 12361
+ 4039 1
= 12363 127
imp 12364 89
all 12365
imp 12366 89
+ 4039 17
+ 12368 1
= 12369 150
imp 12370 89
all 12371
imp 12372 89
imp 123 12373
imp 12367 12374
all 12375
all 12376
spec 159 163 3123
spec 12377 163 12378
spec 12362 51 12379
spec 12347 5 12380
spec 107 163 3123
mp 12335 12381 12382
mp 328 12383 3123
mp 12302 12331 12384
= 12328 8868
= 12293 1
imp 12387 12312
spec 125 12328 3123
spec 12388 8868 12389
+ 5 2487
= 1 12175
= 12175 1
+ 51 127
* 12394 5
* 3367 17
= 12396 1
+ 248 163
+ 11564 161
= 12399 1
+ 5 163
+ 17 161
= 12402 25
refl 12401
law 12404
subst 12403 163 2487 12258 12405
+ 1 161
= 12399 12407
spec 56 5 3123
refl 12398
law 12410
subst 12408 248 5 12409 12411
subst 12400 12401 12391 12406 12412
* 3367 1
+ 55 1428
= 12414 12415
spec 3395 127 3396
spec 12416 5 12417
subst 12397 12398 12391 12413 12418
= 12175 1379
= 648 1
spec 9634 51 9635
= 1 3404
= 3404 1
= 3412 208
refl 4676
law 12426
subst 12425 4675 127 8308 12427
addS 127 0
law 12429
subst 12424 4676 386 12428 12430
refl 4670
law 12432
subst 12423 4670 386 12431 12433
subst 12421 4670 12394 12422 12434
refl 8868
law 12436
subst 12420 386 12394 12435 12437
subst 12393 12395 12391 12419 12438
subst 12392 8868 12391 12439 12437
+ 2487 5
spec 12254 5 12255
= 12293 42
refl 12328
law 12444
subst 12443 163 2487 12258 12445
subst 12387 12441 12391 12442 12446
subst 12387 12391 8868 12440 12447
mp 12386 12390 12448
mp 12298 12385 12449
mp 12223 12292 12450
mp 12184 12217 12451
= 2596 142
imp 12453 89
all 12454
imp 12455 89
= 12190 1861
imp 12457 89
all 12458
imp 12459 89
imp 136 12460
imp 12456 12461
= 2621 282
imp 12463 89
all 12464
imp 12465 89
* 876 17
+ 12467 1
= 12468 1829
imp 12469 89
all 12470
imp 12471 89
imp 123 12472
imp 12466 12473
all 12474
= 8928 127
imp 12476 89
all 12477
imp 12478 89
* 1296 17
+ 12480 1
= 12481 163
imp 12482 89
all 12483
imp 12484 89
imp 123 12485
imp 12479 12486
all 12487
all 12488
spec 172 386 3123
spec 12489 17 12490
spec 12475 5 12491
spec 12462 1 12492
mp 1685 12493 3123
mp 123 12494 3123
mp 12180 12452 12495
intro 12496
intro 12497
intro 12498
gen 12499
gen 12500
gen 12501
gen 12502
mp 1698 12174 12503
intro 12504
= 8 51
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 1645 89
spec 1626 1 3123
spec 1625 51 12512
spec 125 1 3123
spec 124 51 12514
spec 1646 1 3123
mp 1645 12516 3123
mp 980 12515 12517
mp 12509 3123 12518
intro 12519
mp 12511 12513 12520
mp 1680 3123 12521
intro 12522
spec 1653 1 3123
spec 1652 51 12524
mp 12509 12525 3123
mp 1680 3123 12526
intro 12527
mp 12510 12523 12528
intro 12529
dne 12530
gen 12531
mp 1681 12505 12532
intro 12533
imp 11370 1349
imp 1609 1571
all 12536
imp 2560 2403
all 12538
all 12539
spec 1501 127 3123
spec 12540 17 12541
spec 12537 5 12542
spec 12535 1 12543
mp 1444 12544 3123
mp 1414 12545 3123
mp 1415 3123 12546
intro 12547
gen 12548
mp 1621 3123 12549
intro 12550
dne 12551
intro 12552
gen 12553
intro 12554
gen 12555
gen 12556
mp 1654 12534 12557
intro 12558
spec 1640 1 3123
spec 1639 51 12560
mp 1645 12561 3123
mp 97 12562 7391
intro 12563
gen 12564
mp 1647 12559 12565
intro 12566
imp 367 1970
imp 136 12568
spec 229 5 3123
spec 12569 1 12570
imp 207 136
imp 931 12572
spec 1630 5 3123
spec 12573 1 12574
mp 927 12575 3123
mp 207 12576 3123
mp 123 12571 12577
spec 1630 1 3123
spec 1629 5 12579
mp 371 12580 3123
mp 2358 12581 3123
mp 219 12578 12582
mp 119 3123 12583
intro 12584
subst 119 0 5 4373 3123
intro 12586
= 48 17
imp 12588 89
all 12589
imp 12590 89
spec 1636 5 3123
subst 503 1 0 3123 3123
mp 12591 12592 12593
mp 1415 12587 12594
subst 5233 1 5 12595 5253
mp 119 3123 12596
intro 12597
mp 207 12585 12598
intro 12599
dne 12600
mp 119 3123 12601
intro 12602
subst 1970 0 1 9122 3123
intro 12604
spec 1636 1 3123
subst 371 5 0 3123 3123
mp 1635 12606 12607
mp 206 12605 12608
mp 119 3123 12609
intro 12610
mp 2358 12603 12611
intro 12612
dne 12613
intro 12614
intro 12615
gen 12616
gen 12617
mp 1641 12567 12618
intro 12619
spec 49 1 3123
= 1 8511
refl 48
law 12623
subst 12622 48 5 3123 12624
subst 1970 48 0 12621 12625
mp 1415 3123 12626
intro 12627
gen 12628
mp 1634 3123 12629
intro 12630
dne 12631
intro 12632
gen 12633
mp 1637 12620 12634
intro 12635
= 8256 17
imp 12637 89
all 12638
imp 12639 89
= 128 163
imp 12641 89
all 12642
imp 12643 89
= 143 161
imp 12645 89
all 12646
imp 12647 89
= 162 5
imp 12649 89
all 12650
imp 12651 89
imp 12652 722
imp 12648 12653
imp 123 10603
imp 10532 12655
all 12656
spec 140 17 3123
spec 12657 70 12658
spec 12654 5 12659
= 143 1861
imp 12661 89
all 12662
imp 12663 89
imp 332 12664
spec 362 17 3123
spec 12665 1 12666
mp 332 12667 9062
mp 12644 12660 12668
imp 9535 12652
spec 125 70 3123
spec 12670 5 12671
mp 924 12672 3123
mp 12640 12669 12673
intro 12674
= 163 341
subst 12676 1 0 3123 7359
subst 9535 8296 0 8311 12677
subst 1970 70 0 12678 9548
mp 1415 3123 12679
intro 12680
mp 207 12675 12681
mp 132 3123 12682
intro 12683
gen 12684
mp 926 3123 12685
intro 12686
dne 12687
intro 12688
intro 12689
gen 12690
gen 12691
mp 1631 12636 12692
intro 12693
imp 1233 1468
= 1058 127
imp 12696 89
imp 3314 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
imp 1887 89
imp 1234 12703
imp 1427 12704
imp 12705 89
imp 12702 12706
imp 12707 89
imp 12708 89
imp 12695 12709
imp 12710 89
imp 12711 89
imp 11439 12712
imp 12713 89
imp 1348 1468
imp 1350 1468
imp 266 1265
all 12717
all 12718
imp 12719 968
imp 12720 89
imp 12721 89
imp 262 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 12730 2576
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 11340
imp 12736 89
imp 12737 89
imp 12716 12738
imp 12739 89
imp 12740 89
imp 12715 12741
imp 12742 89
imp 12743 1233
imp 1403 12744
= 1058 599
imp 12746 89
imp 4325 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
= 2223 127
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 2177 12757
imp 2164 12758
imp 12759 89
imp 12752 12760
imp 12761 89
imp 12762 89
imp 11128 12763
imp 12764 89
imp 12765 89
imp 4573 12766
imp 12767 89
imp 2915 8580
imp 12768 12769
all 12770
all 12771
all 11168
all 12773
imp 3633 1543
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 1553 5650
imp 2795 12780
imp 12781 89
imp 12779 12782
imp 12783 89
imp 12784 89
imp 1510 12785
imp 12786 89
imp 12787 89
imp 3616 12788
imp 12789 89
imp 2786 1588
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 1553 2801
imp 2795 12796
imp 12797 89
imp 12795 12798
imp 12799 89
imp 12800 89
imp 1572 12801
imp 12802 89
imp 12803 89
imp 2755 12804
imp 12805 89
imp 12806 1610
imp 12790 12807
all 12808
all 12809
all 12810
all 12811
spec 1617 127 3123
spec 12812 17 12813
spec 12774 5 12814
spec 12772 1 12815
spec 1613 0 12816
spec 12745 17 12817
mp 1444 12818 3123
mp 11439 3123 9118
mp 12695 3123 9118
imp 3181 306
imp 12822 89
imp 12823 89
imp 262 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
= 11564 17
imp 12833 89
imp 12832 12834
imp 12835 89
spec 12700 51 3123
spec 317 127 3123
mp 12832 3123 12838
spec 56 17 3123
mp 12833 12839 12840
intro 12841
mp 12836 12837 12842
intro 12843
mp 12702 3123 12844
mp 12705 12845 11098
intro 12846
mp 12708 12821 12847
intro 12848
mp 12711 12820 12849
intro 12850
mp 12714 12819 12851
mp 1415 3123 12852
intro 12853
gen 12854
mp 1621 3123 12855
intro 12856
dne 12857
intro 12858
gen 12859
intro 12860
gen 12861
gen 12862
mp 1627 12694 12863
intro 12864
imp 1507 89
= 8 282
imp 12867 89
all 12868
imp 12869 89
imp 12870 10624
imp 10603 12871
spec 229 127 3123
spec 12872 5 12873
imp 1541 2063
all 12875
imp 12876 1329
imp 1329 12876
imp 12878 89
imp 12877 12879
imp 1586 1587
all 12881
imp 2255 2382
all 12883
imp 4325 2922
all 12885
imp 12886 8824
imp 8824 12886
imp 12888 89
imp 12887 12889
imp 12890 89
imp 2265 12891
imp 12884 12892
imp 2177 12893
imp 2164 12894
imp 2682 2932
all 12896
imp 4628 2168
all 12898
= 1503 17
imp 12900 89
all 12901
imp 12902 89
imp 12899 12903
imp 12903 12899
imp 12905 89
imp 12904 12906
imp 12907 89
imp 2697 12908
imp 12897 12909
imp 2939 12910
imp 2691 12911
all 12912
imp 2786 1280
all 12914
imp 3593 584
all 12916
= 2178 17
imp 12918 89
all 12919
imp 12920 89
imp 12917 12921
imp 12921 12917
imp 12923 89
imp 12922 12924
imp 12925 89
imp 2801 12926
imp 12915 12927
imp 1234 12928
imp 2795 12929
all 12930
all 12931
imp 2868 1280
all 12933
imp 11202 584
all 12935
imp 12936 1329
imp 1329 12936
imp 12938 89
imp 12937 12939
imp 12940 89
imp 2883 12941
imp 12934 12942
imp 1234 12943
imp 2877 12944
all 12945
all 12946
all 12947
spec 1342 282 3123
spec 12948 127 12949
spec 12932 142 12950
spec 12913 5 12951
spec 12895 1 12952
= 2178 5
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12958 8597
spec 646 282 3123
spec 12959 51 12960
mp 12866 12961 3123
mp 1552 12953 12962
mp 1553 12963 3123
imp 2399 12884
imp 2950 12897
all 12966
imp 2812 12915
all 12968
all 12969
spec 1449 282 3123
spec 12970 142 12971
spec 12967 5 12972
spec 12965 1 12973
mp 1609 12974 3123
mp 12882 12964 12975
imp 2399 2390
imp 2950 2941
all 12978
imp 2812 2803
all 12980
all 12981
spec 1454 282 3123
spec 12982 142 12983
spec 12979 5 12984
spec 12977 1 12985
mp 1609 12986 3123
mp 1552 12987 12962
mp 1553 12988 3123
mp 1598 12976 12989
mp 12877 3123 3123
intro 12991
intro 12992
mp 12880 12990 12993
intro 12994
dne 12995
imp 11141 12886
imp 2682 2168
all 12998
imp 2950 12999
all 13000
imp 2786 584
all 13002
imp 2812 13003
all 13004
all 13005
spec 1461 282 3123
spec 13006 142 13007
spec 13001 127 13008
spec 12997 17 13009
mp 1570 13010 3123
mp 12876 12996 13011
mp 1329 12874 13012
imp 1586 2063
all 13014
imp 13015 7797
imp 7797 13015
imp 13017 89
imp 13016 13018
imp 1541 1542
all 13020
imp 4325 2382
all 13022
imp 2255 2922
all 13024
imp 13025 8820
imp 8820 13025
imp 13027 89
imp 13026 13028
imp 13029 89
imp 2265 13030
imp 13023 13031
imp 2177 13032
imp 2164 13033
imp 5599 2168
all 13035
imp 13036 1329
imp 1329 13036
imp 13038 89
imp 13037 13039
imp 13040 89
imp 2697 13041
imp 12897 13042
imp 2939 13043
imp 2691 13044
all 13045
imp 5638 584
all 13047
imp 13048 10532
imp 10532 13048
imp 13050 89
imp 13049 13051
imp 13052 89
imp 2801 13053
imp 12915 13054
imp 1234 13055
imp 2795 13056
all 13057
all 13058
spec 12948 5 12949
spec 13059 142 13060
spec 13046 127 13061
spec 13034 17 13062
mp 1552 13063 12962
mp 1553 13064 3123
imp 11141 13023
spec 12967 127 12972
spec 13066 17 13067
mp 1570 13068 3123
mp 13021 13065 13069
imp 11141 2390
spec 12979 127 12984
spec 13071 17 13072
mp 1570 13073 3123
mp 1552 13074 12962
mp 1553 13075 3123
mp 1559 13070 13076
mp 13016 3123 3123
intro 13078
intro 13079
mp 13019 13077 13080
intro 13081
dne 13082
imp 2399 13025
spec 13001 5 13008
spec 13084 1 13085
mp 1609 13086 3123
mp 13015 13083 13087
mp 7797 13013 13088
mp 1610 3123 13089
intro 13090
imp 1586 1471
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 1481 1598
imp 1552 13097
imp 13098 89
imp 13096 13099
imp 13100 89
imp 13101 89
imp 1469 13102
imp 13103 89
imp 13104 89
imp 1571 13105
imp 13106 89
imp 2255 1471
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 4582
imp 13113 89
imp 13114 89
imp 4936 13115
imp 13116 89
imp 13117 89
imp 2240 13118
imp 13119 89
imp 13120 1233
imp 4609 1415
all 13122
spec 1496 282 3123
spec 13123 5 13124
spec 13121 1 13125
imp 206 1233
= 1379 5
imp 13128 89
imp 2255 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 207 2228
imp 2164 13135
imp 13136 89
imp 13134 13137
imp 13138 89
imp 13139 89
imp 13127 13140
imp 13141 89
imp 13142 89
imp 2240 13143
imp 13144 89
subst 13145 142 0 3123 3123
mp 13107 13126 13146
subst 1707 5 0 13147 4372
imp 1468 1350
imp 7673 89
imp 1541 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 1481 1559
imp 1552 13156
imp 13157 89
imp 13155 13158
imp 13159 89
imp 13160 89
imp 13149 13161
imp 13162 89
imp 13163 89
imp 1508 13164
imp 13165 89
imp 4590 1509
spec 13123 127 13124
spec 13167 17 13168
imp 206 1509
= 5260 5
imp 13171 89
imp 4325 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
= 2223 142
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
imp 207 13182
imp 2164 13183
imp 13184 89
imp 13177 13185
imp 13186 89
imp 13187 89
imp 13170 13188
imp 13189 89
imp 13190 89
imp 4573 13191
imp 13192 89
subst 13193 142 0 3123 3123
mp 13166 13169 13194
subst 10624 0 5 13148 13195
mp 1610 3123 13196
intro 13197
mp 1553 13091 13198
intro 13199
dne 13200
mp 1610 3123 13201
intro 13202
imp 2399 2240
imp 2950 2651
all 13205
imp 2812 2755
all 13207
all 13208
spec 1501 282 3123
spec 13209 142 13210
spec 13206 5 13211
spec 13204 1 13212
mp 1609 13213 3123
mp 1507 13214 3123
subst 1707 5 0 13215 4372
imp 11141 4573
spec 13206 127 13211
spec 13217 17 13218
mp 1570 13219 3123
mp 1507 13220 3123
subst 10624 0 5 13216 13221
mp 1610 3123 13222
intro 13223
mp 12866 13203 13224
intro 13225
dne 13226
intro 13227
intro 13228
gen 13229
gen 13230
gen 13231
gen 13232
gen 13233
gen 13234
mp 1618 12865 13235
intro 13236
mp 1414 3123 3123
intro 13238
mp 1435 3123 3123
intro 13240
intro 13241
mp 1437 3123 13242
intro 13243
dne 13244
mp 1435 13239 13245
intro 13246
mp 1423 3123 3123
intro 13248
intro 13249
mp 1437 3123 13250
intro 13251
dne 13252
mp 1423 13247 13253
intro 13254
mp 1438 3123 3123
intro 13256
intro 13257
mp 1440 3123 13258
intro 13259
dne 13260
mp 1438 13255 13261
intro 13262
mp 1440 3123 12049
intro 13264
dne 13265
mp 1417 13263 13266
intro 13267
mp 1441 3123 3123
intro 13269
intro 13270
mp 1443 3123 13271
intro 13272
dne 13273
mp 1441 13268 13274
intro 13275
mp 1416 3123 3123
intro 13277
intro 13278
mp 1443 3123 13279
intro 13280
dne 13281
mp 1416 13276 13282
intro 13283
mp 1444 13284 3123
intro 13285
intro 13286
gen 13287
gen 13288
gen 13289
gen 13290
mp 1502 13237 13291
intro 13292
mp 1468 3123 4361
intro 13294
mp 1484 3123 3123
intro 13296
intro 13297
mp 1486 3123 13298
intro 13299
dne 13300
mp 1484 13295 13301
intro 13302
mp 1476 3123 3123
intro 13304
intro 13305
mp 1486 3123 13306
intro 13307
dne 13308
mp 1476 13303 13309
intro 13310
mp 1487 3123 3123
intro 13312
intro 13313
mp 1489 3123 13314
intro 13315
dne 13316
mp 1487 13311 13317
intro 13318
mp 1469 3123 3123
intro 13320
intro 13321
mp 1489 3123 13322
intro 13323
dne 13324
mp 1469 13319 13325
intro 13326
mp 1490 3123 3123
intro 13328
intro 13329
mp 1492 3123 13330
intro 13331
dne 13332
mp 1490 13327 13333
intro 13334
mp 1467 3123 3123
intro 13336
intro 13337
mp 1492 3123 13338
intro 13339
dne 13340
mp 1467 13335 13341
intro 13342
mp 1493 13343 3123
intro 13344
gen 13345
gen 13346
gen 13347
mp 1497 13293 13348
intro 13349
spec 582 5 3123
imp 1378 1380
imp 1570 13352
imp 4325 2217
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 2231
imp 13359 89
imp 13360 89
imp 11128 13361
imp 13362 89
imp 13363 89
imp 4573 13364
imp 13365 89
imp 1541 1587
imp 13366 13367
all 13368
imp 4725 5601
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 5614
imp 13375 89
imp 13376 89
imp 4073 13377
imp 13378 89
imp 13379 89
imp 4711 13380
imp 13381 89
imp 2417 2382
imp 13382 13383
all 13384
all 13385
imp 2754 1233
imp 1180 2772
all 13388
all 13389
imp 13390 1367
imp 13391 89
imp 13392 89
imp 262 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 1381
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
= 2796 17
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
imp 1387 13411
imp 2795 13412
imp 13413 89
imp 13406 13414
imp 13415 89
imp 13416 89
imp 1351 13417
imp 13418 89
imp 13419 89
imp 13387 13420
imp 13421 89
imp 2682 1280
imp 13422 13423
all 13424
all 13425
all 13426
spec 1409 142 3123
spec 13427 127 13428
spec 13386 17 13429
spec 13369 5 13430
spec 13353 1 13431
mp 1403 13432 3123
mp 1224 13433 3123
mp 1280 13351 13434
intro 13435
intro 13436
gen 13437
intro 13438
gen 13439
gen 13440
gen 13441
gen 13442
mp 1462 13350 13443
intro 13444
mp 1427 3123 3123
mp 1234 13446 3123
intro 13447
mp 1435 13448 13245
intro 13449
mp 1423 13450 13253
intro 13451
mp 1438 13452 13261
intro 13453
mp 1417 13454 13266
intro 13455
mp 1441 13456 13274
intro 13457
mp 1416 13458 13282
intro 13459
mp 1444 13460 3123
intro 13461
intro 13462
intro 13463
gen 13464
gen 13465
gen 13466
gen 13467
mp 1455 13445 13468
intro 13469
intro 13434
gen 13471
intro 13472
gen 13473
gen 13474
gen 13475
gen 13476
mp 1450 13470 13477
intro 13478
= 6735 142
imp 1354 1199
imp 13481 89
imp 13482 89
imp 262 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 1541 119
imp 3457 13492
imp 3460 2738
imp 13494 89
imp 13495 89
imp 262 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 4325 119
imp 13504 13505
all 13506
imp 2682 119
imp 2964 13508
all 13509
all 13510
spec 1098 282 3123
spec 13511 127 13512
spec 13507 1 13513
spec 13493 5 13514
mp 1378 13515 3123
mp 13491 13516 3123
subst 1542 1 5 13517 3123
intro 13518
mp 1380 3123 3123
intro 13520
intro 13521
mp 1382 3123 13522
intro 13523
dne 13524
mp 1380 13519 13525
intro 13526
mp 1378 3123 3123
intro 13528
intro 13529
mp 1382 3123 13530
intro 13531
dne 13532
mp 1378 13527 13533
intro 13534
mp 1383 13535 3123
mp 13480 3123 13536
intro 13537
gen 13538
mp 1385 3123 13539
intro 13540
dne 13541
intro 13542
mp 1394 3123 3123
intro 13544
intro 13545
mp 1396 3123 13546
intro 13547
dne 13548
mp 1394 13543 13549
intro 13550
mp 1386 3123 3123
intro 13552
intro 13553
mp 1396 3123 13554
intro 13555
dne 13556
mp 1386 13551 13557
intro 13558
mp 1397 3123 3123
intro 13560
intro 13561
mp 1399 3123 13562
intro 13563
dne 13564
mp 1397 13559 13565
intro 13566
mp 1351 3123 3123
intro 13568
intro 13569
mp 1399 3123 13570
intro 13571
dne 13572
mp 1351 13567 13573
intro 13574
mp 1400 3123 3123
intro 13576
intro 13577
mp 1402 3123 13578
intro 13579
dne 13580
mp 1400 13575 13581
intro 13582
mp 1349 3123 3123
intro 13584
intro 13585
mp 1402 3123 13586
intro 13587
dne 13588
mp 1349 13583 13589
intro 13590
mp 1403 13591 3123
intro 13592
intro 13593
gen 13594
gen 13595
gen 13596
gen 13597
gen 13598
mp 1410 13479 13599
intro 13600
imp 1279 89
all 13602
spec 3345 5 3346
imp 2721 3675
imp 13605 89
imp 13606 89
imp 262 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 770 2201
all 13618
all 13619
imp 13620 864
imp 13621 89
imp 13622 89
imp 262 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
spec 922 282 3123
spec 13634 142 13635
= 9812 282
imp 13637 89
all 13638
imp 13639 89
= 9812 2083
imp 13641 89
all 13642
imp 13643 89
* 3634 1
= 13645 163
imp 13646 89
all 13647
imp 13648 89
imp 13649 2696
imp 1234 13650
* 161 1
= 13652 1861
imp 13653 89
all 13654
imp 13655 89
imp 13656 927
imp 1387 13657
all 13658
spec 1243 5 3123
spec 13659 599 13660
spec 13651 17 13661
subst 2564 6735 142 3123 7676
subst 8833 6735 0 7674 13663
mp 1509 3123 13664
intro 13665
mp 2358 13662 13666
= 13645 5
imp 13668 89
all 13669
imp 13670 89
subst 13671 142 6735 13663 3123
mp 13644 13667 13672
mp 12756 3123 13673
intro 13674
= 9812 5
imp 13676 89
all 13677
imp 13678 89
= 13645 17
imp 13680 89
all 13681
imp 13682 89
imp 927 13671
imp 13683 13684
* 3687 1
= 13686 17
imp 13687 89
all 13688
imp 13689 89
= 13686 5
imp 13691 89
all 13692
imp 13693 89
imp 927 13694
imp 13690 13695
all 13696
spec 935 937 3123
spec 13697 1 13698
spec 13685 142 13699
imp 4759 1527
all 13701
all 13702
s 3687
+ 13704 1
= 13705 4765
imp 13706 89
all 13707
imp 13708 89
+ 4770 3687
= 17 13710
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 13709 13715
imp 13716 89
imp 13717 89
imp 13703 13718
imp 13719 89
imp 13720 89
imp 262 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
= 649 599
imp 13730 89
all 13731
imp 13732 89
= 2596 606
imp 13734 89
all 13735
imp 13736 89
imp 4404 2201
all 13738
all 13739
s 3799
+ 13741 1
= 13742 4410
imp 13743 89
all 13744
imp 13745 89
+ 4415 3799
= 17 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13746 13752
imp 13753 89
imp 13754 89
imp 13740 13755
imp 13756 89
imp 13757 89
imp 262 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 3511 2201
all 13767
all 13768
imp 13769 3787
imp 13770 89
imp 13771 89
imp 262 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 13671
imp 13766 13781
imp 13737 13782
= 2621 777
imp 13784 89
all 13785
imp 13786 89
imp 4439 2668
all 13788
all 13789
= 649 4445
imp 13791 89
all 13792
imp 13793 89
+ 4450 142
= 17 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13794 13800
imp 13801 89
imp 13802 89
imp 13790 13803
imp 13804 89
imp 13805 89
imp 262 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 3562 2668
all 13815
all 13816
imp 13817 3582
imp 13818 89
imp 13819 89
imp 262 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 927
imp 13814 13829
imp 13787 13830
all 13831
imp 4478 2772
all 13833
all 13834
= 649 4484
imp 13836 89
all 13837
imp 13838 89
+ 4489 142
= 17 13840
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 13839 13845
imp 13846 89
imp 13847 89
imp 13835 13848
imp 13849 89
imp 13850 89
imp 262 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 2786 927
imp 13859 13860
imp 12479 13861
all 13862
all 13863
imp 3713 1199
imp 13865 89
imp 13866 89
imp 262 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 2868 927
imp 13875 13876
imp 147 13877
all 13878
all 13879
all 13880
spec 1231 599 3123
spec 13881 386 13882
spec 13864 282 13883
spec 13832 937 13884
spec 13783 1 13885
= 1503 142
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
spec 12959 127 12960
mp 13891 13892 3123
mp 13733 13886 13893
imp 1180 1527
all 13895
all 13896
imp 13897 1199
imp 13898 89
imp 13899 89
imp 262 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
= 11868 4410
imp 13909 89
all 13910
imp 13911 89
+ 4415 11866
= 17 13913
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 13912 13918
imp 13919 89
imp 13920 89
imp 13740 13921
imp 13922 89
imp 13923 89
imp 262 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 2215 13932
spec 11925 127 11926
spec 13933 5 13934
mp 13908 13935 3123
mp 13729 13894 13936
mp 13615 13937 3123
mp 13679 13700 13938
imp 13780 2063
spec 13940 1 3123
mp 13615 13941 3123
mp 455 13939 13942
mp 13640 13675 13943
intro 13944
imp 2215 1542
spec 13946 5 3123
mp 13908 13947 3123
mp 13480 13945 13948
mp 89 3123 13949
intro 13950
gen 13951
mp 13617 13636 13952
intro 13953
dne 13954
mp 89 3123 13955
intro 13956
gen 13957
mp 13603 13604 13958
intro 13959
dne 13960
intro 13961
dne 13962
intro 13963
mp 1330 3123 13964
imp 13897 1367
imp 13966 89
imp 13967 89
imp 262 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
all 13977
spec 13634 17 13635
imp 927 1432
imp 10458 13980
all 13981
spec 935 5 3123
spec 13982 1 13983
spec 933 142 13984
= 2178 282
imp 13986 89
all 13987
imp 13988 89
= 2596 3517
imp 13990 89
all 13991
imp 13992 89
+ 3522 282
= 17 13994
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 13993 13999
imp 14000 89
imp 14001 89
imp 13769 14002
imp 14003 89
imp 14004 89
imp 262 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 2215 931
imp 14013 14014
imp 13989 14015
= 2646 599
imp 14017 89
all 14018
imp 14019 89
= 649 3568
imp 14021 89
all 14022
imp 14023 89
+ 3573 142
= 17 14025
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 14024 14030
imp 14031 89
imp 14032 89
imp 13817 14033
imp 14034 89
imp 14035 89
imp 262 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
imp 6600 3675
imp 14045 89
imp 14046 89
imp 262 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 927
imp 14044 14056
imp 14020 14057
all 14058
= 2750 127
imp 14060 89
all 14061
imp 14062 89
= 184 2652
imp 14064 89
all 14065
imp 14066 89
imp 14067 2772
all 14068
all 14069
* 4474 5
s 14071
= 649 14072
imp 14073 89
all 14074
imp 14075 89
* 1 14072
+ 14077 142
= 17 14078
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
imp 14076 14083
imp 14084 89
imp 14085 89
imp 14070 14086
imp 14087 89
imp 14088 89
imp 262 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 14097 13860
imp 14063 14098
all 14099
all 14100
spec 13881 282 13882
spec 14101 127 14102
spec 14059 5 14103
spec 14016 1 14104
mp 13890 14105 3123
mp 2749 14106 3123
mp 13976 14107 3123
mp 927 13985 14108
spec 453 17 3123
spec 13946 1 3123
mp 13976 14111 3123
mp 1380 14110 14112
intro 14113
mp 455 14109 14114
mp 9276 3123 14115
intro 14116
gen 14117
mp 13978 13979 14118
intro 14119
dne 14120
intro 14121
gen 14122
intro 14123
mp 1331 13965 14124
intro 14125
intro 14126
intro 14127
intro 14128
intro 14129
gen 14130
gen 14131
gen 14132
gen 14133
gen 14134
mp 1343 13601 14135
intro 14136
spec 343 1 3123
= 142 208
imp 14139 89
all 14140
spec 213 127 3123
mp 1387 14142 3123
= 163 17
* 163 208
= 14145 235
* 161 208
* 127 208
= 14147 14148
= 161 127
imp 14149 14150
* 1138 208
= 14152 236
= 1138 5
imp 14153 14154
all 14155
spec 244 163 3123
spec 14156 17 14157
spec 14151 1 14158
= 13652 341
* 161 282
= 14161 1
* 2280 17
= 14163 1
= 1283 5283
spec 66 142 3123
spec 14165 17 14166
subst 14164 161 2078 14167 3123
= 1 14163
* 3362 17
= 14170 1
* 142 2073
= 14172 1
* 2487 142
spec 6811 142 6812
= 14161 5283
refl 7727
law 14177
subst 14176 163 2487 12258 14178
= 1 14161
* 142 70
= 13652 14181
spec 6798 5 6799
spec 14182 142 14183
subst 14180 7727 7718 14184 14178
subst 14173 7727 14174 14179 14185
subst 14173 14174 6731 14175 14186
* 142 2816
= 14188 1428
spec 14165 5 14166
refl 7741
law 14191
subst 14189 1861 6778 14190 14192
* 3362 1
* 142 1283
= 14194 14195
spec 6798 142 6799
spec 14196 5 14197
subst 14171 7741 7718 14193 14198
subst 14171 7718 6731 14187 14199
= 14163 1379
spec 14165 127 14166
refl 7701
law 14203
subst 14201 1955 6730 14202 14204
subst 14164 7715 6731 14200 14205
subst 14169 7701 6731 14206 14204
subst 14162 14174 6731 14175 14179
subst 14162 6731 7701 14207 14208
subst 14162 7701 2078 14168 14209
subst 14160 142 208 3123 14210
mp 14146 14159 14211
mp 14144 3123 14212
intro 14213
gen 14214
mp 14141 14143 14215
intro 14216
dne 14217
mp 924 14138 14218
intro 14219
mp 345 3123 14220
intro 14221
gen 14222
mp 1238 3123 14223
intro 14224
dne 14225
intro 14226
intro 14227
gen 14228
gen 14229
gen 14230
mp 1244 14137 14231
intro 14232
spec 13634 1 13635
= 2596 1298
imp 14235 89
all 14236
imp 14237 89
+ 1303 282
= 17 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14238 14244
imp 14245 89
imp 14246 89
imp 1530 14247
imp 14248 89
imp 14249 89
imp 262 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
= 6566 1298
imp 14259 89
all 14260
imp 14261 89
+ 1303 6564
= 17 14263
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
imp 14262 14268
imp 14269 89
imp 14270 89
imp 1530 14271
imp 14272 89
imp 14273 89
imp 262 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
s 11977
+ 14283 1
= 14284 2724
imp 14285 89
all 14286
imp 14287 89
+ 2729 11977
= 17 14289
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 14288 14294
imp 14295 89
imp 14296 89
imp 3460 14297
imp 14298 89
imp 14299 89
imp 262 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 4325 10412
imp 14308 14309
imp 4628 119
imp 3542 14311
all 14312
imp 2786 119
imp 4524 14314
all 14315
all 14316
spec 1098 599 3123
spec 14317 142 14318
spec 14313 341 14319
spec 14310 17 14320
imp 598 2201
all 14322
all 14323
s 8868
= 14284 14325
imp 14326 89
all 14327
imp 14328 89
* 1 14325
+ 14330 11977
= 17 14331
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 14329 14336
imp 14337 89
imp 14338 89
imp 14324 14339
imp 14340 89
imp 14341 89
imp 262 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
+ 1511 606
= 184 14351
imp 14352 89
all 14353
imp 14354 89
imp 14355 2201
all 14356
all 14357
s 9615
+ 14359 1
+ 810 282
s 14361
* 14362 5
s 14363
= 14360 14364
imp 14365 89
all 14366
imp 14367 89
* 1 14364
+ 14369 9615
= 17 14370
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
imp 14368 14375
imp 14376 89
imp 14377 89
imp 14358 14378
imp 14379 89
imp 14380 89
imp 262 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 2417 14389
imp 6560 2668
all 14391
all 14392
s 8639
+ 14394 1
= 14395 6570
imp 14396 89
all 14397
imp 14398 89
+ 6575 8639
= 17 14400
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 14399 14405
imp 14406 89
imp 14407 89
imp 14393 14408
imp 14409 89
imp 14410 89
imp 262 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 4340 14419
all 14420
= 2621 2724
imp 14422 89
all 14423
imp 14424 89
+ 2729 599
= 17 14426
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 14425 14431
imp 14432 89
imp 14433 89
imp 2721 14434
imp 14435 89
imp 14436 89
imp 262 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 770 2772
all 14446
all 14447
imp 14448 864
imp 14449 89
imp 14450 89
imp 262 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 6630 2772
all 14460
all 14461
imp 14462 6651
imp 14463 89
imp 14464 89
imp 262 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14459 14473
all 14474
all 14475
imp 13780 14476
imp 1134 2854
all 14478
all 14479
imp 14480 1158
imp 14481 89
imp 14482 89
imp 262 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 6555 14491
all 14492
all 14493
imp 4340 14494
all 14495
spec 1175 599 3123
spec 14496 282 14497
spec 14477 127 14498
mp 14445 14499 3123
spec 14421 5 14500
spec 14390 1 14501
mp 3342 14502 3123
subst 14350 562 142 3123 14503
mp 14282 14321 14504
mp 14258 14505 3123
= 341 341
= 1428 1861
imp 14508 89
spec 14509 1 3123
mp 14507 14510 7630
intro 14511
subst 1287 341 17 14506 14512
mp 1887 3123 14513
intro 14514
gen 14515
mp 3344 14234 14516
intro 14517
dne 14518
mp 345 3123 14519
intro 14520
gen 14521
mp 146 3123 14522
intro 14523
dne 14524
intro 14525
intro 14526
intro 14527
gen 14528
gen 14529
gen 14530
gen 14531
gen 14532
mp 1232 14233 14533
intro 14534
+ 777 876
= 184 14536
imp 14537 89
all 14538
imp 14539 89
imp 14540 1115
all 14541
all 14542
+ 599 648
s 14544
* 14545 5
s 14546
= 1140 14547
imp 14548 89
all 14549
imp 14550 89
* 1 14547
+ 14552 1138
= 17 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 14551 14558
imp 14559 89
imp 14560 89
imp 14543 14561
imp 14562 89
imp 14563 89
imp 262 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 5282 14572
all 14573
imp 1171 14574
all 14575
+ 606 0
= 184 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 1027
all 14582
all 14583
* 3414 5
s 14585
= 6486 14586
imp 14587 89
all 14588
imp 14589 89
* 1 14586
+ 14591 1955
= 17 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14590 14597
imp 14598 89
imp 14599 89
imp 14584 14600
imp 14601 89
imp 14602 89
imp 262 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 11472 14611
all 14612
ind 1171
+ 777 0
= 184 14615
imp 14616 89
all 14617
imp 14618 89
imp 14619 1115
all 14620
all 14621
+ 599 0
s 14623
* 14624 5
s 14625
= 752 14626
imp 14627 89
all 14628
imp 14629 89
* 1 14626
+ 14631 127
= 17 14632
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
imp 14630 14637
imp 14638 89
imp 14639 89
imp 14622 14640
imp 14641 89
imp 14642 89
imp 262 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
= 1 69
spec 3315 1 3316
mp 11472 14653 3123
subst 5233 1 51 14654 5253
spec 53 5 3123
subst 7835 51 1 14655 14656
refl 59
law 14658
subst 14652 59 5 14657 14659
imp 598 1115
all 14661
all 14662
= 2596 14325
imp 14664 89
all 14665
imp 14666 89
+ 14330 282
= 17 14668
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
imp 14667 14673
imp 14674 89
imp 14675 89
imp 14663 14676
imp 14677 89
imp 14678 89
imp 262 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
= 1 4675
refl 4673
law 14689
subst 14688 4673 17 4679 14690
subst 14687 17 4673 14691 3123
subst 14651 5 59 14660 14692
intro 14693
gen 14694
mp 14613 14614 14695
imp 2455 1265
all 14697
all 14698
imp 14699 2475
imp 14700 89
imp 14701 89
imp 262 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
= 5 3401
imp 14711 89
imp 13976 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 14710 14717
imp 880 1527
all 14719
all 14720
imp 14721 996
imp 14722 89
imp 14723 89
imp 262 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
= 5 9645
imp 14733 89
imp 2417 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14732 14739
all 14740
spec 1068 142 3123
spec 14741 5 14742
spec 14718 1 14743
mp 5282 14744 3123
+ 810 1296
= 184 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 1265
all 14751
all 14752
+ 606 650
s 14754
* 14755 5
s 14756
= 12202 14757
imp 14758 89
all 14759
imp 14760 89
* 1 14757
+ 14762 4005
= 17 14763
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 14761 14768
imp 14769 89
imp 14770 89
imp 14753 14771
imp 14772 89
imp 14773 89
imp 262 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
+ 1249 2722
= 184 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 1527
all 14788
all 14789
s 14536
* 14791 5
s 14792
= 752 14793
imp 14794 89
all 14795
imp 14796 89
* 1 14793
+ 14798 127
= 17 14799
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 14797 14804
imp 14805 89
imp 14806 89
imp 14790 14807
imp 14808 89
imp 14809 89
imp 262 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
* 341 282
* 1861 599
= 14820 1
* 127 5283
* 142 937
= 14823 1428
subst 1707 5 5283 3123 4372
refl 14822
law 14826
subst 14824 5283 5 14825 14827
* 1 884
= 1 14823
= 14823 1
* 1058 282
spec 6781 282 6782
= 14820 3401
refl 14819
law 14835
subst 14834 341 1058 6787 14836
= 1 14820
spec 6794 282 6800
subst 14838 14819 14822 14839 14836
subst 14831 14819 14832 14837 14840
subst 14831 14832 14829 14833 14841
subst 14830 14822 14829 14842 14827
subst 14821 14832 14829 14833 14837
subst 14821 14829 14822 14843 14844
subst 14821 14822 163 14828 14845
imp 598 1527
all 14847
all 14848
* 11977 810
s 14850
+ 14851 1
= 14852 14325
imp 14853 89
all 14854
imp 14855 89
+ 14330 14850
= 17 14857
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 14856 14862
imp 14863 89
imp 14864 89
imp 14849 14865
imp 14866 89
imp 14867 89
imp 262 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
s 148
+ 142 183
+ 282 127
s 14879
= 14880 1
+ 51 10297
+ 282 386
= 1 14883
= 14883 1
+ 142 4658
+ 282 12394
= 14887 1
+ 51 148
+ 51 14879
= 14890 319
spec 3405 17 3406
refl 14889
law 14893
subst 14891 148 10297 14892 14894
+ 282 319
+ 51 1344
= 14896 14897
spec 9996 51 9997
spec 14898 17 14899
subst 14888 14889 14882 14895 14900
= 14883 1344
refl 14878
law 14903
subst 14902 183 4658 4689 14904
subst 14885 14886 14882 14901 14905
subst 14884 14878 14882 14906 14904
+ 10297 51
+ 127 282
+ 14909 51
= 14910 1
+ 17 3367
+ 127 319
+ 51 128
= 14913 14914
+ 142 8
+ 5 143
= 14916 14917
all 14918
spec 34 17 3123
spec 14919 51 14920
spec 14915 142 14921
+ 17 3404
+ 127 3408
= 14924 128
refl 14923
law 14926
subst 14925 3404 3367 3407 14927
+ 14909 1
+ 127 1344
= 14929 14930
= 10513 14916
all 14932
spec 23 17 3123
spec 14933 142 14934
spec 14931 51 14935
subst 14911 14923 14912 14928 14936
subst 14911 14912 14882 14922 14937
s 10297
= 1 14910
+ 10297 0
s 14941
+ 14909 0
s 14943
= 14944 208
add0 10297
law 14946
refl 14942
law 14948
subst 14945 14941 10297 14947 14949
addS 10297 0
law 14951
subst 14911 14942 14939 14950 14952
refl 14908
law 14954
subst 14940 14908 14939 14953 14955
= 14880 208
refl 14877
law 14958
subst 14957 148 10297 14892 14959
subst 14881 14939 14908 14956 14960
subst 14881 14908 14882 14938 14961
subst 14881 14882 14878 14907 14962
+ 810 606
= 184 14964
imp 14965 89
all 14966
imp 14967 89
imp 14968 1265
all 14969
all 14970
+ 606 282
s 14972
* 14973 5
s 14974
= 6566 14975
imp 14976 89
all 14977
imp 14978 89
* 1 14975
+ 14980 6564
= 17 14981
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 14979 14986
imp 14987 89
imp 14988 89
imp 14971 14989
imp 14990 89
imp 14991 89
imp 262 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
+ 1249 777
= 184 15001
imp 15002 89
all 15003
imp 15004 89
imp 15005 1527
all 15006
all 15007
s 1130
* 15009 5
s 15010
= 752 15011
imp 15012 89
all 15013
imp 15014 89
* 1 15011
+ 15016 127
= 17 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 15015 15022
imp 15023 89
imp 15024 89
imp 15008 15025
imp 15026 89
imp 15027 89
imp 262 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
s 15001
= 184 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 1527
all 15042
all 15043
s 15009
* 15045 5
s 15046
= 11835 15047
imp 15048 89
all 15049
imp 15050 89
* 1 15047
+ 15052 10114
= 17 15053
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 15051 15058
imp 15059 89
imp 15060 89
imp 15044 15061
imp 15062 89
imp 15063 89
imp 262 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
imp 15036 15072
imp 880 2201
all 15074
all 15075
= 11868 889
imp 15077 89
all 15078
imp 15079 89
+ 894 11866
= 17 15081
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15080 15086
imp 15087 89
imp 15088 89
imp 15076 15089
imp 15090 89
imp 15091 89
imp 262 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 13631 15100
all 15101
spec 917 282 3123
spec 15102 148 15103
spec 15073 341 15104
= 14360 15011
imp 15106 89
all 15107
imp 15108 89
+ 15016 9615
= 17 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15109 15115
imp 15116 89
imp 15117 89
imp 15008 15118
imp 15119 89
imp 15120 89
imp 262 15121
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 13976 15129
spec 15130 1 3123
mp 1279 15131 3123
mp 15000 15105 15132
subst 14876 14877 14878 14963 15133
subst 14818 14819 163 14846 15134
intro 15135
mp 5284 3123 3123
intro 15137
intro 15138
mp 5286 3123 15139
intro 15140
dne 15141
mp 5284 15136 15142
intro 15143
mp 1279 3123 3123
intro 15145
intro 15146
mp 5286 3123 15147
intro 15148
dne 15149
mp 1279 15144 15150
intro 15151
mp 5287 15152 3123
mp 14782 3123 15153
intro 15154
gen 15155
mp 5289 14745 15156
intro 15157
dne 15158
intro 15159
gen 15160
intro 15161
gen 15162
mp 14576 14696 15163
intro 15164
gen 15165
gen 15166
gen 15167
mp 1176 14535 15168
intro 15169
imp 2458 3160
imp 15171 89
imp 15172 89
imp 262 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 2486 119
imp 15181 15182
all 15183
all 15184
imp 1097 15185
all 15186
imp 5236 3194
imp 15188 89
imp 15189 89
imp 262 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 5247 119
imp 15198 15199
all 15200
all 15201
ind 1097
imp 11472 980
spec 982 17 3123
spec 15204 1 15205
mp 5247 15206 3123
subst 5233 1 51 15207 5253
spec 15204 5 15205
mp 15198 15209 3123
subst 1970 51 1 15208 15210
intro 15211
intro 15212
gen 15213
gen 15214
mp 15202 15203 15215
= 17 5260
imp 15217 89
imp 4947 15218
imp 15219 89
imp 15220 89
all 15221
imp 1323 5285
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 5063 15227
imp 5184 996
imp 15229 89
imp 15230 89
imp 262 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 1586 14712
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15239 15244
all 15245
spec 1068 127 3123
spec 15246 17 15247
spec 15228 5 15248
mp 15181 15249 3123
= 17 5283
imp 15251 89
imp 1323 15252
imp 15253 89
imp 15254 89
all 15255
imp 13615 14712
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 5116 15261
spec 14741 127 14742
spec 15262 5 15263
mp 5052 15264 3123
= 127 17
= 9626 1
mp 15251 3123 3123
intro 15268
intro 15269
mp 15253 3123 15270
intro 15271
dne 15272
subst 1744 17 5283 15273 9158
= 9626 3401
imp 1295 3446
imp 15276 89
imp 15277 89
imp 262 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 2721 3473
imp 15287 89
imp 15288 89
imp 262 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 13615 1970
imp 15297 15298
imp 13769 3531
imp 15300 89
imp 15301 89
imp 262 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
imp 13780 119
imp 15310 15311
all 15312
spec 15313 5 3123
spec 15299 1 15314
= 127 283
imp 15316 89
imp 15286 15317
mp 15286 3123 3123
intro 15319
intro 15320
mp 15318 3123 15321
intro 15322
dne 15323
mp 15286 15315 15324
mp 1323 3123 3123
intro 15326
intro 15327
mp 15253 3123 15328
intro 15329
dne 15330
mp 1323 15325 15331
refl 283
law 15333
subst 15275 5 1 15332 15334
subst 15267 5283 17 15274 15335
mp 15316 3123 3123
intro 15337
intro 15338
mp 15318 3123 15339
intro 15340
dne 15341
subst 10624 283 17 15336 15342
mp 15266 3123 15343
intro 15344
gen 15345
mp 15256 15265 15346
intro 15347
dne 15348
mp 37 3123 15349
intro 15350
gen 15351
mp 15222 15250 15352
intro 15353
dne 15354
intro 15355
intro 15356
gen 15357
gen 15358
intro 15359
gen 15360
mp 15187 15216 15361
gen 15362
mp 1099 15170 15363
intro 15364
imp 15222 89
= 127 5283
imp 15367 89
imp 1323 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
* 650 17
s 15374
= 7 15375
imp 15376 89
all 15377
imp 15378 89
* 1 15375
+ 15380 5
= 127 15381
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
imp 15379 15386
imp 15387 89
imp 15388 89
all 15389
= 282 274
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 272 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
all 15400
spec 423 5 3123
spec 15401 1 15402
spec 421 127 15403
= 142 3401
imp 15405 89
imp 13615 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
spec 15409 1 3123
= 142 255
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 253 15417
imp 15418 89
= 599 274
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
imp 272 15424
imp 15425 89
= 599 1107
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 1106 15431
imp 15432 89
imp 15426 15433
imp 1180 15434
all 15435
all 15436
= 184 1185
imp 15438 89
all 15439
imp 15440 89
+ 1190 17
= 142 15442
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 15441 15447
imp 15448 89
imp 15449 89
imp 15437 15450
imp 15451 89
imp 15452 89
imp 15419 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
spec 1321 17 3123
= 247 11565
imp 15460 89
all 15461
imp 15462 89
* 1 11565
+ 15464 51
= 127 15465
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 15463 15470
imp 15471 89
* 286 142
s 15473
= 1014 15474
imp 15475 89
all 15476
imp 15477 89
* 1 15474
+ 15479 1012
= 282 15480
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
imp 15478 15485
imp 15486 89
imp 834 15487
imp 1011 15488
all 15489
all 15490
imp 15491 15389
imp 15492 89
imp 15493 89
imp 15472 15494
imp 15495 89
spec 15456 5 3123
mp 15472 3123 3123
= 752 2722
imp 15499 89
all 15500
imp 15501 89
= 7 471
imp 15503 89
all 15504
imp 15505 89
* 1 471
+ 15507 5
= 599 15508
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
imp 15506 15513
imp 15514 89
s 386
* 15516 282
s 15517
= 1102 15518
imp 15519 89
all 15520
imp 15521 89
* 1 15518
+ 15523 1100
= 599 15524
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 15522 15529
imp 15530 89
imp 15515 15531
imp 15502 15532
* 286 599
s 15534
= 1252 15535
imp 15536 89
all 15537
imp 15538 89
* 1 15535
+ 15540 1250
= 606 15541
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
imp 15539 15546
imp 15547 89
imp 615 15548
imp 4404 15549
all 15550
spec 15551 5 3123
spec 15533 1 15552
= 2178 1296
imp 15554 89
all 15555
imp 15556 89
= 2646 5
imp 15558 89
all 15559
imp 15560 89
imp 15561 7912
imp 8613 15562
= 649 17
imp 15564 89
all 15565
imp 15566 89
imp 123 8776
imp 15567 15568
all 15569
spec 140 6 3123
spec 15570 599 15571
spec 15563 876 15572
mp 1011 15573 3123
spec 117 599 3123
mp 15557 15574 15575
mp 2455 15553 15576
mp 834 15577 3123
intro 15578
intro 15579
gen 15580
gen 15581
mp 15491 3123 15582
mp 15388 15583 3123
intro 15584
mp 15493 15498 15585
intro 15586
mp 15496 15497 15587
intro 15588
mp 15458 15459 15589
intro 15590
mp 1323 3123 15591
* 2459 17
s 15593
= 939 15594
imp 15595 89
all 15596
imp 15597 89
* 1 15594
+ 15599 937
= 127 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 15598 15605
imp 15606 89
= 649 15594
imp 15608 89
all 15609
imp 15610 89
+ 15599 142
= 127 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15611 15617
imp 15618 89
* 4763 127
s 15620
= 2596 15621
imp 15622 89
all 15623
imp 15624 89
* 1 15621
+ 15626 282
= 142 15627
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 15625 15632
imp 15633 89
= 7 15621
imp 15635 89
all 15636
imp 15637 89
+ 15626 5
= 142 15639
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
imp 15638 15644
imp 15645 89
imp 15646 10624
imp 15634 15647
* 4408 142
s 15649
= 184 15650
imp 15651 89
all 15652
imp 15653 89
* 1 15650
+ 15655 17
= 282 15656
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 15654 15661
imp 15662 89
= 7 15650
imp 15664 89
all 15665
imp 15666 89
+ 15655 5
= 282 15668
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
imp 15667 15673
imp 15674 89
imp 15675 119
imp 15663 15676
all 15677
= 184 471
imp 15679 89
all 15680
imp 15681 89
+ 15507 17
= 599 15683
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 15682 15688
imp 15689 89
imp 15515 119
imp 15690 15691
all 15692
all 15693
= 606 549
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 547 15699
imp 15700 89
= 606 704
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 703 15706
imp 15707 89
imp 15708 119
imp 15701 15709
all 15710
all 15711
all 15712
spec 717 17 3123
spec 15713 5 15714
spec 15694 648 15715
spec 15678 127 15716
spec 15648 5283 15717
mp 15619 15718 3123
= 2596 650
imp 15720 89
all 15721
imp 15722 89
= 2621 876
imp 15724 89
all 15725
imp 15726 89
* 876 127
s 15728
= 7 15729
imp 15730 89
all 15731
imp 15732 89
* 1 15729
+ 15734 5
= 142 15735
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
imp 15733 15740
imp 15741 89
= 847 15621
imp 15743 89
all 15744
imp 15745 89
+ 15626 845
= 142 15747
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
imp 15746 15752
imp 15753 89
imp 15742 15754
imp 15727 15755
imp 2455 15488
all 15757
spec 15758 142 3123
spec 15756 1 15759
spec 107 648 3123
mp 15723 15760 15761
mp 15388 15762 3123
mp 15607 15719 15763
mp 15367 15592 15764
intro 15765
mp 15370 15412 15766
intro 15767
mp 15411 3123 15768
intro 15769
gen 15770
mp 15390 15404 15771
intro 15772
dne 15773
intro 15774
mp 995 3123 3123
intro 15776
intro 15777
mp 997 3123 15778
intro 15779
dne 15780
mp 995 15775 15781
intro 15782
mp 883 3123 3123
intro 15784
intro 15785
mp 997 3123 15786
intro 15787
dne 15788
mp 883 15783 15789
intro 15790
mp 998 3123 3123
intro 15792
intro 15793
mp 1000 3123 15794
intro 15795
dne 15796
mp 998 15791 15797
intro 15798
mp 262 3123 3123
intro 15800
intro 15801
mp 1000 3123 15802
intro 15803
dne 15804
mp 262 15799 15805
intro 15806
mp 1001 15807 3123
mp 15373 3123 15808
intro 15809
gen 15810
mp 1003 3123 15811
intro 15812
dne 15813
mp 15366 3123 15814
intro 15815
gen 15816
mp 1006 3123 15817
intro 15818
dne 15819
intro 15820
gen 15821
gen 15822
gen 15823
mp 1069 15365 15824
intro 15825
= 5 51
= 17 51
= 649 11565
imp 15829 89
all 15830
imp 15831 89
+ 15464 142
= 127 15833
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 15832 15838
imp 15839 89
= 7 11565
imp 15841 89
all 15842
imp 15843 89
+ 15464 5
= 127 15845
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
imp 15844 15850
imp 15851 89
imp 15852 3358
imp 15840 15853
= 184 11638
imp 15855 89
all 15856
imp 15857 89
* 1 11638
+ 15859 17
= 142 15860
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
imp 15858 15865
imp 15866 89
= 7 11638
imp 15868 89
all 15869
imp 15870 89
+ 15859 5
= 142 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15871 15877
imp 15878 89
imp 15879 119
imp 15867 15880
all 15881
= 599 549
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 547 15887
imp 15888 89
= 599 704
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 703 15894
imp 15895 89
imp 15896 119
imp 15889 15897
all 15898
all 15899
all 15900
spec 717 5 3123
spec 15901 1 15902
spec 715 0 15903
spec 15882 17 15904
spec 15854 51 15905
mp 967 15906 3123
mp 262 15907 3123
intro 15908
mp 967 3123 3123
intro 15910
intro 15911
mp 969 3123 15912
intro 15913
dne 15914
mp 967 15909 15915
intro 15916
mp 955 3123 3123
intro 15918
intro 15919
mp 969 3123 15920
intro 15921
dne 15922
mp 955 15917 15923
intro 15924
mp 970 3123 3123
intro 15926
intro 15927
mp 972 3123 15928
intro 15929
dne 15930
mp 970 15925 15931
intro 15932
mp 972 3123 15802
intro 15934
dne 15935
mp 262 15933 15936
intro 15937
mp 973 15938 3123
mp 15828 3123 15939
intro 15940
gen 15941
mp 975 3123 15942
intro 15943
dne 15944
mp 15827 3123 15945
intro 15946
gen 15947
mp 978 3123 15948
intro 15949
dne 15950
intro 15951
gen 15952
gen 15953
mp 983 15826 15954
intro 15955
= 6793 17
spec 10490 59 3123
* 282 69
= 15959 1
* 2816 5
= 15961 1
= 15961 64
refl 6792
law 15964
subst 15963 1861 127 3123 15965
subst 15962 341 17 3123 15966
= 1 15961
* 282 70
= 7569 15969
* 7577 1
* 599 59
= 15971 15972
all 15973
spec 86 142 3123
spec 15974 5 15975
spec 15970 1 15976
subst 15968 6792 6793 15977 15965
subst 15960 6792 17 15967 15978
mp 15957 15958 15979
intro 15980
mp 10492 3123 15981
intro 15982
gen 15983
mp 344 3123 15984
intro 15985
dne 15986
mp 10458 3123 15987
intro 15988
gen 15989
mp 344 3123 15990
intro 15991
dne 15992
intro 15993
intro 15994
gen 15995
gen 15996
gen 15997
mp 936 15956 15998
intro 15999
imp 1007 89
all 16001
imp 16002 89
imp 921 16003
all 16004
imp 979 89
all 16006
imp 16007 89
ind 921
spec 16006 51 3123
spec 317 1 3123
mp 317 16010 16011
intro 16012
mp 16008 16009 16013
imp 2486 89
all 16015
imp 16016 89
spec 16015 1379 3123
s 7418
+ 16019 1
= 16020 2461
imp 16021 89
all 16022
imp 16023 89
+ 2466 7418
= 17 16025
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 16024 16030
imp 16031 89
imp 16032 89
imp 2458 16033
imp 16034 89
imp 16035 89
imp 262 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 1057 16044
= 5142 889
imp 16046 89
all 16047
imp 16048 89
+ 894 5140
= 17 16050
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
imp 16049 16055
imp 16056 89
imp 16057 89
imp 5271 16058
imp 16059 89
imp 16060 89
imp 262 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
imp 1129 16069
all 16070
spec 917 17 3123
spec 16071 5 16072
spec 16045 1 16073
mp 875 16074 3123
mp 914 16018 16075
intro 16076
mp 16017 3123 16077
intro 16078
gen 16079
mp 920 3123 16080
intro 16081
dne 16082
intro 16083
gen 16084
mp 16005 16014 16085
gen 16086
mp 923 16000 16087
intro 16088
s 7528
+ 16090 1
= 16091 4765
imp 16092 89
all 16093
imp 16094 89
+ 4770 7528
= 17 16096
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 16095 16101
imp 16102 89
imp 16103 89
imp 5028 16104
imp 16105 89
imp 16106 89
imp 262 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
= 7 468
imp 16116 89
all 16117
imp 16118 89
* 1 468
+ 16120 5
= 599 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 16119 16126
imp 16127 89
imp 16128 281
imp 4759 16129
all 16130
all 16131
imp 16132 89
imp 16103 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
all 16139
imp 615 281
imp 4404 16141
all 16142
all 16143
imp 16144 89
imp 5104 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
= 810 779
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 776 16158
imp 16159 89
imp 16160 281
imp 770 16161
all 16162
all 16163
imp 16164 89
imp 766 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
all 16173
all 16174
spec 802 5 3123
spec 16175 1 16176
spec 800 386 16177
spec 16153 2078 16178
* 599 777
s 16180
+ 16181 1
= 16182 4410
imp 16183 89
all 16184
imp 16185 89
+ 4415 16180
= 17 16187
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 16186 16192
imp 16193 89
imp 16194 89
imp 5068 16195
imp 16196 89
imp 16197 89
imp 262 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 4439 1527
all 16207
all 16208
* 606 810
s 16210
+ 16211 1
= 16212 4445
imp 16213 89
all 16214
imp 16215 89
+ 4450 16210
= 17 16217
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 16216 16222
imp 16223 89
imp 16224 89
imp 16209 16225
imp 16226 89
imp 16227 89
imp 262 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
= 127 255
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
imp 253 16241
imp 16242 89
= 282 1257
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
imp 1256 16248
imp 16249 89
imp 15397 16250
imp 4404 16251
all 16252
all 16253
= 127 16187
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 16186 16259
imp 16260 89
imp 16261 89
imp 16254 16262
imp 16263 89
imp 16264 89
imp 16243 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
spec 16234 5 3123
spec 16268 1 3123
= 247 11638
imp 16273 89
all 16274
imp 16275 89
+ 15859 51
= 142 16277
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 16276 16282
imp 16283 89
= 319 876
imp 16285 89
all 16286
imp 16287 89
= 319 1296
imp 16289 89
all 16290
imp 16291 89
* 51 142
s 16293
= 7 16294
imp 16295 89
all 16296
imp 16297 89
* 1 16294
+ 16299 5
= 282 16300
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
imp 16298 16305
imp 16306 89
imp 16307 15852
imp 16292 16308
spec 16131 0 3123
spec 16309 51 16310
spec 323 282 3123
mp 16288 16311 16312
mp 16284 16313 3123
mp 262 3123 16314
= 5 606
imp 16316 89
* 286 282
s 16318
= 1102 16319
imp 16320 89
all 16321
imp 16322 89
* 1 16319
+ 16324 1100
= 599 16325
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 16323 16330
imp 16331 89
+ 286 1
= 16333 2722
imp 16334 89
all 16335
imp 16336 89
+ 15516 1
= 16338 3515
imp 16339 89
all 16340
imp 16341 89
* 15516 599
s 16343
= 7 16344
imp 16345 89
all 16346
imp 16347 89
* 1 16344
+ 16349 5
= 606 16350
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
imp 16348 16355
imp 16356 89
* 15516 142
s 16358
= 7 16359
imp 16360 89
all 16361
imp 16362 89
* 1 16359
+ 16364 5
= 282 16365
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 16363 16370
imp 16371 89
imp 16357 16372
imp 16342 16373
imp 786 16128
imp 4439 16375
all 16376
spec 16377 6 3123
spec 16374 10013 16378
= 16338 6
imp 16380 89
all 16381
imp 16382 89
imp 7912 16383
spec 190 6 3123
spec 16384 606 16385
mp 1180 16386 3123
mp 16337 16379 16387
* 386 599
s 16389
= 7 16390
imp 16391 89
all 16392
imp 16393 89
* 1 16390
+ 16395 5
= 606 16396
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
imp 16394 16401
imp 16402 89
= 1252 16344
imp 16404 89
all 16405
imp 16406 89
+ 16349 1250
= 606 16408
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 16407 16413
imp 16414 89
imp 16403 16415
imp 8638 16416
* 286 606
s 16418
= 1514 16419
imp 16420 89
all 16421
imp 16422 89
* 1 16419
+ 16424 1512
= 777 16425
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
imp 16423 16430
imp 16431 89
imp 786 16432
imp 2718 16433
all 16434
spec 16435 5 3123
spec 16417 1 16436
mp 1180 16437 3123
all 16377
imp 4478 820
all 16440
all 16441
= 752 3515
imp 16443 89
all 16444
imp 16445 89
imp 711 16403
imp 16446 16447
imp 16442 16448
s 2185
= 184 16450
imp 16451 89
all 16452
imp 16453 89
* 183 810
s 16455
= 7 16456
imp 16457 89
all 16458
imp 16459 89
* 1 16456
+ 16461 5
= 1249 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 16460 16467
imp 16468 89
imp 16469 786
imp 16454 16470
all 16471
all 16472
imp 16128 786
imp 4439 16474
imp 16473 16475
all 16476
* 183 1249
s 16478
= 7 16479
imp 16480 89
all 16481
imp 16482 89
* 1 16479
+ 16484 5
= 1511 16485
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
imp 16483 16490
imp 16491 89
imp 16492 819
imp 598 16493
all 16494
all 16495
imp 615 819
imp 827 16497
imp 16496 16498
all 16499
all 16500
* 183 1511
s 16502
= 7 16503
imp 16504 89
all 16505
imp 16506 89
* 1 16503
+ 16508 5
= 2185 16509
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16507 16514
imp 16515 89
= 1249 608
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 605 16521
imp 16522 89
imp 16516 16523
imp 598 16524
all 16525
all 16526
= 777 730
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
imp 728 16532
imp 16533 89
imp 16534 16469
imp 827 16535
imp 16527 16536
all 16537
all 16538
all 16539
* 183 2185
s 16541
= 7 16542
imp 16543 89
all 16544
imp 16545 89
* 1 16542
+ 16547 5
= 2652 16548
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 16546 16553
imp 16554 89
imp 16555 615
imp 598 16556
all 16557
all 16558
imp 834 16492
imp 827 16560
imp 16559 16561
all 16562
all 16563
all 16564
all 16565
= 2756 812
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 809 16571
imp 16572 89
imp 16573 615
imp 598 16574
all 16575
all 16576
= 2185 608
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 605 16582
imp 16583 89
imp 834 16584
imp 827 16585
imp 16577 16586
all 16587
all 16588
all 16589
all 16590
all 16591
spec 843 282 3123
spec 16592 142 16593
spec 16566 127 16594
spec 16540 17 16595
spec 16501 1296 16596
spec 16477 5 16597
spec 16449 1 16598
mp 16439 16599 3123
mp 4759 16600 3123
mp 281 16601 3123
mp 16128 16438 16602
mp 16332 16388 16603
intro 16604
= 25 777
imp 16606 89
all 16607
imp 16608 89
imp 1971 7912
imp 136 16610
spec 225 5 3123
spec 16611 606 16612
spec 12157 606 12158
mp 4759 16614 3123
mp 16609 16613 16615
mp 16317 16616 3123
mp 1180 16605 16617
mp 1114 3123 16618
intro 16619
* 17 1249
s 16621
+ 16622 1
s 6
* 16624 142
s 16625
= 16623 16626
imp 16627 89
all 16628
imp 16629 89
* 1 16626
+ 16631 16621
= 282 16632
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
imp 16630 16637
imp 16638 89
subst 1707 5 606 3123 4372
* 4482 142
s 16641
= 1252 16642
imp 16643 89
all 16644
imp 16645 89
* 1 16642
+ 16647 1250
= 282 16648
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
imp 16646 16653
imp 16654 89
* 2722 127
s 16656
= 7 16657
imp 16658 89
all 16659
imp 16660 89
* 1 16657
+ 16662 5
= 142 16663
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
imp 16661 16668
imp 16669 89
= 8928 16657
imp 16671 89
all 16672
imp 16673 89
+ 16662 606
= 142 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16674 16680
imp 16681 89
+ 2722 1
* 3515 142
s 16684
= 16683 16685
imp 16686 89
all 16687
imp 16688 89
* 1 16685
+ 16690 777
= 282 16691
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
imp 16689 16696
imp 16697 89
= 7 16685
imp 16699 89
all 16700
imp 16701 89
+ 16690 5
= 282 16703
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 16702 16708
imp 16709 89
imp 16710 8960
imp 16698 16711
* 3566 282
s 16713
= 184 16714
imp 16715 89
all 16716
imp 16717 89
* 1 16714
+ 16719 17
= 599 16720
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
imp 16718 16725
imp 16726 89
= 7 16714
imp 16728 89
all 16729
imp 16730 89
+ 16719 5
= 599 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16731 16737
imp 16738 89
imp 16739 119
imp 16727 16740
all 16741
= 184 16390
imp 16743 89
all 16744
imp 16745 89
+ 16395 17
= 606 16747
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
imp 16746 16752
imp 16753 89
imp 16403 119
imp 16754 16755
all 16756
all 16757
= 777 549
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 547 16763
imp 16764 89
= 777 704
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
imp 703 16770
imp 16771 89
imp 16772 119
imp 16765 16773
all 16774
all 16775
all 16776
spec 717 127 3123
spec 16777 17 16778
spec 16758 606 16779
spec 16742 599 16780
spec 16712 1 16781
* 2722 282
s 16783
= 8928 16784
imp 16785 89
all 16786
imp 16787 89
* 1 16784
+ 16789 606
= 599 16790
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
imp 16788 16795
imp 16796 89
= 16683 2722
imp 16798 89
all 16799
imp 16800 89
+ 3515 1
= 16802 3515
imp 16803 89
all 16804
imp 16805 89
* 3515 599
s 16807
= 7 16808
imp 16809 89
all 16810
imp 16811 89
* 1 16808
+ 16813 5
= 606 16814
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 16812 16819
imp 16820 89
imp 16821 16710
imp 16806 16822
spec 16377 606 3123
spec 16823 599 16824
spec 107 1296 3123
mp 16801 16825 16826
mp 16797 16827 3123
mp 16682 16782 16828
= 184 512
imp 16830 89
all 16831
imp 16832 89
* 1 512
+ 16834 17
= 282 16835
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 16833 16840
imp 16841 89
subst 16842 5 606 3123 3123
mp 16670 16829 16843
subst 16655 599 1 16844 3123
subst 16639 606 5 16640 16845
mp 1114 3123 16846
intro 16847
mp 16317 16620 16848
intro 16849
dne 16850
intro 16851
intro 16852
gen 16853
gen 16854
mp 5028 3123 16855
mp 16103 16856 3123
intro 16857
mp 16106 16315 16858
intro 16859
mp 16109 16272 16860
intro 16861
mp 16270 16271 16862
intro 16863
intro 16864
mp 16132 3123 3123
intro 16866
intro 16867
mp 16134 3123 16868
intro 16869
dne 16870
mp 16132 16865 16871
intro 16872
mp 16103 3123 3123
intro 16874
intro 16875
mp 16134 3123 16876
intro 16877
dne 16878
mp 16103 16873 16879
intro 16880
mp 16135 16881 3123
mp 16236 3123 16882
intro 16883
gen 16884
mp 16137 3123 16885
intro 16886
dne 16887
mp 16206 3123 16888
intro 16889
gen 16890
mp 16140 16179 16891
intro 16892
dne 16893
intro 16894
mp 766 3123 3123
intro 16896
intro 16897
mp 865 3123 16898
intro 16899
dne 16900
mp 766 16895 16901
intro 16902
mp 863 3123 3123
intro 16904
intro 16905
mp 865 3123 16906
intro 16907
dne 16908
mp 863 16903 16909
intro 16910
mp 866 3123 3123
intro 16912
intro 16913
mp 868 3123 16914
intro 16915
dne 16916
mp 866 16911 16917
intro 16918
mp 868 3123 15802
intro 16920
dne 16921
mp 262 16919 16922
intro 16923
mp 869 16924 3123
mp 16115 3123 16925
intro 16926
gen 16927
mp 871 3123 16928
intro 16929
dne 16930
mp 5025 3123 16931
intro 16932
gen 16933
mp 874 3123 16934
intro 16935
dne 16936
intro 16937
gen 16938
gen 16939
gen 16940
mp 918 16089 16941
intro 16942
* 386 606
s 16944
= 7 16945
imp 16946 89
all 16947
imp 16948 89
* 1 16945
+ 16950 5
= 777 16951
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
imp 16949 16956
imp 16957 89
imp 16958 89
all 16959
imp 819 89
all 16961
imp 16962 89
= 1249 274
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
imp 272 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
all 16973
spec 423 599 3123
spec 16974 282 16975
spec 16963 5 16976
= 184 16945
imp 16978 89
all 16979
imp 16980 89
+ 16950 17
= 777 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 16981 16987
imp 16988 89
* 648 777
s 16990
= 7 16991
imp 16992 89
all 16993
imp 16994 89
* 1 16991
+ 16996 5
= 810 16997
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
imp 16995 17002
imp 17003 89
* 648 599
s 17005
= 184 17006
imp 17007 89
all 17008
imp 17009 89
* 1 17006
+ 17011 17
= 606 17012
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 17010 17017
imp 17018 89
= 7 17006
imp 17020 89
all 17021
imp 17022 89
+ 17011 5
= 606 17024
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 17023 17029
imp 17030 89
imp 17031 119
imp 17019 17032
* 650 606
s 17034
= 184 17035
imp 17036 89
all 17037
imp 17038 89
* 1 17035
+ 17040 17
= 777 17041
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
imp 17039 17046
imp 17047 89
= 7 17035
imp 17049 89
all 17050
imp 17051 89
+ 17040 5
= 777 17053
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
imp 17052 17058
imp 17059 89
imp 17060 119
imp 17048 17061
all 17062
* 386 777
s 17064
= 184 17065
imp 17066 89
all 17067
imp 17068 89
* 1 17065
+ 17070 17
= 810 17071
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
imp 17069 17076
imp 17077 89
= 7 17065
imp 17079 89
all 17080
imp 17081 89
+ 17070 5
= 810 17083
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
imp 17082 17088
imp 17089 89
imp 17090 119
imp 17078 17091
all 17092
all 17093
= 1249 549
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
imp 547 17099
imp 17100 89
= 1249 704
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
imp 703 17106
imp 17107 89
imp 17108 119
imp 17101 17109
all 17110
all 17111
all 17112
spec 717 282 3123
spec 17113 142 17114
spec 17094 17 17115
spec 17063 1 17116
spec 17033 5 17117
= 752 142
imp 17119 89
all 17120
imp 17121 89
= 649 282
imp 17123 89
all 17124
imp 17125 89
imp 17004 17031
imp 17126 17127
imp 770 16470
all 17129
spec 17130 17 3123
spec 17128 1 17131
mp 17122 17132 3123
mp 16958 17133 3123
mp 15515 17118 17134
mp 15690 17135 3123
subst 17004 1 5 17136 3123
mp 16989 3123 17137
intro 17138
gen 17139
mp 16960 16977 17140
intro 17141
dne 17142
intro 17143
intro 17144
intro 17145
gen 17146
gen 17147
gen 17148
gen 17149
gen 17150
gen 17151
gen 17152
mp 844 16943 17153
intro 17154
imp 451 371
imp 332 17156
all 17157
+ 282 17
+ 17159 1
= 17160 5
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
imp 17158 17165
imp 17166 89
imp 17167 89
imp 332 17168
imp 17169 89
imp 17170 89
all 17171
+ 599 127
+ 17173 1
= 17174 5
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 374 17179
imp 17180 89
imp 17181 89
imp 332 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
spec 384 128 3123
spec 17187 5 17188
imp 819 281
imp 1011 17190
all 17191
all 17192
imp 17193 89
imp 1081 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
imp 786 737
imp 770 17203
all 17204
all 17205
imp 17206 89
all 17207
imp 12870 371
imp 332 17209
all 17210
imp 819 737
imp 1011 17212
all 17213
all 17214
imp 17215 89
all 17216
imp 17217 89
imp 8828 17218
imp 17211 17219
imp 332 17220
imp 16469 737
imp 598 17222
all 17223
all 17224
imp 17225 89
all 17226
imp 17227 89
imp 12957 17228
imp 374 17229
imp 332 17230
all 17231
= 1511 608
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
imp 605 17237
imp 17238 89
imp 17239 737
imp 598 17240
all 17241
all 17242
imp 17243 89
all 17244
imp 17245 89
imp 15561 17246
imp 374 17247
imp 332 17248
all 17249
all 17250
spec 750 142 3123
spec 17251 127 17252
spec 17232 17 17253
spec 17221 1 17254
mp 332 17255 3123
mp 17158 17256 3123
= 1344 17159
imp 17258 89
all 17259
imp 17260 89
= 1503 17173
imp 17262 89
all 17263
imp 17264 89
imp 17178 8828
imp 17265 17266
imp 123 12957
imp 12921 17268
all 17269
spec 140 142 3123
spec 17270 10378 17271
spec 17267 1 17272
= 10378 10378
spec 17259 5 3123
refl 10378
law 17276
mp 17274 17275 17277
intro 17278
mp 17261 17273 17279
mp 17164 17280 3123
mp 10603 17257 17281
imp 16469 281
imp 1180 17283
all 17284
all 17285
imp 17286 89
imp 2608 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
s 12185
= 649 17296
imp 17297 89
all 17298
imp 17299 89
* 1 17296
+ 17301 142
= 5 17302
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
imp 17300 17307
imp 17308 89
= 142 16121
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
imp 16119 17314
imp 17315 89
= 127 16121
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
imp 16119 17321
imp 17322 89
imp 17316 17323
imp 1011 17324
all 17325
all 17326
imp 17327 89
imp 17309 17328
imp 17329 89
imp 17330 89
all 17331
imp 12870 503
imp 332 17333
all 17334
imp 8832 584
imp 332 17336
all 17337
* 876 142
s 17339
= 184 17340
imp 17341 89
all 17342
imp 17343 89
* 1 17340
+ 17345 17
= 5 17346
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 17344 17351
imp 17352 89
= 282 608
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
imp 605 17358
imp 17359 89
imp 17360 622
imp 1180 17361
all 17362
all 17363
imp 17364 89
imp 17353 17365
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
imp 367 17370
imp 17338 17371
imp 580 17372
imp 367 455
imp 332 17374
all 17375
= 5 15683
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 15682 17381
imp 17382 89
= 599 779
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
imp 776 17388
imp 17389 89
= 127 779
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 776 17395
imp 17396 89
imp 17390 17397
imp 598 17398
all 17399
all 17400
imp 17401 89
imp 17383 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 451 17407
imp 17376 17408
imp 447 17409
all 17410
spec 638 1 3123
spec 637 5 17412
spec 17411 127 17413
spec 17373 17 17414
mp 328 17415 3123
mp 17335 17416 3123
= 17174 17
imp 17418 89
all 17419
imp 17420 89
= 128 17173
imp 17422 89
all 17423
imp 17424 89
+ 606 142
= 143 17426
imp 17427 89
all 17428
imp 17429 89
+ 17426 1
= 17431 5
imp 17432 89
all 17433
imp 17434 89
imp 17435 722
imp 17430 17436
spec 12657 17159 12658
spec 17437 5 17438
+ 17 282
= 17440 17159
spec 17423 282 3123
spec 4667 282 4668
mp 17441 17442 17443
intro 17444
mp 17425 17439 17445
mp 17421 17446 3123
mp 132 17417 17447
imp 16492 281
imp 1292 17449
all 17450
all 17451
imp 17452 89
imp 2633 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
spec 17459 1 3123
imp 819 17323
imp 1011 17463
all 17464
all 17465
imp 17466 89
imp 17309 17467
imp 17468 89
spec 17290 17 3123
mp 17309 3123 3123
= 282 16396
imp 17472 89
all 17473
imp 17474 89
imp 17475 89
imp 16394 17476
imp 17477 89
= 142 16396
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
imp 16394 17483
imp 17484 89
imp 17478 17485
imp 8613 17486
= 282 779
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
imp 776 17492
imp 17493 89
imp 17390 17494
imp 1292 17495
all 17496
spec 17497 5 3123
spec 17487 1 17498
mp 1011 17499 3123
* 386 810
s 17501
= 7 17502
imp 17503 89
all 17504
imp 17505 89
* 1 17502
+ 17507 5
= 1249 17508
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
imp 17506 17513
imp 17514 89
imp 17515 17478
imp 8613 17516
imp 16492 17390
imp 1292 17518
all 17519
spec 17520 5 3123
spec 17517 1 17521
mp 1011 17522 3123
mp 819 17523 3123
mp 17316 17500 17524
intro 17525
intro 17526
gen 17527
gen 17528
mp 17466 17471 17529
intro 17530
mp 17469 17470 17531
intro 17532
mp 17292 17462 17533
intro 17534
intro 17535
mp 17327 3123 3123
intro 17537
intro 17538
mp 17329 3123 17539
intro 17540
dne 17541
mp 17327 17536 17542
intro 17543
intro 17471
intro 17545
mp 17329 3123 17546
intro 17547
dne 17548
mp 17309 17544 17549
intro 17550
mp 17330 17551 3123
mp 17461 3123 17552
intro 17553
gen 17554
mp 17332 17448 17555
intro 17556
dne 17557
mp 17295 3123 17558
intro 17559
gen 17560
mp 17208 17282 17561
intro 17562
dne 17563
intro 17564
mp 17164 3123 3123
intro 17566
intro 17567
mp 17166 3123 17568
intro 17569
dne 17570
mp 17164 17565 17571
intro 17572
mp 17158 3123 3123
intro 17574
intro 17575
mp 17166 3123 17576
intro 17577
dne 17578
mp 17158 17573 17579
intro 17580
mp 17167 3123 3123
intro 17582
intro 17583
mp 17169 3123 17584
intro 17585
dne 17586
mp 17167 17581 17587
intro 17588
mp 332 3123 3123
intro 17590
intro 17591
mp 17169 3123 17592
intro 17593
dne 17594
mp 332 17589 17595
intro 17596
mp 17170 17597 3123
mp 17202 3123 17598
intro 17599
gen 17600
mp 17172 17189 17601
intro 17602
dne 17603
gen 17604
gen 17605
gen 17606
gen 17607
mp 803 17155 17608
intro 17609
imp 786 17323
imp 2012 17611
all 17612
all 17613
imp 17614 89
all 17615
imp 17616 89
imp 367 17617
all 17618
spec 17618 5 3123
mp 7777 17620 7803
intro 17621
= 184 648
imp 17623 89
all 17624
imp 17625 89
imp 17626 17611
all 17627
all 17628
imp 17629 89
all 17630
imp 17631 89
imp 510 17632
imp 17618 17633
all 17634
= 2 17
imp 17636 89
all 17637
imp 17638 89
imp 266 738
all 17640
all 17641
imp 17642 89
all 17643
imp 17644 89
imp 17639 17645
ind 17618
= 0 274
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 272 17652
imp 17653 89
imp 16128 17654
imp 266 17655
all 17656
all 17657
spec 17643 0 3123
= 184 17
imp 17660 89
all 17661
imp 17662 89
spec 196 5 3123
= 752 0
imp 17665 89
all 17666
imp 17667 89
imp 112 7912
imp 17668 17669
spec 15570 0 15571
spec 17670 5 17671
mp 266 17672 3123
spec 112 5 3123
mp 17639 17673 17674
mp 17663 17664 17675
intro 17676
dne 17677
intro 17678
intro 17679
gen 17680
gen 17681
mp 17658 17659 17682
intro 17683
intro 17684
mp 17646 17647 17685
mp 367 3123 3123
= 184 650
imp 17688 89
all 17689
imp 17690 89
imp 819 622
imp 17691 17692
all 17693
all 17694
imp 17695 89
all 17696
imp 17697 89
imp 16403 89
all 17699
imp 786 89
all 17701
imp 17702 89
= 810 274
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 272 17708
imp 17709 89
imp 17710 89
all 17711
imp 17712 89
all 17713
spec 423 282 3123
spec 17714 142 17715
spec 17703 5 17716
imp 16469 17397
imp 880 17718
all 17719
all 17720
imp 17721 89
all 17722
imp 17723 89
s 3356
= 184 17725
imp 17726 89
all 17727
imp 17728 89
* 1 17725
+ 17730 17
= 5 17731
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
imp 17729 17736
imp 17737 89
imp 17494 17397
imp 770 17739
all 17740
all 17741
imp 17742 89
imp 17738 17743
imp 17744 89
imp 17745 89
all 17746
imp 12870 2063
imp 332 17748
all 17749
s 3364
= 184 17751
imp 17752 89
all 17753
imp 17754 89
* 1 17751
+ 17756 17
= 5 17757
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
imp 17755 17762
imp 17763 89
= 599 812
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
imp 809 17769
imp 17770 89
= 127 812
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
imp 809 17776
imp 17777 89
imp 17771 17778
imp 1011 17779
all 17780
all 17781
imp 17782 89
imp 17764 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
imp 12870 17788
imp 17750 17789
imp 7966 17790
imp 367 2922
imp 332 17792
all 17793
= 5 16982
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 16981 17799
imp 17800 89
= 606 16462
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
imp 16460 17806
imp 17807 89
= 127 16462
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
imp 16460 17813
imp 17814 89
imp 17808 17815
imp 598 17816
all 17817
all 17818
imp 17819 89
imp 17801 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 8832 17825
imp 17794 17826
imp 7995 17827
all 17828
= 777 608
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 605 17834
imp 17835 89
imp 17836 622
imp 598 17837
all 17838
all 17839
imp 17840 89
imp 594 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
imp 367 17846
imp 587 17847
imp 580 17848
all 17849
all 17850
spec 638 5 3123
spec 17851 127 17852
spec 17829 17 17853
spec 17791 1 17854
mp 447 17855 3123
= 8 606
imp 17857 89
all 17858
imp 17859 89
imp 17860 2063
imp 332 17861
spec 17862 1 3123
mp 332 17863 3123
= 143 599
imp 17865 89
all 17866
imp 17867 89
imp 10603 123
imp 7883 17869
spec 140 1 3123
spec 139 127 17871
spec 17870 282 17872
mp 451 17873 3123
mp 17868 17874 3123
mp 8832 17864 17875
intro 17876
intro 17877
gen 17878
mp 458 17856 17879
= 2178 142
imp 17881 89
all 17882
imp 17883 89
imp 15561 123
imp 16609 17885
spec 139 599 17871
spec 17886 127 17887
* 648 606
s 17889
= 7 17890
imp 17891 89
all 17892
imp 17893 89
* 1 17890
+ 17895 5
= 777 17896
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
imp 17894 17901
imp 17902 89
= 8 777
imp 17904 89
all 17905
imp 17906 89
imp 17903 17907
= 8 810
imp 17909 89
all 17910
imp 17911 89
imp 819 17912
all 17913
= 8 1249
imp 17915 89
all 17916
imp 17917 89
imp 16970 17918
all 17919
all 17920
spec 643 599 3123
spec 17921 282 17922
spec 17914 17 17923
spec 17908 1 17924
mp 16403 17925 3123
mp 17860 17888 17926
mp 17884 17927 3123
mp 451 17880 17928
imp 16492 17778
imp 2455 17930
all 17931
all 17932
imp 17933 89
all 17934
imp 17935 89
spec 17934 1 3123
= 5 282
imp 17938 89
= 752 606
imp 17940 89
all 17941
imp 17942 89
= 599 17083
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
imp 17082 17948
imp 17949 89
= 142 17083
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 17082 17955
imp 17956 89
imp 17950 17957
imp 17943 17958
= 282 16462
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 16460 17964
imp 17965 89
imp 17808 17966
imp 1180 17967
all 17968
spec 17969 5 3123
spec 17959 1 17970
mp 770 17971 3123
* 386 1249
s 17973
= 7 17974
imp 17975 89
all 17976
imp 17977 89
* 1 17974
+ 17979 5
= 1511 17980
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
imp 17978 17985
imp 17986 89
imp 17987 17950
imp 17943 17988
imp 16516 17808
imp 1180 17990
all 17991
spec 17992 5 3123
spec 17989 1 17993
mp 770 17994 3123
mp 16469 17995 3123
mp 17494 17972 17996
intro 17997
spec 16611 282 16612
spec 12157 282 12158
mp 880 18000 3123
mp 7888 17999 18001
mp 17939 18002 3123
mp 770 17998 18003
mp 17397 3123 18004
intro 18005
* 6 777
s 18007
= 184 18008
imp 18009 89
all 18010
imp 18011 89
* 1 18008
+ 18013 17
= 142 18014
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
imp 18012 18019
imp 18020 89
subst 1707 5 282 3123 4372
* 876 810
s 18023
= 7 18024
imp 18025 89
all 18026
imp 18027 89
* 1 18024
+ 18029 5
= 1249 18030
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
imp 18028 18035
imp 18036 89
* 1296 777
s 18038
= 7 18039
imp 18040 89
all 18041
imp 18042 89
* 1 18039
+ 18044 5
= 142 18045
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
imp 18043 18050
imp 18051 89
= 649 18024
imp 18053 89
all 18054
imp 18055 89
+ 18029 142
= 1249 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18056 18062
imp 18063 89
* 1296 1249
s 18065
= 2596 18066
imp 18067 89
all 18068
imp 18069 89
* 1 18066
+ 18071 282
= 1511 18072
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 18070 18077
imp 18078 89
= 7 18066
imp 18080 89
all 18081
imp 18082 89
+ 18071 5
= 1511 18084
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
imp 18083 18089
imp 18090 89
imp 18091 10624
imp 18079 18092
* 2722 1511
s 18094
= 184 18095
imp 18096 89
all 18097
imp 18098 89
* 1 18095
+ 18100 17
= 2185 18101
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 18099 18106
imp 18107 89
= 7 18095
imp 18109 89
all 18110
imp 18111 89
+ 18100 5
= 2185 18113
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
imp 18112 18118
imp 18119 89
imp 18120 119
imp 18108 18121
all 18122
* 386 2185
s 18124
= 184 18125
imp 18126 89
all 18127
imp 18128 89
* 1 18125
+ 18130 17
= 2652 18131
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
imp 18129 18136
imp 18137 89
= 7 18125
imp 18139 89
all 18140
imp 18141 89
+ 18130 5
= 2652 18143
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
imp 18142 18148
imp 18149 89
imp 18150 119
imp 18138 18151
all 18152
all 18153
= 2756 549
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 547 18159
imp 18160 89
= 2756 704
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 703 18166
imp 18167 89
imp 18168 119
imp 18161 18169
all 18170
all 18171
all 18172
spec 717 810 3123
spec 18173 777 18174
spec 18154 282 18175
spec 18123 127 18176
spec 18093 1 18177
mp 18064 18178 3123
mp 18037 18179 3123
subst 18052 127 1 18180 3123
intro 18181
* 6 1249
s 18183
= 184 18184
imp 18185 89
all 18186
imp 18187 89
* 1 18184
+ 18189 17
= 1511 18190
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
imp 18188 18195
imp 18196 89
refl 282
law 18198
subst 2923 282 5 18022 18199
subst 18197 5 282 18200 3123
mp 18037 18182 18201
subst 18021 282 5 18022 18202
mp 17397 3123 18203
intro 18204
mp 17939 18006 18205
intro 18206
dne 18207
intro 18208
intro 18209
gen 18210
gen 18211
mp 17721 17937 18212
intro 18213
intro 18214
mp 17742 3123 3123
intro 18216
intro 18217
mp 17744 3123 18218
intro 18219
dne 18220
mp 17742 18215 18221
intro 18222
mp 17738 3123 3123
intro 18224
intro 18225
mp 17744 3123 18226
intro 18227
dne 18228
mp 17738 18223 18229
intro 18230
mp 17745 18231 3123
mp 17936 3123 18232
intro 18233
gen 18234
mp 17747 17929 18235
intro 18236
dne 18237
mp 17724 3123 18238
intro 18239
gen 18240
mp 17700 17717 18241
intro 18242
dne 18243
mp 17698 3123 18244
intro 18245
gen 18246
mp 17616 17687 18247
intro 18248
dne 18249
intro 18250
= 25 183
imp 18252 89
all 18253
imp 18254 89
imp 201 123
imp 18255 18256
spec 139 208 17871
spec 18257 17 18258
spec 117 1 3123
mp 117 18259 18260
mp 510 18261 3123
mp 367 18251 18262
intro 18263
intro 18264
gen 18265
mp 17635 17686 18266
mp 17619 17622 18267
intro 18268
intro 18269
intro 18270
gen 18271
gen 18272
gen 18273
gen 18274
mp 751 17610 18275
intro 18276
+ 557 5
= 18278 282
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
imp 703 18283
imp 18284 89
+ 557 17
= 18286 282
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
imp 547 18291
imp 18292 89
= 752 17725
imp 18294 89
all 18295
imp 18296 89
* 17725 1
+ 18298 127
= 18299 599
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
imp 18297 18304
imp 18305 89
= 7 17725
imp 18307 89
all 18308
imp 18309 89
+ 18298 5
= 18311 599
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
imp 18310 18316
imp 18317 89
imp 18318 1970
imp 18306 18319
* 17751 1
+ 18321 17
= 18322 606
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 17755 18327
imp 18328 89
= 7 17751
imp 18330 89
all 18331
imp 18332 89
+ 18321 5
= 18334 606
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
imp 18333 18339
imp 18340 89
imp 18341 119
imp 18329 18342
all 18343
= 674 777
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
imp 673 18349
imp 18350 89
= 392 777
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
imp 390 18356
imp 18357 89
imp 18358 119
imp 18351 18359
all 18360
all 18361
spec 693 142 3123
spec 18362 267 18363
spec 18344 5 18364
spec 18320 1 18365
+ 17730 5
= 599 18367
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
imp 18310 18372
imp 18373 89
imp 18374 18318
* 601 1
+ 18376 5
= 18377 606
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
imp 605 18382
imp 18383 89
imp 615 18384
all 18385
= 777 274
imp 18387 89
all 18388
imp 18389 89
imp 18390 89
imp 272 18391
imp 18392 89
= 406 777
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 272 18398
imp 18399 89
imp 18393 18400
all 18401
all 18402
spec 698 142 3123
spec 18403 127 18404
spec 18386 17 18405
spec 18375 5 18406
mp 556 18407 3123
mp 18293 18366 18408
spec 18375 1 18406
mp 711 18410 3123
mp 18285 18409 18411
intro 18412
intro 18413
gen 18414
gen 18415
gen 18416
gen 18417
gen 18418
mp 718 18277 18419
intro 18420
mp 272 3123 3123
intro 18422
intro 18423
mp 280 3123 18424
intro 18425
dne 18426
mp 272 3123 18427
mp 278 3123 3123
intro 18429
intro 18430
mp 280 3123 18431
intro 18432
dne 18433
spec 18288 1 3123
* 515 5
+ 18436 17
= 18437 1
subst 8373 142 274 3123 8963
= 18437 42
= 557 548
spec 66 268 3123
spec 18441 1 18442
refl 406
law 18444
subst 18440 405 273 18443 18445
subst 18438 274 142 18439 18446
mp 407 18435 18447
intro 18448
mp 18290 3123 18449
intro 18450
gen 18451
mp 277 18434 18452
intro 18453
dne 18454
mp 410 18428 18455
intro 18456
intro 18457
gen 18458
gen 18459
gen 18460
gen 18461
mp 699 18421 18462
intro 18463
imp 660 89
all 18465
+ 655 17
= 656 18467
= 8950 4666
= 142 127
imp 18469 18470
spec 8955 17 8956
spec 18471 655 18472
+ 15374 142
= 18474 1
= 599 1
* 650 1
+ 18477 127
+ 15374 127
= 18478 18479
= 752 650
imp 18481 89
all 18482
imp 18483 89
= 649 876
imp 18485 89
all 18486
imp 18487 89
+ 1031 127
= 18489 599
+ 18477 142
= 18491 599
imp 18492 219
imp 18490 18493
imp 18488 18494
= 2596 1296
imp 18496 89
all 18497
imp 18498 89
+ 1184 142
= 18500 606
* 876 1
+ 18502 282
= 18503 606
imp 18504 219
imp 18501 18505
imp 18499 18506
all 18507
= 2621 2722
imp 18509 89
all 18510
imp 18511 89
+ 1297 282
= 18513 777
* 1296 1
+ 18515 17
= 18516 777
imp 18517 219
imp 18514 18518
imp 18512 18519
all 18520
all 18521
= 649 3515
imp 18523 89
all 18524
imp 18525 89
+ 2723 127
= 18527 810
* 2722 1
+ 18529 17
= 18530 810
imp 18531 219
imp 18528 18532
imp 18526 18533
all 18534
all 18535
all 18536
all 8884
spec 668 282 3123
spec 18538 142 18539
spec 18537 17 18540
spec 18522 127 18541
spec 18508 1 18542
spec 18495 5 18543
mp 18484 18544 3123
mp 660 18545 3123
mp 657 18546 3123
mp 123 12571 18547
= 2596 876
imp 18549 89
all 18550
imp 18551 89
= 18474 599
= 18478 599
imp 18554 367
imp 18553 18555
imp 18552 18556
= 2621 1296
imp 18558 89
all 18559
imp 18560 89
+ 1184 282
= 18562 606
+ 18502 142
= 18564 606
imp 18565 219
imp 18563 18566
imp 18561 18567
all 18568
= 8928 2722
imp 18570 89
all 18571
imp 18572 89
+ 1297 599
= 18574 777
imp 18575 18518
imp 18573 18576
all 18577
all 18578
spec 18537 127 18540
spec 18579 17 18580
spec 18569 5 18581
spec 18557 1 18582
mp 654 18583 3123
mp 657 18584 3123
mp 660 18585 3123
mp 219 18548 18586
subst 1707 5 1 18587 4372
subst 5233 1 5 18588 5253
refl 18467
law 18590
subst 18480 5 1 18589 18591
= 1 18489
refl 659
law 18594
subst 18593 659 282 3123 18595
subst 18476 659 18467 18592 18596
subst 18475 282 18467 18597 3123
mp 18468 18473 18598
mp 15266 3123 18599
intro 18600
gen 18601
mp 18466 3123 18602
intro 18603
dne 18604
mp 37 3123 18605
intro 18606
gen 18607
mp 677 3123 18608
intro 18609
dne 18610
intro 18611
mp 685 3123 3123
intro 18613
intro 18614
mp 687 3123 18615
intro 18616
dne 18617
mp 685 18612 18618
intro 18619
mp 390 3123 3123
intro 18621
intro 18622
mp 687 3123 18623
intro 18624
dne 18625
mp 390 18620 18626
intro 18627
mp 688 18628 3123
intro 18629
mp 678 3123 3123
intro 18631
intro 18632
mp 680 3123 18633
intro 18634
dne 18635
mp 678 18630 18636
intro 18637
intro 11045
intro 18639
mp 680 3123 18640
intro 18641
dne 18642
mp 673 18638 18643
intro 18644
mp 681 18645 3123
intro 18646
intro 18647
gen 18648
gen 18649
gen 18650
gen 18651
mp 694 18464 18652
intro 18653
s 18474
+ 18655 1
= 18656 18474
imp 18657 89
all 18658
imp 18659 89
spec 196 656 3123
+ 18489 1
= 18662 18474
imp 18663 89
all 18664
imp 18665 89
= 18656 18489
imp 18667 89
all 18668
imp 18669 89
+ 15728 282
s 18671
+ 18672 1
+ 12467 142
= 18673 18674
imp 18675 89
all 18676
imp 18677 89
+ 18674 1
= 18679 5
imp 18680 89
all 18681
imp 18682 89
= 18673 5
imp 18684 89
all 18685
imp 18686 89
imp 18683 18687
imp 18678 18688
* 1296 142
+ 18690 599
s 18691
+ 18692 1
= 18693 17
imp 18694 89
all 18695
imp 18696 89
= 18693 5
imp 18698 89
all 18699
imp 18700 89
imp 123 18701
imp 18697 18702
all 18703
s 656
spec 140 18705 3123
spec 18704 659 18706
spec 18689 656 18707
+ 15374 650
+ 18709 1
= 18710 18489
imp 18711 89
all 18712
imp 18713 89
= 18656 18709
imp 18715 89
all 18716
imp 18717 89
+ 15728 876
= 18673 18719
imp 18720 89
all 18721
imp 18722 89
+ 18719 1
= 18724 5
imp 18725 89
all 18726
imp 18727 89
imp 18728 18687
imp 18723 18729
+ 655 648
spec 18704 18731 18706
spec 18730 659 18732
+ 15374 648
+ 18734 1
= 18735 18709
imp 18736 89
all 18737
imp 18738 89
= 18656 18734
imp 18740 89
all 18741
imp 18742 89
+ 15728 650
= 18673 18744
imp 18745 89
all 18746
imp 18747 89
+ 18744 1
= 18749 5
imp 18750 89
all 18751
imp 18752 89
imp 18753 18687
imp 18748 18754
+ 655 386
spec 18704 18756 18706
spec 18755 18731 18757
= 18705 18756
= 18655 1
imp 18760 18687
spec 125 18705 3123
spec 18761 18756 18762
= 1 18734
addS 655 127
law 18765
refl 18756
law 18767
subst 18764 18756 18705 18766 18768
mp 18759 18763 18769
mp 18743 18758 18770
+ 15374 1
= 18772 15374
imp 18773 89
all 18774
imp 18775 89
+ 15728 1
= 18777 15728
imp 18778 89
all 18779
imp 18780 89
+ 15728 5
= 18749 18782
imp 18783 89
all 18784
imp 18785 89
imp 9019 18786
imp 18781 18787
+ 18690 1
= 18789 18690
imp 18790 89
all 18791
imp 18792 89
+ 18690 17
+ 18794 1
+ 18690 5
= 18795 18796
imp 18797 89
all 18798
imp 18799 89
imp 123 18800
imp 18793 18801
all 18802
+ 16783 1
= 18804 127
imp 18805 89
all 18806
imp 18807 89
+ 16783 17
+ 18809 1
= 18810 150
imp 18811 89
all 18812
imp 18813 89
imp 123 18814
imp 18808 18815
all 18816
all 18817
spec 159 655 3123
spec 18818 655 18819
spec 18803 386 18820
spec 18788 648 18821
spec 107 655 3123
mp 18776 18822 18823
mp 654 18824 3123
mp 18739 18771 18825
mp 18718 18733 18826
+ 1031 1
= 18828 18489
imp 18829 89
all 18830
imp 18831 89
= 18710 1031
imp 18833 89
all 18834
imp 18835 89
= 18724 12467
imp 18837 89
all 18838
imp 18839 89
= 12468 5
imp 18841 89
all 18842
imp 18843 89
imp 18844 18728
imp 18840 18845
+ 18690 1296
+ 18847 1
= 18848 17
imp 18849 89
all 18850
imp 18851 89
= 18848 5
imp 18853 89
all 18854
imp 18855 89
imp 123 18856
imp 18852 18857
all 18858
spec 140 18731 3123
spec 18859 658 18860
spec 18846 659 18861
* 650 183
+ 18863 1
= 18864 1031
imp 18865 89
all 18866
imp 18867 89
= 18710 18863
imp 18869 89
all 18870
imp 18871 89
* 876 386
= 18724 18873
imp 18874 89
all 18875
imp 18876 89
+ 18873 1
= 18878 5
imp 18879 89
all 18880
imp 18881 89
imp 18882 18728
imp 18877 18883
* 648 6
spec 18859 18885 18860
spec 18884 658 18886
= 18731 18885
= 18709 1
imp 18889 18728
spec 125 18731 3123
spec 18890 18885 18891
= 1 18863
mulS 648 5
law 18894
refl 18885
law 18896
subst 18893 18885 18731 18895 18897
mp 18888 18892 18898
mp 18872 18887 18899
= 18878 1184
imp 18901 89
all 18902
imp 18903 89
imp 7912 18904
imp 15727 18905
= 8928 1296
imp 18907 89
all 18908
imp 18909 89
= 12481 1297
imp 18911 89
all 18912
imp 18913 89
imp 123 18914
imp 18910 18915
all 18916
= 16683 127
imp 18918 89
all 18919
imp 18920 89
* 2722 17
+ 18922 1
= 18923 163
imp 18924 89
all 18925
imp 18926 89
imp 123 18927
imp 18921 18928
all 18929
all 18930
spec 172 648 3123
spec 18931 648 18932
spec 18917 6 18933
spec 18906 1 18934
mp 15723 18935 15761
mp 201 18936 3123
mp 18868 18900 18937
mp 18836 18862 18938
= 659 659
spec 18830 17 3123
mp 18940 18941 18595
intro 18942
mp 18832 18939 18943
mp 18714 18827 18944
mp 18670 18708 18945
= 659 656
= 18489 1
imp 18948 18683
spec 125 659 3123
spec 18949 656 18950
= 1 18474
refl 656
law 18953
subst 18952 656 282 3123 18954
subst 18948 282 656 18955 3123
mp 18947 18951 18956
mp 18666 18946 18957
mp 18660 18661 18958
intro 18959
imp 219 89
spec 646 1 3123
spec 645 5 18962
mp 18961 18963 3123
mp 201 18960 18964
intro 18965
dne 18966
intro 18967
intro 18968
intro 18969
gen 18970
gen 18971
gen 18972
gen 18973
gen 18974
gen 18975
mp 669 18654 18976
intro 18977
imp 5233 89
spec 225 1 3123
spec 224 5 18980
mp 219 18981 10754
imp 1970 136
spec 125 5 3123
spec 18983 1 18984
subst 5233 1 5 3123 5253
mp 119 18985 18986
mp 123 3123 18987
intro 18988
mp 18979 18982 18989
intro 18990
gen 18991
gen 18992
mp 647 18978 18993
intro 18994
+ 5 273
= 18996 142
spec 7881 273 3123
* 5 515
+ 17 18999
= 19000 1
spec 8432 273 8433
subst 19001 274 142 18439 19002
mp 18997 18998 19003
intro 19004
mp 7883 3123 19005
intro 19006
gen 19007
mp 277 18434 19008
intro 19009
dne 19010
intro 19011
gen 19012
gen 19013
gen 19014
gen 19015
mp 644 18995 19016
intro 19017
s 8908
* 19019 1
* 17725 17
s 19021
= 19020 19022
imp 19023 89
all 19024
imp 19025 89
imp 1923 19026
all 19027
imp 19028 89
all 19029
imp 219 455
imp 332 19031
all 19032
* 6 599
s 19034
* 19035 1
* 16390 17
s 19037
= 19036 19038
imp 19039 89
all 19040
imp 19041 89
imp 510 19042
all 19043
imp 19044 89
all 19045
imp 19046 89
imp 19033 19047
imp 447 19048
spec 529 17 3123
spec 19049 5 19050
mp 580 19051 3123
mp 587 19052 3123
+ 17730 127
= 5 19054
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
imp 18297 19059
imp 19060 89
imp 786 17397
imp 770 19062
all 19063
all 19064
imp 19065 89
imp 19061 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
s 18436
* 514 282
+ 19073 17
* 19072 19074
+ 282 19075
= 19076 549
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
imp 547 19081
imp 19082 89
* 17751 127
s 19084
* 3364 606
+ 19086 142
* 19085 19087
+ 606 19088
= 19089 608
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
imp 605 19094
imp 19095 89
imp 615 19096
imp 598 19097
all 19098
all 19099
imp 19100 89
imp 19083 19101
imp 19102 89
s 405
* 267 142
+ 19105 5
* 19104 19106
+ 142 19107
spec 19069 19108 3123
= 25 514
imp 19110 89
all 19111
imp 19112 89
imp 136 12156
spec 190 5 3123
spec 19114 267 19115
= 143 514
imp 19117 89
all 19118
imp 19119 89
imp 10603 136
imp 8820 19121
imp 123 722
imp 1329 19123
all 19124
spec 140 5 3123
spec 19125 127 19126
spec 19122 267 19127
mp 7797 19128 3123
+ 16293 1
= 19130 514
imp 19131 89
all 19132
imp 19133 89
= 143 16293
imp 19135 89
all 19136
imp 19137 89
= 1344 3377
imp 19139 89
all 19140
imp 19141 89
+ 3377 1
= 19143 5
imp 19144 89
all 19145
imp 19146 89
imp 19147 10603
imp 19142 19148
imp 123 8828
imp 12903 19150
all 19151
spec 140 127 3123
spec 19152 11637 19153
spec 19149 267 19154
= 127 11637
spec 10625 11637 10626
= 1 16293
spec 56 127 3123
refl 11637
law 19160
subst 19158 11637 127 19159 19161
mp 19156 19157 19162
mp 19138 19155 19163
= 143 142
imp 19165 89
all 19166
imp 19167 89
= 19143 655
imp 19169 89
all 19170
imp 19171 89
imp 10603 19172
imp 8772 19173
= 319 650
imp 19175 89
all 19176
imp 19177 89
+ 11564 1
= 19179 1031
imp 19180 89
all 19181
imp 19182 89
imp 123 19183
imp 19178 19184
all 19185
= 19179 163
imp 19187 89
all 19188
imp 19189 89
imp 123 19190
imp 580 19191
all 19192
all 19193
spec 172 51 3123
spec 19194 183 19195
spec 19186 127 19196
spec 19174 127 19197
spec 323 17 3123
mp 8768 19198 19199
spec 107 127 3123
mp 19168 19200 19201
mp 19134 19164 19202
mp 19120 19129 19203
mp 19113 19116 19204
mp 547 3123 19205
* 1 19106
+ 19207 142
* 19208 268
+ 19209 5
= 19108 19210
spec 19078 19208 3123
s 557
* 19213 19074
+ 282 19214
* 1 19074
+ 19216 282
* 19217 515
+ 19218 17
= 19215 19219
s 18298
* 3356 599
+ 19222 5
* 19221 19223
+ 599 19224
* 1 19223
+ 19226 599
* 19227 17725
+ 19228 5
= 19225 19229
all 19230
s 18321
* 3364 17
+ 19233 5
* 19232 19234
+ 17 19235
* 1 19234
+ 19237 17
* 19238 17751
+ 19239 5
= 19236 19240
all 19241
all 19242
spec 542 267 3123
spec 19243 142 19244
spec 19231 5 19245
spec 19220 1 19246
mp 19211 19212 19247
intro 19248
mp 19080 19206 19249
intro 19250
mp 19083 3123 19251
= 18376 19088
imp 19253 89
all 19254
imp 19255 89
* 16945 1
= 19257 5
imp 19258 89
all 19259
imp 19260 89
+ 777 5
= 19262 16982
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
imp 16981 19267
imp 19268 89
imp 19261 19269
imp 16989 19270
+ 19222 127
* 19022 19272
= 184 16991
imp 19274 89
all 19275
imp 19276 89
+ 16996 17
= 810 19278
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
imp 19277 19283
imp 19284 89
* 16991 1
= 19286 5
imp 19287 89
all 19288
imp 19289 89
+ 810 5
= 19291 19278
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
imp 19277 19296
imp 19297 89
imp 19290 19298
imp 19285 19299
all 19300
= 184 17502
imp 19302 89
all 19303
imp 19304 89
+ 17507 17
= 1249 19306
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
imp 19305 19311
imp 19312 89
* 17502 1
= 19314 5
imp 19315 89
all 19316
imp 19317 89
+ 1249 5
= 19319 19306
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
imp 19305 19324
imp 19325 89
imp 19318 19326
imp 19313 19327
all 19328
all 19329
= 1511 549
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
imp 547 19335
imp 19336 89
+ 1511 5
= 19338 549
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
imp 547 19343
imp 19344 89
imp 561 19345
imp 19337 19346
all 19347
all 19348
all 19349
spec 575 599 3123
spec 19350 282 19351
spec 19330 5 19352
spec 19301 1 19353
spec 19271 19273 19354
mp 615 19355 3123
= 18376 19085
imp 19357 89
all 19358
imp 19359 89
* 876 606
s 19361
* 19362 142
s 19363
= 19257 19364
imp 19365 89
all 19366
imp 19367 89
* 19364 5
= 19257 19369
imp 19370 89
all 19371
imp 19372 89
imp 19368 19373
= 19286 17
imp 19375 89
all 19376
imp 19377 89
= 19286 69
imp 19379 89
all 19380
imp 19381 89
imp 19378 19382
all 19383
spec 352 19019 3123
spec 19384 19022 19385
spec 19374 19272 19386
* 6 606
s 19388
* 19389 1
= 19390 19364
imp 19391 89
all 19392
imp 19393 89
imp 8360 19394
spec 19395 5 3123
mp 598 19396 3123
mp 19360 19387 19397
mp 19256 19356 19398
intro 19399
intro 19400
gen 19401
gen 19402
mp 19100 19252 19403
intro 19404
mp 19103 19109 19405
intro 19406
mp 19071 3123 19407
intro 19408
gen 19409
mp 19030 19053 19410
intro 19411
dne 19412
intro 19413
intro 19414
intro 19415
gen 19416
gen 19417
gen 19418
gen 19419
mp 639 19018 19420
intro 19421
mp 547 3123 3123
intro 19423
intro 19424
mp 555 3123 19425
intro 19426
dne 19427
mp 547 3123 19428
mp 553 3123 3123
intro 19430
intro 19431
mp 555 3123 19432
intro 19433
dne 19434
= 5897 19054
imp 19436 89
all 19437
imp 19438 89
= 18298 17
imp 19440 89
all 19441
+ 606 127
+ 17756 142
= 19443 19444
imp 19445 89
all 19446
imp 19447 89
* 8 17725
+ 19449 127
= 5897 19450
spec 19446 8 3123
* 18 17751
+ 19453 142
= 4666 19454
* 5 17725
+ 19456 127
refl 599
law 19458
subst 2169 599 19457 3123 19459
* 17 17751
+ 19461 142
+ 19462 1
= 19463 19454
* 17751 5
= 1 19465
refl 18298
law 19467
subst 19466 18298 17 3123 19468
subst 1744 17 18298 19469 9158
+ 19462 19465
= 19471 1
* 1 3362
* 5 3362
+ 283 127
+ 19474 19475
+ 5 19476
+ 5283 19477
+ 19473 19478
+ 1 19479
= 1 19454
= 19454 1
+ 19474 283
+ 5 19483
+ 5283 19484
+ 19473 19485
+ 1 19486
+ 19487 127
* 5 3380
* 17 3380
+ 19490 9626
+ 17 19491
+ 937 19492
+ 19489 19493
+ 5 19494
+ 19495 142
= 19496 1
+ 19486 127
+ 1 19498
+ 19494 142
+ 5 19500
= 19501 8
= 19500 1
+ 19485 127
+ 19473 19504
+ 19493 142
+ 19489 19506
+ 19489 1
= 19507 19508
= 19506 1
+ 19484 127
+ 5283 19511
+ 19492 142
+ 937 19513
+ 937 1
= 19514 19515
= 19513 1
+ 19483 127
+ 5 19518
+ 19491 142
+ 17 19520
= 19521 25
+ 19491 1
+ 9626 1
+ 19490 19524
= 19523 19525
* 127 3543
+ 19527 5
+ 19528 1
+ 19527 8
= 19529 19530
all 19531
spec 23 19474 3123
spec 19532 283 19533
spec 19526 127 19534
refl 19519
law 19536
subst 19522 19518 19476 19535 19537
+ 19492 1
+ 17 19523
= 19539 19540
+ 127 8
= 174 19542
all 19543
spec 23 5 3123
spec 19544 19483 19545
spec 19541 127 19546
subst 19517 19519 19477 19538 19547
refl 19512
law 19549
subst 19516 19511 19477 19548 19550
+ 19493 1
+ 937 19539
= 19552 19553
+ 3617 5
+ 19555 1
+ 3617 8
= 19556 19557
all 19558
spec 23 5283 3123
spec 19559 19484 19560
spec 19554 127 19561
subst 19510 19512 19478 19551 19562
refl 19505
law 19564
subst 19509 19504 19478 19563 19565
+ 19494 1
+ 19489 19552
= 19567 19568
* 17 3543
+ 19570 5
+ 19571 1
+ 19570 8
= 19572 19573
all 19574
spec 23 19473 3123
spec 19575 19485 19576
spec 19569 127 19577
subst 19503 19505 19479 19566 19578
refl 19499
law 19580
subst 19502 19498 19479 19579 19581
+ 19495 1
+ 5 19567
= 19583 19584
spec 23 1 3123
spec 22 19486 19586
spec 19585 127 19587
subst 19497 19499 19480 19582 19588
= 19454 8950
= 19453 1
+ 51 3363
* 13 19592
+ 3380 599
+ 51 19594
* 10450 19595
= 19596 1
+ 19473 5283
+ 1 19598
+ 19599 19484
+ 19489 937
+ 5 19601
+ 19602 19492
= 19603 1
+ 19598 19484
+ 1 19605
+ 19601 19492
+ 5 19607
= 19608 8
+ 19601 1
+ 19489 19515
= 19610 19611
spec 19575 5283 19576
spec 19612 19484 19613
refl 19606
law 19615
subst 19609 19605 19486 19614 19616
+ 19602 1
+ 5 19610
= 19618 19619
spec 22 19598 19586
spec 19620 19484 19621
subst 19604 19606 19487 19617 19622
* 1 19592
* 5 19592
+ 19624 19625
* 5 19595
* 17 19595
+ 19627 19628
= 19629 1
+ 19599 19625
+ 19602 19628
= 19632 19618
= 19628 1
* 5 51
* 5 3363
+ 19635 19636
* 17 19594
+ 7270 19638
= 19639 1
+ 5 19636
+ 17 19638
= 19642 25
+ 3380 1
* 17 19644
+ 19490 70
= 19645 19646
* 127 8
+ 163 341
= 19648 19649
all 19650
spec 74 5 3123
spec 19651 3362 19652
spec 19647 282 19653
refl 19641
law 19655
subst 19643 19636 19483 19654 19656
+ 1 19638
= 19639 19658
refl 19637
law 19660
subst 19659 19635 5 14656 19661
subst 19640 19641 19484 19657 19662
* 17 319
+ 7270 70
= 19664 19665
spec 19651 51 19652
spec 19666 3363 19667
subst 19634 19637 19484 19663 19668
refl 19631
law 19670
subst 19633 19625 19484 19669 19671
+ 1 19628
= 19629 19673
= 19627 1
* 1 3363
+ 52 19676
* 5 19594
+ 19635 19678
= 19679 1
+ 1 19676
+ 5 19678
= 19682 8
* 5 19644
+ 19489 59
= 19684 19685
spec 74 1 3123
spec 73 3362 19687
spec 19686 282 19688
refl 19681
law 19690
subst 19683 19676 19598 19689 19691
+ 1 19678
= 19679 19693
spec 53 1 3123
refl 19677
law 19696
subst 19694 52 1 19695 19697
subst 19680 19681 19599 19692 19698
* 5 319
+ 19635 59
= 19700 19701
spec 73 51 19687
spec 19702 3363 19703
subst 19675 19677 19599 19699 19704
refl 19626
law 19706
subst 19674 19624 19599 19705 19707
subst 19630 19631 19600 19672 19708
* 10450 1
+ 59 70
= 19710 19711
spec 80 1 3123
spec 79 5 19713
spec 19712 19592 19714
subst 19597 19626 19600 19709 19715
subst 19597 19600 19487 19623 19716
* 13 17725
* 10450 17751
= 19719 19710
= 17751 1
+ 3363 51
+ 19594 51
= 19723 1
+ 3362 3369
+ 3380 319
+ 51 19644
= 19726 19727
+ 3543 8
+ 3543 1
+ 5 19730
= 19729 19731
all 19732
spec 34 3362 3123
spec 19733 51 19734
spec 19728 282 19735
+ 3362 3408
+ 599 51
+ 3380 19738
= 19739 19644
spec 3374 51 3375
refl 19737
law 19742
subst 19740 3408 3369 19741 19743
+ 19594 1
+ 3380 1503
= 19745 19746
+ 3543 5
+ 19748 1
= 19749 19729
all 19750
spec 23 3362 3123
spec 19751 282 19752
spec 19747 51 19753
subst 19724 19737 19725 19744 19754
subst 19724 19725 19592 19736 19755
s 3363
= 1 19723
+ 3363 0
s 19759
+ 19594 0
s 19761
= 19762 208
add0 3363
law 19764
refl 19760
law 19766
subst 19763 19759 3363 19765 19767
addS 3363 0
law 19769
subst 19724 19760 19757 19768 19770
refl 19722
law 19772
subst 19758 19722 19757 19771 19773
= 17751 208
refl 17725
law 19776
subst 19775 3356 3363 3431 19777
subst 19721 19757 19722 19774 19778
subst 19721 19722 19592 19756 19779
refl 19718
law 19781
subst 19720 17725 19592 19780 19782
= 19453 17756
refl 19449
law 19785
subst 19784 8 13 10476 19786
subst 19591 19718 19593 19783 19787
subst 19591 19593 19487 19717 19788
refl 19450
law 19790
subst 19590 19449 19487 19789 19791
subst 19482 19488 19480 19589 19792
subst 19481 19450 19480 19793 19791
+ 19477 19599
+ 9626 142
+ 19490 19796
+ 17 19797
+ 19798 19602
= 19799 1
+ 5283 19476
+ 19473 19801
+ 1 19802
+ 5 19803
+ 937 19797
+ 19489 19805
+ 5 19806
+ 17 19807
= 19808 1
+ 5 19802
+ 1 19810
+ 17 19806
+ 5 19812
= 19813 8
= 19812 1
+ 5 19801
+ 19473 19816
+ 17 19805
+ 19489 19818
= 19819 19508
+ 17 19515
+ 937 25
= 19821 19822
+ 5 128
= 19542 19824
all 19825
spec 34 5 3123
spec 19826 5283 19827
spec 19823 19476 19828
refl 19817
law 19830
subst 19820 19816 19478 19829 19831
+ 17 19508
+ 19489 25
= 19833 19834
spec 19826 19473 19827
spec 19835 19801 19836
subst 19815 19817 19479 19832 19837
refl 19811
law 19839
subst 19814 19810 19479 19838 19840
spec 19826 1 19827
spec 32 19802 19842
subst 19809 19811 19480 19841 19843
+ 19476 19599
+ 5 19845
+ 19797 19602
+ 17 19847
= 19848 25
= 19847 1
+ 5283 19475
+ 19473 19851
+ 1 19852
+ 19474 19853
+ 937 19796
+ 19489 19855
+ 5 19856
+ 19490 19857
= 19858 1
+ 19474 19852
+ 1 19860
+ 19490 19856
+ 5 19862
= 19863 8
= 19862 1
+ 19474 19851
+ 19473 19866
+ 19490 19855
+ 19489 19868
= 19869 19508
+ 19490 19515
+ 19490 1
+ 937 19872
= 19871 19873
+ 19527 1
+ 5 19875
= 19530 19876
all 19877
spec 34 19474 3123
spec 19878 5283 19879
spec 19874 19475 19880
refl 19867
law 19882
subst 19870 19866 19801 19881 19883
+ 19490 19508
+ 19489 19872
= 19885 19886
spec 19878 19473 19879
spec 19887 19851 19888
subst 19865 19867 19802 19884 19889
refl 19861
law 19891
subst 19864 19860 19802 19890 19892
+ 19490 8
+ 5 19872
= 19894 19895
spec 19878 1 19879
spec 19896 19852 19897
subst 19859 19861 19803 19893 19898
+ 19475 19599
+ 19474 19900
+ 19796 19602
+ 19490 19902
= 19903 19872
= 19902 1
+ 5283 127
+ 19473 19906
+ 1 19907
+ 283 19908
+ 937 142
+ 19489 19910
+ 5 19911
+ 9626 19912
= 19913 1
+ 283 19907
+ 1 19915
+ 9626 19911
+ 5 19917
= 19918 8
= 19917 1
+ 283 19906
+ 19473 19921
+ 9626 19910
+ 19489 19923
= 19924 19508
+ 9626 19515
+ 937 19524
= 19926 19927
+ 5140 8
+ 5140 1
+ 5 19930
= 19929 19931
all 19932
spec 34 283 3123
spec 19933 5283 19934
spec 19928 127 19935
refl 19922
law 19937
subst 19925 19921 19851 19936 19938
+ 9626 19508
+ 19489 19524
= 19940 19941
spec 19933 19473 19934
spec 19942 19906 19943
subst 19920 19922 19852 19939 19944
refl 19916
law 19946
subst 19919 19915 19852 19945 19947
+ 9626 8
+ 5 19524
= 19949 19950
spec 19933 1 19934
spec 19951 19907 19952
subst 19914 19916 19853 19948 19953
+ 127 19599
+ 283 19955
+ 142 19602
+ 9626 19957
= 19958 19524
= 19957 1
+ 127 19598
+ 1 19961
+ 142 19601
+ 5 19963
= 19964 8
= 19963 1
+ 127 5283
+ 19473 19967
+ 142 937
+ 19489 19969
= 19970 19508
spec 9634 5283 9635
refl 19968
law 19973
subst 19971 19967 19906 19972 19974
+ 142 19508
+ 19489 143
= 19976 19977
+ 282 8
+ 5 1344
= 19979 19980
all 19981
spec 34 127 3123
spec 19982 19473 19983
spec 19978 5283 19984
subst 19966 19968 19907 19975 19985
refl 19962
law 19987
subst 19965 19961 19907 19986 19988
spec 19982 1 19983
spec 14918 19598 19990
subst 19960 19962 19908 19989 19991
refl 19956
law 19993
subst 19959 19955 19908 19992 19994
+ 19796 1
+ 9626 143
= 19996 19997
+ 5140 5
+ 19999 1
= 20000 19929
all 20001
spec 23 283 3123
spec 20002 127 20003
spec 19998 19599 20004
subst 19905 19956 19909 19995 20005
subst 19905 19909 19853 19954 20006
refl 19901
law 20008
subst 19904 19900 19853 20007 20009
+ 19797 1
+ 19490 19996
= 20011 20012
spec 19532 19475 19533
spec 20013 19599 20014
subst 19850 19901 19854 20010 20015
subst 19850 19854 19803 19899 20016
refl 19846
law 20018
subst 19849 19845 19803 20017 20019
+ 19798 1
+ 17 20011
= 20021 20022
spec 19544 19476 19545
spec 20023 19599 20024
subst 19800 19846 19804 20020 20025
subst 19800 19804 19480 19844 20026
+ 19477 18298
+ 19798 19465
= 20029 20021
= 19465 1
* 19592 1
* 19595 5
= 20033 1
* 3363 1
+ 55 20035
* 19594 5
+ 248 20037
= 20038 1
+ 1 20035
+ 5 20037
= 20041 8
= 20037 1
+ 14194 1283
* 3380 5
+ 20045 7577
= 20046 1
+ 19473 1283
+ 19489 7577
= 20049 19508
= 1554 3401
spec 66 282 3123
spec 20051 1 20052
refl 20048
law 20054
subst 20050 1283 5283 20053 20055
= 20046 10774
= 20045 1
* 142 5283
* 282 937
= 20060 1
* 5260 282
* 283 1
* 5 1283
= 20063 20064
spec 85 142 6739
spec 20065 282 20066
* 1428 282
* 1829 599
= 20069 3401
spec 14165 1 14166
refl 20068
law 20072
subst 20070 1428 5260 20071 20073
= 1 20069
spec 15974 1 15975
spec 6797 282 20076
subst 20075 20068 20059 20077 20073
subst 20061 20068 20062 20074 20078
subst 20061 20062 19473 20067 20079
* 282 7577
= 20081 1283
refl 14195
law 20083
subst 20082 1283 5283 20053 20084
* 3380 1
* 282 1554
= 20086 20087
spec 15974 282 15975
spec 20088 1 20089
subst 20058 14195 20059 20085 20090
subst 20058 20059 19473 20080 20091
refl 20044
law 20093
subst 20057 14194 19473 20092 20094
subst 20047 20048 19598 20056 20095
* 19594 1
+ 20086 1554
= 20097 20098
* 19748 1
* 3543 1
+ 20101 59
= 20100 20102
all 20103
spec 80 3362 3123
spec 20104 282 20105
spec 20099 1 20106
subst 20043 20044 19598 20096 20107
refl 20040
law 20109
subst 20042 20035 19598 20108 20110
+ 1 20037
= 20038 20112
refl 20036
law 20114
subst 20113 55 1 11510 20115
subst 20039 20040 19599 20111 20116
* 19595 1
+ 55 20097
= 20118 20119
spec 3395 3363 3396
spec 20120 1 20121
subst 20034 20036 19599 20117 20122
= 19465 64
subst 20124 17725 19592 19780 19468
subst 20031 20032 19599 20123 20125
refl 20028
law 20127
subst 20030 18298 19599 20126 20128
+ 1 19465
= 19471 20130
= 19462 1
= 19462 8950
= 19461 1
= 19461 70
refl 19456
law 20136
subst 20135 17725 19592 19780 20137
subst 20134 19625 19484 19669 20138
refl 19457
law 20140
subst 20133 19456 19484 20139 20141
subst 20132 19511 19477 19548 20142
+ 19457 18298
refl 20144
law 20145
subst 20131 19457 19477 20143 20146
subst 19472 20028 19795 20129 20147
subst 19472 19795 19480 20027 20148
subst 19472 19480 19450 19794 20149
subst 19464 18298 17 19470 20150
subst 19455 19457 599 19460 20151
mp 19451 19452 20152
intro 20153
mp 19448 3123 20154
intro 20155
gen 20156
mp 19442 3123 20157
intro 20158
dne 20159
mp 19439 3123 20160
intro 20161
gen 20162
mp 552 19435 20163
intro 20164
dne 20165
mp 566 19429 20166
intro 20167
intro 20168
intro 20169
gen 20170
gen 20171
gen 20172
gen 20173
gen 20174
mp 576 19422 20175
intro 20176
* 753 1956
+ 127 20178
= 20179 1
* 127 127
* 17 20181
* 1 20182
+ 17 2083
+ 5 20184
+ 20183 20185
+ 6728 20186
+ 6719 20187
+ 64 20188
* 5 1956
+ 20190 127
* 20191 648
+ 20192 17
= 1 20193
= 20193 1
+ 20183 20184
+ 6728 20196
+ 6719 20197
+ 64 20198
+ 20199 5
* 5 2078
* 142 142
* 127 20202
* 5 20203
+ 127 6730
+ 20204 20205
+ 6731 20206
+ 20201 20207
+ 6735 20208
+ 20209 17
= 20210 1
+ 20198 5
+ 64 20212
+ 20208 17
+ 6735 20214
+ 6735 1
= 20215 20216
= 20214 1
+ 20197 5
+ 6719 20219
+ 20207 17
+ 20201 20221
+ 20201 1
= 20222 20223
= 20221 1
+ 20196 5
+ 6728 20226
+ 20206 17
+ 6731 20228
+ 6731 1
= 20229 20230
= 20228 1
+ 20184 5
+ 20183 20233
+ 20205 17
+ 20204 20235
+ 20204 1
= 20236 20237
= 20235 1
+ 5 2083
+ 17 20240
+ 127 25
+ 17 128
= 20242 20243
spec 14919 5 14920
spec 20244 2083 20245
+ 2083 5
+ 17 20247
+ 6730 17
+ 127 20249
= 20250 128
+ 6730 1
+ 1 6730
= 20252 20253
spec 15 2083 3123
spec 20254 5 20255
refl 20248
law 20257
subst 20251 20247 20240 20256 20258
+ 20205 1
+ 127 20252
= 20260 20261
spec 14933 2083 14934
spec 20262 5 20263
subst 20239 20248 20241 20259 20264
subst 20239 20241 20185 20246 20265
refl 20234
law 20267
subst 20238 20233 20185 20266 20268
+ 20206 1
+ 20204 20260
= 20270 20271
* 282 282
* 142 20273
* 17 20274
+ 20275 5
+ 20276 1
+ 20275 8
= 20277 20278
all 20279
spec 23 20183 3123
spec 20280 20184 20281
spec 20272 5 20282
subst 20232 20234 20186 20269 20283
refl 20227
law 20285
subst 20231 20226 20186 20284 20286
+ 20207 1
+ 6731 20270
= 20288 20289
* 17 3362
+ 20291 5
+ 20292 1
+ 20291 8
= 20293 20294
all 20295
spec 23 6728 3123
spec 20296 20196 20297
spec 20290 5 20298
subst 20225 20227 20187 20287 20299
refl 20220
law 20301
subst 20224 20219 20187 20300 20302
+ 20208 1
+ 20201 20288
= 20304 20305
* 17 884
+ 20307 5
+ 20308 1
+ 20307 8
= 20309 20310
all 20311
spec 23 6719 3123
spec 20312 20197 20313
spec 20306 5 20314
subst 20218 20220 20188 20303 20315
refl 20213
law 20317
subst 20217 20212 20188 20316 20318
+ 20209 1
+ 6735 20304
= 20320 20321
+ 20247 1
+ 2083 8
= 20323 20324
all 20325
spec 23 64 3123
spec 20326 20198 20327
spec 20322 5 20328
subst 20211 20213 20189 20319 20329
= 20193 42
= 20192 1
+ 6728 17
+ 64 20333
* 20334 12394
+ 6731 127
+ 6735 20336
* 20337 3367
= 20338 1
+ 64 6719
+ 20340 20197
+ 6735 20201
+ 20342 1
+ 6735 20223
= 20343 20344
spec 20326 6719 20327
spec 20345 20197 20346
* 64 12394
* 20333 12394
+ 20348 20349
* 6735 3367
* 20336 3367
+ 20351 20352
= 20353 1
+ 20340 20349
+ 20342 20352
= 20356 20343
= 20352 1
+ 6728 20183
+ 20359 20184
+ 6731 20204
+ 20361 1
+ 6731 20237
= 20362 20363
spec 20296 20183 20297
spec 20364 20184 20365
* 6728 12394
* 17 12394
+ 20367 20368
* 6731 3367
* 127 3367
+ 20370 20371
= 20372 1
+ 20359 20368
+ 20361 20371
= 20375 20362
= 20371 1
+ 7270 2083
* 127 51
+ 20379 6730
= 20380 20253
refl 20378
law 20382
subst 20381 7270 17 7271 20383
* 127 319
+ 20379 341
= 20385 20386
* 142 8
+ 1861 1428
= 20388 20389
all 20390
spec 74 17 3123
spec 20391 51 20392
spec 20387 127 20393
subst 20377 20378 20184 20384 20394
refl 20374
law 20396
subst 20376 20368 20184 20395 20397
+ 1 20371
= 20372 20399
= 20370 1
* 6728 51
* 6728 127
+ 20402 20403
* 6731 51
* 6731 142
+ 20405 20406
= 20407 1
+ 6728 20403
+ 6731 20406
= 20410 20230
= 20406 1
* 2083 127
* 1 20413
* 6730 142
* 5 20415
= 20416 59
spec 7748 127 7749
refl 20414
law 20419
subst 20417 20413 20182 20418 20420
* 6731 1
* 5 7746
= 20422 20423
spec 85 2083 6739
spec 20424 127 20425
subst 20412 20414 20183 20421 20426
refl 20409
law 20428
subst 20411 20403 20183 20427 20429
+ 1 20406
= 20407 20431
spec 53 6728 3123
refl 20404
law 20434
subst 20432 20402 6728 20433 20435
subst 20408 20409 20359 20430 20436
* 6731 319
+ 20405 20422
= 20438 20439
* 20291 8
* 20291 5
* 20291 1
+ 20442 20443
= 20441 20444
all 20445
spec 74 6728 3123
spec 20446 51 20447
spec 20440 127 20448
subst 20401 20404 20359 20437 20449
refl 20369
law 20451
subst 20400 20367 20359 20450 20452
subst 20373 20374 20360 20398 20453
* 20336 1
+ 20422 341
= 20455 20456
* 20292 1
+ 20443 59
= 20458 20459
all 20460
spec 80 6728 3123
spec 20461 17 20462
spec 20457 12394 20463
subst 20358 20369 20360 20454 20464
subst 20358 20360 20197 20366 20465
refl 20355
law 20467
subst 20357 20349 20197 20466 20468
+ 1 20352
= 20353 20470
= 20351 1
* 64 51
* 64 127
+ 20473 20474
* 6735 51
* 6735 142
+ 20476 20477
= 20478 1
+ 64 20474
+ 6735 20477
= 20481 20216
spec 6738 127 6740
refl 20480
law 20484
subst 20482 20474 6719 20483 20485
+ 1 20477
= 20478 20487
spec 53 64 3123
refl 20475
law 20490
subst 20488 20473 64 20489 20491
subst 20479 20480 20340 20486 20492
* 6735 319
+ 20476 6736
= 20494 20495
* 2083 8
* 2083 5
+ 20498 7714
= 20497 20499
all 20500
spec 74 64 3123
spec 20501 51 20502
spec 20496 127 20503
subst 20472 20475 20340 20493 20504
refl 20350
law 20506
subst 20471 20348 20340 20505 20507
subst 20354 20355 20341 20469 20508
* 20337 1
+ 6736 20455
= 20510 20511
* 20247 1
+ 7714 59
= 20513 20514
all 20515
spec 80 64 3123
spec 20516 20333 20517
spec 20512 12394 20518
subst 20339 20350 20341 20509 20519
subst 20339 20341 20199 20347 20520
* 20334 386
* 20337 648
= 20523 20510
refl 20522
law 20525
subst 20524 386 12394 12435 20526
* 1 648
= 20192 20528
= 20191 1
+ 64 6728
+ 20531 17
+ 6735 6731
+ 20533 1
+ 6735 20230
= 20534 20535
spec 20326 6728 20327
spec 20536 17 20537
= 20191 4666
= 20190 1
* 1 20240
* 5 25
+ 6735 59
= 20542 20543
spec 73 5 19687
spec 20544 2083 20545
= 20190 59
= 1956 1
= 1956 42
refl 532
law 20550
subst 20549 436 2083 6773 20551
subst 20548 20247 20240 20256 20552
refl 535
law 20554
subst 20547 532 20240 20553 20555
subst 20540 20541 20531 20546 20556
refl 536
law 20558
subst 20539 535 20531 20557 20559
subst 20530 20532 20334 20538 20560
refl 537
law 20562
subst 20529 536 20334 20561 20563
subst 20332 20522 20335 20527 20564
subst 20332 20335 20199 20521 20565
refl 538
law 20567
subst 20331 537 20199 20566 20568
subst 20195 20200 20189 20330 20569
subst 20194 538 20189 20570 20568
+ 20183 20240
+ 6728 20572
+ 6719 20573
+ 64 20574
+ 17 20575
+ 17 6730
+ 20204 20577
+ 6731 20578
+ 20201 20579
+ 6735 20580
+ 127 20581
= 20582 1
+ 17 20574
+ 64 20584
+ 127 20580
+ 6735 20586
= 20587 20216
= 20586 1
+ 17 20573
+ 6719 20590
+ 127 20579
+ 20201 20592
= 20593 20223
= 20592 1
+ 17 20572
+ 6728 20596
+ 127 20578
+ 6731 20598
= 20599 20230
= 20598 1
+ 20183 20241
+ 127 20577
+ 20204 20603
= 20604 20237
refl 20602
law 20606
subst 20605 20241 20185 20246 20607
+ 127 20237
+ 20204 128
= 20609 20610
spec 14919 20183 14920
spec 20611 20240 20612
subst 20601 20602 20186 20608 20613
refl 20597
law 20615
subst 20600 20596 20186 20614 20616
+ 127 20230
+ 6731 128
= 20618 20619
spec 14919 6728 14920
spec 20620 20572 20621
subst 20595 20597 20187 20617 20622
refl 20591
law 20624
subst 20594 20590 20187 20623 20625
+ 127 20223
+ 20201 128
= 20627 20628
spec 14919 6719 14920
spec 20629 20573 20630
subst 20589 20591 20188 20626 20631
refl 20585
law 20633
subst 20588 20584 20188 20632 20634
+ 127 20216
+ 6735 128
= 20636 20637
spec 14919 64 14920
spec 20638 20574 20639
subst 20583 20585 20189 20635 20640
= 20179 128
= 20178 1
+ 1 1058
+ 51 20644
* 20645 20240
+ 5 6778
+ 51 20647
* 20648 20577
= 20649 1
+ 6719 20359
+ 64 20651
+ 20240 20652
+ 20201 20361
+ 6735 20654
+ 20577 20655
= 20656 1
+ 20183 2083
+ 6728 20658
+ 6719 20659
+ 64 20660
+ 5 20661
+ 20204 6730
+ 6731 20663
+ 20201 20664
+ 6735 20665
+ 17 20666
= 20667 1
+ 5 20660
+ 64 20669
+ 17 20665
+ 6735 20671
= 20672 20216
= 20671 1
+ 5 20659
+ 6719 20675
+ 17 20664
+ 20201 20677
= 20678 20223
= 20677 1
+ 5 20658
+ 6728 20681
+ 17 20663
+ 6731 20683
= 20684 20230
+ 17 20237
+ 20204 25
= 20686 20687
spec 19826 20183 19827
spec 20688 2083 20689
refl 20682
law 20691
subst 20685 20681 20572 20690 20692
+ 17 20230
+ 6731 25
= 20694 20695
spec 19826 6728 19827
spec 20696 20658 20697
subst 20680 20682 20573 20693 20698
refl 20676
law 20700
subst 20679 20675 20573 20699 20701
+ 17 20223
+ 20201 25
= 20703 20704
spec 19826 6719 19827
spec 20705 20659 20706
subst 20674 20676 20574 20702 20707
refl 20670
law 20709
subst 20673 20669 20574 20708 20710
+ 17 20216
+ 6735 25
= 20712 20713
spec 19826 64 19827
spec 20714 20660 20715
subst 20668 20670 20575 20711 20716
+ 2083 20652
+ 5 20718
+ 6730 20655
+ 17 20720
= 20721 25
= 20720 1
+ 2083 20651
+ 64 20724
+ 6730 20654
+ 6735 20726
= 20727 20216
= 20726 1
+ 2083 20359
+ 6719 20730
+ 6730 20361
+ 20201 20732
= 20733 20223
= 20732 1
+ 2083 20183
+ 6728 20736
+ 6730 20204
+ 6731 20738
= 20739 20230
spec 20254 20183 20255
refl 20737
law 20742
subst 20740 20736 20658 20741 20743
+ 6730 20230
+ 6731 20252
= 20745 20746
+ 3362 8
+ 3362 1
+ 5 20749
= 20748 20750
all 20751
spec 34 2083 3123
spec 20752 6728 20753
spec 20747 20183 20754
subst 20735 20737 20659 20744 20755
refl 20731
law 20757
subst 20734 20730 20659 20756 20758
+ 6730 20223
+ 20201 20252
= 20760 20761
spec 20752 6719 20753
spec 20762 20359 20763
subst 20729 20731 20660 20759 20764
refl 20725
law 20766
subst 20728 20724 20660 20765 20767
+ 6730 20216
+ 6735 20252
= 20769 20770
spec 20752 64 20753
spec 20771 20651 20772
subst 20723 20725 20661 20768 20773
refl 20719
law 20775
subst 20722 20718 20661 20774 20776
+ 20577 1
+ 17 20252
= 20778 20779
spec 19544 2083 19545
spec 20780 20652 20781
subst 20657 20719 20662 20777 20782
subst 20657 20662 20575 20717 20783
* 51 20240
* 20644 20240
+ 20785 20786
* 51 20577
* 20647 20577
+ 20788 20789
= 20790 1
+ 20240 20786
+ 20577 20789
= 20793 20778
= 20789 1
+ 6719 20183
+ 20531 20796
+ 20201 20204
+ 20533 20798
= 20799 1
+ 6728 20796
+ 64 20801
+ 6731 20798
+ 6735 20803
= 20804 20216
+ 6731 20223
+ 20201 20230
= 20806 20807
+ 20291 1
+ 5 20809
= 20294 20810
all 20811
spec 34 6728 3123
spec 20812 6719 20813
spec 20808 20183 20814
refl 20802
law 20816
subst 20805 20801 20651 20815 20817
spec 20536 20796 20537
subst 20800 20802 20652 20818 20819
* 1058 20240
+ 20541 20821
* 5 20577
* 6778 20577
+ 20823 20824
= 20825 1
+ 20531 20821
+ 20533 20824
= 20828 20534
= 20824 1
* 1058 5
* 1058 2083
+ 20831 20832
* 6778 17
* 6778 6730
+ 20834 20835
= 20836 1
+ 6719 20832
+ 20201 20835
= 20839 20223
= 20835 1
* 127 2083
* 1 20842
* 142 6730
* 5 20844
= 20845 59
= 20844 1
* 436 127
* 1955 142
= 20849 5260
refl 20848
law 20851
subst 20850 436 2083 6773 20852
= 1 20849
* 142 341
= 7695 20855
spec 6798 17 6799
spec 20856 127 20857
subst 20854 20848 20842 20858 20852
subst 20847 20848 20413 20853 20859
subst 20847 20413 20182 20418 20860
refl 20843
law 20862
subst 20846 20842 20182 20861 20863
spec 6781 2083 6782
subst 20841 20843 20183 20864 20865
refl 20838
law 20867
subst 20840 20832 20183 20866 20868
+ 1 20835
= 20836 20870
= 20834 1
* 5 161
= 20873 59
refl 5678
law 20875
subst 20874 163 2487 12258 20876
spec 6781 5 6782
subst 20872 5678 6719 20877 20878
refl 20833
law 20880
subst 20871 20831 6719 20879 20881
subst 20837 20838 20796 20869 20882
* 6778 25
+ 20834 6779
= 20884 20885
* 2073 8
* 2073 5
* 2073 1
+ 20888 20889
= 20887 20890
all 20891
spec 74 1058 3123
spec 20892 5 20893
spec 20886 2083 20894
subst 20830 20833 20796 20883 20895
refl 20827
law 20897
subst 20829 20821 20796 20896 20898
+ 1 20824
= 20825 20900
refl 20822
law 20902
subst 20901 20541 20531 20546 20903
subst 20826 20827 20797 20899 20904
* 20647 1
+ 59 6779
= 20906 20907
spec 79 1058 19713
spec 20908 20240 20909
subst 20795 20822 20797 20905 20910
subst 20795 20797 20652 20820 20911
refl 20792
law 20913
subst 20794 20786 20652 20912 20914
+ 1 20789
= 20790 20916
= 20788 1
* 51 2083
+ 248 20919
* 51 6730
+ 11564 20921
= 20922 1
+ 5 20919
+ 17 20921
= 20925 25
spec 56 2083 3123
refl 20924
law 20928
subst 20926 20919 2083 20927 20929
+ 1 20921
= 20922 20931
refl 20920
law 20933
subst 20932 248 5 12409 20934
subst 20923 20924 20240 20930 20935
* 51 25
+ 11564 55
= 20937 20938
* 51 8
+ 248 55
= 20940 20941
all 20942
spec 74 51 3123
spec 20943 5 20944
spec 20939 2083 20945
subst 20918 20920 20240 20936 20946
refl 20787
law 20948
subst 20917 20785 20240 20947 20949
subst 20791 20792 20653 20915 20950
* 20648 1
+ 55 20906
= 20952 20953
spec 3395 20644 3396
spec 20954 20240 20955
subst 20650 20787 20653 20951 20956
subst 20650 20653 20575 20784 20957
* 20645 532
* 20648 1956
= 20960 20952
refl 20959
law 20962
subst 20961 532 20240 20553 20963
* 1 1956
= 20178 20965
= 753 1
+ 20644 51
+ 20647 51
= 20969 1
+ 51 1058
+ 1 20971
+ 5 319
+ 51 8
= 20973 20974
spec 34 1 3123
spec 33 51 20976
spec 20975 1058 20977
+ 1058 51
+ 1 20979
+ 6778 51
+ 5 20981
= 20982 8
+ 6778 1
+ 1 6778
= 20984 20985
spec 15 1058 3123
spec 20986 51 20987
refl 20980
law 20989
subst 20983 20979 20971 20988 20990
+ 20647 1
+ 5 20984
= 20992 20993
spec 22 1058 19586
spec 20994 51 20995
subst 20970 20980 20972 20991 20996
subst 20970 20972 20645 20978 20997
s 20644
= 1 20969
+ 20644 0
s 21001
+ 20647 0
s 21003
= 21004 208
add0 20644
law 21006
refl 21002
law 21008
subst 21005 21001 20644 21007 21009
addS 20644 0
law 21011
subst 20970 21002 20999 21010 21012
refl 20968
law 21014
subst 21000 20968 20999 21013 21015
= 753 208
= 655 1
* 12394 1
* 3367 5
= 21020 1
+ 55 341
+ 248 1861
= 21023 1
+ 1 341
+ 5 1861
= 21026 8
refl 21025
law 21028
subst 21027 341 1058 6787 21029
+ 1 1861
= 21023 21031
refl 21022
law 21033
subst 21032 55 1 11510 21034
subst 21024 21025 20644 21030 21035
spec 12416 1 12417
subst 21021 21022 20644 21036 21037
= 655 64
refl 391
law 21040
subst 21039 386 12394 12435 21041
subst 21018 21019 20644 21038 21042
refl 531
law 21044
subst 21017 391 20644 21043 21045
subst 20967 20999 20968 21016 21046
subst 20967 20968 20645 20998 21047
refl 533
law 21049
subst 20966 531 20645 21048 21050
subst 20643 20959 20646 20964 21051
subst 20643 20646 20575 20958 21052
refl 534
law 21054
subst 20642 533 20575 21053 21055
subst 20180 20576 20189 20641 21056
subst 20180 20189 538 20571 21057
gen 21058
gen 21059
gen 21060
gen 21061
mp 543 20177 21062
intro 21063
imp 510 19026
all 21065
imp 21066 89
all 21067
imp 21068 89
imp 219 21069
all 21070
spec 21070 1 3123
mp 107 21072 11700
intro 21073
imp 390 19026
all 21075
imp 21076 89
all 21077
imp 21078 89
imp 466 21079
imp 21070 21080
all 21081
imp 11421 521
all 21083
imp 21084 89
all 21085
imp 21086 89
imp 112 21087
ind 21070
s 8842
* 21090 1
* 268 0
s 21092
= 21091 21093
imp 21094 89
all 21095
imp 21096 89
imp 11421 21097
all 21098
spec 21085 0 3123
mp 21099 21100 11436
intro 21101
intro 21102
mp 21088 21089 21103
spec 18257 5 18258
mp 117 21105 18260
mp 466 21106 3123
mp 219 3123 21107
* 17751 17
s 21109
= 19036 21110
imp 21111 89
all 21112
imp 21113 89
imp 7896 21114
all 21115
imp 21116 89
all 21117
imp 21118 89
* 471 5
= 21120 19221
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
all 21125
* 601 5
= 21127 19232
imp 21128 89
all 21129
imp 21130 89
imp 21131 89
all 21132
imp 21133 89
imp 1923 21134
imp 19168 21135
imp 17750 21136
imp 7966 21137
imp 8832 2922
imp 332 21139
all 21140
* 772 5
s 19257
= 21142 21143
imp 21144 89
all 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 466 21150
imp 7883 21151
imp 21141 21152
imp 7995 21153
all 21154
imp 451 2168
imp 332 21156
all 21157
* 805 5
* 17065 1
s 21160
= 21159 21161
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
imp 466 21168
imp 462 21169
imp 21158 21170
imp 4346 21171
all 21172
all 21173
spec 487 127 3123
spec 21174 17 21175
spec 21155 17 21176
spec 21138 5 21177
mp 447 21178 3123
mp 458 21179 3123
spec 107 17 3123
mp 7781 21180 21181
mp 827 21182 3123
* 19362 17
s 21184
= 19390 21185
imp 21186 89
all 21187
imp 21188 89
imp 11029 21189
all 21190
imp 21191 89
all 21192
imp 21193 89
= 7 876
imp 21195 89
all 21196
imp 21197 89
* 18008 1
* 18039 17
s 21200
= 21199 21201
imp 21202 89
all 21203
imp 21204 89
imp 21198 21205
all 21206
imp 21207 89
all 21208
imp 21209 89
* 142 21185
+ 21211 17
* 19362 21212
s 21213
= 19390 21214
imp 21215 89
all 21216
imp 21217 89
imp 11029 21218
all 21219
* 17 19221
+ 21221 1
spec 21208 21222 3123
* 805 1
= 21224 5
imp 21225 89
all 21226
imp 21227 89
s 19465
* 19085 21229
* 127 21229
+ 21231 5
* 17751 21232
s 21233
= 1 21214
* 19362 1
s 21236
* 142 21237
+ 21238 1
* 19362 21239
s 21240
* 19364 21237
= 21241 21242
* 18039 1
s 21244
* 5 21245
+ 21246 1
* 18039 21247
s 21248
* 18039 5
s 21250
* 21251 21245
= 21249 21252
all 21253
spec 498 17751 3123
spec 21254 127 21255
spec 21243 5 21256
refl 21234
law 21258
subst 21235 21234 21230 21257 21259
imp 4572 89
* 19364 21185
= 19390 21262
imp 21263 89
all 21264
imp 21265 89
* 18039 282
s 21267
= 21224 21268
imp 21269 89
all 21270
imp 21271 89
* 21268 5
= 21224 21273
imp 21274 89
all 21275
imp 21276 89
imp 21272 21277
= 19314 17
imp 21279 89
all 21280
imp 21281 89
= 19314 69
imp 21283 89
all 21284
imp 21285 89
imp 21282 21286
all 21287
* 208 599
s 21289
spec 352 21290 3123
spec 21288 19085 21291
spec 21278 21229 21292
= 21199 21268
imp 21294 89
all 21295
imp 21296 89
imp 8360 21297
spec 21298 1 3123
spec 224 142 18980
spec 354 142 7897
mp 11029 21301 3123
mp 12870 21300 21302
mp 21261 21303 3123
mp 1964 21299 21304
mp 19394 21293 21305
mp 21266 3123 21306
intro 21307
* 18039 127
s 21309
* 21268 21310
= 21199 21311
imp 21312 89
all 21313
imp 21314 89
subst 5233 1 142 3123 5253
* 876 777
s 21317
* 21318 1
= 21319 5
imp 21320 89
all 21321
imp 21322 89
* 21229 19085
= 1 21262
* 19364 1
* 1 19364
= 21326 21327
spec 66 19085 3123
spec 21328 21229 21329
refl 21230
law 21331
subst 21325 21230 21324 21330 21332
* 17035 1
= 21334 21185
imp 21335 89
all 21336
imp 21337 89
= 21319 21310
imp 21339 89
all 21340
imp 21341 89
* 21310 5
= 21319 21343
imp 21344 89
all 21345
imp 21346 89
imp 21342 21347
* 1296 810
s 21349
* 21350 1
= 21351 17
imp 21352 89
all 21353
imp 21354 89
= 21351 69
imp 21356 89
all 21357
imp 21358 89
imp 21355 21359
all 21360
spec 352 17006 3123
spec 21361 21229 21362
spec 21348 19085 21363
* 17006 17
= 21365 21229
spec 21336 17 3123
mp 21366 21367 3123
intro 21368
mp 21338 21364 21369
subst 21323 21324 21230 21333 21370
subst 21315 142 1 21316 21371
mp 21266 3123 21372
intro 21373
mp 21261 21308 21374
intro 21375
dne 21376
subst 21228 21230 21234 21260 21377
intro 21378
gen 21379
mp 21220 21223 21380
intro 21381
mp 21210 3123 21382
intro 21383
gen 21384
mp 21123 3123 21385
intro 21386
dne 21387
mp 21194 3123 21388
intro 21389
gen 21390
mp 21126 21183 21391
intro 21392
dne 21393
mp 21119 3123 21394
intro 21395
gen 21396
mp 21068 21108 21397
intro 21398
dne 21399
intro 21400
intro 21401
gen 21402
mp 21082 21104 21403
mp 21071 21074 21404
intro 21405
intro 21406
gen 21407
gen 21408
mp 530 21064 21409
intro 21410
* 17 12214
+ 21412 5
* 127 21413
s 21414
= 21415 1
* 17 17
* 5 21417
* 1 21418
+ 1379 6735
+ 21419 21420
+ 51 21421
s 436
* 21423 12214
= 1 21424
= 21424 1
+ 51 6735
+ 51 1379
* 21427 21428
+ 51 2083
* 21430 12248
= 21431 1
+ 21419 6735
+ 21428 21433
* 5 20182
+ 21435 2083
+ 12248 21436
= 21437 1
+ 1379 21433
+ 51 21439
+ 2487 21436
+ 51 21441
= 21442 319
+ 21435 1
+ 2487 21444
+ 2487 1
+ 21435 21446
= 21445 21447
+ 2078 8
+ 5 12252
= 21449 21450
all 21451
spec 34 1379 3123
spec 21452 21419 21453
spec 21448 6735 21454
refl 21440
law 21456
subst 21443 21439 21421 21455 21457
+ 12248 1
+ 51 21446
= 21459 21460
+ 3391 1
= 21462 20974
all 21463
spec 23 51 3123
spec 21464 1379 21465
spec 21461 21433 21466
subst 21438 21440 21422 21458 21467
* 51 21428
* 6735 21428
+ 21469 21470
* 51 12248
* 2083 12248
+ 21472 21473
= 21474 1
+ 21428 21470
+ 12248 21473
= 21477 21459
= 21473 1
+ 6735 21419
+ 2083 1
+ 1 2083
= 21481 21482
spec 15 6735 3123
spec 21483 21419 21484
* 6735 1379
+ 20476 21486
* 2083 51
* 2083 2487
+ 21488 21489
= 21490 1
+ 6735 21486
+ 2083 21489
= 21493 21481
= 21489 1
* 1 21417
* 5 21496
* 5 20181
* 17 21498
= 21499 1
* 64 21417
spec 6738 21417 6740
* 59 21417
* 69 20181
* 1 20181
= 21504 21505
refl 21503
law 21507
subst 21506 59 64 6748 21508
= 1 21504
spec 84 21417 6758
subst 21510 21503 21497 21511 21508
subst 21500 21503 21501 21509 21512
subst 21500 21501 21419 21502 21513
* 17 1379
* 5 21515
* 127 2487
* 17 21517
= 21518 70
= 21517 1
* 1379 17
spec 7723 17 7724
* 70 17
* 163 127
= 21524 1058
refl 21523
law 21526
subst 21525 70 1379 7357 21527
= 1 21524
spec 6755 17 7735
subst 21529 21523 21515 21530 21527
subst 21520 21523 21521 21528 21531
subst 21520 21521 21496 21522 21532
refl 21516
law 21534
subst 21519 21515 21496 21533 21535
spec 9765 1379 9766
subst 21495 21516 21497 21536 21537
subst 21495 21497 21419 21514 21538
refl 21492
law 21540
subst 21494 21486 21419 21539 21541
+ 1 21489
= 21490 21543
spec 53 6735 3123
refl 21487
law 21546
subst 21544 20476 6735 21545 21547
subst 21491 21492 21480 21542 21548
* 2083 319
+ 21488 7714
= 21550 21551
* 6730 8
+ 7715 7746
= 21553 21554
all 21555
spec 74 6735 3123
spec 21556 51 21557
spec 21552 1379 21558
subst 21479 21487 21480 21549 21559
subst 21479 21480 21433 21485 21560
refl 21476
law 21562
subst 21478 21470 21433 21561 21563
+ 1 21473
= 21474 21565
= 21472 1
* 51 51
* 51 1379
+ 21568 21569
* 51 2487
+ 21568 21571
= 21572 1
+ 51 21569
+ 51 21571
= 21575 319
spec 56 1379 3123
refl 21574
law 21578
subst 21576 21569 1379 21577 21579
+ 1 21571
= 21572 21581
spec 56 51 3123
refl 21570
law 21584
subst 21582 21568 51 21583 21585
subst 21573 21574 21428 21580 21586
* 51 319
+ 21568 55
= 21588 21589
spec 20943 51 20944
spec 21590 1379 21591
subst 21567 21570 21428 21587 21592
refl 21471
law 21594
subst 21566 21469 21428 21593 21595
subst 21475 21476 21434 21564 21596
* 21430 1
+ 55 7714
= 21598 21599
spec 3395 6735 3396
spec 21600 21428 21601
subst 21432 21471 21434 21597 21602
subst 21432 21434 21422 21468 21603
* 21427 489
* 21430 12214
= 21606 21598
= 12214 1
+ 1379 51
+ 1 2487
= 21446 21610
spec 15 1379 3123
spec 21611 51 21612
s 1379
= 1 12251
= 12251 1
+ 1379 0
s 21617
= 12269 208
add0 1379
law 21620
refl 21618
law 21622
subst 21619 21617 1379 21621 21623
addS 1379 0
law 21625
subst 21616 21618 21614 21624 21626
refl 21609
law 21628
subst 21615 21609 21614 21627 21629
= 12214 208
refl 489
law 21632
subst 21631 70 1379 7357 21633
subst 21608 21614 21609 21630 21634
subst 21608 21609 21428 21613 21635
refl 21605
law 21637
subst 21607 489 21428 21636 21638
* 1 12214
= 21424 21640
= 21423 1
+ 6735 51
spec 21483 51 21484
s 6735
+ 2083 51
= 1 21646
= 21646 1
+ 6735 0
s 21649
+ 2083 0
s 21651
= 21652 208
add0 6735
law 21654
refl 21650
law 21656
subst 21653 21649 6735 21655 21657
addS 6735 0
law 21659
subst 21648 21650 21645 21658 21660
refl 21643
law 21662
subst 21647 21643 21645 21661 21663
= 21423 208
refl 494
law 21666
subst 21665 69 6735 7238 21667
subst 21642 21645 21643 21664 21668
subst 21642 21643 21427 21644 21669
refl 495
law 21671
subst 21641 494 21427 21670 21672
subst 21426 21605 21429 21639 21673
subst 21426 21429 21422 21604 21674
subst 21425 495 21422 21675 21672
+ 21421 51
+ 2487 2083
+ 21435 21678
+ 21679 51
= 21680 1
+ 51 21420
+ 21419 21682
+ 21435 319
+ 51 21444
= 21684 21685
* 17 20203
+ 21687 8
+ 21687 1
+ 5 21689
= 21688 21690
all 21691
spec 34 21419 3123
spec 21692 51 21693
spec 21686 21420 21694
+ 21420 51
+ 21419 21696
+ 21678 51
+ 21435 21698
= 21699 21444
= 21698 1
+ 1379 21427
+ 2487 319
= 21703 21460
spec 21452 51 21453
spec 21704 6735 21705
+ 1379 21643
+ 2487 21646
= 21708 21446
refl 21707
law 21710
subst 21709 21643 21427 21644 21711
+ 21678 1
+ 2487 21481
= 21713 21714
+ 2078 5
+ 21716 1
= 21717 21449
all 21718
spec 23 1379 3123
spec 21719 6735 21720
spec 21715 51 21721
subst 21701 21707 21702 21712 21722
subst 21701 21702 21682 21706 21723
refl 21697
law 21725
subst 21700 21696 21682 21724 21726
+ 21679 1
+ 21435 21713
= 21728 21729
+ 21687 5
+ 21731 1
= 21732 21688
all 21733
spec 23 21419 3123
spec 21734 21420 21735
spec 21730 51 21736
subst 21681 21697 21683 21727 21737
subst 21681 21683 21422 21695 21738
s 21421
= 1 21680
+ 21421 0
s 21742
+ 21679 0
s 21744
= 21745 208
add0 21421
law 21747
refl 21743
law 21749
subst 21746 21742 21421 21748 21750
addS 21421 0
law 21752
subst 21681 21743 21740 21751 21753
refl 21677
law 21755
subst 21741 21677 21740 21754 21756
= 21415 208
= 21414 1
* 1 6735
+ 21760 5
+ 1 21761
* 17 21762
+ 6725 17
+ 5 21764
* 127 21765
= 21766 1
* 17 21761
+ 70 21768
* 127 21764
+ 163 21770
= 21771 1
+ 1379 21768
+ 2487 21770
= 21774 21446
= 21770 1
* 17 21760
+ 21777 69
* 127 6725
+ 21779 436
= 21780 1
+ 21419 69
+ 21435 436
= 21783 21444
refl 21782
law 21785
subst 21784 69 6735 7238 21786
+ 1 436
= 21780 21788
= 21779 1
* 17 6735
* 1 21791
* 5 20842
= 21793 59
= 20842 1
* 6735 17
spec 9765 17 9766
* 69 17
= 20848 1058
refl 21798
law 21800
subst 21799 69 6735 7238 21801
= 1 20848
spec 9775 17 9776
subst 21803 21798 21791 21804 21801
subst 21795 21798 21796 21802 21805
subst 21795 21796 21418 21797 21806
refl 21792
law 21808
subst 21794 21791 21418 21807 21809
* 1379 6735
spec 7723 6735 7724
* 70 6735
* 163 2083
= 21814 6728
refl 21813
law 21816
subst 21815 70 1379 7357 21817
= 1 21814
spec 6755 6735 7735
subst 21819 21813 21777 21820 21817
subst 21790 21813 21811 21818 21821
subst 21790 21811 21792 21812 21822
subst 21790 21792 21419 21810 21823
refl 21778
law 21825
subst 21789 21777 21419 21824 21826
subst 21781 21782 21433 21787 21827
+ 6725 1
* 127 21829
+ 21779 341
= 21830 21831
spec 20391 21760 20392
spec 21832 5 21833
subst 21776 21778 21433 21828 21834
refl 21773
law 21836
subst 21775 21768 21433 21835 21837
+ 1 21770
= 21771 21839
refl 21769
law 21841
subst 21840 70 1379 7357 21842
subst 21772 21773 21439 21838 21843
spec 20391 1 20392
spec 19650 21761 21845
subst 21767 21769 21439 21844 21846
subst 21767 21439 21421 21455 21847
= 21414 341
= 21413 1
+ 21761 1
+ 21764 5
= 21852 1
+ 21760 13
+ 6725 8
+ 5 21829
= 21855 21856
* 17 6730
+ 21858 8
+ 21858 1
+ 5 21860
= 21859 21861
all 21862
spec 34 21760 3123
spec 21863 1 21864
spec 21857 5 21865
+ 21760 8
+ 6725 18
= 21868 21829
refl 21867
law 21870
subst 21869 8 13 10476 21871
+ 21764 1
+ 6725 25
= 21873 21874
+ 21858 5
+ 21876 1
= 21877 21859
all 21878
spec 23 21760 3123
spec 21879 5 21880
spec 21875 1 21881
subst 21853 21867 21854 21872 21882
subst 21853 21854 21762 21866 21883
= 21413 13
= 21412 1
* 5 21428
* 17 12248
= 21888 1
+ 5 21760
spec 8432 21760 8433
* 5 1379
+ 19635 21892
* 17 2487
+ 7270 21894
= 21895 1
+ 5 21892
+ 17 21894
= 21898 25
= 21894 1
* 64 17
spec 6738 17 6740
* 59 17
* 69 127
= 21904 1058
refl 21903
law 21906
subst 21905 59 64 6748 21907
= 1 21904
spec 84 17 6758
subst 21909 21903 21892 21910 21907
subst 21900 21903 21901 21908 21911
subst 21900 21901 21760 21902 21912
refl 21897
law 21914
subst 21899 21892 21760 21913 21915
+ 1 21894
= 21895 21917
refl 21893
law 21919
subst 21918 19635 5 14656 21920
subst 21896 21897 21890 21916 21921
spec 19666 1379 19667
subst 21889 21893 21890 21922 21923
subst 21889 21890 21761 21891 21924
= 21412 70
refl 490
law 21927
subst 21926 489 21428 21636 21928
subst 21886 21887 21761 21925 21929
refl 491
law 21931
subst 21885 490 21761 21930 21932
subst 21850 21851 21762 21884 21933
refl 492
law 21935
subst 21849 491 21762 21934 21936
subst 21759 21763 21421 21848 21937
refl 493
law 21939
subst 21758 492 21421 21938 21940
subst 21416 21740 21677 21757 21941
subst 21416 21677 21422 21739 21942
subst 21416 21422 495 21676 21943
gen 21944
gen 21945
gen 21946
mp 499 21411 21947
intro 21948
* 16390 5
* 17006 1
s 21951
= 21950 21952
imp 21953 89
all 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
= 58 282
imp 21960 89
all 21961
spec 17749 208 3123
spec 323 1 3123
mp 323 21963 21964
= 128 142
imp 21966 89
all 21967
imp 21968 89
spec 7904 127 7917
+ 208 5
= 21971 17
spec 508 5 3123
+ 6 17
= 21974 1
+ 51 13
+ 183 5
= 1 21977
= 21977 1
+ 4658 5
= 21980 1
+ 51 18
= 21982 319
refl 20974
law 21984
subst 21983 8 13 10476 21985
+ 4658 1
+ 51 25
= 21987 21988
spec 21464 5 21465
spec 21989 1 21990
subst 21981 20974 21976 21986 21991
= 21977 13
= 183 1
spec 8432 51 8433
= 1 4665
= 4665 1
= 4674 208
refl 11595
law 21999
subst 21998 9550 5 9552 22000
addS 5 0
law 22002
subst 21997 11595 6 22001 22003
refl 11590
law 22005
subst 21996 11590 6 22004 22006
subst 21994 11590 3391 21995 22007
refl 7
law 22009
subst 21993 6 3391 22008 22010
subst 21979 21462 21976 21992 22011
subst 21978 7 21976 22012 22010
+ 319 5
spec 21464 1 21465
spec 21463 5 22015
= 21974 42
refl 21971
law 22018
subst 22017 208 319 11615 22019
subst 21975 22014 21976 22016 22020
subst 21975 21976 7 22013 22021
subst 21975 7 17 3123 22022
mp 21972 21973 22023
intro 22024
mp 510 21970 22025
mp 21969 22026 3123
mp 1923 21965 22027
* 17890 5
s 21334
= 22029 22030
imp 22031 89
all 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
* 16390 1
* 16389 16389
* 16389 22039
s 22040
= 22038 22041
imp 22042 89
all 22043
= 319 16389
imp 22045 89
all 22046
imp 22047 89
spec 434 467 3123
= 319 655
imp 22050 89
all 22051
imp 22052 89
imp 332 22053
imp 8772 22054
spec 339 183 3123
spec 22055 282 22056
mp 8768 22057 19199
mp 7995 22058 3123
mp 22048 22049 22059
* 650 777
s 22061
* 22062 5
s 21319
= 22063 22064
imp 22065 89
all 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
* 648 17889
* 12175 22072
+ 22073 5
* 17890 22074
= 22075 22030
imp 22076 89
all 22077
imp 22078 89
* 386 16389
* 8868 22080
+ 22081 1
spec 22069 22082 3123
* 16390 22082
* 17006 22081
s 22085
= 22084 22086
spec 22077 22081 3123
= 22075 1
* 16390 22081
+ 22090 22038
* 17890 22073
+ 22092 22029
= 22093 1
+ 22090 22041
* 17889 17889
* 17889 22096
s 22097
+ 22092 22098
= 22099 1
* 600 22081
s 22101
+ 22090 22102
* 16944 22073
s 22104
+ 22092 22105
= 22106 1
+ 16390 600
* 22108 22081
s 22109
+ 17890 16944
* 22111 22073
s 22112
* 1 22073
s 22114
= 22113 22115
= 1 17035
= 17035 1
+ 386 183
* 22119 599
s 22120
+ 648 386
* 22122 606
s 22123
= 22124 1
+ 16389 600
s 22126
= 1 22111
+ 17890 1
+ 17889 1
s 22130
= 22129 22131
spec 11 16389 3123
spec 22132 600 22133
refl 22108
law 22135
subst 22128 22108 22127 22134 22136
= 22124 208
* 22122 1
+ 658 391
= 22139 22140
+ 650 5
* 22142 1
+ 18477 59
= 22143 22144
all 22145
spec 80 386 3123
spec 22146 183 22147
spec 22141 599 22148
refl 22121
law 22150
subst 22138 22120 22126 22149 22151
subst 22125 22127 22108 22137 22152
s 9645
= 17035 22154
+ 386 17
s 22156
= 1 22122
addS 386 17
law 22159
refl 22119
law 22161
subst 22158 22119 22157 22160 22162
= 650 208
+ 648 127
= 1 22165
refl 22156
law 22167
subst 22166 22156 142 3123 22168
refl 648
law 22170
subst 22164 142 22156 22169 22171
subst 3403 22157 22119 22163 22172
refl 17006
law 22174
subst 22155 648 22119 22173 22175
subst 22118 22121 22108 22153 22176
subst 22117 17006 22108 22177 22175
refl 22110
law 22179
subst 22116 22108 17006 22178 22180
+ 22090 22101
s 22182
+ 22092 22104
s 22184
= 22185 208
= 1 22112
* 22111 1
* 17890 1
* 16944 1
+ 22189 22190
= 22188 22191
+ 22062 5
* 22193 1
* 22062 1
+ 22195 59
= 22194 22196
all 22197
spec 80 16390 3123
spec 22198 600 22199
spec 22192 22081 22200
refl 22109
law 22202
subst 22187 22109 22182 22201 22203
refl 22183
law 22205
subst 22186 22182 22109 22204 22206
addS 22090 22101
law 22208
subst 22107 22183 22110 22207 22209
subst 22107 22110 22086 22181 22210
+ 22092 208
= 22099 22212
= 1 22104
= 22104 1
* 183 8868
* 599 22080
* 22216 22217
* 606 22072
* 1 22219
= 22220 22097
* 386 12175
= 1 22222
= 22222 1
* 386 8854
* 386 17
* 648 22226
= 22227 658
refl 22225
law 22229
subst 22228 8854 599 3123 22230
+ 6725 2487
+ 6735 22232
+ 5 22233
= 1 22227
= 22227 1
+ 5 6735
* 12394 22237
* 3367 20184
= 22239 1
+ 22237 22232
+ 20184 1
+ 17 21481
= 22242 22243
spec 19544 6735 19545
spec 22244 22232 22245
* 51 22237
* 127 22237
+ 22247 22248
* 51 20184
* 142 20184
+ 22250 22251
= 22252 1
+ 22237 22248
+ 20184 22251
= 22255 22242
= 22251 1
+ 2487 6725
spec 12254 6725 12255
* 127 6735
+ 163 22260
* 142 2083
+ 161 22262
= 22263 1
+ 2487 22260
+ 2078 22262
= 22266 12252
= 22262 1
* 5 436
* 17 1955
= 22270 70
refl 22269
law 22272
subst 22271 436 2083 6773 22273
* 2487 17
spec 6811 17 6812
* 163 17
* 161 127
= 22278 1058
refl 22277
law 22280
subst 22279 163 2487 12258 22281
= 1 22278
spec 14182 17 14183
subst 22283 22277 22260 22284 22281
subst 22268 22277 22275 22282 22285
subst 22268 22275 22269 22276 22286
subst 22268 22269 6725 22274 22287
refl 22265
law 22289
subst 22267 22260 6725 22288 22290
+ 1 22262
= 22263 22292
refl 22261
law 22294
subst 22293 163 2487 12258 22295
subst 22264 22265 22258 22291 22296
* 142 25
+ 161 1428
= 22298 22299
* 282 8
+ 1829 1283
= 22301 22302
all 22303
spec 74 127 3123
spec 22304 5 22305
spec 22300 6735 22306
subst 22257 22261 22258 22297 22307
subst 22257 22258 22232 22259 22308
refl 22254
law 22310
subst 22256 22248 22232 22309 22311
+ 1 22251
= 22252 22313
= 22250 1
* 51 6735
+ 248 22316
+ 11564 20919
= 22318 1
+ 5 22316
+ 17 20919
= 22321 25
spec 56 6735 3123
refl 22320
law 22324
subst 22322 22316 6735 22323 22325
+ 1 20919
= 22318 22327
refl 22317
law 22329
subst 22328 248 5 12409 22330
subst 22319 22320 22237 22326 22331
spec 20939 6735 20945
subst 22315 22317 22237 22332 22333
refl 22249
law 22335
subst 22314 22247 22237 22334 22336
subst 22253 22254 22241 22312 22337
spec 12416 22237 12417
subst 22240 22249 22241 22338 22339
subst 22240 22241 22234 22246 22340
* 12394 8854
* 3367 22226
= 22343 12414
= 22226 1
* 4658 5
* 12394 17
= 22347 1
+ 248 69
+ 11564 436
= 22350 1
+ 5 69
+ 17 436
= 22353 25
refl 22352
law 22355
subst 22354 69 6735 7238 22356
= 22350 21788
refl 22349
law 22359
subst 22358 248 5 12409 22360
subst 22351 22352 22237 22357 22361
= 21019 21022
spec 3395 17 3396
spec 22363 5 22364
subst 22348 22349 22237 22362 22365
= 22226 1379
refl 8854
law 22368
subst 22367 183 4658 4689 22369
subst 22345 22346 22237 22366 22370
refl 22342
law 22372
subst 22344 8854 22237 22371 22373
* 1 22226
= 22227 22375
subst 22376 386 12394 12435 22230
subst 22236 22342 22238 22374 22377
subst 22236 22238 22234 22341 22378
subst 22235 22225 22234 22379 22230
* 4658 12391
+ 17 2078
* 12394 22382
= 22383 1
+ 6735 6725
+ 12391 22385
+ 2083 21858
+ 22382 22387
= 22388 1
+ 2487 22385
+ 5 22390
+ 2078 22387
+ 17 22392
= 22393 25
= 22392 1
+ 6735 22258
+ 2078 21858
+ 2083 22397
= 22398 21481
refl 22396
law 22400
subst 22399 22258 22232 22259 22401
+ 2078 21481
+ 2083 12252
= 22403 22404
+ 884 8
+ 884 1
+ 5 22407
= 22406 22408
all 22409
spec 34 2487 3123
spec 22410 6735 22411
spec 22405 6725 22412
subst 22395 22396 22233 22402 22413
refl 22391
law 22415
subst 22394 22390 22233 22414 22416
+ 22382 1
+ 17 12252
= 22418 22419
spec 19544 2487 19545
spec 22420 22385 22421
subst 22389 22391 22234 22417 22422
* 51 12391
* 17 12391
+ 22424 22425
* 51 22382
* 127 22382
+ 22427 22428
= 22429 1
+ 12391 22425
+ 22382 22428
= 22432 22418
= 22428 1
+ 69 21894
* 127 2078
+ 436 22436
= 22437 1
+ 6735 21894
+ 2083 22436
= 22440 21481
= 22436 1
* 6735 127
spec 9765 127 9766
* 436 142
= 22445 5260
refl 21904
law 22447
subst 22446 69 6735 7238 22448
= 1 22445
spec 9775 127 9776
subst 22450 21904 21894 22451 22448
subst 22442 21904 22443 22449 22452
subst 22442 22443 6725 22444 22453
refl 22439
law 22455
subst 22441 21894 6725 22454 22456
+ 1 22436
= 22437 22458
refl 22435
law 22460
subst 22459 69 6735 7238 22461
subst 22438 22439 22385 22457 22462
* 127 25
+ 436 341
= 22464 22465
spec 20391 5 20392
spec 22466 2487 22467
subst 22434 22435 22385 22463 22468
refl 22431
law 22470
subst 22433 22425 22385 22469 22471
+ 1 22428
= 22429 22473
= 22427 1
+ 248 21571
* 51 2078
+ 11564 22477
= 22478 1
+ 5 21571
+ 17 22477
= 22481 25
spec 56 2487 3123
refl 22480
law 22484
subst 22482 21571 2487 22483 22485
+ 1 22477
= 22478 22487
refl 22476
law 22489
subst 22488 248 5 12409 22490
subst 22479 22480 12391 22486 22491
spec 20939 2487 20945
subst 22475 22476 12391 22492 22493
refl 22426
law 22495
subst 22474 22424 12391 22494 22496
subst 22430 22431 22386 22472 22497
spec 22363 12391 22364
subst 22384 22426 22386 22498 22499
subst 22384 22386 22234 22423 22500
* 4658 8868
* 12394 12175
= 22503 21019
refl 22502
law 22505
subst 22504 8868 12391 12439 22506
* 1 12175
= 22222 22508
refl 22216
law 22510
subst 22509 183 4658 4689 22511
subst 22224 22502 22381 22507 22512
subst 22224 22381 22234 22501 22513
subst 22224 22234 22225 22380 22514
subst 22224 22225 16389 22231 22515
subst 22223 22216 16389 22516 22511
* 17889 1
= 22518 22097
= 1 22219
= 22219 1
* 599 386
* 22522 16389
* 606 648
* 22524 17889
* 1 17889
= 22525 22526
spec 9646 386 9647
refl 22523
law 22529
subst 22527 22522 16389 22528 22530
= 1 22525
* 22524 1
* 606 658
= 22533 22534
spec 9672 386 9673
spec 22535 16389 22536
subst 22532 22523 22217 22537 22530
subst 22521 22523 22039 22531 22538
refl 22217
law 22540
subst 22520 22217 22039 22539 22541
refl 22040
law 22543
subst 22519 22039 22217 22542 22544
subst 22221 16389 22216 22517 22545
* 12175 1
* 16944 22547
* 22222 2223
= 22548 22549
* 16990 59
* 655 2692
= 22551 22552
all 22553
* 15374 59
* 1031 70
= 22555 22556
all 22557
all 22558
spec 442 183 3123
spec 22559 599 22560
spec 22554 8868 22561
spec 22550 22080 22562
subst 22215 22218 22040 22546 22563
refl 22101
law 22565
subst 22214 22101 22040 22564 22566
refl 22095
law 22568
subst 22213 22040 22101 22567 22569
subst 22100 22103 22086 22211 22570
+ 22092 1
= 22093 22572
refl 22091
law 22574
subst 22573 22038 22041 3123 22575
subst 22094 22095 22086 22571 22576
+ 22073 1
* 17890 22578
+ 22092 22189
= 22579 22580
* 22062 8
+ 22063 22195
= 22582 22583
all 22584
spec 74 16390 3123
spec 22585 22081 22586
spec 22581 1 22587
subst 22089 22091 22086 22577 22588
mp 22087 22088 22589
intro 22590
mp 22079 22083 22591
intro 22592
mp 22071 3123 22593
intro 22594
gen 22595
mp 22044 22060 22596
intro 22597
dne 22598
mp 22037 3123 22599
intro 22600
gen 22601
mp 21962 22028 22602
intro 22603
dne 22604
mp 21959 3123 22605
intro 22606
gen 22607
mp 465 3123 22608
intro 22609
dne 22610
intro 22611
intro 22612
intro 22613
intro 22614
gen 22615
gen 22616
gen 22617
gen 22618
mp 488 21949 22619
intro 22620
* 1955 69
= 22622 1
* 127 83
* 127 69
* 142 22625
= 22626 1
* 127 6737
* 161 163
= 1 22629
spec 14182 70 14183
refl 438
law 22632
subst 22630 438 22628 22631 22633
= 22626 1428
= 22625 1
* 17 163
= 1 22637
= 22637 1
= 22637 70
refl 6737
law 22641
subst 22640 70 1379 7357 22642
subst 22639 21892 21760 21913 22643
subst 22638 6737 21760 22644 22642
* 17 64
= 22260 1
= 22269 59
refl 2320
law 22649
subst 22648 69 6735 7238 22650
* 1379 5
spec 7723 5 7724
* 70 5
= 22277 1379
refl 22654
law 22656
subst 22655 70 1379 7357 22657
= 1 22277
spec 6755 5 7735
subst 22659 22654 22646 22660 22657
subst 22647 22654 22652 22658 22661
subst 22647 22652 2320 22653 22662
subst 22647 2320 21760 22651 22663
= 22625 341
refl 83
law 22666
subst 22665 59 64 6748 22667
subst 22636 22646 21760 22664 22668
subst 22636 21760 6737 22645 22669
refl 22624
law 22671
subst 22635 83 6737 22670 22672
subst 22627 22628 438 22634 22673
spec 20856 59 20857
subst 22623 22624 438 22674 22675
gen 22676
gen 22677
gen 22678
gen 22679
mp 443 22621 22680
intro 22681
* 17 21417
s 22683
= 8857 22684
imp 22685 89
all 22686
imp 22687 89
s 59
* 6 22689
= 22690 429
spec 22686 22689 3123
s 64
* 208 22693
* 1 1
* 1 22695
s 22696
= 22694 22697
* 6 5
s 22699
* 16624 22700
= 22701 1
+ 22695 22696
+ 22695 22703
+ 22695 22704
+ 1 22705
+ 1 22706
+ 1 22707
+ 51 22708
+ 51 22709
* 208 208
* 208 22711
s 22712
* 6 6
* 6 22714
s 22715
= 1 22716
= 22716 1
+ 22709 51
+ 427 428
+ 427 22720
+ 427 22721
+ 5 22722
+ 5 22723
+ 5 22724
+ 51 22725
+ 22726 51
= 22727 1
+ 22708 51
+ 51 22729
+ 22725 51
+ 51 22731
= 22732 319
= 22731 1
+ 51 22707
+ 1 22735
spec 20975 22707 20977
+ 22707 51
+ 1 22738
+ 22724 51
+ 5 22740
= 22741 8
= 22740 1
+ 51 22706
+ 1 22744
spec 20975 22706 20977
+ 22706 51
+ 1 22747
+ 22723 51
+ 5 22749
= 22750 8
= 22749 1
+ 51 22705
+ 1 22753
spec 20975 22705 20977
+ 22705 51
+ 1 22756
+ 22722 51
+ 5 22758
= 22759 8
= 22758 1
+ 51 22704
+ 22695 22762
+ 427 319
+ 427 1
+ 51 22765
= 22764 22766
+ 21417 8
+ 21417 1
+ 5 22769
= 22768 22770
all 22771
spec 34 22695 3123
spec 22772 51 22773
spec 22767 22704 22774
+ 22704 51
+ 22695 22776
+ 22721 51
+ 427 22778
= 22779 22765
= 22778 1
+ 51 22703
+ 22695 22782
spec 22767 22703 22774
+ 22703 51
+ 22695 22785
+ 22720 51
+ 427 22787
= 22788 22765
= 22787 1
+ 51 22696
+ 22695 22791
spec 22767 22696 22774
+ 22696 51
+ 22695 22794
+ 428 51
+ 427 22796
= 22797 22765
+ 428 1
+ 1 428
= 22799 22800
spec 15 22696 3123
spec 22801 51 22802
refl 22795
law 22804
subst 22798 22794 22791 22803 22805
+ 22720 1
+ 427 22799
= 22807 22808
+ 21417 5
+ 22810 1
= 22811 22768
all 22812
spec 23 22695 3123
spec 22813 22696 22814
spec 22809 51 22815
subst 22790 22795 22792 22806 22816
subst 22790 22792 22782 22793 22817
refl 22786
law 22819
subst 22789 22785 22782 22818 22820
+ 22721 1
+ 427 22807
= 22822 22823
spec 22813 22703 22814
spec 22824 51 22825
subst 22781 22786 22783 22821 22826
subst 22781 22783 22762 22784 22827
refl 22777
law 22829
subst 22780 22776 22762 22828 22830
+ 22722 1
+ 427 22822
= 22832 22833
spec 22813 22704 22814
spec 22834 51 22835
subst 22761 22777 22763 22831 22836
subst 22761 22763 22753 22775 22837
refl 22757
law 22839
subst 22760 22756 22753 22838 22840
+ 22723 1
+ 5 22832
= 22842 22843
spec 22 22705 19586
spec 22844 51 22845
subst 22752 22757 22754 22841 22846
subst 22752 22754 22744 22755 22847
refl 22748
law 22849
subst 22751 22747 22744 22848 22850
+ 22724 1
+ 5 22842
= 22852 22853
spec 22 22706 19586
spec 22854 51 22855
subst 22743 22748 22745 22851 22856
subst 22743 22745 22735 22746 22857
refl 22739
law 22859
subst 22742 22738 22735 22858 22860
+ 22725 1
+ 5 22852
= 22862 22863
spec 22 22707 19586
spec 22864 51 22865
subst 22734 22739 22736 22861 22866
subst 22734 22736 22709 22737 22867
refl 22730
law 22869
subst 22733 22729 22709 22868 22870
+ 22726 1
+ 51 22862
= 22872 22873
spec 21464 22708 21465
spec 22874 51 22875
subst 22728 22730 22710 22871 22876
s 22709
= 1 22727
+ 22709 0
s 22880
+ 22726 0
s 22882
= 22883 208
add0 22709
law 22885
refl 22881
law 22887
subst 22884 22880 22709 22886 22888
addS 22709 0
law 22890
subst 22728 22881 22878 22889 22891
refl 22719
law 22893
subst 22879 22719 22878 22892 22894
= 22716 208
= 22715 1
+ 1 22695
+ 1 22898
+ 51 22899
* 319 22900
+ 5 427
+ 5 22902
+ 51 22903
* 3391 22904
= 22905 1
+ 1 22704
+ 22900 22907
+ 5 22721
+ 22904 22909
= 22910 1
+ 22899 22907
+ 51 22912
+ 22903 22909
+ 51 22914
= 22915 319
= 22914 1
+ 22898 22907
+ 1 22918
+ 22902 22909
+ 5 22920
= 22921 8
= 22920 1
+ 22695 22907
+ 1 22924
+ 427 22909
+ 5 22926
= 22927 8
+ 427 8
+ 5 22765
= 22929 22930
spec 22772 1 22773
spec 22931 22704 22932
refl 22925
law 22934
subst 22928 22924 22706 22933 22935
+ 22902 1
= 22937 22930
spec 22 22695 19586
spec 22938 22907 22939
subst 22923 22925 22707 22936 22940
refl 22919
law 22942
subst 22922 22918 22707 22941 22943
+ 22903 1
+ 5 22937
= 22945 22946
spec 22 22898 19586
spec 22947 22907 22948
subst 22917 22919 22708 22944 22949
refl 22913
law 22951
subst 22916 22912 22708 22950 22952
+ 22904 1
+ 51 22945
= 22954 22955
spec 21464 22899 21465
spec 22956 22907 22957
subst 22911 22913 22709 22953 22958
* 51 22900
* 1 22900
+ 22960 22961
* 51 22904
* 5 22904
+ 22963 22964
= 22965 1
+ 22900 22961
+ 22904 22964
= 22968 22954
= 22964 1
* 1 22899
+ 52 22971
* 5 22903
+ 19635 22973
= 22974 1
+ 1 22971
+ 5 22973
= 22977 8
= 22973 1
* 1 22898
+ 22695 22980
* 5 22902
+ 427 22982
= 22983 22765
* 5 8
+ 427 59
= 22985 22986
spec 73 1 19687
spec 22987 22695 22988
refl 22981
law 22990
subst 22984 22980 22703 22989 22991
spec 22987 22898 22988
subst 22979 22981 22704 22992 22993
refl 22976
law 22995
subst 22978 22971 22704 22994 22996
+ 1 22973
= 22974 22998
refl 22972
law 23000
subst 22999 52 1 19695 23001
subst 22975 22976 22907 22997 23002
spec 19702 22899 19703
subst 22970 22972 22907 23003 23004
refl 22967
law 23006
subst 22969 22961 22907 23005 23007
+ 1 22964
= 22965 23009
= 22963 1
* 51 22899
+ 21568 23012
* 51 22903
+ 21568 23014
= 23015 1
+ 51 23012
+ 51 23014
= 23018 319
= 23014 1
* 51 22898
+ 55 23021
* 51 22902
+ 248 23023
= 23024 1
+ 1 23021
+ 5 23023
= 23027 8
= 23023 1
* 51 22695
+ 55 23030
* 51 427
+ 248 23032
= 23033 1
+ 1 23030
+ 5 23032
= 23036 8
spec 56 22695 3123
refl 23035
law 23039
subst 23037 23030 22695 23038 23040
+ 1 23032
= 23033 23042
refl 23031
law 23044
subst 23043 55 1 11510 23045
subst 23034 23035 22898 23041 23046
spec 20943 1 20944
spec 20942 22695 23048
subst 23029 23031 22898 23047 23049
refl 23026
law 23051
subst 23028 23021 22898 23050 23052
+ 1 23023
= 23024 23054
refl 23022
law 23056
subst 23055 55 1 11510 23057
subst 23025 23026 22899 23053 23058
spec 20942 22898 23048
subst 23020 23022 22899 23059 23060
refl 23017
law 23062
subst 23019 23012 22899 23061 23063
+ 1 23014
= 23015 23065
refl 23013
law 23067
subst 23066 21568 51 21583 23068
subst 23016 23017 22900 23064 23069
spec 21590 22899 21591
subst 23011 23013 22900 23070 23071
refl 22962
law 23073
subst 23010 22960 22900 23072 23074
subst 22966 22967 22908 23008 23075
spec 3395 1 3396
spec 3394 22900 23077
subst 22906 22962 22908 23076 23078
subst 22906 22908 22709 22959 23079
* 319 22711
* 3391 22714
= 23082 3392
= 22714 1
* 319 319
* 3391 3391
= 23086 1
+ 319 22898
spec 21463 22898 22015
* 1 319
+ 21588 23090
* 51 3391
* 5 3391
+ 23092 23093
= 23094 1
+ 319 23090
+ 3391 23093
= 23097 21462
= 23093 1
+ 52 22695
+ 19635 427
+ 1 427
= 23101 23102
refl 23100
law 23104
subst 23103 52 1 19695 23105
spec 19702 1 19703
subst 23099 23100 22898 23106 23107
refl 23096
law 23109
subst 23098 23090 22898 23108 23110
+ 1 23093
= 23094 23112
= 23092 1
+ 21568 248
= 23115 1
+ 51 55
+ 51 248
= 23118 319
refl 23117
law 23120
subst 23119 55 1 11510 23121
+ 1 248
= 23115 23123
refl 21589
law 23125
subst 23124 21568 51 21583 23126
subst 23116 23117 319 23122 23127
spec 21590 1 21591
subst 23114 21589 319 23128 23129
refl 23091
law 23131
subst 23113 21588 319 23130 23132
subst 23095 23096 23088 23111 23133
spec 3394 319 23077
subst 23087 23091 23088 23134 23135
subst 23087 23088 22900 23089 23136
* 319 208
* 3391 6
= 23139 3392
refl 23138
law 23141
subst 23140 208 319 11615 23142
* 1 6
= 22714 23144
refl 22711
law 23146
subst 23145 208 319 11615 23147
subst 23084 23138 23085 23143 23148
subst 23084 23085 22900 23137 23149
refl 23081
law 23151
subst 23083 22711 22900 23150 23152
* 1 22714
= 22715 23154
refl 22712
law 23156
subst 23155 208 319 11615 23157
subst 22897 23081 22901 23153 23158
subst 22897 22901 22709 23080 23159
refl 22713
law 23161
subst 22896 22712 22709 23160 23162
subst 22718 22878 22719 22895 23163
subst 22718 22719 22710 22877 23164
subst 22717 22713 22710 23165 23162
+ 51 319
+ 51 22898
* 23167 23168
+ 51 3391
+ 51 22902
* 23170 23171
= 23172 1
+ 1 22907
+ 51 23174
+ 23168 23175
+ 5 22909
+ 51 23177
+ 23171 23178
= 23179 1
+ 22898 23175
+ 51 23181
+ 22902 23178
+ 51 23183
= 23184 319
= 23183 1
+ 22695 23175
+ 1 23187
+ 427 23178
+ 5 23189
= 23190 8
= 23189 1
+ 22695 23174
+ 51 23193
+ 427 23177
+ 51 23195
= 23196 319
= 23195 1
spec 22931 22907 22932
subst 23198 22925 22707 22936 23199
refl 23194
law 23201
subst 23197 23193 22707 23200 23202
spec 22767 23174 22774
subst 23192 23194 22735 23203 23204
refl 23188
law 23206
subst 23191 23187 22735 23205 23207
spec 22938 23175 22939
subst 23186 23188 22736 23208 23209
subst 23186 22736 22709 22737 23210
refl 23182
law 23212
subst 23185 23181 22709 23211 23213
+ 23171 1
+ 51 22937
= 23215 23216
spec 21464 22898 21465
spec 23217 23175 23218
subst 23180 23182 22710 23214 23219
* 51 23168
* 319 23168
+ 23221 23222
* 51 23171
* 3391 23171
+ 23224 23225
= 23226 1
+ 23168 23222
+ 23171 23225
= 23229 23215
= 23225 1
+ 1 22703
+ 23168 23232
+ 5 22720
+ 23171 23234
= 23235 1
+ 22898 23232
+ 51 23237
+ 22902 23234
+ 51 23239
= 23240 319
= 23239 1
+ 22695 23232
+ 1 23243
+ 427 23234
+ 5 23245
= 23246 8
spec 22931 22703 22932
refl 23244
law 23249
subst 23247 23243 22907 23248 23250
spec 22938 23232 22939
subst 23242 23244 23174 23251 23252
refl 23238
law 23254
subst 23241 23237 23174 23253 23255
spec 23217 23232 23218
subst 23236 23238 23175 23256 23257
* 1 23168
+ 23221 23259
* 5 23171
+ 23224 23261
= 23262 1
+ 23168 23259
+ 23171 23261
= 23265 23215
= 23261 1
+ 52 22980
+ 19635 22982
= 23269 1
+ 1 22980
+ 5 22982
= 23272 8
refl 23271
law 23274
subst 23273 22980 22703 22989 23275
+ 1 22982
= 23269 23277
refl 23268
law 23279
subst 23278 52 1 19695 23280
subst 23270 23271 23232 23276 23281
spec 19702 22898 19703
subst 23267 23268 23232 23282 23283
refl 23264
law 23285
subst 23266 23259 23232 23284 23286
+ 1 23261
= 23262 23288
= 23224 1
+ 21568 23021
+ 21568 23023
= 23292 1
+ 51 23021
+ 51 23023
= 23295 319
refl 23294
law 23297
subst 23296 23021 22898 23050 23298
= 23292 23054
refl 23291
law 23301
subst 23300 21568 51 21583 23302
subst 23293 23294 23168 23299 23303
spec 21590 22898 21591
subst 23290 23291 23168 23304 23305
refl 23260
law 23307
subst 23289 23221 23168 23306 23308
subst 23263 23264 23233 23287 23309
spec 3394 23168 23077
subst 23231 23260 23233 23310 23311
subst 23231 23233 23175 23258 23312
refl 23228
law 23314
subst 23230 23222 23175 23313 23315
+ 1 23225
= 23226 23317
refl 23223
law 23319
subst 23318 23221 23168 23306 23320
subst 23227 23228 23176 23316 23321
* 23170 1
+ 55 3392
= 23323 23324
spec 3395 319 3396
spec 23325 23168 23326
subst 23173 23223 23176 23322 23327
subst 23173 23176 22710 23220 23328
* 208 1
s 23330
* 23167 23331
* 23170 22700
= 23333 23323
= 22700 1
+ 22898 51
+ 22902 51
= 23337 1
+ 51 22695
+ 1 23339
spec 20975 22695 20977
+ 22695 51
+ 1 23342
+ 427 51
+ 5 23344
= 23345 8
= 22765 23102
spec 15 22695 3123
spec 23347 51 23348
refl 23343
law 23350
subst 23346 23342 23339 23349 23351
spec 22938 51 22939
subst 23338 23343 23340 23352 23353
subst 23338 23340 23168 23341 23354
s 22898
= 1 23337
+ 22898 0
s 23358
+ 22902 0
s 23360
= 23361 208
add0 22898
law 23363
refl 23359
law 23365
subst 23362 23358 22898 23364 23366
addS 22898 0
law 23368
subst 23338 23359 23356 23367 23369
refl 23336
law 23371
subst 23357 23336 23356 23370 23372
= 22700 208
= 22699 1
* 319 1
* 3391 5
= 23377 1
+ 55 22695
+ 248 427
= 23380 23102
refl 23379
law 23382
subst 23381 55 1 11510 23383
spec 3394 1 23077
subst 23378 23379 22898 23384 23385
= 22699 64
refl 23330
law 23388
subst 23387 208 319 11615 23389
subst 23375 23376 22898 23386 23390
refl 23331
law 23392
subst 23374 23330 22898 23391 23393
subst 23335 23356 23336 23373 23394
subst 23335 23336 23168 23355 23395
refl 23332
law 23397
subst 23334 23331 23168 23396 23398
* 1 22700
= 22701 23400
s 208
= 16624 1
+ 319 51
+ 3391 51
= 23405 1
+ 51 11587
+ 51 11590
= 23408 319
refl 23407
law 23410
subst 23409 11587 319 11589 23411
spec 21463 51 22015
subst 23406 23407 23167 23412 23413
s 319
= 1 23405
+ 319 0
s 23417
+ 3391 0
s 23419
= 23420 208
add0 319
law 23422
refl 23418
law 23424
subst 23421 23417 319 23423 23425
addS 319 0
law 23427
subst 23406 23418 23415 23426 23428
refl 23404
law 23430
subst 23416 23404 23415 23429 23431
= 16624 208
refl 23402
law 23434
subst 23433 208 319 11615 23435
subst 23403 23415 23404 23432 23436
subst 23403 23404 23167 23414 23437
* 23402 23331
refl 23439
law 23440
subst 23401 23402 23167 23438 23441
subst 22702 23332 23169 23399 23442
subst 22702 23169 22710 23329 23443
subst 22702 22710 22713 23166 23444
subst 22698 208 5 10998 23445
mp 22691 22692 23446
intro 23447
mp 22688 3123 23448
intro 23449
gen 23450
mp 211 10991 23451
intro 23452
dne 23453
intro 23454
gen 23455
mp 435 22682 23456
intro 23457
spec 213 1 3123
mp 207 23459 9124
intro 23460
gen 23461
mp 426 23458 23462
intro 23463
imp 413 89
all 23465
= 18278 17
imp 23467 89
all 23468
imp 23469 89
imp 23470 89
imp 703 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
* 208 5
spec 403 23477 3123
spec 23476 17 23478
imp 711 89
all 23480
imp 23481 89
spec 23480 1 3123
imp 18285 711
* 468 1
+ 23485 5
= 23486 599
imp 23487 89
all 23488
imp 23489 89
imp 23490 89
imp 16119 23491
imp 23492 89
imp 23493 16128
all 23494
= 406 606
imp 23496 89
all 23497
imp 23498 89
imp 23499 89
imp 272 23500
imp 23501 89
= 606 274
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
imp 272 23507
imp 23508 89
imp 23502 23509
all 23510
all 23511
spec 417 127 3123
spec 23512 17 23513
spec 23495 5 23514
spec 23484 1 23515
mp 413 23516 3123
mp 281 23483 23517
intro 23518
mp 23482 3123 23519
intro 23520
gen 23521
mp 23466 23479 23522
intro 23523
dne 23524
gen 23525
gen 23526
gen 23527
mp 424 23464 23528
intro 23529
mp 412 3123 18424
intro 23531
dne 23532
mp 272 3123 23533
mp 410 3123 3123
intro 23535
intro 23536
mp 412 3123 23537
intro 23538
dne 23539
spec 551 1 3123
= 1 18437
subst 23542 406 142 3123 18445
subst 8833 406 274 18446 23543
mp 275 23541 23544
intro 23545
mp 553 3123 23546
intro 23547
gen 23548
mp 409 23540 23549
intro 23550
dne 23551
mp 278 23534 23552
intro 23553
intro 23554
gen 23555
gen 23556
gen 23557
gen 23558
mp 418 23530 23559
intro 23560
= 392 183
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
imp 390 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 402 23571
all 23572
= 11003 0
imp 23574 89
all 23575
imp 23576 89
imp 23577 89
imp 11002 23578
imp 23579 89
imp 23580 89
all 23581
imp 23582 89
ind 402
+ 58 0
= 23585 0
imp 23586 89
all 23587
imp 23588 89
imp 23589 89
imp 323 23590
imp 23591 89
spec 23581 0 3123
mp 323 3123 21964
* 208 0
+ 23595 0
= 23596 0
spec 23587 0 3123
* 6 0
+ 23599 0
= 23600 1
mul0 208
law 23602
add0 23595
law 23604
subst 23601 23595 0 23603 23605
mp 23597 23598 23606
intro 23607
mp 23589 23594 23608
intro 23609
mp 23592 23593 23610
intro 23611
mp 23583 23584 23612
+ 658 5
= 23614 386
imp 23615 89
all 23616
imp 23617 89
imp 23618 89
imp 7896 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
mp 396 3123 3123
intro 23625
intro 23626
mp 398 3123 23627
intro 23628
dne 23629
+ 18477 5
= 23631 648
imp 23632 89
all 23633
imp 23634 89
imp 23635 89
imp 11029 23636
imp 23637 89
imp 23638 89
all 23639
imp 23640 89
= 6 386
imp 23642 89
= 16333 648
imp 23644 89
all 23645
imp 23646 89
+ 658 183
= 23648 386
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
imp 23647 23653
imp 23654 89
spec 23639 6 3123
imp 21994 89
= 16338 5
imp 23658 89
all 23659
imp 23660 89
imp 23657 23661
imp 7912 23662
spec 225 6 3123
spec 23663 386 23664
mp 17626 23665 3123
mp 23643 23666 3123
mp 23647 3123 23667
+ 391 6
= 23669 183
spec 23650 1 3123
+ 655 183
= 23672 1
s 392
s 18467
= 23675 208
refl 23674
law 23677
subst 23676 392 17 3123 23678
addS 391 5
law 23680
subst 23673 23674 183 23679 23681
mp 23670 23671 23682
intro 23683
mp 23652 23668 23684
intro 23685
mp 23655 23656 23686
intro 23687
mp 23641 3123 23688
intro 23689
+ 658 0
= 23691 386
imp 23692 89
all 23693
imp 23694 89
imp 23695 89
imp 8772 23696
imp 23697 89
spec 23639 0 3123
spec 323 127 3123
mp 8772 3123 23700
* 386 208
+ 23702 0
= 23703 183
spec 23693 208 3123
+ 18885 0
= 23706 1
+ 391 386
= 18731 1
+ 64 1
+ 64 183
= 23710 23711
= 1 648
= 1 183
refl 6
law 23715
subst 23714 6 386 3123 23716
refl 386
law 23718
subst 23713 386 6 23717 23719
+ 58 6
refl 23721
law 23722
subst 23712 6 386 23720 23723
subst 23709 23669 183 23682 23724
mulS 386 1
law 23726
add0 23702
law 23728
subst 23707 23702 23708 23727 23729
subst 23707 23708 183 23725 23730
mp 23704 23705 23731
intro 23732
mp 23695 23701 23733
intro 23734
mp 23698 23699 23735
intro 23736
mp 23641 3123 23737
intro 23738
mp 23643 23690 23739
intro 23740
dne 23741
mp 23641 3123 23742
intro 23743
gen 23744
mp 395 23630 23745
intro 23746
dne 23747
intro 23748
mp 398 3123 18623
intro 23750
dne 23751
mp 390 23749 23752
mp 23624 3123 23753
intro 23754
gen 23755
mp 401 3123 23756
intro 23757
dne 23758
intro 23759
gen 23760
mp 23573 23613 23761
gen 23762
mp 404 23561 23763
intro 23764
= 8 386
imp 23766 89
all 23767
imp 23768 89
imp 23769 371
imp 332 23770
all 23771
imp 23772 375
imp 23773 89
imp 23774 89
imp 332 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 383 23780
all 23781
imp 1717 371
imp 332 23783
all 23784
imp 23785 215
imp 23786 89
imp 23787 89
imp 332 23788
imp 23789 89
imp 23790 89
all 23791
imp 23792 89
ind 383
= 59 183
imp 23795 89
all 23796
imp 23797 89
imp 1717 23798
imp 332 23799
all 23800
imp 117 89
imp 23801 23802
imp 23803 89
imp 23804 89
imp 323 23805
imp 23806 89
spec 23791 208 3123
= 319 0
imp 23809 89
all 23810
imp 23811 89
spec 196 0 3123
spec 8781 1 8782
spec 8780 0 23814
mp 332 23815 3123
mp 1717 23816 3123
mp 23812 23813 23817
intro 23818
dne 23819
intro 23820
intro 23821
gen 23822
mp 23801 3123 23823
mp 117 23824 18260
intro 23825
mp 23804 23594 23826
intro 23827
mp 23807 23808 23828
intro 23829
mp 23793 23794 23830
= 8 648
imp 23832 89
all 23833
imp 23834 89
imp 23835 371
imp 332 23836
all 23837
imp 722 89
imp 23838 23839
imp 23840 89
imp 23841 89
imp 332 23842
imp 23843 89
imp 23844 89
all 23845
imp 23846 89
* 5 183
= 319 23848
imp 23849 89
all 23850
imp 23851 89
* 17 386
= 59 23853
imp 23854 89
all 23855
imp 23856 89
imp 23769 23857
imp 332 23858
all 23859
= 128 23848
imp 23861 89
all 23862
imp 23863 89
imp 23864 89
imp 23860 23865
imp 23866 89
imp 23867 89
imp 23852 23868
imp 23869 89
spec 23845 23144 3123
spec 338 6 5304
mp 332 23872 3123
spec 323 5 3123
mp 9144 23873 23874
mp 23852 3123 23875
imp 23714 89
spec 7255 183 7257
imp 451 503
imp 332 23879
spec 23880 1 3123
mp 332 23881 3123
spec 354 17 7897
spec 224 183 18980
mp 23769 23884 3123
mp 23877 23885 3123
mp 390 23883 23886
mp 367 23882 23887
mp 371 23878 23888
mp 23857 3123 23889
intro 23890
= 64 23848
spec 23855 5 3123
= 1379 23853
subst 5233 1 183 3123 5253
* 1 386
= 391 23896
spec 66 183 3123
spec 23897 5 23898
subst 23894 183 1 23895 23899
mp 23892 23893 23900
intro 23901
mp 23857 3123 23902
intro 23903
mp 23877 23891 23904
intro 23905
dne 23906
intro 23907
intro 23908
gen 23909
mp 23860 3123 23910
= 8 23848
imp 23912 89
all 23913
imp 23914 89
spec 12657 1 12658
spec 19124 23144 23916
mp 136 23917 3123
spec 362 1 3123
spec 361 6 23919
mp 9144 23920 23874
mp 23915 23918 23921
mp 23864 23911 23922
intro 23923
mp 23867 23876 23924
intro 23925
mp 23870 23871 23926
intro 23927
intro 23928
mp 136 3123 3123
intro 23930
intro 23931
mp 376 3123 23932
intro 23933
dne 23934
mp 136 23929 23935
intro 23936
mp 374 3123 3123
intro 23938
intro 23939
mp 376 3123 23940
intro 23941
dne 23942
mp 374 23937 23943
intro 23944
mp 377 3123 3123
intro 23946
intro 23947
mp 379 3123 23948
intro 23949
dne 23950
mp 377 23945 23951
intro 23952
mp 379 3123 17592
intro 23954
dne 23955
mp 332 23953 23956
intro 23957
mp 380 23958 3123
mp 23847 3123 23959
intro 23960
gen 23961
mp 382 3123 23962
intro 23963
dne 23964
intro 23965
gen 23966
mp 23782 23831 23967
gen 23968
mp 385 23765 23969
intro 23970
+ 7270 1
= 23972 69
imp 23973 89
all 23974
imp 23975 89
= 25 7270
imp 23977 89
all 23978
imp 23979 89
= 128 20379
imp 23981 89
all 23982
imp 23983 89
+ 20379 1
= 23985 5
imp 23986 89
all 23987
imp 23988 89
imp 23989 136
imp 23984 23990
spec 19125 19635 19126
spec 23991 59 23992
= 5 19635
spec 18983 19635 18984
= 1 7270
refl 19635
law 23997
subst 23996 19635 5 14656 23998
mp 23994 23995 23999
mp 23980 23993 24000
= 23985 163
imp 24002 89
all 24003
imp 24004 89
imp 332 24005
imp 7781 24006
= 162 1861
imp 24008 89
all 24009
imp 24010 89
imp 123 24011
imp 19168 24012
all 24013
= 8361 163
imp 24015 89
all 24016
imp 24017 89
imp 123 24018
imp 8824 24019
all 24020
all 24021
spec 172 5 3123
spec 24022 5 24023
spec 24014 51 24024
spec 24007 1 24025
mp 7777 24026 7803
mp 332 24027 3123
mp 23976 24001 24028
intro 24029
gen 24030
gen 24031
mp 363 23971 24032
intro 24033
+ 4665 1
= 24035 11590
imp 24036 89
all 24037
imp 24038 89
= 10513 18
imp 24040 89
all 24041
imp 24042 89
imp 24043 1329
all 24044
spec 181 5 3123
spec 24045 1 24046
spec 179 51 24047
= 184 11590
imp 24049 89
all 24050
imp 24051 89
= 24035 183
imp 24053 89
all 24054
imp 24055 89
+ 4670 1
= 24057 386
imp 24058 89
all 24059
imp 24060 89
= 24057 5
imp 24062 89
all 24063
imp 24064 89
imp 7912 24065
imp 24061 24066
+ 3404 1
= 24068 17
imp 24069 89
all 24070
imp 24071 89
= 24068 5
imp 24073 89
all 24074
imp 24075 89
imp 123 24076
imp 24072 24077
all 24078
spec 140 11590 3123
spec 24079 6 24080
spec 24067 11587 24081
= 11590 6
imp 21997 24065
spec 125 11590 3123
spec 24084 6 24085
subst 23714 6 3391 22008 23716
subst 21997 3391 6 24087 21995
mp 24083 24086 24088
mp 24056 24082 24089
= 7 11590
imp 24091 89
all 24092
imp 24093 89
imp 201 7912
imp 8841 24095
spec 15570 208 15571
spec 24096 11587 24097
mp 188 24098 3123
= 208 11587
spec 11582 11587 11583
subst 11591 11587 319 11589 11606
subst 11581 319 11587 24102 11615
mp 24100 24101 24103
mp 24094 24099 24104
mp 24052 24090 24105
mp 24039 24048 24106
intro 24107
gen 24108
gen 24109
mp 356 24034 24110
intro 24111
= 1428 436
imp 24113 89
all 24114
imp 24115 89
* 127 64
= 24117 69
spec 24114 64 3123
* 142 6735
= 24120 1
* 341 5
* 1861 17
= 24123 1379
refl 24122
law 24125
subst 24124 341 17 3123 24126
= 1 24123
spec 6794 5 6800
subst 24128 24122 24117 24129 24126
subst 24121 24122 69 24127 24130
mp 24118 24119 24131
intro 24132
mp 24116 3123 24133
intro 24134
gen 24135
mp 344 3123 24136
intro 24137
dne 24138
intro 24139
gen 24140
gen 24141
gen 24142
mp 353 24112 24143
intro 24144
+ 21568 1
= 24146 69
imp 24147 89
all 24148
imp 24149 89
= 319 21568
imp 24151 89
all 24152
imp 24153 89
= 24146 5
imp 24155 89
all 24156
imp 24157 89
imp 24158 332
imp 24154 24159
spec 8781 21568 8782
spec 24160 59 24161
= 51 21568
= 51 1
imp 24164 332
spec 125 51 3123
spec 24165 21568 24166
= 1 21568
refl 21568
law 24169
subst 24168 21568 51 21583 24170
mp 24163 24167 24171
mp 24154 24162 24172
= 24146 163
imp 24174 89
all 24175
imp 24176 89
imp 332 24177
imp 580 24178
= 19179 1861
imp 24180 89
all 24181
imp 24182 89
imp 123 24183
imp 447 24184
all 24185
spec 19194 5 19195
spec 24186 51 24187
spec 24179 1 24188
mp 328 24189 3123
mp 332 24190 3123
mp 24150 24173 24191
intro 24192
intro 24193
gen 24194
gen 24195
mp 340 24145 24196
intro 24197
gen 9150
mp 324 24198 24199
intro 24200
= 51 255
imp 24202 89
all 24203
imp 24204 89
imp 24205 89
imp 253 24206
imp 24207 89
= 51 274
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
imp 272 24213
imp 24214 89
s 6778
+ 24216 1
= 24217 288
imp 24218 89
all 24219
imp 24220 89
+ 293 6778
= 51 24222
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
imp 24221 24227
imp 24228 89
imp 24215 24229
imp 266 24230
all 24231
all 24232
imp 24208 89
imp 24233 24234
imp 24235 89
imp 24236 89
imp 24208 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
spec 315 51 3123
s 21568
= 247 24244
imp 24245 89
all 24246
imp 24247 89
* 1 24244
+ 24249 51
= 51 24250
imp 24251 89
all 24252
imp 24253 89
imp 24254 89
imp 24248 24255
imp 24256 89
* 183 51
s 24258
= 7 24259
imp 24260 89
all 24261
imp 24262 89
* 1 24259
+ 24264 5
= 51 24265
imp 24266 89
all 24267
imp 24268 89
imp 24269 89
imp 24263 24270
imp 24271 89
+ 12264 1
* 286 51
s 24274
= 24273 24275
imp 24276 89
all 24277
imp 24278 89
* 1 24275
+ 24280 2487
= 51 24281
imp 24282 89
all 24283
imp 24284 89
imp 24285 89
imp 24279 24286
imp 24287 89
imp 24272 24288
imp 266 24289
all 24290
all 24291
imp 24257 89
imp 24292 24293
imp 24294 89
imp 24295 89
imp 24257 24296
imp 24297 89
spec 24240 51 3123
+ 246 0
= 24300 24244
spec 24246 0 3123
= 24300 1
+ 51 51
= 1 24244
= 24244 1
= 1 24304
= 24304 1
+ 51 0
s 24309
= 24310 208
add0 51
law 24312
refl 24310
law 24314
subst 24311 24309 51 24313 24315
addS 51 0
law 24317
subst 24308 24310 246 24316 24318
refl 24304
law 24320
subst 24307 24304 246 24319 24321
= 24244 208
refl 24244
law 24324
subst 24323 21568 51 21583 24325
subst 24306 246 24304 24322 24326
subst 24305 24244 24304 24327 24325
+ 24304 0
add0 24304
law 24330
= 24300 11593
refl 24300
law 24333
subst 24332 246 24304 24322 24334
subst 24303 24329 24304 24331 24335
subst 24303 24304 24244 24328 24336
mp 24301 24302 24337
intro 24338
mp 24248 3123 24339
* 0 24244
+ 24341 51
= 51 24342
spec 24252 0 3123
= 1 24342
= 24342 1
+ 0 51
spec 3 51 3123
= 24342 11587
= 24341 1
* 0 24304
spec 49 24304 3123
= 24341 48
refl 24341
law 24354
subst 24353 24244 24304 24327 24355
subst 24350 24351 0 24352 24356
refl 24342
law 24358
subst 24349 24341 0 24357 24359
subst 24346 24347 51 24348 24360
subst 24345 24342 51 24361 24359
mp 24343 24344 24362
intro 24363
mp 24254 24340 24364
intro 24365
mp 24257 3123 24366
mp 24292 3123 17682
mp 24257 24368 24366
intro 24369
mp 24295 24367 24370
intro 24371
mp 24298 24299 24372
intro 24373
mp 24242 24243 24374
intro 24375
gen 24376
mp 318 24201 24377
intro 24378
imp 132 89
= 236 235
= 235 14148
imp 24382 7961
imp 21969 24383
= 14148 236
imp 24385 1610
imp 1329 24386
all 24387
spec 241 5 3123
spec 24388 17 24389
spec 24384 1 24390
imp 23839 451
spec 221 17 3123
spec 24392 5 24393
mp 24380 24394 3123
mp 462 24391 24395
* 127 6
= 1 24397
refl 235
law 24399
subst 24398 235 236 3123 24400
mp 24381 24396 24401
subst 1707 5 17 24402 4372
mp 37 3123 24403
intro 24404
= 14148 235
imp 24406 15266
imp 147 24407
* 142 208
= 24409 236
imp 24410 8580
imp 10532 24411
all 24412
spec 241 17 3123
spec 24413 5 24414
spec 24408 1 24415
mp 132 24416 3123
mp 237 24417 3123
mp 37 3123 24418
intro 24419
mp 24380 24405 24420
intro 24421
dne 24422
intro 24423
gen 24424
gen 24425
gen 24426
mp 245 24379 24427
intro 24428
= 23144 0
= 142 143
= 1 3411
refl 4675
law 24433
subst 24432 4675 127 8308 24434
subst 24431 0 1 9122 24435
subst 10624 128 17 3123 24436
intro 24437
= 23710 0
= 20216 0
imp 24440 206
spec 233 64 3123
spec 24441 1 24442
+ 6735 5
= 24444 1
= 1 23848
mulS 1 5
law 24447
refl 23144
law 24449
subst 24446 23144 23710 24448 24450
subst 24445 23144 0 3123 24451
mp 24439 24443 24452
mp 206 24438 24453
intro 24454
+ 24397 23144
+ 24397 0
= 24456 24457
+ 1 23848
= 24459 11593
= 23848 0
imp 24460 24461
+ 1 23853
= 24463 13
= 23853 5
imp 24464 24465
all 24466
spec 46 23144 3123
spec 24467 0 24468
spec 24462 24397 24469
* 142 183
+ 24471 23848
= 24472 1
* 128 6
* 10378 183
= 24475 1
* 17 6
* 127 183
= 24478 1
+ 24471 0
= 1 24480
add0 24397
law 24482
refl 24457
law 24484
subst 24481 24457 24397 24483 24485
= 1 24471
refl 24397
law 24488
subst 24487 24397 24477 3123 24489
subst 24479 24397 24457 24486 24490
* 1 183
= 24475 24492
refl 24474
law 24494
subst 24493 128 17 3123 24495
subst 24476 24477 24457 24491 24496
+ 2487 127
+ 64 24498
+ 1 24499
= 1 24475
* 4666 3391
+ 5 142
* 24503 4658
= 24504 1
+ 1 64
+ 24506 24498
+ 22237 1
+ 5 20216
= 24508 24509
spec 22 64 19586
spec 24510 24498 24511
* 1 3391
* 127 3391
+ 24513 24514
* 5 4658
* 142 4658
+ 24516 24517
= 24518 1
+ 24506 24514
+ 22237 24517
= 24521 24508
= 24517 1
+ 127 2487
spec 9634 2487 9635
+ 20379 163
+ 7302 161
= 24527 1
+ 127 163
+ 142 161
= 24530 143
refl 24529
law 24532
subst 24531 163 2487 12258 24533
= 24527 12407
spec 53 127 3123
refl 24526
law 24537
subst 24535 20379 127 24536 24538
subst 24528 24529 24524 24534 24539
* 142 319
+ 7302 1428
= 24541 24542
spec 22304 51 22305
spec 24543 5 24544
subst 24523 24526 24524 24540 24545
subst 24523 24524 24498 24525 24546
refl 24520
law 24548
subst 24522 24514 24498 24547 24549
+ 1 24517
= 24518 24551
= 24516 1
+ 52 64
+ 19635 6735
+ 1 6735
= 24555 24556
refl 24554
law 24558
subst 24557 52 1 19695 24559
spec 19702 5 19703
subst 24553 24554 24506 24560 24561
refl 24515
law 24563
subst 24552 24513 24506 24562 24564
subst 24519 24520 24507 24550 24565
* 24503 1
+ 59 1428
= 24567 24568
spec 79 127 19713
spec 24569 3391 24570
subst 24505 24515 24507 24566 24571
subst 24505 24507 24500 24512 24572
* 4666 6
* 24503 183
= 24575 24567
refl 24574
law 24577
subst 24576 6 3391 22008 24578
spec 9634 1 9635
subst 24493 128 4666 24580 24495
subst 24476 24574 24502 24579 24581
subst 24476 24502 24500 24573 24582
subst 24501 24474 24500 24583 24495
+ 24498 24506
+ 2078 142
+ 24586 22237
= 24587 1
+ 64 127
+ 1 24589
+ 2487 24590
+ 6735 142
+ 5 24592
+ 2078 24593
= 24594 1
+ 2487 24589
+ 1 24596
+ 2078 24592
+ 5 24598
= 24599 8
+ 2078 20216
+ 6735 12252
= 24601 24602
spec 22410 64 22411
spec 24603 127 24604
refl 24597
law 24606
subst 24600 24596 24499 24605 24607
spec 22410 1 22411
spec 21451 24589 24609
subst 24595 24597 24500 24608 24610
+ 127 24506
+ 2487 24612
+ 142 22237
+ 2078 24614
= 24615 12252
= 24614 1
+ 127 64
+ 1 24618
+ 142 6735
+ 5 24620
= 24621 8
spec 9634 64 9635
refl 24619
law 24624
subst 24622 24618 24589 24623 24625
spec 14918 64 19990
subst 24617 24619 24590 24626 24627
refl 24613
law 24629
subst 24616 24612 24590 24628 24630
+ 24586 1
+ 2078 143
= 24632 24633
+ 884 5
+ 24635 1
= 24636 22406
all 24637
spec 23 2487 3123
spec 24638 127 24639
spec 24634 24506 24640
subst 24588 24613 24591 24631 24641
subst 24588 24591 24500 24611 24642
+ 24498 23144
+ 24586 23848
= 24645 24632
= 23848 1
= 23848 59
subst 24648 6 3391 22008 24450
subst 24647 24513 24506 24562 24649
refl 24644
law 24651
subst 24646 23144 24506 24650 24652
= 24472 24459
= 24471 1
= 24471 1428
subst 24656 6 3391 22008 24489
subst 24655 24514 24498 24547 24657
refl 24456
law 24659
subst 24654 24397 24498 24658 24660
subst 24473 24644 24585 24653 24661
subst 24473 24585 24500 24643 24662
subst 24473 24500 24474 24584 24663
subst 24473 24474 24457 24497 24664
mp 24458 24470 24665
mp 24430 24455 24666
mp 15266 3123 24667
intro 24668
gen 24669
mp 131 3123 24670
intro 24671
dne 24672
intro 24673
intro 24674
gen 24675
gen 24676
gen 24677
mp 242 24429 24678
intro 24679
+ 5 208
= 24681 0
= 208 0
imp 24682 24683
imp 232 24684
all 24685
= 11593 0
imp 24687 1468
ind 232
mp 24688 24689 9118
= 9 0
nz 8
law 24692
s 18
= 24694 1
+ 17 6
= 1 24696
addS 5 1
law 24698
refl 24681
law 24700
subst 24697 24681 9 24699 24701
subst 24695 24681 0 3123 24702
mp 24691 24693 24703
intro 24704
dne 24705
intro 24706
intro 24707
gen 24708
mp 24686 24690 24709
gen 24710
mp 234 24680 24711
intro 24712
spec 15570 1 15571
spec 7914 5 24714
spec 16611 1 16612
mp 123 24716 3123
mp 202 24717 3123
mp 201 24715 24718
mp 219 24719 3123
mp 17663 17664 24720
intro 24721
dne 24722
intro 24723
intro 24724
gen 24725
gen 24726
mp 230 24713 24727
intro 24728
mp 207 23459 3123
spec 1683 1 3123
+ 648 5
= 24732 1
= 1 148
refl 150
law 24735
subst 24734 150 17 3123 24736
subst 1744 17 150 24737 9158
= 24732 143
+ 51 4666
+ 127 208
+ 142 6
= 1 24742
= 24742 1
+ 142 3391
= 24745 1
+ 51 10378
= 24747 319
refl 14914
law 24749
subst 24748 128 4666 24580 24750
+ 142 319
+ 51 143
= 24752 24753
spec 19982 51 19983
spec 24754 1 24755
subst 24746 14914 24740 24751 24756
= 24742 143
refl 24741
law 24759
subst 24758 208 319 11615 24760
subst 24744 14913 24740 24757 24761
subst 24743 24741 24740 24762 24760
+ 12394 1
+ 3367 5
= 24765 1
+ 3367 1
= 24767 24753
spec 21464 127 21465
spec 24768 1 24769
subst 24766 14914 24740 24751 24770
= 24732 13
refl 752
law 24773
subst 24772 386 12394 12435 24774
subst 24733 24764 24740 24771 24775
subst 24733 24740 24741 24763 24776
subst 24739 208 5 10998 24777
subst 24733 150 17 24738 24778
mp 7905 24731 24779
intro 24780
mp 1685 3123 24781
intro 24782
gen 24783
mp 211 24730 24784
intro 24785
dne 24786
mp 7908 3123 24787
intro 24788
= 127 128
subst 24790 0 1 9122 14691
subst 3358 25 5 3123 24791
mp 37 3123 24792
intro 24793
dne 24794
mp 7908 3123 24795
intro 24796
mp 207 24789 24797
intro 24798
dne 24799
mp 7908 3123 24800
intro 24801
gen 24802
mp 122 3123 24803
intro 24804
dne 24805
intro 24806
intro 24807
gen 24808
gen 24809
mp 226 24729 24810
intro 24811
imp 201 89
= 8 183
imp 24814 89
all 24815
imp 24816 89
imp 24813 24817
all 24818
imp 221 24819
all 24820
imp 112 89
imp 24822 1717
all 24823
ind 221
mp 112 3123 9057
intro 24826
dne 24827
intro 24828
gen 24829
mp 24824 24825 24830
spec 190 1 3123
spec 189 17 24832
spec 24392 1 3123
imp 722 8804
spec 190 17 3123
spec 24835 1 24836
mp 136 24837 3123
subst 8776 208 5 10998 24838
mp 7908 3123 24839
intro 24840
mp 375 24834 24841
mp 367 24833 24842
subst 23835 208 5 10998 24843
mp 7812 3123 24844
intro 24845
gen 24846
mp 211 24730 24847
intro 24848
dne 24849
mp 24817 3123 24850
intro 24851
spec 112 6 3123
subst 23769 0 1 9122 24853
mp 24817 3123 24854
intro 24855
mp 207 24852 24856
intro 24857
dne 24858
intro 24859
gen 24860
intro 24861
gen 24862
mp 24821 24831 24863
mp 222 24812 24864
intro 24865
imp 24683 89
= 6 208
imp 24868 89
all 24869
imp 24870 89
imp 24867 24871
imp 213 24872
all 24873
= 0 208
imp 24875 89
all 24876
imp 24877 89
imp 1481 24878
ind 213
dne 13295
intro 24881
mp 24879 24880 24882
= 208 208
spec 24869 1 3123
refl 208
law 24886
mp 24884 24885 24887
intro 24888
intro 24889
intro 24890
gen 24891
mp 24874 24883 24892
mp 214 24866 24893
intro 24894
mp 201 24715 3123
spec 124 5 12514
subst 1707 5 1 3123 4372
mp 5233 24897 24898
mp 219 24896 24899
mp 17663 17664 24900
intro 24901
intro 24902
gen 24903
gen 24904
mp 205 24895 24905
intro 24906
nz 1
law 24908
= 24681 9550
+ 1 6
= 24911 11593
= 6 0
imp 24912 24913
+ 1 183
= 24915 13
= 183 5
imp 24916 24917
all 24918
spec 46 208 3123
spec 24919 0 24920
spec 24914 5 24921
= 24696 1
= 1 4673
refl 9550
law 24925
subst 24924 9550 5 9552 24926
subst 21979 5 9550 24927 3123
+ 17 3391
= 24929 1
+ 17 319
= 24931 21988
spec 19826 51 19827
spec 24932 1 24933
subst 24930 20974 21976 21986 24934
= 24696 25
subst 24936 208 319 11615 24701
subst 24923 20973 21976 24935 24937
subst 24923 21976 7 22013 24938
subst 24923 7 9550 24928 24939
mp 24910 24922 24940
mp 24683 24909 24941
mp 89 3123 24942
intro 24943
gen 24944
mp 194 3123 24945
intro 24946
dne 24947
intro 24948
gen 24949
mp 197 24907 24950
intro 24951
spec 8839 1 3123
+ 386 5
= 24954 208
= 1 150
refl 25
law 24957
subst 24956 25 5 3123 24958
subst 1707 5 25 24959 4372
= 24954 1
+ 51 42
s 25
s 150
= 1 24964
= 24964 1
+ 42 51
+ 10004 51
= 24968 1
+ 1 4658
spec 20975 17 20977
+ 1 4665
+ 5 4670
= 24973 8
refl 24972
law 24975
subst 24974 4665 4658 4669 24976
+ 10004 1
= 24978 19824
spec 22 17 19586
spec 24979 51 24980
subst 24969 24972 24970 24977 24981
subst 24969 24970 24962 24971 24982
s 42
= 1 24968
+ 42 0
s 24986
+ 10004 0
s 24988
= 24989 208
add0 42
law 24991
refl 24987
law 24993
subst 24990 24986 42 24992 24994
addS 42 0
law 24996
subst 24969 24987 24984 24995 24997
refl 24967
law 24999
subst 24985 24967 24984 24998 25000
= 24964 208
refl 24963
law 25003
subst 25002 25 42 10039 25004
subst 24966 24984 24967 25001 25005
subst 24966 24967 24962 24983 25006
subst 24965 24963 24962 25007 25004
+ 12394 5
= 25009 1
+ 51 150
= 25011 319
refl 21988
law 25013
subst 25012 25 42 10039 25014
= 24764 14914
spec 21464 17 21465
spec 25016 1 25017
subst 25010 21988 24962 25015 25018
= 24954 13
refl 184
law 25021
subst 25020 183 4658 4689 25022
subst 24961 21987 24962 25019 25023
subst 24961 24962 24963 25008 25024
subst 24955 25 5 24960 25025
mp 185 24953 25026
intro 25027
mp 8841 3123 25028
intro 25029
gen 25030
mp 122 3123 25031
intro 25032
dne 25033
intro 25034
gen 25035
gen 25036
mp 191 24952 25037
intro 25038
spec 145 1 3123
+ 128 5
= 25041 18
= 10513 128
= 10378 127
imp 25043 25044
= 17160 8
= 17159 5
imp 25046 25047
all 25048
spec 40 128 3123
spec 25049 17 25050
spec 25045 5 25051
+ 10378 17
= 25053 1
+ 1 10004
+ 148 5
= 1 25056
= 25056 1
+ 10297 5
= 25059 1
+ 5 4666
spec 32 127 19842
+ 17 10378
= 25063 25
refl 19824
law 25065
subst 25064 128 4666 24580 25066
+ 10297 1
+ 17 143
= 25068 25069
spec 19544 127 19545
spec 25070 1 25071
subst 25060 19824 25061 25067 25072
subst 25060 25061 25055 25062 25073
= 25056 13
refl 174
law 25076
subst 25075 150 10004 10322 25077
subst 25058 24978 25055 25074 25078
subst 25057 174 25055 25079 25077
+ 4666 5
+ 24503 17
= 25082 1
+ 1 150
+ 5 148
= 25085 8
refl 25084
law 25087
subst 25086 150 10004 10322 25088
+ 24503 1
= 25090 14917
spec 22 127 19586
spec 25091 5 25092
subst 25083 25084 25055 25089 25093
= 25053 42
refl 25041
law 25096
subst 25095 128 4666 24580 25097
subst 25054 25081 25055 25094 25098
subst 25054 25055 174 25080 25099
subst 25054 174 18 3123 25100
mp 25042 25052 25101
mp 129 25040 25102
intro 25103
mp 147 3123 25104
intro 25105
gen 25106
mp 177 3123 25107
intro 25108
dne 25109
intro 25110
gen 25111
gen 25112
gen 25113
mp 182 25039 25114
intro 25115
= 12336 161
imp 25117 89
all 25118
imp 25119 89
= 12348 1138
imp 25121 89
all 25122
imp 25123 89
+ 2487 1428
+ 1138 25125
= 25126 161
spec 25122 25125 3123
+ 2078 64
+ 4005 25129
= 25130 1058
= 1 5897
refl 562
law 25133
subst 25132 562 142 3123 25134
subst 8373 142 562 25135 8963
* 5897 5
+ 2078 25137
+ 4005 25138
* 5897 1
= 25139 25140
= 1 10378
refl 128
law 25143
subst 25142 128 17 3123 25144
subst 1744 17 128 25145 9158
= 25139 1
+ 2487 884
+ 5283 25148
+ 64 25149
* 562 128
* 5897 10378
= 1 25152
= 25152 1
+ 5 282
* 25155 4666
+ 17 599
* 25157 24503
= 25158 1
+ 64 2487
+ 5283 884
+ 25160 25161
+ 6735 2078
+ 937 4999
+ 25163 25164
= 25165 1
+ 2487 25161
+ 64 25167
+ 2078 25164
+ 6735 25169
= 25170 20216
+ 2078 19515
+ 937 12252
= 25172 25173
spec 22410 5283 22411
spec 25174 884 25175
refl 25168
law 25177
subst 25171 25167 25149 25176 25178
+ 25163 1
= 25180 24602
spec 20326 2487 20327
spec 25181 25161 25182
subst 25166 25168 25150 25179 25183
* 5 4666
* 282 4666
+ 25185 25186
* 17 24503
* 599 24503
+ 25188 25189
= 25190 1
+ 25160 25186
+ 25163 25189
= 25193 25180
= 25189 1
+ 1283 1138
+ 7577 4005
= 25197 1
+ 5283 1138
+ 937 4005
= 25200 19515
spec 20051 127 20052
refl 25199
law 25203
subst 25201 1138 884 25202 25204
+ 1 4005
= 25197 25206
refl 25196
law 25208
subst 25207 1283 5283 20053 25209
subst 25198 25199 25161 25205 25210
* 599 8
+ 7577 1554
= 25212 25213
spec 10805 1 10806
spec 25214 127 25215
subst 25195 25196 25161 25211 25216
refl 25192
law 25218
subst 25194 25186 25161 25217 25219
+ 1 25189
= 25190 25221
= 25188 1
+ 59 2487
+ 69 2078
= 25225 12253
refl 25224
law 25227
subst 25226 59 64 6748 25228
spec 19651 1 19652
spec 72 127 25230
subst 25223 25224 25160 25229 25231
refl 25187
law 25233
subst 25222 25185 25160 25232 25234
subst 25191 25192 25162 25220 25235
* 25157 1
+ 70 1554
= 25237 25238
* 150 1
+ 341 59
= 25240 25241
all 25242
spec 80 5 3123
spec 25243 282 25244
spec 25239 4666 25245
subst 25159 25187 25162 25236 25246
subst 25159 25162 25150 25184 25247
* 25155 128
* 25157 10378
= 25250 25237
refl 25249
law 25252
subst 25251 128 4666 24580 25253
* 1 10378
= 25152 25255
spec 3374 5 3375
refl 25151
law 25258
subst 25256 562 25155 25257 25259
subst 25154 25249 25156 25254 25260
subst 25154 25156 25150 25248 25261
subst 25153 25151 25150 25262 25259
+ 5283 2487
+ 64 25264
+ 884 25265
+ 937 2078
+ 6735 25267
+ 4999 25268
= 25269 1
+ 884 25264
+ 64 25271
+ 4999 25267
+ 6735 25273
= 25274 20216
= 25273 1
+ 884 2487
+ 5283 25277
+ 4999 2078
+ 937 25279
= 25280 19515
+ 4999 1
+ 1 4999
= 25282 25283
spec 15 884 3123
spec 25284 2487 25285
refl 25278
law 25287
subst 25281 25277 25148 25286 25288
+ 4999 19515
+ 937 25282
= 25290 25291
+ 7528 8
+ 7528 1
+ 5 25294
= 25293 25295
all 25296
spec 34 884 3123
spec 25297 5283 25298
spec 25292 2487 25299
subst 25276 25278 25149 25289 25300
refl 25272
law 25302
subst 25275 25271 25149 25301 25303
+ 4999 20216
+ 6735 25282
= 25305 25306
spec 25297 64 25298
spec 25307 25264 25308
subst 25270 25272 25150 25304 25309
* 562 1
+ 2487 25311
+ 884 25312
+ 4999 25138
= 25314 25282
= 25138 1
+ 64 5283
+ 2487 25317
+ 6735 937
+ 2078 25319
= 25320 1
+ 2487 5283
+ 64 25322
+ 2078 937
+ 6735 25324
= 25325 20216
spec 12254 5283 12255
refl 25323
law 25328
subst 25326 25322 25264 25327 25329
spec 24603 5283 24604
subst 25321 25323 25265 25330 25331
= 25138 12252
= 25137 1
* 25155 1
* 25157 5
= 25336 1
+ 59 1283
+ 69 7577
= 25339 1
+ 64 1283
+ 6735 7577
= 25342 20216
refl 25341
law 25344
subst 25343 1283 5283 20053 25345
= 25339 10774
refl 25338
law 25348
subst 25347 59 64 6748 25349
subst 25340 25341 25317 25346 25350
spec 25239 1 25245
subst 25337 25338 25317 25351 25352
= 25137 64
refl 25311
law 25355
subst 25354 562 25155 25257 25356
subst 25334 25335 25317 25353 25357
refl 25312
law 25359
subst 25333 25311 25317 25358 25360
subst 25316 25318 25265 25332 25361
refl 25313
law 25363
subst 25315 25312 25265 25362 25364
+ 1 25138
= 25139 25366
+ 1138 25312
refl 25368
law 25369
subst 25367 1138 884 25202 25370
subst 25147 25313 25266 25365 25371
subst 25147 25266 25150 25310 25372
subst 25147 25150 25151 25263 25373
subst 25141 128 17 25146 25374
subst 25131 562 142 25136 25375
mp 25127 25128 25376
intro 25377
mp 25124 3123 25378
intro 25379
gen 25380
mp 131 3123 25381
intro 25382
dne 25383
mp 25120 3123 25384
intro 25385
gen 25386
mp 146 3123 25387
intro 25388
dne 25389
intro 25390
intro 25391
gen 25392
gen 25393
gen 25394
gen 25395
mp 173 25116 25396
intro 25397
+ 14879 1
= 25399 148
imp 25400 89
all 25401
imp 25402 89
+ 1141 1
= 25404 14879
imp 25405 89
all 25406
imp 25407 89
+ 14879 8
= 25409 148
spec 25406 8 3123
+ 1141 18
= 25412 4666
+ 5897 1
= 25412 25414
= 25412 1
+ 5 14909
+ 1 25417
+ 562 128
+ 5897 10378
= 1 25420
= 25420 1
+ 25155 4666
+ 25157 24503
= 25424 1
+ 1 14909
+ 5 25426
spec 32 14909 19842
+ 282 4666
+ 5 25429
+ 599 24503
+ 17 25431
= 25432 25
= 25431 1
+ 1 14879
+ 5 1141
= 25436 8
spec 3374 127 3375
refl 25435
law 25439
subst 25437 14879 14909 25438 25440
+ 606 8
+ 5 2178
= 25442 25443
all 25444
spec 34 282 3123
spec 25445 1 25446
spec 9995 127 25447
subst 25434 25435 25426 25441 25448
refl 25430
law 25450
subst 25433 25429 25426 25449 25451
+ 25157 1
+ 17 1503
= 25453 25454
spec 19544 282 19545
spec 25455 4666 25456
subst 25425 25430 25427 25452 25457
subst 25425 25427 25418 25428 25458
+ 25155 128
+ 25157 10378
= 25461 25453
refl 25460
law 25463
subst 25462 128 4666 24580 25464
+ 1 10378
= 25420 25466
refl 25419
law 25468
subst 25467 562 25155 25257 25469
subst 25422 25460 25423 25465 25470
subst 25422 25423 25418 25459 25471
subst 25421 25419 25418 25472 25469
+ 14909 13
+ 142 599
+ 25475 10450
= 25476 1
+ 1 25155
+ 127 25478
+ 5 25157
+ 142 25480
= 25481 1
+ 127 25155
+ 1 25483
+ 142 25157
+ 5 25485
= 25486 8
+ 142 25
= 25488 25069
spec 19982 5 19983
spec 25489 282 25490
refl 25484
law 25492
subst 25487 25483 25417 25491 25493
spec 14918 25155 19990
subst 25482 25484 25418 25494 25495
+ 282 13
+ 127 25497
+ 599 10450
+ 142 25499
= 25500 143
= 25499 1
+ 1 562
+ 5 5897
= 25504 8
refl 25503
law 25506
subst 25505 562 25155 25257 25507
spec 9995 5 25447
subst 25502 25503 25478 25508 25509
refl 25498
law 25511
subst 25501 25497 25478 25510 25512
+ 25475 1
+ 142 1503
= 25514 25515
= 10524 19979
all 25517
spec 23 127 3123
spec 25518 282 25519
spec 25516 13 25520
subst 25477 25498 25479 25513 25521
subst 25477 25479 25418 25496 25522
+ 14909 8
+ 25475 18
= 25525 25514
refl 25524
law 25527
subst 25526 8 13 10476 25528
+ 1 18
= 25412 25530
refl 25409
law 25532
subst 25531 14879 14909 25438 25533
subst 25416 25524 25474 25529 25534
subst 25416 25474 25418 25523 25535
subst 25416 25418 25419 25473 25536
subst 25415 128 17 25146 25537
subst 25413 562 142 25136 25538
mp 25410 25411 25539
intro 25540
mp 25408 3123 25541
intro 25542
gen 25543
mp 131 3123 25544
intro 25545
dne 25546
mp 25403 3123 25547
intro 25548
gen 25549
mp 146 3123 25550
intro 25551
dne 25552
intro 25553
intro 25554
gen 25555
gen 25556
gen 25557
gen 25558
mp 160 25398 25559
intro 25560
= 14916 17
spec 8822 8 3123
+ 282 18
= 25564 1
= 25564 13
= 1 17159
subst 25567 10378 127 3123 17277
subst 4572 127 10378 25568 4651
+ 1 24503
+ 17159 5
= 1 25571
= 25571 1
+ 17440 5
= 25574 1
+ 5 8950
spec 32 142 19842
+ 17 562
= 25578 25
spec 3405 1 3406
refl 14917
law 25581
subst 25579 143 8950 25580 25582
+ 17440 1
+ 17 1344
= 25584 25585
spec 19544 142 19545
spec 25586 1 25587
subst 25575 14917 25576 25583 25588
subst 25575 25576 25570 25577 25589
= 25571 13
spec 3405 5 3406
refl 10513
law 25593
subst 25591 10378 24503 25592 25594
subst 25573 25090 25570 25590 25595
subst 25572 10513 25570 25596 25594
+ 142 13
+ 282 10450
= 25599 1
+ 5 17159
= 25601 8
refl 25466
law 25603
subst 25602 10378 24503 25592 25604
spec 9996 1 9997
spec 19981 5 25606
subst 25600 25466 25570 25605 25607
= 25564 1344
refl 14916
law 25610
subst 25609 8 13 10476 25611
subst 25565 25598 25570 25608 25612
subst 25565 25570 10513 25597 25613
subst 25566 10378 127 25569 25614
subst 25565 128 17 25146 25615
mp 25562 25563 25616
intro 25617
mp 8824 3123 25618
intro 25619
gen 25620
mp 131 3123 25621
intro 25622
dne 25623
mp 1329 3123 25624
intro 25625
gen 25626
mp 131 3123 25627
intro 25628
dne 25629
intro 25630
intro 25631
gen 25632
gen 25633
gen 25634
mp 141 25561 25635
intro 25636
= 9550 1
spec 121 0 3123
= 4673 1
subst 25640 5 1 3123 9552
mp 25638 25639 25641
intro 25642
intro 25643
gen 25644
gen 25645
mp 126 25637 25646
intro 25647
= 11587 208
spec 115 51 3123
= 1 6
subst 25651 208 319 11615 24887
subst 11592 319 208 25652 11589
mp 25649 25650 25653
intro 25654
gen 25655
mp 118 25648 25656
intro 25657
spec 110 1 3123
mp 3 25659 8508
intro 25660
gen 25661
mp 113 25658 25662
intro 25663
= 11593 1
spec 105 0 3123
mp 25665 25666 11598
intro 25667
gen 25668
mp 108 25664 25669
intro 25670
= 4662 0
spec 100 0 3123
mp 25672 25673 4904
intro 25674
gen 25675
mp 103 25671 25676
intro 25677
spec 95 1 3123
mp 56 25679 11510
intro 25680
gen 25681
mp 98 25678 25682
intro 25683
spec 90 51 3123
mp 53 25685 19695
intro 25686
gen 25687
mp 93 25684 25688
intro 25689
* 69 208
* 17 236
= 25691 25692
imp 84 25693
all 25694
* 59 0
* 5 4662
= 25696 25697
ind 84
* 69 0
= 25700 1
= 8296 70
= 1 2501
refl 4662
law 25704
subst 25703 4662 0 4904 25705
refl 2501
law 25707
subst 25702 0 4662 25706 25708
= 1 8296
mul0 5
law 25711
subst 25710 2501 0 25712 25708
subst 4310 2501 25697 25709 25713
mul0 59
law 25715
subst 25701 0 25697 25714 25716
mp 25698 25699 25717
* 436 6
= 25719 1
+ 82 69
* 436 5
+ 25722 436
= 25723 1
+ 83 69
+ 22625 436
= 25726 1
+ 59 5
* 17 25728
+ 69 17
* 127 25730
= 25731 341
= 1 24477
mulS 5 1
law 25734
refl 236
law 25736
subst 25733 236 25728 25735 25737
refl 25729
law 25739
subst 25732 25728 236 25738 25740
= 1 25731
* 127 1730
+ 22625 341
= 25743 25744
spec 20391 59 20392
spec 25745 5 25746
subst 25742 25729 25725 25747 25740
subst 25727 25729 25692 25741 25748
= 25723 21788
refl 25721
law 25751
subst 25750 82 83 3123 25752
subst 25724 25725 25692 25749 25753
mulS 69 1
law 25755
subst 25720 25721 25692 25754 25756
intro 25757
gen 25758
mp 25695 25718 25759
gen 25760
gen 25761
mp 87 25690 25762
intro 25763
* 2277 5
= 25765 1
* 1 18
* 5 2277
= 25768 1
+ 1379 64
+ 2487 6735
= 25771 1
+ 70 64
+ 163 6735
= 25774 8256
spec 66 1 3123
spec 65 5 25776
refl 25773
law 25778
subst 25775 64 59 25777 25779
= 25771 24556
spec 65 17 25776
refl 25770
law 25783
subst 25781 1379 70 25782 25784
subst 25772 25773 77 25780 25785
* 5 128
+ 2487 59
= 25787 25788
spec 73 17 19687
spec 25789 5 25790
subst 25769 25770 77 25786 25791
* 2277 1
* 1 2277
= 25793 25794
spec 66 18 3123
spec 25795 1 25796
subst 25766 25767 77 25792 25797
gen 25798
gen 25799
gen 25800
mp 81 25764 25801
intro 25802
* 17 24681
+ 69 235
= 25804 25805
imp 72 25806
all 25807
* 5 11593
+ 59 2501
= 25809 25810
ind 72
* 17 9550
= 25813 1
= 69 1
+ 59 0
+ 69 0
= 25817 1730
refl 25816
law 25819
subst 25818 0 2501 25713 25820
= 1 25817
add0 59
law 25823
subst 25822 25816 59 25824 25820
subst 25815 25816 25810 25821 25825
= 25813 70
refl 25809
law 25828
subst 25827 11593 1 11598 25829
subst 25814 59 25810 25826 25830
mp 25811 25812 25831
* 127 24696
= 25833 1
* 17 9
* 127 24694
= 25836 1
+ 68 17
* 127 18
+ 25839 127
= 25840 1
+ 71 17
+ 436 163
+ 25843 127
= 25844 1
+ 70 17
+ 69 25846
+ 163 127
+ 436 25848
= 25849 1924
mulS 17 1
law 25851
subst 24398 235 25846 25852 24400
refl 25847
law 25854
subst 25850 25846 235 25853 25855
+ 25843 1
+ 436 8256
= 25857 25858
+ 8561 1
+ 1955 8
= 25860 25861
all 25862
spec 23 69 3123
spec 25863 70 25864
spec 25859 17 25865
subst 25845 25847 25805 25856 25866
= 25840 4666
refl 25838
law 25869
subst 25868 68 71 3123 25870
subst 25841 25842 25805 25867 25871
mulS 17 8
law 25873
subst 25837 25838 25805 25872 25874
= 25833 341
refl 25804
law 25877
subst 25876 24681 9 24699 25878
subst 25834 25835 25805 25875 25879
intro 25880
gen 25881
mp 25808 25832 25882
gen 25883
gen 25884
mp 75 25803 25885
intro 25886
= 236 23477
imp 65 25888
all 25889
= 4662 48
ind 65
= 2501 1
subst 12622 48 0 12621 12624
subst 25893 0 48 25894 4904
mp 25891 25892 25895
= 24477 1
= 25730 1
+ 64 5
* 6 17
= 1 25900
spec 62 1 3123
spec 61 5 25902
refl 23477
law 25904
subst 25901 23477 25899 25903 25905
= 25730 42
refl 25728
law 25908
subst 25907 59 64 3123 25909
subst 25898 25899 23477 25906 25910
subst 25897 25728 23477 25911 25735
intro 25912
gen 25913
mp 25890 25896 25914
gen 25915
mp 67 25887 25916
intro 25917
* 6 208
+ 236 208
= 25919 25920
imp 61 25921
all 25922
+ 4662 0
= 23595 25924
ind 61
= 23599 1
+ 2501 0
= 1 25928
add0 4662
law 25930
refl 25924
law 25932
subst 25929 25924 4662 25931 25933
subst 4310 4662 25924 25934 25706
subst 25927 0 25924 25935 23603
mp 25925 25926 25936
* 183 6
= 25938 1
+ 8854 183
= 25940 1
+ 60 6
+ 69 5
+ 25943 183
= 25944 1
+ 60 5
s 25946
+ 25943 17
s 25948
= 25949 1
+ 25728 1
s 25951
+ 25730 5
s 25953
= 25954 1
+ 25728 208
+ 25730 6
= 25957 24911
refl 25956
law 25959
subst 25958 25728 236 25738 25960
= 1 25957
addS 25728 1
law 25963
subst 25962 25956 25952 25964 25960
subst 25955 25956 25920 25961 25965
= 25949 208
+ 25943 1
+ 1730 5
= 25968 25969
+ 532 1
+ 1924 5
= 25971 25972
all 25973
spec 29 59 3123
spec 25974 1 25975
spec 25970 5 25976
refl 25947
law 25978
subst 25967 25946 25951 25977 25979
subst 25950 25952 25920 25966 25980
addS 60 5
law 25982
subst 25945 25947 25920 25981 25983
= 25940 24915
subst 25985 58 60 3123 23723
subst 25941 25942 25920 25984 25986
mulS 6 1
law 25988
subst 25939 23721 25920 25987 25989
intro 25990
gen 25991
mp 25923 25937 25992
gen 25993
mp 63 25918 25994
intro 25995
* 51 208
= 25997 208
imp 56 25998
all 25999
* 51 0
= 26001 0
ind 56
mul0 51
law 26004
mp 26002 26003 26005
* 51 6
= 26007 1
+ 55 51
+ 248 51
= 26010 1
+ 55 0
s 26012
+ 248 0
s 26014
= 26015 1
subst 11608 55 1 3123 11610
= 26015 208
add0 55
law 26019
refl 26013
law 26021
subst 26018 26012 55 26020 26022
subst 26016 11577 208 26017 26023
addS 55 0
law 26025
subst 26011 26013 208 26024 26026
mulS 51 1
law 26028
subst 26008 26009 208 26027 26029
intro 26030
gen 26031
mp 26000 26006 26032
mp 57 25996 26033
intro 26034
= 19635 1
+ 4662 1
+ 2501 5
= 26038 1
= 26038 13
refl 26037
law 26041
subst 26040 4662 0 4904 26042
subst 26039 2 1 8508 26043
mulS 1 0
law 26045
subst 26036 26037 1 26044 26046
gen 26047
mp 54 26035 26048
intro 26049
* 0 208
= 26051 0
imp 49 26052
all 26053
* 0 0
= 26055 0
ind 49
mul0 0
law 26058
mp 26056 26057 26059
* 0 6
= 26061 1
+ 48 0
+ 8511 0
= 26064 1
add0 48
law 26066
subst 26065 48 0 3123 26067
mulS 0 1
law 26069
subst 26062 26063 0 26068 26070
intro 26071
gen 26072
mp 26054 26060 26073
mp 50 26050 26074
intro 26075
= 128 25
imp 26077 15266
= 143 8
imp 26079 8580
all 26080
spec 40 17 3123
spec 26081 5 26082
spec 26078 1 26083
= 150 1
= 10004 1
spec 14 5 11588
subst 26086 13 8 26087 3123
subst 26085 42 8 26088 10039
mp 36 26084 26089
intro 26090
gen 26091
gen 26092
gen 26093
mp 47 26076 26094
intro 26095
+ 17 208
= 26097 24681
imp 26098 37
imp 38 26099
all 26100
= 9550 11593
imp 26102 119
ind 38
subst 25640 11593 1 11598 3123
subst 1970 9550 1 26105 24927
intro 26106
mp 26103 26104 26107
= 24963 9
inj 25 8
law 26110
+ 127 6
= 26112 1
subst 26113 24681 9 24699 3123
= 1 26112
addS 17 1
law 26116
refl 26097
law 26118
subst 26115 26097 24963 26117 26119
subst 24966 26097 9 26114 26120
mp 26109 26111 26121
mp 36 3123 26122
intro 26123
intro 26124
gen 26125
mp 26101 26108 26126
gen 26127
gen 26128
mp 41 26096 26129
intro 26130
+ 127 18
= 26132 1
+ 2277 5
= 26134 1
+ 10450 1
+ 10577 1
= 26137 20243
spec 19544 17 19545
spec 26138 1 26139
= 26134 13
spec 4667 5 4668
refl 19
law 26143
subst 26141 18 10450 26142 26144
subst 26135 26136 31 26140 26145
= 1 26134
+ 2277 1
= 26148 20242
spec 14933 5 14934
spec 26149 1 26150
subst 26147 19 20 26151 26144
subst 26133 19 31 26146 26152
gen 26153
gen 26154
gen 26155
mp 35 26131 26156
intro 26157
+ 17 13
+ 150 17
= 1 26160
spec 14933 1 14934
spec 19543 5 26162
refl 26
law 26164
subst 26161 26 26159 26163 26165
= 26132 128
refl 20
law 26168
subst 26167 8 13 10476 26169
subst 26133 26159 26 26166 26170
subst 26135 20 26 26171 26151
gen 26172
gen 26173
gen 26174
mp 30 26158 26175
intro 26176
+ 18 208
+ 17 24681
= 26178 26179
imp 21 26180
all 26181
+ 8 0
+ 5 11593
= 26183 26184
ind 21
+ 18 0
= 26187 1
= 18 25
= 1 9550
refl 11593
law 26191
subst 26190 11593 1 11598 26192
refl 8
law 26194
subst 26189 1 11593 26193 26195
add0 8
law 26197
subst 26188 8 26184 26196 26198
mp 26185 26186 26199
+ 2277 6
= 26201 1
s 19
s 26134
= 26204 1
s 20
s 26132
= 26207 1
+ 17 9
+ 127 24694
= 26210 128
refl 26209
law 26212
subst 26211 9 24681 24702 26213
= 1 26210
addS 17 8
law 26216
subst 26215 26209 26206 26217 26213
subst 26208 26209 26179 26214 26218
= 26204 208
refl 26203
law 26221
subst 26220 19 20 3123 26222
subst 26205 26206 26179 26219 26223
addS 18 1
law 26225
subst 26202 26203 26179 26224 26226
intro 26227
gen 26228
mp 26182 26200 26229
gen 26230
gen 26231
mp 24 26177 26232
intro 26233
= 24681 21971
imp 14 26235
all 26236
= 11593 2
ind 14
= 1 10514
refl 2
law 26241
subst 26240 2 1 8508 26242
subst 25638 1 2 26243 11598
mp 26238 26239 26244
s 13
= 1 21974
spec 11 1 3123
spec 10 5 26248
subst 26247 21971 26246 26249 22019
= 24694 208
refl 9
law 26252
subst 26251 8 13 3123 26253
subst 24695 26246 21971 26250 26254
subst 24923 9 21971 26255 24699
intro 26256
gen 26257
mp 26237 26245 26258
gen 26259
mp 16 26234 26260
intro 26261
+ 6 208
s 24681
= 26263 26264
imp 10 26265
all 26266
+ 208 0
= 26268 11594
ind 10
+ 6 0
= 26271 1
subst 24868 1 11593 26193 24887
add0 208
law 26274
subst 26272 208 11594 26273 26275
mp 26269 26270 26276
+ 183 6
= 26278 1
s 7
s 21977
= 26281 1
s 9
s 24694
= 26284 208
refl 26283
law 26286
subst 26285 9 24681 24702 26287
= 26281 208
refl 26280
law 26290
subst 26289 7 9 3123 26291
subst 26282 26283 26264 26288 26292
addS 6 1
law 26294
subst 26279 26280 26264 26293 26295
intro 26296
gen 26297
mp 26267 26277 26298
gen 26299
mp 12 26262 26300
intro 26301
+ 0 208
= 26303 208
imp 3 26304
all 26305
+ 0 0
= 26307 0
ind 3
add0 0
law 26310
mp 26308 26309 26311
+ 0 6
= 26313 1
s 2
s 10514
= 26316 208
refl 26315
law 26318
subst 26317 2 1 3123 26319
addS 0 1
law 26321
subst 26314 26315 208 26320 26322
intro 26323
gen 26324
mp 26306 26312 26325
mp 4 26302 26326"
open RatValKernel.ReplayBlock
theorem goalOk : allowed RatValKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take RatValKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take RatValKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take RatValKernel.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take RatValKernel.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take RatValKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take RatValKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take RatValKernel.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take RatValKernel.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take RatValKernel.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take RatValKernel.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take RatValKernel.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take RatValKernel.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take RatValKernel.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take RatValKernel.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take RatValKernel.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take RatValKernel.Theory.pa part14.rest 12
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take RatValKernel.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take RatValKernel.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done RatValKernel.Theory.pa target part17.rest := by decide +kernel
theorem verified : RatValKernel.accept RatValKernel.Theory.pa target certificate := 
  finish RatValKernel.Theory.pa target certificate goalOk
    (link RatValKernel.Theory.pa target (start certificate) 24 result0
    (link RatValKernel.Theory.pa target part0.rest 11 result1
    (link RatValKernel.Theory.pa target part1.rest 9 result2
    (link RatValKernel.Theory.pa target part2.rest 5 result3
    (link RatValKernel.Theory.pa target part3.rest 2 result4
    (link RatValKernel.Theory.pa target part4.rest 2 result5
    (link RatValKernel.Theory.pa target part5.rest 1 result6
    (link RatValKernel.Theory.pa target part6.rest 5 result7
    (link RatValKernel.Theory.pa target part7.rest 6 result8
    (link RatValKernel.Theory.pa target part8.rest 7 result9
    (link RatValKernel.Theory.pa target part9.rest 9 result10
    (link RatValKernel.Theory.pa target part10.rest 9 result11
    (link RatValKernel.Theory.pa target part11.rest 7 result12
    (link RatValKernel.Theory.pa target part12.rest 7 result13
    (link RatValKernel.Theory.pa target part13.rest 6 result14
    (link RatValKernel.Theory.pa target part14.rest 12 result15
    (link RatValKernel.Theory.pa target part15.rest 7 result16
    (link RatValKernel.Theory.pa target part16.rest 1 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n3) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = (n2 * n5)))))))))))) :=
  RatValKernel.export_negative verified RatValKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n3))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n3 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (n4 = (n2 * n5)))))))))))) :=
  RatValKernel.export_correct verified RatValKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end RatValReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace RatValReplay
open RatValKernel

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

end RatValReplay
