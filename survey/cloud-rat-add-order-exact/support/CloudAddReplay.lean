-- Self-contained CloudAddKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CloudAddKernel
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

end CloudAddKernel



namespace CloudAddKernel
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

end CloudAddKernel



namespace CloudAddKernel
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

end CloudAddKernel



namespace CloudAddKernel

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

end CloudAddKernel



namespace CloudAddKernel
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

end CloudAddKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CloudAddKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CloudAddKernel.Term.var
  | "z" => some ``CloudAddKernel.Term.zero
  | "s" => some ``CloudAddKernel.Term.succ
  | "+" => some ``CloudAddKernel.Term.add
  | "*" => some ``CloudAddKernel.Term.mul
  | "bot" => some ``CloudAddKernel.Form.bot
  | "=" => some ``CloudAddKernel.Form.eq
  | "in" => some ``CloudAddKernel.Form.mem
  | "imp" => some ``CloudAddKernel.Form.imp
  | "all" => some ``CloudAddKernel.Form.allN
  | "allS" => some ``CloudAddKernel.Form.allS
  | "refl" => some ``CloudAddKernel.Law.refl
  | "inj" => some ``CloudAddKernel.Law.injective
  | "nz" => some ``CloudAddKernel.Law.nonzero
  | "add0" => some ``CloudAddKernel.Law.addZero
  | "addS" => some ``CloudAddKernel.Law.addSucc
  | "mul0" => some ``CloudAddKernel.Law.mulZero
  | "mulS" => some ``CloudAddKernel.Law.mulSucc
  | "?" => some ``CloudAddKernel.Proof.hole
  | "hyp" => some ``CloudAddKernel.Proof.hyp
  | "law" => some ``CloudAddKernel.Proof.law
  | "intro" => some ``CloudAddKernel.Proof.intro
  | "mp" => some ``CloudAddKernel.Proof.app
  | "dne" => some ``CloudAddKernel.Proof.dne
  | "gen" => some ``CloudAddKernel.Proof.genN
  | "genS" => some ``CloudAddKernel.Proof.genS
  | "spec" => some ``CloudAddKernel.Proof.specN
  | "specS" => some ``CloudAddKernel.Proof.specS
  | "subst" => some ``CloudAddKernel.Proof.subst
  | "ind" => some ``CloudAddKernel.Proof.ind
  | "comp" => some ``CloudAddKernel.Proof.comp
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

end CloudAddKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace CloudAddKernel.ReplayBlock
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

end CloudAddKernel.ReplayBlock


namespace CloudAddReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CloudAddKernel.Form :=
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
* 9 10
= 11 3
v n1
* 0 13
v n2
* 5 15
+ 14 16
+ 17 10
* 1 13
* 6 15
+ 19 20
+ 21 9
= 18 22
v n0
* 13 24
v n13
v n12
+ 26 27
= 25 28
bot
imp 29 30
all 31
imp 32 30
= 25 9
imp 34 30
all 35
imp 36 30
s 3
= 24 38
imp 37 39
imp 33 40
all 41
+ 0 1
= 25 43
imp 44 30
all 45
imp 46 30
= 25 10
imp 48 30
all 49
imp 50 30
imp 51 39
imp 47 52
all 53
v n4
* 55 24
= 56 10
imp 57 30
all 58
imp 59 30
v n5
= 56 61
imp 62 30
all 63
imp 64 30
= 25 61
imp 66 30
all 67
imp 68 30
imp 51 69
imp 37 70
all 71
imp 72 30
imp 65 73
imp 74 30
imp 75 30
imp 60 76
imp 77 30
+ 38 24
= 79 55
imp 80 30
all 81
imp 82 30
v n3
* 84 15
= 85 61
* 84 13
= 87 55
+ 6 9
= 25 89
imp 90 30
all 91
imp 92 30
= 25 55
imp 94 30
all 95
imp 96 30
+ 5 6
= 25 98
imp 99 30
all 100
imp 101 30
= 25 15
imp 103 30
all 104
imp 105 30
imp 69 106
imp 102 107
all 108
imp 109 30
imp 97 110
imp 111 30
imp 112 30
imp 93 113
imp 114 30
* 84 61
= 25 116
imp 117 30
all 118
imp 119 30
* 55 10
= 25 121
imp 122 30
all 123
imp 124 30
imp 125 106
imp 102 126
all 127
imp 128 30
imp 120 129
imp 130 30
imp 131 30
imp 93 132
imp 133 30
* 55 13
* 135 24
* 55 89
= 136 137
imp 138 30
all 139
imp 140 30
* 55 116
= 136 142
imp 143 30
all 144
imp 145 30
* 61 98
= 25 147
imp 148 30
all 149
imp 150 30
* 61 121
= 25 152
imp 153 30
all 154
imp 155 30
* 61 15
= 25 157
imp 158 30
all 159
imp 160 30
imp 156 161
imp 151 162
all 163
imp 164 30
imp 146 165
imp 166 30
imp 167 30
imp 141 168
imp 169 30
imp 170 30
imp 134 171
imp 172 30
imp 115 173
imp 88 174
imp 86 175
imp 83 176
imp 78 177
imp 54 178
imp 42 179
imp 23 180
imp 12 181
imp 8 182
imp 4 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191
all 192
all 193
all 194
all 195
= 25 84
imp 197 30
all 198
imp 199 30
imp 106 39
imp 200 201
all 202
* 15 38
* 3 13
+ 204 205
+ 206 24
* 3 38
+ 208 205
= 207 209
imp 210 30
all 211
imp 212 30
= 13 3
imp 39 30
imp 214 215
imp 216 30
imp 213 217
imp 203 218
all 219
all 220
imp 221 30
imp 196 222
imp 223 30"
noncomputable def certificate : CloudAddKernel.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 65 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 61 8
imp 100 95
all 101
imp 102 95
all 103
= 65 1
imp 105 95
all 106
imp 107 95
all 108
= 11 8
imp 110 95
all 111
imp 112 95
all 113
= 5 8
imp 115 95
all 116
imp 117 95
all 118
= 8 0
= 28 8
imp 121 95
all 122
imp 123 95
imp 120 124
all 125
all 126
v n3
+ 128 0
= 129 20
imp 130 95
all 131
imp 132 95
= 129 8
imp 134 95
all 135
imp 136 95
imp 124 137
imp 133 138
all 139
all 140
all 141
v n4
+ 143 0
= 144 128
imp 145 95
all 146
imp 147 95
+ 143 20
+ 149 0
+ 128 8
= 150 151
imp 152 95
all 153
imp 154 95
imp 124 155
imp 148 156
all 157
all 158
all 159
all 160
* 143 20
+ 162 0
* 128 8
= 163 164
imp 165 95
all 166
imp 167 95
imp 124 168
imp 148 169
all 170
all 171
all 172
all 173
+ 151 0
= 175 21
imp 176 95
all 177
imp 178 95
imp 179 133
all 180
all 181
all 182
s 20
+ 184 0
= 185 9
imp 186 95
all 187
imp 188 95
imp 124 189
all 190
all 191
= 10 8
imp 193 95
all 194
imp 195 95
imp 196 95
all 197
= 185 8
imp 199 95
all 200
imp 201 95
imp 120 95
imp 202 203
all 204
all 205
= 0 1
imp 207 95
s 0
= 8 209
imp 210 95
all 211
imp 212 95
imp 208 213
all 214
imp 124 95
= 11 20
imp 217 95
all 218
imp 219 95
imp 216 220
all 221
all 222
imp 203 202
imp 124 224
all 225
all 226
imp 220 120
imp 124 228
all 229
all 230
= 11 1
imp 232 207
all 233
all 234
* 20 209
* 8 209
= 236 237
imp 238 40
imp 133 239
all 240
all 241
all 242
all 239
all 244
all 245
imp 232 95
all 247
imp 248 95
imp 249 207
all 250
= 65 20
imp 252 95
all 253
imp 254 95
imp 255 255
imp 108 256
all 257
imp 258 95
imp 98 259
imp 260 95
imp 261 95
imp 108 262
imp 263 95
all 264
+ 57 0
= 266 8
imp 267 95
all 268
imp 269 95
imp 270 213
all 271
= 266 9
imp 273 95
all 274
imp 275 95
all 276
s 128
= 10 278
imp 279 95
all 280
imp 281 95
* 278 0
+ 283 8
= 284 20
imp 285 95
all 286
imp 287 95
imp 288 95
imp 282 289
imp 290 95
imp 291 95
all 292
imp 293 95
all 294
all 295
= 10 128
imp 297 95
all 298
imp 299 95
+ 75 0
= 301 128
imp 302 95
imp 300 303
imp 304 95
imp 305 95
all 306
imp 307 95
imp 308 95
all 309
imp 310 95
imp 270 311
all 312
all 313
= 20 1
= 0 128
imp 315 316
= 266 128
imp 318 95
all 319
imp 320 95
* 128 0
+ 322 8
= 323 143
imp 324 95
all 325
imp 326 95
imp 327 95
imp 300 328
imp 329 95
imp 321 330
imp 331 95
imp 317 332
imp 333 95
imp 305 334
all 335
all 336
all 337
all 338
= 8 1
= 0 20
imp 340 341
= 266 20
imp 343 95
all 344
imp 345 95
= 10 20
imp 347 95
all 348
imp 349 95
+ 76 8
= 351 128
imp 352 95
all 353
imp 354 95
imp 355 95
imp 350 356
imp 357 95
imp 346 358
imp 359 95
imp 342 360
imp 361 95
imp 362 95
all 363
imp 364 95
all 365
all 366
imp 189 124
all 368
all 369
= 65 128
imp 371 95
all 372
imp 373 95
= 65 143
imp 375 95
all 376
imp 377 95
imp 374 255
imp 378 379
all 380
imp 381 95
imp 255 382
imp 383 95
imp 384 95
imp 374 385
imp 386 95
imp 378 255
imp 374 388
all 389
imp 390 95
imp 374 391
imp 392 95
imp 393 95
imp 255 394
imp 395 95
imp 387 396
all 397
all 398
all 399
= 322 20
imp 401 95
all 402
imp 403 95
= 322 21
imp 405 95
all 406
imp 407 95
= 322 8
imp 409 95
all 410
imp 411 95
imp 408 412
imp 404 413
all 414
all 415
all 416
imp 408 404
imp 412 418
all 419
all 420
all 421
+ 20 164
+ 1 322
= 423 424
imp 425 95
all 426
imp 427 95
imp 428 95
all 429
imp 430 95
= 76 8
imp 432 95
all 433
imp 434 95
imp 431 435
all 436
all 437
v n5
* 439 8
+ 143 440
* 439 0
+ 128 442
= 441 443
imp 444 95
all 445
imp 446 95
imp 447 95
all 448
imp 449 95
+ 128 440
+ 20 442
= 451 452
imp 453 95
all 454
imp 455 95
imp 456 95
all 457
imp 458 95
= 441 452
imp 460 95
all 461
imp 462 95
imp 463 95
all 464
imp 465 95
imp 459 466
imp 450 467
all 468
all 469
all 470
all 471
* 143 8
+ 128 473
* 143 0
+ 20 475
= 474 476
imp 477 95
all 478
imp 479 95
imp 480 95
all 481
imp 482 95
+ 20 473
+ 128 475
= 484 485
imp 486 95
all 487
imp 488 95
imp 489 95
all 490
imp 491 95
imp 483 492
all 493
all 494
all 495
= 475 128
imp 497 95
all 498
imp 499 95
imp 483 459
imp 500 501
all 502
all 503
all 504
all 505
imp 435 431
all 507
all 508
= 65 439
imp 510 95
all 511
imp 512 95
imp 513 255
imp 378 514
all 515
imp 516 95
imp 378 517
imp 518 95
imp 519 95
imp 374 520
imp 521 95
imp 374 514
all 523
imp 524 95
imp 378 525
imp 526 95
imp 527 95
imp 255 528
imp 529 95
imp 522 530
imp 450 531
all 532
all 533
all 534
all 535
imp 315 340
= 10 143
imp 538 95
all 539
imp 540 95
* 128 20
+ 542 0
= 543 143
imp 544 95
imp 541 545
imp 546 95
imp 547 95
all 548
imp 549 95
imp 321 550
imp 551 95
imp 537 552
imp 553 95
imp 305 554
all 555
all 556
all 557
all 558
imp 340 207
imp 346 308
imp 561 95
imp 560 562
imp 563 95
imp 564 95
all 565
imp 566 95
all 567
all 568
imp 216 350
all 570
all 571
s 143
+ 573 0
s 439
= 574 575
imp 576 95
all 577
imp 578 95
* 573 8
+ 580 128
= 581 439
* 573 0
+ 583 20
= 584 439
imp 585 220
imp 582 586
imp 579 587
all 588
all 589
all 590
all 591
all 592
all 593
+ 278 0
= 595 439
imp 596 95
all 597
imp 598 95
* 143 128
+ 600 20
= 601 439
imp 602 95
imp 599 603
imp 604 95
= 10 439
imp 606 95
all 607
imp 608 95
+ 473 0
= 610 439
imp 611 95
imp 609 612
imp 613 95
= 128 8
= 20 0
imp 616 95
imp 615 617
imp 618 95
imp 614 619
imp 605 620
all 621
all 622
all 623
all 624
all 625
all 626
imp 334 305
imp 554 628
imp 321 629
all 630
all 631
all 632
all 633
imp 334 302
imp 554 635
all 636
all 637
all 638
all 639
+ 143 322
= 423 641
imp 642 95
all 643
imp 644 95
imp 645 95
all 646
imp 647 95
imp 362 648
all 649
all 650
all 651
= 128 1
= 8 20
imp 653 654
= 266 143
imp 656 95
all 657
imp 658 95
= 185 143
imp 660 95
all 661
imp 662 95
+ 475 20
= 664 128
imp 665 95
all 666
imp 667 95
imp 668 95
imp 663 669
imp 670 95
imp 659 671
imp 672 95
imp 655 673
imp 674 95
imp 513 388
all 676
imp 677 95
imp 374 678
imp 679 95
imp 680 95
imp 378 681
imp 682 95
imp 530 683
imp 675 684
all 685
all 686
all 687
all 688
= 28 128
imp 690 95
all 691
imp 692 95
imp 387 95
all 694
imp 695 95
imp 693 696
all 697
all 698
all 699
all 696
all 701
imp 435 412
imp 404 703
all 704
all 705
all 706
* 542 0
= 708 164
imp 709 95
all 710
imp 711 95
imp 435 712
all 713
all 714
all 715
imp 315 95
imp 712 435
imp 717 718
all 719
all 720
all 721
= 322 439
imp 723 95
all 724
imp 725 95
= 322 143
imp 727 95
all 728
imp 729 95
v n6
= 65 731
imp 732 95
all 733
imp 734 95
imp 513 378
imp 735 736
all 737
imp 738 95
imp 730 739
imp 740 95
imp 741 95
imp 726 742
imp 743 95
* 20 439
= 65 745
imp 746 95
all 747
imp 748 95
* 20 143
= 65 750
imp 751 95
all 752
imp 753 95
* 20 128
= 65 755
imp 756 95
all 757
imp 758 95
imp 754 759
imp 749 760
imp 744 761
all 762
all 763
all 764
all 765
all 766
imp 120 435
all 768
all 769
= 0 57
imp 255 771
imp 374 772
all 773
= 61 20
imp 775 95
all 776
imp 777 95
= 65 57
imp 779 95
all 780
imp 781 95
imp 255 782
imp 374 783
all 784
imp 785 95
imp 103 786
imp 787 95
imp 788 95
imp 778 789
imp 790 95
imp 774 791
all 792
all 793
= 322 75
imp 795 95
all 796
imp 797 95
imp 404 798
all 799
all 800
all 801
imp 374 771
imp 255 803
all 804
= 65 542
imp 806 95
all 807
imp 808 95
imp 809 374
imp 374 809
imp 811 95
imp 810 812
imp 813 95
imp 805 814
all 815
all 816
all 817
imp 378 771
imp 255 819
all 820
imp 809 255
imp 255 809
imp 823 95
imp 822 824
imp 825 95
imp 821 826
all 827
all 828
all 829
imp 378 772
all 831
imp 774 832
imp 404 833
all 834
all 835
all 836
imp 774 805
all 838
all 839
= 28 75
imp 841 95
all 842
imp 843 95
imp 270 844
all 845
all 846
imp 208 124
imp 435 848
all 849
all 850
= 54 8
imp 852 95
all 853
imp 854 95
imp 855 207
all 856
imp 255 120
imp 435 858
all 859
all 860
imp 782 771
all 862
= 266 75
imp 864 95
all 865
imp 866 95
imp 270 867
imp 346 868
all 869
all 870
imp 412 408
imp 404 872
all 873
all 874
all 875
= 76 143
imp 877 95
all 878
imp 879 95
= 76 128
imp 881 95
all 882
imp 883 95
imp 378 374
imp 513 885
all 886
imp 887 95
imp 884 888
imp 889 95
imp 890 95
imp 880 891
imp 892 95
* 8 20
* 894 0
* 8 143
= 895 896
imp 897 95
all 898
imp 899 95
* 8 128
= 895 901
imp 902 95
all 903
imp 904 95
all 761
imp 906 95
imp 905 907
imp 908 95
imp 909 95
imp 900 910
imp 911 95
imp 893 912
all 913
all 914
all 915
all 916
imp 202 95
imp 918 220
all 919
all 920
+ 128 20
= 922 11
imp 616 923
imp 615 924
all 925
all 926
all 927
all 928
= 209 266
all 930
* 1 20
+ 932 0
= 8 933
imp 120 934
all 935
all 936
all 937
= 542 65
imp 616 939
imp 615 940
all 941
all 942
all 943
all 944
* 439 143
= 946 20
* 439 128
= 948 8
+ 475 128
* 439 950
= 951 351
imp 949 952
imp 947 953
all 954
all 955
all 956
all 957
all 958
all 959
+ 731 439
= 961 20
+ 143 128
= 963 8
* 731 0
+ 965 143
+ 442 128
+ 966 967
= 968 351
imp 964 969
imp 962 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
= 65 600
imp 979 95
all 980
imp 981 95
imp 982 772
all 983
imp 774 984
imp 832 985
all 986
all 987
all 988
= 75 143
imp 881 774
imp 990 991
imp 321 992
imp 744 993
all 994
all 995
all 996
all 997
all 998
imp 340 95
imp 1000 207
imp 105 1001
all 1002
all 1003
= 75 1
= 65 922
imp 1006 95
all 1007
imp 1008 95
imp 255 95
imp 374 1010
imp 1011 95
imp 1009 1012
imp 1005 1013
all 1014
all 1015
all 1016
* 731 439
= 1018 1
= 600 1
+ 731 143
+ 1021 8
+ 439 128
+ 1023 20
= 1022 1024
+ 439 143
= 65 1026
imp 1027 95
all 1028
imp 1029 95
v n7
+ 1031 731
= 65 1032
imp 1033 95
all 1034
imp 1035 95
imp 1009 1036
imp 1030 1037
imp 1025 1038
imp 1005 1039
imp 1020 1040
imp 1019 1041
all 1042
all 1043
all 1044
all 1045
all 1046
all 1047
all 1048
v n8
* 1050 1031
= 1051 1
* 1050 8
* 731 20
+ 1053 1054
+ 1055 128
* 1031 8
* 439 20
+ 1057 1058
+ 1059 143
= 1056 1060
* 1032 128
= 65 1062
imp 1063 95
all 1064
imp 1065 95
v n9
+ 1067 1050
* 1068 20
= 65 1069
imp 1070 95
all 1071
imp 1072 95
imp 1030 1073
imp 1066 1074
imp 1061 1075
imp 1020 1076
imp 1019 1077
imp 1052 1078
all 1079
all 1080
all 1081
all 1082
all 1083
all 1084
all 1085
all 1086
all 1087
v n10
* 1089 1067
= 1090 1
* 1089 0
+ 1092 1053
+ 1093 439
* 1067 0
+ 1095 1057
+ 1096 731
= 1094 1097
v n12
v n11
+ 1099 1100
= 65 1101
imp 1102 95
all 1103
imp 1104 95
imp 735 771
imp 1105 1106
all 1107
+ 1089 1067
= 65 1109
imp 1110 95
all 1111
imp 1112 95
imp 513 771
imp 1113 1114
all 1115
+ 1050 1031
= 65 1117
imp 1118 95
all 1119
imp 1120 95
imp 1121 803
all 1122
imp 881 1123
imp 990 1124
imp 321 1125
imp 744 1126
imp 1116 1127
imp 1108 1128
imp 1098 1129
imp 1019 1130
imp 1052 1131
imp 1091 1132
all 1133
all 1134
all 1135
all 1136
all 1137
all 1138
all 1139
all 1140
all 1141
all 1142
all 1143
imp 1030 1066
imp 1073 1145
imp 1061 1146
imp 1020 1147
imp 1019 1148
imp 1052 1149
all 1150
all 1151
all 1152
all 1153
all 1154
all 1155
all 1156
all 1157
all 1158
imp 1121 772
all 1160
imp 881 1161
imp 990 1162
imp 321 1163
imp 744 1164
imp 1116 1165
imp 1108 1166
imp 1098 1167
imp 1019 1168
imp 1052 1169
imp 1091 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
* 20 57
* 1 8
+ 1183 1184
+ 1185 0
* 1 57
+ 1187 1184
= 1186 1188
imp 1189 95
all 1190
imp 1191 95
imp 771 95
imp 340 1193
imp 1194 95
imp 1192 1195
imp 774 1196
all 1197
all 1198
* 1100 1089
= 1200 1
* 1067 1050
= 1202 1
* 1031 731
= 1204 1
* 1100 8
* 1067 20
+ 1206 1207
+ 1208 731
* 1089 8
* 1050 20
+ 1210 1211
+ 1212 1031
= 1209 1213
v n13
+ 1215 1099
= 65 1216
imp 1217 95
all 1218
imp 1219 95
= 65 1031
imp 1221 95
all 1222
imp 1223 95
imp 1224 771
imp 1220 1225
all 1226
+ 1100 1089
= 65 1228
imp 1229 95
all 1230
imp 1231 95
imp 1232 1106
all 1233
= 475 731
imp 1235 95
all 1236
imp 1237 95
= 475 439
imp 1239 95
all 1240
imp 1241 95
imp 735 513
imp 1224 1243
all 1244
imp 1245 95
imp 1242 1246
imp 1247 95
imp 1248 95
imp 1238 1249
imp 1250 95
= 542 439
= 164 143
= 65 1068
imp 1254 95
all 1255
imp 1256 95
imp 1257 514
all 1258
imp 1259 95
imp 378 1260
imp 1261 95
imp 1262 95
imp 1121 1263
imp 1264 95
* 128 439
= 65 1266
imp 1267 95
all 1268
imp 1269 95
* 143 731
= 65 1271
imp 1272 95
all 1273
imp 1274 95
imp 1275 255
imp 1257 1276
all 1277
imp 1278 95
imp 1270 1279
imp 1280 95
imp 1281 95
imp 1121 1282
imp 1283 95
* 473 0
* 143 1117
= 1285 1286
imp 1287 95
all 1288
imp 1289 95
* 143 1266
= 1285 1291
imp 1292 95
all 1293
imp 1294 95
* 439 1068
= 65 1296
imp 1297 95
all 1298
imp 1299 95
* 439 1271
= 65 1301
imp 1302 95
all 1303
imp 1304 95
= 65 1058
imp 1306 95
all 1307
imp 1308 95
imp 1305 1309
imp 1300 1310
all 1311
imp 1312 95
imp 1295 1313
imp 1314 95
imp 1315 95
imp 1290 1316
imp 1317 95
imp 1318 95
imp 1284 1319
imp 1320 95
imp 1265 1321
imp 1253 1322
imp 1252 1323
imp 659 1324
imp 1251 1325
imp 1234 1326
imp 1227 1327
imp 1214 1328
imp 1205 1329
imp 1203 1330
imp 1201 1331
all 1332
all 1333
all 1334
all 1335
all 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
hyp
mp 1121 1345 1345
intro 1346
intro 1347
mp 1264 1345 1348
intro 1349
dne 1350
mp 1121 1345 1351
* 128 75
* 143 542
= 1354 0
* 20 164
* 128 162
= 1357 322
refl 1356
law 1359
subst 1358 164 143 1345 1360
* 8 755
= 0 1357
= 1357 0
* 20 901
* 128 750
= 1366 0
* 894 128
* 755 0
* 20 322
= 1369 1370
* 164 0
* 128 65
= 1372 1373
all 1374
spec 92 8 1345
spec 1375 20 1376
spec 1371 128 1377
* 75 128
* 542 143
* 0 143
= 1380 1381
* 0 128
= 322 1383
spec 72 20 1345
spec 1384 8 1385
refl 1379
law 1387
subst 1382 75 894 1386 1388
= 0 1380
* 128 76
= 708 1391
* 143 65
= 1285 1393
all 1394
spec 92 20 1345
spec 1395 8 1396
spec 1392 128 1397
subst 1390 1379 1365 1398 1388
subst 1367 1379 1368 1389 1399
subst 1367 1368 1362 1378 1400
= 475 1381
spec 72 128 1345
spec 1402 8 1403
subst 1358 164 901 1404 1360
subst 1364 1365 1362 1401 1405
subst 1363 1356 1362 1406 1360
* 128 894
* 143 755
= 1409 0
* 8 542
* 20 600
= 1412 76
spec 1402 20 1403
refl 1411
law 1415
subst 1413 542 755 1414 1416
* 901 20
* 750 0
* 20 475
= 1419 1420
spec 1375 128 1376
spec 1421 20 1422
* 164 20
* 162 128
= 1425 1383
refl 1424
law 1427
subst 1426 164 901 1404 1428
= 0 1425
* 162 0
* 143 76
= 1431 1432
* 440 0
* 439 65
= 1434 1435
all 1436
spec 92 128 1345
spec 1437 8 1438
spec 1433 20 1439
subst 1430 1424 1408 1440 1428
subst 1410 1424 1418 1429 1441
subst 1410 1418 1411 1423 1442
subst 1410 1411 1362 1417 1443
= 1354 475
refl 1353
law 1446
subst 1445 75 894 1386 1447
subst 1355 1408 1362 1444 1448
subst 1355 1362 1356 1407 1449
subst 1355 1356 750 1361 1450
= 76 439
imp 1452 95
all 1453
imp 1454 95
= 76 440
imp 1456 95
all 1457
imp 1458 95
imp 1455 1459
spec 801 0 1345
spec 800 128 1461
spec 1460 75 1462
mp 1262 1345 1345
intro 1464
intro 1465
mp 1264 1345 1466
intro 1467
dne 1468
mp 378 1345 1345
intro 1470
intro 1471
mp 1261 1469 1472
intro 1473
dne 1474
mp 378 1463 1475
subst 435 1353 750 1451 1476
mp 1270 1345 1477
imp 735 374
imp 1113 1479
all 1480
imp 1481 95
imp 1455 1482
= 76 1068
imp 1484 95
all 1485
imp 1486 95
imp 1483 95
imp 1488 95
imp 1487 1489
mp 1488 1345 1345
intro 1491
intro 1492
mp 1490 1345 1493
intro 1494
dne 1495
mp 1481 1345 1345
intro 1497
intro 1498
mp 1483 1496 1499
intro 1500
dne 1501
spec 1480 0 1502
mp 1257 1503 1345
* 439 600
= 65 1505
imp 1506 95
all 1507
imp 1508 95
imp 1509 513
imp 513 1509
imp 1511 95
imp 1510 1512
= 65 946
imp 1514 95
all 1515
imp 1516 95
imp 1517 771
imp 255 1518
all 1519
= 65 1018
imp 1521 95
all 1522
imp 1523 95
imp 1524 771
imp 255 1525
all 1526
* 731 946
= 65 1528
imp 1529 95
all 1530
imp 1531 95
imp 1532 735
imp 735 1532
imp 1534 95
imp 1533 1535
imp 1536 95
imp 1527 1537
* 1031 20
= 65 1539
imp 1540 95
all 1541
imp 1542 95
imp 1543 1224
imp 1224 1543
imp 1545 95
imp 1544 1546
imp 1547 95
imp 805 1548
all 1549
spec 817 143 1345
spec 1550 542 1551
spec 1538 0 1552
imp 1113 1518
all 1554
= 76 1109
imp 1556 95
all 1557
imp 1558 95
imp 1232 772
all 1560
imp 1561 774
imp 1559 1562
spec 836 0 1345
spec 835 1117 1564
spec 1563 542 1565
mp 1257 1566 1345
imp 1113 771
imp 1517 1568
all 1569
imp 1524 772
all 1571
imp 1572 1527
spec 839 542 1345
spec 1573 1117 1574
imp 378 1568
all 1576
imp 513 1568
all 1578
imp 735 772
all 1580
imp 513 772
all 1582
imp 1583 1572
imp 1581 1584
imp 1224 772
all 1586
* 1031 128
= 65 1588
imp 1589 95
all 1590
imp 1591 95
imp 1592 772
all 1593
imp 774 1594
imp 1587 1595
all 1596
spec 988 128 1345
spec 1597 20 1598
spec 1585 1117 1599
imp 1232 771
imp 255 1601
all 1602
imp 1561 1603
spec 839 1117 1345
spec 1604 128 1605
= 162 439
= 600 731
= 266 439
imp 1609 95
all 1610
imp 1611 95
= 442 1031
imp 1613 95
all 1614
imp 1615 95
= 442 731
imp 1617 95
all 1618
imp 1619 95
= 65 1050
imp 1621 95
all 1622
imp 1623 95
imp 1224 735
imp 1624 1625
all 1626
imp 1627 95
imp 1620 1628
imp 1629 95
imp 1630 95
imp 1616 1631
imp 1632 95
imp 1105 1225
all 1634
v n14
+ 1636 1215
= 65 1637
imp 1638 95
all 1639
imp 1640 95
imp 1624 771
imp 1641 1642
all 1643
* 1099 20
* 1089 128
+ 1645 1646
+ 1647 1031
* 1100 20
* 1067 128
+ 1649 1650
+ 1651 1050
= 1648 1652
* 1099 1100
= 1654 1
* 1215 1099
= 1656 1
* 1215 0
* 1100 143
+ 1658 1659
+ 1660 1050
* 1099 0
* 1089 143
+ 1662 1663
+ 1664 1067
= 1661 1665
v n15
+ 1667 1636
= 65 1668
imp 1669 95
all 1670
imp 1671 95
= 65 1067
imp 1673 95
all 1674
imp 1675 95
imp 1676 771
imp 1672 1677
all 1678
imp 1220 1642
all 1680
= 965 1050
imp 1682 95
all 1683
imp 1684 95
= 965 1031
imp 1686 95
all 1687
imp 1688 95
imp 1624 1224
imp 1676 1690
all 1691
imp 1692 95
imp 1689 1693
imp 1694 95
imp 1695 95
imp 1685 1696
imp 1697 95
= 266 731
imp 1699 95
all 1700
imp 1701 95
= 946 1031
imp 1617 1234
imp 1703 1704
imp 1702 1705
imp 1698 1706
imp 1681 1707
imp 1679 1708
imp 1666 1709
imp 1203 1710
imp 1201 1711
imp 1657 1712
* 1636 1215
= 1714 1
* 1636 0
* 1099 8
+ 1716 1717
+ 1718 1067
+ 1658 1206
+ 1720 1089
= 1719 1721
v n16
+ 1723 1667
= 65 1724
imp 1725 95
all 1726
imp 1727 95
= 65 1089
imp 1729 95
all 1730
imp 1731 95
imp 1732 771
imp 1728 1733
all 1734
imp 1641 1677
all 1736
* 1031 0
= 1738 1067
imp 1739 95
all 1740
imp 1741 95
= 1738 1050
imp 1743 95
all 1744
imp 1745 95
imp 1676 1624
imp 1732 1747
all 1748
imp 1749 95
imp 1746 1750
imp 1751 95
imp 1752 95
imp 1742 1753
imp 1754 95
= 266 1031
imp 1756 95
all 1757
imp 1758 95
* 731 8
= 1760 1050
imp 1105 803
all 1762
imp 1686 1763
imp 1761 1764
imp 1759 1765
imp 1755 1766
imp 1737 1767
imp 1735 1768
imp 1722 1769
imp 1091 1770
imp 1655 1771
imp 1715 1772
all 1773
* 1667 1636
= 1775 1
* 1667 0
* 1215 8
+ 1777 1778
+ 1779 1089
+ 1718 1100
= 1780 1781
v n17
+ 1783 1723
= 65 1784
imp 1785 95
all 1786
imp 1787 95
= 65 1100
imp 1789 95
all 1790
imp 1791 95
imp 1792 771
imp 1788 1793
all 1794
imp 1672 1733
all 1796
= 322 1089
imp 1798 95
all 1799
imp 1800 95
= 322 1067
imp 1802 95
all 1803
imp 1804 95
imp 1732 378
imp 1792 1806
all 1807
imp 1808 95
imp 1805 1809
imp 1810 95
imp 1811 95
imp 1801 1812
imp 1813 95
= 75 1067
= 76 1050
imp 1220 803
all 1817
imp 1816 1818
imp 1815 1819
imp 321 1820
imp 1814 1821
imp 1797 1822
imp 1795 1823
imp 1782 1824
imp 1201 1825
imp 1657 1826
imp 1776 1827
all 1828
all 1829
* 1723 1667
= 1831 1
* 1723 0
* 1636 8
+ 1833 1834
+ 1835 1100
+ 1779 1099
= 1836 1837
v n18
+ 1839 1783
= 65 1840
imp 1841 95
all 1842
imp 1843 95
= 65 1099
imp 1845 95
all 1846
imp 1847 95
imp 1848 771
imp 1844 1849
all 1850
imp 1728 1114
all 1852
= 322 1100
imp 1854 95
all 1855
imp 1856 95
imp 1848 736
all 1858
imp 1859 95
imp 730 1860
imp 1861 95
imp 1862 95
imp 1857 1863
imp 1864 95
= 75 1089
imp 1641 803
all 1867
imp 881 1868
imp 1866 1869
imp 321 1870
imp 1865 1871
imp 1853 1872
imp 1851 1873
imp 1838 1874
imp 1655 1875
imp 1715 1876
imp 1832 1877
all 1878
all 1879
all 1880
* 1783 1723
= 1882 1
* 1783 0
* 1667 8
+ 1884 1885
+ 1886 1099
+ 1835 1215
= 1887 1888
v n19
+ 1890 1839
= 65 1891
imp 1892 95
all 1893
imp 1894 95
imp 1895 1106
all 1896
imp 1788 1114
all 1898
imp 1672 803
all 1900
imp 881 1901
imp 990 1902
imp 321 1903
imp 744 1904
imp 1899 1905
imp 1897 1906
imp 1889 1907
imp 1657 1908
imp 1776 1909
imp 1883 1910
all 1911
all 1912
all 1913
all 1914
* 1839 1783
= 1916 1
* 1636 439
= 1918 1
* 1839 0
* 1723 8
+ 1920 1921
+ 1922 439
+ 1886 1636
= 1923 1924
v n20
+ 1926 1890
= 65 1927
imp 1928 95
all 1929
imp 1930 95
imp 1931 1106
all 1932
imp 1844 1114
all 1934
+ 1723 1031
= 65 1936
imp 1937 95
all 1938
imp 1939 95
imp 1940 803
all 1941
imp 881 1942
imp 990 1943
imp 321 1944
imp 744 1945
imp 1935 1946
imp 1933 1947
imp 1925 1948
imp 1919 1949
imp 1832 1950
imp 1917 1951
all 1952
all 1953
all 1954
all 1955
all 1956
* 1890 1839
= 1958 1
* 1890 0
* 1783 8
+ 1960 1961
+ 1962 439
+ 1922 731
= 1963 1964
v n21
+ 1966 1926
= 65 1967
imp 1968 95
all 1969
imp 1970 95
imp 1971 1106
all 1972
imp 1895 1114
all 1974
imp 1975 1127
imp 1973 1976
imp 1965 1977
imp 1019 1978
imp 1883 1979
imp 1959 1980
all 1981
all 1982
all 1983
all 1984
all 1985
all 1986
* 1926 1890
= 1988 1
* 1839 1031
= 1990 1
* 1926 0
* 1839 8
+ 1992 1993
+ 1994 439
+ 1960 1057
+ 1996 731
= 1995 1997
v n22
+ 1999 1966
= 65 2000
imp 2001 95
all 2002
imp 2003 95
imp 2004 1106
all 2005
+ 1926 1067
= 65 2007
imp 2008 95
all 2009
imp 2010 95
imp 2011 1114
all 2012
imp 2013 1127
imp 2006 2014
imp 1998 2015
imp 1019 2016
imp 1991 2017
imp 1989 2018
all 2019
all 2020
all 2021
all 2022
all 2023
all 2024
all 2025
* 1966 1926
= 2027 1
* 1966 0
+ 2029 1053
+ 2030 439
+ 1992 1057
+ 2032 731
= 2031 2033
v n23
+ 2035 1999
= 65 2036
imp 2037 95
all 2038
imp 2039 95
imp 2040 1106
all 2041
imp 2042 1128
imp 2034 2043
imp 1019 2044
imp 1052 2045
imp 2028 2046
all 2047
all 2048
all 2049
all 2050
all 2051
all 2052
all 2053
all 2054
* 1999 1067
= 2056 1
* 1999 0
+ 2058 1053
+ 2059 439
= 2060 1097
v n24
+ 2062 1100
= 65 2063
imp 2064 95
all 2065
imp 2066 95
imp 2067 1106
all 2068
imp 2069 1128
imp 2061 2070
imp 1019 2071
imp 1052 2072
imp 2057 2073
all 2074
all 2075
all 2076
all 2077
all 2078
all 2079
all 2080
all 2081
all 2082
spec 1143 1099 1345
spec 2083 1100 2084
spec 2055 1089 2085
spec 2026 1067 2086
spec 1987 1050 2087
spec 1957 1031 2088
spec 1915 731 2089
spec 1881 439 2090
spec 1830 143 2091
spec 1774 128 2092
spec 1713 20 2093
mp 1655 2094 1345
mp 1091 2095 1345
mp 1052 2096 1345
mp 1653 2097 1345
mp 1644 2098 1345
mp 1635 2099 1345
mp 1633 2100 1345
mp 1612 2101 1345
mp 1608 2102 1345
mp 1607 2103 1345
mp 1116 1606 2104
mp 1579 1600 2105
imp 1113 819
all 2107
spec 1604 20 1605
imp 1617 1561
imp 1703 2110
imp 1702 2111
imp 1698 2112
imp 1681 2113
imp 1679 2114
imp 1666 2115
imp 1203 2116
imp 1201 2117
imp 1657 2118
imp 1105 772
all 2120
imp 1686 2121
imp 1761 2122
imp 1759 2123
imp 1755 2124
imp 1737 2125
imp 1735 2126
imp 1722 2127
imp 1091 2128
imp 1655 2129
imp 1715 2130
all 2131
imp 1220 772
all 2133
imp 1816 2134
imp 1815 2135
imp 321 2136
imp 1814 2137
imp 1797 2138
imp 1795 2139
imp 1782 2140
imp 1201 2141
imp 1657 2142
imp 1776 2143
all 2144
all 2145
imp 1641 772
all 2147
imp 881 2148
imp 1866 2149
imp 321 2150
imp 1865 2151
imp 1853 2152
imp 1851 2153
imp 1838 2154
imp 1655 2155
imp 1715 2156
imp 1832 2157
all 2158
all 2159
all 2160
imp 1672 772
all 2162
imp 881 2163
imp 990 2164
imp 321 2165
imp 744 2166
imp 1899 2167
imp 1897 2168
imp 1889 2169
imp 1657 2170
imp 1776 2171
imp 1883 2172
all 2173
all 2174
all 2175
all 2176
imp 1940 772
all 2178
imp 881 2179
imp 990 2180
imp 321 2181
imp 744 2182
imp 1935 2183
imp 1933 2184
imp 1925 2185
imp 1919 2186
imp 1832 2187
imp 1917 2188
all 2189
all 2190
all 2191
all 2192
all 2193
imp 1975 1165
imp 1973 2195
imp 1965 2196
imp 1019 2197
imp 1883 2198
imp 1959 2199
all 2200
all 2201
all 2202
all 2203
all 2204
all 2205
imp 2013 1165
imp 2006 2207
imp 1998 2208
imp 1019 2209
imp 1991 2210
imp 1989 2211
all 2212
all 2213
all 2214
all 2215
all 2216
all 2217
all 2218
imp 2042 1166
imp 2034 2220
imp 1019 2221
imp 1052 2222
imp 2028 2223
all 2224
all 2225
all 2226
all 2227
all 2228
all 2229
all 2230
all 2231
imp 2069 1166
imp 2061 2233
imp 1019 2234
imp 1052 2235
imp 2057 2236
all 2237
all 2238
all 2239
all 2240
all 2241
all 2242
all 2243
all 2244
all 2245
spec 1181 1099 1345
spec 2246 1100 2247
spec 2232 1089 2248
spec 2219 1067 2249
spec 2206 1050 2250
spec 2194 1031 2251
spec 2177 731 2252
spec 2161 439 2253
spec 2146 143 2254
spec 2132 128 2255
spec 2119 20 2256
mp 1655 2257 1345
mp 1091 2258 1345
mp 1052 2259 1345
mp 1653 2260 1345
mp 1644 2261 1345
mp 1635 2262 1345
mp 1633 2263 1345
mp 1612 2264 1345
mp 1608 2265 1345
mp 1607 2266 1345
mp 2108 2109 2267
mp 1577 2106 2268
mp 1570 1575 2269
mp 1555 1567 2270
mp 1520 1553 2271
mp 1510 1345 1345
intro 2273
intro 2274
mp 1513 2272 2275
intro 2276
dne 2277
= 0 1505
= 1505 0
* 143 948
= 2281 475
refl 1357
law 2283
subst 2282 162 439 1345 2284
* 128 143
* 20 2286
= 0 2281
= 2281 0
= 1291 0
* 755 143
* 2286 0
* 128 475
= 2292 2293
spec 1395 128 1396
spec 2294 143 2295
* 600 439
* 0 439
= 2297 2298
refl 1380
law 2300
subst 2299 542 755 1414 2301
= 0 2297
* 600 0
* 143 322
= 2304 2305
spec 1437 20 1438
spec 2306 143 2307
subst 2303 1380 1366 2308 2301
subst 2290 1380 2291 2302 2309
subst 2290 2291 2287 2296 2310
= 442 2298
spec 72 143 1345
spec 2312 20 2313
subst 2282 162 750 2314 2284
subst 2289 1366 2287 2311 2315
subst 2288 1357 2287 2316 2284
* 439 2286
= 2318 0
* 128 946
= 2320 322
spec 2312 128 2313
refl 1412
law 2323
subst 2321 600 2286 2322 2324
* 750 128
* 1266 0
* 128 442
= 2327 2328
spec 1395 143 1396
spec 2329 128 2330
* 948 143
= 2332 1381
refl 1425
law 2334
subst 2333 162 750 2314 2335
= 0 2332
* 948 0
* 439 322
= 2338 2339
* 1760 0
* 731 65
= 2341 2342
all 2343
spec 92 143 1345
spec 2344 20 2345
spec 2340 128 2346
subst 2337 1425 1409 2347 2335
subst 2319 1425 2326 2336 2348
subst 2319 2326 1412 2331 2349
subst 2319 1412 2287 2325 2350
= 1505 442
refl 1354
law 2353
subst 2352 542 755 1414 2354
subst 2280 1409 2287 2351 2355
subst 2280 2287 1357 2317 2356
subst 2280 1357 1266 2285 2357
subst 2279 1354 1266 2358 2354
subst 435 1266 1354 2359 1345
mp 1509 2278 2360
mp 513 1504 2361
intro 2362
intro 2363
gen 2364
mp 1278 1478 2365
intro 2366
mp 1281 1352 2367
intro 2368
mp 1284 1345 2369
= 76 1271
imp 2371 95
all 2372
imp 2373 95
* 439 1031
= 65 2375
imp 2376 95
all 2377
imp 2378 95
imp 2379 374
imp 1113 2380
all 2381
imp 2382 95
imp 2374 2383
imp 2384 95
imp 2385 95
imp 1487 2386
imp 2387 95
* 8 1068
= 895 2389
imp 2390 95
all 2391
imp 2392 95
* 8 1271
= 895 2394
imp 2395 95
all 2396
imp 2397 95
* 20 1109
= 65 2399
imp 2400 95
all 2401
imp 2402 95
* 20 2375
= 65 2404
imp 2405 95
all 2406
imp 2407 95
imp 2408 759
imp 2403 2409
all 2410
imp 2411 95
imp 2398 2412
imp 2413 95
imp 2414 95
imp 2393 2415
imp 2416 95
imp 2388 2417
= 76 2375
imp 2419 95
all 2420
imp 2421 95
* 731 1050
= 65 2423
imp 2424 95
all 2425
imp 2426 95
imp 2427 374
imp 1232 2428
all 2429
imp 2430 95
imp 2422 2431
imp 2432 95
imp 2433 95
imp 1559 2434
imp 2435 95
* 8 1109
= 895 2437
imp 2438 95
all 2439
imp 2440 95
* 8 2375
= 895 2442
imp 2443 95
all 2444
imp 2445 95
* 20 1228
= 65 2447
imp 2448 95
all 2449
imp 2450 95
* 20 2423
= 65 2452
imp 2453 95
all 2454
imp 2455 95
imp 2456 759
imp 2451 2457
all 2458
imp 2459 95
imp 2446 2460
imp 2461 95
imp 2462 95
imp 2441 2463
imp 2464 95
imp 2436 2465
all 2466
= 76 1228
imp 2468 95
all 2469
imp 2470 95
imp 1105 885
all 2472
imp 2473 95
imp 884 2474
imp 2475 95
imp 2476 95
imp 2471 2477
imp 2478 95
* 8 1228
= 895 2480
imp 2481 95
all 2482
imp 2483 95
* 20 1101
= 65 2485
imp 2486 95
all 2487
imp 2488 95
imp 2489 760
all 2490
imp 2491 95
imp 905 2492
imp 2493 95
imp 2494 95
imp 2484 2495
imp 2496 95
imp 2479 2497
all 2498
all 2499
spec 916 1032 1345
spec 2500 750 2501
spec 2467 0 2502
spec 2418 128 2503
mp 1284 2504 2369
mp 1318 2370 2505
intro 2506
intro 2507
intro 2508
intro 2509
intro 2510
intro 2511
intro 2512
intro 2513
intro 2514
intro 2515
intro 2516
intro 2517
gen 2518
gen 2519
gen 2520
gen 2521
gen 2522
gen 2523
gen 2524
gen 2525
gen 2526
gen 2527
gen 2528
gen 2529
mp 1344 1345 2530
mp 340 1345 1345
spec 773 0 1345
= 51 8
spec 253 1 1345
* 8 1
= 2536 0
refl 8
law 2538
subst 341 8 1 1345 2539
mul0 0
law 2541
subst 2537 1 8 2540 2542
mp 2534 2535 2543
intro 2544
mp 255 2533 2545
spec 96 57 1345
spec 59 0 1345
mp 59 2547 2548
intro 2549
mp 98 2546 2550
mp 771 2532 2551
intro 2552
intro 2553
= 5 20
imp 2555 95
all 2556
imp 2557 95
= 28 1
imp 2559 95
all 2560
imp 2561 95
= 11 128
imp 2563 95
all 2564
imp 2565 95
imp 2566 616
imp 137 2567
spec 230 8 1345
spec 2568 1 2569
imp 346 95
imp 270 95
imp 2572 249
spec 920 1 1345
spec 2573 8 2574
+ 1188 20
s 2576
+ 2577 0
= 2578 2576
imp 2579 95
all 2580
imp 2581 95
+ 1187 54
+ 2583 8
spec 197 2584 1345
+ 1185 57
+ 2586 0
= 2587 2576
imp 2588 95
all 2589
imp 2590 95
= 2578 2586
imp 2592 95
all 2593
imp 2594 95
+ 1187 932
+ 2596 128
s 2597
+ 2598 0
* 128 57
+ 2600 932
+ 2601 57
= 2599 2602
imp 2603 95
all 2604
imp 2605 95
+ 2602 0
= 2607 8
imp 2608 95
all 2609
imp 2610 95
= 2599 8
imp 2612 95
all 2613
imp 2614 95
imp 2611 2615
imp 2606 2616
* 1 128
+ 1187 2618
+ 2619 143
s 2620
+ 2621 0
= 2622 20
imp 2623 95
all 2624
imp 2625 95
= 2622 8
imp 2627 95
all 2628
imp 2629 95
imp 124 2630
imp 2626 2631
all 2632
* 8 57
+ 2634 54
+ 2635 57
s 2584
spec 141 2637 1345
spec 2633 2636 2638
spec 2617 2584 2639
+ 2637 1
= 2641 2636
spec 2593 1 1345
+ 2577 1
= 2644 0
* 57 8
+ 2646 57
+ 54 2647
= 0 2586
= 2586 0
+ 2646 1
+ 54 2651
+ 1184 57
+ 54 2653
+ 2652 2654
+ 2651 2653
= 2656 2647
+ 1 1
= 2658 1
* 57 20
+ 2660 1
+ 932 57
+ 2661 2662
+ 2660 57
= 2663 2664
+ 54 2661
+ 54 2662
+ 2666 2667
+ 54 2664
= 2668 2669
imp 2665 2670
imp 2659 2671
* 57 128
+ 2673 1
+ 2618 57
+ 2674 2675
= 2676 8
+ 54 2674
+ 54 2675
+ 2678 2679
+ 54 8
= 2680 2681
imp 2677 2682
imp 2659 2683
all 2684
= 2658 20
* 57 143
+ 2687 1
* 1 143
+ 2689 57
+ 2688 2690
= 2691 8
+ 54 2688
+ 54 2690
+ 2693 2694
= 2695 351
imp 2692 2696
imp 2686 2697
all 2698
all 2699
* 57 439
+ 2701 1
+ 2702 128
= 2703 8
+ 54 2702
+ 54 128
+ 2705 2706
= 2707 351
imp 2704 2708
imp 2686 2709
all 2710
all 2711
all 2712
+ 54 143
+ 2714 2706
= 2715 351
imp 964 2716
imp 2686 2717
all 2718
all 2719
all 2720
all 2721
+ 1 439
= 2723 20
+ 2714 967
= 2725 351
imp 964 2726
imp 2724 2727
all 2728
all 2729
all 2730
all 2731
all 2732
spec 977 1 1345
spec 2733 1 2734
spec 2722 2651 2735
spec 2713 2653 2736
spec 2700 1 2737
spec 2685 2647 2738
spec 2672 0 2739
spec 3 1 1345
mp 2659 2740 2741
+ 1 57
= 2743 57
+ 57 1
= 2745 57
+ 61 1
+ 54 57
+ 2747 2748
+ 61 57
= 2749 2750
imp 2744 2751
imp 2746 2752
= 2743 8
+ 61 8
= 2749 2755
imp 2754 2756
imp 2746 2757
all 2758
= 2745 20
= 2749 351
imp 2754 2761
imp 2760 2762
all 2763
all 2764
+ 1 128
= 2766 8
+ 2747 2706
= 2768 351
imp 2767 2769
imp 2760 2770
all 2771
all 2772
all 2773
+ 61 143
+ 2775 2706
= 2776 351
imp 964 2777
imp 2760 2778
all 2779
all 2780
all 2781
all 2782
+ 57 439
= 2784 20
+ 2775 967
= 2786 351
imp 964 2787
imp 2785 2788
all 2789
all 2790
all 2791
all 2792
all 2793
spec 977 57 1345
spec 2794 1 2795
spec 2783 1 2796
spec 2774 57 2797
spec 2765 57 2798
spec 2759 57 2799
spec 2753 8 2800
spec 3 57 1345
mp 2746 2801 2802
spec 6 57 1345
mp 2744 2803 2804
mp 2657 2742 2805
= 57 2654
= 2635 2652
+ 1184 2661
= 1185 2809
= 57 0
+ 2809 0
= 2586 2812
imp 2811 2813
imp 2810 2814
= 2601 8
= 2602 11
imp 2811 2817
imp 2816 2818
all 2819
* 143 57
+ 2821 2618
= 2822 8
+ 2822 20
= 2824 11
imp 616 2825
imp 2823 2826
all 2827
all 2828
spec 928 2635 1345
spec 2829 57 2830
spec 2820 2652 2831
spec 2815 2654 2832
= 1185 0
+ 1184 1
+ 54 2835
+ 2652 2836
+ 2651 2835
= 2838 2651
+ 932 1
+ 2661 2840
= 2841 2661
+ 54 2840
+ 2666 2843
= 2844 2666
imp 2842 2845
imp 2659 2846
+ 2618 1
+ 2674 2848
= 2849 8
+ 54 2848
+ 2678 2851
= 2852 2681
imp 2850 2853
imp 2659 2854
all 2855
+ 2689 1
+ 2688 2857
= 2858 8
+ 54 2857
+ 2693 2860
= 2861 351
imp 2859 2862
imp 2686 2863
all 2864
all 2865
spec 2713 2835 2736
spec 2866 1 2867
spec 2856 2651 2868
spec 2847 0 2869
mp 2659 2870 2741
+ 54 1
+ 2747 2872
= 2873 2747
imp 2659 2874
imp 2746 2875
= 2658 8
= 2873 2755
imp 2877 2878
imp 2746 2879
all 2880
= 2873 351
imp 2877 2882
imp 2760 2883
all 2884
all 2885
spec 2774 1 2797
spec 2886 57 2887
spec 2881 1 2888
spec 2876 8 2889
mp 2746 2890 2802
mp 2659 2891 2741
mp 2839 2871 2892
= 54 2836
= 2634 2652
= 1183 2809
= 1184 0
= 1185 2812
imp 2897 2898
imp 2896 2899
= 2600 8
= 932 0
= 2601 11
imp 2902 2903
imp 2901 2904
all 2905
= 2821 8
+ 2821 20
= 2908 11
imp 616 2909
imp 2907 2910
all 2911
all 2912
spec 928 2634 1345
spec 2913 54 2914
spec 2906 2652 2915
spec 2900 2836 2916
= 1183 0
= 2660 0
* 57 2652
* 57 2651
= 2921 2651
* 57 1
= 2923 1
* 57 2661
= 2925 2661
* 57 2666
= 2927 2666
imp 2926 2928
imp 2924 2929
* 57 2674
= 2931 8
* 57 2678
= 2933 2681
imp 2932 2934
imp 2924 2935
all 2936
= 2923 20
* 57 2688
= 2939 8
* 57 2693
= 2941 351
imp 2940 2942
imp 2938 2943
all 2944
all 2945
= 2673 8
* 57 2706
= 2948 351
imp 2947 2949
imp 2938 2950
all 2951
all 2952
all 2953
= 2687 20
* 57 950
= 2956 351
imp 2947 2957
imp 2955 2958
all 2959
all 2960
all 2961
all 2962
spec 959 57 1345
spec 2963 1 2964
spec 2954 2651 2965
spec 2946 1 2966
spec 2937 2651 2967
spec 2930 0 2968
spec 52 57 1345
mp 2924 2969 2970
* 57 57
= 2972 57
* 57 2747
= 2974 2747
imp 2924 2975
imp 2973 2976
= 2923 8
= 2974 2755
imp 2978 2979
imp 2973 2980
all 2981
= 2972 20
= 2974 351
imp 2978 2984
imp 2983 2985
all 2986
all 2987
+ 61 128
* 57 2989
= 2990 351
imp 2947 2991
imp 2983 2992
all 2993
all 2994
all 2995
spec 2963 57 2964
spec 2996 1 2997
spec 2988 57 2998
spec 2982 1 2999
spec 2977 8 3000
spec 59 57 1345
mp 2973 3001 3002
mp 2924 3003 2970
mp 2922 2971 3004
= 8 2652
= 57 57
= 2660 61
imp 616 3008
imp 3007 3009
= 57 8
= 128 0
= 2673 65
imp 3012 3013
imp 3011 3014
all 3015
= 2660 65
imp 616 3017
imp 3011 3018
all 3019
all 3020
spec 944 57 1345
spec 3021 8 3022
spec 3016 57 3023
spec 3010 2652 3024
refl 57
law 3026
mp 3007 3025 3027
= 0 2809
= 2809 0
+ 1 8
spec 6 8 1345
+ 1 2651
+ 1 2661
= 3034 5
= 2661 0
+ 8 1
add0 8
law 3038
= 2661 2
spec 62 8 1345
refl 2651
law 3042
subst 3040 2646 8 3041 3043
subst 3036 3037 8 3039 3044
refl 3033
law 3046
subst 3035 2651 8 3045 3047
+ 0 2661
= 2809 3049
spec 55 0 1345
refl 2652
law 3052
subst 3050 54 1 3051 3053
subst 3030 3033 3031 3048 3054
subst 3030 3031 8 3032 3055
subst 3029 2652 8 3056 3053
mp 3006 3028 3057
subst 2919 2920 2652 3005 3058
* 0 20
= 76 3060
spec 72 8 1345
spec 3061 57 3062
subst 2918 2646 2652 3059 3063
mp 2895 2917 3064
+ 61 2835
* 1 3066
* 1 2835
= 3068 2835
= 1187 1
* 1 2840
= 3071 2840
+ 61 2840
* 1 3073
= 3074 2843
imp 3072 3075
imp 3070 3076
* 1 2848
= 3078 8
+ 61 2848
* 1 3080
= 3081 2681
imp 3079 3082
imp 3070 3083
all 3084
= 1187 20
* 1 2857
= 3087 8
+ 61 2857
* 1 3089
= 3090 351
imp 3088 3091
imp 3086 3092
all 3093
all 3094
= 2618 8
* 1 2989
= 3097 351
imp 3096 3098
imp 3086 3099
all 3100
all 3101
all 3102
= 2689 20
* 1 950
= 3105 351
imp 3096 3106
imp 3104 3107
all 3108
all 3109
all 3110
all 3111
spec 959 1 1345
spec 3112 57 3113
spec 3103 2835 3114
spec 3095 1 3115
spec 3085 2835 3116
spec 3077 0 3117
spec 55 57 1345
mp 3070 3118 3119
* 1 1
= 3121 1
* 1 2872
= 3123 2872
imp 3122 3124
imp 3122 3125
= 3121 8
= 3123 2681
imp 3127 3128
imp 3122 3129
all 3130
= 3121 20
= 3123 351
imp 3127 3133
imp 3132 3134
all 3135
all 3136
* 1 2706
= 3138 351
imp 3096 3139
imp 3132 3140
all 3141
all 3142
all 3143
spec 3112 1 3113
spec 3144 1 3145
spec 3137 1 3146
spec 3131 1 3147
spec 3126 8 3148
spec 52 1 1345
mp 3122 3149 3150
mp 3122 3151 3150
mp 3069 3120 3152
= 0 3066
= 1 1
= 1184 54
imp 120 3156
imp 3155 3157
= 1 8
= 932 65
imp 616 3160
imp 3159 3161
all 3162
all 3163
spec 944 1 1345
spec 3164 0 3165
spec 3163 1 3166
spec 3158 3066 3167
refl 1
law 3169
mp 3155 3168 3170
+ 2646 2840
= 0 3172
= 3172 0
add0 0
law 3175
+ 0 2835
+ 8 2840
= 3178 11
= 2840 0
add0 1
law 3181
= 2840 2
spec 55 8 1345
refl 2835
law 3185
subst 3183 1184 1 3184 3186
subst 3180 2658 1 3182 3187
refl 3177
law 3189
subst 3179 2835 1 3188 3190
+ 0 2840
= 3172 3192
spec 62 0 1345
refl 3066
law 3195
subst 3193 61 0 3194 3196
subst 3174 3177 2 3191 3197
subst 3174 2 0 3176 3198
subst 3173 3066 0 3199 3196
mp 3154 3171 3200
subst 2897 3067 2836 3153 3201
mp 2894 3065 3202
subst 2834 2837 2652 2893 3203
mp 2808 2833 3204
= 2745 0
+ 2654 2836
+ 2653 2835
= 3208 2653
+ 2662 2840
= 3210 2662
+ 2667 2843
= 3212 2667
imp 3211 3213
imp 2659 3214
+ 2675 2848
= 3216 8
+ 2679 2851
= 3218 2681
imp 3217 3219
imp 2659 3220
all 3221
+ 2690 2857
= 3223 8
+ 2694 2860
= 3225 351
imp 3224 3226
imp 2686 3227
all 3228
all 3229
* 1 439
+ 3231 57
+ 3232 128
= 3233 8
+ 54 3232
+ 3235 2706
= 3236 351
imp 3234 3237
imp 2686 3238
all 3239
all 3240
all 3241
spec 2722 2653 2735
spec 3242 2835 3243
spec 3230 1 3244
spec 3222 2653 3245
spec 3215 0 3246
mp 2659 3247 2741
+ 2748 2872
= 3249 2748
imp 2746 3250
imp 2659 3251
= 2745 8
= 3249 2681
imp 3253 3254
imp 2659 3255
all 3256
= 3249 351
imp 3253 3258
imp 2686 3259
all 3260
all 3261
+ 57 128
= 3263 8
+ 2748 2706
= 3265 351
imp 3264 3266
imp 2686 3267
all 3268
all 3269
all 3270
spec 2722 57 2735
spec 3271 1 3272
spec 3262 1 3273
spec 3257 57 3274
spec 3252 8 3275
mp 2659 3276 2741
mp 2746 3277 2802
mp 3209 3248 3278
= 1 2836
+ 1184 2662
= 57 3281
= 1 0
+ 3281 0
= 2745 3284
imp 3283 3285
imp 3282 3286
= 2745 11
imp 3283 3288
imp 3011 3289
all 3290
+ 57 20
= 3292 11
imp 616 3293
imp 3011 3294
all 3295
all 3296
spec 928 57 1345
spec 3297 1 3298
spec 3291 2654 3299
spec 3287 2836 3300
= 57 2653
+ 1184 0
= 57 3303
imp 2811 3304
spec 937 0 1345
spec 936 57 3306
spec 3305 2653 3307
= 57 933
imp 2811 3309
+ 2618 0
= 8 3311
imp 120 3312
all 3313
spec 937 8 1345
spec 3314 57 3315
spec 3310 57 3316
mp 3007 3317 3027
mp 3302 3308 3318
mp 2807 3301 3319
= 1 2835
= 1 3303
imp 3283 3322
spec 936 1 3306
spec 3323 2835 3324
= 1 933
imp 3283 3326
spec 3314 1 3315
spec 3327 1 3328
mp 3155 3329 3170
mp 3321 3325 3330
mp 3280 3320 3331
subst 3206 3207 2654 3279 3332
spec 930 1 1345
subst 2811 2745 2654 3333 3334
mp 2807 3205 3335
subst 2650 2655 2648 2806 3336
refl 2636
law 3338
subst 2649 2636 2648 3337 3339
+ 2648 2836
+ 2647 2835
= 3342 2647
+ 2664 2840
= 3344 2664
+ 2669 2843
= 3346 2669
imp 3345 3347
imp 2659 3348
+ 2673 57
+ 3350 2848
= 3351 8
+ 54 3350
+ 3353 2851
= 3354 2681
imp 3352 3355
imp 2659 3356
all 3357
+ 2687 57
+ 3359 2857
= 3360 8
+ 54 3359
+ 3362 2860
= 3363 351
imp 3361 3364
imp 2686 3365
all 3366
all 3367
+ 2701 57
+ 3369 128
= 3370 8
+ 54 3369
+ 3372 2706
= 3373 351
imp 3371 3374
imp 2686 3375
all 3376
all 3377
all 3378
spec 2722 2647 2735
spec 3379 2835 3380
spec 3368 1 3381
spec 3358 2647 3382
spec 3349 0 3383
mp 2659 3384 2741
+ 2750 2872
= 3386 2750
imp 2746 3387
imp 2746 3388
= 3386 2755
imp 3253 3390
imp 2746 3391
all 3392
= 3386 351
imp 3253 3394
imp 2760 3395
all 3396
all 3397
+ 2750 2706
= 3399 351
imp 3264 3400
imp 2760 3401
all 3402
all 3403
all 3404
spec 2783 57 2796
spec 3405 1 3406
spec 3398 57 3407
spec 3393 57 3408
spec 3389 8 3409
mp 2746 3410 2802
mp 2746 3411 2802
mp 3343 3385 3412
= 2637 2648
+ 1184 2664
= 2577 3415
+ 3415 0
= 2644 3417
imp 3283 3418
imp 3416 3419
= 2598 8
+ 2598 1
= 3422 11
imp 3283 3423
imp 3421 3424
all 3425
= 2621 8
+ 2621 20
= 3428 11
imp 616 3429
imp 3427 3430
all 3431
all 3432
spec 928 2637 1345
spec 3433 1 3434
spec 3426 2648 3435
spec 3420 2836 3436
= 2577 0
+ 57 2584
+ 57 2576
= 3440 0
+ 2654 2652
+ 2653 2651
= 3443 2647
+ 2662 2661
= 3445 2664
+ 2667 2666
= 3447 2669
imp 3446 3448
imp 2659 3449
+ 2675 2674
= 3451 8
+ 2679 2678
= 3453 2681
imp 3452 3454
imp 2659 3455
all 3456
+ 2690 2688
= 3458 8
+ 2694 2693
= 3460 351
imp 3459 3461
imp 2686 3462
all 3463
all 3464
spec 3242 2651 3243
spec 3465 1 3466
spec 3457 2647 3467
spec 3450 0 3468
mp 2659 3469 2741
+ 2748 2747
= 3471 2750
imp 2746 3472
imp 2744 3473
= 3471 2755
imp 3253 3475
imp 2744 3476
all 3477
= 2743 20
= 3471 351
imp 3253 3480
imp 3479 3481
all 3482
all 3483
+ 2748 2989
= 3485 351
imp 3264 3486
imp 3479 3487
all 3488
all 3489
all 3490
+ 2714 2989
= 3492 351
imp 964 3493
imp 3479 3494
all 3495
all 3496
all 3497
all 3498
spec 2733 57 2734
spec 3499 57 3500
spec 3491 1 3501
spec 3484 57 3502
spec 3478 57 3503
spec 3474 8 3504
mp 2744 3505 2804
mp 2746 3506 2802
mp 3444 3470 3507
= 2584 2652
= 2576 0
= 3440 3284
imp 3510 3511
imp 3282 3512
= 2597 0
+ 57 2597
= 3515 11
imp 3514 3516
imp 3011 3517
all 3518
spec 3297 2584 3298
spec 3519 2654 3520
spec 3513 2652 3521
mp 2807 3522 3319
+ 2836 2652
+ 2835 2651
= 3525 2651
+ 2840 2661
= 3527 2661
+ 2843 2666
= 3529 2666
imp 3528 3530
imp 2659 3531
+ 2848 2674
= 3533 8
+ 2851 2678
= 3535 2681
imp 3534 3536
imp 2659 3537
all 3538
+ 2857 2688
= 3540 8
+ 2860 2693
= 3542 351
imp 3541 3543
imp 2686 3544
all 3545
all 3546
+ 3231 1
+ 3548 128
= 3549 8
+ 54 3548
+ 3551 2706
= 3552 351
imp 3550 3553
imp 2686 3554
all 3555
all 3556
all 3557
spec 2722 2835 2735
spec 3558 2651 3559
spec 3547 1 3560
spec 3539 2651 3561
spec 3532 0 3562
mp 2659 3563 2741
+ 2872 2747
= 3565 2747
imp 2659 3566
imp 2744 3567
= 3565 2755
imp 2877 3569
imp 2744 3570
all 3571
= 3565 351
imp 2877 3573
imp 3479 3574
all 3575
all 3576
+ 2872 2989
= 3578 351
imp 2767 3579
imp 3479 3580
all 3581
all 3582
all 3583
spec 3499 1 3500
spec 3584 1 3585
spec 3577 57 3586
spec 3572 1 3587
spec 3568 8 3588
mp 2744 3589 2804
mp 2659 3590 2741
mp 3526 3564 3591
= 2583 2836
+ 1184 2840
= 1188 3594
+ 3594 0
= 2576 3596
imp 616 3597
imp 3595 3598
= 2596 8
= 2597 11
imp 3012 3601
imp 3600 3602
all 3603
= 2619 8
+ 2619 20
= 3606 11
imp 616 3607
imp 3605 3608
all 3609
all 3610
spec 928 2583 1345
spec 3611 8 3612
spec 3604 2836 3613
spec 3599 2652 3614
= 1188 0
+ 2836 2836
+ 2835 2835
= 3618 2835
+ 2840 2840
= 3620 2840
+ 2843 2843
= 3622 2843
imp 3621 3623
imp 2659 3624
+ 2848 2848
= 3626 8
+ 2851 2851
= 3628 2681
imp 3627 3629
imp 2659 3630
all 3631
+ 2857 2857
= 3633 8
+ 2860 2860
= 3635 351
imp 3634 3636
imp 2686 3637
all 3638
all 3639
spec 3558 2835 3559
spec 3640 1 3641
spec 3632 2835 3642
spec 3625 0 3643
mp 2659 3644 2741
+ 2872 2872
= 3646 2872
imp 2659 3647
imp 2659 3648
= 3646 2681
imp 2877 3650
imp 2659 3651
all 3652
= 3646 351
imp 2877 3654
imp 2686 3655
all 3656
all 3657
+ 2872 2706
= 3659 351
imp 2767 3660
imp 2686 3661
all 3662
all 3663
all 3664
spec 2722 1 2735
spec 3665 1 3666
spec 3658 1 3667
spec 3653 1 3668
spec 3649 8 3669
mp 2659 3670 2741
mp 2659 3671 2741
mp 3619 3645 3672
= 1187 2836
= 1187 3594
= 1188 3596
imp 2897 3676
imp 3675 3677
= 1187 8
= 2596 11
imp 2902 3680
imp 3679 3681
all 3682
+ 1187 20
= 3684 11
imp 616 3685
imp 3679 3686
all 3687
all 3688
spec 928 1187 1345
spec 3689 54 3690
spec 3683 2836 3691
spec 3678 2836 3692
= 1187 0
* 1 2654
* 1 2653
= 3696 2835
* 1 2662
= 3698 2840
* 1 2667
= 3700 2843
imp 3699 3701
imp 3122 3702
* 1 2675
= 3704 8
* 1 2679
= 3706 2681
imp 3705 3707
imp 3122 3708
all 3709
* 1 2690
= 3711 8
* 1 2694
= 3713 351
imp 3712 3714
imp 3132 3715
all 3716
all 3717
spec 3144 2653 3145
spec 3718 1 3719
spec 3710 2835 3720
spec 3703 0 3721
mp 3122 3722 3150
* 1 2748
= 3724 2872
imp 3070 3725
imp 3122 3726
= 3724 2681
imp 3679 3728
imp 3122 3729
all 3730
= 3724 351
imp 3679 3732
imp 3132 3733
all 3734
all 3735
spec 3144 57 3145
spec 3736 1 3737
spec 3731 1 3738
spec 3727 8 3739
mp 3122 3740 3150
mp 3070 3741 3119
mp 3697 3723 3742
= 1187 54
imp 2811 3744
imp 3155 3745
= 1187 65
imp 2811 3747
imp 3159 3748
all 3749
spec 3164 57 3165
spec 3750 1 3751
spec 3746 2654 3752
mp 3155 3753 3170
mp 2807 3754 3319
subst 3694 3695 2836 3743 3755
mp 3674 3693 3756
mp 2894 3757 3202
subst 3616 3617 2836 3673 3758
mp 3593 3615 3759
mp 3006 3760 3057
subst 3510 3524 2652 3592 3761
mp 3509 3523 3762
subst 3441 3442 2648 3508 3763
spec 930 2584 1345
subst 3438 3439 2648 3764 3765
mp 3414 3437 3766
mp 3280 3767 3331
subst 2645 3341 2648 3413 3768
subst 2645 2648 2636 3340 3769
mp 2642 2643 3770
intro 3771
mp 2595 2640 3772
+ 2601 0
= 3774 2596
imp 3775 95
all 3776
imp 3777 95
+ 2596 8
= 2607 3779
imp 3780 95
all 3781
imp 3782 95
imp 270 3783
imp 3778 3784
+ 2822 0
= 3786 2619
imp 3787 95
all 3788
imp 3789 95
+ 2824 0
+ 2619 8
= 3791 3792
imp 3793 95
all 3794
imp 3795 95
imp 124 3796
imp 3790 3797
all 3798
* 439 57
+ 3800 2689
+ 3801 0
= 3802 128
imp 3803 95
all 3804
imp 3805 95
+ 3801 20
+ 3807 0
= 3808 151
imp 3809 95
all 3810
imp 3811 95
imp 124 3812
imp 3806 3813
all 3814
all 3815
spec 160 2635 1345
spec 3816 2583 3817
spec 3799 57 3818
spec 3785 8 3819
mp 1192 3820 1345
mp 346 3821 1345
mp 2591 3773 3822
mp 2582 2585 3823
intro 3824
mp 2571 2575 3825
mp 2562 2570 3826
= 185 1
imp 3828 95
all 3829
imp 3830 95
imp 3831 95
= 595 8
imp 3833 95
all 3834
imp 3835 95
imp 3836 95
imp 3837 2566
spec 920 8 1345
spec 3838 1 3839
= 266 1
imp 3841 95
all 3842
imp 3843 95
spec 197 1 1345
= 266 184
imp 3846 95
all 3847
imp 3848 95
= 266 278
imp 3850 95
all 3851
imp 3852 95
imp 3836 270
imp 3853 3854
imp 124 270
imp 346 3856
all 3857
spec 141 57 1345
spec 3858 9 3859
spec 3855 1 3860
+ 57 8
= 3862 9
spec 3847 8 1345
= 3292 0
= 0 184
= 184 0
= 3292 3284
imp 616 3868
imp 3282 3869
= 3263 11
imp 3012 3871
imp 3011 3872
all 3873
spec 3297 8 3298
spec 3874 2654 3875
spec 3870 2652 3876
mp 2807 3877 3319
mp 3006 3878 3057
subst 3865 3442 2648 3508 3879
spec 930 8 1345
subst 3867 3862 2648 3880 3881
refl 9
law 3883
subst 3866 9 2648 3882 3884
mp 2807 3877 3335
mp 3006 3886 3057
subst 3865 3442 2648 3508 3887
subst 3865 2648 9 3885 3888
mp 3863 3864 3889
intro 3890
mp 3849 3861 3891
mp 3831 3892 1345
mp 3844 3845 3893
intro 3894
mp 3832 3840 3895
mp 2558 3827 3896
mp 340 2554 3897
intro 3898
intro 3899
gen 3900
gen 3901
mp 1199 2531 3902
intro 3903
intro 3904
spec 1233 0 1345
* 1109 128
= 65 3907
imp 3908 95
all 3909
imp 3910 95
imp 3911 1113
imp 1113 3911
imp 3913 95
imp 3912 3914
imp 255 1114
all 3916
* 1228 143
= 65 3918
imp 3919 95
all 3920
imp 3921 95
imp 3922 1232
imp 1232 3922
imp 3924 95
imp 3923 3925
imp 3926 95
imp 3917 3927
* 1101 20
= 65 3929
imp 3930 95
all 3931
imp 3932 95
imp 3933 1105
imp 1105 3933
imp 3935 95
imp 3934 3936
imp 3937 95
imp 805 3938
all 3939
spec 817 1068 1345
spec 3940 20 3941
spec 3928 0 3942
imp 374 819
all 3944
imp 832 774
imp 884 3946
spec 835 8 1564
spec 3947 20 3948
mp 255 3949 1345
imp 378 803
all 3951
imp 1583 3917
spec 839 20 1345
spec 3953 8 3954
imp 1239 1583
imp 1608 3956
imp 1612 3957
imp 1633 3958
= 440 1031
imp 1617 774
imp 3960 3961
imp 1702 3962
imp 1698 3963
all 3964
= 322 1050
imp 3966 95
all 3967
imp 3968 95
imp 1676 378
imp 1732 3970
all 3971
imp 3972 95
imp 3969 3973
imp 3974 95
imp 3975 95
imp 1805 3976
imp 3977 95
= 75 1050
= 76 1031
imp 3980 774
imp 3979 3981
imp 321 3982
imp 3978 3983
all 3984
all 3985
imp 1792 736
all 3987
imp 3988 95
imp 730 3989
imp 3990 95
imp 3991 95
imp 1801 3992
imp 3993 95
imp 1815 991
imp 321 3995
imp 3994 3996
all 3997
all 3998
all 3999
spec 998 439 1345
spec 4000 143 4001
spec 3986 128 4002
spec 3965 20 4003
spec 3959 8 4004
mp 1251 4005 1345
mp 659 4006 1345
mp 1252 4007 1345
mp 1253 4008 1345
mp 3952 3955 4009
mp 3945 3950 4010
mp 821 3943 4011
mp 3912 1345 1345
intro 4013
intro 4014
mp 3915 4012 4015
intro 4016
dne 4017
* 1216 128
= 65 4019
imp 4020 95
all 4021
imp 4022 95
imp 1257 3922
imp 4023 4024
imp 1653 4025
imp 1052 4026
imp 1091 4027
imp 1655 4028
+ 1778 1659
+ 4030 1050
+ 1717 1663
+ 4032 1067
= 4031 4033
* 1637 20
= 65 4035
imp 4036 95
all 4037
imp 4038 95
* 1101 439
= 65 4040
imp 4041 95
all 4042
imp 4043 95
imp 1113 4044
imp 4039 4045
imp 4034 4046
imp 1203 4047
imp 1201 4048
imp 1657 4049
all 4050
+ 1834 1645
+ 4052 1067
+ 1778 1649
+ 4054 1089
= 4053 4055
* 1668 20
= 65 4057
imp 4058 95
all 4059
imp 4060 95
imp 1232 4023
imp 4061 4062
imp 4056 4063
imp 1091 4064
imp 1655 4065
imp 1715 4066
all 4067
all 4068
* 1100 128
= 4070 1
* 1215 20
+ 1885 4072
+ 4073 128
+ 4052 1100
= 4074 4075
* 1724 20
= 65 4077
imp 4078 95
all 4079
imp 4080 95
+ 1099 143
= 65 4082
imp 4083 95
all 4084
imp 4085 95
* 1637 128
= 65 4087
imp 4088 95
all 4089
imp 4090 95
imp 4086 4091
imp 4081 4092
imp 4076 4093
imp 4071 4094
imp 1657 4095
imp 1776 4096
all 4097
all 4098
all 4099
* 1636 20
+ 1921 4101
+ 4102 128
+ 4073 143
= 4103 4104
* 1784 20
= 65 4106
imp 4107 95
all 4108
imp 4109 95
* 1668 128
= 65 4111
imp 4112 95
all 4113
imp 4114 95
imp 1030 4115
imp 4110 4116
imp 4105 4117
imp 1020 4118
imp 1715 4119
imp 1832 4120
all 4121
all 4122
all 4123
all 4124
* 1667 439
= 4126 1
* 1667 20
+ 1961 4128
+ 4129 128
+ 1921 1058
+ 4131 143
= 4130 4132
* 1840 20
= 65 4134
imp 4135 95
all 4136
imp 4137 95
+ 1723 731
* 4139 128
= 65 4140
imp 4141 95
all 4142
imp 4143 95
imp 1030 4144
imp 4138 4145
imp 4133 4146
imp 1020 4147
imp 4127 4148
imp 1883 4149
all 4150
all 4151
all 4152
all 4153
all 4154
+ 1993 1054
+ 4156 128
+ 1961 1058
+ 4158 143
= 4157 4159
* 1891 20
= 65 4161
imp 4162 95
all 4163
imp 4164 95
imp 4165 1145
imp 4160 4166
imp 1020 4167
imp 1019 4168
imp 1917 4169
all 4170
all 4171
all 4172
all 4173
all 4174
all 4175
* 1890 1031
= 4177 1
* 1890 8
+ 4179 1054
+ 4180 128
= 4181 1060
+ 1926 1050
* 4183 20
= 65 4184
imp 4185 95
all 4186
imp 4187 95
imp 4188 1145
imp 4182 4189
imp 1020 4190
imp 1019 4191
imp 4178 4192
all 4193
all 4194
all 4195
all 4196
all 4197
all 4198
all 4199
spec 1158 1100 1345
spec 4200 1089 4201
spec 4176 1067 4202
spec 4155 1050 4203
spec 4125 1031 4204
spec 4100 731 4205
spec 4069 20 4206
spec 4051 8 4207
spec 4029 0 4208
mp 1201 4209 1345
mp 1203 4210 1345
mp 1205 4211 1345
mp 1214 4212 1345
* 1228 8
= 2485 0
* 8 1089
* 8 1100
+ 4216 4217
= 0 3929
= 3929 0
+ 1089 1100
* 4221 8
+ 1100 1099
* 4223 20
= 4224 0
+ 1210 1206
+ 1649 1645
= 4227 0
+ 4216 1206
* 20 1100
+ 4230 1645
+ 4230 0
= 4231 4232
* 0 1099
= 1662 4234
spec 72 1100 1345
spec 4235 8 4236
refl 4229
law 4238
subst 4233 1206 4217 4237 4239
+ 0 1645
= 4227 4241
* 1100 0
* 0 1100
= 4243 4244
spec 72 1089 1345
spec 4245 8 4246
refl 4226
law 4248
subst 4242 1210 4216 4247 4249
subst 4228 4229 4218 4240 4250
* 4223 0
+ 4243 1662
= 4252 4253
+ 1099 8
* 4255 0
+ 1662 65
= 4256 4257
all 4258
spec 86 1089 1345
spec 4259 1100 4260
spec 4254 8 4261
subst 4225 4226 4218 4251 4262
= 3929 3060
+ 1099 0
+ 0 1099
= 4265 4266
spec 18 1100 1345
spec 4267 1089 4268
refl 4214
law 4270
subst 4264 1228 4221 4269 4271
subst 4220 4222 4218 4263 4272
subst 4219 4214 4218 4273 4271
* 8 4221
+ 1100 0
* 20 4276
+ 4230 76
= 4277 4278
* 128 11
+ 164 322
= 4280 4281
all 4282
spec 80 8 1345
spec 4283 1089 4284
spec 4279 1100 4285
= 2485 76
refl 2480
law 4288
subst 4287 1228 4221 4269 4289
subst 4215 4275 4218 4286 4290
subst 4215 4218 4214 4274 4291
= 76 164
imp 4293 95
all 4294
imp 4295 95
imp 884 4296
spec 800 8 1461
spec 4297 1228 4298
mp 255 4299 1345
subst 435 2480 4214 4292 4300
mp 3933 4213 4301
mp 1121 4302 1345
mp 3911 4018 4303
mp 1113 3906 4304
= 0 162
refl 164
law 4307
subst 4306 164 901 1404 4308
spec 4297 128 4298
mp 255 4310 1345
subst 435 901 164 4309 4311
subst 435 164 143 1345 4312
mp 513 4305 4313
intro 4314
intro 4315
gen 4316
intro 4317
intro 4318
intro 4319
intro 4320
intro 4321
intro 4322
intro 4323
intro 4324
intro 4325
intro 4326
gen 4327
gen 4328
gen 4329
gen 4330
gen 4331
gen 4332
gen 4333
gen 4334
gen 4335
gen 4336
gen 4337
mp 1182 3905 4338
intro 4339
+ 1054 1058
* 961 20
* 731 128
+ 1588 4343
= 4344 0
* 20 731
+ 745 4346
= 0 1062
= 1062 0
+ 439 731
* 4350 20
+ 731 1031
* 4352 128
= 4353 0
+ 1058 1054
+ 4343 1588
= 4356 0
+ 745 1054
* 128 731
+ 4359 1588
+ 4359 0
= 4360 4361
* 0 1031
= 1738 4363
spec 72 731 1345
spec 4364 20 4365
refl 4358
law 4367
subst 4362 1054 4346 4366 4368
+ 0 1588
= 4356 4370
* 0 731
= 965 4372
spec 72 439 1345
spec 4373 20 4374
refl 4355
law 4376
subst 4371 1058 745 4375 4377
subst 4357 4358 4347 4369 4378
* 4352 0
+ 965 1738
= 4380 4381
+ 1031 8
* 4383 0
+ 1738 65
= 4384 4385
all 4386
spec 86 439 1345
spec 4387 731 4388
spec 4382 20 4389
subst 4354 4355 4347 4379 4390
= 1062 1383
+ 1031 0
+ 0 1031
= 4393 4394
spec 18 731 1345
spec 4395 439 4396
refl 4342
law 4398
subst 4392 961 4350 4397 4399
subst 4349 4351 4347 4391 4400
subst 4348 4342 4347 4401 4399
+ 4346 745
* 128 1031
+ 4404 0
+ 0 4404
= 4405 4406
spec 18 4346 1345
spec 4407 745 4408
+ 4346 1058
+ 4404 4343
= 4411 4405
refl 4410
law 4413
subst 4412 1058 745 4375 4414
+ 0 4343
= 4344 4416
refl 4341
law 4418
subst 4417 1054 4346 4366 4419
subst 4345 4410 4403 4415 4420
subst 4345 4403 4347 4409 4421
subst 4345 4347 4342 4402 4422
+ 1207 1211
= 65 4424
imp 4425 95
all 4426
imp 4427 95
+ 1054 1053
+ 4429 128
+ 1058 1057
+ 4431 143
= 4430 4432
* 1053 1057
= 4434 1
* 1054 1058
= 4436 1
* 1588 4343
= 4438 1
* 1207 1211
= 4440 1
= 946 1
+ 1588 1207
+ 4443 143
+ 4343 1211
+ 4445 439
= 4444 4446
+ 1646 1650
= 65 4448
imp 4449 95
all 4450
imp 4451 95
= 65 961
imp 4453 95
all 4454
imp 4455 95
* 1050 143
* 1031 143
+ 4457 4458
= 65 4459
imp 4460 95
all 4461
imp 4462 95
imp 4456 4463
imp 4452 4464
imp 4447 4465
imp 4442 4466
imp 4441 4467
imp 4439 4468
* 4457 4458
= 4470 1
* 1646 1650
= 4472 1
= 1760 1
+ 4457 1646
+ 4475 8
+ 4458 1650
+ 4477 731
= 4476 4478
+ 1659 1663
= 65 4480
imp 4481 95
all 4482
imp 4483 95
+ 1031 20
= 65 4485
imp 4486 95
all 4487
imp 4488 95
* 1067 439
* 1050 439
+ 4490 4491
= 65 4492
imp 4493 95
all 4494
imp 4495 95
imp 4489 4496
imp 4484 4497
imp 4479 4498
imp 4474 4499
imp 4473 4500
imp 4471 4501
all 4502
* 4490 4491
= 4504 1
* 1659 1663
= 4506 1
+ 4490 1659
+ 4508 8
+ 4491 1663
+ 4510 20
= 4509 4511
* 1099 439
* 1100 439
+ 4513 4514
= 65 4515
imp 4516 95
all 4517
imp 4518 95
* 1089 731
* 1067 731
+ 4520 4521
= 65 4522
imp 4523 95
all 4524
imp 4525 95
imp 1009 4526
imp 4519 4527
imp 4512 4528
imp 1005 4529
imp 4507 4530
imp 4505 4531
all 4532
all 4533
* 4520 4521
= 4535 1
* 4513 128
= 4537 1
+ 4520 4513
+ 4539 8
+ 4521 128
+ 4541 20
= 4540 4542
* 1215 731
+ 4544 143
= 65 4545
imp 4546 95
all 4547
imp 4548 95
* 1100 1031
* 1089 1031
+ 4550 4551
= 65 4552
imp 4553 95
all 4554
imp 4555 95
imp 1009 4556
imp 4549 4557
imp 4543 4558
imp 1005 4559
imp 4538 4560
imp 4536 4561
all 4562
all 4563
all 4564
* 4550 4551
= 4566 1
+ 4550 143
+ 4568 8
+ 4551 128
+ 4570 20
= 4569 4571
* 1099 1050
* 1100 1050
+ 4573 4574
= 65 4575
imp 4576 95
all 4577
imp 4578 95
imp 1009 4579
imp 1030 4580
imp 4572 4581
imp 1005 4582
imp 1020 4583
imp 4567 4584
all 4585
all 4586
all 4587
all 4588
* 4573 439
= 4590 1
+ 4573 143
+ 4592 8
= 4593 1024
* 1215 1067
+ 4595 731
= 65 4596
imp 4597 95
all 4598
imp 4599 95
imp 1009 4600
imp 1030 4601
imp 4594 4602
imp 1005 4603
imp 1020 4604
imp 4591 4605
all 4606
all 4607
all 4608
all 4609
all 4610
spec 1048 1054 1345
spec 4611 1058 4612
spec 4589 1053 4613
spec 4565 1057 4614
spec 4534 143 4615
spec 4503 128 4616
spec 4469 0 4617
= 4438 0
* 20 20
* 1018 4620
* 128 128
* 1204 4622
= 4623 0
* 1 4620
spec 55 4620 1345
* 0 4622
= 4623 4627
refl 4621
law 4629
subst 4628 1018 1 1345 4630
subst 4624 4625 1 4626 4631
* 439 731
* 20 4633
* 20 4634
= 0 4623
* 4633 4620
* 731 1031
* 4638 4622
= 4639 0
* 20 4346
* 439 4641
* 128 4404
* 731 4643
= 4644 0
* 439 4346
* 20 4646
* 731 4404
* 128 4648
= 4649 322
= 4648 0
* 745 731
* 4359 0
* 128 965
= 4653 4654
spec 1395 439 1396
spec 4655 731 4656
* 1058 731
* 4343 1031
= 4659 4363
refl 4658
law 4661
subst 4660 1058 745 4375 4662
= 0 4659
* 4343 0
* 731 322
= 4665 4666
* 1057 0
* 1031 65
= 4668 4669
all 4670
spec 92 439 1345
spec 4671 20 4672
spec 4667 731 4673
subst 4664 4658 4646 4674 4662
subst 4651 4658 4652 4663 4675
subst 4651 4652 4634 4657 4676
refl 4647
law 4678
subst 4650 4646 4634 4677 4679
* 745 4346
spec 4655 4346 4656
* 1058 4346
* 4343 4404
* 0 4404
= 4684 4685
refl 4683
law 4687
subst 4686 1058 745 4375 4688
= 0 4684
spec 4667 4346 4673
subst 4690 4683 4642 4691 4688
subst 4645 4683 4681 4689 4692
subst 4645 4681 4647 4682 4693
subst 4645 4647 4635 4680 4694
* 731 4620
* 439 4696
* 1031 4622
* 731 4698
= 4699 965
= 4698 0
* 20 1054
* 128 1588
= 4703 322
refl 4702
law 4705
subst 4704 1054 4346 4366 4706
* 4346 20
* 4404 0
* 128 1738
= 4709 4710
spec 1395 731 1396
spec 4711 20 4712
* 1054 20
* 1588 128
= 4715 1383
refl 4714
law 4717
subst 4716 1054 4346 4366 4718
= 0 4715
* 1588 0
* 1031 322
= 4721 4722
* 1053 0
* 1050 65
= 4724 4725
all 4726
spec 92 731 1345
spec 4727 20 4728
spec 4723 20 4729
subst 4720 4714 4696 4730 4718
subst 4701 4714 4708 4719 4731
subst 4701 4708 4702 4713 4732
subst 4701 4702 4641 4707 4733
refl 4697
law 4735
subst 4700 4696 4641 4734 4736
* 4638 0
* 731 1738
= 4738 4739
spec 4671 731 4672
spec 4740 4620 4741
subst 4640 4697 4642 4737 4742
subst 4640 4642 4635 4695 4743
spec 4364 439 4365
subst 4628 1018 4633 4745 4630
subst 4624 4637 4635 4744 4746
subst 4636 4621 4635 4747 4630
* 4346 745
* 4404 4359
= 4750 0
* 731 745
* 20 4752
* 1031 4359
* 128 4754
= 4755 322
= 4754 0
* 20 1018
* 128 1204
= 4759 322
refl 4758
law 4761
subst 4760 1018 4633 4745 4762
* 4346 439
spec 4711 439 4712
* 1054 439
* 1588 731
= 4767 4372
refl 4766
law 4769
subst 4768 1054 4346 4366 4770
= 0 4767
spec 4723 439 4729
subst 4772 4766 4752 4773 4770
subst 4757 4766 4764 4771 4774
subst 4757 4764 4758 4765 4775
subst 4757 4758 4634 4763 4776
refl 4753
law 4778
subst 4756 4752 4634 4777 4779
spec 4711 745 4712
subst 4751 4753 4635 4780 4781
* 4346 1058
* 4404 4343
= 4784 4709
refl 4783
law 4786
subst 4785 1058 745 4375 4787
* 0 4343
= 4438 4789
refl 4436
law 4791
subst 4790 1054 4346 4366 4792
subst 4619 4783 4749 4788 4793
subst 4619 4749 4635 4782 4794
subst 4619 4635 4621 4748 4795
subst 4619 4621 1 4632 4796
mp 4437 4618 4797
= 4440 0
* 8 8
* 1051 4800
* 1202 4620
= 4802 0
* 1 4800
spec 55 4800 1345
* 0 4620
= 4802 4806
refl 4801
law 4808
subst 4807 1051 1 1345 4809
subst 4803 4804 1 4805 4810
* 1031 1050
* 8 4812
* 8 4813
= 0 4802
* 4812 4800
* 1050 1067
* 4817 4620
= 4818 0
* 8 1050
* 8 4820
* 1031 4821
* 20 1067
* 20 4823
* 1050 4824
= 4825 0
* 1031 4820
* 8 4827
* 1050 4823
* 20 4829
= 4830 76
= 4829 0
* 8 1031
* 4833 1050
* 20 1050
* 4835 0
* 1050 0
* 20 4837
= 4836 4838
spec 1375 1031 1376
spec 4839 1050 4840
* 1057 1050
* 1211 1067
* 0 1067
= 4843 4844
* 0 1050
= 4837 4846
spec 72 1031 1345
spec 4847 8 4848
refl 4842
law 4850
subst 4845 1057 4833 4849 4851
= 0 4843
* 1211 0
* 1050 76
= 4854 4855
* 1067 8
* 4857 0
* 1067 65
= 4858 4859
all 4860
spec 92 1031 1345
spec 4861 8 4862
spec 4856 1050 4863
subst 4853 4842 4827 4864 4851
subst 4832 4842 4834 4852 4865
subst 4832 4834 4813 4841 4866
refl 4828
law 4868
subst 4831 4827 4813 4867 4869
* 4833 4820
spec 4839 4820 4840
* 1057 4820
* 1211 4823
* 0 4823
= 4874 4875
refl 4873
law 4877
subst 4876 1057 4833 4849 4878
= 0 4874
spec 4856 4820 4863
subst 4880 4873 4822 4881 4878
subst 4826 4873 4871 4879 4882
subst 4826 4871 4828 4872 4883
subst 4826 4828 4814 4870 4884
* 1050 4800
* 1031 4886
* 1067 4620
* 1050 4888
= 4889 4837
= 4888 0
* 8 1053
* 20 1207
= 4893 76
= 1095 4844
spec 72 1050 1345
spec 4895 8 4896
refl 4892
law 4898
subst 4894 1053 4820 4897 4899
* 4820 8
* 4823 0
* 20 1095
= 4902 4903
spec 1375 1050 1376
spec 4904 8 4905
* 1053 8
* 1207 20
= 4908 3060
refl 4907
law 4910
subst 4909 1053 4820 4897 4911
= 0 4908
* 1207 0
* 1067 76
= 4914 4915
* 1210 0
* 1089 65
= 4917 4918
all 4919
spec 92 1050 1345
spec 4920 8 4921
spec 4916 8 4922
subst 4913 4907 4886 4923 4911
subst 4891 4907 4901 4912 4924
subst 4891 4901 4892 4906 4925
subst 4891 4892 4821 4900 4926
refl 4887
law 4928
subst 4890 4886 4821 4927 4929
* 4817 0
* 1050 1095
= 4931 4932
spec 4861 1050 4862
spec 4933 4800 4934
subst 4819 4887 4822 4930 4935
subst 4819 4822 4814 4885 4936
spec 4895 1031 4896
subst 4807 1051 4812 4938 4809
subst 4803 4816 4814 4937 4939
subst 4815 4801 4814 4940 4809
* 4820 4833
* 4823 4835
= 4943 0
* 1050 4833
* 8 4945
* 1067 4835
* 20 4947
= 4948 76
= 4947 0
* 8 1051
* 20 1202
= 4952 76
refl 4951
law 4954
subst 4953 1051 4812 4938 4955
* 4820 1031
spec 4904 1031 4905
* 1053 1031
* 1207 1050
= 4960 4846
refl 4959
law 4962
subst 4961 1053 4820 4897 4963
= 0 4960
spec 4916 1031 4922
subst 4965 4959 4945 4966 4963
subst 4950 4959 4957 4964 4967
subst 4950 4957 4951 4958 4968
subst 4950 4951 4813 4956 4969
refl 4946
law 4971
subst 4949 4945 4813 4970 4972
spec 4904 4833 4905
subst 4944 4946 4814 4973 4974
* 4820 1057
* 4823 1211
= 4977 4902
refl 4976
law 4979
subst 4978 1057 4833 4849 4980
* 0 1211
= 4440 4982
refl 4434
law 4984
subst 4983 1053 4820 4897 4985
subst 4799 4976 4942 4981 4986
subst 4799 4942 4814 4975 4987
subst 4799 4814 4801 4941 4988
subst 4799 4801 1 4811 4989
mp 4435 4798 4990
mp 1020 4991 1345
= 4444 0
+ 1207 1588
+ 4994 143
= 4995 0
+ 1211 4343
+ 4997 439
= 4998 0
+ 745 143
+ 4833 5000
= 0 4446
= 4446 0
+ 4833 745
+ 5004 143
+ 4835 4359
+ 5006 0
+ 4835 4361
= 5007 5008
* 128 1067
+ 5010 8
+ 5011 0
+ 5010 11
= 5012 5013
all 5014
spec 26 4833 1345
spec 5015 745 5016
spec 5009 143 5017
+ 0 439
= 4446 5019
= 4445 0
+ 745 4833
+ 0 4359
= 4361 5023
spec 18 745 1345
spec 5024 4833 5025
+ 745 1057
+ 4359 1211
= 5028 4361
refl 5027
law 5030
subst 5029 1057 4833 4849 5031
+ 0 1211
= 4445 5033
refl 4431
law 5035
subst 5034 1058 745 4375 5036
subst 5021 5027 5022 5032 5037
subst 5021 5022 5004 5026 5038
refl 4432
law 5040
subst 5020 4431 5004 5039 5041
subst 5003 5005 5001 5018 5042
subst 5002 4432 5001 5043 5041
= 4998 5019
= 4997 0
+ 4833 1058
+ 4835 4343
+ 4835 0
= 5048 5049
refl 5047
law 5051
subst 5050 1058 745 4375 5052
= 4997 4416
refl 1059
law 5055
subst 5054 1057 4833 4849 5056
subst 5046 5047 5004 5053 5057
refl 1060
law 5059
subst 5045 1059 5004 5058 5060
subst 4999 5005 5001 5018 5061
subst 4999 5001 4432 5044 5062
subst 4996 1060 4432 5063 1345
+ 4346 128
+ 4820 5065
= 0 4995
+ 4820 4346
+ 5068 128
+ 4823 4404
+ 5070 0
+ 4823 4405
= 5071 5072
* 128 1089
+ 5074 8
+ 5075 0
+ 5074 11
= 5076 5077
all 5078
spec 26 4820 1345
spec 5079 4346 5080
spec 5073 128 5081
+ 0 143
= 4995 5083
= 4994 0
+ 4820 1054
+ 4823 1588
+ 4823 0
= 5087 5088
refl 5086
law 5090
subst 5089 1054 4346 4366 5091
= 4994 4370
refl 1055
law 5094
subst 5093 1053 4820 4897 5095
subst 5085 5086 5068 5092 5096
refl 1056
law 5098
subst 5084 1055 5068 5097 5099
subst 4996 5069 5066 5082 5100
subst 5067 1056 5066 5101 5099
= 4444 5083
= 4443 0
+ 4346 4820
spec 4407 4820 4408
+ 4346 1053
+ 4404 1207
= 5108 4405
refl 5107
law 5110
subst 5109 1053 4820 4897 5111
+ 0 1207
= 4443 5113
refl 4429
law 5115
subst 5114 1054 4346 4366 5116
subst 5104 5107 5105 5112 5117
subst 5104 5105 5068 5106 5118
refl 4430
law 5120
subst 5103 4429 5068 5119 5121
subst 4993 5069 5066 5082 5122
subst 4993 5066 1056 5102 5123
subst 4993 1056 4432 5064 5124
mp 4433 4992 5125
* 1117 8
+ 1053 1057
= 1069 0
+ 4833 4820
= 0 4424
= 4424 0
+ 4820 4833
+ 0 4823
= 5088 5134
spec 18 4820 1345
spec 5135 4833 5136
+ 4820 1057
+ 4823 1211
= 5139 5088
refl 5138
law 5141
subst 5140 1057 4833 4849 5142
= 4424 5033
refl 5128
law 5145
subst 5144 1053 4820 4897 5146
subst 5132 5138 5133 5143 5147
subst 5132 5133 5130 5137 5148
subst 5131 5128 5130 5149 5146
+ 1031 1050
* 5151 8
+ 1050 1067
* 5153 20
= 5154 0
+ 1057 1053
+ 1211 1207
= 5157 0
+ 4833 1053
+ 4835 1207
= 5160 5049
refl 5159
law 5162
subst 5161 1053 4820 4897 5163
= 5157 5113
refl 5156
law 5166
subst 5165 1057 4833 4849 5167
subst 5158 5159 5130 5164 5168
* 5153 0
+ 4837 1095
= 5170 5171
+ 1067 8
* 5173 0
+ 1095 65
= 5174 5175
all 5176
spec 86 1031 1345
spec 5177 1050 5178
spec 5172 8 5179
subst 5155 5156 5130 5169 5180
= 1069 3060
+ 1067 0
+ 0 1067
= 5183 5184
spec 18 1050 1345
spec 5185 1031 5186
refl 5127
law 5188
subst 5182 1117 5151 5187 5189
subst 5129 5152 5130 5181 5190
subst 5129 5130 5128 5150 5191
subst 435 5127 5128 5192 1345
mp 4428 5126 5193
mp 1030 5194 1345
subst 435 4341 4342 4423 5195
intro 5196
intro 5197
intro 5198
intro 5199
intro 5200
intro 5201
gen 5202
gen 5203
gen 5204
gen 5205
gen 5206
gen 5207
gen 5208
gen 5209
gen 5210
mp 1159 4340 5211
intro 5212
spec 1226 0 1345
imp 4023 1220
imp 1220 4023
imp 5216 95
imp 5215 5217
imp 5218 95
imp 821 5219
imp 4039 1641
imp 1641 4039
imp 5222 95
imp 5221 5223
imp 5224 95
imp 805 5225
all 5226
spec 817 1228 1345
spec 5227 8 5228
spec 5220 0 5229
imp 1583 774
imp 880 5231
spec 835 20 1564
spec 5232 8 5233
mp 374 5234 1345
mp 3952 5235 4009
mp 805 5230 5236
mp 3934 1345 1345
intro 5238
intro 5239
mp 3937 5237 5240
intro 5241
dne 5242
imp 1257 4023
imp 3922 5244
imp 1653 5245
imp 1052 5246
imp 1091 5247
imp 1655 5248
imp 1113 4039
imp 4044 5250
imp 4034 5251
imp 1203 5252
imp 1201 5253
imp 1657 5254
all 5255
imp 1232 4061
imp 4023 5257
imp 4056 5258
imp 1091 5259
imp 1655 5260
imp 1715 5261
all 5262
all 5263
imp 4086 4081
imp 4091 5265
imp 4076 5266
imp 4071 5267
imp 1657 5268
imp 1776 5269
all 5270
all 5271
all 5272
imp 1030 4110
imp 4115 5274
imp 4105 5275
imp 1020 5276
imp 1715 5277
imp 1832 5278
all 5279
all 5280
all 5281
all 5282
imp 1030 4138
imp 4144 5284
imp 4133 5285
imp 1020 5286
imp 4127 5287
imp 1883 5288
all 5289
all 5290
all 5291
all 5292
all 5293
imp 1030 4165
imp 1066 5295
imp 4160 5296
imp 1020 5297
imp 1019 5298
imp 1917 5299
all 5300
all 5301
all 5302
all 5303
all 5304
all 5305
imp 1030 4188
imp 1066 5307
imp 4182 5308
imp 1020 5309
imp 1019 5310
imp 4178 5311
all 5312
all 5313
all 5314
all 5315
all 5316
all 5317
all 5318
spec 1087 1100 1345
spec 5319 1089 5320
spec 5306 1067 5321
spec 5294 1050 5322
spec 5283 1031 5323
spec 5273 731 5324
spec 5264 20 5325
spec 5256 8 5326
spec 5249 0 5327
mp 1201 5328 1345
mp 1203 5329 1345
mp 1205 5330 1345
mp 1214 5331 1345
* 20 1068
* 128 1109
= 5334 0
+ 4835 4823
= 0 3907
= 3907 0
+ 1067 1089
* 5339 128
= 5340 0
+ 1650 1646
= 5342 0
+ 5010 1646
+ 5010 0
= 5344 5345
* 0 1089
= 1092 5347
spec 72 1067 1345
spec 5348 20 5349
refl 5160
law 5351
subst 5346 1207 4823 5350 5352
+ 0 1646
= 5342 5354
spec 4895 20 4896
refl 5157
law 5357
subst 5355 1211 4835 5356 5358
subst 5343 5160 5336 5353 5359
* 5339 0
+ 1095 1092
= 5361 5362
+ 1089 8
* 5364 0
+ 1092 65
= 5365 5366
all 5367
spec 86 1050 1345
spec 5368 1067 5369
spec 5363 20 5370
subst 5341 5157 5336 5360 5371
= 3907 1383
+ 1089 0
+ 0 1089
= 5374 5375
spec 18 1067 1345
spec 5376 1050 5377
refl 1069
law 5379
subst 5373 1068 5153 5378 5380
subst 5338 5154 5336 5372 5381
subst 5337 1069 5336 5382 5380
* 20 5153
* 128 5183
+ 5010 322
= 5385 5386
* 143 11
+ 473 475
= 5388 5389
all 5390
spec 80 20 1345
spec 5391 1050 5392
spec 5387 1067 5393
= 5334 322
refl 5333
law 5396
subst 5395 1068 5153 5378 5397
subst 5335 5384 5336 5394 5398
subst 5335 5336 1069 5383 5399
= 76 473
imp 5401 95
all 5402
imp 5403 95
imp 880 5404
spec 800 20 1461
spec 5405 1068 5406
mp 374 5407 1345
subst 435 5333 1069 5400 5408
mp 3911 5332 5409
mp 1121 5410 1345
mp 3933 5243 5411
mp 1105 5214 5412
= 0 600
refl 542
law 5415
subst 5414 542 755 1414 5416
spec 5405 128 5406
mp 374 5418 1345
subst 435 755 542 5417 5419
subst 435 542 439 1345 5420
mp 735 5413 5421
intro 5422
intro 5423
gen 5424
intro 5425
intro 5426
intro 5427
intro 5428
intro 5429
intro 5430
intro 5431
intro 5432
intro 5433
intro 5434
gen 5435
gen 5436
gen 5437
gen 5438
gen 5439
gen 5440
gen 5441
gen 5442
gen 5443
gen 5444
gen 5445
mp 1144 5213 5446
intro 5447
= 0 1069
subst 5449 5127 5130 5191 5189
subst 5132 5130 5127 5450 5149
= 65 4344
imp 5452 95
all 5453
imp 5454 95
= 4995 4998
imp 4456 4452
imp 4463 5457
imp 5456 5458
imp 4442 5459
imp 4439 5460
imp 4441 5461
+ 1646 4457
+ 5463 8
+ 1650 4458
+ 5465 731
= 5464 5466
imp 4489 4484
imp 4496 5468
imp 5467 5469
imp 4474 5470
imp 4471 5471
imp 4473 5472
all 5473
+ 1659 4490
+ 5475 8
+ 1663 4491
+ 5477 20
= 5476 5478
imp 1009 4519
imp 4526 5480
imp 5479 5481
imp 1005 5482
imp 4505 5483
imp 4507 5484
all 5485
all 5486
* 4513 4514
= 5488 1
* 4520 128
= 5490 1
+ 4513 4520
+ 5492 8
+ 4514 128
+ 5494 20
= 5493 5495
= 65 4568
imp 5497 95
all 5498
imp 5499 95
* 1099 731
+ 4544 5501
= 65 5502
imp 5503 95
all 5504
imp 5505 95
imp 1009 5506
imp 5500 5507
imp 5496 5508
imp 1005 5509
imp 5491 5510
imp 5489 5511
all 5512
all 5513
all 5514
* 4544 5501
= 5516 1
+ 4545 8
+ 5501 128
+ 5519 20
= 5518 5520
* 1636 1031
* 1215 1031
+ 5522 5523
= 65 5524
imp 5525 95
all 5526
imp 5527 95
imp 1009 5528
imp 1030 5529
imp 5521 5530
imp 1005 5531
imp 1020 5532
imp 5517 5533
all 5534
all 5535
all 5536
all 5537
* 5522 439
= 5539 1
+ 5522 143
+ 5541 8
= 5542 1024
* 1667 1050
+ 5544 731
= 65 5545
imp 5546 95
all 5547
imp 5548 95
imp 1009 5549
imp 1030 5550
imp 5543 5551
imp 1005 5552
imp 1020 5553
imp 5540 5554
all 5555
all 5556
all 5557
all 5558
all 5559
spec 1048 1053 1345
spec 5560 1057 5561
spec 5538 1054 5562
spec 5515 1058 5563
spec 5487 143 5564
spec 5474 128 5565
spec 5462 0 5566
mp 4435 5567 4990
mp 4437 5568 4797
mp 1020 5569 1345
mp 1061 5570 1345
= 0 4344
subst 5572 4341 4347 4422 4419
subst 4349 4347 4341 5573 4401
subst 435 4342 4341 5574 1345
mp 5455 5571 5575
mp 1030 5576 1345
subst 435 5128 5127 5451 5577
intro 5578
intro 5579
intro 5580
intro 5581
intro 5582
intro 5583
gen 5584
gen 5585
gen 5586
gen 5587
gen 5588
gen 5589
gen 5590
gen 5591
gen 5592
mp 1088 5448 5593
intro 5594
= 731 1
imp 5596 95
= 439 1
+ 1021 128
= 65 5599
imp 5600 95
all 5601
imp 5602 95
+ 1031 439
+ 5604 20
= 65 5605
imp 5606 95
all 5607
imp 5608 95
imp 1816 95
all 5610
imp 5611 95
+ 1050 8
= 76 5613
imp 5614 95
all 5615
imp 5616 95
imp 435 5617
imp 5612 5618
spec 875 0 1345
spec 874 731 5620
spec 5619 439 5621
= 65 5604
imp 5623 95
all 5624
imp 5625 95
imp 5617 5612
imp 435 5627
spec 421 0 1345
spec 420 731 5629
spec 5628 143 5630
imp 378 95
imp 513 5632
imp 513 95
imp 735 5634
imp 5635 95
imp 4456 5636
imp 4442 5637
imp 1224 1010
imp 5639 95
imp 4489 5640
imp 4474 5641
all 5642
spec 1016 143 1345
spec 5643 128 5644
spec 5638 0 5645
mp 1020 5646 1345
mp 1030 5647 1345
mp 513 1345 1345
intro 5649
intro 5650
mp 5633 5648 5651
intro 5652
dne 5653
mp 513 5631 5654
+ 1050 731
+ 5656 8
= 76 5657
imp 5658 95
all 5659
imp 5660 95
= 76 5656
imp 5662 95
all 5663
imp 5664 95
imp 5661 5665
imp 435 5666
spec 420 1021 5629
spec 5667 8 5668
= 542 1
= 65 963
imp 5671 95
all 5672
imp 5673 95
imp 374 95
imp 378 5675
imp 5676 95
imp 5674 5677
imp 5670 5678
= 473 1
+ 439 20
= 65 5681
imp 5682 95
all 5683
imp 5684 95
imp 513 1010
imp 5686 95
imp 5685 5687
imp 5680 5688
all 5689
spec 1016 20 1345
spec 5690 8 5691
spec 5679 0 5692
mp 1005 5693 1345
mp 1009 5694 1345
mp 255 1345 1345
intro 5696
intro 5697
mp 1011 5695 5698
intro 5699
dne 5700
mp 255 5669 5701
mp 5609 5702 1345
mp 5626 5655 5703
mp 1224 5622 5704
mp 735 5705 1345
intro 5706
= 0 5605
refl 1022
law 5709
subst 5708 1022 1024 1345 5710
subst 435 1024 1022 5711 1345
mp 5609 5707 5712
intro 5713
= 65 1021
imp 5715 95
all 5716
imp 5717 95
= 76 5604
imp 5719 95
all 5720
imp 5721 95
+ 5604 8
= 76 5723
imp 5724 95
all 5725
imp 5726 95
imp 435 5727
imp 5722 5728
spec 874 1023 5620
spec 5729 20 5730
imp 3980 95
all 5732
imp 5733 95
= 76 4383
imp 5735 95
all 5736
imp 5737 95
imp 435 5738
imp 5734 5739
spec 874 439 5620
spec 5740 128 5741
mp 735 5742 1345
mp 5633 5648 1472
intro 5744
dne 5745
mp 378 5743 5746
mp 5718 5731 5747
mp 374 1345 1345
intro 5749
intro 5750
mp 1011 5695 5751
intro 5752
dne 5753
mp 374 5748 5754
mp 5603 5714 5755
intro 5756
= 0 731
refl 439
law 5759
subst 5758 439 1 1345 5760
spec 108 0 1345
subst 435 1 439 5761 5762
mp 735 5757 5763
intro 5764
= 1738 1
= 1031 1
imp 5767 95
imp 5768 207
imp 5766 5769
spec 1003 731 1345
spec 5770 439 5771
mp 1019 5772 1345
mp 5597 5773 1345
mp 5598 5765 5774
mp 1036 1345 5775
intro 5776
mp 1224 5622 1345
imp 5738 5734
imp 435 5779
spec 420 439 5629
spec 5780 128 5781
mp 378 5782 5746
imp 5727 5722
imp 435 5784
spec 420 1023 5629
spec 5785 20 5786
mp 374 5787 5754
mp 5603 5788 1345
mp 5718 5783 5789
mp 735 5778 5790
intro 5791
subst 435 1022 1024 1345 1345
mp 5603 5792 5793
intro 5794
imp 435 5661
imp 5665 5796
spec 874 1021 5620
spec 5797 8 5798
spec 5619 143 5621
mp 1224 5800 1345
mp 513 5801 5654
mp 5626 5799 5802
mp 255 5803 5701
mp 5609 5795 5804
intro 5805
= 0 1031
refl 731
law 5808
subst 5807 731 1 1345 5809
subst 435 1 731 5810 5762
mp 1224 5806 5811
mp 1036 1345 5812
intro 5813
mp 5597 5777 5814
intro 5815
dne 5816
intro 5817
intro 5818
intro 5819
intro 5820
intro 5821
intro 5822
gen 5823
gen 5824
gen 5825
gen 5826
gen 5827
gen 5828
gen 5829
mp 1049 5595 5830
intro 5831
= 922 0
+ 20 1
add0 20
law 5835
= 922 129
refl 21
law 5838
subst 5837 8 1 1345 5839
subst 5833 5834 20 5836 5840
subst 435 21 20 5841 1345
mp 374 1345 5842
subst 435 1 8 2540 5762
mp 255 5843 5844
intro 5845
intro 5846
= 322 1
imp 653 95
imp 5849 207
imp 5848 5850
spec 1003 20 1345
spec 5851 8 5852
mp 1005 5853 1345
mp 717 5854 1345
mp 340 5847 5855
mp 1012 1345 5856
intro 5857
refl 20
law 5859
subst 316 20 1 1345 5860
subst 435 1 20 5861 5762
mp 374 1345 5862
= 922 45
subst 5864 20 1 1345 5839
subst 5833 3031 8 3032 5865
subst 435 21 8 5866 1345
mp 255 5863 5867
intro 5868
mp 1012 1345 5869
intro 5870
mp 717 5858 5871
intro 5872
dne 5873
intro 5874
intro 5875
gen 5876
gen 5877
gen 5878
mp 1017 5832 5879
intro 5880
= 1 65
imp 3283 95
imp 270 5883
spec 205 1 1345
spec 5884 65 5885
= 266 164
imp 5887 95
all 5888
imp 5889 95
imp 270 5890
imp 321 5891
spec 870 8 1345
spec 5892 0 5893
imp 3159 95
imp 5883 270
imp 118 5896
spec 226 1 1345
spec 5897 8 5898
spec 118 8 1345
mp 2558 5899 5900
subst 207 1 8 1345 3170
mp 340 1345 5902
intro 5903
mp 5895 5901 5904
mp 346 5894 5905
spec 5897 0 5898
spec 118 0 1345
mp 118 5907 5908
subst 207 1 0 1345 3170
mp 207 1345 5910
intro 5911
mp 5883 5909 5912
mp 270 5906 5913
mp 867 5886 5914
= 0 75
refl 65
law 5917
subst 5916 65 1 1345 5918
mp 5882 5915 5919
intro 5920
dne 5921
mp 207 1345 5922
intro 5923
mp 207 1345 1345
intro 5925
mp 208 5924 5926
intro 5927
dne 5928
intro 5929
intro 5930
gen 5931
gen 5932
mp 1004 5881 5933
intro 5934
spec 862 0 1345
= 1285 2821
imp 5937 95
all 5938
imp 5939 95
= 143 1
imp 5941 95
* 1058 0
= 5943 440
imp 5944 95
all 5945
imp 5946 95
imp 5947 435
imp 5942 5948
imp 5598 95
* 1054 0
= 5951 1760
imp 5952 95
all 5953
imp 5954 95
imp 5955 435
imp 5950 5956
all 5957
spec 721 128 1345
spec 5958 0 5959
spec 5949 57 5960
= 1 128
spec 5884 128 5885
mp 659 5963 1345
= 0 143
refl 128
law 5966
subst 5965 128 1 1345 5967
mp 5962 5964 5968
intro 5969
mp 5849 5961 5970
= 5943 8
imp 5972 95
all 5973
imp 5974 95
= 0 2821
spec 59 128 1345
refl 2600
law 5978
subst 5976 2600 128 5977 5979
= 1285 439
imp 5981 95
all 5982
imp 5983 95
= 1285 731
imp 5985 95
all 5986
imp 5987 95
mp 1248 1345 1345
intro 5989
intro 5990
mp 1250 1345 5991
intro 5992
dne 5993
mp 1245 1345 1345
intro 5995
intro 5996
mp 1247 5994 5997
intro 5998
dne 5999
spec 1244 322 6000
imp 435 5947
imp 435 5955
all 6003
spec 715 128 1345
spec 6004 0 6005
spec 6002 20 6006
mp 374 6007 1345
subst 5975 542 439 1345 6008
mp 5988 6001 6009
spec 6002 8 6006
mp 255 6011 1345
subst 5975 164 143 1345 6012
mp 5984 6010 6013
subst 5975 128 2600 5980 6014
mp 5940 5971 6015
mp 782 5936 6016
intro 6017
intro 6018
gen 6019
intro 6020
intro 6021
intro 6022
intro 6023
gen 6024
gen 6025
gen 6026
gen 6027
gen 6028
mp 999 5935 6029
intro 6030
spec 3951 0 1345
imp 982 374
imp 374 982
imp 6034 95
imp 6033 6035
imp 255 1106
all 6037
imp 1517 378
imp 378 1517
imp 6040 95
imp 6039 6041
imp 6042 95
imp 6038 6043
imp 255 1225
all 6045
= 65 1054
imp 6047 95
all 6048
imp 6049 95
imp 6050 255
imp 255 6050
imp 6052 95
imp 6051 6053
imp 6054 95
imp 6046 6055
all 6056
spec 829 128 1345
spec 6057 20 6058
spec 6044 0 6059
imp 374 1114
all 6061
spec 3947 128 3948
mp 255 6063 1345
imp 513 803
all 6065
imp 1581 6038
spec 839 128 1345
spec 6067 8 6068
mp 6066 6069 1345
mp 6062 6064 6070
mp 3917 6060 6071
mp 6033 1345 1345
intro 6073
intro 6074
mp 6036 6072 6075
intro 6076
dne 6077
mp 982 6078 1345
mp 374 6032 6079
mp 255 6080 1345
intro 6081
intro 6082
gen 6083
intro 6084
intro 6085
gen 6086
gen 6087
gen 6088
mp 989 6031 6089
intro 6090
+ 1057 439
+ 1760 143
+ 6092 6093
= 6094 0
* 961 0
+ 6096 963
* 1032 8
+ 6098 1026
= 6099 0
+ 76 963
+ 164 1026
+ 164 0
= 6102 6103
refl 6101
law 6105
subst 6104 963 8 1345 6106
+ 70 1026
= 6099 6108
refl 6097
law 6110
subst 6109 961 20 1345 6111
subst 6100 6101 351 6107 6112
+ 128 143
+ 4372 6114
+ 2298 6115
= 0 6099
+ 2298 4372
+ 6118 6114
* 8 731
+ 6120 4833
+ 6121 0
+ 4833 0
+ 6120 6123
= 6122 6124
* 20 1031
+ 6126 8
+ 6127 0
+ 6126 11
= 6128 6129
all 6130
spec 26 2298 1345
spec 6131 4372 6132
spec 6125 6114 6133
+ 6118 963
+ 6121 1026
= 6136 6122
+ 439 0
= 6138 5019
spec 18 143 1345
spec 6139 128 6140
refl 6135
law 6142
subst 6137 963 6114 6141 6143
+ 0 1026
= 6099 6145
= 6098 0
* 4350 0
* 4352 8
= 6149 0
+ 442 965
+ 1760 1057
= 6152 0
+ 2298 965
+ 6120 1057
+ 6120 0
= 6155 6156
spec 4364 0 4365
refl 6154
law 6159
subst 6157 965 4372 6158 6160
+ 0 1057
= 6152 6162
spec 4373 0 4374
refl 6151
law 6165
subst 6163 442 2298 6164 6166
subst 6153 6154 6118 6161 6167
spec 4382 0 4389
subst 6150 6151 6118 6168 6169
= 6098 70
refl 6096
law 6172
subst 6171 961 4350 4397 6173
subst 6147 6148 6118 6170 6174
subst 6146 6096 6118 6175 6111
subst 6100 6135 6119 6144 6176
subst 6100 6119 6116 6134 6177
subst 6117 6097 6116 6178 6111
+ 4372 143
+ 2298 128
+ 6180 6181
+ 4833 439
+ 6120 143
+ 6183 6184
= 6185 0
+ 2298 6114
+ 4372 6187
+ 4833 6156
= 6189 6124
+ 4835 11
+ 8 5049
= 6191 6192
all 6193
spec 37 4372 1345
spec 6194 2298 6195
spec 6190 6114 6196
+ 143 6181
+ 4372 6198
+ 439 6184
+ 4833 6200
= 6201 6123
= 6200 0
+ 2298 963
+ 6120 1026
= 6205 6156
refl 6204
law 6207
subst 6206 963 6114 6141 6208
+ 439 6156
+ 6120 6138
= 6210 6211
+ 731 11
+ 731 0
+ 8 6214
= 6213 6215
all 6216
spec 37 143 1345
spec 6217 2298 6218
spec 6212 128 6219
subst 6203 6204 6187 6209 6220
refl 6199
law 6222
subst 6202 6198 6187 6221 6223
+ 6183 0
+ 4833 6138
= 6225 6226
+ 4835 8
+ 6228 0
= 6229 6191
all 6230
spec 26 4372 1345
spec 6231 143 6232
spec 6227 6181 6233
subst 6186 6199 6188 6224 6234
subst 6186 6188 6116 6197 6235
+ 6180 967
+ 6183 6093
= 6238 6225
= 6093 5083
refl 967
law 6241
subst 6240 442 2298 6164 6242
refl 6237
law 6244
subst 6239 967 6181 6243 6245
+ 0 6093
= 6094 6247
= 6092 5019
refl 966
law 6250
subst 6249 965 4372 6158 6251
refl 968
law 6253
subst 6248 966 6180 6252 6254
subst 6095 6237 6182 6246 6255
subst 6095 6182 6116 6236 6256
subst 6095 6116 6097 6179 6257
subst 6095 6097 351 6113 6258
intro 6259
intro 6260
gen 6261
gen 6262
gen 6263
gen 6264
gen 6265
gen 6266
gen 6267
mp 978 6091 6268
intro 6269
+ 440 143
* 731 6271
= 6272 0
* 946 0
+ 6274 948
* 1018 8
* 731 143
+ 6276 6277
= 6278 0
+ 76 948
+ 164 6277
= 6281 6103
refl 6280
law 6283
subst 6282 948 8 1345 6284
+ 70 6277
= 6278 6286
refl 6275
law 6288
subst 6287 946 20 1345 6289
subst 6279 6280 351 6285 6290
* 143 439
* 0 6292
+ 6293 1266
= 0 6278
+ 6293 948
* 8 4633
+ 6297 6277
+ 6297 0
= 6298 6299
spec 4373 128 4374
refl 6296
law 6302
subst 6300 948 1266 6301 6303
+ 0 6277
= 6278 6305
= 6276 0
* 6292 0
* 4633 8
= 6309 0
* 143 2298
* 439 6120
= 6312 0
* 1381 439
* 8 439
* 6315 0
* 8 442
= 6316 6317
spec 92 0 1345
spec 91 143 6319
spec 6318 439 6320
* 475 439
* 440 731
= 6323 4372
spec 2312 0 2313
refl 6322
law 6326
subst 6324 475 1381 6325 6327
= 0 6323
spec 2344 0 2345
spec 1436 439 6330
subst 6329 6322 6311 6331 6327
subst 6313 6322 6314 6328 6332
subst 6313 6314 6293 6321 6333
* 143 442
* 439 1760
= 6336 442
refl 6335
law 6338
subst 6337 442 2298 6164 6339
* 4633 0
* 439 965
= 6341 6342
spec 2344 439 2345
spec 6343 0 6344
subst 6310 6335 6311 6340 6345
subst 6310 6311 6293 6334 6346
= 6276 70
spec 4373 143 4374
refl 6274
law 6350
subst 6348 946 6292 6349 6351
subst 6307 6308 6293 6347 6352
subst 6306 6274 6293 6353 6289
subst 6279 6296 6294 6304 6354
subst 6295 6275 6294 6355 6289
+ 1381 128
* 439 6357
+ 6315 143
* 731 6359
= 6360 0
* 439 1381
+ 6362 948
* 731 6315
+ 6364 6277
= 6365 0
= 6365 6305
= 6364 0
* 0 946
* 8 1018
= 6370 65
refl 6369
law 6372
subst 6371 946 6292 6349 6373
* 2298 143
* 6120 0
* 8 965
= 6376 6377
spec 91 439 6319
spec 6378 143 6379
* 442 143
* 1760 439
= 6382 2298
refl 6381
law 6384
subst 6383 442 2298 6164 6385
= 0 6382
spec 4671 0 4672
spec 2343 143 6388
subst 6387 6381 6362 6389 6385
subst 6368 6381 6375 6386 6390
subst 6368 6375 6369 6380 6391
subst 6368 6369 6293 6374 6392
refl 6363
law 6394
subst 6367 6362 6293 6393 6395
subst 6366 6296 6294 6304 6396
+ 6315 0
* 731 6398
+ 6364 965
= 6399 6400
* 1031 11
+ 1057 1738
= 6402 6403
all 6404
spec 80 439 1345
spec 6405 1381 6406
spec 6401 128 6407
subst 6361 6363 6294 6397 6408
= 6272 965
= 6271 5083
refl 950
law 6412
subst 6411 475 1381 6325 6413
refl 951
law 6415
subst 6410 950 6357 6414 6416
subst 6273 6358 6294 6409 6417
subst 6273 6294 6275 6356 6418
subst 6273 6275 351 6291 6419
intro 6420
intro 6421
gen 6422
gen 6423
gen 6424
gen 6425
gen 6426
gen 6427
mp 960 6270 6428
intro 6429
= 600 0
= 755 76
refl 894
law 6433
subst 6432 20 0 1345 6434
= 600 1383
subst 6436 128 8 1345 5416
subst 6431 894 65 6435 6437
intro 6438
intro 6439
gen 6440
gen 6441
gen 6442
gen 6443
mp 945 6430 6444
intro 6445
+ 2618 8
= 0 6447
= 6447 0
spec 6 0 1345
= 6447 16
spec 55 20 1345
refl 933
law 6453
subst 6451 932 1 6452 6454
subst 6449 5 0 6450 6455
subst 6448 933 0 6456 6454
subst 616 0 933 6457 1345
intro 6458
gen 6459
gen 6460
gen 6461
mp 938 6446 6462
intro 6463
= 9 0
+ 0 57
spec 18 0 1345
spec 17 57 6467
+ 8 57
= 0 6469
= 6469 0
s 2
s 3037
= 6473 209
refl 6472
law 6475
subst 6474 2 0 3176 6476
addS 0 1
law 6478
subst 6471 6472 209 6477 6479
refl 6466
law 6481
subst 6470 6466 209 6480 6482
subst 6465 6466 266 6468 6483
gen 6484
mp 931 6464 6485
intro 6486
= 963 0
+ 8 20
+ 20 128
= 6490 28
refl 6489
law 6492
subst 6491 20 0 1345 6493
+ 0 128
= 963 6495
refl 922
law 6497
subst 6496 128 8 1345 6498
subst 6488 6489 11 6494 6499
intro 6500
intro 6501
gen 6502
gen 6503
gen 6504
gen 6505
mp 929 6487 6506
intro 6507
imp 220 95
spec 571 0 1345
spec 570 8 6510
mp 6509 6511 1345
mp 202 1345 6512
intro 6513
dne 6514
intro 6515
gen 6516
gen 6517
mp 921 6508 6518
intro 6519
= 1369 75
imp 6521 95
all 6522
imp 6523 95
imp 412 6524
spec 715 0 1345
spec 714 8 6526
spec 6525 128 6527
mp 880 1345 1345
intro 6529
intro 6530
mp 892 1345 6531
intro 6532
dne 6533
mp 880 6528 6534
mp 900 1345 6535
spec 6525 20 6527
mp 890 1345 1345
intro 6538
intro 6539
mp 892 1345 6540
intro 6541
dne 6542
mp 884 1345 1345
intro 6544
intro 6545
mp 889 6543 6546
intro 6547
dne 6548
mp 884 6537 6549
mp 905 1345 6550
= 65 4359
imp 6552 95
all 6553
imp 6554 95
= 65 2286
imp 6556 95
all 6557
imp 6558 95
imp 1270 6559
imp 6555 6560
imp 1251 6561
= 65 6126
imp 6563 95
all 6564
imp 6565 95
= 65 4346
imp 6567 95
all 6568
imp 6569 95
imp 6570 749
imp 6566 6571
imp 1633 6572
all 6573
= 322 1031
imp 6575 95
all 6576
imp 6577 95
imp 1624 378
imp 1676 6579
all 6580
imp 6581 95
imp 6578 6582
imp 6583 95
imp 6584 95
imp 3969 6585
imp 6586 95
= 65 4835
imp 6588 95
all 6589
imp 6590 95
imp 6566 759
imp 6591 6592
imp 6587 6593
all 6594
all 6595
imp 1732 736
all 6597
imp 6598 95
imp 730 6599
imp 6600 95
imp 6601 95
imp 1805 6602
imp 6603 95
= 65 4823
imp 6605 95
all 6606
imp 6607 95
imp 6608 760
imp 6604 6609
all 6610
all 6611
all 6612
spec 766 143 1345
spec 6613 128 6614
spec 6596 20 6615
spec 6574 8 6616
spec 6562 0 6617
mp 744 6618 1345
mp 749 6619 1345
mp 754 6620 1345
intro 6621
intro 6622
gen 6623
mp 906 6551 6624
intro 6625
mp 909 6536 6626
intro 6627
intro 6628
gen 6629
gen 6630
gen 6631
gen 6632
mp 917 6520 6633
intro 6634
= 475 922
imp 6636 95
all 6637
imp 6638 95
= 475 20
imp 6640 95
all 6641
= 442 963
imp 6643 95
all 6644
imp 6645 95
= 5388 922
spec 6644 11 1345
* 439 21
= 6649 0
+ 1058 440
= 6651 0
= 441 144
refl 485
law 6654
subst 6653 475 20 1345 6655
+ 0 440
= 6651 6657
refl 5389
law 6659
subst 6658 473 128 1345 6660
subst 6652 485 922 6656 6661
* 439 28
+ 1058 442
= 6663 6664
* 731 11
+ 1760 965
= 6666 6667
all 6668
spec 80 143 1345
spec 6669 8 6670
spec 6665 0 6671
subst 6650 5389 922 6662 6672
mp 6647 6648 6673
intro 6674
mp 6646 1345 6675
intro 6676
gen 6677
mp 6642 1345 6678
intro 6679
dne 6680
mp 6639 1345 6681
intro 6682
gen 6683
mp 403 1345 6684
intro 6685
dne 6686
intro 6687
intro 6688
gen 6689
gen 6690
gen 6691
mp 876 6635 6692
intro 6693
+ 2972 0
= 6695 75
imp 6696 95
all 6697
imp 6698 95
= 266 2972
imp 6700 95
all 6701
imp 6702 95
= 6695 8
imp 6704 95
all 6705
imp 6706 95
imp 6707 270
imp 6703 6708
spec 3858 2972 3859
spec 6709 65 6710
= 57 2972
imp 2811 270
spec 126 57 1345
spec 6713 2972 6714
= 0 2972
spec 62 57 1345
refl 2972
law 6718
subst 6716 2972 57 6717 6719
mp 6712 6715 6720
mp 6703 6711 6721
= 6695 164
imp 6723 95
all 6724
imp 6725 95
imp 270 6726
imp 321 6727
+ 2660 0
= 6729 473
imp 6730 95
all 6731
imp 6732 95
imp 124 6733
imp 659 6734
all 6735
= 6729 164
imp 6737 95
all 6738
imp 6739 95
imp 124 6740
imp 321 6741
all 6742
all 6743
spec 173 57 1345
spec 6744 8 6745
spec 6736 57 6746
spec 6728 0 6747
mp 346 6748 1345
mp 270 6749 1345
mp 6699 6722 6750
intro 6751
intro 6752
gen 6753
gen 6754
mp 871 6694 6755
intro 6756
spec 860 0 1345
spec 859 57 6758
mp 782 6759 1345
spec 103 0 1345
mp 103 6760 6761
intro 6762
gen 6763
mp 863 6757 6764
intro 6765
spec 2568 0 2569
imp 208 137
imp 412 6768
spec 850 8 1345
spec 6769 0 6770
mp 435 6771 1345
mp 208 6772 1345
mp 124 6767 6773
spec 850 0 1345
spec 849 8 6775
mp 255 6776 1345
mp 1000 6777 1345
mp 220 6774 6778
mp 120 1345 6779
intro 6780
= 0 8
subst 120 1 8 2540 1345
intro 6783
= 54 20
imp 6785 95
all 6786
imp 6787 95
spec 856 8 1345
subst 374 0 1 1345 1345
mp 6788 6789 6790
mp 340 6784 6791
refl 0
law 6793
subst 6782 0 8 6792 6794
mp 120 1345 6795
intro 6796
mp 208 6781 6797
intro 6798
dne 6799
mp 120 1345 6800
intro 6801
subst 6782 0 1 1345 6794
subst 616 1 0 6803 1345
intro 6804
spec 856 0 1345
subst 255 8 1 1345 1345
mp 855 6806 6807
mp 207 6805 6808
mp 120 1345 6809
intro 6810
mp 1000 6802 6811
intro 6812
dne 6813
intro 6814
intro 6815
gen 6816
gen 6817
mp 861 6766 6818
intro 6819
= 0 1184
refl 54
law 6822
subst 6821 54 8 1345 6823
subst 616 54 1 3051 6824
mp 340 1345 6825
intro 6826
gen 6827
mp 854 1345 6828
intro 6829
dne 6830
intro 6831
gen 6832
mp 857 6820 6833
intro 6834
= 6103 20
imp 6836 95
all 6837
imp 6838 95
= 129 164
imp 6840 95
all 6841
imp 6842 95
= 144 162
imp 6844 95
all 6845
imp 6846 95
= 163 8
imp 6848 95
all 6849
imp 6850 95
= 144 8
imp 6852 95
all 6853
imp 6854 95
imp 6851 6855
imp 6847 6856
= 6138 20
imp 6858 95
all 6859
imp 6860 95
= 6138 8
imp 6862 95
all 6863
imp 6864 95
imp 124 6865
imp 6861 6866
all 6867
spec 141 20 1345
spec 6868 76 6869
spec 6857 8 6870
= 144 473
imp 6872 95
all 6873
imp 6874 95
imp 270 6875
spec 846 20 1345
spec 6876 0 6877
mp 270 6878 5913
mp 6843 6871 6879
= 164 0
imp 6881 6851
spec 126 76 1345
spec 6882 8 6883
mp 432 6884 1345
mp 6839 6880 6885
intro 6886
* 20 1
mul0 20
law 6889
= 164 322
refl 76
law 6892
subst 6891 0 1 1345 6893
subst 6881 6888 1 6890 6894
= 0 164
subst 6896 76 8 1345 6893
subst 616 76 1 6895 6897
mp 340 1345 6898
intro 6899
mp 208 6887 6900
mp 133 1345 6901
intro 6902
gen 6903
mp 434 1345 6904
intro 6905
dne 6906
intro 6907
intro 6908
gen 6909
gen 6910
mp 851 6835 6911
intro 6912
+ 1183 0
= 6914 75
imp 6915 95
all 6916
imp 6917 95
= 28 1183
imp 6919 95
all 6920
imp 6921 95
= 129 2600
imp 6923 95
all 6924
imp 6925 95
+ 2600 0
= 6927 8
imp 6928 95
all 6929
imp 6930 95
imp 6931 137
imp 6926 6932
= 144 20
imp 6934 95
all 6935
imp 6936 95
imp 124 6855
imp 6937 6938
all 6939
spec 141 8 1345
spec 6940 2634 6941
spec 6933 65 6942
= 8 2634
imp 616 137
spec 126 8 1345
spec 6945 2634 6946
= 0 1183
spec 59 8 1345
refl 2634
law 6950
subst 6948 2634 8 6949 6951
mp 6944 6947 6952
mp 6922 6943 6953
= 28 20
imp 6955 95
all 6956
imp 6957 95
= 129 128
imp 6959 95
all 6960
imp 6961 95
= 6927 164
imp 6963 95
all 6964
imp 6965 95
imp 270 6966
imp 6962 6967
= 144 143
imp 6969 95
all 6970
imp 6971 95
= 163 473
imp 6973 95
all 6974
imp 6975 95
imp 124 6976
imp 6972 6977
all 6978
= 6138 128
imp 6980 95
all 6981
imp 6982 95
+ 1058 0
= 6984 164
imp 6985 95
all 6986
imp 6987 95
imp 124 6988
imp 6983 6989
all 6990
all 6991
spec 173 8 1345
spec 6992 8 6993
spec 6979 57 6994
spec 6968 0 6995
spec 113 8 1345
mp 6958 6996 6997
mp 270 6998 1345
mp 6918 6954 6999
intro 7000
gen 7001
gen 7002
mp 847 6913 7003
intro 7004
mp 374 6032 1345
mp 255 7006 1345
intro 7007
intro 7008
gen 7009
intro 7010
gen 7011
gen 7012
mp 840 7005 7013
intro 7014
= 442 8
imp 7016 95
all 7017
imp 7018 95
imp 7019 435
imp 1455 7020
spec 706 0 1345
spec 705 128 7022
spec 7021 20 7023
mp 378 7024 1345
mp 500 7025 1345
mp 374 6032 7026
mp 255 7027 1345
intro 7028
intro 7029
gen 7030
intro 7031
intro 7032
gen 7033
gen 7034
gen 7035
mp 837 7015 7036
intro 7037
imp 759 255
imp 255 759
imp 7040 95
imp 7039 7041
imp 6559 374
imp 374 6559
imp 7044 95
imp 7043 7045
imp 7046 95
imp 3917 7047
= 65 162
imp 7049 95
all 7050
imp 7051 95
imp 7052 378
imp 378 7052
imp 7054 95
imp 7053 7055
imp 7056 95
imp 805 7057
all 7058
spec 817 8 1345
spec 7059 20 7060
spec 7048 0 7061
mp 821 7062 1345
mp 7039 1345 1345
intro 7064
intro 7065
mp 7042 7063 7066
intro 7067
dne 7068
subst 435 75 894 1386 1345
mp 759 7069 7070
intro 7071
mp 822 1345 7072
= 0 542
refl 75
law 7075
subst 7074 75 894 1386 7076
spec 4297 20 4298
mp 255 7078 1345
subst 435 894 75 7077 7079
intro 7080
mp 823 7073 7081
intro 7082
intro 7083
gen 7084
gen 7085
gen 7086
mp 830 7038 7087
intro 7088
spec 59 20 1345
= 65 164
imp 7091 95
all 7092
imp 7093 95
imp 374 782
imp 255 7095
all 7096
imp 7097 95
imp 778 7098
imp 7099 95
imp 7100 95
imp 103 7101
imp 7102 95
= 61 128
imp 7104 95
all 7105
imp 7106 95
imp 378 782
imp 374 7108
all 7109
imp 7110 95
imp 7107 7111
imp 7112 95
imp 7113 95
imp 778 7114
imp 7115 95
= 65 2821
imp 7117 95
all 7118
imp 7119 95
imp 982 7120
imp 7052 7121
imp 7116 7122
= 61 143
imp 7124 95
all 7125
imp 7126 95
imp 513 782
imp 378 7128
all 7129
imp 7130 95
imp 7127 7131
imp 7132 95
imp 7133 95
imp 7107 7134
imp 7135 95
= 65 1183
imp 7137 95
all 7138
imp 7139 95
imp 754 7140
imp 759 7141
imp 7136 7142
all 7143
imp 735 378
imp 513 7145
all 7146
imp 7147 95
imp 726 7148
imp 7149 95
imp 7150 95
imp 730 7151
imp 7152 95
imp 749 759
imp 754 7154
imp 7153 7155
all 7156
all 7157
spec 766 0 1345
spec 765 8 7159
spec 7158 57 7160
spec 7144 20 7161
spec 7123 0 7162
spec 793 0 1345
spec 792 8 7164
mp 805 7165 1345
mp 7103 7163 7166
= 3060 76
spec 7092 20 1345
spec 1384 0 1385
subst 6896 76 3060 7170 6893
mp 7168 7169 7171
intro 7172
mp 7094 7167 7173
mp 809 7174 1345
subst 435 1183 20 7090 7175
intro 7176
mp 810 1345 7177
spec 5405 8 5406
mp 374 7179 1345
intro 7180
mp 811 7178 7181
intro 7182
intro 7183
gen 7184
gen 7185
gen 7186
mp 818 7089 7187
intro 7188
= 475 542
imp 7190 95
all 7191
imp 7192 95
* 128 70
= 7194 75
spec 7191 70 1345
* 143 894
= 7197 0
* 322 8
* 473 20
= 7200 3060
refl 7199
law 7202
subst 7201 322 20 1345 7203
= 0 7200
spec 1437 0 1438
spec 1394 8 7206
subst 7205 7199 7194 7207 7203
subst 7198 7199 75 7204 7208
mp 7195 7196 7209
intro 7210
mp 7193 1345 7211
intro 7212
gen 7213
mp 403 1345 7214
intro 7215
dne 7216
intro 7217
gen 7218
gen 7219
gen 7220
mp 802 7189 7221
intro 7222
spec 103 8 1345
mp 778 1345 7224
mp 103 1345 6761
spec 769 0 1345
spec 768 57 7227
mp 771 7228 7007
intro 7229
intro 7230
gen 7231
mp 785 7226 7232
intro 7233
mp 788 7225 7234
intro 7235
intro 7236
gen 7237
gen 7238
mp 794 7223 7239
intro 7240
spec 98 8 1345
subst 412 8 0 1345 7242
intro 7243
gen 7244
gen 7245
mp 770 7241 7246
intro 7247
* 143 1031
= 65 7249
imp 7250 95
all 7251
imp 7252 95
imp 7253 1276
all 7254
imp 7255 95
imp 1270 7256
imp 7257 95
imp 7258 95
imp 6555 7259
imp 7260 95
imp 7261 95
all 7262
* 439 1050
= 65 7264
imp 7265 95
all 7266
imp 7267 95
imp 7268 379
all 7269
imp 7270 95
imp 255 7271
imp 7272 95
imp 7273 95
imp 7253 7274
imp 7275 95
imp 7276 95
all 7277
imp 7278 95
spec 701 896 1345
spec 7279 901 7280
= 76 2286
imp 7282 95
all 7283
imp 7284 95
= 322 1266
imp 7286 95
all 7287
imp 7288 95
= 322 4359
imp 7290 95
all 7291
imp 7292 95
mp 7258 1345 1345
intro 7294
intro 7295
mp 7260 1345 7296
intro 7297
dne 7298
mp 7255 1345 1345
intro 7300
intro 7301
mp 7257 7299 7302
intro 7303
dne 7304
spec 7254 20 7305
= 745 745
spec 7291 439 1345
refl 745
law 7309
mp 7307 7308 7310
intro 7311
mp 7293 7306 7312
= 750 750
spec 7287 143 1345
refl 750
law 7316
mp 7314 7315 7317
intro 7318
mp 7289 7313 7319
= 322 6292
imp 7321 95
all 7322
imp 7323 95
= 76 6292
imp 7325 95
all 7326
imp 7327 95
= 475 8
imp 7329 95
all 7330
imp 7331 95
imp 412 7332
imp 500 7333
= 442 20
imp 7335 95
all 7336
imp 7337 95
imp 435 7019
imp 7338 7339
all 7340
spec 706 20 1345
spec 7341 8 7342
spec 7334 2286 7343
= 322 1271
imp 7345 95
all 7346
imp 7347 95
= 322 7249
imp 7349 95
all 7350
imp 7351 95
imp 7268 2380
all 7353
imp 7354 95
imp 2374 7355
= 76 7249
imp 7357 95
all 7358
imp 7359 95
imp 7356 95
imp 7361 95
imp 7360 7362
mp 7361 1345 1345
intro 7364
intro 7365
mp 7363 1345 7366
intro 7367
dne 7368
mp 7354 1345 1345
intro 7370
intro 7371
mp 7356 7369 7372
intro 7373
dne 7374
spec 7353 20 7375
mp 7352 7376 1345
mp 7348 7377 1345
mp 404 7344 7378
= 65 4633
imp 7380 95
all 7381
imp 7382 95
spec 6002 143 6006
mp 1630 1345 1345
intro 7385
intro 7386
mp 1632 1345 7387
intro 7388
dne 7389
mp 1627 1345 1345
intro 7391
intro 7392
mp 1629 7390 7393
intro 7394
dne 7395
spec 1626 0 7396
= 1285 7249
imp 7398 95
all 7399
imp 7400 95
spec 5949 731 5960
mp 5849 7402 1345
= 0 473
refl 322
law 7405
subst 7404 322 8 1345 7406
mp 7360 1345 1345
intro 7408
intro 7409
mp 7363 1345 7410
intro 7411
dne 7412
subst 7268 8 322 7407 7413
mp 7401 7403 7414
mp 1224 7397 7415
= 1285 1271
imp 7417 95
all 7418
imp 7419 95
spec 5949 439 5960
mp 5849 7421 1345
mp 2374 1345 1345
intro 7423
intro 7424
mp 7356 7369 7425
intro 7426
dne 7427
subst 2379 8 322 7407 7428
mp 7420 7422 7429
mp 735 7416 7430
mp 513 7384 7431
subst 7383 322 8 1345 7432
mp 7328 7379 7433
mp 7324 1345 7434
intro 7435
gen 7436
mp 411 7320 7437
intro 7438
dne 7439
mp 7285 1345 7440
intro 7441
gen 7442
mp 7263 7281 7443
intro 7444
dne 7445
mp 759 1345 7446
intro 7447
= 0 755
= 1383 1
subst 7450 1 8 2540 6452
subst 7449 894 1 7451 6434
subst 435 1 894 7452 5762
mp 759 1345 7453
intro 7454
mp 1000 7448 7455
intro 7456
dne 7457
intro 7458
intro 7459
intro 7460
gen 7461
gen 7462
gen 7463
gen 7464
gen 7465
mp 767 7248 7466
intro 7467
spec 402 0 1345
= 143 209
imp 7470 95
all 7471
spec 214 128 1345
mp 5849 7473 1345
= 164 20
* 164 209
= 7476 236
* 162 209
* 128 209
= 7478 7479
= 162 128
imp 7480 7481
* 948 209
= 7483 237
imp 7484 949
all 7485
spec 245 164 1345
spec 7486 20 7487
spec 7482 0 7488
= 1431 322
* 162 439
= 7491 0
* 600 8
* 946 20
= 7494 0
subst 7495 162 750 2314 1345
* 8 2286
= 0 7494
* 2286 8
* 6292 20
= 7500 0
* 128 896
* 143 745
= 7503 0
* 901 143
spec 1421 143 1422
* 164 143
= 7491 2298
refl 7507
law 7509
subst 7508 164 901 1404 7510
= 0 7491
spec 1433 143 1439
subst 7512 7507 7502 7513 7510
subst 7504 7507 7505 7511 7514
subst 7504 7505 7497 7506 7515
* 128 473
* 143 1058
= 7518 475
spec 2312 8 2313
refl 7517
law 7521
subst 7519 473 896 7520 7522
= 6308 6335
spec 1437 143 1438
spec 7524 8 7525
subst 7501 7517 7502 7523 7526
subst 7501 7502 7497 7516 7527
= 7494 3060
refl 7493
law 7530
subst 7529 600 2286 2322 7531
subst 7495 7499 7497 7528 7532
subst 7498 7493 7497 7533 7531
subst 7492 7505 7497 7506 7511
subst 7492 7497 7493 7534 7535
subst 7492 7493 750 7496 7536
subst 7490 143 209 1345 7537
mp 7477 7489 7538
mp 7475 1345 7539
intro 7540
gen 7541
mp 7472 7474 7542
intro 7543
dne 7544
mp 432 7469 7545
intro 7546
mp 404 1345 7547
intro 7548
gen 7549
mp 711 1345 7550
intro 7551
dne 7552
intro 7553
intro 7554
gen 7555
gen 7556
gen 7557
mp 722 7468 7558
intro 7559
= 2304 162
imp 7561 95
all 7562
imp 7563 95
spec 7562 0 1345
= 7493 0
* 143 164
= 7567 475
refl 1391
law 7569
subst 7568 76 8 1345 7570
* 0 755
= 0 7567
= 7567 0
* 128 3060
* 143 901
= 7576 0
* 0 542
* 8 600
= 7579 65
refl 7578
law 7581
subst 7580 542 755 1414 7582
* 1383 20
* 896 0
* 8 475
= 7585 7586
spec 91 128 6319
spec 7587 20 7588
* 322 20
* 473 128
= 7591 1383
spec 1402 0 1403
refl 7590
law 7594
subst 7592 322 1383 7593 7595
= 0 7591
spec 1394 20 7206
subst 7597 7590 7575 7598 7595
subst 7577 7590 7584 7596 7599
subst 7577 7584 7578 7589 7600
subst 7577 7578 7572 7583 7601
subst 7568 76 3060 7170 7570
subst 7574 7575 7572 7602 7603
subst 7573 1391 7572 7604 7570
= 7499 0
* 20 1383
= 7502 0
* 3060 128
* 901 0
* 8 322
= 7610 7611
spec 91 20 6319
spec 7612 128 7613
* 76 128
= 7507 1381
refl 7615
law 7617
subst 7616 76 3060 7170 7618
= 0 7507
spec 1395 0 1396
spec 1374 128 7621
subst 7620 7615 7607 7622 7618
subst 7608 7615 7609 7619 7623
subst 7608 7609 7572 7614 7624
= 7517 322
refl 1370
law 7627
subst 7626 322 1383 7593 7628
spec 2294 0 2295
subst 7606 1370 7607 7629 7630
subst 7606 7607 7572 7625 7631
= 7493 70
refl 708
law 7634
subst 7633 542 755 1414 7635
subst 7566 1369 7572 7632 7636
subst 7566 7572 1391 7605 7637
subst 7566 1391 164 7571 7638
mp 709 7565 7639
intro 7640
mp 7564 1345 7641
intro 7642
gen 7643
mp 434 1345 7644
intro 7645
dne 7646
intro 7647
gen 7648
gen 7649
gen 7650
mp 716 7560 7651
intro 7652
imp 6642 95
= 442 128
imp 7655 95
all 7656
imp 7657 95
= 1393 20
spec 7656 65 1345
* 439 75
= 7661 0
* 1058 8
= 7663 0
= 7663 70
refl 1285
law 7666
subst 7665 473 128 1345 7667
subst 7664 322 20 1345 7668
= 0 7663
* 439 76
= 5943 7671
spec 2344 8 2345
spec 7672 0 7673
subst 7670 1285 1393 7674 7667
subst 7662 1285 20 7669 7675
mp 7659 7660 7676
intro 7677
mp 7658 1345 7678
intro 7679
gen 7680
mp 403 1345 7681
intro 7682
dne 7683
mp 7654 1345 7684
intro 7685
gen 7686
mp 403 1345 7687
intro 7688
dne 7689
intro 7690
intro 7691
gen 7692
gen 7693
gen 7694
mp 707 7653 7695
intro 7696
imp 513 379
all 7698
imp 7699 95
imp 255 7700
imp 7701 95
imp 7702 95
imp 378 7703
imp 7704 95
imp 7705 95
all 7706
imp 7707 95
imp 6962 7708
= 28 143
imp 7710 95
all 7711
imp 7712 95
imp 7713 696
all 7714
spec 699 8 1345
spec 7715 8 7716
spec 7709 0 7717
mp 6958 7718 6997
gen 7719
gen 7720
mp 702 7697 7721
intro 7722
= 28 278
imp 7724 95
all 7725
imp 7726 95
imp 7727 696
all 7728
all 7729
imp 699 7730
all 7731
imp 2562 696
all 7733
all 7734
ind 699
imp 374 256
all 7737
imp 7738 95
imp 98 7739
imp 7740 95
imp 7741 95
imp 255 7742
imp 7743 95
spec 694 0 1345
= 76 20
imp 7746 95
all 7747
imp 7748 95
imp 374 374
imp 255 7750
all 7751
imp 7752 95
imp 7749 7753
imp 7754 95
imp 7755 95
imp 435 7756
imp 7757 95
spec 250 8 1345
mp 2562 7759 1345
subst 341 8 1 7760 2539
spec 264 0 1345
subst 7758 1 8 7761 7762
mp 7744 7745 7763
intro 7764
intro 7765
gen 7766
gen 7767
mp 7735 7736 7768
imp 315 6782
= 323 20
imp 7771 95
all 7772
imp 7773 95
imp 7774 95
imp 300 7775
imp 7776 95
imp 321 7777
imp 7778 95
imp 7770 7779
imp 7780 95
imp 7781 95
all 7782
spec 366 0 1345
spec 365 8 7784
imp 683 95
all 7786
imp 7787 95
imp 530 95
all 7789
= 11 143
imp 7791 95
all 7792
imp 7793 95
= 28 439
imp 7795 95
all 7796
imp 7797 95
imp 7798 696
= 28 731
imp 7800 95
all 7801
imp 7802 95
imp 7803 696
all 7804
spec 7805 0 1345
spec 7799 20 7806
= 10 573
imp 7808 95
all 7809
imp 7810 95
spec 369 0 1345
spec 368 128 7812
= 129 573
imp 7814 95
all 7815
imp 7816 95
imp 6855 202
imp 663 7818
= 595 20
imp 7820 95
all 7821
imp 7822 95
imp 124 3836
imp 7823 7824
all 7825
spec 141 209 1345
spec 7826 20 7827
spec 7819 278 7828
mp 7778 1345 1345
intro 7830
intro 7831
mp 7780 1345 7832
intro 7833
dne 7834
= 1 20
imp 7836 95
= 5 128
imp 7838 95
all 7839
imp 7840 95
spec 5897 20 5898
spec 118 20 1345
mp 7841 7842 7843
subst 207 1 20 1345 3170
mp 315 1345 7845
intro 7846
mp 7837 7844 7847
mp 321 7835 7848
mp 300 1345 1345
intro 7850
intro 7851
mp 7776 7849 7852
intro 7853
dne 7854
mp 300 7829 7855
mp 7817 7856 1345
mp 7811 7813 7857
mp 7794 7807 7858
imp 735 514
all 7860
imp 7861 95
imp 378 7862
imp 7863 95
imp 7864 95
imp 513 7865
imp 7866 95
imp 7867 95
all 7868
imp 7869 95
spec 7868 0 1345
= 20 128
imp 5941 7872
= 967 143
imp 7874 95
all 7875
imp 7876 95
imp 7877 95
imp 599 7878
imp 7879 95
imp 1612 7880
imp 7881 95
imp 7873 7882
imp 7883 95
imp 735 255
imp 378 7885
all 7886
imp 7887 95
imp 513 7888
imp 7889 95
imp 7890 95
imp 374 7891
imp 7892 95
imp 7893 7867
imp 7884 7894
= 8 143
imp 5598 7896
= 185 731
imp 7898 95
all 7899
imp 7900 95
+ 965 20
= 7902 439
imp 7903 95
all 7904
imp 7905 95
imp 7906 95
imp 7901 7907
imp 7908 95
imp 1702 7909
imp 7910 95
imp 7897 7911
imp 7912 95
imp 1224 255
imp 374 7914
all 7915
imp 7916 95
imp 735 7917
imp 7918 95
imp 7919 95
imp 255 7920
imp 7921 95
imp 1224 7885
all 7923
imp 7924 95
imp 513 7925
imp 7926 95
imp 7927 95
imp 735 7928
imp 7929 95
imp 7922 7930
imp 7913 7931
all 7932
imp 5596 654
= 185 1031
imp 7935 95
all 7936
imp 7937 95
+ 1738 20
= 7939 128
imp 7940 95
all 7941
imp 7942 95
imp 7943 95
imp 7938 7944
imp 7945 95
imp 1759 7946
imp 7947 95
imp 7934 7948
imp 7949 95
imp 1624 255
imp 374 7951
all 7952
imp 7953 95
imp 1224 7954
imp 7955 95
imp 7956 95
imp 255 7957
imp 7958 95
imp 1624 388
all 7960
imp 7961 95
imp 374 7962
imp 7963 95
imp 7964 95
imp 1224 7965
imp 7966 95
imp 7959 7967
imp 7950 7968
all 7969
all 7970
spec 688 128 1345
spec 7971 20 7972
spec 7933 8 7973
spec 7895 0 7974
mp 675 7975 1345
mp 530 7976 1345
mp 683 7871 7977
intro 7978
mp 7870 1345 7979
intro 7980
gen 7981
mp 7790 7859 7982
intro 7983
dne 7984
mp 7788 1345 7985
intro 7986
gen 7987
mp 7783 7785 7988
intro 7989
dne 7990
mp 696 1345 7991
intro 7992
subst 7758 1 8 2540 7762
mp 7744 7745 7994
intro 7995
mp 696 1345 7996
intro 7997
mp 1000 7993 7998
intro 7999
dne 8000
intro 8001
gen 8002
gen 8003
intro 8004
gen 8005
mp 7732 7769 8006
mp 700 7723 8007
intro 8008
imp 513 7885
all 8010
imp 8011 95
imp 513 8012
imp 8013 95
imp 8014 95
imp 378 8015
imp 8016 95
imp 8017 7867
imp 735 379
all 8019
imp 8020 95
imp 255 8021
imp 8022 95
imp 8023 95
imp 513 8024
imp 8025 95
imp 374 7885
all 8027
imp 8028 95
imp 513 8029
imp 8030 95
imp 8031 95
imp 255 8032
imp 8033 95
imp 8026 8034
all 8035
spec 399 20 1345
spec 8036 128 8037
spec 8018 0 8038
+ 143 442
= 451 8040
imp 8041 95
all 8042
imp 8043 95
imp 8044 95
all 8045
imp 8046 95
+ 143 1760
+ 439 965
= 8048 8049
imp 8050 95
all 8051
imp 8052 95
imp 8053 95
all 8054
imp 8055 95
imp 7893 8017
imp 8056 8057
+ 439 1057
+ 128 1738
= 8059 8060
imp 8061 95
all 8062
imp 8063 95
imp 8064 95
all 8065
imp 8066 95
imp 513 7914
all 8068
imp 8069 95
imp 735 8070
imp 8071 95
imp 8072 95
imp 378 8073
imp 8074 95
imp 8075 7922
imp 8067 8076
all 8077
+ 143 1053
+ 128 4837
= 8079 8080
imp 8081 95
all 8082
imp 8083 95
imp 8084 95
all 8085
imp 8086 95
imp 378 7951
all 8088
imp 8089 95
imp 1224 8090
imp 8091 95
imp 8092 95
imp 374 8093
imp 8094 95
imp 8095 7959
imp 8087 8096
all 8097
all 8098
spec 535 128 1345
spec 8099 8 8100
spec 8078 20 8101
spec 8058 0 8102
imp 5941 316
+ 442 8
= 8105 143
imp 8106 95
all 8107
imp 8108 95
imp 8109 95
imp 609 8110
imp 8111 95
imp 1612 8112
imp 8113 95
imp 8104 8114
imp 8115 95
+ 20 1760
= 8117 8049
imp 8118 95
all 8119
imp 8120 95
imp 8121 95
all 8122
imp 8123 95
imp 8116 8124
imp 340 5965
= 351 439
imp 8127 95
all 8128
imp 8129 95
imp 8130 95
imp 350 8131
imp 8132 95
imp 346 8133
imp 8134 95
imp 8126 8135
imp 8136 95
+ 731 322
= 423 8138
imp 8139 95
all 8140
imp 8141 95
imp 8142 95
all 8143
imp 8144 95
imp 8137 8145
all 8146
spec 651 20 1345
spec 8147 128 8148
spec 8125 8 8149
mp 675 8150 1345
mp 8047 8103 8151
mp 530 8152 1345
mp 522 8039 8153
intro 8154
intro 8155
gen 8156
gen 8157
gen 8158
gen 8159
mp 689 8009 8160
intro 8161
imp 315 207
= 6103 143
imp 8164 95
imp 541 8165
imp 8166 95
imp 8167 95
all 8168
imp 8169 95
imp 321 8170
imp 8171 95
imp 8163 8172
imp 8173 95
imp 8174 95
all 8175
= 301 439
imp 8177 95
imp 300 8178
imp 8179 95
imp 8180 95
all 8181
imp 8182 95
imp 346 8183
imp 8184 95
imp 560 8185
imp 8186 95
imp 8187 95
all 8188
imp 8189 95
spec 568 20 1345
spec 8190 8 8191
+ 439 475
= 474 8193
imp 8194 95
all 8195
imp 8196 95
imp 8197 95
all 8198
imp 8199 95
spec 8198 0 1345
+ 8 76
+ 128 6888
= 8202 8203
spec 643 1 1345
= 423 0
+ 164 20
= 8207 0
* 128 1
+ 143 8209
= 0 8210
= 8210 0
+ 128 1
add0 128
law 8214
= 8210 144
refl 8203
law 8217
subst 8216 6888 1 6890 8218
subst 8212 8213 128 8215 8219
subst 8211 8203 128 8220 8218
= 8 128
imp 315 8222
= 185 128
imp 8224 95
all 8225
imp 8226 95
+ 322 20
= 8228 143
imp 8229 95
all 8230
imp 8231 95
imp 8232 95
imp 8227 8233
imp 8234 95
imp 321 8235
imp 8236 95
imp 8223 8237
imp 8238 95
imp 653 340
= 163 439
imp 8241 95
imp 609 8242
imp 8243 95
imp 8244 95
all 8245
imp 8246 95
imp 659 8247
imp 8248 95
imp 8240 8249
imp 8250 95
imp 653 5965
+ 475 8
= 8253 439
imp 8254 95
all 8255
imp 8256 95
imp 8257 95
imp 541 8258
imp 8259 95
imp 659 8260
imp 8261 95
imp 8252 8262
imp 8263 95
imp 8264 8164
imp 8251 8265
imp 5941 340
= 10 731
imp 8268 95
all 8269
imp 8270 95
= 6984 731
imp 8272 95
imp 8271 8273
imp 8274 95
imp 8275 95
all 8276
imp 8277 95
imp 1612 8278
imp 8279 95
imp 8267 8280
imp 8281 95
= 0 439
imp 5941 8283
= 8105 731
imp 8285 95
all 8286
imp 8287 95
imp 8288 95
imp 609 8289
imp 8290 95
imp 1612 8291
imp 8292 95
imp 8284 8293
imp 8294 95
imp 8295 611
imp 8282 8296
all 8297
= 543 1031
imp 8299 95
imp 541 8300
imp 8301 95
imp 8302 95
all 8303
imp 8304 95
imp 321 8305
imp 8306 95
imp 537 8307
imp 8308 95
imp 315 5758
= 323 1031
imp 8311 95
all 8312
imp 8313 95
imp 8314 95
imp 300 8315
imp 8316 95
imp 321 8317
imp 8318 95
imp 8310 8319
imp 8320 95
= 301 731
imp 8321 8322
imp 8309 8323
all 8324
all 8325
spec 639 128 1345
spec 8326 20 8327
spec 8298 0 8328
spec 8266 8 8329
mp 8174 8330 1345
mp 8239 8331 1345
subst 8208 128 8203 8221 8332
+ 3060 8
= 0 8207
= 8207 45
refl 351
law 8337
subst 8336 76 3060 7170 8338
subst 8335 351 8334 8339 8338
+ 8 3060
= 28 45
spec 18 8 1345
spec 8342 3060 8343
= 423 28
refl 8202
law 8346
subst 8345 76 3060 7170 8347
subst 8206 8341 8334 8344 8348
subst 8206 8334 351 8340 8349
subst 8206 351 8203 8333 8350
mp 8204 8205 8351
intro 8352
mp 645 8201 8353
intro 8354
mp 8200 1345 8355
intro 8356
gen 8357
mp 8176 8192 8358
intro 8359
dne 8360
intro 8361
gen 8362
gen 8363
gen 8364
mp 652 8162 8365
intro 8366
imp 653 315
+ 600 0
= 8369 439
imp 8370 95
imp 609 8371
imp 8372 95
imp 8373 95
all 8374
imp 8375 95
imp 659 8376
imp 8377 95
imp 8368 8378
imp 8379 95
imp 8264 547
imp 8380 8381
imp 659 8382
imp 8295 614
imp 8282 8384
imp 1612 8385
all 8386
imp 8322 95
imp 300 8388
imp 8389 95
imp 8321 8390
imp 8309 8391
imp 321 8392
all 8393
all 8394
spec 633 128 1345
spec 8395 20 8396
spec 8387 8 8397
spec 8383 0 8398
mp 321 8399 7848
mp 554 8400 1345
mp 334 8401 1345
mp 302 1345 1345
intro 8403
intro 8404
mp 304 8402 8405
intro 8406
dne 8407
mp 302 1345 8408
intro 8409
+ 542 8
= 8411 0
mp 317 1345 1345
intro 8413
intro 8414
mp 333 1345 8415
intro 8416
dne 8417
mp 315 8418 1345
= 8411 16
= 542 0
= 542 3060
subst 8422 20 1 1345 7076
subst 8421 1184 1 3184 8423
refl 301
law 8425
subst 8420 75 1 8424 8426
subst 8412 5 0 6450 8427
subst 8412 0 128 8419 8428
mp 302 1345 8429
intro 8430
mp 717 8410 8431
intro 8432
dne 8433
intro 8434
intro 8435
gen 8436
gen 8437
gen 8438
gen 8439
mp 640 8367 8440
intro 8441
mp 551 1345 1345
intro 8443
intro 8444
mp 553 1345 8445
intro 8446
dne 8447
mp 321 8448 1345
= 8411 143
imp 8450 95
imp 663 8451
imp 8452 95
= 664 439
imp 8454 95
all 8455
imp 8456 95
imp 8457 95
imp 663 8458
imp 8459 95
imp 599 8455
imp 8461 95
+ 946 0
= 8463 731
imp 8464 95
imp 8271 8465
imp 8466 95
imp 654 95
imp 3012 8468
= 185 439
imp 8470 95
all 8471
imp 8472 95
+ 600 8
= 8474 439
imp 8475 95
imp 8473 8476
imp 8477 95
= 595 731
imp 8479 95
all 8480
imp 8481 95
+ 946 20
= 8483 731
imp 8484 95
imp 8482 8485
imp 8486 95
+ 440 0
= 8488 731
imp 8489 95
imp 8271 8490
imp 8491 95
= 143 8
imp 8493 617
imp 8494 95
imp 8492 8495
imp 8487 8496
= 574 1031
imp 8498 95
all 8499
imp 8500 95
+ 1018 128
= 8502 1031
imp 8503 95
imp 8501 8504
imp 8505 95
= 10 1031
imp 8507 95
all 8508
imp 8509 95
+ 1760 0
= 8511 1031
imp 8512 95
imp 8510 8513
imp 8514 95
= 439 8
imp 3012 95
imp 8516 8517
imp 8518 95
imp 8515 8519
imp 8506 8520
all 8521
= 595 1050
imp 8523 95
all 8524
imp 8525 95
+ 1204 20
= 8527 1050
imp 8528 95
imp 8526 8529
imp 8530 95
= 10 1050
imp 8532 95
all 8533
imp 8534 95
+ 1057 0
= 8536 1050
imp 8537 95
imp 8535 8538
imp 8539 95
= 731 8
imp 8541 617
imp 8542 95
imp 8540 8543
imp 8531 8544
all 8545
all 8546
= 595 1067
imp 8548 95
all 8549
imp 8550 95
* 1050 128
+ 8552 20
= 8553 1067
imp 8554 95
imp 8551 8555
imp 8556 95
= 10 1067
imp 8558 95
all 8559
imp 8560 95
+ 1053 0
= 8562 1067
imp 8563 95
imp 8561 8564
imp 8565 95
imp 8566 619
imp 8557 8567
all 8568
all 8569
all 8570
= 601 1089
imp 8572 95
imp 599 8573
imp 8574 95
= 610 1089
imp 8576 95
imp 609 8577
imp 8578 95
imp 8579 619
imp 8575 8580
all 8581
all 8582
all 8583
all 8584
spec 626 439 1345
spec 8585 143 8586
spec 8571 128 8587
spec 8547 8 8588
spec 8522 0 8589
spec 8497 20 8590
mp 8478 8591 1345
mp 8462 8592 1345
mp 654 1345 1345
intro 8594
intro 8595
mp 8469 8593 8596
intro 8597
dne 8598
subst 8467 8 20 8599 1345
intro 8600
mp 599 1345 1345
mp 8454 8602 1345
intro 8603
mp 8462 8601 8604
mp 605 1345 8605
intro 8606
gen 8607
mp 8456 1345 8608
intro 8609
dne 8610
intro 8611
mp 8457 1345 1345
intro 8613
intro 8614
mp 8459 1345 8615
intro 8616
dne 8617
mp 8457 8612 8618
intro 8619
mp 663 1345 1345
intro 8621
intro 8622
mp 8459 1345 8623
intro 8624
dne 8625
mp 663 8620 8626
intro 8627
imp 653 7896
imp 659 8460
imp 8630 95
imp 8629 8631
mp 8630 1345 1345
intro 8633
intro 8634
mp 8632 1345 8635
intro 8636
dne 8637
mp 659 8638 1345
mp 8460 8628 8639
intro 8640
mp 544 1345 1345
intro 8642
intro 8643
mp 546 1345 8644
intro 8645
dne 8646
mp 544 8641 8647
intro 8648
mp 541 1345 1345
intro 8650
intro 8651
mp 546 1345 8652
intro 8653
dne 8654
mp 541 8649 8655
intro 8656
mp 547 8657 1345
mp 8453 1345 8658
intro 8659
gen 8660
mp 549 8449 8661
intro 8662
dne 8663
intro 8664
intro 8665
intro 8666
gen 8667
gen 8668
gen 8669
gen 8670
mp 634 8442 8671
intro 8672
= 439 209
imp 8674 95
all 8675
spec 271 143 1345
= 266 573
imp 8678 95
all 8679
imp 8680 95
= 574 8
imp 8682 95
all 8683
imp 8684 95
imp 8685 270
imp 8681 8686
spec 3858 184 3859
spec 8687 143 8688
imp 118 276
spec 191 1 1345
spec 8690 20 8691
mp 7841 8692 7843
mp 3853 8689 8693
intro 8602
intro 8695
mp 604 1345 8696
intro 8697
dne 8698
mp 599 8694 8699
mp 1612 8677 8700
= 143 20
imp 615 95
imp 8702 8703
imp 8704 95
= 574 9
imp 8706 95
all 8707
imp 8708 95
* 209 143
+ 8710 128
= 8711 731
imp 8712 95
imp 8709 8713
imp 8714 95
* 209 20
+ 8716 8
= 8717 731
imp 8718 95
imp 189 8719
imp 8720 95
= 129 439
imp 8722 95
all 8723
imp 8724 95
= 6214 8
imp 8726 95
all 8727
imp 8728 95
= 11 731
imp 8730 95
all 8731
imp 8732 95
= 439 0
imp 8733 8734
imp 8729 8735
spec 230 143 1345
spec 8736 20 8737
= 595 184
imp 8739 95
all 8740
imp 8741 95
* 9 128
+ 8743 20
= 8744 1031
+ 64 143
= 8746 1031
imp 8747 7794
imp 8745 8748
imp 8742 8749
= 574 278
imp 8751 95
all 8752
imp 8753 95
* 184 8
+ 8755 128
= 8756 1050
* 184 0
+ 8758 439
= 8759 1050
imp 8760 220
imp 8757 8761
imp 8754 8762
all 8763
+ 575 0
= 8765 573
imp 8766 95
all 8767
imp 8768 95
* 278 8
+ 8770 143
= 8771 1067
+ 283 20
= 8773 1067
imp 8774 220
imp 8772 8775
imp 8769 8776
all 8777
all 8778
= 581 1089
= 584 1089
imp 8781 220
imp 8780 8782
imp 579 8783
all 8784
all 8785
all 8786
= 581 1100
= 584 1100
imp 8789 220
imp 8788 8790
imp 579 8791
all 8792
all 8793
all 8794
all 8795
spec 593 731 1345
spec 8796 0 8797
spec 8787 8 8798
spec 8779 128 8799
spec 8764 20 8800
spec 8750 143 8801
mp 189 8802 1345
mp 8718 8803 1345
mp 8712 8804 1345
mp 6983 8738 8805
= 8765 184
imp 8807 95
all 8808
imp 8809 95
* 9 439
+ 8811 143
= 8812 1031
+ 64 20
= 8814 1031
imp 8815 8733
imp 8813 8816
imp 8810 8817
s 731
+ 8819 0
= 8820 278
imp 8821 95
all 8822
imp 8823 95
+ 8755 439
= 8825 1050
+ 8758 128
= 8827 1050
imp 8828 220
imp 8826 8829
imp 8824 8830
all 8831
s 1031
+ 8833 0
= 8834 573
imp 8835 95
all 8836
imp 8837 95
+ 8770 731
= 8839 1067
imp 8840 8775
imp 8838 8841
all 8842
all 8843
spec 8787 128 8798
spec 8844 8 8845
spec 8832 143 8846
spec 8818 20 8847
mp 8709 8848 1345
mp 8712 8849 1345
mp 8718 8850 1345
mp 8725 8806 8851
mp 8702 1345 8852
+ 8710 8
= 8711 8854
= 5083 45
imp 8856 8702
= 5019 16
imp 8858 8516
all 8859
spec 49 128 1345
spec 8860 8 8861
spec 8857 8710 8862
= 8812 0
= 1031 0
= 8744 8814
refl 143
law 8867
subst 8283 143 20 8852 8868
refl 8717
law 8870
subst 8866 20 143 8869 8871
= 0 8744
subst 8873 8717 731 1345 8871
subst 8865 8717 8854 8872 8874
subst 8864 731 8854 8875 1345
mp 8855 8863 8876
mp 615 8853 8877
intro 8878
intro 8879
mp 8718 1345 1345
intro 8881
intro 8882
mp 8720 1345 8883
intro 8884
dne 8885
mp 8718 8880 8886
intro 8887
mp 189 1345 1345
intro 8889
intro 8890
mp 8720 1345 8891
intro 8892
dne 8893
mp 189 8888 8894
intro 8895
+ 1383 20
= 8897 1031
imp 8898 95
imp 3836 8899
imp 8900 95
subst 8901 439 209 1345 1345
mp 8721 8896 8902
intro 8903
mp 8712 1345 1345
intro 8905
intro 8906
mp 8714 1345 8907
intro 8908
dne 8909
mp 8712 8904 8910
intro 8911
mp 8709 1345 1345
intro 8913
intro 8914
mp 8714 1345 8915
intro 8916
dne 8917
mp 8709 8912 8918
intro 8919
= 8765 8
imp 8921 95
all 8922
imp 8923 95
+ 2298 143
= 8925 1031
imp 8926 95
imp 8924 8927
imp 8928 95
subst 8929 439 209 1345 1345
mp 8715 8920 8930
mp 8705 1345 8931
intro 8932
gen 8933
mp 8676 8701 8934
intro 8935
dne 8936
intro 8937
intro 8938
gen 8939
gen 8940
gen 8941
gen 8942
gen 8943
gen 8944
mp 627 8673 8945
intro 8946
* 575 20
+ 8948 143
s 8949
+ 8950 0
= 8951 8949
imp 8952 95
all 8953
imp 8954 95
spec 197 581 1345
* 575 8
+ 8957 128
+ 8958 0
= 8959 8949
imp 8960 95
all 8961
imp 8962 95
= 8951 8958
imp 8964 95
all 8965
imp 8966 95
* 8819 128
+ 8968 439
s 8969
+ 8970 0
* 8819 20
+ 8972 143
= 8971 8973
imp 8974 95
all 8975
imp 8976 95
+ 8973 0
= 8978 8
imp 8979 95
all 8980
imp 8981 95
= 8971 8
imp 8983 95
all 8984
imp 8985 95
imp 8982 8986
imp 8977 8987
* 8833 143
+ 8989 731
s 8990
+ 8991 0
= 8992 20
imp 8993 95
all 8994
imp 8995 95
= 8992 8
imp 8997 95
all 8998
imp 8999 95
imp 124 9000
imp 8996 9001
all 9002
s 581
spec 141 9004 1345
spec 9003 584 9005
spec 8988 581 9006
+ 8948 575
+ 9008 0
= 9009 8958
imp 9010 95
all 9011
imp 9012 95
= 8951 9008
imp 9014 95
all 9015
imp 9016 95
+ 8968 8819
= 8971 9018
imp 9019 95
all 9020
imp 9021 95
+ 9018 0
= 9023 8
imp 9024 95
all 9025
imp 9026 95
imp 9027 8986
imp 9022 9028
+ 580 573
spec 9003 9030 9005
spec 9029 584 9031
+ 8948 573
+ 9033 0
= 9034 9008
imp 9035 95
all 9036
imp 9037 95
= 8951 9033
imp 9039 95
all 9040
imp 9041 95
+ 8968 575
= 8971 9043
imp 9044 95
all 9045
imp 9046 95
+ 9043 0
= 9048 8
imp 9049 95
all 9050
imp 9051 95
imp 9052 8986
imp 9047 9053
+ 580 278
spec 9003 9055 9005
spec 9054 9030 9056
= 9004 9055
= 8950 0
imp 9059 8986
spec 126 9004 1345
spec 9060 9055 9061
= 0 9033
addS 580 128
law 9064
refl 9055
law 9066
subst 9063 9055 9004 9065 9067
mp 9058 9062 9068
mp 9042 9057 9069
+ 8948 0
= 9071 8948
imp 9072 95
all 9073
imp 9074 95
+ 8968 0
= 9076 8968
imp 9077 95
all 9078
imp 9079 95
+ 8968 8
= 9048 9081
imp 9082 95
all 9083
imp 9084 95
imp 8924 9085
imp 9080 9086
+ 8989 0
= 9088 8989
imp 9089 95
all 9090
imp 9091 95
+ 8989 20
+ 9093 0
+ 8989 8
= 9094 9095
imp 9096 95
all 9097
imp 9098 95
imp 124 9099
imp 9092 9100
all 9101
s 1050
* 9103 439
+ 9104 0
= 9105 128
imp 9106 95
all 9107
imp 9108 95
+ 9104 20
+ 9110 0
= 9111 151
imp 9112 95
all 9113
imp 9114 95
imp 124 9115
imp 9109 9116
all 9117
all 9118
spec 160 580 1345
spec 9119 580 9120
spec 9102 278 9121
spec 9087 573 9122
spec 113 580 1345
mp 9075 9123 9124
mp 579 9125 1345
mp 9038 9070 9126
mp 9017 9032 9127
+ 8957 0
= 9129 8958
imp 9130 95
all 9131
imp 9132 95
= 9009 8957
imp 9134 95
all 9135
imp 9136 95
= 9023 8972
imp 9138 95
all 9139
imp 9140 95
+ 8972 0
= 9142 8
imp 9143 95
all 9144
imp 9145 95
imp 9146 9027
imp 9141 9147
+ 8989 8833
+ 9149 0
= 9150 20
imp 9151 95
all 9152
imp 9153 95
= 9150 8
imp 9155 95
all 9156
imp 9157 95
imp 124 9158
imp 9154 9159
all 9160
spec 141 9030 1345
spec 9161 583 9162
spec 9148 584 9163
* 575 184
+ 9165 0
= 9166 8957
imp 9167 95
all 9168
imp 9169 95
= 9009 9165
imp 9171 95
all 9172
imp 9173 95
* 8819 278
= 9023 9175
imp 9176 95
all 9177
imp 9178 95
+ 9175 0
= 9180 8
imp 9181 95
all 9182
imp 9183 95
imp 9184 9027
imp 9179 9185
* 573 9
spec 9161 9187 9162
spec 9186 583 9188
= 9030 9187
= 9008 0
imp 9191 9027
spec 126 9030 1345
spec 9192 9187 9193
= 0 9165
mulS 573 8
law 9196
refl 9187
law 9198
subst 9195 9187 9030 9197 9199
mp 9190 9194 9200
mp 9174 9189 9201
= 8765 575
imp 9203 95
all 9204
imp 9205 95
= 8820 8819
imp 9207 95
all 9208
imp 9209 95
* 8819 8
= 9180 9211
imp 9212 95
all 9213
imp 9214 95
imp 3836 9215
imp 9210 9216
= 8834 8833
imp 9218 95
all 9219
imp 9220 95
* 8833 20
+ 9222 0
* 8833 8
= 9223 9224
imp 9225 95
all 9226
imp 9227 95
imp 124 9228
imp 9221 9229
all 9230
+ 9103 0
= 9232 128
imp 9233 95
all 9234
imp 9235 95
* 9103 20
+ 9237 0
= 9238 164
imp 9239 95
all 9240
imp 9241 95
imp 124 9242
imp 9236 9243
all 9244
all 9245
spec 173 573 1345
spec 9246 573 9247
spec 9231 9 9248
spec 9217 0 9249
spec 113 573 1345
mp 9206 9250 9251
mp 202 9252 1345
mp 9170 9202 9253
mp 9137 9164 9254
= 584 584
spec 9131 20 1345
refl 584
law 9258
mp 9256 9257 9259
intro 9260
mp 9133 9255 9261
mp 9013 9128 9262
mp 8967 9007 9263
= 584 581
= 8958 0
imp 9266 8982
spec 126 584 1345
spec 9267 581 9268
= 0 8949
refl 581
law 9271
subst 9270 581 439 1345 9272
subst 9266 439 581 9273 1345
mp 9265 9269 9274
mp 8963 9264 9275
mp 8955 8956 9276
intro 9277
mp 202 9278 6512
intro 9279
dne 9280
intro 9281
intro 9282
intro 9283
gen 9284
gen 9285
gen 9286
gen 9287
gen 9288
gen 9289
mp 594 8947 9290
intro 9291
imp 6782 95
spec 226 0 1345
spec 225 8 9294
imp 137 95
imp 9296 2566
spec 222 8 1345
spec 9297 0 9298
mp 216 9299 1345
mp 220 9295 9300
spec 6945 0 6946
subst 6782 0 8 1345 6794
mp 120 9302 9303
mp 124 1345 9304
intro 9305
mp 9293 9301 9306
intro 9307
gen 9308
gen 9309
mp 572 9292 9310
intro 9311
= 301 143
imp 9313 95
imp 300 9314
imp 9315 95
imp 9316 95
all 9317
imp 9318 95
imp 9319 95
all 9320
imp 9321 95
imp 270 9322
spec 313 8 1345
spec 9323 0 9324
mp 270 9325 5913
imp 8176 95
imp 653 207
imp 614 95
all 9329
imp 9330 95
imp 659 9331
imp 9332 95
imp 9328 9333
imp 9334 95
imp 9335 95
all 9336
imp 9337 95
spec 9336 8 1345
imp 547 8380
imp 614 8282
all 9341
imp 8390 8309
all 9343
all 9344
spec 558 128 1345
spec 9345 20 9346
spec 9342 8 9347
spec 9340 0 9348
mp 305 9349 1345
mp 554 9339 9350
intro 9351
mp 9338 1345 9352
intro 9353
gen 9354
mp 307 1345 9355
intro 9356
dne 9357
mp 9327 1345 9358
intro 9359
gen 9360
mp 310 9326 9361
intro 9362
dne 9363
mp 567 1345 9364
intro 9365
imp 207 3155
+ 2536 0
= 9368 20
imp 9369 95
imp 350 9370
imp 9371 95
imp 9372 95
all 9373
imp 9374 95
imp 270 9375
imp 9376 95
imp 9367 9377
imp 9378 95
spec 565 1 1345
intro 3170
mp 9367 1345 9381
spec 5884 0 5885
mp 270 9383 1345
mp 3283 9384 6803
intro 9385
dne 9386
intro 9387
mp 9376 9382 9388
intro 9389
mp 9379 9380 9390
intro 9391
mp 567 1345 9392
intro 9393
mp 208 9366 9394
intro 9395
dne 9396
gen 9397
gen 9398
mp 569 9312 9399
intro 9400
spec 5884 20 5885
imp 202 270
imp 3849 9403
spec 3858 209 3859
spec 9404 20 9405
spec 8690 0 8691
mp 118 9407 5908
mp 276 9406 9408
mp 304 1345 7852
intro 9410
dne 9411
mp 300 9409 9412
mp 321 9402 9413
mp 7836 9414 5861
intro 9415
dne 9416
intro 9417
mp 537 1345 9418
spec 548 0 1345
mp 305 9420 1345
intro 9421
intro 9422
mp 551 9419 9423
intro 9424
intro 9425
gen 9426
gen 9427
gen 9428
gen 9429
mp 559 9401 9430
intro 9431
+ 128 75
+ 1 76
= 9433 9434
imp 9435 95
all 9436
imp 9437 95
imp 9438 95
all 9439
imp 9440 95
spec 437 0 1345
spec 436 8 9442
+ 143 75
= 9444 9434
imp 9445 95
all 9446
imp 9447 95
imp 9448 95
all 9449
imp 9450 95
+ 143 76
= 9433 9452
imp 9453 95
all 9454
imp 9455 95
imp 9456 95
all 9457
imp 9458 95
+ 143 164
+ 439 322
= 9460 9461
imp 9462 95
all 9463
imp 9464 95
imp 9465 95
all 9466
imp 9467 95
+ 439 164
+ 20 322
= 9469 9470
imp 9471 95
all 9472
imp 9473 95
imp 9474 95
all 9475
imp 9476 95
= 9460 9470
imp 9478 95
all 9479
imp 9480 95
imp 9481 95
all 9482
imp 9483 95
imp 9477 9484
imp 9468 9485
+ 439 473
= 9487 485
imp 9488 95
all 9489
imp 9490 95
imp 9491 95
all 9492
imp 9493 95
= 9487 476
imp 9495 95
all 9496
imp 9497 95
imp 9498 95
all 9499
imp 9500 95
imp 483 9501
imp 9494 9502
all 9503
spec 471 0 1345
spec 470 8 9505
spec 9504 20 9506
spec 9486 1 9507
+ 128 76
= 9444 9509
imp 9510 95
all 9511
imp 9512 95
imp 9513 95
all 9514
imp 9515 95
= 423 9461
imp 9517 95
all 9518
imp 9519 95
imp 9520 95
all 9521
imp 9522 95
imp 9477 9523
spec 495 0 1345
spec 494 20 9525
spec 9524 8 9526
+ 439 1760
+ 20 965
= 9528 9529
imp 9530 95
all 9531
imp 9532 95
imp 9533 95
all 9534
imp 9535 95
imp 9536 9477
imp 1455 9537
= 322 731
imp 9539 95
all 9540
imp 9541 95
+ 128 1057
+ 20 1738
= 9543 9544
imp 9545 95
all 9546
imp 9547 95
imp 9548 95
all 9549
imp 9550 95
imp 9551 483
imp 9542 9552
all 9553
spec 505 0 1345
spec 504 128 9555
spec 9554 20 9556
spec 9538 8 9557
mp 519 1345 1345
intro 9559
intro 9560
mp 521 1345 9561
intro 9562
dne 9563
mp 518 9564 1472
intro 9565
dne 9566
mp 378 9558 9567
mp 450 9568 1345
mp 9516 9527 9569
mp 9459 9508 9570
spec 508 0 1345
spec 507 20 9572
mp 521 1345 5751
intro 9574
dne 9575
mp 374 9573 9576
mp 9451 9571 9577
mp 9441 9443 9578
mp 255 1345 9579
mp 378 1345 9567
imp 513 1479
all 9582
imp 9583 95
imp 1455 9584
imp 9585 95
imp 9586 95
imp 880 9587
mp 9586 1345 1345
intro 9589
intro 9590
mp 9588 1345 9591
intro 9592
dne 9593
mp 9583 1345 1345
intro 9595
intro 9596
mp 9585 9594 9597
intro 9598
dne 9599
spec 9582 0 9600
+ 439 75
= 9602 9434
imp 9603 95
all 9604
imp 9605 95
imp 9606 95
all 9607
imp 9608 95
spec 436 128 9442
= 9602 9452
imp 9611 95
all 9612
imp 9613 95
imp 9614 95
all 9615
imp 9616 95
+ 731 164
= 9618 9461
imp 9619 95
all 9620
imp 9621 95
imp 9622 95
all 9623
imp 9624 95
= 9618 9470
imp 9626 95
all 9627
imp 9628 95
imp 9629 95
all 9630
imp 9631 95
imp 9477 9632
imp 9625 9633
+ 1031 473
= 9635 485
imp 9636 95
all 9637
imp 9638 95
imp 9639 95
all 9640
imp 9641 95
= 9635 476
imp 9643 95
all 9644
imp 9645 95
imp 9646 95
all 9647
imp 9648 95
imp 483 9649
imp 9642 9650
all 9651
spec 470 128 9505
spec 9652 20 9653
spec 9634 1 9654
+ 439 76
= 9444 9656
imp 9657 95
all 9658
imp 9659 95
imp 9660 95
all 9661
imp 9662 95
spec 9524 128 9526
= 76 731
imp 9665 95
all 9666
imp 9667 95
= 8059 9544
imp 9669 95
all 9670
imp 9671 95
imp 9672 95
all 9673
imp 9674 95
imp 9675 9477
imp 9668 9676
+ 128 1053
+ 20 4837
= 9678 9679
imp 9680 95
all 9681
imp 9682 95
imp 9683 95
all 9684
imp 9685 95
imp 9686 483
imp 6578 9687
all 9688
spec 504 143 9555
spec 9689 20 9690
spec 9677 128 9691
mp 513 9692 1345
+ 143 965
= 9528 9694
imp 9695 95
all 9696
imp 9697 95
imp 9698 95
all 9699
imp 9700 95
+ 731 1057
= 9702 9544
imp 9703 95
all 9704
imp 9705 95
imp 9706 95
all 9707
imp 9708 95
+ 20 1057
+ 731 1738
= 9710 9711
imp 9712 95
all 9713
imp 9714 95
imp 9715 95
all 9716
imp 9717 95
imp 9709 9718
+ 20 1053
= 9720 8080
imp 9721 95
all 9722
imp 9723 95
imp 9724 95
all 9725
imp 9726 95
imp 9686 9727
all 9728
spec 495 143 1345
spec 9729 128 9730
spec 9719 20 9731
mp 9701 9732 1345
mp 8056 9693 9733
mp 9663 9664 9734
mp 9617 9655 9735
mp 374 9573 1345
mp 9451 9736 9737
mp 9609 9610 9738
mp 378 9601 9739
mp 513 9740 1345
intro 9741
intro 9742
gen 9743
mp 524 9581 9744
intro 9745
mp 527 9580 9746
intro 9747
intro 9748
intro 9749
gen 9750
gen 9751
gen 9752
gen 9753
mp 536 9432 9754
intro 9755
+ 1 475
= 474 9757
imp 9758 95
all 9759
imp 9760 95
imp 9761 95
all 9762
imp 9763 95
+ 20 8209
= 9765 424
imp 9766 95
all 9767
imp 9768 95
spec 9762 1 1345
+ 8 6888
= 9771 9434
spec 9767 0 1345
= 9765 0
+ 1 164
= 0 9775
= 9775 0
+ 1 3060
spec 6 3060 1345
= 9775 5
refl 9434
law 9781
subst 9780 76 3060 7170 9782
subst 9777 9778 3060 9779 9783
subst 9776 9434 3060 9784 9782
subst 6881 3060 9434 9785 7170
subst 616 76 9434 9786 6897
= 9765 28
refl 9771
law 9789
subst 9788 6888 1 6890 9790
subst 9774 3037 8 3039 9791
subst 9774 8 9434 9787 9792
mp 9772 9773 9793
intro 9794
mp 9769 9770 9795
intro 9796
mp 9764 1345 9797
intro 9798
gen 9799
mp 434 1345 9800
intro 9801
dne 9802
intro 9803
gen 9804
gen 9805
mp 509 9756 9806
intro 9807
+ 128 965
= 8048 9809
imp 9810 95
all 9811
imp 9812 95
imp 9813 95
all 9814
imp 9815 95
+ 143 1738
= 8059 9817
imp 9818 95
all 9819
imp 9820 95
imp 9821 95
all 9822
imp 9823 95
+ 731 1053
+ 439 4837
= 9825 9826
imp 9827 95
all 9828
imp 9829 95
imp 9830 95
all 9831
imp 9832 95
* 1031 542
+ 439 9834
= 9835 9817
imp 9836 95
all 9837
imp 9838 95
spec 9831 75 1345
* 731 75
+ 143 9841
* 731 76
+ 128 9843
= 9842 9844
spec 9837 76 1345
= 9835 0
* 1054 8
+ 143 9848
* 1588 20
+ 439 9850
= 9851 0
+ 439 1054
= 9853 0
= 8048 0
+ 128 5951
* 1588 8
+ 143 9857
= 9858 0
* 0 4346
+ 9860 128
* 1031 164
+ 143 9862
= 0 9863
= 9863 0
+ 128 9860
= 144 5083
spec 18 128 1345
spec 9867 9860 9868
= 9863 144
= 9862 0
* 731 3060
* 1031 901
= 9873 0
* 0 1054
* 8 1588
= 9876 65
refl 9875
law 9878
subst 9877 1054 4346 4366 9879
* 4372 20
* 4833 0
* 8 1738
= 9882 9883
spec 91 731 6319
spec 9884 20 9885
* 965 20
* 1057 128
= 9888 1383
refl 9887
law 9890
subst 9889 965 4372 6158 9891
= 0 9888
spec 4727 0 4728
spec 4670 20 9894
subst 9893 9887 9872 9895 9891
subst 9874 9887 9881 9892 9896
subst 9874 9881 9875 9886 9897
subst 9874 9875 9860 9880 9898
= 9862 1738
refl 9843
law 9901
subst 9900 76 3060 7170 9902
subst 9871 9872 9860 9899 9903
refl 9844
law 9905
subst 9870 9843 9860 9904 9906
subst 9865 9866 9861 9869 9907
subst 9864 9844 9861 9908 9906
= 9858 144
= 9857 0
* 4346 0
* 4404 8
= 9913 0
* 20 4372
* 128 4833
= 9916 0
* 3060 731
spec 7612 731 7613
* 76 731
* 164 1031
= 9921 4363
refl 9920
law 9923
subst 9922 76 3060 7170 9924
= 0 9921
spec 1374 731 7621
subst 9926 9920 9915 9927 9924
subst 9917 9920 9918 9925 9928
subst 9917 9918 9860 9919 9929
* 20 965
* 128 1057
= 9932 322
refl 9931
law 9934
subst 9933 965 4372 6158 9935
spec 4711 0 4712
subst 9914 9931 9915 9936 9937
subst 9914 9915 9860 9930 9938
= 9857 70
refl 5951
law 9941
subst 9940 1054 4346 4366 9942
subst 9911 9912 9860 9939 9943
refl 9856
law 9945
subst 9910 5951 9860 9944 9946
subst 9859 9866 9861 9869 9947
subst 9859 9861 9844 9909 9948
+ 143 70
= 8048 9950
= 0 1588
refl 1054
law 9953
subst 9952 1054 439 1345 9954
refl 443
law 9956
subst 9951 439 1054 9955 9957
subst 9855 9856 9844 9949 9958
subst 9854 443 9844 9959 1345
+ 439 3060
= 9851 9961
refl 9849
law 9963
subst 9962 1054 439 1345 9964
subst 9852 441 9844 9960 9965
* 8 4346
+ 9967 143
= 0 9851
+ 143 9967
spec 6139 9967 6140
= 9851 6138
= 9850 0
* 4346 8
* 4404 20
= 9975 0
* 20 6120
* 128 6126
= 9978 0
* 894 731
spec 1371 731 1377
* 75 731
* 542 1031
= 9983 4363
refl 9982
law 9985
subst 9984 75 894 1386 9986
= 0 9983
spec 1392 731 1397
subst 9988 9982 9977 9989 9986
subst 9979 9982 9980 9987 9990
subst 9979 9980 9967 9981 9991
* 20 1760
* 128 1539
= 9994 322
spec 4364 8 4365
refl 9993
law 9997
subst 9995 1760 6120 9996 9998
spec 4711 8 4712
subst 9976 9993 9977 9999 10000
subst 9976 9977 9967 9992 10001
= 9850 3060
refl 9848
law 10004
subst 10003 1054 4346 4366 10005
subst 9973 9974 9967 10002 10006
subst 9972 9848 9967 10007 9964
subst 9852 9970 9968 9971 10008
subst 9969 9849 9968 10009 9964
= 9835 6138
= 9834 0
* 731 894
* 1031 755
= 10014 0
* 8 1054
* 20 1588
= 10017 76
refl 10016
law 10019
subst 10018 1054 4346 4366 10020
* 6120 20
* 6126 0
* 20 1738
= 10023 10024
spec 1375 731 1376
spec 10025 20 10026
* 1760 20
* 1539 128
= 10029 1383
refl 10028
law 10031
subst 10030 1760 6120 9996 10032
= 0 10029
* 1539 0
* 1031 76
= 10035 10036
spec 4727 8 4728
spec 10037 20 10038
subst 10034 10028 10013 10039 10032
subst 10015 10028 10022 10033 10040
subst 10015 10022 10016 10027 10041
subst 10015 10016 9967 10021 10042
= 9834 1738
refl 9841
law 10045
subst 10044 75 894 1386 10046
subst 10012 10013 9967 10043 10047
refl 9842
law 10049
subst 10011 9841 9967 10048 10050
subst 9847 9970 9968 9971 10051
subst 9847 9968 9849 10010 10052
subst 9847 9849 9844 9966 10053
mp 9845 9846 10054
intro 10055
mp 9839 9840 10056
intro 10057
mp 9833 1345 10058
intro 10059
gen 10060
mp 446 1345 10061
intro 10062
dne 10063
mp 9824 1345 10064
intro 10065
gen 10066
mp 449 1345 10067
intro 10068
dne 10069
mp 9816 1345 10070
intro 10071
gen 10072
mp 499 1345 10073
intro 10074
dne 10075
intro 10076
intro 10077
gen 10078
gen 10079
gen 10080
gen 10081
mp 506 9808 10082
intro 10083
spec 8054 0 1345
= 476 474
spec 8042 8 1345
+ 143 1058
= 0 10088
refl 474
law 10090
subst 10089 474 476 1345 10091
mp 10086 10087 10092
intro 10093
mp 8044 10085 10094
intro 10095
mp 8056 1345 10096
intro 10097
gen 10098
mp 479 1345 10099
intro 10100
dne 10101
mp 8047 1345 10102
intro 10103
gen 10104
mp 482 1345 10105
intro 10106
dne 10107
intro 10108
gen 10109
gen 10110
gen 10111
mp 496 10084 10112
intro 10113
= 9528 9809
imp 10115 95
all 10116
imp 10117 95
imp 10118 95
all 10119
imp 10120 95
= 9702 9817
imp 10122 95
all 10123
imp 10124 95
imp 10125 95
all 10126
imp 10127 95
+ 1031 1053
= 10129 9826
imp 10130 95
all 10131
imp 10132 95
imp 10133 95
all 10134
imp 10135 95
+ 1050 4857
+ 731 1095
= 10137 10138
imp 10139 95
all 10140
imp 10141 95
imp 10142 95
all 10143
imp 10144 95
* 1050 149
+ 1031 10146
= 10147 9826
imp 10148 95
all 10149
imp 10150 95
spec 10143 151 1345
* 1031 151
+ 731 10153
* 1031 28
+ 143 10155
= 10154 10156
spec 10149 28 1345
= 10147 0
+ 731 1588
+ 10160 1057
+ 1031 4457
+ 10162 1211
= 10163 0
+ 439 1539
+ 10165 1057
+ 731 8552
+ 10167 1211
= 10168 0
+ 8059 1539
+ 731 1211
+ 10171 8552
= 10172 0
+ 9817 1539
+ 439 1053
+ 10175 8552
= 10176 0
+ 6126 143
+ 4363 10178
* 1050 151
+ 439 10180
= 0 10181
= 10181 0
+ 4363 6126
+ 143 10184
* 128 1050
+ 4820 10186
+ 439 10187
= 10188 0
+ 143 6126
+ 4363 10190
+ 439 10186
+ 4820 10192
+ 4820 0
= 10193 10194
spec 6139 6126 6140
refl 10191
law 10197
subst 10195 10190 10178 10196 10198
+ 439 10194
+ 4820 6138
= 10200 10201
spec 6217 4363 6218
spec 10202 6126 10203
subst 10189 10191 10179 10199 10204
= 10181 6138
= 10180 0
* 1031 45
+ 8 128
* 1050 10209
= 10210 0
+ 1738 1539
+ 1053 8552
= 10213 0
+ 4363 1539
+ 4820 8552
= 10216 10194
spec 4847 20 4848
refl 10215
law 10219
subst 10217 1539 6126 10218 10220
+ 0 8552
= 10213 10222
spec 4847 0 4848
refl 10212
law 10225
subst 10223 1738 4363 10224 10226
subst 10214 10215 10184 10221 10227
* 1050 11
+ 1053 4837
= 10229 10230
* 1067 11
+ 4857 1095
= 10232 10233
all 10234
spec 80 1031 1345
spec 10235 0 10236
spec 10231 20 10237
subst 10211 10212 10184 10228 10238
= 10180 4837
= 129 6495
spec 18 20 1345
spec 10241 0 10242
refl 10155
law 10244
subst 10240 28 45 10243 10245
subst 10207 10208 10184 10239 10246
refl 10156
law 10248
subst 10206 10155 10184 10247 10249
subst 10183 10185 10179 10205 10250
subst 10182 10156 10179 10251 10249
+ 4363 143
+ 10253 6126
+ 4820 439
+ 10255 10186
= 10256 0
+ 10255 0
= 10258 10201
+ 4823 8
+ 10260 0
+ 4823 11
= 10261 10262
all 10263
spec 26 4363 1345
spec 10264 143 10265
spec 10259 6126 10266
subst 10257 10191 10179 10199 10267
+ 10253 1539
+ 10255 8552
= 10270 10258
refl 10269
law 10272
subst 10271 1539 6126 10218 10273
= 10176 10222
= 10175 0
+ 143 4363
spec 6139 4363 6140
= 10175 6138
refl 9817
law 10280
subst 10279 1738 4363 10224 10281
subst 10276 10277 10253 10278 10282
refl 10174
law 10284
subst 10275 9817 10253 10283 10285
subst 10177 10269 10254 10274 10286
subst 10177 10254 10179 10268 10287
subst 10177 10179 10156 10252 10288
= 10172 10222
refl 10170
law 10291
subst 10290 8059 9817 1345 10292
subst 10173 10174 10156 10289 10293
+ 6126 439
+ 4833 10295
= 0 10172
+ 6183 6126
+ 4835 731
+ 10299 10186
= 10300 0
+ 439 6126
+ 4833 10302
+ 731 10186
+ 4835 10304
= 10305 5049
+ 0 731
= 6214 10307
spec 18 439 1345
spec 10308 6126 10309
refl 10303
law 10311
subst 10306 10302 10295 10310 10312
+ 10299 0
+ 4835 6214
= 10314 10315
spec 5015 439 5016
spec 10316 6126 10317
subst 10301 10303 10296 10313 10318
+ 6183 1539
+ 10299 8552
= 10321 10314
refl 10320
law 10323
subst 10322 1539 6126 10218 10324
= 10171 0
+ 439 4833
spec 10308 4833 10309
= 10171 6214
refl 8059
law 10330
subst 10329 1057 4833 4849 10331
subst 10326 10327 6183 10328 10332
subst 10290 8059 6183 10333 10292
subst 10173 10320 10298 10325 10334
subst 10173 10298 10296 10319 10335
subst 10297 10170 10296 10336 10292
+ 10295 4833
+ 10186 731
+ 10339 4835
= 10340 0
+ 6126 6183
+ 10186 5049
+ 10186 0
+ 4835 10344
= 10343 10345
* 143 1067
+ 10347 11
+ 10347 0
+ 8 10349
= 10348 10350
all 10351
spec 37 6126 1345
spec 10352 4833 10353
spec 10346 439 10354
+ 6126 10327
+ 731 4835
+ 10186 10357
= 10358 10344
refl 10356
law 10360
subst 10359 10327 6183 10328 10361
+ 10339 0
+ 10186 6214
= 10363 10364
+ 10347 8
+ 10366 0
= 10367 10348
all 10368
spec 26 6126 1345
spec 10369 439 10370
spec 10365 4833 10371
subst 10341 10356 10342 10362 10372
subst 10341 10342 10296 10355 10373
+ 10295 1057
+ 10339 1211
= 10376 10363
refl 10375
law 10378
subst 10377 1057 4833 4849 10379
= 10168 5033
= 10167 0
= 10167 6214
refl 10165
law 10384
subst 10383 1539 6126 10218 10385
subst 10382 10302 10295 10310 10386
refl 10166
law 10388
subst 10381 10165 10295 10387 10389
subst 10169 10375 10338 10380 10390
subst 10169 10338 10296 10374 10391
subst 10169 10296 10170 10337 10392
subst 10169 10170 10156 10294 10393
= 10163 5033
refl 10161
law 10396
subst 10395 10160 10165 1345 10397
subst 10164 10166 10156 10394 10398
+ 4404 731
+ 4833 10400
= 0 10163
+ 10400 4833
* 143 1050
+ 10404 1031
+ 10405 4835
= 10406 0
+ 4833 731
+ 4404 10408
+ 10404 5049
+ 10404 0
+ 4835 10411
= 10410 10412
* 439 1067
+ 10414 11
+ 10414 0
+ 8 10416
= 10415 10417
all 10418
spec 37 4404 1345
spec 10419 4833 10420
spec 10413 731 10421
+ 731 4833
+ 4404 10423
+ 1031 4835
+ 10404 10425
= 10426 10411
spec 4395 4833 4396
refl 10424
law 10429
subst 10427 10423 10408 10428 10430
+ 10405 0
+ 10404 4393
= 10432 10433
+ 10414 8
+ 10435 0
= 10436 10415
all 10437
spec 26 4404 1345
spec 10438 731 10439
spec 10434 4833 10440
subst 10407 10424 10409 10431 10441
subst 10407 10409 10401 10422 10442
+ 10400 1057
+ 10405 1211
= 10445 10432
refl 10444
law 10447
subst 10446 1057 4833 4849 10448
= 10162 0
+ 731 4404
spec 4395 4404 4396
= 10162 4393
spec 4847 128 4848
refl 10160
law 10455
subst 10453 1588 4404 10454 10456
subst 10450 10451 10400 10452 10457
subst 10395 10160 10400 10458 10397
subst 10164 10444 10403 10449 10459
subst 10164 10403 10401 10443 10460
subst 10402 10161 10401 10461 10397
+ 4833 4404
+ 731 10463
+ 4835 10404
+ 1031 10465
= 10466 0
+ 4833 10451
+ 1031 10404
+ 4835 10469
= 10470 5049
refl 10468
law 10472
subst 10471 10451 10400 10452 10473
+ 1031 5049
+ 4835 4393
= 10475 10476
+ 1050 11
+ 1050 0
+ 8 10479
= 10478 10480
all 10481
spec 37 731 1345
spec 10482 4833 10483
spec 10477 4404 10484
subst 10467 10468 10401 10474 10485
= 10147 4393
= 10146 0
* 1031 10209
+ 20 143
* 1050 10490
= 10491 0
+ 1057 1588
+ 1211 4457
= 10494 0
+ 4833 1588
+ 4835 4457
= 10497 5049
refl 10496
law 10499
subst 10498 1588 4404 10454 10500
+ 0 4457
= 10494 10502
refl 10493
law 10504
subst 10503 1057 4833 4849 10505
subst 10495 10496 10463 10501 10506
* 1050 28
+ 1211 4837
= 10508 10509
spec 10235 8 10236
spec 10510 128 10511
subst 10492 10493 10463 10507 10512
= 10146 4837
spec 9867 8 9868
refl 10153
law 10516
subst 10514 151 10209 10515 10517
subst 10488 10489 10463 10513 10518
refl 10154
law 10520
subst 10487 10153 10463 10519 10521
subst 10159 10464 10401 10486 10522
subst 10159 10401 10161 10462 10523
subst 10159 10161 10156 10399 10524
mp 10157 10158 10525
intro 10526
mp 10151 10152 10527
intro 10528
mp 10145 1345 10529
intro 10530
gen 10531
mp 9820 1345 10532
intro 10533
dne 10534
mp 10136 1345 10535
intro 10536
gen 10537
mp 9823 1345 10538
intro 10539
dne 10540
mp 10128 1345 10541
intro 10542
gen 10543
mp 446 1345 10544
intro 10545
dne 10546
mp 10121 1345 10547
intro 10548
gen 10549
mp 449 1345 10550
intro 10551
dne 10552
intro 10553
intro 10554
gen 10555
gen 10556
gen 10557
gen 10558
mp 472 10114 10559
intro 10560
+ 128 162
= 475 10562
imp 10563 95
all 10564
imp 10565 95
= 475 162
imp 10567 95
all 10568
imp 10569 95
+ 143 8
= 442 10571
imp 10572 95
all 10573
imp 10574 95
= 442 143
imp 10576 95
all 10577
imp 10578 95
imp 10575 10579
imp 7019 10580
= 965 8
imp 10582 95
all 10583
imp 10584 95
= 965 21
imp 10586 95
all 10587
imp 10588 95
= 965 20
imp 10590 95
all 10591
imp 10592 95
imp 10589 10593
imp 10585 10594
all 10595
spec 421 128 1345
spec 10596 20 10597
spec 10581 164 10598
= 164 164
spec 10568 8 1345
mp 10600 10601 4308
intro 10602
mp 10570 10599 10603
= 322 423
spec 10564 0 1345
= 473 0
= 0 10562
refl 423
law 10609
subst 10608 423 424 1345 10610
+ 1 473
= 0 10612
= 10612 0
+ 1 1383
spec 6 1383 1345
= 10612 5
refl 424
law 10618
subst 10617 322 1383 7593 10619
subst 10614 10615 1383 10616 10620
subst 10613 424 1383 10621 10619
subst 10607 1383 424 10622 7593
subst 10607 424 423 10611 10623
mp 10605 10606 10624
intro 10625
mp 10566 10604 10626
mp 500 1345 10627
intro 10628
gen 10629
mp 427 1345 10630
intro 10631
dne 10632
mp 404 1345 10633
intro 10634
gen 10635
mp 430 1345 10636
intro 10637
dne 10638
intro 10639
gen 10640
gen 10641
mp 438 10561 10642
intro 10643
= 322 6489
imp 10645 95
all 10646
imp 10647 95
= 475 21
imp 10649 95
all 10650
imp 10651 95
imp 10652 7332
imp 7654 10653
= 442 21
imp 10655 95
all 10656
imp 10657 95
imp 10658 7019
imp 7338 10659
all 10660
spec 416 20 1345
spec 10661 0 10662
spec 10654 8 10663
mp 412 10664 1345
spec 8342 0 8343
subst 7332 11 16 10666 1345
mp 10648 10665 10667
intro 10668
intro 10669
gen 10670
gen 10671
gen 10672
mp 422 10644 10673
intro 10674
+ 963 0
= 10676 143
imp 10677 95
all 10678
imp 10679 95
spec 108 143 1345
subst 10585 1 20 5861 10681
intro 10682
= 129 1
imp 10684 95
all 10685
imp 10686 95
spec 250 20 1345
+ 6114 0
+ 1 143
= 10689 10690
imp 10691 95
all 10692
imp 10693 95
+ 10571 0
= 10695 3031
imp 10696 95
all 10697
imp 10698 95
= 144 1
imp 10700 95
all 10701
imp 10702 95
imp 10699 10703
+ 439 8
+ 10705 0
= 10706 21
imp 10707 95
all 10708
imp 10709 95
imp 10710 6861
all 10711
spec 182 20 1345
spec 10712 1 10713
spec 10704 128 10714
= 10676 10690
imp 10716 95
all 10717
imp 10718 95
= 10689 963
imp 10720 95
all 10721
imp 10722 95
+ 143 439
+ 10724 0
= 10725 1026
imp 10726 95
all 10727
imp 10728 95
+ 1026 0
= 10730 8
imp 10731 95
all 10732
imp 10733 95
= 10725 8
imp 10735 95
all 10736
imp 10737 95
imp 10734 10738
imp 10729 10739
+ 4350 0
= 10741 20
imp 10742 95
all 10743
imp 10744 95
= 10741 8
imp 10746 95
all 10747
imp 10748 95
imp 124 10749
imp 10745 10750
all 10751
spec 141 6490 1345
spec 10752 922 10753
spec 10740 2766 10754
= 6490 922
= 6114 0
imp 10757 10738
spec 126 6490 1345
spec 10758 922 10759
= 0 963
spec 9867 20 9868
subst 10761 922 6490 10762 6498
mp 10756 10760 10763
mp 10723 10755 10764
= 144 10690
imp 10766 95
all 10767
imp 10768 95
= 10730 439
imp 10770 95
all 10771
imp 10772 95
imp 6865 10734
imp 10773 10774
+ 961 0
= 10776 20
imp 10777 95
all 10778
imp 10779 95
= 10776 8
imp 10781 95
all 10782
imp 10783 95
imp 124 10784
imp 10780 10785
all 10786
spec 141 922 1345
spec 10787 128 10788
spec 10775 2766 10789
mp 10680 10790 1345
= 128 2766
= 143 0
imp 10793 6865
spec 126 128 1345
spec 10794 2766 10795
= 0 10690
spec 6 128 1345
refl 2766
law 10799
subst 10797 2766 128 10798 10800
mp 10792 10796 10801
mp 10769 10791 10802
mp 10719 10765 10803
mp 10694 10715 10804
mp 10687 10688 10805
mp 315 10683 10806
intro 10807
= 8488 143
imp 10809 95
all 10810
imp 10811 95
= 10676 440
imp 10813 95
all 10814
imp 10815 95
= 10730 1054
imp 10817 95
all 10818
imp 10819 95
+ 1054 0
= 10821 8
imp 10822 95
all 10823
imp 10824 95
imp 10825 10734
imp 10820 10826
spec 10787 475 10788
spec 10827 128 10828
= 922 475
imp 6488 10734
spec 126 922 1345
spec 10831 475 10832
= 0 440
refl 475
law 10835
subst 10834 475 922 1345 10836
mp 10830 10833 10837
mp 10816 10829 10838
= 6984 143
imp 10840 95
all 10841
imp 10842 95
= 8488 1058
imp 10844 95
all 10845
imp 10846 95
= 10821 4343
imp 10848 95
all 10849
imp 10850 95
+ 4343 0
= 10852 8
imp 10853 95
all 10854
imp 10855 95
imp 10856 10825
imp 10851 10857
+ 1588 0
= 10859 20
imp 10860 95
all 10861
imp 10862 95
= 10859 8
imp 10864 95
all 10865
imp 10866 95
imp 124 10867
imp 10863 10868
all 10869
spec 141 475 1345
spec 10870 473 10871
spec 10858 128 10872
= 6138 439
imp 10874 95
all 10875
imp 10876 95
= 6214 731
imp 10878 95
all 10879
imp 10880 95
= 10821 1760
imp 10882 95
all 10883
imp 10884 95
imp 124 10885
imp 10881 10886
= 4393 1031
imp 10888 95
all 10889
imp 10890 95
+ 1539 0
= 10892 1057
imp 10893 95
all 10894
imp 10895 95
imp 124 10896
imp 10891 10897
all 10898
= 10479 128
imp 10900 95
all 10901
imp 10902 95
+ 1211 0
= 10904 164
imp 10905 95
all 10906
imp 10907 95
imp 124 10908
imp 10903 10909
all 10910
all 10911
spec 173 143 1345
spec 10912 143 10913
spec 10899 0 10914
spec 10887 8 10915
spec 113 143 1345
mp 10877 10916 10917
mp 220 10918 9300
mp 10847 10873 10919
= 473 128
= 1058 0
imp 10922 10856
spec 126 473 1345
spec 10923 128 10924
mp 10921 10925 1345
mp 10843 10920 10926
mp 10812 10839 10927
mp 10680 10808 10928
mp 7658 1345 10929
intro 10930
= 965 143
imp 10932 95
all 10933
imp 10934 95
spec 10933 0 1345
= 8040 963
+ 0 1760
= 10938 5083
= 1760 143
imp 10939 10940
+ 0 1539
= 10942 16
= 1539 8
imp 10943 10944
all 10945
spec 49 442 1345
spec 10946 128 10947
spec 10941 143 10948
= 9528 0
+ 4343 1760
= 10951 0
* 731 151
= 10953 0
= 10953 965
refl 6663
law 10956
subst 10955 28 8 1345 10957
subst 10954 440 963 1345 10958
= 0 10953
* 731 129
+ 4343 965
= 10961 10962
spec 6405 20 6406
spec 10963 0 10964
subst 10960 6663 6664 10965 10957
subst 10952 6663 963 10959 10966
= 9528 10938
= 0 4343
refl 1058
law 10970
subst 10969 1058 143 1345 10971
refl 8040
law 10973
subst 10968 143 1058 10972 10974
subst 10950 6664 963 10967 10975
mp 10937 10949 10976
mp 7655 10936 10977
intro 10978
mp 10935 1345 10979
intro 10980
gen 10981
mp 123 1345 10982
intro 10983
dne 10984
mp 7658 1345 10985
intro 10986
mp 216 10931 10987
intro 10988
dne 10989
mp 7658 1345 10990
intro 10991
gen 10992
mp 6638 1345 10993
intro 10994
dne 10995
mp 7654 1345 10996
intro 10997
gen 10998
mp 403 1345 10999
intro 11000
dne 11001
intro 11002
intro 11003
gen 11004
gen 11005
gen 11006
mp 417 10675 11007
intro 11008
mp 384 1345 1345
intro 11010
intro 11011
mp 386 1345 11012
intro 11013
dne 11014
mp 383 11015 5698
intro 11016
dne 11017
mp 255 1345 11018
mp 386 1345 5751
intro 11020
dne 11021
mp 374 1345 11022
mp 887 1345 1345
intro 11024
intro 11025
mp 889 6543 11026
intro 11027
dne 11028
spec 886 0 11029
mp 378 11030 1345
mp 374 11031 1345
intro 11032
intro 11033
gen 11034
mp 390 11023 11035
intro 11036
mp 393 11019 11037
intro 11038
intro 11039
gen 11040
gen 11041
gen 11042
mp 400 11009 11043
intro 11044
+ 20 57
+ 11046 0
= 11047 6469
imp 11048 95
all 11049
imp 11050 95
= 10695 21
imp 11052 95
all 11053
imp 11054 95
imp 11055 6937
all 11056
spec 182 8 1345
spec 11057 0 11058
spec 180 57 11059
= 185 6469
imp 11061 95
all 11062
imp 11063 95
= 11047 184
imp 11065 95
all 11066
imp 11067 95
+ 128 57
+ 11069 0
= 11070 278
imp 11071 95
all 11072
imp 11073 95
= 11070 8
imp 11075 95
all 11076
imp 11077 95
imp 3836 11078
imp 11074 11079
+ 143 57
+ 11081 0
= 11082 20
imp 11083 95
all 11084
imp 11085 95
= 11082 8
imp 11087 95
all 11088
imp 11089 95
imp 124 11090
imp 11086 11091
all 11092
spec 141 6469 1345
spec 11093 9 11094
spec 11080 6466 11095
= 6469 9
= 11046 0
imp 11098 11078
spec 126 6469 1345
spec 11099 9 11100
spec 8342 57 8343
= 0 11046
s 5834
= 11104 209
refl 6473
law 11106
subst 11105 3037 8 3039 11107
addS 8 1
law 11109
subst 11098 6473 9 11108 11110
refl 6469
law 11112
subst 11103 6469 9 11111 11113
subst 3867 6469 3862 11102 11114
subst 3866 9 3862 11115 3884
subst 11098 3862 9 11116 11102
mp 11097 11101 11117
mp 11068 11096 11118
= 10 6469
imp 11120 95
all 11121
imp 11122 95
imp 202 3836
imp 8742 11124
= 574 20
imp 11126 95
all 11127
imp 11128 95
imp 124 8685
imp 11129 11130
all 11131
spec 141 9 1345
spec 11132 209 11133
spec 11125 6466 11134
mp 189 11135 1345
= 209 6466
imp 6465 202
spec 126 209 1345
spec 11138 6466 11139
subst 6470 6466 266 6468 6482
subst 6465 266 6466 11141 6484
mp 11137 11140 11142
mp 11123 11136 11143
mp 11064 11119 11144
mp 11051 11060 11145
intro 11146
gen 11147
gen 11148
mp 370 11045 11149
intro 11150
imp 334 95
all 11152
imp 11153 95
imp 8264 95
all 11155
imp 11156 95
spec 11155 0 1345
imp 547 8264
imp 614 8295
all 11160
imp 8390 8321
all 11162
all 11163
spec 338 128 1345
spec 11164 20 11165
spec 11161 8 11166
spec 11159 0 11167
mp 305 11168 1345
mp 334 11158 11169
intro 11170
mp 11157 1345 11171
intro 11172
gen 11173
mp 307 1345 11174
intro 11175
dne 11176
mp 11154 1345 11177
intro 11178
gen 11179
mp 310 9326 11180
intro 11181
dne 11182
mp 365 1345 11183
intro 11184
= 8 8
imp 207 11186
+ 65 20
= 11188 20
imp 11189 95
all 11190
imp 11191 95
imp 11192 95
imp 202 11193
imp 11194 95
imp 270 11195
imp 11196 95
imp 11187 11197
imp 11198 95
spec 363 8 1345
intro 2539
mp 11187 1345 11201
mp 11196 11202 9388
intro 11203
mp 11199 11200 11204
intro 11205
mp 365 1345 11206
intro 11207
mp 208 11185 11208
intro 11209
dne 11210
gen 11211
gen 11212
mp 367 11151 11213
intro 11214
mp 317 1345 9418
mp 300 1345 9412
spec 325 8 1345
mp 304 1345 8405
intro 11219
dne 11220
mp 302 11218 11221
intro 11222
mp 327 11217 11223
intro 11224
intro 11225
mp 331 11216 11226
intro 11227
intro 11228
gen 11229
gen 11230
gen 11231
gen 11232
mp 339 11215 11233
intro 11234
spec 271 0 1345
mp 270 11236 1345
imp 8170 95
all 11238
imp 11239 95
imp 8183 95
all 11241
imp 11242 95
subst 341 8 209 1345 2539
= 10 184
imp 11245 95
all 11246
imp 11247 95
+ 8758 8
= 11249 143
imp 11250 95
all 11251
imp 11252 95
imp 11253 95
imp 11248 11254
imp 11255 95
imp 11256 95
all 11257
spec 295 0 1345
spec 294 20 11259
+ 8770 0
= 11261 439
imp 11262 95
imp 7811 11263
imp 11264 95
imp 11265 95
all 11266
imp 11267 95
imp 11268 95
all 11269
imp 11270 95
= 10 575
imp 11272 95
all 11273
imp 11274 95
+ 580 0
= 11276 731
imp 11277 95
imp 11275 11278
imp 11279 95
imp 11280 95
all 11281
imp 11282 95
imp 11283 95
all 11284
imp 11285 95
spec 11284 0 1345
= 185 278
imp 11288 95
all 11289
imp 11290 95
imp 11291 11251
imp 11292 95
spec 11266 8 1345
mp 11291 1345 1345
mp 11250 11295 1345
intro 11296
mp 11293 11294 11297
intro 11298
mp 11268 11287 11299
intro 11300
mp 11286 1345 11301
intro 11302
gen 11303
mp 11252 1345 11304
intro 11305
dne 11306
intro 11307
mp 11253 1345 1345
intro 11309
intro 11310
mp 11255 1345 11311
intro 11312
dne 11313
mp 11253 11308 11314
intro 11315
mp 11248 1345 1345
intro 11317
intro 11318
mp 11255 1345 11319
intro 11320
dne 11321
mp 11248 11316 11322
intro 11323
mp 11256 11324 1345
mp 11271 1345 11325
intro 11326
gen 11327
mp 11258 11260 11328
intro 11329
dne 11330
subst 11243 209 8 11244 11331
mp 11240 1345 11332
intro 11333
gen 11334
mp 212 11237 11335
intro 11336
dne 11337
intro 11338
gen 11339
gen 11340
mp 314 11235 11341
intro 11342
= 284 184
imp 11344 95
all 11345
imp 11346 95
imp 11347 95
imp 282 11348
imp 11349 95
imp 11350 95
all 11351
imp 11352 95
imp 294 11353
all 11354
= 11249 1
imp 11356 95
all 11357
imp 11358 95
imp 11359 95
imp 11248 11360
imp 11361 95
imp 11362 95
all 11363
imp 11364 95
ind 294
+ 64 1
= 11367 1
imp 11368 95
all 11369
imp 11370 95
imp 11371 95
imp 276 11372
imp 11373 95
spec 11363 1 1345
spec 276 0 1345
mp 276 1345 11376
* 209 1
+ 11378 1
= 11379 1
spec 11369 1 1345
* 9 1
+ 11382 1
= 11383 0
mul0 209
law 11385
add0 11378
law 11387
subst 11384 11378 1 11386 11388
mp 11380 11381 11389
intro 11390
mp 11371 11377 11391
intro 11392
mp 11374 11375 11393
intro 11394
mp 11365 11366 11395
+ 583 8
= 11397 278
imp 11398 95
all 11399
imp 11400 95
imp 11401 95
imp 7811 11402
imp 11403 95
imp 11404 95
all 11405
imp 11406 95
mp 288 1345 1345
intro 11408
intro 11409
mp 290 1345 11410
intro 11411
dne 11412
* 575 0
+ 11414 8
= 11415 573
imp 11416 95
all 11417
imp 11418 95
imp 11419 95
imp 11275 11420
imp 11421 95
imp 11422 95
all 11423
imp 11424 95
= 9 278
imp 11426 95
s 184
+ 11428 0
= 11429 573
imp 11430 95
all 11431
imp 11432 95
+ 583 184
= 11434 278
imp 11435 95
all 11436
imp 11437 95
imp 11438 95
imp 11433 11439
imp 11440 95
spec 11423 9 1345
= 185 573
imp 11443 95
all 11444
imp 11445 95
imp 3867 95
s 278
+ 11448 0
= 11449 8
imp 11450 95
all 11451
imp 11452 95
imp 11447 11453
imp 3836 11454
spec 226 9 1345
spec 11455 278 11456
mp 11446 11457 1345
mp 11427 11458 1345
mp 11433 1345 11459
+ 283 9
= 11461 184
spec 11436 0 1345
+ 580 184
= 11464 0
s 284
+ 580 20
s 11467
= 11468 209
refl 11466
law 11470
subst 11469 284 20 1345 11471
addS 283 8
law 11473
subst 11465 11466 184 11472 11474
mp 11462 11463 11475
intro 11476
mp 11438 11460 11477
intro 11478
mp 11441 11442 11479
intro 11480
mp 11425 1345 11481
intro 11482
+ 583 1
= 11484 278
imp 11485 95
all 11486
imp 11487 95
imp 11488 95
imp 8681 11489
imp 11490 95
spec 11423 1 1345
spec 276 128 1345
mp 8681 1345 11493
* 278 209
+ 11495 1
= 11496 184
spec 11486 209 1345
+ 9187 1
= 11499 0
+ 283 278
= 9030 0
+ 70 0
+ 70 184
= 11503 11504
= 0 573
subst 3866 9 278 1345 3884
refl 278
law 11508
subst 11506 278 9 11507 11509
+ 64 9
refl 11511
law 11512
subst 11505 9 278 11510 11513
subst 11502 11461 184 11475 11514
mulS 278 0
law 11516
add0 11495
law 11518
subst 11500 11495 11501 11517 11519
subst 11500 11501 184 11515 11520
mp 11497 11498 11521
intro 11522
mp 11488 11494 11523
intro 11524
mp 11491 11492 11525
intro 11526
mp 11425 1345 11527
intro 11528
mp 11427 11483 11529
intro 11530
dne 11531
mp 11425 1345 11532
intro 11533
gen 11534
mp 287 11413 11535
intro 11536
dne 11537
intro 11538
mp 282 1345 1345
intro 11540
intro 11541
mp 290 1345 11542
intro 11543
dne 11544
mp 282 11539 11545
mp 11407 1345 11546
intro 11547
gen 11548
mp 293 1345 11549
intro 11550
dne 11551
intro 11552
gen 11553
mp 11355 11396 11554
gen 11555
mp 296 11343 11556
intro 11557
gen 9408
mp 277 11558 11559
intro 11560
spec 214 0 1345
mp 208 11562 9386
intro 11563
gen 11564
mp 272 11561 11565
intro 11566
mp 108 1345 5762
spec 98 0 1345
mp 98 1345 11569
intro 1345
intro 11571
gen 11572
mp 258 11570 11573
intro 11574
mp 261 11568 11575
intro 11576
gen 11577
mp 265 11567 11578
intro 11579
spec 230 0 1345
spec 229 1 11581
mp 249 11582 1345
mp 118 11583 5908
intro 11584
gen 11585
mp 251 11580 11586
intro 11587
imp 133 95
= 237 236
= 129 143
imp 11591 95
all 11592
imp 11593 95
= 236 7479
imp 11595 7872
imp 11594 11596
= 7479 237
imp 11598 615
imp 6937 11599
all 11600
spec 242 8 1345
spec 11601 20 11602
spec 11597 0 11603
imp 6855 95
imp 11605 7794
spec 222 20 1345
spec 11606 8 11607
mp 11589 11608 1345
mp 693 11604 11609
* 128 9
= 0 11611
refl 236
law 11613
subst 11612 236 237 1345 11614
mp 11590 11610 11615
subst 341 8 20 11616 2539
mp 40 1345 11617
intro 11618
= 7479 236
= 128 20
imp 11620 11621
imp 148 11622
* 143 209
= 11624 237
imp 11625 8493
imp 6861 11626
all 11627
spec 242 20 1345
spec 11628 8 11629
spec 11623 0 11630
mp 133 11631 1345
mp 238 11632 1345
mp 40 1345 11633
intro 11634
mp 11589 11619 11635
intro 11636
dne 11637
intro 11638
gen 11639
gen 11640
gen 11641
mp 246 11588 11642
intro 11643
* 0 9
= 11645 1
= 143 144
+ 143 1
= 0 11648
refl 8213
law 11650
subst 11649 8213 128 8215 11651
subst 11647 1 0 6803 11652
subst 10793 129 20 1345 11653
intro 11654
= 11503 1
+ 894 0
= 11657 1
imp 11658 207
spec 234 70 1345
spec 11659 0 11660
+ 894 8
= 11662 0
* 8 184
= 0 11664
mulS 0 8
law 11666
refl 11645
law 11668
subst 11665 11645 11503 11667 11669
subst 11663 11645 1 1345 11670
mp 11656 11661 11671
mp 207 11655 11672
intro 11673
+ 11611 11645
+ 11611 1
= 11675 11676
+ 0 11664
= 11678 2
= 11664 1
imp 11679 11680
* 20 278
+ 0 11682
= 11683 16
= 11682 8
imp 11684 11685
all 11686
spec 49 11645 1345
spec 11687 1 11688
spec 11681 11611 11689
* 143 184
+ 11691 11664
= 11692 0
* 129 9
* 10571 184
= 11695 0
* 20 9
* 128 184
= 11698 0
+ 11691 1
= 0 11700
add0 11611
law 11702
refl 11676
law 11704
subst 11701 11676 11611 11703 11705
= 0 11691
refl 11611
law 11708
subst 11707 11611 11697 1345 11709
subst 11699 11611 11676 11706 11710
* 0 184
= 11695 11712
refl 11694
law 11714
subst 11713 129 20 1345 11715
subst 11696 11697 11676 11711 11716
+ 901 128
+ 70 11718
+ 0 11719
= 0 11695
* 6495 3862
+ 8 143
* 11723 3292
= 11724 0
+ 0 70
+ 11726 11718
+ 8 894
+ 11728 0
+ 8 11657
= 11729 11730
spec 26 0 1345
spec 25 70 11732
spec 11731 11718 11733
* 0 3862
* 128 3862
+ 11735 11736
* 8 3292
* 143 3292
+ 11738 11739
= 11740 0
+ 11726 11736
+ 11728 11739
= 11743 11729
= 11739 0
+ 128 901
spec 9867 901 9868
+ 2600 164
+ 2821 162
= 11749 0
+ 128 164
+ 143 162
= 11752 144
refl 11751
law 11754
subst 11753 164 901 1404 11755
+ 0 162
= 11749 11757
refl 11748
law 11759
subst 11758 2600 128 5977 11760
subst 11750 11751 11746 11756 11761
* 143 266
+ 2821 475
= 11763 11764
* 439 11
+ 440 442
= 11766 11767
all 11768
spec 80 128 1345
spec 11769 57 11770
spec 11765 8 11771
subst 11745 11748 11746 11762 11772
subst 11745 11746 11718 11747 11773
refl 11742
law 11775
subst 11744 11736 11718 11774 11776
+ 0 11739
= 11740 11778
= 11738 0
+ 58 70
+ 2634 894
+ 0 894
= 11782 11783
refl 11781
law 11785
subst 11784 58 0 2548 11786
* 8 266
+ 2634 65
= 11788 11789
spec 80 0 1345
spec 79 57 11791
spec 11790 8 11792
subst 11780 11781 11726 11787 11793
refl 11737
law 11795
subst 11779 11735 11726 11794 11796
subst 11741 11742 11727 11777 11797
* 11723 0
+ 65 475
= 11799 11800
spec 86 0 1345
spec 85 128 11802
spec 11801 3862 11803
subst 11725 11737 11727 11798 11804
subst 11725 11727 11720 11734 11805
* 6495 9
* 11723 184
= 11808 11799
refl 11807
law 11810
subst 11809 9 3862 11115 11811
spec 9867 0 9868
subst 11713 129 6495 11813 11715
subst 11696 11807 11722 11812 11814
subst 11696 11722 11720 11806 11815
subst 11721 11694 11720 11816 11715
+ 11718 11726
+ 750 143
+ 11819 11728
= 11820 0
+ 70 128
+ 0 11822
+ 901 11823
+ 894 143
+ 8 11825
+ 750 11826
= 11827 0
+ 901 11822
+ 0 11829
+ 750 11825
+ 8 11831
= 11832 11
+ 750 11657
+ 750 0
+ 894 11835
= 11834 11836
+ 1266 11
+ 1266 0
+ 8 11839
= 11838 11840
all 11841
spec 37 901 1345
spec 11842 70 11843
spec 11837 128 11844
refl 11830
law 11846
subst 11833 11829 11719 11845 11847
+ 750 11
+ 8 11835
= 11849 11850
spec 11842 0 11843
spec 11851 11822 11852
subst 11828 11830 11720 11848 11853
+ 128 11726
+ 901 11855
+ 143 11728
+ 750 11857
= 11858 11835
= 11857 0
+ 128 70
+ 0 11861
+ 143 894
+ 8 11863
= 11864 11
spec 9867 70 9868
refl 11862
law 11867
subst 11865 11861 11822 11866 11868
+ 143 11
+ 8 144
= 11870 11871
+ 439 11
+ 8 6138
= 11873 11874
all 11875
spec 37 128 1345
spec 11876 0 11877
spec 11872 70 11878
subst 11860 11862 11823 11869 11879
refl 11856
law 11881
subst 11859 11855 11823 11880 11882
+ 11819 0
+ 750 144
= 11884 11885
+ 1266 8
+ 11887 0
= 11888 11838
all 11889
spec 26 901 1345
spec 11890 128 11891
spec 11886 11726 11892
subst 11821 11856 11824 11883 11893
subst 11821 11824 11720 11854 11894
+ 11718 11645
+ 11819 11664
= 11897 11884
= 11664 0
= 11664 65
subst 11900 9 3862 11115 11669
subst 11899 11735 11726 11794 11901
refl 11896
law 11903
subst 11898 11645 11726 11902 11904
= 11692 11678
= 11691 0
= 11691 475
subst 11908 9 3862 11115 11709
subst 11907 11736 11718 11774 11909
refl 11675
law 11911
subst 11906 11611 11718 11910 11912
subst 11693 11896 11818 11905 11913
subst 11693 11818 11720 11895 11914
subst 11693 11720 11694 11817 11915
subst 11693 11694 11676 11717 11916
mp 11677 11690 11917
mp 11646 11674 11918
mp 11621 1345 11919
intro 11920
gen 11921
mp 132 1345 11922
intro 11923
dne 11924
intro 11925
intro 11926
gen 11927
gen 11928
gen 11929
mp 243 11644 11930
intro 11931
+ 8 209
= 11933 1
= 209 1
imp 11934 11935
imp 233 11936
all 11937
= 2 1
imp 11939 3155
ind 233
mp 11940 11941 9381
= 12 1
nz 11
law 11944
s 21
= 11946 0
+ 20 9
= 0 11948
addS 8 0
law 11950
refl 11933
law 11952
subst 11949 11933 12 11951 11953
subst 11947 11933 1 1345 11954
mp 11943 11945 11955
intro 11956
dne 11957
intro 11958
intro 11959
gen 11960
mp 11938 11942 11961
gen 11962
mp 235 11932 11963
intro 11964
= 185 20
imp 11966 95
all 11967
imp 11968 95
spec 197 8 1345
spec 11132 0 11133
spec 7825 8 11971
imp 617 3836
imp 137 11973
spec 226 8 1345
spec 11974 0 11975
mp 124 11976 1345
mp 203 11977 1345
mp 202 11972 11978
mp 220 11979 1345
mp 11969 11970 11980
intro 11981
dne 11982
intro 11983
intro 11984
gen 11985
gen 11986
mp 231 11965 11987
intro 11988
mp 208 11562 1345
= 574 128
imp 11991 95
all 11992
imp 11993 95
spec 11992 0 1345
+ 573 8
= 11996 0
= 0 149
refl 151
law 11999
subst 11998 151 20 1345 12000
subst 316 20 151 12001 5860
= 11996 144
+ 57 6495
+ 128 209
+ 143 9
= 0 12006
= 12006 0
+ 128 266
+ 143 3862
= 12010 0
+ 57 129
+ 57 10571
= 12013 266
refl 12012
law 12015
subst 12014 129 6495 11813 12016
+ 143 266
+ 57 144
= 12018 12019
spec 11876 57 11877
spec 12020 0 12021
subst 12011 12012 12004 12017 12022
= 12006 144
refl 12005
law 12025
subst 12024 209 266 6484 12026
subst 12008 12009 12004 12023 12027
subst 12007 12005 12004 12028 12026
+ 3263 0
+ 57 143
+ 12031 8
= 12032 0
+ 12031 0
= 12034 12019
+ 3862 0
+ 57 11
= 12036 12037
all 12038
spec 26 57 1345
spec 12039 128 12040
spec 12035 0 12041
subst 12033 12012 12004 12017 12042
= 11996 16
= 573 0
spec 9867 57 9868
= 0 11081
= 11081 0
s 8213
s 11648
= 12050 209
refl 12049
law 12052
subst 12051 8213 128 8215 12053
addS 128 1
law 12055
subst 12048 12049 278 12054 12056
refl 11069
law 12058
subst 12047 11069 278 12057 12059
subst 12045 11069 3263 12046 12060
refl 595
law 12062
subst 12044 278 3263 12061 12063
subst 11997 12030 12004 12043 12064
subst 11997 12004 12005 12029 12065
subst 12003 209 8 11244 12066
subst 11997 151 20 12002 12067
mp 7820 11995 12068
intro 12069
mp 11994 1345 12070
intro 12071
gen 12072
mp 212 11990 12073
intro 12074
dne 12075
mp 7823 1345 12076
intro 12077
= 128 129
= 0 8213
refl 5834
law 12081
subst 12080 5834 20 5836 12082
subst 12079 1 0 6803 12083
subst 3012 28 8 1345 12084
mp 40 1345 12085
intro 12086
dne 12087
mp 7823 1345 12088
intro 12089
mp 208 12078 12090
intro 12091
dne 12092
mp 7823 1345 12093
intro 12094
gen 12095
mp 123 1345 12096
intro 12097
dne 12098
intro 12099
intro 12100
gen 12101
gen 12102
mp 227 11989 12103
intro 12104
= 11 184
imp 12106 95
all 12107
imp 12108 95
imp 918 12109
all 12110
imp 222 12111
all 12112
imp 118 95
imp 12114 249
all 12115
ind 222
mp 118 1345 5908
intro 12118
dne 12119
intro 12120
gen 12121
mp 12116 12117 12122
= 11 573
imp 12124 95
all 12125
imp 12126 95
spec 191 0 1345
spec 190 20 12128
spec 11606 0 1345
imp 6855 8709
spec 191 20 1345
spec 12131 0 12132
mp 137 12133 1345
subst 8685 209 8 11244 12134
mp 7823 1345 12135
intro 12136
mp 9296 12130 12137
mp 2566 12129 12138
subst 12127 209 8 11244 12139
mp 7727 1345 12140
intro 12141
gen 12142
mp 212 11990 12143
intro 12144
dne 12145
mp 12109 1345 12146
intro 12147
= 11 278
imp 12149 95
all 12150
imp 12151 95
spec 118 9 1345
subst 12152 1 0 6803 12153
mp 12109 1345 12154
intro 12155
mp 208 12148 12156
intro 12157
dne 12158
intro 12159
gen 12160
intro 12161
gen 12162
mp 12113 12123 12163
mp 223 12105 12164
intro 12165
imp 11935 95
= 9 209
imp 12168 95
all 12169
imp 12170 95
imp 12167 12171
imp 214 12172
all 12173
imp 3155 95
= 1 209
imp 12176 95
all 12177
imp 12178 95
imp 12175 12179
ind 214
mp 3155 1345 3170
intro 12182
dne 12183
intro 12184
mp 12180 12181 12185
= 209 209
spec 12169 0 1345
refl 209
law 12189
mp 12187 12188 12190
intro 12191
intro 12192
intro 12193
gen 12194
mp 12174 12186 12195
mp 215 12166 12196
intro 12197
mp 202 11972 1345
spec 126 0 1345
spec 125 8 12200
subst 341 8 0 1345 2539
mp 6782 12201 12202
mp 220 12199 12203
mp 11969 11970 12204
intro 12205
intro 12206
gen 12207
gen 12208
mp 206 12198 12209
intro 12210
nz 0
law 12212
= 11933 3037
+ 0 9
= 12215 2
= 9 1
imp 12216 12217
+ 0 184
= 12219 16
= 184 8
imp 12220 12221
all 12222
spec 49 209 1345
spec 12223 1 12224
spec 12218 8 12225
= 11948 0
+ 184 8
= 12228 0
= 0 5834
refl 3037
law 12231
subst 12230 3037 8 3039 12232
subst 12229 8 3037 12233 1345
+ 57 16
= 0 12228
+ 3292 8
= 12237 0
+ 57 21
= 12239 266
refl 12037
law 12241
subst 12240 11 16 10666 12242
+ 3292 0
+ 57 28
= 12244 12245
spec 12039 8 12040
spec 12246 0 12247
subst 12238 12037 12235 12243 12248
= 12228 16
refl 10
law 12251
subst 12250 9 3862 11115 12252
subst 12229 12036 12235 12249 12253
subst 12236 10 12235 12254 12252
+ 8 266
+ 20 3862
= 12257 0
+ 20 266
= 12259 12245
+ 128 11
+ 8 129
= 12261 12262
all 12263
spec 37 8 1345
spec 12264 57 12265
spec 12260 0 12266
subst 12258 12037 12235 12243 12267
= 11948 28
subst 12269 209 266 6484 11953
subst 12227 12256 12235 12268 12270
subst 12227 12235 10 12255 12271
subst 12227 10 3037 12234 12272
mp 12214 12226 12273
mp 11935 12213 12274
mp 95 1345 12275
intro 12276
gen 12277
mp 195 1345 12278
intro 12279
dne 12280
intro 12281
gen 12282
mp 198 12211 12283
intro 12284
spec 8740 0 1345
+ 278 8
= 12287 209
= 0 151
refl 28
law 12290
subst 12289 28 8 1345 12291
subst 341 8 28 12292 2539
= 12287 0
+ 57 45
s 28
s 151
= 0 12297
= 12297 0
+ 45 57
+ 10209 57
= 12301 0
+ 0 3292
= 12256 12037
spec 37 0 1345
spec 36 57 12305
spec 12304 20 12306
+ 0 11046
+ 8 11069
= 12309 11
spec 10241 57 10242
refl 12308
law 12312
subst 12310 11046 3292 12311 12313
+ 10209 0
= 12315 12262
spec 25 20 11732
spec 12316 57 12317
subst 12302 12308 12303 12314 12318
subst 12302 12303 12295 12307 12319
s 45
= 0 12301
+ 45 1
s 12323
+ 10209 1
s 12325
= 12326 209
add0 45
law 12328
refl 12324
law 12330
subst 12327 12323 45 12329 12331
addS 45 1
law 12333
subst 12302 12324 12321 12332 12334
refl 12300
law 12336
subst 12322 12300 12321 12335 12337
= 12297 209
refl 12296
law 12340
subst 12339 28 45 10243 12341
subst 12299 12321 12300 12338 12342
subst 12299 12300 12295 12320 12343
subst 12298 12296 12295 12344 12341
+ 3263 8
= 12346 0
+ 57 151
= 12348 266
refl 12245
law 12350
subst 12349 28 45 10243 12351
= 12030 12012
spec 12039 20 12040
spec 12353 0 12354
subst 12347 12245 12295 12352 12355
= 12287 16
= 278 0
= 0 11069
= 11069 0
= 12049 209
refl 11104
law 12362
subst 12361 5834 20 5836 12363
addS 20 1
law 12365
subst 12360 11104 184 12364 12366
refl 11046
law 12368
subst 12359 11046 184 12367 12369
subst 12358 11046 3292 12311 12370
refl 185
law 12372
subst 12357 184 3292 12371 12373
subst 12294 12244 12295 12356 12374
subst 12294 12295 12296 12345 12375
subst 12288 28 8 12293 12376
mp 186 12286 12377
intro 12378
mp 8742 1345 12379
intro 12380
gen 12381
mp 123 1345 12382
intro 12383
dne 12384
intro 12385
gen 12386
gen 12387
mp 192 12285 12388
intro 12389
spec 146 0 1345
+ 129 8
= 12392 21
= 10695 129
= 10571 128
imp 12394 12395
+ 5681 0
= 12397 11
= 5681 8
imp 12398 12399
all 12400
spec 43 129 1345
spec 12401 20 12402
spec 12396 8 12403
+ 10571 20
= 12405 0
+ 0 10209
+ 149 8
= 0 12408
= 12408 0
+ 10490 8
= 12411 0
+ 8 6495
spec 12264 0 12265
spec 35 128 12414
+ 20 10571
= 12416 28
refl 12262
law 12418
subst 12417 129 6495 11813 12419
+ 10490 0
+ 20 144
= 12421 12422
= 175 12261
all 12424
spec 26 8 1345
spec 12425 128 12426
spec 12423 0 12427
subst 12412 12262 12413 12420 12428
subst 12412 12413 12407 12415 12429
= 12408 16
refl 175
law 12432
subst 12431 151 10209 10515 12433
subst 12410 12315 12407 12430 12434
subst 12409 175 12407 12435 12433
+ 6495 8
+ 11723 20
= 12438 0
+ 0 151
+ 8 149
= 12441 11
refl 12440
law 12443
subst 12442 151 10209 10515 12444
+ 11723 0
= 12446 11871
spec 25 128 11732
spec 12447 8 12448
subst 12439 12440 12407 12445 12449
= 12405 45
refl 12392
law 12452
subst 12451 129 6495 11813 12453
subst 12406 12437 12407 12450 12454
subst 12406 12407 175 12436 12455
subst 12406 175 21 1345 12456
mp 12393 12404 12457
mp 130 12391 12458
intro 12459
mp 148 1345 12460
intro 12461
gen 12462
mp 178 1345 12463
intro 12464
dne 12465
intro 12466
gen 12467
gen 12468
gen 12469
mp 183 12390 12470
intro 12471
+ 948 0
= 12473 162
imp 12474 95
all 12475
imp 12476 95
+ 6277 0
= 12478 948
imp 12479 95
all 12480
imp 12481 95
+ 901 475
+ 948 12483
= 12484 162
spec 12480 12483 1345
+ 750 70
+ 6277 12487
= 12488 1383
+ 731 20
= 0 12490
refl 10705
law 12492
subst 12491 10705 143 1345 12493
subst 8283 143 10705 12494 8868
* 12490 8
+ 750 12496
+ 6277 12497
* 12490 0
= 12498 12499
= 0 10571
refl 129
law 12502
subst 12501 129 20 1345 12503
subst 316 20 129 12504 5860
= 12498 0
+ 901 1266
+ 2298 12507
+ 70 12508
* 10705 129
* 12490 10571
= 0 12511
= 12511 0
+ 8 439
* 12514 6495
+ 20 731
* 12516 11723
= 12517 0
+ 70 901
+ 2298 1266
+ 12519 12520
+ 894 750
+ 6120 1271
+ 12522 12523
= 12524 0
+ 901 12520
+ 70 12526
+ 750 12523
+ 894 12528
= 12529 11657
+ 750 6156
+ 6120 11835
= 12531 12532
spec 11842 2298 11843
spec 12533 1266 12534
refl 12527
law 12536
subst 12530 12526 12508 12535 12537
+ 12522 0
= 12539 11836
+ 755 8
+ 12541 0
+ 755 11
= 12542 12543
all 12544
spec 26 70 1345
spec 12545 901 12546
spec 12540 12520 12547
subst 12525 12527 12509 12538 12548
* 8 6495
* 439 6495
+ 12550 12551
* 20 11723
* 731 11723
+ 12553 12554
= 12555 0
+ 12519 12551
+ 12522 12554
= 12558 12539
= 12554 0
+ 442 948
+ 1760 6277
= 12562 0
+ 2298 948
+ 6120 6277
= 12565 6156
refl 12564
law 12567
subst 12566 948 1266 6301 12568
= 12562 6305
refl 12561
law 12571
subst 12570 442 2298 6164 12572
subst 12563 12564 12520 12569 12573
spec 6405 0 6406
spec 6668 128 12575
subst 12560 12561 12520 12574 12576
refl 12557
law 12578
subst 12559 12551 12520 12577 12579
+ 0 12554
= 12555 12581
= 12553 0
+ 65 901
+ 75 750
+ 0 750
= 12585 12586
spec 3061 0 3062
refl 12584
law 12589
subst 12587 65 70 12588 12590
spec 4283 0 4284
spec 78 128 12592
subst 12583 12584 12519 12591 12593
refl 12552
law 12595
subst 12582 12550 12519 12594 12596
subst 12556 12557 12521 12580 12597
* 12516 0
+ 76 965
= 12599 12600
* 151 0
+ 322 65
= 12602 12603
all 12604
spec 86 8 1345
spec 12605 439 12606
spec 12601 6495 12607
subst 12518 12552 12521 12598 12608
subst 12518 12521 12509 12549 12609
* 12514 129
* 12516 10571
= 12612 12599
refl 12611
law 12614
subst 12613 129 6495 11813 12615
* 0 10571
= 12511 12617
spec 10308 8 10309
refl 12510
law 12620
subst 12618 10705 12514 12619 12621
subst 12513 12611 12515 12616 12622
subst 12513 12515 12509 12610 12623
subst 12512 12510 12509 12624 12621
+ 2298 901
+ 70 12626
+ 1266 12627
+ 6120 750
+ 894 12629
+ 1271 12630
= 12631 0
+ 1266 12626
+ 70 12633
+ 1271 12629
+ 894 12635
= 12636 11657
= 12635 0
+ 1266 901
+ 2298 12639
+ 1271 750
+ 6120 12641
= 12642 6156
+ 1271 0
+ 0 1271
= 12644 12645
spec 18 1266 1345
spec 12646 901 12647
refl 12640
law 12649
subst 12643 12639 12507 12648 12650
+ 1271 6156
+ 6120 12644
= 12652 12653
+ 2375 11
+ 2375 0
+ 8 12656
= 12655 12657
all 12658
spec 37 1266 1345
spec 12659 2298 12660
spec 12654 901 12661
subst 12638 12640 12508 12651 12662
refl 12634
law 12664
subst 12637 12633 12508 12663 12665
+ 1271 11657
+ 894 12644
= 12667 12668
spec 12659 70 12660
spec 12669 12626 12670
subst 12632 12634 12509 12666 12671
* 10705 0
+ 901 12673
+ 1266 12674
+ 1271 12497
= 12676 12644
= 12497 0
+ 70 2298
+ 901 12679
+ 894 6120
+ 750 12681
= 12682 0
+ 901 2298
+ 70 12684
+ 750 6120
+ 894 12686
= 12687 11657
= 11835 12586
spec 18 901 1345
spec 12689 2298 12690
refl 12685
law 12692
subst 12688 12684 12626 12691 12693
spec 11837 2298 11844
subst 12683 12685 12627 12694 12695
= 12497 11835
= 12496 0
* 12514 0
* 12516 8
= 12700 0
+ 65 442
+ 75 1760
= 12703 0
+ 70 442
+ 894 1760
= 12706 11657
refl 12705
law 12708
subst 12707 442 2298 6164 12709
= 12703 10938
refl 12702
law 12712
subst 12711 65 70 12588 12713
subst 12704 12705 12679 12710 12714
spec 12601 0 12607
subst 12701 12702 12679 12715 12716
= 12496 70
refl 12673
law 12719
subst 12718 10705 12514 12619 12720
subst 12698 12699 12679 12717 12721
refl 12674
law 12723
subst 12697 12673 12679 12722 12724
subst 12678 12680 12627 12696 12725
refl 12675
law 12727
subst 12677 12674 12627 12726 12728
+ 0 12497
= 12498 12730
+ 948 12674
refl 12732
law 12733
subst 12731 948 1266 6301 12734
subst 12506 12675 12628 12729 12735
subst 12506 12628 12509 12672 12736
subst 12506 12509 12510 12625 12737
subst 12500 129 20 12505 12738
subst 12489 10705 143 12495 12739
mp 12485 12486 12740
intro 12741
mp 12482 1345 12742
intro 12743
gen 12744
mp 132 1345 12745
intro 12746
dne 12747
mp 12477 1345 12748
intro 12749
gen 12750
mp 147 1345 12751
intro 12752
dne 12753
intro 12754
intro 12755
gen 12756
gen 12757
gen 12758
gen 12759
mp 174 12472 12760
intro 12761
+ 1023 0
= 12763 149
imp 12764 95
all 12765
imp 12766 95
+ 1021 0
= 12768 1023
imp 12769 95
all 12770
imp 12771 95
+ 1023 11
= 12773 149
spec 12770 11 1345
+ 1021 21
= 12776 6495
+ 12490 0
= 12776 12778
= 12776 0
+ 128 439
+ 8 12781
+ 0 12782
+ 10705 129
+ 12490 10571
= 0 12785
= 12785 0
+ 12514 6495
+ 12516 11723
= 12789 0
+ 0 12781
+ 8 12791
spec 35 12781 12414
+ 439 6495
+ 8 12794
+ 731 11723
+ 20 12796
= 12797 28
= 12796 0
+ 0 1023
+ 8 1021
= 12801 11
spec 10308 128 10309
refl 12800
law 12804
subst 12802 1023 12781 12803 12805
+ 1031 11
+ 8 4393
= 12807 12808
all 12809
spec 37 439 1345
spec 12810 0 12811
spec 6216 128 12812
subst 12799 12800 12791 12806 12813
refl 12795
law 12815
subst 12798 12794 12791 12814 12816
+ 12516 0
+ 20 6214
= 12818 12819
spec 12425 439 12426
spec 12820 6495 12821
subst 12790 12795 12792 12817 12822
subst 12790 12792 12783 12793 12823
+ 12514 129
+ 12516 10571
= 12826 12818
refl 12825
law 12828
subst 12827 129 6495 11813 12829
+ 0 10571
= 12785 12831
refl 12784
law 12833
subst 12832 10705 12514 12619 12834
subst 12787 12825 12788 12830 12835
subst 12787 12788 12783 12824 12836
subst 12786 12784 12783 12837 12834
+ 12781 16
+ 143 731
+ 12840 6489
= 12841 0
+ 0 12514
+ 128 12843
+ 8 12516
+ 143 12845
= 12846 0
+ 128 12514
+ 0 12848
+ 143 12516
+ 8 12850
= 12851 11
+ 143 28
= 12853 12422
spec 11876 8 11877
spec 12854 439 12855
refl 12849
law 12857
subst 12852 12848 12782 12856 12858
spec 11872 12514 11878
subst 12847 12849 12783 12859 12860
+ 439 16
+ 128 12862
+ 731 6489
+ 143 12864
= 12865 144
= 12864 0
+ 0 10705
+ 8 12490
= 12869 11
refl 12868
law 12871
subst 12870 10705 12514 12619 12872
spec 6216 8 12812
subst 12867 12868 12843 12873 12874
refl 12863
law 12876
subst 12866 12862 12843 12875 12877
+ 12840 0
+ 143 6214
= 12879 12880
= 10706 11873
all 12882
spec 26 128 1345
spec 12883 439 12884
spec 12881 16 12885
subst 12842 12863 12844 12878 12886
subst 12842 12844 12783 12861 12887
+ 12781 11
+ 12840 21
= 12890 12879
refl 12889
law 12892
subst 12891 11 16 10666 12893
+ 0 21
= 12776 12895
refl 12773
law 12897
subst 12896 1023 12781 12803 12898
subst 12780 12889 12839 12894 12899
subst 12780 12839 12783 12888 12900
subst 12780 12783 12784 12838 12901
subst 12779 129 20 12505 12902
subst 12777 10705 143 12495 12903
mp 12774 12775 12904
intro 12905
mp 12772 1345 12906
intro 12907
gen 12908
mp 132 1345 12909
intro 12910
dne 12911
mp 12767 1345 12912
intro 12913
gen 12914
mp 147 1345 12915
intro 12916
dne 12917
intro 12918
intro 12919
gen 12920
gen 12921
gen 12922
gen 12923
mp 161 12762 12924
intro 12925
= 11870 20
spec 6981 11 1345
+ 439 21
= 12929 0
= 12929 16
= 0 5681
refl 10571
law 12933
subst 12932 10571 128 1345 12934
subst 5965 128 10571 12935 5967
+ 0 11723
+ 5681 8
= 0 12938
= 12938 0
+ 20 439
+ 12941 8
= 12942 0
+ 8 5083
spec 35 143 12414
+ 20 10705
= 12946 28
spec 6139 0 6140
refl 11871
law 12949
subst 12947 144 5083 12948 12950
+ 12941 0
+ 20 6138
= 12952 12953
spec 12425 143 12426
spec 12954 0 12955
subst 12943 11871 12944 12951 12956
subst 12943 12944 12937 12945 12957
= 12938 16
spec 6139 8 6140
refl 10695
law 12961
subst 12959 10571 11723 12960 12962
subst 12940 12446 12937 12958 12963
subst 12939 10695 12937 12964 12962
+ 143 16
+ 439 6489
= 12967 0
+ 8 5681
= 12969 11
refl 12831
law 12971
subst 12970 10571 11723 12960 12972
spec 6217 0 6218
spec 11875 8 12974
subst 12968 12831 12937 12973 12975
= 12929 6138
refl 11870
law 12978
subst 12977 11 16 10666 12979
subst 12930 12966 12937 12976 12980
subst 12930 12937 10695 12965 12981
subst 12931 10571 128 12936 12982
subst 12930 129 20 12505 12983
mp 12927 12928 12984
intro 12985
mp 6983 1345 12986
intro 12987
gen 12988
mp 132 1345 12989
intro 12990
dne 12991
mp 6937 1345 12992
intro 12993
gen 12994
mp 132 1345 12995
intro 12996
dne 12997
intro 12998
intro 12999
gen 13000
gen 13001
gen 13002
mp 142 12926 13003
intro 13004
= 3037 0
spec 122 1 1345
= 5834 0
subst 13008 8 0 1345 3039
mp 13006 13007 13009
intro 13010
intro 13011
gen 13012
gen 13013
mp 127 13005 13014
intro 13015
spec 116 0 1345
mp 6 13017 6450
intro 13018
gen 13019
mp 119 13016 13020
intro 13021
spec 111 1 1345
mp 3 13023 3176
intro 13024
gen 13025
mp 114 13022 13026
intro 13027
spec 106 1 1345
mp 52 13029 2542
intro 13030
gen 13031
mp 109 13028 13032
intro 13033
spec 101 0 1345
mp 62 13035 3194
intro 13036
gen 13037
mp 104 13034 13038
intro 13039
gen 2550
mp 99 13040 13041
intro 13042
* 75 209
* 20 237
= 13044 13045
imp 90 13046
all 13047
* 65 1
* 8 51
= 13049 13050
ind 90
* 75 1
= 13053 0
= 6888 76
= 0 2536
refl 51
law 13057
subst 13056 51 1 2542 13058
refl 2536
law 13060
subst 13055 1 51 13059 13061
= 0 6888
mul0 8
law 13064
subst 13063 2536 1 13065 13061
subst 3283 2536 13050 13062 13066
mul0 65
law 13068
subst 13054 1 13050 13067 13069
mp 13051 13052 13070
* 542 9
= 13072 0
+ 88 75
* 542 8
+ 13075 542
= 13076 0
+ 89 75
+ 1353 542
= 13079 0
+ 65 8
* 20 13081
+ 75 20
* 128 13083
= 13084 322
= 0 11697
mulS 8 0
law 13087
refl 237
law 13089
subst 13086 237 13081 13088 13090
refl 13082
law 13092
subst 13085 13081 237 13091 13093
= 0 13084
* 128 301
+ 1353 322
= 13096 13097
spec 5391 65 5392
spec 13098 8 13099
subst 13095 13082 13078 13100 13093
subst 13080 13082 13045 13094 13101
+ 0 542
= 13076 13103
refl 13074
law 13105
subst 13104 88 89 1345 13106
subst 13077 13078 13045 13102 13107
mulS 75 0
law 13109
subst 13073 13074 13045 13108 13110
intro 13111
gen 13112
mp 13048 13071 13113
gen 13114
gen 13115
mp 93 13043 13116
intro 13117
* 922 8
= 13119 0
* 0 21
* 8 922
= 13122 0
+ 3060 70
+ 901 894
= 13125 0
+ 76 70
+ 164 894
= 13128 6103
spec 72 0 1345
spec 71 8 13130
refl 13127
law 13132
subst 13129 70 65 13131 13133
= 13125 11783
spec 71 20 13130
refl 13124
law 13137
subst 13135 3060 76 13136 13138
subst 13126 13127 83 13134 13139
* 8 129
+ 901 65
= 13141 13142
spec 79 20 11791
spec 13143 8 13144
subst 13123 13124 83 13140 13145
* 922 0
* 0 922
= 13147 13148
spec 72 21 1345
spec 13149 0 13150
subst 13120 13121 83 13146 13151
gen 13152
gen 13153
gen 13154
mp 87 13118 13155
intro 13156
* 20 11933
+ 75 236
= 13158 13159
imp 78 13160
all 13161
* 8 2
+ 65 2536
= 13163 13164
ind 78
* 20 3037
= 13167 0
= 75 0
+ 65 1
+ 75 1
= 13171 301
refl 13170
law 13173
subst 13172 1 2536 13066 13174
= 0 13171
add0 65
law 13177
subst 13176 13170 65 13178 13174
subst 13169 13170 13164 13175 13179
= 13167 76
refl 13163
law 13182
subst 13181 2 0 3176 13183
subst 13168 65 13164 13180 13184
mp 13165 13166 13185
* 128 11948
= 13187 0
* 20 12
* 128 11946
= 13190 0
+ 74 20
* 128 21
+ 13193 128
= 13194 0
+ 77 20
+ 542 164
+ 13197 128
= 13198 0
+ 76 20
+ 75 13200
+ 164 128
+ 542 13202
= 13203 543
mulS 20 0
law 13205
subst 11612 236 13200 13206 11614
refl 13201
law 13208
subst 13204 13200 236 13207 13209
+ 13197 0
+ 542 6103
= 13211 13212
+ 8474 0
+ 600 11
= 13214 13215
all 13216
spec 26 75 1345
spec 13217 76 13218
spec 13213 20 13219
subst 13199 13201 13159 13210 13220
= 13194 6495
refl 13192
law 13223
subst 13222 74 77 1345 13224
subst 13195 13196 13159 13221 13225
mulS 20 11
law 13227
subst 13191 13192 13159 13226 13228
= 13187 322
refl 13158
law 13231
subst 13230 11933 12 11951 13232
subst 13188 13189 13159 13229 13233
intro 13234
gen 13235
mp 13162 13186 13236
gen 13237
gen 13238
mp 81 13157 13239
intro 13240
* 209 8
= 237 13242
imp 71 13243
all 13244
= 51 54
ind 71
subst 6821 54 1 3051 6823
subst 2537 1 54 13248 2542
mp 13246 13247 13249
= 11697 0
= 13083 0
+ 70 8
* 9 20
= 0 13254
spec 68 0 1345
spec 67 8 13256
refl 13242
law 13258
subst 13255 13242 13253 13257 13259
= 13083 45
refl 13081
law 13262
subst 13261 65 70 1345 13263
subst 13252 13253 13242 13260 13264
subst 13251 13081 13242 13265 13088
intro 13266
gen 13267
mp 13245 13250 13268
gen 13269
mp 73 13241 13270
intro 13271
* 9 209
+ 237 209
= 13273 13274
imp 67 13275
all 13276
+ 51 1
= 11378 13278
ind 67
= 11382 0
+ 2536 1
= 0 13282
add0 51
law 13284
refl 13278
law 13286
subst 13283 13278 51 13285 13287
subst 3283 51 13278 13288 13059
subst 13281 1 13278 13289 11386
mp 13279 13280 13290
* 184 9
= 13292 0
+ 8755 184
= 13294 0
+ 66 9
+ 75 8
+ 13297 184
= 13298 0
+ 66 8
s 13300
+ 13297 20
s 13302
= 13303 0
+ 13081 0
s 13305
+ 13083 8
s 13307
= 13308 0
+ 13081 209
+ 13083 9
= 13311 12215
refl 13310
law 13313
subst 13312 13081 237 13091 13314
= 0 13311
addS 13081 0
law 13317
subst 13316 13310 13306 13318 13314
subst 13309 13310 13274 13315 13319
= 13303 209
+ 13297 0
+ 301 8
= 13322 13323
+ 8411 0
+ 543 8
= 13325 13326
all 13327
spec 32 65 1345
spec 13328 0 13329
spec 13324 8 13330
refl 13301
law 13332
subst 13321 13300 13305 13331 13333
subst 13304 13306 13274 13320 13334
addS 66 8
law 13336
subst 13299 13301 13274 13335 13337
= 13294 12219
subst 13339 64 66 1345 11513
subst 13295 13296 13274 13338 13340
mulS 9 0
law 13342
subst 13293 11511 13274 13341 13343
intro 13344
gen 13345
mp 13277 13291 13346
gen 13347
mp 69 13272 13348
intro 13349
* 57 209
= 13351 209
imp 62 13352
all 13353
ind 62
mul0 57
law 13356
mp 2924 13355 13357
* 57 9
= 13359 0
= 2647 0
s 2747
s 2651
= 13363 0
s 61
s 2646
= 13366 209
refl 13365
law 13368
subst 13367 61 0 1345 13369
= 13363 209
add0 61
law 13372
refl 13362
law 13374
subst 13371 2747 61 13373 13375
subst 13364 13365 209 13370 13376
addS 61 1
law 13378
subst 13361 13362 209 13377 13379
mulS 57 0
law 13381
subst 13360 2750 209 13380 13382
intro 13383
gen 13384
mp 13354 13358 13385
mp 63 13350 13386
intro 13387
= 2634 0
+ 51 0
+ 2536 8
= 13391 0
= 13391 16
refl 13390
law 13394
subst 13393 51 1 2542 13395
subst 13392 5 0 6450 13396
mulS 0 1
law 13398
subst 13389 13390 0 13397 13399
gen 13400
mp 60 13388 13401
intro 13402
* 1 209
= 13404 1
imp 55 13405
all 13406
ind 55
mul0 1
law 13409
mp 3122 13408 13410
* 1 9
= 13412 0
= 2835 0
add0 54
law 13415
subst 13414 54 1 1345 13416
mulS 1 0
law 13418
subst 13413 2872 1 13417 13419
intro 13420
gen 13421
mp 13407 13411 13422
mp 56 13403 13423
intro 13424
gen 2542
mp 53 13425 13426
intro 13427
= 129 28
imp 13429 11621
= 144 11
imp 13431 8493
all 13432
spec 43 20 1345
spec 13433 8 13434
spec 13430 0 13435
= 151 0
= 10209 0
spec 17 8 6467
subst 13438 16 11 13439 1345
subst 13437 45 11 13440 10243
mp 39 13436 13441
intro 13442
gen 13443
gen 13444
gen 13445
mp 50 13428 13446
intro 13447
+ 20 209
= 13449 11933
imp 13450 40
imp 41 13451
all 13452
= 3037 2
imp 13454 120
ind 41
subst 13008 2 0 3176 1345
subst 616 3037 0 13457 12233
intro 13458
mp 13455 13456 13459
= 12296 12
inj 28 11
law 13462
+ 128 9
= 13464 0
subst 13465 11933 12 11951 1345
= 0 13464
addS 20 0
law 13468
refl 13449
law 13470
subst 13467 13449 12296 13469 13471
subst 12299 13449 12 13466 13472
mp 13461 13463 13473
mp 39 1345 13474
intro 13475
intro 13476
gen 13477
mp 13453 13460 13478
gen 13479
gen 13480
mp 44 13448 13481
intro 13482
+ 128 21
= 13484 0
+ 922 8
= 13486 0
+ 6489 0
+ 6490 0
+ 20 129
= 13489 13490
spec 12425 20 12426
spec 13491 0 13492
= 13486 16
spec 10241 8 10242
refl 22
law 13496
subst 13494 21 6489 13495 13497
subst 13487 13488 34 13493 13498
= 0 13486
+ 922 0
+ 128 28
= 13501 13502
= 10695 11870
all 13504
spec 26 20 1345
spec 13505 8 13506
spec 13503 0 13507
subst 13500 22 23 13508 13497
subst 13485 22 34 13499 13509
gen 13510
gen 13511
gen 13512
mp 38 13483 13513
intro 13514
+ 20 16
+ 151 20
= 0 13517
spec 13505 0 13506
spec 12424 8 13519
refl 29
law 13521
subst 13518 29 13516 13520 13522
= 13484 129
refl 23
law 13525
subst 13524 11 16 10666 13526
subst 13485 13516 29 13523 13527
subst 13487 23 29 13528 13508
gen 13529
gen 13530
gen 13531
mp 33 13515 13532
intro 13533
+ 21 209
+ 20 11933
= 13535 13536
imp 24 13537
all 13538
+ 11 1
+ 8 2
= 13540 13541
ind 24
+ 21 1
= 13544 0
= 21 28
= 0 3037
refl 2
law 13548
subst 13547 2 0 3176 13549
refl 11
law 13551
subst 13546 0 2 13550 13552
add0 11
law 13554
subst 13545 11 13541 13553 13555
mp 13542 13543 13556
+ 922 9
= 13558 0
s 22
s 13486
= 13561 0
s 23
s 13484
= 13564 0
+ 20 12
+ 128 11946
= 13567 129
refl 13566
law 13569
subst 13568 12 11933 11954 13570
= 0 13567
addS 20 11
law 13573
subst 13572 13566 13563 13574 13570
subst 13565 13566 13536 13571 13575
= 13561 209
refl 13560
law 13578
subst 13577 22 23 1345 13579
subst 13562 13563 13536 13576 13580
addS 21 0
law 13582
subst 13559 13560 13536 13581 13583
intro 13584
gen 13585
mp 13539 13557 13586
gen 13587
gen 13588
mp 27 13534 13589
intro 13590
+ 209 8
= 11933 13592
imp 17 13593
all 13594
= 2 5
ind 17
= 0 3031
refl 5
law 13599
subst 13598 5 0 6450 13600
subst 13006 0 5 13601 3176
mp 13596 13597 13602
s 16
+ 9 20
= 0 13605
spec 14 0 1345
spec 13 8 13607
refl 13592
law 13609
subst 13606 13592 13604 13608 13610
= 11946 209
refl 12
law 13613
subst 13612 11 16 1345 13614
subst 11947 13604 13592 13611 13615
subst 12227 12 13592 13616 11951
intro 13617
gen 13618
mp 13595 13603 13619
gen 13620
mp 19 13591 13621
intro 13622
+ 9 209
s 11933
= 13624 13625
imp 13 13626
all 13627
+ 209 1
= 13629 6472
ind 13
+ 9 1
= 13632 0
subst 12168 0 2 13550 12190
add0 209
law 13635
subst 13633 209 6472 13634 13636
mp 13630 13631 13637
+ 184 9
= 13639 0
s 10
s 12228
= 13642 0
s 12
s 11946
= 13645 209
refl 13644
law 13647
subst 13646 12 11933 11954 13648
= 13642 209
refl 13641
law 13651
subst 13650 10 12 1345 13652
subst 13643 13644 13625 13649 13653
addS 9 0
law 13655
subst 13640 13641 13625 13654 13656
intro 13657
gen 13658
mp 13628 13638 13659
gen 13660
mp 15 13623 13661
intro 13662
+ 1 209
= 13664 209
imp 6 13665
all 13666
ind 6
mp 2659 13668 3182
+ 1 9
= 13670 0
s 5
s 3031
= 13673 209
refl 13672
law 13675
subst 13674 5 0 1345 13676
addS 1 0
law 13678
subst 13671 13672 209 13677 13679
intro 13680
gen 13681
mp 13667 13669 13682
mp 7 13663 13683
intro 13684
gen 3176
mp 4 13685 13686"
open CloudAddKernel.ReplayBlock
theorem goalOk : allowed CloudAddKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take CloudAddKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take CloudAddKernel.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take CloudAddKernel.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take CloudAddKernel.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take CloudAddKernel.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take CloudAddKernel.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take CloudAddKernel.Theory.pa part5.rest 19
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take CloudAddKernel.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take CloudAddKernel.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done CloudAddKernel.Theory.pa target part8.rest := by decide +kernel
theorem verified : CloudAddKernel.accept CloudAddKernel.Theory.pa target certificate := 
  finish CloudAddKernel.Theory.pa target certificate goalOk
    (link CloudAddKernel.Theory.pa target (start certificate) 24 result0
    (link CloudAddKernel.Theory.pa target part0.rest 10 result1
    (link CloudAddKernel.Theory.pa target part1.rest 13 result2
    (link CloudAddKernel.Theory.pa target part2.rest 7 result3
    (link CloudAddKernel.Theory.pa target part3.rest 9 result4
    (link CloudAddKernel.Theory.pa target part4.rest 15 result5
    (link CloudAddKernel.Theory.pa target part5.rest 19 result6
    (link CloudAddKernel.Theory.pa target part6.rest 3 result7
    (link CloudAddKernel.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n0 + n1)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n2 + n3)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → (n12 = (Nat.succ 0))))) → (((((∀ n12 : Nat, (((n8 * n12) = n6) → False)) → False) → (((((∀ n12 : Nat, (((n8 * n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = (n9 * n7)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n9 * n7)) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n4 + n5))) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n4 + n5))) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = (n8 * n11)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1))) → False)) → False) → (((n0 = 0) → ((n1 = (Nat.succ 0)) → False)) → False))))) → False)) → False) :=
  CloudAddKernel.export_negative verified CloudAddKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n0 + n1))) → ((∃ n13 : Nat, ((n12 * n13) = n6)) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n2 + n3))) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (n12 = (Nat.succ 0))))) → (((∃ n12 : Nat, ((n8 * n12) = n6)) ∧ ((∃ n12 : Nat, ((n8 * n12) = n7)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n6)) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (∃ n13 : Nat, ((n12 * n13) = n8))))))) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = n8)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = n8)) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = (n9 * n7))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = (n9 * n7))) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n4 + n5)))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n9 * n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n4 + n5)))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n9 * n7)))) → (∃ n13 : Nat, ((n12 * n13) = (n8 * n11)))))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, ((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1)))) → ((n0 = 0) ∧ (n1 = (Nat.succ 0)))))))) :=
  CloudAddKernel.export_correct verified CloudAddKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end CloudAddReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace CloudAddReplay
open CloudAddKernel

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

end CloudAddReplay
