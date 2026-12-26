-- Self-contained KummerValKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace KummerValKernel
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

end KummerValKernel



namespace KummerValKernel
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

end KummerValKernel



namespace KummerValKernel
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

end KummerValKernel



namespace KummerValKernel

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

end KummerValKernel



namespace KummerValKernel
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

end KummerValKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace KummerValKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``KummerValKernel.Term.var
  | "z" => some ``KummerValKernel.Term.zero
  | "s" => some ``KummerValKernel.Term.succ
  | "+" => some ``KummerValKernel.Term.add
  | "*" => some ``KummerValKernel.Term.mul
  | "bot" => some ``KummerValKernel.Form.bot
  | "=" => some ``KummerValKernel.Form.eq
  | "in" => some ``KummerValKernel.Form.mem
  | "imp" => some ``KummerValKernel.Form.imp
  | "all" => some ``KummerValKernel.Form.allN
  | "allS" => some ``KummerValKernel.Form.allS
  | "refl" => some ``KummerValKernel.Law.refl
  | "inj" => some ``KummerValKernel.Law.injective
  | "nz" => some ``KummerValKernel.Law.nonzero
  | "add0" => some ``KummerValKernel.Law.addZero
  | "addS" => some ``KummerValKernel.Law.addSucc
  | "mul0" => some ``KummerValKernel.Law.mulZero
  | "mulS" => some ``KummerValKernel.Law.mulSucc
  | "?" => some ``KummerValKernel.Proof.hole
  | "hyp" => some ``KummerValKernel.Proof.hyp
  | "law" => some ``KummerValKernel.Proof.law
  | "intro" => some ``KummerValKernel.Proof.intro
  | "mp" => some ``KummerValKernel.Proof.app
  | "dne" => some ``KummerValKernel.Proof.dne
  | "gen" => some ``KummerValKernel.Proof.genN
  | "genS" => some ``KummerValKernel.Proof.genS
  | "spec" => some ``KummerValKernel.Proof.specN
  | "specS" => some ``KummerValKernel.Proof.specS
  | "subst" => some ``KummerValKernel.Proof.subst
  | "ind" => some ``KummerValKernel.Proof.ind
  | "comp" => some ``KummerValKernel.Proof.comp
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

end KummerValKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace KummerValKernel.ReplayBlock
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

end KummerValKernel.ReplayBlock


namespace KummerValReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : KummerValKernel.Form :=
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
= 11 0
imp 27 7
= 3 0
imp 29 7
v n7
+ 31 3
= 32 1
imp 33 7
all 34
imp 35 7
= 5 0
imp 36 37
v n5
* 39 13
= 40 0
imp 41 37
* 1 11
s 43
= 4 44
imp 45 7
all 46
imp 47 7
v n2
* 3 44
+ 50 1
= 49 51
imp 52 7
all 53
imp 54 7
imp 55 7
imp 48 56
imp 57 7
s 49
+ 59 3
v n9
= 60 61
imp 62 7
all 63
imp 64 7
s 11
+ 66 3
* 59 5
s 68
= 67 69
imp 70 7
all 71
imp 72 7
* 3 69
+ 74 11
= 13 75
imp 76 7
all 77
imp 78 7
imp 79 7
imp 73 80
imp 81 7
v n12
* 11 83
s 84
+ 85 3
s 59
* 87 5
s 88
= 86 89
imp 90 7
all 91
imp 92 7
* 3 89
+ 94 84
= 13 95
imp 96 7
all 97
imp 98 7
imp 99 7
imp 93 100
imp 101 7
imp 82 102
imp 65 103
all 104
all 105
s 5
+ 107 3
s 31
* 109 11
s 110
= 108 111
imp 112 7
all 113
imp 114 7
* 3 111
+ 116 5
= 49 117
imp 118 7
all 119
imp 120 7
imp 121 7
imp 115 122
imp 123 7
imp 124 7
imp 106 125
imp 126 7
imp 127 7
imp 58 128
imp 129 7
imp 130 7
all 131
imp 132 7
imp 133 7
all 134
imp 135 7
* 3 11
v n6
* 138 39
= 137 139
imp 140 7
imp 136 141
imp 142 7
imp 143 7
all 144
imp 145 7
= 4 31
imp 147 7
all 148
imp 149 7
imp 41 7
* 31 3
= 152 11
imp 153 7
all 154
imp 155 7
imp 156 7
imp 151 157
imp 150 158
imp 159 7
imp 146 160
imp 161 7
imp 162 7
imp 42 163
imp 164 7
imp 165 7
imp 38 166
imp 167 7
imp 168 7
all 169
imp 170 7
= 49 0
imp 36 172
= 39 0
imp 174 172
v n8
= 60 176
imp 177 7
all 178
imp 179 7
imp 180 103
all 181
all 182
s 138
* 184 11
s 185
= 108 186
imp 187 7
all 188
imp 189 7
* 3 186
+ 191 5
= 49 192
imp 193 7
all 194
imp 195 7
imp 196 7
imp 190 197
imp 198 7
imp 199 7
imp 183 200
imp 201 7
imp 202 7
imp 58 203
imp 204 7
imp 205 7
all 206
imp 207 7
imp 208 7
all 209
imp 210 7
= 137 138
imp 212 7
imp 211 213
imp 214 7
imp 215 7
all 216
imp 217 7
imp 174 7
imp 219 157
imp 150 220
imp 221 7
imp 218 222
imp 223 7
imp 224 7
imp 175 225
imp 226 7
imp 227 7
imp 173 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 36 27
= 13 0
imp 235 27
= 60 31
imp 237 7
all 238
imp 239 7
imp 240 103
all 241
all 242
s 39
* 244 11
s 245
= 108 246
imp 247 7
all 248
imp 249 7
* 3 246
+ 251 5
= 49 252
imp 253 7
all 254
imp 255 7
imp 256 7
imp 250 257
imp 258 7
imp 259 7
imp 243 260
imp 261 7
imp 262 7
imp 58 263
imp 264 7
imp 265 7
all 266
imp 267 7
imp 268 7
all 269
imp 270 7
= 137 39
imp 272 7
imp 271 273
imp 274 7
imp 275 7
all 276
imp 277 7
imp 235 7
imp 279 157
imp 150 280
imp 281 7
imp 278 282
imp 283 7
imp 284 7
imp 236 285
imp 286 7
imp 287 7
imp 234 288
imp 289 7
imp 290 7
all 291
imp 292 7
+ 11 3
= 49 294
imp 293 295
imp 233 296
imp 171 297
all 298
all 299
all 300
imp 30 301
imp 28 302
imp 26 303
all 304
all 305
all 306"
noncomputable def certificate : KummerValKernel.Proof :=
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
imp 1609 89
all 1619
imp 1620 89
= 1 17
imp 1621 1622
all 1623
imp 1444 1624
all 1625
all 1626
all 1627
all 1628
imp 231 89
all 1630
imp 1631 89
imp 1632 206
all 1633
imp 371 371
imp 102 1635
all 1636
imp 1637 89
imp 92 1638
imp 1639 89
imp 1640 89
imp 102 1641
imp 1642 89
all 1643
+ 69 1
= 1645 127
imp 1646 89
imp 510 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 332 1655
all 1656
all 1657
= 1 127
imp 1233 1659
+ 341 5
= 1661 142
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 510 1666
imp 1667 89
imp 580 1668
imp 1669 89
imp 1660 1670
imp 1671 89
imp 1649 1672
all 1673
all 1674
all 1675
all 1676
imp 1415 1622
+ 70 5
= 1679 127
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 466 1684
imp 1685 89
imp 328 1686
imp 1687 89
imp 1678 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
all 1693
all 1694
imp 503 371
imp 584 1696
all 1697
imp 1698 89
imp 371 1699
imp 1700 89
imp 1701 89
imp 503 1702
imp 1703 89
imp 584 371
imp 503 1705
all 1706
imp 1707 89
imp 503 1708
imp 1709 89
imp 1710 89
imp 371 1711
imp 1712 89
imp 1704 1713
all 1714
all 1715
all 1716
= 341 18
imp 1718 89
all 1719
imp 1720 89
imp 1721 931
imp 345 1722
all 1723
all 1724
all 1725
imp 1721 345
imp 931 1727
all 1728
all 1729
all 1730
+ 17 163
+ 0 341
= 1732 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 927
all 1741
all 1742
* 282 5
+ 142 1744
+ 127 1283
= 1745 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
+ 127 1744
+ 17 1283
= 1754 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 1745 1755
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1762 1769
imp 1753 1770
all 1771
all 1772
all 1773
all 1774
* 142 5
+ 127 1776
+ 17 1428
= 1777 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 17 1776
+ 127 1428
= 1786 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1785 1794
all 1795
all 1796
all 1797
= 1428 127
imp 1799 89
all 1800
imp 1801 89
imp 1785 1762
imp 1802 1803
all 1804
all 1805
all 1806
all 1807
imp 927 1740
all 1809
all 1810
imp 455 371
imp 584 1812
all 1813
imp 1814 89
imp 584 1815
imp 1816 89
imp 1817 89
imp 503 1818
imp 1819 89
imp 503 1812
all 1821
imp 1822 89
imp 584 1823
imp 1824 89
imp 1825 89
imp 371 1826
imp 1827 89
imp 1820 1828
imp 1753 1829
all 1830
all 1831
all 1832
all 1833
= 7 142
imp 1835 89
all 1836
imp 1837 89
+ 436 1
= 1839 142
imp 1840 89
imp 1838 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 580 1846
imp 1847 89
imp 1417 1848
imp 1849 89
imp 1649 1850
all 1851
all 1852
all 1853
all 1854
imp 1415 206
imp 328 1652
imp 1857 89
imp 1856 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
all 1863
all 1864
= 752 282
imp 1866 89
all 1867
imp 1868 89
* 142 127
+ 1870 17
= 1871 282
imp 1872 89
imp 1869 1873
imp 1874 89
= 7 282
imp 1876 89
all 1877
imp 1878 89
+ 1776 1
= 1880 282
imp 1881 89
imp 1879 1882
imp 1883 89
= 17 1
imp 1885 89
imp 1610 1886
imp 1887 89
imp 1884 1888
imp 1875 1889
all 1890
all 1891
all 1892
all 1893
all 1894
all 1895
imp 1672 1649
imp 1850 1897
imp 580 1898
all 1899
all 1900
all 1901
all 1902
imp 1672 1646
imp 1850 1904
all 1905
all 1906
all 1907
all 1908
+ 142 341
= 1732 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1690 1917
all 1918
all 1919
all 1920
= 5 17
imp 1350 1922
= 184 142
imp 1924 89
all 1925
imp 1926 89
+ 1428 17
= 1928 127
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 447 1935
imp 1936 89
imp 1923 1937
imp 1938 89
imp 455 1705
all 1940
imp 1941 89
imp 503 1942
imp 1943 89
imp 1944 89
imp 584 1945
imp 1946 89
imp 1828 1947
imp 1939 1948
all 1949
all 1950
all 1951
all 1952
imp 1704 89
all 1954
imp 1955 89
imp 462 1956
all 1957
all 1958
all 1959
all 1956
all 1961
imp 927 1239
all 1963
all 1964
all 1965
= 341 282
imp 1967 89
all 1968
imp 1969 89
= 341 142
imp 1971 89
all 1972
imp 1973 89
= 59 599
imp 1975 89
all 1976
imp 1977 89
imp 455 584
imp 1978 1979
all 1980
imp 1981 89
imp 1974 1982
imp 1983 89
imp 1984 89
imp 1970 1985
imp 1986 89
* 17 282
= 59 1988
imp 1989 89
all 1990
imp 1991 89
* 17 142
= 59 1993
imp 1994 89
all 1995
imp 1996 89
* 17 127
= 59 1998
imp 1999 89
all 2000
imp 2001 89
imp 1997 2002
imp 1992 2003
imp 1987 2004
all 2005
all 2006
all 2007
all 2008
all 2009
imp 119 927
all 2011
all 2012
imp 371 980
imp 503 2014
all 2015
= 55 17
imp 2017 89
all 2018
imp 2019 89
= 59 51
imp 2021 89
all 2022
imp 2023 89
imp 371 2024
imp 503 2025
all 2026
imp 2027 89
imp 97 2028
imp 2029 89
imp 2030 89
imp 2020 2031
imp 2032 89
imp 2016 2033
all 2034
all 2035
imp 503 980
imp 371 2037
all 2038
= 59 436
imp 2040 89
all 2041
imp 2042 89
imp 2043 503
imp 503 2043
imp 2045 89
imp 2044 2046
imp 2047 89
imp 2039 2048
all 2049
all 2050
all 2051
imp 584 980
imp 371 2053
all 2054
imp 2043 371
imp 371 2043
imp 2057 89
imp 2056 2058
imp 2059 89
imp 2055 2060
all 2061
all 2062
all 2063
imp 980 89
imp 2065 1659
imp 584 2066
all 2067
imp 2068 89
imp 1480 2069
imp 2070 89
imp 345 89
imp 349 89
imp 1482 2073
imp 2072 2074
imp 2071 2075
all 2076
all 2077
all 2078
= 247 606
imp 2080 89
all 2081
imp 2082 89
= 59 777
imp 2084 89
all 2085
imp 2086 89
= 1 606
imp 2065 2088
imp 2087 2089
all 2090
imp 2091 89
imp 2083 2092
imp 2093 89
= 282 0
imp 2095 89
+ 606 1
= 2097 51
imp 2098 89
all 2099
imp 2100 89
imp 2101 1350
imp 2095 1350
v n12
* 5 2104
s 2105
+ 2106 1
= 2107 288
imp 2108 89
all 2109
imp 2110 89
+ 293 2105
= 142 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 281 2119
imp 1292 2120
all 2121
all 2122
imp 2123 1312
imp 2124 89
imp 2125 89
imp 262 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
= 1379 599
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
* 606 1
= 2142 17
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2096 2147
imp 2083 2148
imp 2149 89
imp 2141 2150
imp 2151 89
imp 2152 89
imp 2103 2153
imp 2154 89
imp 2155 89
imp 2102 2156
imp 2157 89
imp 2101 1233
imp 1509 1233
imp 1180 2120
all 2161
all 2162
imp 2163 1367
imp 2164 89
imp 2165 89
imp 262 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 1588
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 2142 5
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 1553 2184
imp 2083 2185
imp 2186 89
imp 2179 2187
imp 2188 89
imp 2189 89
imp 2160 2190
imp 2191 89
imp 2192 89
imp 2159 2193
imp 2194 89
+ 127 17
= 2196 0
imp 2101 2197
* 282 142
= 2199 0
imp 2200 2197
+ 810 777
= 184 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 2120
all 2207
all 2208
+ 606 599
s 2210
* 2211 5
s 2212
= 752 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 127
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
imp 2226 89
imp 2209 2227
imp 2228 89
imp 2229 89
imp 262 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
* 1 69
* 599 282
= 2239 2240
imp 2241 89
imp 2238 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2200 89
= 2142 69
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2248 2253
imp 2083 2254
imp 2255 89
imp 2247 2256
imp 2257 89
imp 2258 89
imp 2201 2259
imp 2260 89
imp 2261 89
imp 2198 2262
imp 2263 89
imp 2195 2264
imp 2158 2265
imp 1553 2266
imp 2096 2267
imp 2094 2268
all 2269
all 2270
all 2271
all 2272
all 2273
all 2274
all 2275
imp 2095 1233
= 64 599
imp 2278 89
imp 2174 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2096 2184
imp 2083 2285
imp 2286 89
imp 2284 2287
imp 2288 89
imp 2289 89
imp 2277 2290
imp 2291 89
imp 2292 89
imp 2159 2293
imp 2294 89
imp 2295 89
all 2296
hyp
= 127 18
+ 777 1
= 2300 51
imp 2301 89
all 2302
imp 2303 89
imp 2304 1233
v n13
* 5 2306
s 2307
+ 2308 1
= 2309 288
imp 2310 89
all 2311
imp 2312 89
+ 293 2307
= 142 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 281 2321
imp 1180 2322
all 2323
all 2324
imp 2325 1367
imp 2326 89
imp 2327 89
imp 262 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 2279
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
= 247 777
imp 2342 89
all 2343
imp 2344 89
* 777 1
= 2346 5
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2096 2351
imp 2345 2352
imp 2353 89
imp 2341 2354
imp 2355 89
imp 2356 89
imp 2277 2357
imp 2358 89
imp 2359 89
imp 2305 2360
imp 2361 89
imp 2362 89
all 2363
= 142 2196
+ 810 1
= 2366 51
imp 2367 89
all 2368
imp 2369 89
imp 2370 2095
* 606 599
= 2372 0
imp 2373 2095
= 184 1511
imp 2375 89
all 2376
imp 2377 89
v n14
* 5 2379
s 2380
+ 2381 1
= 2382 288
imp 2383 89
all 2384
imp 2385 89
+ 293 2380
= 142 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2386 2392
imp 2393 89
imp 281 2394
imp 2378 2395
all 2396
all 2397
s 810
* 2399 5
s 2400
= 752 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 127
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
imp 2398 2415
imp 2416 89
imp 2417 89
imp 262 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
* 777 606
= 64 2427
imp 2428 89
imp 2426 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
= 247 810
imp 2435 89
all 2436
imp 2437 89
imp 2373 89
* 810 1
= 2440 5
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2439 2445
imp 2438 2446
imp 2447 89
imp 2434 2448
imp 2449 89
imp 2450 89
imp 2374 2451
imp 2452 89
imp 2453 89
imp 2371 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
+ 1249 1
= 2460 51
imp 2461 89
all 2462
imp 2463 89
imp 2464 1415
= 2427 0
imp 2466 1415
v n15
* 5 2468
s 2469
+ 2470 1
= 2471 288
imp 2472 89
all 2473
imp 2474 89
+ 293 2469
= 142 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 281 2483
imp 1011 2484
all 2485
all 2486
imp 2487 1046
imp 2488 89
imp 2489 89
imp 262 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
* 810 777
= 64 2499
imp 2500 89
imp 2498 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
= 247 1249
imp 2507 89
all 2508
imp 2509 89
imp 2466 89
* 1249 1
= 2512 5
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2511 2517
imp 2510 2518
imp 2519 89
imp 2506 2520
imp 2521 89
imp 2522 89
imp 2467 2523
imp 2524 89
imp 2525 89
imp 2465 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
+ 142 127
= 1 2532
imp 2531 2533
imp 2304 2197
= 2240 0
imp 2536 2197
imp 2206 2322
all 2538
all 2539
imp 2540 2227
imp 2541 89
imp 2542 89
imp 262 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
= 2239 2372
imp 2552 89
imp 2551 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2536 89
= 2346 69
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2559 2564
imp 2345 2565
imp 2566 89
imp 2558 2567
imp 2568 89
imp 2569 89
imp 2537 2570
imp 2571 89
imp 2572 89
imp 2535 2573
imp 2574 89
= 2532 0
imp 2370 2576
imp 2373 2576
+ 1249 810
= 184 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 2395
all 2584
all 2585
+ 777 606
s 2587
* 2588 5
s 2589
= 752 2590
imp 2591 89
all 2592
imp 2593 89
* 1 2590
+ 2595 127
= 17 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2594 2601
imp 2602 89
imp 2603 89
imp 2586 2604
imp 2605 89
imp 2606 89
imp 262 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 2429
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 2448
imp 2621 89
imp 2622 89
imp 2578 2623
imp 2624 89
imp 2625 89
imp 2577 2626
imp 2627 89
+ 1511 1
= 2629 51
imp 2630 89
all 2631
imp 2632 89
imp 2633 1415
= 2499 0
imp 2635 1415
v n16
* 5 2637
s 2638
+ 2639 1
= 2640 288
imp 2641 89
all 2642
imp 2643 89
+ 293 2638
= 142 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2644 2650
imp 2651 89
imp 281 2652
imp 1011 2653
all 2654
all 2655
imp 2656 1046
imp 2657 89
imp 2658 89
imp 262 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
* 1249 810
= 64 2668
imp 2669 89
imp 2667 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
= 247 1511
imp 2676 89
all 2677
imp 2678 89
imp 2635 89
* 1511 1
= 2681 5
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2680 2686
imp 2679 2687
imp 2688 89
imp 2675 2689
imp 2690 89
imp 2691 89
imp 2636 2692
imp 2693 89
imp 2694 89
imp 2634 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
+ 282 142
= 1 2701
imp 2700 2702
all 2703
imp 2628 2704
+ 2104 1
= 2706 51
imp 2707 89
all 2708
imp 2709 89
imp 2710 1415
= 2668 0
imp 2712 1415
v n17
* 5 2714
s 2715
+ 2716 1
= 2717 288
imp 2718 89
all 2719
imp 2720 89
+ 293 2715
= 142 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 281 2729
imp 1011 2730
all 2731
all 2732
imp 2733 1046
imp 2734 89
imp 2735 89
imp 262 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
* 1511 1249
= 64 2745
imp 2746 89
imp 2744 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
= 247 2104
imp 2753 89
all 2754
imp 2755 89
imp 2712 89
* 2104 1
= 2758 5
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2757 2763
imp 2756 2764
imp 2765 89
imp 2752 2766
imp 2767 89
imp 2768 89
imp 2713 2769
imp 2770 89
imp 2771 89
imp 2711 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 1622
all 2778
imp 2528 2779
all 2780
imp 2667 1418
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 1234 2686
imp 2679 2787
imp 2788 89
imp 2786 2789
imp 2790 89
imp 2791 89
imp 1417 2792
imp 2793 89
imp 2794 89
imp 2634 2795
imp 2796 89
+ 2306 1
= 2798 51
imp 2799 89
all 2800
imp 2801 89
imp 2802 1415
v n18
* 5 2804
s 2805
+ 2806 1
= 2807 288
imp 2808 89
all 2809
imp 2810 89
+ 293 2805
= 142 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
imp 281 2819
imp 1011 2820
all 2821
all 2822
imp 2823 1046
imp 2824 89
imp 2825 89
imp 262 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 1588
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
= 247 2306
imp 2840 89
all 2841
imp 2842 89
* 2306 1
= 2844 5
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 1553 2849
imp 2843 2850
imp 2851 89
imp 2839 2852
imp 2853 89
imp 2854 89
imp 1572 2855
imp 2856 89
imp 2857 89
imp 2803 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 1622
all 2864
imp 2797 2865
all 2866
all 2867
spec 1628 606 2298
spec 2868 2240 2869
spec 2781 2196 2870
spec 2705 59 2871
imp 2304 1350
= 599 0
imp 2874 1350
imp 1292 2322
all 2876
all 2877
imp 2878 1312
imp 2879 89
imp 2880 89
imp 262 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
= 1379 606
imp 2890 89
imp 2889 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2874 89
= 2346 17
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2897 2902
imp 2345 2903
imp 2904 89
imp 2896 2905
imp 2906 89
imp 2907 89
imp 2875 2908
imp 2909 89
imp 2910 89
imp 2873 2911
imp 2912 89
= 59 810
imp 2914 89
all 2915
imp 2916 89
= 1 777
imp 2065 2918
imp 2917 2919
all 2920
imp 2921 89
imp 2345 2922
imp 2923 89
= 59 1249
imp 2925 89
all 2926
imp 2927 89
= 1 810
imp 2065 2929
imp 2928 2930
all 2931
imp 2932 89
imp 2438 2933
imp 2934 89
= 606 0
imp 2936 89
imp 2370 1509
imp 2936 1509
= 184 1249
imp 2940 89
all 2941
imp 2942 89
imp 2943 2395
all 2944
all 2945
s 777
* 2947 5
s 2948
= 752 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 127
= 17 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
imp 2962 89
imp 2946 2963
imp 2964 89
imp 2965 89
imp 262 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
= 1058 777
imp 2975 89
imp 2974 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
= 2440 127
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2937 2986
imp 2438 2987
imp 2988 89
imp 2981 2989
imp 2990 89
imp 2991 89
imp 2939 2992
imp 2993 89
imp 2994 89
imp 2938 2995
imp 2996 89
imp 2370 1350
imp 1292 2395
all 2999
all 3000
imp 3001 1312
imp 3002 89
imp 3003 89
imp 262 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
= 64 606
imp 3013 89
imp 3012 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 2897 2445
imp 2438 3020
imp 3021 89
imp 3019 3022
imp 3023 89
imp 3024 89
imp 2875 3025
imp 3026 89
imp 3027 89
imp 2998 3028
imp 3029 89
* 1 163
= 3031 2427
imp 3032 89
imp 2615 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
= 2440 163
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 2439 3043
imp 2438 3044
imp 3045 89
imp 3038 3046
imp 3047 89
imp 3048 89
imp 2578 3049
imp 3050 89
imp 3051 89
imp 2577 3052
imp 3053 89
imp 3030 3054
imp 2997 3055
imp 2897 3056
imp 2937 3057
imp 2935 3058
= 59 1511
imp 3060 89
all 3061
imp 3062 89
= 1 1249
imp 2065 3064
imp 3063 3065
all 3066
imp 3067 89
imp 2510 3068
imp 3069 89
= 777 0
imp 3071 89
imp 2464 2095
imp 3071 2095
imp 2378 2484
all 3075
all 3076
imp 3077 2415
imp 3078 89
imp 3079 89
imp 262 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
= 1379 810
imp 3089 89
imp 3088 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
= 2512 17
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3072 3100
imp 2510 3101
imp 3102 89
imp 3095 3103
imp 3104 89
imp 3105 89
imp 3074 3106
imp 3107 89
imp 3108 89
imp 3073 3109
imp 3110 89
imp 2464 1509
imp 2943 2484
all 3113
all 3114
imp 3115 2963
imp 3116 89
imp 3117 89
imp 262 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
= 64 777
imp 3127 89
imp 3126 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 2937 2517
imp 2510 3134
imp 3135 89
imp 3133 3136
imp 3137 89
imp 3138 89
imp 2939 3139
imp 3140 89
imp 3141 89
imp 3112 3142
imp 3143 89
= 2701 0
imp 2464 3145
imp 2466 3145
+ 1511 1249
= 184 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 2484
all 3153
all 3154
s 2202
* 3156 5
s 3157
= 752 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 127
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 89
imp 3155 3172
imp 3173 89
imp 3174 89
imp 262 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
= 2239 2499
imp 3184 89
imp 3183 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
= 2512 69
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 2511 3195
imp 2510 3196
imp 3197 89
imp 3190 3198
imp 3199 89
imp 3200 89
imp 3147 3201
imp 3202 89
imp 3203 89
imp 3146 3204
imp 3205 89
imp 3144 3206
imp 3111 3207
imp 2937 3208
imp 3072 3209
imp 3070 3210
all 3211
= 59 2104
imp 3213 89
all 3214
imp 3215 89
= 1 1511
imp 2065 3217
imp 3216 3218
all 3219
imp 3220 89
imp 2679 3221
imp 3222 89
= 810 0
imp 3224 89
imp 2633 2874
imp 3224 2874
= 184 2104
imp 3228 89
all 3229
imp 3230 89
imp 3231 2653
all 3232
all 3233
s 1249
* 3235 5
s 3236
= 752 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 127
= 17 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
imp 3250 89
imp 3234 3251
imp 3252 89
imp 3253 89
imp 262 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
= 1379 1249
imp 3263 89
imp 3262 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
= 2681 17
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3225 3274
imp 2679 3275
imp 3276 89
imp 3269 3277
imp 3278 89
imp 3279 89
imp 3227 3280
imp 3281 89
imp 3282 89
imp 3226 3283
imp 3284 89
imp 2633 1233
imp 3071 1233
imp 1180 2653
all 3288
all 3289
imp 3290 1367
imp 3291 89
imp 3292 89
imp 262 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
= 64 810
imp 3302 89
imp 3301 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3072 2686
imp 2679 3309
imp 3310 89
imp 3308 3311
imp 3312 89
imp 3313 89
imp 3287 3314
imp 3315 89
imp 3316 89
imp 3286 3317
imp 3318 89
+ 599 17
= 3320 0
imp 2633 3321
imp 2635 3321
+ 2104 777
= 184 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 2653
all 3329
all 3330
+ 1249 599
s 3332
* 3333 5
s 3334
= 752 3335
imp 3336 89
all 3337
imp 3338 89
* 1 3335
+ 3340 127
= 17 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3339 3346
imp 3347 89
imp 3348 89
imp 3331 3349
imp 3350 89
imp 3351 89
imp 262 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
= 2239 2668
imp 3361 89
imp 3360 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
= 2681 69
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 2680 3372
imp 2679 3373
imp 3374 89
imp 3367 3375
imp 3376 89
imp 3377 89
imp 3323 3378
imp 3379 89
imp 3380 89
imp 3322 3381
imp 3382 89
imp 3319 3383
imp 3285 3384
imp 3072 3385
imp 3225 3386
imp 3223 3387
all 3388
all 3389
= 59 2306
imp 3391 89
all 3392
imp 3393 89
= 1 2104
imp 2065 3395
imp 3394 3396
all 3397
imp 3398 89
imp 2756 3399
imp 3400 89
= 1249 0
imp 3402 89
imp 2710 1350
imp 3402 1350
imp 1292 2730
all 3406
all 3407
imp 3408 1312
imp 3409 89
imp 3410 89
imp 262 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
= 1379 1511
imp 3420 89
imp 3419 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
= 2758 17
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3403 3431
imp 2756 3432
imp 3433 89
imp 3426 3434
imp 3435 89
imp 3436 89
imp 3405 3437
imp 3438 89
imp 3439 89
imp 3404 3440
imp 3441 89
imp 2710 1233
imp 3224 1233
imp 1180 2730
all 3445
all 3446
imp 3447 1367
imp 3448 89
imp 3449 89
imp 262 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 64 1249
imp 3459 89
imp 3458 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3225 2763
imp 2756 3466
imp 3467 89
imp 3465 3468
imp 3469 89
imp 3470 89
imp 3444 3471
imp 3472 89
imp 3473 89
imp 3443 3474
imp 3475 89
imp 2710 2197
imp 2712 2197
imp 2206 2730
all 3479
all 3480
imp 3481 2227
imp 3482 89
imp 3483 89
imp 262 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
= 2239 2745
imp 3493 89
imp 3492 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
= 2758 69
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 2757 3504
imp 2756 3505
imp 3506 89
imp 3499 3507
imp 3508 89
imp 3509 89
imp 3478 3510
imp 3511 89
imp 3512 89
imp 3477 3513
imp 3514 89
imp 3476 3515
imp 3442 3516
imp 3225 3517
imp 3403 3518
imp 3401 3519
all 3520
all 3521
all 3522
= 59 2379
imp 3524 89
all 3525
imp 3526 89
= 1 2306
imp 2065 3528
imp 3527 3529
all 3530
imp 3531 89
imp 2843 3532
imp 3533 89
= 1511 0
imp 3535 89
imp 2802 1350
imp 3535 1350
imp 1292 2820
all 3539
all 3540
imp 3541 1312
imp 3542 89
imp 3543 89
imp 262 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
= 1379 2104
imp 3553 89
imp 3552 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
= 2844 17
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3536 3564
imp 2843 3565
imp 3566 89
imp 3559 3567
imp 3568 89
imp 3569 89
imp 3538 3570
imp 3571 89
imp 3572 89
imp 3537 3573
imp 3574 89
imp 2802 1233
imp 1180 2820
all 3577
all 3578
imp 3579 1367
imp 3580 89
imp 3581 89
imp 262 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 1588
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 2852
imp 3596 89
imp 3597 89
imp 2160 3598
imp 3599 89
imp 3600 89
imp 3576 3601
imp 3602 89
imp 2802 2197
* 1511 142
= 3605 0
imp 3606 2197
imp 2206 2820
all 3608
all 3609
imp 3610 2227
imp 3611 89
imp 3612 89
imp 262 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
* 2104 282
= 2239 3622
imp 3623 89
imp 3621 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3606 89
= 2844 69
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3630 3635
imp 2843 3636
imp 3637 89
imp 3629 3638
imp 3639 89
imp 3640 89
imp 3607 3641
imp 3642 89
imp 3643 89
imp 3604 3644
imp 3645 89
imp 3603 3646
imp 3575 3647
imp 1553 3648
imp 3536 3649
imp 3534 3650
all 3651
all 3652
all 3653
all 3654
= 247 2379
imp 3656 89
all 3657
imp 3658 89
= 59 2468
imp 3660 89
all 3661
imp 3662 89
= 1 2379
imp 2065 3664
imp 3663 3665
all 3666
imp 3667 89
imp 3659 3668
imp 3669 89
+ 2379 1
= 3671 51
imp 3672 89
all 3673
imp 3674 89
imp 3675 1350
v n19
* 5 3677
s 3678
+ 3679 1
= 3680 288
imp 3681 89
all 3682
imp 3683 89
+ 293 3678
= 142 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3684 3690
imp 3691 89
imp 281 3692
imp 1292 3693
all 3694
all 3695
imp 3696 1312
imp 3697 89
imp 3698 89
imp 262 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 2136
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
* 2379 1
= 3713 17
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 2096 3718
imp 3659 3719
imp 3720 89
imp 3712 3721
imp 3722 89
imp 3723 89
imp 2103 3724
imp 3725 89
imp 3726 89
imp 3676 3727
imp 3728 89
imp 3675 1233
imp 1180 3693
all 3731
all 3732
imp 3733 1367
imp 3734 89
imp 3735 89
imp 262 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 1588
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
= 3713 5
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 1553 3754
imp 3659 3755
imp 3756 89
imp 3749 3757
imp 3758 89
imp 3759 89
imp 2160 3760
imp 3761 89
imp 3762 89
imp 3730 3763
imp 3764 89
imp 3675 2197
imp 2206 3693
all 3767
all 3768
imp 3769 2227
imp 3770 89
imp 3771 89
imp 262 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 2242
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
= 3713 69
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 2248 3790
imp 3659 3791
imp 3792 89
imp 3785 3793
imp 3794 89
imp 3795 89
imp 2201 3796
imp 3797 89
imp 3798 89
imp 3766 3799
imp 3800 89
imp 3765 3801
imp 3729 3802
imp 1553 3803
imp 2096 3804
imp 3670 3805
all 3806
all 3807
all 3808
all 3809
all 3810
spec 2275 606 2298
spec 3811 599 3812
spec 3655 282 3813
spec 3523 127 3814
spec 3390 17 3815
spec 3212 5 3816
spec 3059 1 3817
mp 2924 3818 2298
mp 2897 3819 2298
mp 2096 3820 2298
mp 2913 3821 2298
mp 2362 3822 2298
mp 2575 2872 3823
spec 2534 142 3824
mp 2459 3825 2298
mp 2365 2298 3826
intro 3827
gen 3828
mp 2364 2298 3829
intro 3830
dne 3831
mp 2299 2298 3832
intro 3833
gen 3834
mp 2297 2298 3835
intro 3836
dne 3837
intro 3838
intro 3839
intro 3840
gen 3841
gen 3842
gen 3843
intro 3844
intro 3845
intro 3846
gen 3847
gen 3848
gen 3849
intro 3850
imp 2304 2576
imp 2536 2576
imp 2583 2322
all 3854
all 3855
imp 3856 2604
imp 3857 89
imp 3858 89
imp 262 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
* 1 436
= 3868 2372
imp 3869 89
imp 3867 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
= 2346 436
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 2559 3880
imp 2345 3881
imp 3882 89
imp 3875 3883
imp 3884 89
imp 3885 89
imp 3853 3886
imp 3887 89
imp 3888 89
imp 3852 3889
imp 3890 89
imp 2889 2136
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 2096 2902
imp 2345 3897
imp 3898 89
imp 3896 3899
imp 3900 89
imp 3901 89
imp 2103 3902
imp 3903 89
imp 3904 89
imp 2873 3905
imp 3906 89
imp 2370 3145
imp 2373 3145
imp 3152 2395
all 3910
all 3911
imp 3912 3172
imp 3913 89
imp 3914 89
imp 262 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
* 1 1870
= 3924 2427
imp 3925 89
imp 3923 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
= 2440 1870
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 2439 3936
imp 2438 3937
imp 3938 89
imp 3931 3939
imp 3940 89
imp 3941 89
imp 3909 3942
imp 3943 89
imp 3944 89
imp 3908 3945
imp 3946 89
= 247 51
imp 3948 89
all 3949
imp 3950 89
spec 196 51 2298
= 2460 5
imp 3953 89
all 3954
imp 3955 89
= 247 5
imp 3957 89
all 3958
imp 3959 89
imp 3956 3960
imp 2510 3961
= 247 17
imp 3963 89
all 3964
imp 3965 89
imp 123 3960
imp 3966 3967
all 3968
spec 140 246 2298
spec 3969 777 3970
spec 3962 51 3971
mp 2438 2298 2298
intro 3973
intro 3974
mp 2934 2298 3975
intro 3976
dne 3977
mp 2438 3972 3978
mp 2370 3979 2298
mp 3951 3952 3980
intro 3981
dne 3982
intro 3983
mp 3908 2298 3984
= 0 2372
= 319 2427
imp 3987 89
all 3988
imp 3989 89
= 0 1
imp 3991 89
imp 332 3992
spec 204 0 2298
spec 3993 2372 3994
= 319 606
imp 3996 89
all 3997
imp 3998 89
= 319 777
imp 4000 89
all 4001
imp 4002 89
= 319 810
imp 4004 89
all 4005
imp 4006 89
* 810 5
= 319 4008
imp 4009 89
all 4010
imp 4011 89
imp 332 4012
imp 4007 4013
spec 339 606 2298
spec 4014 599 4015
= 0 606
imp 4017 89
= 2 777
imp 4019 89
all 4020
imp 4021 89
imp 3992 332
imp 112 4023
spec 225 0 2298
spec 4024 606 4025
spec 112 606 2298
mp 4022 4026 4027
refl 0
law 4029
subst 206 0 606 2298 4030
mp 2936 2298 4031
intro 4032
mp 4018 4028 4033
mp 4003 4016 4034
= 0 599
imp 4036 89
= 2 606
imp 4038 89
all 4039
imp 4040 89
spec 4024 599 4025
spec 112 599 2298
mp 4041 4042 4043
subst 206 0 599 2298 4030
mp 2874 2298 4045
intro 4046
mp 4037 4044 4047
mp 3999 4035 4048
mp 3990 3995 4049
= 1 2427
refl 2372
law 4052
subst 4051 2372 0 2298 4053
mp 3986 4050 4054
intro 4055
mp 2373 4056 2298
intro 4057
dne 4058
intro 4059
mp 3909 2298 4060
s 1870
+ 4062 1
= 4063 2590
imp 4064 89
all 4065
imp 4066 89
+ 2595 1870
= 17 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4067 4073
imp 4074 89
imp 4075 89
imp 3856 4076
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
* 59 436
= 4088 2372
imp 4089 89
imp 4087 4090
imp 4091 89
spec 3929 59 2298
= 1140 3158
imp 4094 89
all 4095
imp 4096 89
+ 3163 1138
= 17 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4097 4103
imp 4104 89
imp 4105 89
imp 3912 4106
imp 4107 89
imp 4108 89
imp 262 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 2974 4117
imp 770 2484
all 4119
all 4120
imp 4121 864
imp 4122 89
imp 4123 89
imp 262 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
+ 2104 599
= 184 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 2484
all 4138
all 4139
* 599 127
s 4141
+ 4142 1
+ 1249 142
s 4144
* 4145 5
s 4146
= 4143 4147
imp 4148 89
all 4149
imp 4150 89
* 1 4147
+ 4152 4141
= 17 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4151 4158
imp 4159 89
imp 4160 89
imp 4140 4161
imp 4162 89
imp 4163 89
imp 262 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4132 4172
all 4173
imp 2943 2322
all 4175
all 4176
= 649 2949
imp 4178 89
all 4179
imp 4180 89
+ 2954 142
= 17 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
imp 4189 89
imp 4177 4190
imp 4191 89
imp 4192 89
imp 262 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 770 2653
all 4202
all 4203
imp 4204 864
imp 4205 89
imp 4206 89
imp 262 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
+ 2306 599
= 184 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 2653
all 4221
all 4222
+ 1511 142
s 4224
* 4225 5
s 4226
= 1140 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 1138
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
imp 4240 89
imp 4223 4241
imp 4242 89
imp 4243 89
imp 262 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4215 4252
all 4253
all 4254
imp 2426 4255
imp 770 2730
all 4257
all 4258
imp 4259 864
imp 4260 89
imp 4261 89
imp 262 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 1134 2730
all 4271
all 4272
imp 4273 1158
imp 4274 89
imp 4275 89
imp 262 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4270 4284
all 4285
all 4286
imp 4132 4287
all 4288
spec 1175 777 2298
spec 4289 282 4290
spec 4256 5 4291
mp 4201 4292 2298
spec 4174 142 4293
spec 4118 1 4294
mp 2889 4295 2298
mp 4087 2298 4296
* 69 1870
= 4298 1
* 5 127
* 4300 1379
* 1993 4300
= 4302 1
* 606 1379
* 777 4300
= 4305 2346
refl 4304
law 4307
subst 4306 1379 599 2298 4308
* 1 4300
= 4302 4310
refl 4301
law 4312
subst 4311 4300 606 2298 4313
subst 4303 4304 2372 4309 4314
* 5 1998
* 1 4316
= 1 4302
* 1 1998
* 5 4319
* 127 142
* 5 4321
* 17 4322
= 4323 1
* 64 1998
* 5 17
* 4326 1
* 5 70
= 4327 4328
spec 86 1 2298
spec 85 5 4330
spec 4329 1998 4331
* 59 1998
* 69 4321
* 1 4321
= 4334 4335
= 70 1379
spec 66 5 2298
spec 4337 1 4338
refl 4333
law 4340
subst 4336 59 64 4339 4341
= 1 4334
* 163 1
* 127 59
= 4344 4345
all 4346
spec 86 5 2298
spec 4347 1 4348
spec 84 1998 4349
subst 4343 4333 4320 4350 4341
subst 4324 4333 4325 4342 4351
subst 4324 4325 4317 4332 4352
* 127 1379
* 5 4354
* 142 4300
* 17 4356
= 4357 70
= 4356 1
* 5 1870
= 4360 59
* 1 142
= 1428 4362
spec 66 127 2298
spec 4363 17 4364
refl 3868
law 4366
subst 4361 436 1998 4365 4367
* 1058 17
* 5 142
* 4370 1
* 5 1428
= 4371 4372
spec 85 127 4330
spec 4373 17 4374
* 341 17
* 1776 127
= 4377 1058
spec 4363 1 4364
refl 4376
law 4380
subst 4378 341 1058 4379 4381
= 1 4377
* 1776 1
* 142 59
= 4384 4385
* 1744 1
* 282 59
= 4387 4388
all 4389
spec 86 127 2298
spec 4390 1 4391
spec 4386 17 4392
subst 4383 4376 4354 4393 4381
subst 4359 4376 4369 4382 4394
subst 4359 4369 3868 4375 4395
subst 4359 3868 4319 4368 4396
refl 4355
law 4398
subst 4358 4354 4319 4397 4399
* 1993 1
* 17 1428
= 4401 4402
spec 4347 127 4348
spec 4403 1379 4404
subst 4303 4355 4320 4400 4405
subst 4303 4320 4317 4353 4406
subst 4318 4301 4317 4407 4313
* 64 436
* 4326 1870
= 4410 4327
refl 4409
law 4412
subst 4411 436 1998 4365 4413
= 4298 3924
refl 4088
law 4416
subst 4415 59 64 4339 4417
subst 4299 4409 4325 4414 4418
subst 4299 4325 4317 4332 4419
subst 4299 4317 4301 4408 4420
subst 4299 4301 2372 4315 4421
mp 4089 4297 4422
intro 4423
mp 4092 4093 4424
intro 4425
mp 3931 2298 4426
= 2440 142
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
= 2512 282
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
= 2512 1744
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 2517 4442
imp 4437 4443
imp 3070 4444
imp 2686 3372
imp 3274 4446
imp 3223 4447
all 4448
spec 2078 777 2298
spec 4449 127 4450
spec 4445 17 4451
mp 2935 4452 2298
imp 2936 2095
= 4362 777
imp 4455 89
imp 2426 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 2937 4432
imp 2438 4462
imp 4463 89
imp 4461 4464
imp 4465 89
imp 4466 89
imp 4454 4467
imp 4468 89
imp 4469 89
imp 2371 4470
imp 4471 89
imp 2464 2874
imp 3071 2874
imp 3231 2484
all 4475
all 4476
imp 4477 3251
imp 4478 89
imp 4479 89
imp 262 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 3303
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 3072 2517
imp 2510 4494
imp 4495 89
imp 4493 4496
imp 4497 89
imp 4498 89
imp 4474 4499
imp 4500 89
imp 4501 89
imp 4473 4502
imp 4503 89
imp 4504 4495
imp 3224 1415
imp 2667 3460
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 3225 2686
imp 2679 4512
imp 4513 89
imp 4511 4514
imp 4515 89
imp 4516 89
imp 4506 4517
imp 4518 89
imp 4519 89
imp 2634 4520
imp 4521 89
imp 4522 4513
all 4523
imp 2744 1418
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 1234 2763
imp 2756 4530
imp 4531 89
imp 4529 4532
imp 4533 89
imp 4534 89
imp 1417 4535
imp 4536 89
imp 4537 89
imp 2711 4538
imp 4539 89
imp 4540 4531
all 4541
all 4542
spec 1454 777 2298
spec 4543 606 4544
spec 4524 282 4545
spec 4505 127 4546
mp 4472 4547 2298
mp 2438 4548 3978
mp 2937 4549 2298
mp 4432 4453 4550
imp 2874 1509
= 1058 606
imp 4553 89
imp 2974 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 2897 2986
imp 2438 4560
imp 4561 89
imp 4559 4562
imp 4563 89
imp 4564 89
imp 4552 4565
imp 4566 89
imp 4567 89
imp 2938 4568
imp 4569 89
imp 3088 3128
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 3136
imp 4576 89
imp 4577 89
imp 4454 4578
imp 4579 89
imp 4580 89
imp 3073 4581
imp 4582 89
imp 4583 3135
imp 3071 1415
imp 2667 3303
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 3311
imp 4591 89
imp 4592 89
imp 4585 4593
imp 4594 89
imp 4595 89
imp 2634 4596
imp 4597 89
imp 4598 3310
all 4599
spec 4543 599 4544
spec 4600 142 4601
spec 4584 17 4602
mp 4570 4603 2298
mp 2438 4604 3978
mp 2897 4605 2298
mp 2986 4551 4606
intro 4607
intro 4608
mp 3938 4427 4609
intro 4610
mp 3941 4061 4611
intro 4612
mp 3944 3985 4613
intro 4614
intro 4615
mp 2135 2298 2298
intro 4617
intro 4618
mp 3892 2298 4619
intro 4620
dne 4621
mp 2135 4616 4622
intro 4623
mp 2889 2298 2298
intro 4625
intro 4626
mp 3892 2298 4627
intro 4628
dne 4629
mp 2889 4624 4630
intro 4631
mp 3893 4632 2298
mp 3947 2298 4633
intro 4634
gen 4635
mp 3895 2298 4636
intro 4637
dne 4638
intro 4639
mp 3898 2298 2298
intro 4641
intro 4642
mp 3900 2298 4643
intro 4644
dne 4645
mp 3898 4640 4646
intro 4647
mp 3896 2298 2298
intro 4649
intro 4650
mp 3900 2298 4651
intro 4652
dne 4653
mp 3896 4648 4654
intro 4655
mp 3901 2298 2298
intro 4657
intro 4658
mp 3903 2298 4659
intro 4660
dne 4661
mp 3901 4656 4662
intro 4663
mp 2103 2298 2298
intro 4665
intro 4666
mp 3903 2298 4667
intro 4668
dne 4669
mp 2103 4664 4670
intro 4671
mp 3904 2298 2298
intro 4673
intro 4674
mp 3906 2298 4675
intro 4676
dne 4677
mp 3904 4672 4678
intro 4679
mp 2873 2298 2298
intro 4681
intro 4682
mp 3906 2298 4683
intro 4684
dne 4685
mp 2873 4680 4686
intro 4687
mp 3907 4688 2298
intro 4689
mp 2137 2298 4619
intro 4691
dne 4692
mp 2135 4690 4693
intro 4694
mp 2134 2298 2298
intro 4696
intro 4697
mp 2137 2298 4698
intro 4699
dne 4700
mp 2134 4695 4701
intro 4702
mp 2138 4703 2298
mp 3891 2298 4704
intro 4705
gen 4706
mp 2140 2298 4707
intro 4708
dne 4709
intro 4710
mp 2149 2298 2298
intro 4712
intro 4713
mp 2151 2298 4714
intro 4715
dne 4716
mp 2149 4711 4717
intro 4718
mp 2141 2298 2298
intro 4720
intro 4721
mp 2151 2298 4722
intro 4723
dne 4724
mp 2141 4719 4725
intro 4726
mp 2152 2298 2298
intro 4728
intro 4729
mp 2154 2298 4730
intro 4731
dne 4732
mp 2152 4727 4733
intro 4734
mp 2154 2298 4667
intro 4736
dne 4737
mp 2103 4735 4738
intro 4739
mp 2155 2298 2298
intro 4741
intro 4742
mp 2157 2298 4743
intro 4744
dne 4745
mp 2155 4740 4746
intro 4747
mp 2102 2298 2298
intro 4749
intro 4750
mp 2157 2298 4751
intro 4752
dne 4753
mp 2102 4748 4754
intro 4755
mp 2158 4756 2298
intro 4757
intro 4758
intro 4759
intro 4760
intro 4761
gen 4762
gen 4763
gen 4764
gen 4765
gen 4766
gen 4767
gen 4768
mp 2276 3851 4769
intro 4770
imp 349 931
imp 931 349
imp 4773 89
imp 4772 4774
imp 584 2037
all 4776
imp 455 980
imp 371 4778
all 4779
= 59 161
imp 4781 89
all 4782
imp 4783 89
imp 4784 371
imp 371 4784
imp 4786 89
imp 4785 4787
imp 4788 89
imp 4780 4789
all 4790
spec 2063 5 2298
spec 4791 1 4792
spec 2061 17 4793
= 1 142
imp 2065 4795
imp 455 4796
all 4797
imp 4798 89
imp 1427 4799
mp 4798 2298 2298
intro 4801
intro 4802
mp 4800 2298 4803
intro 4804
dne 4805
spec 4797 1 4806
mp 584 4807 2298
mp 2065 4808 2298
subst 584 1 127 4809 2298
mp 1802 2298 4810
intro 4811
dne 4812
intro 4813
intro 4814
gen 4815
mp 4777 4794 4816
mp 4772 2298 2298
intro 4818
intro 4819
mp 4775 4817 4820
intro 4821
dne 4822
mp 349 4823 2298
mp 931 2298 4824
intro 4825
intro 4826
intro 4827
intro 4828
gen 4829
gen 4830
gen 4831
mp 2079 4771 4832
intro 4833
imp 2002 371
imp 371 2002
imp 4836 89
imp 4835 4837
= 59 4321
imp 4839 89
all 4840
imp 4841 89
imp 4842 503
imp 503 4842
imp 4844 89
imp 4843 4845
imp 4846 89
imp 4780 4847
imp 4784 584
imp 584 4784
imp 4850 89
imp 4849 4851
imp 4852 89
imp 2039 4853
all 4854
spec 2051 5 2298
spec 4855 17 4856
spec 4848 1 4857
mp 2055 4858 2298
mp 4835 2298 2298
intro 4860
intro 4861
mp 4838 4859 4862
intro 4863
dne 4864
= 341 1058
spec 66 17 2298
spec 4866 5 4867
subst 927 69 4326 4868 2298
mp 2002 4865 4869
intro 4870
mp 2056 2298 4871
= 1 436
refl 69
law 4874
subst 4873 69 4326 4868 4875
= 70 127
imp 4877 89
all 4878
imp 4879 89
= 70 163
imp 4881 89
all 4882
imp 4883 89
imp 4880 4884
spec 352 1 2298
spec 351 5 4886
spec 4885 17 4887
mp 371 4888 2298
subst 927 4326 69 4876 4889
intro 4890
mp 2057 4872 4891
intro 4892
intro 4893
gen 4894
gen 4895
gen 4896
mp 2064 4834 4897
intro 4898
* 17 51
spec 53 17 2298
= 59 163
imp 4902 89
all 4903
imp 4904 89
imp 503 2024
imp 371 4906
all 4907
imp 4908 89
imp 2020 4909
imp 4910 89
imp 4911 89
imp 97 4912
imp 4913 89
= 55 127
imp 4915 89
all 4916
imp 4917 89
imp 584 2024
imp 503 4919
all 4920
imp 4921 89
imp 4918 4922
imp 4923 89
imp 4924 89
imp 2020 4925
imp 4926 89
= 59 1870
imp 4928 89
all 4929
imp 4930 89
* 142 51
= 59 4932
imp 4933 89
all 4934
imp 4935 89
imp 4931 4936
imp 4784 4937
imp 4927 4938
= 55 142
imp 4940 89
all 4941
imp 4942 89
imp 455 2024
imp 584 4944
all 4945
imp 4946 89
imp 4943 4947
imp 4948 89
imp 4949 89
imp 4918 4950
imp 4951 89
= 59 4900
imp 4953 89
all 4954
imp 4955 89
imp 1997 4956
imp 2002 4957
imp 4952 4958
all 4959
imp 1978 584
imp 455 4961
all 4962
imp 4963 89
imp 1970 4964
imp 4965 89
imp 4966 89
imp 1974 4967
imp 4968 89
imp 1992 2002
imp 1997 4970
imp 4969 4971
all 4972
all 4973
spec 2009 1 2298
spec 2008 5 4975
spec 4974 51 4976
spec 4960 17 4977
spec 4939 1 4978
spec 2035 1 2298
spec 2034 5 4980
mp 2039 4981 2298
mp 4914 4979 4982
= 1379 70
spec 4903 17 2298
= 1 163
spec 4866 1 4867
refl 70
law 4988
subst 4986 70 1379 4987 4989
mp 4984 4985 4990
intro 4991
mp 4905 4983 4992
mp 2043 4993 2298
subst 927 4900 17 4901 4994
intro 4995
mp 2044 2298 4996
= 70 142
imp 4998 89
all 4999
imp 5000 89
= 70 1776
imp 5002 89
all 5003
imp 5004 89
imp 5001 5005
spec 351 17 4886
spec 5006 5 5007
mp 503 5008 2298
intro 5009
mp 2045 4997 5010
intro 5011
intro 5012
gen 5013
gen 5014
gen 5015
mp 2052 4899 5016
intro 5017
spec 97 5 2298
mp 2020 2298 5019
spec 97 1 2298
mp 97 2298 5021
spec 2012 1 2298
spec 2011 51 5023
spec 4776 1 2298
mp 503 5025 2298
mp 371 5026 2298
mp 980 5024 5027
intro 5028
intro 5029
gen 5030
mp 2027 5022 5031
intro 5032
mp 2030 5020 5033
intro 5034
intro 5035
gen 5036
gen 5037
mp 2036 5018 5038
intro 5039
spec 92 5 2298
subst 931 5 1 2298 5041
intro 5042
gen 5043
gen 5044
mp 2013 5040 5045
intro 5046
imp 1415 89
* 127 599
= 59 5049
imp 5050 89
all 5051
imp 5052 89
= 59 884
imp 5054 89
all 5055
imp 5056 89
* 142 606
= 59 5058
imp 5059 89
all 5060
imp 5061 89
* 142 599
= 59 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 371
imp 5062 5068
all 5069
imp 5070 89
imp 5057 5071
imp 5072 89
imp 5073 89
imp 5053 5074
imp 5075 89
imp 5076 89
all 5077
* 282 777
= 59 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 1696
all 5084
imp 5085 89
imp 371 5086
imp 5087 89
imp 5088 89
imp 5062 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
spec 1961 4370 2298
spec 5094 4300 5095
= 70 4321
imp 5097 89
all 5098
imp 5099 89
= 341 884
imp 5101 89
all 5102
imp 5103 89
= 341 5049
imp 5105 89
all 5106
imp 5107 89
mp 5073 2298 2298
intro 5109
intro 5110
mp 5075 2298 5111
intro 5112
dne 5113
mp 5070 2298 2298
intro 5115
intro 5116
mp 5072 5114 5117
intro 5118
dne 5119
spec 5069 17 5120
= 1988 1988
spec 5106 282 2298
refl 1988
law 5124
mp 5122 5123 5125
intro 5126
mp 5108 5121 5127
= 1993 1993
spec 5102 142 2298
refl 1993
law 5131
mp 5129 5130 5132
intro 5133
mp 5104 5128 5134
* 142 282
= 341 5136
imp 5137 89
all 5138
imp 5139 89
= 70 5136
imp 5141 89
all 5142
imp 5143 89
imp 931 1432
imp 1802 5145
imp 927 1287
imp 1391 5147
all 5148
spec 935 17 2298
spec 5149 5 5150
spec 5146 4321 5151
= 341 5063
imp 5153 89
all 5154
imp 5155 89
= 341 5058
imp 5157 89
all 5158
imp 5159 89
* 282 606
= 59 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 503
imp 5083 5166
= 70 5063
imp 5168 89
all 5169
imp 5170 89
all 5167
imp 5172 89
imp 5171 5173
= 70 5058
imp 5175 89
all 5176
imp 5177 89
imp 5174 89
imp 5179 89
imp 5178 5180
mp 5179 2298 2298
intro 5182
intro 5183
mp 5181 2298 5184
intro 5185
dne 5186
mp 5172 2298 2298
intro 5188
intro 5189
mp 5174 5187 5190
intro 5191
dne 5192
spec 5167 17 5193
mp 5160 5194 2298
mp 5156 5195 2298
mp 345 5152 5196
* 282 599
= 59 5198
imp 5199 89
all 5200
imp 5201 89
* 282 17
* 5203 1
= 5204 1744
imp 5205 89
all 5206
imp 5207 89
imp 927 5208
* 599 17
* 5210 1
* 599 5
= 5211 5212
imp 5213 89
all 5214
imp 5215 89
imp 927 5216
all 5217
spec 1965 127 2298
spec 5218 1 5219
spec 5209 142 5220
= 59 606
imp 5222 89
all 5223
imp 5224 89
imp 5225 1978
imp 2087 5226
= 1283 599
imp 5228 89
all 5229
imp 5230 89
all 5227
imp 5232 89
imp 5231 5233
= 1283 606
imp 5235 89
all 5236
imp 5237 89
imp 5234 89
imp 5239 89
imp 5238 5240
mp 5239 2298 2298
intro 5242
intro 5243
mp 5241 2298 5244
intro 5245
dne 5246
mp 5232 2298 2298
intro 5248
intro 5249
mp 5234 5247 5250
intro 5251
dne 5252
spec 5227 1 5253
= 4384 5058
imp 5255 89
all 5256
imp 5257 89
imp 5208 927
imp 1553 5259
imp 5216 927
imp 2096 5261
all 5262
spec 1243 127 2298
spec 5263 1 5264
spec 5260 599 5265
mp 1387 5266 2298
= 1 1776
refl 341
law 5269
subst 5268 341 5 2298 5270
mp 5178 2298 2298
intro 5272
intro 5273
mp 5181 2298 5274
intro 5275
dne 5276
subst 5083 5 341 5271 5277
mp 5258 5267 5278
mp 5225 5254 5279
= 4384 5063
imp 5281 89
all 5282
imp 5283 89
spec 5260 282 5265
mp 1387 5285 2298
mp 5171 2298 2298
intro 5287
intro 5288
mp 5174 5187 5289
intro 5290
dne 5291
subst 5165 5 341 5271 5292
mp 5284 5286 5293
mp 1978 5280 5294
mp 455 5221 5295
subst 5202 341 5 2298 5296
mp 5144 5197 5297
mp 5140 2298 5298
intro 5299
gen 5300
mp 930 5135 5301
intro 5302
dne 5303
mp 5100 2298 5304
intro 5305
gen 5306
mp 5078 5096 5307
intro 5308
dne 5309
mp 2002 2298 5310
intro 5311
= 1 1998
= 1058 0
refl 5
law 5315
subst 1622 5 0 2298 5316
spec 49 17 2298
subst 5314 0 5 5317 5318
refl 4326
law 5320
subst 5313 4326 0 5319 5321
spec 102 1 2298
subst 927 0 4326 5322 5323
mp 2002 2298 5324
intro 5325
mp 5048 5312 5326
intro 5327
dne 5328
intro 5329
intro 5330
intro 5331
gen 5332
gen 5333
gen 5334
gen 5335
gen 5336
mp 2010 5047 5337
intro 5338
* 1870 1
= 5340 161
imp 5341 89
all 5342
imp 5343 89
spec 5342 1 2298
* 1870 5
= 5346 1
* 127 70
* 142 163
= 5349 1428
refl 5348
law 5351
subst 5350 70 5 2298 5352
= 1 5349
= 5349 1
subst 5350 70 1379 4987 5352
subst 5355 4354 4319 4397 5356
subst 5354 5348 4319 5357 5352
* 1998 1
* 4321 5
= 5360 1
* 17 1058
* 127 4370
= 5363 1
* 1379 127
* 4300 1
* 5 341
= 5366 5367
spec 85 17 4330
spec 5368 127 5369
* 70 127
* 163 142
= 5372 4362
refl 5371
law 5374
subst 5373 70 1379 4987 5375
= 1 5372
all 4386
spec 86 17 2298
spec 5378 1 5379
spec 4346 127 5380
subst 5377 5371 5362 5381 5375
subst 5364 5371 5365 5376 5382
subst 5364 5365 4319 5370 5383
* 17 341
* 127 1776
= 5386 341
refl 5385
law 5388
subst 5387 341 1058 4379 5389
* 4321 1
* 127 1428
= 5391 5392
spec 5378 127 5379
spec 5393 1 5394
subst 5361 5385 5362 5390 5395
subst 5361 5362 4319 5384 5396
= 5346 64
refl 1235
law 5399
subst 5398 436 1998 4365 5400
subst 5347 5359 4319 5397 5401
subst 5347 4319 5348 5358 5402
subst 5347 5348 163 5353 5403
mp 1236 5345 5404
intro 5405
mp 5344 2298 5406
intro 5407
gen 5408
mp 926 2298 5409
intro 5410
dne 5411
intro 5412
gen 5413
gen 5414
gen 5415
mp 1966 5339 5416
intro 5417
= 25 17
imp 5419 89
all 5420
imp 5421 89
= 128 127
imp 5423 89
all 5424
imp 5425 89
imp 455 1696
all 5427
imp 5428 89
imp 371 5429
imp 5430 89
imp 5431 89
imp 584 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5426 5437
= 25 142
imp 5439 89
all 5440
imp 5441 89
imp 5442 1956
all 5443
spec 1959 5 2298
spec 5444 5 5445
spec 5438 1 5446
spec 107 5 2298
mp 5422 5447 5448
gen 5449
gen 5450
mp 1962 5418 5451
intro 5452
= 25 386
imp 5454 89
all 5455
imp 5456 89
imp 5457 1956
all 5458
all 5459
imp 1959 5460
all 5461
= 25 0
imp 5463 89
all 5464
imp 5465 89
imp 5466 1956
all 5467
all 5468
ind 1959
imp 503 1635
all 5471
imp 5472 89
imp 92 5473
imp 5474 89
imp 5475 89
imp 371 5476
imp 5477 89
spec 1954 1 2298
= 70 17
imp 5480 89
all 5481
imp 5482 89
imp 503 503
imp 371 5484
all 5485
imp 5486 89
imp 5483 5487
imp 5488 89
imp 5489 89
imp 927 5490
imp 5491 89
spec 1633 5 2298
mp 5466 5493 2298
subst 1622 5 0 5494 5316
spec 1643 1 2298
subst 5492 0 5 5495 5496
mp 5478 5479 5497
intro 5498
intro 5499
gen 5500
gen 5501
mp 5469 5470 5502
= 1 5
imp 1233 5504
= 1661 17
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 510 5510
imp 5511 89
imp 580 5512
imp 5513 89
imp 5505 5514
imp 5515 89
imp 5516 89
all 5517
spec 1694 1 2298
spec 1693 5 5519
imp 1947 89
all 5521
imp 5522 89
imp 1828 89
all 5524
= 25 282
imp 5526 89
all 5527
imp 5528 89
imp 5529 1956
= 25 599
imp 5531 89
all 5532
imp 5533 89
imp 5534 1956
all 5535
spec 5536 1 2298
spec 5530 17 5537
= 7 648
imp 5539 89
all 5540
imp 5541 89
spec 355 1 2298
spec 354 127 5543
= 128 648
imp 5545 89
all 5546
imp 5547 89
imp 722 201
imp 1927 5549
= 752 17
imp 5551 89
all 5552
imp 5553 89
= 752 5
imp 5555 89
all 5556
imp 5557 89
imp 123 5558
imp 5554 5559
all 5560
spec 140 208 2298
spec 5561 17 5562
spec 5550 386 5563
mp 5513 2298 2298
intro 5565
intro 5566
mp 5515 2298 5567
intro 5568
dne 5569
= 0 17
imp 5571 89
= 2 127
imp 5573 89
all 5574
imp 5575 89
spec 4024 17 4025
spec 112 17 2298
mp 5576 5577 5578
subst 206 0 17 2298 4030
mp 1233 2298 5580
intro 5581
mp 5572 5579 5582
mp 580 5570 5583
mp 510 2298 2298
intro 5585
intro 5586
mp 5511 5584 5587
intro 5588
dne 5589
mp 510 5564 5590
mp 5548 5591 2298
mp 5542 5544 5592
mp 451 5538 5593
imp 1978 1812
all 5595
imp 5596 89
imp 584 5597
imp 5598 89
imp 5599 89
imp 455 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
spec 5603 1 2298
= 17 127
imp 1509 5607
= 319 282
imp 5609 89
all 5610
imp 5611 89
+ 1283 127
= 5613 142
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 1869 5618
imp 5619 89
imp 5612 5620
imp 5621 89
imp 5608 5622
imp 5623 89
imp 1978 371
imp 584 5625
all 5626
imp 5627 89
imp 455 5628
imp 5629 89
imp 5630 89
imp 503 5631
imp 5632 89
imp 5633 5602
imp 5624 5634
= 5 142
imp 2095 5636
= 319 599
imp 5638 89
all 5639
imp 5640 89
+ 1554 17
= 5642 282
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 770 5647
imp 5648 89
imp 5641 5649
imp 5650 89
imp 5637 5651
imp 5652 89
imp 5225 371
imp 503 5654
all 5655
imp 5656 89
imp 1978 5657
imp 5658 89
imp 5659 89
imp 371 5660
imp 5661 89
imp 5225 5625
all 5663
imp 5664 89
imp 455 5665
imp 5666 89
imp 5667 89
imp 1978 5668
imp 5669 89
imp 5662 5670
imp 5653 5671
all 5672
imp 2874 1922
+ 2142 17
= 5675 127
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 1011 5680
imp 5681 89
imp 3999 5682
imp 5683 89
imp 5674 5684
imp 5685 89
imp 2087 371
imp 503 5687
all 5688
imp 5689 89
imp 5225 5690
imp 5691 89
imp 5692 89
imp 371 5693
imp 5694 89
imp 2087 1705
all 5696
imp 5697 89
imp 503 5698
imp 5699 89
imp 5700 89
imp 5225 5701
imp 5702 89
imp 5695 5703
imp 5686 5704
all 5705
all 5706
spec 1952 127 2298
spec 5707 17 5708
spec 5673 5 5709
spec 5635 1 5710
mp 1939 5711 2298
mp 1828 5712 2298
mp 1947 5606 5713
intro 5714
mp 5605 2298 5715
intro 5716
gen 5717
mp 5525 5594 5718
intro 5719
dne 5720
mp 5523 2298 5721
intro 5722
gen 5723
mp 5518 5520 5724
intro 5725
dne 5726
mp 1956 2298 5727
intro 5728
subst 5492 0 5 5317 5496
mp 5478 5479 5730
intro 5731
mp 1956 2298 5732
intro 5733
mp 5048 5729 5734
intro 5735
dne 5736
intro 5737
gen 5738
gen 5739
intro 5740
gen 5741
mp 5462 5503 5742
mp 1960 5453 5743
intro 5744
imp 455 5625
all 5746
imp 5747 89
imp 455 5748
imp 5749 89
imp 5750 89
imp 584 5751
imp 5752 89
imp 5753 5602
imp 1978 1696
all 5755
imp 5756 89
imp 371 5757
imp 5758 89
imp 5759 89
imp 455 5760
imp 5761 89
imp 503 5625
all 5763
imp 5764 89
imp 455 5765
imp 5766 89
imp 5767 89
imp 371 5768
imp 5769 89
imp 5762 5770
all 5771
spec 1716 17 2298
spec 5772 127 5773
spec 5754 1 5774
+ 142 1283
= 1754 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
+ 142 5212
+ 282 1554
= 5784 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5633 5753
imp 5792 5793
* 606 5
+ 282 5795
+ 127 2142
= 5796 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 455 5654
all 5805
imp 5806 89
imp 1978 5807
imp 5808 89
imp 5809 89
imp 584 5810
imp 5811 89
imp 5812 5662
imp 5804 5813
all 5814
* 777 5
+ 142 5816
+ 127 2346
= 5817 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 584 5687
all 5826
imp 5827 89
imp 5225 5828
imp 5829 89
imp 5830 89
imp 503 5831
imp 5832 89
imp 5833 5695
imp 5825 5834
all 5835
all 5836
spec 1833 127 2298
spec 5837 5 5838
spec 5815 17 5839
spec 5794 1 5840
imp 1509 1659
+ 1283 5
= 5843 142
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 1879 5848
imp 5849 89
imp 5612 5850
imp 5851 89
imp 5842 5852
imp 5853 89
+ 17 5212
= 5855 5785
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5854 5862
imp 1415 4795
= 1679 282
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 466 5869
imp 5870 89
imp 328 5871
imp 5872 89
imp 5864 5873
imp 5874 89
+ 599 341
= 1732 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5875 5883
all 5884
spec 1920 17 2298
spec 5885 127 5886
spec 5863 5 5887
mp 1939 5888 2298
mp 5783 5841 5889
mp 1828 5890 2298
mp 1820 5775 5891
intro 5892
intro 5893
gen 5894
gen 5895
gen 5896
gen 5897
mp 1953 5745 5898
intro 5899
imp 1233 206
+ 163 1
= 5902 142
imp 5903 89
imp 1838 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 580 5909
imp 5910 89
imp 5901 5911
imp 5912 89
imp 5913 89
all 5914
= 1645 282
imp 5916 89
imp 510 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 328 5922
imp 5923 89
imp 1856 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
spec 1864 17 2298
spec 5929 5 5930
+ 282 1428
= 1777 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
spec 5937 1 2298
+ 5 70
* 17 0
+ 127 5942
= 5941 5943
spec 1912 0 2298
= 1732 1
+ 163 17
= 5947 1
* 127 0
+ 142 5949
= 1 5950
= 5950 1
+ 127 0
add0 127
law 5954
= 5950 143
mul0 17
law 5957
refl 5943
law 5959
subst 5956 5942 0 5958 5960
subst 5952 5953 127 5955 5961
subst 5951 5943 127 5962 5960
= 5 127
imp 1233 5964
+ 341 17
= 5966 142
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 827 5971
imp 5972 89
imp 580 5973
imp 5974 89
imp 5965 5975
imp 5976 89
imp 1350 1415
= 162 282
imp 5979 89
imp 1879 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 447 5985
imp 5986 89
imp 5978 5987
imp 5988 89
imp 1350 4795
+ 1428 5
= 5991 282
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 1838 5996
imp 5997 89
imp 447 5998
imp 5999 89
imp 5990 6000
imp 6001 89
imp 6002 5903
imp 5989 6003
= 7 599
imp 6005 89
all 6006
imp 6007 89
+ 5203 1
= 6009 599
imp 6010 89
imp 6008 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 5612 6016
imp 6017 89
imp 1572 6018
imp 6019 89
= 1 282
imp 1509 6021
= 5843 599
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 1879 6027
imp 6028 89
imp 5612 6029
imp 6030 89
imp 6022 6031
imp 6032 89
imp 6033 1881
imp 6020 6034
all 6035
= 1839 606
imp 6037 89
imp 1838 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 580 6043
imp 6044 89
imp 1417 6045
imp 6046 89
= 1 599
imp 1233 6048
= 1661 606
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 510 6054
imp 6055 89
imp 580 6056
imp 6057 89
imp 6049 6058
imp 6059 89
= 1645 599
imp 6060 6061
imp 6047 6062
all 6063
all 6064
spec 1908 127 2298
spec 6065 17 6066
spec 6036 1 6067
spec 6004 5 6068
mp 5913 6069 2298
mp 5977 6070 2298
subst 5948 127 5943 5963 6071
+ 1379 5
= 1 5947
= 5947 42
refl 1679
law 6076
subst 6075 70 1379 4987 6077
subst 6074 1679 6073 6078 6077
+ 5 1379
= 25 42
spec 15 5 2298
spec 6081 1379 6082
= 1732 25
refl 5941
law 6085
subst 6084 70 1379 4987 6086
subst 5946 6080 6073 6083 6087
subst 5946 6073 1679 6079 6088
subst 5946 1679 5943 6072 6089
mp 5944 5945 6090
intro 6091
mp 1914 5940 6092
intro 6093
mp 5939 2298 6094
intro 6095
gen 6096
mp 5915 5931 6097
intro 6098
dne 6099
intro 6100
gen 6101
gen 6102
gen 6103
mp 1921 5900 6104
intro 6105
+ 1870 1
= 6107 282
imp 6108 89
imp 1879 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 447 6114
imp 6115 89
imp 1351 6116
imp 6117 89
imp 6002 1843
imp 6118 6119
imp 447 6120
imp 6033 1884
imp 6020 6122
imp 5612 6123
all 6124
imp 6061 89
imp 510 6126
imp 6127 89
imp 6060 6128
imp 6047 6129
imp 580 6130
all 6131
all 6132
spec 1902 127 2298
spec 6133 17 6134
spec 6125 5 6135
spec 6121 1 6136
mp 580 6137 5583
mp 1850 6138 2298
mp 1672 6139 2298
mp 1646 2298 2298
intro 6141
intro 6142
mp 1648 6140 6143
intro 6144
dne 6145
mp 1646 2298 6146
intro 6147
= 532 1
mp 1660 2298 2298
intro 6150
intro 6151
mp 1671 2298 6152
intro 6153
dne 6154
mp 1233 6155 2298
spec 3 1 2298
= 532 13
= 436 1
* 0 5
spec 49 5 2298
= 436 1379
subst 6162 17 0 2298 4875
subst 6159 6160 0 6161 6163
refl 1645
law 6165
subst 6158 69 0 6164 6166
subst 6149 2 1 6157 6167
subst 6149 1 127 6156 6168
mp 1646 2298 6169
intro 6170
mp 1234 6148 6171
intro 6172
dne 6173
intro 6174
intro 6175
gen 6176
gen 6177
gen 6178
gen 6179
mp 1909 6106 6180
intro 6181
mp 1847 2298 2298
intro 6183
intro 6184
mp 1849 2298 6185
intro 6186
dne 6187
mp 580 6188 2298
= 532 142
imp 6190 89
imp 1927 6191
imp 6192 89
= 1928 282
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 1927 6198
imp 6199 89
imp 1869 6195
imp 6201 89
+ 2199 1
= 6203 599
imp 6204 89
imp 6008 6205
imp 6206 89
= 127 1
imp 1922 89
imp 6208 6209
+ 1870 5
= 6211 282
imp 6212 89
imp 598 6213
imp 6214 89
= 752 599
imp 6216 89
all 6217
imp 6218 89
+ 2199 17
= 6220 599
imp 6221 89
imp 6219 6222
imp 6223 89
+ 1744 1
= 6225 599
imp 6226 89
imp 6008 6227
imp 6228 89
= 142 5
imp 6230 1886
imp 6231 89
imp 6229 6232
imp 6224 6233
= 649 606
imp 6235 89
all 6236
imp 6237 89
+ 2240 127
= 6239 606
imp 6240 89
imp 6238 6241
imp 6242 89
= 7 606
imp 6244 89
all 6245
imp 6246 89
+ 5212 1
= 6248 606
imp 6249 89
imp 6247 6250
imp 6251 89
= 282 5
imp 6208 89
imp 6253 6254
imp 6255 89
imp 6252 6256
imp 6243 6257
all 6258
= 752 777
imp 6260 89
all 6261
imp 6262 89
+ 2372 17
= 6264 777
imp 6265 89
imp 6263 6266
imp 6267 89
= 7 777
imp 6269 89
all 6270
imp 6271 89
+ 5795 1
= 6273 777
imp 6274 89
imp 6272 6275
imp 6276 89
= 599 5
imp 6278 1886
imp 6279 89
imp 6277 6280
imp 6268 6281
all 6282
all 6283
= 752 810
imp 6285 89
all 6286
imp 6287 89
* 777 127
+ 6289 17
= 6290 810
imp 6291 89
imp 6288 6292
imp 6293 89
= 7 810
imp 6295 89
all 6296
imp 6297 89
+ 5816 1
= 6299 810
imp 6300 89
imp 6298 6301
imp 6302 89
imp 6303 1888
imp 6294 6304
all 6305
all 6306
all 6307
= 1871 1249
imp 6309 89
imp 1869 6310
imp 6311 89
= 1880 1249
imp 6313 89
imp 1879 6314
imp 6315 89
imp 6316 1888
imp 6312 6317
all 6318
all 6319
all 6320
all 6321
spec 1895 282 2298
spec 6322 142 6323
spec 6308 127 6324
spec 6284 5 6325
spec 6259 1 6326
spec 6234 17 6327
mp 6215 6328 2298
mp 6202 6329 2298
mp 1922 2298 2298
intro 6331
intro 6332
mp 6210 6330 6333
intro 6334
dne 6335
subst 6207 5 17 6336 2298
intro 6337
mp 1869 2298 2298
mp 6194 6339 2298
intro 6340
mp 6202 6338 6341
mp 1875 2298 6342
intro 6343
gen 6344
mp 6196 2298 6345
intro 6346
dne 6347
intro 6348
mp 6197 2298 2298
intro 6350
intro 6351
mp 6199 2298 6352
intro 6353
dne 6354
mp 6197 6349 6355
intro 6356
mp 1927 2298 2298
intro 6358
intro 6359
mp 6199 2298 6360
intro 6361
dne 6362
mp 1927 6357 6363
intro 6364
imp 1350 5636
imp 447 6200
imp 6367 89
imp 6366 6368
mp 6367 2298 2298
intro 6370
intro 6371
mp 6369 2298 6372
intro 6373
dne 6374
mp 447 6375 2298
mp 6200 6365 6376
intro 6377
mp 1840 2298 2298
intro 6379
intro 6380
mp 1842 2298 6381
intro 6382
dne 6383
mp 1840 6378 6384
intro 6385
mp 1838 2298 2298
intro 6387
intro 6388
mp 1842 2298 6389
intro 6390
dne 6391
mp 1838 6386 6392
intro 6393
mp 1843 6394 2298
mp 6193 2298 6395
intro 6396
gen 6397
mp 1845 6189 6398
intro 6399
dne 6400
intro 6401
intro 6402
intro 6403
gen 6404
gen 6405
gen 6406
gen 6407
mp 1903 6182 6408
intro 6409
= 282 208
imp 6411 89
all 6412
spec 425 142 2298
= 319 386
imp 6415 89
all 6416
imp 6417 89
= 319 648
imp 6419 89
all 6420
imp 6421 89
= 649 5
imp 6423 89
all 6424
imp 6425 89
imp 6426 332
imp 6422 6427
imp 123 332
imp 328 6429
all 6430
spec 140 51 2298
spec 6431 183 6432
spec 6428 142 6433
imp 112 323
spec 190 0 2298
spec 6435 17 6436
mp 5576 6437 5578
mp 6418 6434 6438
intro 6339
intro 6440
mp 1874 2298 6441
intro 6442
dne 6443
mp 1869 6439 6444
mp 5612 6414 6445
= 142 17
imp 1610 89
imp 6447 6448
imp 6449 89
= 649 6
imp 6451 89
all 6452
imp 6453 89
* 208 142
+ 6455 127
= 6456 599
imp 6457 89
imp 6454 6458
imp 6459 89
* 208 17
+ 6461 5
= 6462 599
imp 6463 89
imp 188 6464
imp 6465 89
= 128 282
imp 6467 89
all 6468
imp 6469 89
= 1344 127
imp 6471 89
all 6472
imp 6473 89
= 1503 5
imp 6475 89
all 6476
imp 6477 89
= 8 599
imp 6479 89
all 6480
imp 6481 89
= 282 1
imp 6482 6483
imp 6478 6484
spec 229 142 2298
spec 6485 17 6486
= 752 183
imp 6488 89
all 6489
imp 6490 89
* 6 127
+ 6492 17
= 6493 606
+ 58 142
= 6495 606
imp 6496 451
imp 6494 6497
imp 6491 6498
= 649 386
imp 6500 89
all 6501
imp 6502 89
* 183 5
+ 6504 127
= 6505 777
* 183 1
+ 6507 282
= 6508 777
imp 6509 219
imp 6506 6510
imp 6503 6511
all 6512
+ 650 1
= 6514 648
imp 6515 89
all 6516
imp 6517 89
* 386 5
+ 6519 142
= 6520 810
= 674 810
imp 6522 219
imp 6521 6523
imp 6518 6524
all 6525
all 6526
= 656 1249
= 659 1249
imp 6529 219
imp 6528 6530
imp 654 6531
all 6532
all 6533
all 6534
= 656 1511
= 659 1511
imp 6537 219
imp 6536 6538
imp 654 6539
all 6540
all 6541
all 6542
all 6543
spec 668 599 2298
spec 6544 1 6545
spec 6535 5 6546
spec 6527 127 6547
spec 6513 17 6548
spec 6499 142 6549
mp 188 6550 2298
mp 6463 6551 2298
mp 6457 6552 2298
mp 6474 6487 6553
= 6514 183
imp 6555 89
all 6556
imp 6557 89
* 6 282
+ 6559 142
= 6560 606
+ 58 17
= 6562 606
imp 6563 6482
imp 6561 6564
imp 6558 6565
+ 876 1
= 6567 386
imp 6568 89
all 6569
imp 6570 89
+ 6504 282
= 6572 777
+ 6507 127
= 6574 777
imp 6575 219
imp 6573 6576
imp 6571 6577
all 6578
+ 1296 1
= 6580 648
imp 6581 89
all 6582
imp 6583 89
+ 6519 599
= 6585 810
imp 6586 6523
imp 6584 6587
all 6588
all 6589
spec 6535 127 6546
spec 6590 5 6591
spec 6579 142 6592
spec 6566 17 6593
mp 6454 6594 2298
mp 6457 6595 2298
mp 6463 6596 2298
mp 6470 6554 6597
mp 6447 2298 6598
+ 6455 5
= 6456 6600
+ 1 142
= 6602 42
imp 6603 6447
+ 1 282
= 6605 13
imp 6606 6253
all 6607
spec 46 127 2298
spec 6608 5 6609
spec 6604 6455 6610
= 6560 1
= 606 1
= 6493 6562
refl 142
law 6615
subst 6021 142 17 6598 6616
refl 6462
law 6618
subst 6614 17 142 6617 6619
= 1 6493
subst 6621 6462 599 2298 6619
subst 6613 6462 6600 6620 6622
subst 6612 599 6600 6623 2298
mp 6601 6611 6624
mp 1610 6599 6625
intro 6626
intro 6627
mp 6463 2298 2298
intro 6629
intro 6630
mp 6465 2298 6631
intro 6632
dne 6633
mp 6463 6628 6634
intro 6635
mp 188 2298 2298
intro 6637
intro 6638
mp 6465 2298 6639
intro 6640
dne 6641
mp 188 6636 6642
intro 6643
+ 1058 17
= 6645 606
imp 6646 89
imp 5558 6647
imp 6648 89
subst 6649 282 208 2298 2298
mp 6466 6644 6650
intro 6651
mp 6457 2298 2298
intro 6653
intro 6654
mp 6459 2298 6655
intro 6656
dne 6657
mp 6457 6652 6658
intro 6659
mp 6454 2298 2298
intro 6661
intro 6662
mp 6459 2298 6663
intro 6664
dne 6665
mp 6454 6660 6666
intro 6667
= 6514 5
imp 6669 89
all 6670
imp 6671 89
* 1 282
+ 6673 142
= 6674 606
imp 6675 89
imp 6672 6676
imp 6677 89
subst 6678 282 208 2298 2298
mp 6460 6668 6679
mp 6450 2298 6680
intro 6681
gen 6682
mp 6413 6446 6683
intro 6684
dne 6685
intro 6686
intro 6687
gen 6688
gen 6689
gen 6690
gen 6691
gen 6692
gen 6693
mp 1896 6410 6694
intro 6695
= 1645 142
imp 6697 89
imp 510 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 332 6706
spec 1657 5 2298
spec 6707 1 6708
spec 4024 1 4025
spec 112 1 2298
mp 112 6710 6711
subst 206 0 1 2298 4030
mp 206 2298 6713
intro 6714
mp 3992 6712 6715
mp 332 6709 6716
imp 5915 89
imp 1350 206
imp 1884 89
all 6720
imp 6721 89
imp 447 6722
imp 6723 89
imp 6719 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
spec 6727 5 2298
imp 1843 6118
imp 1884 6020
all 6732
imp 6128 6047
all 6734
all 6735
spec 1854 127 2298
spec 6736 17 6737
spec 6733 5 6738
spec 6731 1 6739
mp 1649 6740 2298
mp 1850 6730 6741
intro 6742
mp 6729 2298 6743
intro 6744
gen 6745
mp 1651 2298 6746
intro 6747
dne 6748
mp 6718 2298 6749
intro 6750
gen 6751
mp 1654 6717 6752
intro 6753
dne 6754
mp 1863 2298 6755
intro 6756
imp 206 1468
* 5 0
+ 6759 1
= 6760 17
imp 6761 89
imp 466 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 332 6767
imp 6768 89
imp 6758 6769
imp 6770 89
spec 1861 0 2298
intro 4030
mp 6758 2298 6773
spec 3993 1 3994
mp 332 6775 2298
refl 1
law 6777
subst 5504 1 0 2298 6778
mp 3991 6776 6779
intro 6780
dne 6781
intro 6782
mp 6768 6774 6783
intro 6784
mp 6771 6772 6785
intro 6786
mp 1863 2298 6787
intro 6788
mp 207 6757 6789
intro 6790
dne 6791
gen 6792
gen 6793
mp 1865 6696 6794
intro 6795
spec 3993 17 3994
= 319 183
imp 6798 89
all 6799
imp 6800 89
imp 201 332
imp 6801 6802
spec 6431 208 6432
spec 6803 17 6804
spec 6435 1 6436
mp 112 6806 6711
mp 323 6805 6807
mp 1648 2298 5587
intro 6809
dne 6810
mp 510 6808 6811
mp 580 6797 6812
refl 17
law 6814
subst 1659 17 0 2298 6815
mp 5571 6813 6816
intro 6817
dne 6818
intro 6819
mp 1417 2298 6820
spec 1844 1 2298
mp 1649 6822 2298
intro 6823
intro 6824
mp 1847 6821 6825
intro 6826
intro 6827
gen 6828
gen 6829
gen 6830
gen 6831
mp 1855 6796 6832
intro 6833
+ 127 69
+ 0 70
= 6835 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
spec 1742 1 2298
spec 1741 5 6844
+ 142 69
= 6846 6836
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
+ 142 70
= 6835 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
+ 142 163
+ 282 341
= 6862 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
+ 282 163
+ 17 341
= 6871 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
= 6862 6872
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6879 6886
imp 6870 6887
+ 282 1776
= 6889 1787
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
= 6889 1778
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 1785 6903
imp 6896 6904
all 6905
spec 1774 1 2298
spec 1773 5 6907
spec 6906 17 6908
spec 6888 0 6909
+ 127 70
= 6846 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
= 1732 6863
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6879 6925
spec 1797 1 2298
spec 1796 17 6927
spec 6926 5 6928
= 70 282
imp 6930 89
all 6931
imp 6932 89
+ 282 5212
+ 17 1554
= 6934 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 6879
imp 6933 6943
= 341 599
imp 6945 89
all 6946
imp 6947 89
+ 127 5795
+ 17 2142
= 6949 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 1785
imp 6948 6958
all 6959
spec 1807 1 2298
spec 1806 127 6961
spec 6960 17 6962
spec 6944 5 6963
mp 1817 2298 2298
intro 6965
intro 6966
mp 1819 2298 6967
intro 6968
dne 6969
mp 584 2298 2298
intro 6971
intro 6972
mp 1816 6970 6973
intro 6974
dne 6975
mp 584 6964 6976
mp 1753 6977 2298
mp 6918 6929 6978
mp 6861 6910 6979
spec 1810 1 2298
spec 1809 17 6981
mp 503 2298 2298
intro 6983
intro 6984
mp 1819 2298 6985
intro 6986
dne 6987
mp 503 6982 6988
mp 6853 6980 6989
mp 6843 6845 6990
mp 371 2298 6991
mp 584 2298 6976
imp 1978 503
imp 455 6994
all 6995
imp 6996 89
imp 6933 6997
imp 6998 89
imp 6999 89
imp 5001 7000
mp 6999 2298 2298
intro 7002
intro 7003
mp 7001 2298 7004
intro 7005
dne 7006
mp 6996 2298 2298
intro 7008
intro 7009
mp 6998 7007 7010
intro 7011
dne 7012
spec 6995 1 7013
+ 282 69
= 7015 6836
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
spec 1741 127 6844
= 7015 6854
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
+ 599 163
= 7031 6863
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
= 7031 6872
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 6879 7045
imp 7038 7046
+ 606 1776
= 7048 1787
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
= 7048 1778
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 1785 7062
imp 7055 7063
all 7064
spec 1773 127 6907
spec 7065 17 7066
spec 7047 0 7067
+ 282 70
= 6846 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
spec 6926 127 6928
= 70 599
imp 7078 89
all 7079
imp 7080 89
= 5796 6950
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 6879
imp 7081 7089
= 341 606
imp 7091 89
all 7092
imp 7093 89
+ 127 5816
+ 17 2346
= 7095 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 1785
imp 7094 7104
all 7105
spec 1806 142 6961
spec 7106 17 7107
spec 7090 127 7108
mp 455 7109 2298
+ 142 1554
= 6934 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
+ 599 5795
= 7119 6950
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
+ 17 5795
+ 599 2142
= 7127 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7126 7135
+ 17 5816
= 7137 5818
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7103 7144
all 7145
spec 1797 142 2298
spec 7146 127 7147
spec 7136 17 7148
mp 7118 7149 2298
mp 5792 7110 7150
mp 7076 7077 7151
mp 7030 7068 7152
mp 503 6982 2298
mp 6853 7153 7154
mp 7022 7023 7155
mp 584 7014 7156
mp 455 7157 2298
intro 7158
intro 7159
gen 7160
mp 1822 6993 7161
intro 7162
mp 1825 6992 7163
intro 7164
intro 7165
intro 7166
gen 7167
gen 7168
gen 7169
gen 7170
mp 1834 6834 7171
intro 7172
+ 0 1428
= 1777 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
+ 17 5949
= 7182 1733
imp 7183 89
all 7184
imp 7185 89
spec 7179 0 2298
+ 5 5942
= 7188 6836
spec 7184 1 2298
= 7182 1
= 163 1
+ 0 163
= 1 7193
= 7193 1
+ 0 1379
spec 3 1379 2298
= 7193 2
refl 6836
law 7199
subst 7198 70 1379 4987 7200
subst 7195 7196 1379 7197 7201
subst 7194 6836 1379 7202 7200
subst 7192 1379 6836 7203 4987
subst 4986 70 5 2298 4989
subst 1885 70 6836 7204 7205
+ 5 0
add0 5
law 7208
= 7182 25
refl 7188
law 7211
subst 7210 5942 0 5958 7212
subst 7191 7207 5 7209 7213
subst 7191 5 6836 7206 7214
mp 7189 7190 7215
intro 7216
mp 7186 7187 7217
intro 7218
mp 7181 2298 7219
intro 7220
gen 7221
mp 926 2298 7222
intro 7223
dne 7224
intro 7225
gen 7226
gen 7227
mp 1811 7173 7228
intro 7229
+ 127 1554
= 5784 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
+ 142 2142
= 5796 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
+ 599 5816
+ 282 2346
= 7247 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
* 606 436
+ 282 7256
= 7257 7239
imp 7258 89
all 7259
imp 7260 89
spec 7253 69 2298
* 599 69
+ 142 7263
* 599 70
+ 127 7265
= 7264 7266
spec 7259 70 2298
= 7257 1
* 5210 5
+ 142 7270
* 606 127
* 7272 17
+ 282 7273
= 7274 1
+ 282 5210
= 7276 1
= 5784 1
+ 127 5211
* 7272 5
+ 142 7280
= 7281 1
* 17 599
* 1 7283
+ 7284 127
* 606 163
+ 142 7286
= 1 7287
= 7287 1
+ 127 7284
= 143 6602
spec 15 127 2298
spec 7291 7284 7292
= 7287 143
= 7286 1
* 599 1379
* 606 4300
= 7297 1
* 1 5210
* 5 7272
= 7300 59
* 1 606
= 2142 7302
spec 66 599 2298
spec 7303 17 7304
refl 7299
law 7306
subst 7301 5210 7283 7305 7307
* 1 599
* 7309 17
* 845 1
* 5 2142
= 7311 7312
spec 85 599 4330
spec 7313 17 7314
* 1554 17
* 5795 127
= 7317 1058
spec 7303 1 7304
refl 7316
law 7320
subst 7318 1554 7309 7319 7321
= 1 7317
* 5795 1
* 606 59
= 7324 7325
* 5816 1
* 777 59
= 7327 7328
all 7329
spec 86 599 2298
spec 7330 1 7331
spec 7326 17 7332
subst 7323 7316 7296 7333 7321
subst 7298 7316 7310 7322 7334
subst 7298 7310 7299 7315 7335
subst 7298 7299 7284 7308 7336
= 7286 2142
refl 7265
law 7339
subst 7338 70 1379 4987 7340
subst 7295 7296 7284 7337 7341
refl 7266
law 7343
subst 7294 7265 7284 7342 7344
subst 7289 7290 7285 7293 7345
subst 7288 7266 7285 7346 7344
= 7281 143
= 7280 1
* 7283 1
* 127 606
* 7351 5
= 7352 1
* 17 7309
* 127 845
= 7355 1
* 1379 599
spec 5368 599 5369
* 70 599
* 163 606
= 7360 7302
refl 7359
law 7362
subst 7361 70 1379 4987 7363
= 1 7360
spec 4346 599 5380
subst 7365 7359 7354 7366 7363
subst 7356 7359 7357 7364 7367
subst 7356 7357 7284 7358 7368
* 17 1554
* 127 5795
= 7371 341
refl 7370
law 7373
subst 7372 1554 7309 7319 7374
* 7351 1
* 127 2142
= 7376 7377
spec 5378 599 5379
spec 7378 1 7379
subst 7353 7370 7354 7375 7380
subst 7353 7354 7284 7369 7381
= 7280 64
refl 5211
law 7384
subst 7383 5210 7283 7305 7385
subst 7349 7350 7284 7382 7386
refl 7279
law 7388
subst 7348 5211 7284 7387 7389
subst 7282 7290 7285 7293 7390
subst 7282 7285 7266 7347 7391
+ 142 64
= 5784 7393
= 1 7272
refl 5210
law 7396
subst 7395 5210 282 2298 7397
refl 1746
law 7399
subst 7394 282 5210 7398 7400
subst 7278 7279 7266 7392 7401
subst 7277 1746 7266 7402 2298
+ 282 1379
= 7274 7404
refl 7271
law 7406
subst 7405 5210 282 2298 7407
subst 7275 1745 7266 7403 7408
* 5 7283
+ 7410 142
= 1 7274
+ 142 7410
= 1344 6605
spec 15 142 2298
spec 7414 7410 7415
= 7274 1344
= 7273 1
* 7283 5
* 7351 17
= 7420 1
* 17 937
* 17 606
* 127 7423
= 7424 1
* 4326 599
= 5359 5385
spec 4347 17 4348
spec 7427 599 7428
* 69 599
* 436 606
= 7431 7302
refl 7430
law 7433
subst 7432 69 4326 4868 7434
= 1 7431
= 1235 5348
spec 5378 5 5379
spec 7437 599 7438
subst 7436 7430 7422 7439 7434
subst 7425 7430 7426 7435 7440
subst 7425 7426 7410 7429 7441
* 17 5212
* 606 17
* 127 7444
= 7445 341
spec 7303 5 7304
refl 7443
law 7448
subst 7446 5212 937 7447 7449
spec 7378 5 7379
subst 7421 7443 7422 7450 7451
subst 7421 7422 7410 7442 7452
= 7273 1379
refl 7270
law 7455
subst 7454 5210 7283 7305 7456
subst 7418 7419 7410 7453 7457
subst 7417 7270 7410 7458 7407
subst 7275 7413 7411 7416 7459
subst 7412 7271 7411 7460 7407
= 7257 1344
= 7256 1
* 599 4326
* 606 1998
= 7465 1
* 5 5210
* 17 7272
= 7468 70
refl 7467
law 7470
subst 7469 5210 7283 7305 7471
* 937 17
* 7423 1
* 17 2142
= 7474 7475
spec 4347 599 4348
spec 7476 17 7477
* 5212 17
* 7444 127
= 7480 1058
refl 7479
law 7482
subst 7481 5212 937 7447 7483
= 1 7480
* 7444 1
* 606 70
= 7486 7487
spec 7330 5 7331
spec 7488 17 7489
subst 7485 7479 7464 7490 7483
subst 7466 7479 7473 7484 7491
subst 7466 7473 7467 7478 7492
subst 7466 7467 7410 7472 7493
= 7256 2142
refl 7263
law 7496
subst 7495 69 4326 4868 7497
subst 7463 7464 7410 7494 7498
refl 7264
law 7500
subst 7462 7263 7410 7499 7501
subst 7269 7413 7411 7416 7502
subst 7269 7411 7271 7461 7503
subst 7269 7271 7266 7409 7504
mp 7267 7268 7505
intro 7506
mp 7261 7262 7507
intro 7508
mp 7255 2298 7509
intro 7510
gen 7511
mp 1749 2298 7512
intro 7513
dne 7514
mp 7246 2298 7515
intro 7516
gen 7517
mp 1752 2298 7518
intro 7519
dne 7520
mp 7238 2298 7521
intro 7522
gen 7523
mp 1801 2298 7524
intro 7525
dne 7526
intro 7527
intro 7528
gen 7529
gen 7530
gen 7531
gen 7532
mp 1808 7230 7533
intro 7534
spec 5790 1 2298
= 1778 1777
spec 5778 5 2298
+ 142 5203
= 1 7539
refl 1777
law 7541
subst 7540 1777 1778 2298 7542
mp 7537 7538 7543
intro 7544
mp 5780 7536 7545
intro 7546
mp 5792 2298 7547
intro 7548
gen 7549
mp 1781 2298 7550
intro 7551
dne 7552
mp 5783 2298 7553
intro 7554
gen 7555
mp 1784 2298 7556
intro 7557
dne 7558
intro 7559
gen 7560
gen 7561
gen 7562
mp 1798 7535 7563
intro 7564
= 6934 7231
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
= 7119 7239
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
+ 606 5816
= 7580 7248
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
+ 777 4008
+ 599 2440
= 7588 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
* 777 148
+ 606 7597
= 7598 7248
imp 7599 89
all 7600
imp 7601 89
spec 7594 150 2298
* 606 150
+ 599 7604
* 606 25
+ 142 7606
= 7605 7607
spec 7600 25 2298
= 7598 1
+ 599 7272
+ 7611 5795
* 777 142
+ 606 7613
* 777 17
+ 7614 7615
= 7616 1
+ 282 7444
+ 7618 5795
+ 599 6289
+ 7620 7615
= 7621 1
+ 5796 7444
+ 599 7615
+ 7624 6289
= 7625 1
+ 7239 7444
+ 282 5816
+ 7628 6289
= 7629 1
+ 7423 142
+ 7302 7631
* 777 150
+ 282 7633
= 1 7634
= 7634 1
+ 7302 7423
+ 142 7637
* 127 777
+ 1012 7639
+ 282 7640
= 7641 1
+ 142 7423
+ 7302 7643
+ 282 7639
+ 1012 7645
+ 1012 1
= 7646 7647
spec 7414 7423 7415
refl 7644
law 7650
subst 7648 7643 7631 7649 7651
+ 282 7647
+ 1012 1344
= 7653 7654
+ 599 8
+ 5 1503
= 7656 7657
all 7658
spec 34 142 2298
spec 7659 7302 7660
spec 7655 7423 7661
subst 7642 7644 7632 7652 7662
= 7634 1344
= 7633 1
* 606 42
+ 5 127
* 777 7667
= 7668 1
+ 2142 7444
+ 5816 6289
= 7671 1
+ 7302 7444
+ 1012 6289
= 7674 7647
* 1 777
= 2346 7676
spec 66 606 2298
spec 7677 17 7678
refl 7673
law 7680
subst 7675 7444 7423 7679 7681
+ 1 6289
= 7671 7683
spec 7677 1 7678
refl 7670
law 7686
subst 7684 2142 7302 7685 7687
subst 7672 7673 7637 7682 7688
* 777 8
+ 5816 2346
= 7690 7691
* 810 8
+ 4008 2440
= 7693 7694
all 7695
spec 74 606 2298
spec 7696 1 7697
spec 7692 17 7698
subst 7669 7670 7637 7689 7699
= 7633 2346
+ 1 127
= 128 7702
spec 15 17 2298
spec 7703 1 7704
refl 7606
law 7706
subst 7701 25 42 7705 7707
subst 7665 7666 7637 7700 7708
refl 7607
law 7710
subst 7664 7606 7637 7709 7711
subst 7636 7638 7632 7663 7712
subst 7635 7607 7632 7713 7711
+ 7302 142
+ 7715 7423
+ 1012 282
+ 7717 7639
= 7718 1
+ 7717 1
= 7720 7654
* 17 810
+ 7722 5
+ 7723 1
+ 7722 8
= 7724 7725
all 7726
spec 23 7302 2298
spec 7727 142 7728
spec 7721 7423 7729
subst 7719 7644 7632 7652 7730
+ 7715 7444
+ 7717 6289
= 7733 7720
refl 7732
law 7735
subst 7734 7444 7423 7679 7736
= 7629 7683
= 7628 1
+ 142 7302
spec 7414 7302 7415
= 7628 1344
refl 7239
law 7743
subst 7742 2142 7302 7685 7744
subst 7739 7740 7715 7741 7745
refl 7627
law 7747
subst 7738 7239 7715 7746 7748
subst 7630 7732 7716 7737 7749
subst 7630 7716 7632 7731 7750
subst 7630 7632 7607 7714 7751
= 7625 7683
refl 7623
law 7754
subst 7753 5796 7239 2298 7755
subst 7626 7627 7607 7752 7756
+ 7423 282
+ 845 7758
= 1 7625
+ 845 282
+ 7761 7423
* 17 777
+ 7763 599
+ 7764 7639
= 7765 1
+ 282 7423
+ 845 7767
+ 599 7639
+ 7763 7769
+ 7763 1
= 7770 7771
+ 1 599
= 1503 7773
spec 15 282 2298
spec 7774 7423 7775
refl 7768
law 7777
subst 7772 7767 7758 7776 7778
+ 7764 1
+ 7763 1503
= 7780 7781
* 127 810
+ 7783 5
+ 7784 1
+ 7783 8
= 7785 7786
all 7787
spec 23 845 2298
spec 7788 282 7789
spec 7782 7423 7790
subst 7766 7768 7759 7779 7791
+ 7761 7444
+ 7764 6289
= 7794 7780
refl 7793
law 7796
subst 7795 7444 7423 7679 7797
= 7624 1
+ 282 845
spec 7774 845 7775
= 7624 1503
spec 7677 5 7678
refl 5796
law 7804
subst 7802 5795 845 7803 7805
subst 7799 7800 7761 7801 7806
subst 7753 5796 7761 7807 7755
subst 7626 7793 7762 7798 7808
subst 7626 7762 7759 7792 7809
subst 7760 7623 7759 7810 7755
+ 7758 845
+ 7639 599
+ 7813 7763
= 7814 1
+ 7423 7761
+ 7639 7771
+ 7639 1
+ 7763 7818
= 7817 7819
* 142 810
+ 7821 8
+ 7821 1
+ 5 7823
= 7822 7824
all 7825
spec 34 7423 2298
spec 7826 845 7827
spec 7820 282 7828
+ 7423 7800
+ 599 7763
+ 7639 7831
= 7832 7818
refl 7830
law 7834
subst 7833 7800 7761 7801 7835
+ 7813 1
+ 7639 1503
= 7837 7838
+ 7821 5
+ 7840 1
= 7841 7822
all 7842
spec 23 7423 2298
spec 7843 282 7844
spec 7839 845 7845
subst 7815 7830 7816 7836 7846
subst 7815 7816 7759 7829 7847
+ 7758 5795
+ 7813 7615
= 7850 7837
refl 7849
law 7852
subst 7851 5795 845 7803 7853
+ 1 7615
= 7621 7855
= 7620 1
= 7620 1503
refl 7618
law 7859
subst 7858 7444 7423 7679 7860
subst 7857 7767 7758 7776 7861
refl 7619
law 7863
subst 7856 7618 7758 7862 7864
subst 7622 7849 7812 7854 7865
subst 7622 7812 7759 7848 7866
subst 7622 7759 7623 7811 7867
subst 7622 7623 7607 7757 7868
= 7616 7855
refl 7612
law 7871
subst 7870 7611 7618 2298 7872
subst 7617 7619 7607 7869 7873
+ 7351 599
+ 845 7875
= 1 7616
+ 7875 845
* 142 777
+ 7879 606
+ 7880 7763
= 7881 1
+ 845 599
+ 7351 7883
+ 7879 7771
+ 7879 1
+ 7763 7886
= 7885 7887
* 282 810
+ 7889 8
+ 7889 1
+ 5 7891
= 7890 7892
all 7893
spec 34 7351 2298
spec 7894 845 7895
spec 7888 599 7896
+ 599 845
+ 7351 7898
+ 606 7763
+ 7879 7900
= 7901 7886
+ 1 606
= 2097 7903
spec 15 599 2298
spec 7904 845 7905
refl 7899
law 7907
subst 7902 7898 7883 7906 7908
+ 7880 1
+ 7879 2097
= 7910 7911
+ 7889 5
+ 7913 1
= 7914 7890
all 7915
spec 23 7351 2298
spec 7916 599 7917
spec 7912 845 7918
subst 7882 7899 7884 7909 7919
subst 7882 7884 7876 7897 7920
+ 7875 5795
+ 7880 7615
= 7923 7910
refl 7922
law 7925
subst 7924 5795 845 7803 7926
= 7614 1
+ 599 7351
spec 7904 7351 7905
= 7614 2097
spec 7677 127 7678
refl 7611
law 7933
subst 7931 7272 7351 7932 7934
subst 7928 7929 7875 7930 7935
subst 7870 7611 7875 7936 7872
subst 7617 7922 7878 7927 7937
subst 7617 7878 7876 7921 7938
subst 7877 7612 7876 7939 7872
+ 845 7351
+ 599 7941
+ 7763 7879
+ 606 7943
= 7944 1
+ 845 7929
+ 606 7879
+ 7763 7947
= 7948 7771
refl 7946
law 7950
subst 7949 7929 7875 7930 7951
+ 606 7771
+ 7763 2097
= 7953 7954
+ 777 8
+ 5 2300
= 7956 7957
all 7958
spec 34 599 2298
spec 7959 845 7960
spec 7955 7351 7961
subst 7945 7946 7876 7952 7962
= 7598 2097
= 7597 1
* 606 7667
+ 17 142
* 777 7967
= 7968 1
+ 5795 7272
+ 7615 7613
= 7971 1
+ 845 7272
+ 7763 7613
= 7974 7771
refl 7973
law 7976
subst 7975 7272 7351 7932 7977
+ 1 7613
= 7971 7979
refl 7970
law 7981
subst 7980 5795 845 7803 7982
subst 7972 7973 7941 7978 7983
* 777 25
+ 7615 2346
= 7985 7986
spec 7696 5 7697
spec 7987 127 7988
subst 7969 7970 7941 7984 7989
= 7597 2346
spec 7291 5 7292
refl 7604
law 7993
subst 7991 150 7667 7992 7994
subst 7965 7966 7941 7990 7995
refl 7605
law 7997
subst 7964 7604 7941 7996 7998
subst 7610 7942 7876 7963 7999
subst 7610 7876 7612 7940 8000
subst 7610 7612 7607 7874 8001
mp 7608 7609 8002
intro 8003
mp 7602 7603 8004
intro 8005
mp 7596 2298 8006
intro 8007
gen 8008
mp 7242 2298 8009
intro 8010
dne 8011
mp 7587 2298 8012
intro 8013
gen 8014
mp 7245 2298 8015
intro 8016
dne 8017
mp 7579 2298 8018
intro 8019
gen 8020
mp 1749 2298 8021
intro 8022
dne 8023
mp 7572 2298 8024
intro 8025
gen 8026
mp 1752 2298 8027
intro 8028
dne 8029
intro 8030
intro 8031
gen 8032
gen 8033
gen 8034
gen 8035
mp 1775 7565 8036
intro 8037
+ 127 161
= 1428 8039
imp 8040 89
all 8041
imp 8042 89
= 1428 161
imp 8044 89
all 8045
imp 8046 89
+ 142 5
= 1283 8048
imp 8049 89
all 8050
imp 8051 89
= 1283 142
imp 8053 89
all 8054
imp 8055 89
imp 8052 8056
imp 1287 8057
= 1554 18
imp 8059 89
all 8060
imp 8061 89
= 1554 17
imp 8063 89
all 8064
imp 8065 89
imp 8062 8066
imp 1597 8067
all 8068
spec 1730 127 2298
spec 8069 17 8070
spec 8058 163 8071
= 163 163
spec 8045 5 2298
refl 163
law 8075
mp 8073 8074 8076
intro 8077
mp 8047 8072 8078
= 341 1732
spec 8041 1 2298
= 1776 1
= 1 8039
refl 1732
law 8084
subst 8083 1732 1733 2298 8085
+ 0 1776
= 1 8087
= 8087 1
+ 0 1058
spec 3 1058 2298
= 8087 2
refl 1733
law 8093
subst 8092 341 1058 4379 8094
subst 8089 8090 1058 8091 8095
subst 8088 1733 1058 8096 8094
subst 8082 1058 1733 8097 4379
subst 8082 1733 1732 8086 8098
mp 8080 8081 8099
intro 8100
mp 8043 8079 8101
mp 1802 2298 8102
intro 8103
gen 8104
mp 1736 2298 8105
intro 8106
dne 8107
mp 345 2298 8108
intro 8109
gen 8110
mp 1739 2298 8111
intro 8112
dne 8113
intro 8114
gen 8115
gen 8116
mp 1743 8038 8117
intro 8118
+ 5 17
= 341 8120
imp 8121 89
all 8122
imp 8123 89
= 1428 17
imp 8125 89
all 8126
imp 8127 89
= 1428 18
imp 8129 89
all 8130
imp 8131 89
imp 8132 1432
imp 8128 8133
= 1283 18
imp 8135 89
all 8136
imp 8137 89
imp 8138 1287
imp 1391 8139
all 8140
spec 1725 17 2298
spec 8141 1 8142
spec 8134 5 8143
mp 931 8144 2298
spec 6081 1 6082
subst 1432 8 13 8146 2298
mp 8124 8145 8147
intro 8148
intro 8149
gen 8150
gen 8151
gen 8152
mp 1731 8119 8153
intro 8154
= 1428 2196
imp 8156 89
all 8157
= 1283 127
imp 8159 89
all 8160
imp 8161 89
+ 2532 1
= 8163 142
imp 8164 89
all 8165
imp 8166 89
spec 102 142 2298
subst 1597 0 17 6816 8168
intro 8169
= 128 0
imp 8171 89
all 8172
imp 8173 89
spec 1633 17 2298
+ 127 142
+ 8176 1
+ 0 142
= 8177 8178
imp 8179 89
all 8180
imp 8181 89
+ 8048 1
+ 0 5
= 8183 8184
imp 8185 89
all 8186
imp 8187 89
= 143 0
imp 8189 89
all 8190
imp 8191 89
imp 8188 8192
+ 562 1
= 8194 18
imp 8195 89
all 8196
imp 8197 89
= 1344 17
imp 8199 89
all 8200
imp 8201 89
imp 8198 8202
all 8203
spec 181 17 2298
spec 8204 0 8205
spec 8193 127 8206
= 8163 8178
imp 8208 89
all 8209
imp 8210 89
= 8177 2532
imp 8212 89
all 8213
imp 8214 89
+ 142 282
+ 8216 1
= 8217 2701
imp 8218 89
all 8219
imp 8220 89
+ 2701 1
= 8222 5
imp 8223 89
all 8224
imp 8225 89
= 8217 5
imp 8227 89
all 8228
imp 8229 89
imp 8226 8230
imp 8221 8231
+ 0 127
+ 282 599
+ 8234 1
= 8235 17
imp 8236 89
all 8237
imp 8238 89
= 8235 5
imp 8240 89
all 8241
imp 8242 89
imp 123 8243
imp 8239 8244
all 8245
+ 17 127
spec 140 8247 2298
spec 8246 2196 8248
spec 8232 8233 8249
= 8247 2196
= 8176 1
imp 8252 8230
spec 125 8247 2298
spec 8253 2196 8254
spec 7291 17 7292
refl 2196
law 8257
subst 2533 2196 8247 8256 8258
mp 8251 8255 8259
mp 8215 8250 8260
= 143 8178
imp 8262 89
all 8263
imp 8264 89
= 8222 282
imp 8266 89
all 8267
imp 8268 89
= 1344 5
imp 8270 89
all 8271
imp 8272 89
imp 8273 8226
imp 8269 8274
+ 599 282
+ 8276 1
= 8277 17
imp 8278 89
all 8279
imp 8280 89
= 8277 5
imp 8282 89
all 8283
imp 8284 89
imp 123 8285
imp 8281 8286
all 8287
spec 140 2196 2298
spec 8288 127 8289
spec 8275 8233 8290
mp 8167 8291 2298
= 127 8233
= 142 1
imp 8294 8273
spec 125 127 2298
spec 8295 8233 8296
= 1 8178
spec 3 127 2298
refl 8233
law 8300
subst 8298 8233 127 8299 8301
mp 8293 8297 8302
mp 8265 8292 8303
mp 8211 8261 8304
mp 8182 8207 8305
mp 8174 8175 8306
mp 1233 8170 8307
intro 8308
= 6225 142
imp 8310 89
all 8311
imp 8312 89
= 8163 1744
imp 8314 89
all 8315
imp 8316 89
= 8222 5210
imp 8318 89
all 8319
imp 8320 89
+ 5210 1
= 8322 5
imp 8323 89
all 8324
imp 8325 89
imp 8326 8226
imp 8321 8327
spec 8288 1428 8289
spec 8328 127 8329
= 2196 1428
= 2532 1
imp 8332 8226
spec 125 2196 2298
spec 8333 1428 8334
= 1 1744
refl 1428
law 8337
subst 8336 1428 2196 2298 8338
mp 8331 8335 8339
mp 8317 8330 8340
= 6009 142
imp 8342 89
all 8343
imp 8344 89
= 6225 5203
imp 8346 89
all 8347
imp 8348 89
= 8322 4141
imp 8350 89
all 8351
imp 8352 89
+ 4141 1
= 8354 5
imp 8355 89
all 8356
imp 8357 89
imp 8358 8326
imp 8353 8359
+ 7272 1
= 8361 17
imp 8362 89
all 8363
imp 8364 89
= 8361 5
imp 8366 89
all 8367
imp 8368 89
imp 123 8369
imp 8365 8370
all 8371
spec 140 1428 2298
spec 8372 1776 8373
spec 8360 127 8374
= 1344 282
imp 8376 89
all 8377
imp 8378 89
= 1503 599
imp 8380 89
all 8381
imp 8382 89
= 8322 5212
imp 8384 89
all 8385
imp 8386 89
imp 123 8387
imp 8383 8388
= 2097 606
imp 8390 89
all 8391
imp 8392 89
+ 7444 1
= 8394 5795
imp 8395 89
all 8396
imp 8397 89
imp 123 8398
imp 8393 8399
all 8400
= 2300 127
imp 8402 89
all 8403
imp 8404 89
+ 7615 1
= 8406 163
imp 8407 89
all 8408
imp 8409 89
imp 123 8410
imp 8405 8411
all 8412
all 8413
spec 172 142 2298
spec 8414 142 8415
spec 8401 1 8416
spec 8389 5 8417
spec 107 142 2298
mp 8379 8418 8419
imp 375 367
spec 221 5 2298
spec 8421 1 8422
mp 215 8423 2298
mp 219 8420 8424
mp 8349 8375 8425
= 1776 127
= 5203 1
imp 8428 8358
spec 125 1776 2298
spec 8429 127 8430
mp 8427 8431 2298
mp 8345 8426 8432
mp 8313 8341 8433
mp 8167 8309 8434
mp 8162 2298 8435
intro 8436
= 1554 142
imp 8438 89
all 8439
imp 8440 89
spec 8439 1 2298
= 5776 2532
+ 1 5212
= 8444 6602
= 5212 142
imp 8445 8446
+ 1 7444
= 8448 13
= 7444 5
imp 8449 8450
all 8451
spec 46 1283 2298
spec 8452 127 8453
spec 8447 142 8454
= 6934 1
+ 5203 1283
+ 4141 5212
= 8458 1
* 282 25
* 599 150
= 8461 1
= 8461 1554
refl 8460
law 8464
subst 8463 25 5 2298 8465
subst 8462 1744 2532 2298 8466
= 1 8461
* 599 128
+ 4141 1554
= 8469 8470
* 606 8
+ 5795 2142
= 8472 8473
all 8474
spec 74 282 2298
spec 8475 17 8476
spec 8471 1 8477
subst 8468 8460 8457 8478 8465
subst 8459 8460 2532 8467 8479
= 6934 8444
= 1 4141
refl 5203
law 8483
subst 8482 5203 142 2298 8484
refl 5776
law 8486
subst 8481 142 5203 8485 8487
subst 8456 8457 2532 8480 8488
mp 8443 8455 8489
mp 8159 8442 8490
intro 8491
mp 8441 2298 8492
intro 8493
gen 8494
mp 122 2298 8495
intro 8496
dne 8497
mp 8162 2298 8498
intro 8499
mp 215 8437 8500
intro 8501
dne 8502
mp 8162 2298 8503
intro 8504
gen 8505
mp 8158 2298 8506
intro 8507
dne 8508
mp 8128 2298 8509
intro 8510
gen 8511
mp 344 2298 8512
intro 8513
dne 8514
intro 8515
intro 8516
gen 8517
gen 8518
gen 8519
mp 1726 8155 8520
intro 8521
mp 1701 2298 2298
intro 8523
intro 8524
mp 1703 2298 8525
intro 8526
dne 8527
mp 371 2298 2298
intro 8529
intro 8530
mp 1700 8528 8531
intro 8532
dne 8533
mp 371 2298 8534
mp 1703 2298 6985
intro 8536
dne 8537
mp 503 2298 8538
imp 584 503
imp 455 8540
all 8541
imp 8542 89
imp 4880 8543
imp 8544 89
imp 8545 89
imp 5001 8546
mp 8545 2298 2298
intro 8548
intro 8549
mp 8547 2298 8550
intro 8551
dne 8552
mp 8542 2298 2298
intro 8554
intro 8555
mp 8544 8553 8556
intro 8557
dne 8558
spec 8541 1 8559
mp 584 8560 2298
mp 503 8561 2298
intro 8562
intro 8563
gen 8564
mp 1707 8539 8565
intro 8566
mp 1710 8535 8567
intro 8568
intro 8569
gen 8570
gen 8571
gen 8572
mp 1717 8522 8573
intro 8574
imp 1672 89
all 8576
imp 8577 89
imp 6002 89
all 8579
imp 8580 89
spec 8579 1 2298
imp 1843 6002
imp 1884 6033
all 8584
imp 6128 6060
all 8586
all 8587
spec 1676 127 2298
spec 8588 17 8589
spec 8585 5 8590
spec 8583 1 8591
mp 1649 8592 2298
mp 1672 8582 8593
intro 8594
mp 8581 2298 8595
intro 8596
gen 8597
mp 1651 2298 8598
intro 8599
dne 8600
mp 8578 2298 8601
intro 8602
gen 8603
mp 1654 6717 8604
intro 8605
dne 8606
mp 1693 2298 8607
intro 8608
= 5 5
imp 206 8610
+ 59 17
= 8612 17
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 201 8617
imp 8618 89
imp 332 8619
imp 8620 89
imp 8611 8621
imp 8622 89
spec 1691 5 2298
intro 5316
mp 8611 2298 8625
mp 8620 8626 6783
intro 8627
mp 8623 8624 8628
intro 8629
mp 1693 2298 8630
intro 8631
mp 207 8609 8632
intro 8633
dne 8634
gen 8635
gen 8636
mp 1695 8575 8637
intro 8638
mp 1660 2298 6820
mp 510 2298 6811
spec 1663 5 2298
mp 1648 2298 6143
intro 8643
dne 8644
mp 1646 8642 8645
intro 8646
mp 1665 8641 8647
intro 8648
intro 8649
mp 1669 8640 8650
intro 8651
intro 8652
gen 8653
gen 8654
gen 8655
gen 8656
mp 1677 8639 8657
intro 8658
spec 425 1 2298
mp 332 8660 2298
imp 5909 89
all 8662
imp 8663 89
imp 5922 89
all 8665
imp 8666 89
subst 1622 5 208 2298 5316
= 7 183
imp 8669 89
all 8670
imp 8671 89
+ 6507 5
= 8673 142
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 8672 8678
imp 8679 89
imp 8680 89
all 8681
spec 403 1 2298
spec 402 17 8683
+ 6519 1
= 8685 282
imp 8686 89
imp 5542 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
= 7 650
imp 8696 89
all 8697
imp 8698 89
+ 655 1
= 8700 599
imp 8701 89
imp 8699 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
spec 8708 1 2298
imp 673 8675
imp 8712 89
spec 8690 5 2298
mp 673 2298 2298
mp 8674 8715 2298
intro 8716
mp 8713 8714 8717
intro 8718
mp 8692 8711 8719
intro 8720
mp 8710 2298 8721
intro 8722
gen 8723
mp 8676 2298 8724
intro 8725
dne 8726
intro 8727
mp 8677 2298 2298
intro 8729
intro 8730
mp 8679 2298 8731
intro 8732
dne 8733
mp 8677 8728 8734
intro 8735
mp 8672 2298 2298
intro 8737
intro 8738
mp 8679 2298 8739
intro 8740
dne 8741
mp 8672 8736 8742
intro 8743
mp 8680 8744 2298
mp 8695 2298 8745
intro 8746
gen 8747
mp 8682 8684 8748
intro 8749
dne 8750
subst 8667 208 5 8668 8751
mp 8664 2298 8752
intro 8753
gen 8754
mp 211 8661 8755
intro 8756
dne 8757
intro 8758
gen 8759
gen 8760
mp 1658 8659 8761
intro 8762
mp 102 2298 5323
spec 92 1 2298
mp 92 2298 8765
intro 2298
intro 8767
gen 8768
mp 1637 8766 8769
intro 8770
mp 1640 8764 8771
intro 8772
gen 8773
mp 1644 8763 8774
intro 8775
spec 229 1 2298
spec 228 0 8777
mp 1632 8778 2298
mp 112 8779 6711
intro 8780
gen 8781
mp 1634 8776 8782
intro 8783
imp 2174 2136
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 2150
imp 8790 89
imp 8791 89
imp 2277 8792
imp 8793 89
imp 8794 89
imp 2159 8795
imp 8796 89
imp 2101 1509
imp 2095 1509
imp 2943 2120
all 8800
all 8801
imp 8802 2963
imp 8803 89
imp 8804 89
imp 262 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 2279
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 2287
imp 8819 89
imp 8820 89
imp 8799 8821
imp 8822 89
imp 8823 89
imp 8798 8824
imp 8825 89
= 17 142
imp 8826 8827
imp 8797 8828
imp 2889 4554
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
= 2346 127
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 2897 8839
imp 2345 8840
imp 8841 89
imp 8834 8842
imp 8843 89
imp 8844 89
imp 2875 8845
imp 8846 89
imp 8847 89
imp 2873 8848
imp 8849 89
imp 2304 1415
imp 2874 1415
imp 1011 2322
all 8853
all 8854
imp 8855 1046
imp 8856 89
imp 8857 89
imp 262 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 3014
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 2897 2351
imp 2345 8872
imp 8873 89
imp 8871 8874
imp 8875 89
imp 8876 89
imp 8852 8877
imp 8878 89
imp 8879 89
imp 8851 8880
imp 8881 89
imp 8882 1610
imp 8850 8883
all 8884
imp 2370 1415
imp 2936 1415
imp 1011 2395
all 8888
all 8889
imp 8890 1046
imp 8891 89
imp 8892 89
imp 262 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 3128
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 2937 2445
imp 2438 8907
imp 8908 89
imp 8906 8909
imp 8910 89
imp 8911 89
imp 8887 8912
imp 8913 89
imp 8914 89
imp 8886 8915
imp 8916 89
imp 8917 6230
imp 2997 8918
all 8919
all 8920
imp 2464 1350
imp 3071 1350
imp 1292 2484
all 8924
all 8925
imp 8926 1312
imp 8927 89
imp 8928 89
imp 262 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
= 1058 810
imp 8938 89
imp 8937 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
= 2512 127
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 3072 8949
imp 2510 8950
imp 8951 89
imp 8944 8952
imp 8953 89
imp 8954 89
imp 8923 8955
imp 8956 89
imp 8957 89
imp 8922 8958
imp 8959 89
imp 2498 3303
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 4496
imp 8966 89
imp 8967 89
imp 4585 8968
imp 8969 89
imp 8970 89
imp 2465 8971
imp 8972 89
imp 8973 1610
imp 8960 8974
all 8975
all 8976
all 8977
imp 2633 1350
imp 1292 2653
all 8980
all 8981
imp 8982 1312
imp 8983 89
imp 8984 89
imp 262 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 1543
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
= 2681 127
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 1553 9003
imp 2679 9004
imp 9005 89
imp 8998 9006
imp 9007 89
imp 9008 89
imp 1510 9009
imp 9010 89
imp 9011 89
imp 8979 9012
imp 9013 89
imp 2667 1588
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 1553 2686
imp 2679 9020
imp 9021 89
imp 9019 9022
imp 9023 89
imp 9024 89
imp 1572 9025
imp 9026 89
imp 9027 89
imp 2634 9028
imp 9029 89
imp 9030 1610
imp 9014 9031
all 9032
all 9033
all 9034
all 9035
spec 1617 282 2298
spec 9036 142 9037
spec 8978 5 9038
spec 8921 1 9039
spec 8885 127 9040
spec 8829 17 9041
mp 1609 9042 2298
mp 1570 9043 2298
mp 5964 2298 9044
intro 9045
gen 9046
mp 1620 2298 9047
intro 9048
dne 9049
intro 9050
gen 9051
intro 9052
gen 9053
gen 9054
gen 9055
gen 9056
mp 1629 8784 9057
intro 9058
imp 1507 89
= 8 282
imp 9061 89
all 9062
imp 9063 89
imp 9064 8294
imp 8273 9065
spec 229 127 2298
spec 9066 5 9067
imp 1541 1978
all 9069
imp 9070 1329
imp 1329 9070
imp 9072 89
imp 9071 9073
imp 1586 1587
all 9075
imp 2174 2278
all 9077
imp 8813 5225
all 9079
imp 9080 6474
imp 6474 9080
imp 9082 89
imp 9081 9083
imp 9084 89
imp 2184 9085
imp 9078 9086
imp 2096 9087
imp 2083 9088
imp 8866 3013
all 9090
imp 2378 2322
all 9092
all 9093
imp 9094 2415
imp 9095 89
imp 9096 89
imp 262 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 2087
all 9106
= 1503 17
imp 9108 89
all 9109
imp 9110 89
imp 9107 9111
imp 9111 9107
imp 9113 89
imp 9112 9114
imp 9115 89
imp 2351 9116
imp 9091 9117
imp 2897 9118
imp 2345 9119
all 9120
imp 8901 1280
all 9122
imp 3231 2395
all 9124
all 9125
imp 9126 3251
imp 9127 89
imp 9128 89
imp 262 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 584
all 9138
= 2097 17
imp 9140 89
all 9141
imp 9142 89
imp 9139 9143
imp 9143 9139
imp 9145 89
imp 9144 9146
imp 9147 89
imp 2445 9148
imp 9123 9149
imp 1234 9150
imp 2438 9151
all 9152
all 9153
imp 2498 1280
all 9155
imp 8937 584
all 9157
imp 9158 1329
imp 1329 9158
imp 9160 89
imp 9159 9161
imp 9162 89
imp 2517 9163
imp 9156 9164
imp 1234 9165
imp 2510 9166
all 9167
all 9168
all 9169
spec 1342 282 2298
spec 9170 127 9171
spec 9154 142 9172
spec 9121 5 9173
spec 9089 1 9174
= 2097 5
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
imp 9180 6247
spec 646 282 2298
spec 9181 51 9182
mp 9060 9183 2298
mp 1552 9175 9184
mp 1553 9185 2298
imp 2295 9078
imp 8882 9091
all 9188
imp 8901 1418
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 1234 2445
imp 2438 9195
imp 9196 89
imp 9194 9197
imp 9198 89
imp 9199 89
imp 1417 9200
imp 9201 89
imp 9202 89
imp 8886 9203
imp 9204 89
imp 9205 9123
all 9206
all 9207
spec 1449 282 2298
spec 9208 142 9209
spec 9189 5 9210
spec 9187 1 9211
mp 1609 9212 2298
mp 9076 9186 9213
imp 2295 2286
imp 8882 8873
all 9216
imp 9205 9196
all 9218
all 9219
spec 1454 282 2298
spec 9220 142 9221
spec 9217 5 9222
spec 9215 1 9223
mp 1609 9224 2298
mp 1552 9225 9184
mp 1553 9226 2298
mp 1598 9214 9227
mp 9071 2298 2298
intro 9229
intro 9230
mp 9074 9228 9231
intro 9232
dne 9233
imp 8826 9080
imp 8866 2087
all 9236
imp 8882 9237
all 9238
imp 8901 584
all 9240
imp 9205 9241
all 9242
all 9243
spec 1461 282 2298
spec 9244 142 9245
spec 9239 127 9246
spec 9235 17 9247
mp 1570 9248 2298
mp 9070 9234 9249
mp 1329 9068 9250
imp 1586 1978
all 9252
imp 9253 5442
imp 5442 9253
imp 9255 89
imp 9254 9256
imp 1541 1542
all 9258
imp 8813 2278
all 9260
imp 2174 5225
all 9262
imp 9263 6470
imp 6470 9263
imp 9265 89
imp 9264 9266
imp 9267 89
imp 2184 9268
imp 9261 9269
imp 2096 9270
imp 2083 9271
imp 2889 2087
all 9273
imp 9274 1329
imp 1329 9274
imp 9276 89
imp 9275 9277
imp 9278 89
imp 2351 9279
imp 9091 9280
imp 2897 9281
imp 2345 9282
all 9283
imp 2974 584
all 9285
imp 9286 8202
imp 8202 9286
imp 9288 89
imp 9287 9289
imp 9290 89
imp 2445 9291
imp 9123 9292
imp 1234 9293
imp 2438 9294
all 9295
all 9296
spec 9170 5 9171
spec 9297 142 9298
spec 9284 127 9299
spec 9272 17 9300
mp 1552 9301 9184
mp 1553 9302 2298
imp 8826 9261
spec 9189 127 9210
spec 9304 17 9305
mp 1570 9306 2298
mp 9259 9303 9307
imp 8826 2286
spec 9217 127 9222
spec 9309 17 9310
mp 1570 9311 2298
mp 1552 9312 9184
mp 1553 9313 2298
mp 1559 9308 9314
mp 9254 2298 2298
intro 9316
intro 9317
mp 9257 9315 9318
intro 9319
dne 9320
imp 2295 9263
spec 9239 5 9246
spec 9322 1 9323
mp 1609 9324 2298
mp 9253 9321 9325
mp 5442 9251 9326
mp 1610 2298 9327
intro 9328
imp 1586 1471
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 1481 1598
imp 1552 9335
imp 9336 89
imp 9334 9337
imp 9338 89
imp 9339 89
imp 1469 9340
imp 9341 89
imp 9342 89
imp 1571 9343
imp 9344 89
imp 1468 1233
imp 2174 1471
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 1481 2184
imp 2083 9352
imp 9353 89
imp 9351 9354
imp 9355 89
imp 9356 89
imp 9346 9357
imp 9358 89
imp 9359 89
imp 2159 9360
imp 9361 89
imp 9362 1233
imp 8866 1471
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 1481 2351
imp 2345 9369
imp 9370 89
imp 9368 9371
imp 9372 89
imp 9373 89
imp 1469 9374
imp 9375 89
imp 9376 89
imp 8851 9377
imp 9378 89
imp 9379 1415
all 9380
spec 1496 282 2298
spec 9381 5 9382
spec 9363 1 9383
imp 206 1233
= 1379 5
imp 9386 89
imp 2174 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 207 2147
imp 2083 9393
imp 9394 89
imp 9392 9395
imp 9396 89
imp 9397 89
imp 9385 9398
imp 9399 89
imp 9400 89
imp 2159 9401
imp 9402 89
subst 9403 142 0 2298 2298
mp 9345 9384 9404
subst 1622 5 0 9405 5316
imp 1468 1350
imp 5314 89
imp 1541 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 1481 1559
imp 1552 9414
imp 9415 89
imp 9413 9416
imp 9417 89
imp 9418 89
imp 9407 9419
imp 9420 89
imp 9421 89
imp 1508 9422
imp 9423 89
imp 1468 1509
imp 8813 1471
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 9354
imp 9431 89
imp 9432 89
imp 9425 9433
imp 9434 89
imp 9435 89
imp 8798 9436
imp 9437 89
imp 9438 1509
spec 9381 127 9382
spec 9439 17 9440
imp 206 1509
= 4362 5
imp 9443 89
imp 8813 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
= 2142 142
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 207 9454
imp 2083 9455
imp 9456 89
imp 9449 9457
imp 9458 89
imp 9459 89
imp 9442 9460
imp 9461 89
imp 9462 89
imp 8798 9463
imp 9464 89
subst 9465 142 0 2298 2298
mp 9424 9441 9466
subst 8294 0 5 9406 9467
mp 1610 2298 9468
intro 9469
mp 1553 9329 9470
intro 9471
dne 9472
mp 1610 2298 9473
intro 9474
imp 2295 2159
imp 8882 8851
all 9477
imp 9205 8886
all 9479
all 9480
spec 1501 282 2298
spec 9481 142 9482
spec 9478 5 9483
spec 9476 1 9484
mp 1609 9485 2298
mp 1507 9486 2298
subst 1622 5 0 9487 5316
imp 8826 8798
spec 9478 127 9483
spec 9489 17 9490
mp 1570 9491 2298
mp 1507 9492 2298
subst 8294 0 5 9488 9493
mp 1610 2298 9494
intro 9495
mp 9060 9475 9496
intro 9497
dne 9498
intro 9499
intro 9500
gen 9501
gen 9502
gen 9503
gen 9504
gen 9505
gen 9506
mp 1618 9059 9507
intro 9508
mp 1414 2298 2298
intro 9510
mp 1435 2298 2298
intro 9512
intro 9513
mp 1437 2298 9514
intro 9515
dne 9516
mp 1435 9511 9517
intro 9518
mp 1423 2298 2298
intro 9520
intro 9521
mp 1437 2298 9522
intro 9523
dne 9524
mp 1423 9519 9525
intro 9526
mp 1438 2298 2298
intro 9528
intro 9529
mp 1440 2298 9530
intro 9531
dne 9532
mp 1438 9527 9533
intro 9534
mp 1417 2298 2298
intro 9536
intro 9537
mp 1440 2298 9538
intro 9539
dne 9540
mp 1417 9535 9541
intro 9542
mp 1441 2298 2298
intro 9544
intro 9545
mp 1443 2298 9546
intro 9547
dne 9548
mp 1441 9543 9549
intro 9550
mp 1416 2298 2298
intro 9552
intro 9553
mp 1443 2298 9554
intro 9555
dne 9556
mp 1416 9551 9557
intro 9558
mp 1444 9559 2298
intro 9560
intro 9561
gen 9562
gen 9563
gen 9564
gen 9565
mp 1502 9509 9566
intro 9567
mp 1468 2298 4030
intro 9569
mp 1484 2298 2298
intro 9571
intro 9572
mp 1486 2298 9573
intro 9574
dne 9575
mp 1484 9570 9576
intro 9577
mp 1476 2298 2298
intro 9579
intro 9580
mp 1486 2298 9581
intro 9582
dne 9583
mp 1476 9578 9584
intro 9585
mp 1487 2298 2298
intro 9587
intro 9588
mp 1489 2298 9589
intro 9590
dne 9591
mp 1487 9586 9592
intro 9593
mp 1469 2298 2298
intro 9595
intro 9596
mp 1489 2298 9597
intro 9598
dne 9599
mp 1469 9594 9600
intro 9601
mp 1490 2298 2298
intro 9603
intro 9604
mp 1492 2298 9605
intro 9606
dne 9607
mp 1490 9602 9608
intro 9609
mp 1467 2298 2298
intro 9611
intro 9612
mp 1492 2298 9613
intro 9614
dne 9615
mp 1467 9610 9616
intro 9617
mp 1493 9618 2298
intro 9619
gen 9620
gen 9621
gen 9622
mp 1497 9568 9623
intro 9624
spec 582 5 2298
imp 1378 1380
imp 1570 9627
imp 8813 2136
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 2150
imp 9634 89
imp 9635 89
imp 8799 9636
imp 9637 89
imp 9638 89
imp 8798 9639
imp 9640 89
imp 1541 1587
imp 9641 9642
all 9643
imp 2874 1233
imp 2336 2891
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 2905
imp 9651 89
imp 9652 89
imp 9645 9653
imp 9654 89
imp 9655 89
imp 2305 9656
imp 9657 89
imp 1011 2120
all 9659
all 9660
imp 9661 1046
imp 9662 89
imp 9663 89
imp 262 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 2278
imp 9658 9673
all 9674
all 9675
imp 2370 1233
imp 1180 2395
all 9678
all 9679
imp 9680 1367
imp 9681 89
imp 9682 89
imp 262 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 1381
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
= 2440 17
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 1387 9701
imp 2438 9702
imp 9703 89
imp 9696 9704
imp 9705 89
imp 9706 89
imp 1351 9707
imp 9708 89
imp 9709 89
imp 9677 9710
imp 9711 89
imp 8866 1280
imp 9712 9713
all 9714
all 9715
all 9716
spec 1409 142 2298
spec 9717 127 9718
spec 9676 17 9719
spec 9644 5 9720
spec 9628 1 9721
mp 1403 9722 2298
mp 1224 9723 2298
mp 1280 9626 9724
intro 9725
intro 9726
gen 9727
intro 9728
gen 9729
gen 9730
gen 9731
gen 9732
mp 1462 9625 9733
intro 9734
mp 1427 2298 2298
mp 1234 9736 2298
intro 9737
mp 1435 9738 9517
intro 9739
mp 1423 9740 9525
intro 9741
mp 1438 9742 9533
intro 9743
mp 1417 9744 9541
intro 9745
mp 1441 9746 9549
intro 9747
mp 1416 9748 9557
intro 9749
mp 1444 9750 2298
intro 9751
intro 9752
intro 9753
gen 9754
gen 9755
gen 9756
gen 9757
mp 1455 9735 9758
intro 9759
intro 9724
gen 9761
intro 9762
gen 9763
gen 9764
gen 9765
gen 9766
mp 1450 9760 9767
intro 9768
= 4326 142
imp 1354 1199
imp 9771 89
imp 9772 89
imp 262 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
= 649 1298
imp 9782 89
all 9783
imp 9784 89
+ 1303 142
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 9793 89
imp 1530 9794
imp 9795 89
imp 9796 89
imp 262 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 1541 119
imp 9805 9806
imp 8802 4190
imp 9808 89
imp 9809 89
imp 262 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 8813 119
imp 9818 9819
all 9820
imp 8855 1082
imp 9822 89
imp 9823 89
imp 262 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 8866 119
imp 9832 9833
all 9834
all 9835
spec 1098 282 2298
spec 9836 127 9837
spec 9821 1 9838
spec 9807 5 9839
mp 1378 9840 2298
mp 9781 9841 2298
subst 1542 1 5 9842 2298
intro 9843
mp 1380 2298 2298
intro 9845
intro 9846
mp 1382 2298 9847
intro 9848
dne 9849
mp 1380 9844 9850
intro 9851
mp 1378 2298 2298
intro 9853
intro 9854
mp 1382 2298 9855
intro 9856
dne 9857
mp 1378 9852 9858
intro 9859
mp 1383 9860 2298
mp 9770 2298 9861
intro 9862
gen 9863
mp 1385 2298 9864
intro 9865
dne 9866
intro 9867
mp 1394 2298 2298
intro 9869
intro 9870
mp 1396 2298 9871
intro 9872
dne 9873
mp 1394 9868 9874
intro 9875
mp 1386 2298 2298
intro 9877
intro 9878
mp 1396 2298 9879
intro 9880
dne 9881
mp 1386 9876 9882
intro 9883
mp 1397 2298 2298
intro 9885
intro 9886
mp 1399 2298 9887
intro 9888
dne 9889
mp 1397 9884 9890
intro 9891
mp 1351 2298 2298
intro 9893
intro 9894
mp 1399 2298 9895
intro 9896
dne 9897
mp 1351 9892 9898
intro 9899
mp 1400 2298 2298
intro 9901
intro 9902
mp 1402 2298 9903
intro 9904
dne 9905
mp 1400 9900 9906
intro 9907
mp 1349 2298 2298
intro 9909
intro 9910
mp 1402 2298 9911
intro 9912
dne 9913
mp 1349 9908 9914
intro 9915
mp 1403 9916 2298
intro 9917
intro 9918
gen 9919
gen 9920
gen 9921
gen 9922
gen 9923
mp 1410 9769 9924
intro 9925
imp 1279 89
all 9927
imp 770 1527
all 9929
all 9930
imp 9931 864
imp 9932 89
imp 9933 89
imp 262 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
spec 922 142 2298
spec 9945 5 9946
imp 2943 1527
all 9948
all 9949
imp 9950 2963
imp 9951 89
imp 9952 89
imp 262 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 770 2120
all 9964
all 9965
imp 9966 864
imp 9967 89
imp 9968 89
imp 262 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
spec 922 282 2298
spec 9980 142 9981
= 7474 282
imp 9983 89
all 9984
imp 9985 89
= 2142 127
imp 9987 89
all 9988
imp 9989 89
= 7474 1998
imp 9991 89
all 9992
imp 9993 89
* 7639 1
= 9995 163
imp 9996 89
all 9997
imp 9998 89
imp 9999 2350
imp 1234 10000
* 161 1
= 10002 1776
imp 10003 89
all 10004
imp 10005 89
imp 10006 927
imp 1387 10007
all 10008
spec 1243 5 2298
spec 10009 599 10010
spec 10001 17 10011
subst 5313 4326 142 2298 5321
subst 6483 4326 0 5319 10013
mp 1509 2298 10014
intro 10015
mp 5048 10012 10016
= 9995 5
imp 10018 89
all 10019
imp 10020 89
subst 10021 142 4326 10013 2298
mp 9994 10017 10022
mp 9990 2298 10023
intro 10024
= 7474 5
imp 10026 89
all 10027
imp 10028 89
= 9995 17
imp 10030 89
all 10031
imp 10032 89
imp 927 10021
imp 10033 10034
* 7821 1
= 10036 17
imp 10037 89
all 10038
imp 10039 89
= 10036 5
imp 10041 89
all 10042
imp 10043 89
imp 927 10044
imp 10040 10045
all 10046
spec 935 937 2298
spec 10047 1 10048
spec 10035 142 10049
= 184 2947
imp 10051 89
all 10052
imp 10053 89
imp 10054 1527
all 10055
all 10056
s 7821
+ 10058 1
s 876
* 10060 5
s 10061
= 10059 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 7821
= 17 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
imp 10075 89
imp 10057 10076
imp 10077 89
imp 10078 89
imp 262 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
= 649 599
imp 10088 89
all 10089
imp 10090 89
= 6514 606
imp 10092 89
all 10093
imp 10094 89
= 184 2399
imp 10096 89
all 10097
imp 10098 89
imp 10099 2120
all 10100
all 10101
* 282 1249
s 10103
+ 10104 1
s 1296
* 10106 5
s 10107
= 10105 10108
imp 10109 89
all 10110
imp 10111 89
* 1 10108
+ 10113 10103
= 17 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 10112 10119
imp 10120 89
imp 10121 89
imp 10102 10122
imp 10123 89
imp 10124 89
imp 262 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 2378 2120
all 10134
all 10135
imp 10136 2415
imp 10137 89
imp 10138 89
imp 262 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 10021
imp 10133 10148
imp 10095 10149
= 6567 777
imp 10151 89
all 10152
imp 10153 89
= 184 3235
imp 10155 89
all 10156
imp 10157 89
imp 10158 2322
all 10159
all 10160
s 2947
* 10162 5
s 10163
= 649 10164
imp 10165 89
all 10166
imp 10167 89
* 1 10164
+ 10169 142
= 17 10170
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 10168 10175
imp 10176 89
imp 10177 89
imp 10161 10178
imp 10179 89
imp 10180 89
imp 262 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 3231 2322
all 10190
all 10191
imp 10192 3251
imp 10193 89
imp 10194 89
imp 262 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 927
imp 10189 10204
imp 10154 10205
all 10206
= 6580 127
imp 10208 89
all 10209
imp 10210 89
s 1511
= 184 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 2395
all 10217
all 10218
s 2399
* 10220 5
s 10221
= 649 10222
imp 10223 89
all 10224
imp 10225 89
* 1 10222
+ 10227 142
= 17 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10226 10233
imp 10234 89
imp 10235 89
imp 10219 10236
imp 10237 89
imp 10238 89
imp 262 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 8901 927
imp 10247 10248
imp 10211 10249
all 10250
all 10251
imp 1180 2484
all 10253
all 10254
imp 10255 1199
imp 10256 89
imp 10257 89
imp 262 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 2498 927
imp 10266 10267
imp 147 10268
all 10269
all 10270
all 10271
spec 1231 599 2298
spec 10272 386 10273
spec 10252 282 10274
spec 10207 937 10275
spec 10150 1 10276
= 1503 142
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
spec 9181 127 9182
mp 10282 10283 2298
mp 10091 10277 10284
imp 1180 1527
all 10286
all 10287
imp 10288 1199
imp 10289 89
imp 10290 89
imp 262 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
* 127 1249
s 10300
+ 10301 1
= 10302 10108
imp 10303 89
all 10304
imp 10305 89
+ 10113 10300
= 17 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
imp 10306 10312
imp 10313 89
imp 10314 89
imp 10102 10315
imp 10316 89
imp 10317 89
imp 262 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 2134 10326
imp 770 2322
all 10328
all 10329
imp 10330 864
imp 10331 89
imp 10332 89
imp 262 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 880 2322
all 10342
all 10343
* 127 1511
s 10345
+ 10346 1
= 10347 889
imp 10348 89
all 10349
imp 10350 89
+ 894 10345
= 17 10352
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 10351 10357
imp 10358 89
imp 10359 89
imp 10344 10360
imp 10361 89
imp 10362 89
imp 262 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10341 10371
all 10372
spec 917 599 2298
spec 10373 127 10374
spec 10327 5 10375
mp 10299 10376 2298
mp 10087 10285 10377
mp 9961 10378 2298
mp 10029 10050 10379
imp 10147 1978
spec 10381 1 2298
mp 9961 10382 2298
mp 455 10380 10383
mp 9986 10025 10384
intro 10385
imp 2134 1542
spec 10387 5 2298
mp 10299 10388 2298
mp 9770 10386 10389
mp 89 2298 10390
intro 10391
gen 10392
mp 9963 9982 10393
intro 10394
dne 10395
mp 89 2298 10396
intro 10397
gen 10398
mp 9928 9947 10399
intro 10400
dne 10401
intro 10402
dne 10403
intro 10404
mp 1330 2298 10405
imp 10288 1367
imp 10407 89
imp 10408 89
imp 262 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
spec 9980 17 9981
imp 927 1432
imp 8128 10421
all 10422
spec 935 5 2298
spec 10423 1 10424
spec 933 142 10425
imp 9950 4190
imp 10427 89
imp 10428 89
imp 262 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
= 2097 282
imp 10438 89
all 10439
imp 10440 89
= 6514 2401
imp 10442 89
all 10443
imp 10444 89
+ 2406 282
= 17 10446
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
imp 10445 10451
imp 10452 89
imp 10453 89
imp 10136 10454
imp 10455 89
imp 10456 89
imp 262 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 2134 931
imp 10465 10466
imp 10441 10467
= 2300 599
imp 10469 89
all 10470
imp 10471 89
= 649 3237
imp 10473 89
all 10474
imp 10475 89
+ 3242 142
= 17 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 10476 10482
imp 10483 89
imp 10484 89
imp 10192 10485
imp 10486 89
imp 10487 89
imp 262 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 4177 2963
imp 10497 89
imp 10498 89
imp 262 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 927
imp 10496 10508
imp 10472 10509
all 10510
= 2366 127
imp 10512 89
all 10513
imp 10514 89
= 184 2306
imp 10516 89
all 10517
imp 10518 89
imp 10519 2395
all 10520
all 10521
* 10212 5
s 10523
= 649 10524
imp 10525 89
all 10526
imp 10527 89
* 1 10524
+ 10529 142
= 17 10530
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 10528 10535
imp 10536 89
imp 10537 89
imp 10522 10538
imp 10539 89
imp 10540 89
imp 262 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 10248
imp 10515 10550
all 10551
all 10552
spec 10272 282 10273
spec 10553 127 10554
spec 10511 5 10555
spec 10468 1 10556
mp 10281 10557 2298
mp 10437 10558 2298
mp 10417 10559 2298
mp 927 10426 10560
spec 453 17 2298
spec 10387 1 2298
mp 10417 10563 2298
mp 1380 10562 10564
intro 10565
mp 455 10561 10566
mp 6933 2298 10567
intro 10568
gen 10569
mp 10419 10420 10570
intro 10571
dne 10572
intro 10573
gen 10574
intro 10575
mp 1331 10406 10576
intro 10577
intro 10578
intro 10579
intro 10580
intro 10581
gen 10582
gen 10583
gen 10584
gen 10585
gen 10586
mp 1343 9926 10587
intro 10588
spec 343 1 2298
= 142 208
imp 10591 89
all 10592
spec 213 127 2298
mp 1387 10594 2298
= 163 17
* 163 208
= 10597 235
* 161 208
* 127 208
= 10599 10600
= 161 127
imp 10601 10602
* 1138 208
= 10604 236
= 1138 5
imp 10605 10606
all 10607
spec 244 163 2298
spec 10608 17 10609
spec 10603 1 10610
= 10002 341
* 161 282
= 10613 1
* 2199 17
= 10615 1
= 1283 6673
spec 66 142 2298
spec 10617 17 10618
subst 10616 161 1993 10619 2298
= 1 10615
* 5136 17
= 10622 1
* 142 1988
= 10624 1
* 4300 142
spec 4403 142 4404
= 10613 6673
spec 4363 5 4364
refl 5372
law 10630
subst 10628 163 4300 10629 10631
= 1 10613
* 142 70
= 10002 10634
spec 4390 5 4391
spec 10635 142 10636
subst 10633 5372 5363 10637 10631
subst 10625 5372 10626 10632 10638
subst 10625 10626 4322 10627 10639
* 142 5203
= 10641 1428
spec 10617 5 10618
refl 5386
law 10644
subst 10642 1776 4370 10643 10645
* 5136 1
* 142 1283
= 10647 10648
spec 4390 142 4391
spec 10649 5 10650
subst 10623 5386 5363 10646 10651
subst 10623 5363 4322 10640 10652
= 10615 1379
spec 10617 127 10618
refl 5346
law 10656
subst 10654 1870 4321 10655 10657
subst 10616 5360 4322 10653 10658
subst 10621 5346 4322 10659 10657
subst 10614 10626 4322 10627 10632
subst 10614 4322 5346 10660 10661
subst 10614 5346 1993 10620 10662
subst 10612 142 208 2298 10663
mp 10598 10611 10664
mp 10596 2298 10665
intro 10666
gen 10667
mp 10593 10595 10668
intro 10669
dne 10670
mp 924 10590 10671
intro 10672
mp 345 2298 10673
intro 10674
gen 10675
mp 1238 2298 10676
intro 10677
dne 10678
intro 10679
intro 10680
gen 10681
gen 10682
gen 10683
mp 1244 10589 10684
intro 10685
spec 9980 1 9981
= 6514 1298
imp 10688 89
all 10689
imp 10690 89
+ 1303 282
= 17 10692
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 10691 10697
imp 10698 89
imp 10699 89
imp 1530 10700
imp 10701 89
imp 10702 89
imp 262 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
= 4143 1298
imp 10712 89
all 10713
imp 10714 89
+ 1303 4141
= 17 10716
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 10715 10721
imp 10722 89
imp 10723 89
imp 1530 10724
imp 10725 89
imp 10726 89
imp 262 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
* 606 142
s 10736
+ 10737 1
= 10738 2949
imp 10739 89
all 10740
imp 10741 89
+ 2954 10736
= 17 10743
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 10742 10748
imp 10749 89
imp 10750 89
imp 8802 10751
imp 10752 89
imp 10753 89
imp 262 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 8813 8082
imp 10762 10763
= 649 2401
imp 10765 89
all 10766
imp 10767 89
+ 2406 142
= 17 10769
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 10768 10774
imp 10775 89
imp 10776 89
imp 9094 10777
imp 10778 89
imp 10779 89
imp 262 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 9105 119
imp 10788 10789
all 10790
imp 8890 1082
imp 10792 89
imp 10793 89
imp 262 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 8901 119
imp 10802 10803
all 10804
all 10805
spec 1098 599 2298
spec 10806 142 10807
spec 10791 341 10808
spec 10764 17 10809
imp 598 2120
all 10811
all 10812
s 6519
= 10738 10814
imp 10815 89
all 10816
imp 10817 89
* 1 10814
+ 10819 10736
= 17 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10818 10825
imp 10826 89
imp 10827 89
imp 10813 10828
imp 10829 89
imp 10830 89
imp 262 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
+ 1511 606
= 184 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 2120
all 10845
all 10846
s 7272
+ 10848 1
+ 810 282
s 10850
* 10851 5
s 10852
= 10849 10853
imp 10854 89
all 10855
imp 10856 89
* 1 10853
+ 10858 7272
= 17 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10857 10864
imp 10865 89
imp 10866 89
imp 10847 10867
imp 10868 89
imp 10869 89
imp 262 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 9672 10878
imp 4137 2322
all 10880
all 10881
s 6289
+ 10883 1
= 10884 4147
imp 10885 89
all 10886
imp 10887 89
+ 4152 6289
= 17 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10888 10894
imp 10895 89
imp 10896 89
imp 10882 10897
imp 10898 89
imp 10899 89
imp 262 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10341 10908
all 10909
= 6567 2949
imp 10911 89
all 10912
imp 10913 89
+ 2954 599
= 17 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10914 10920
imp 10921 89
imp 10922 89
imp 9950 10923
imp 10924 89
imp 10925 89
imp 262 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 770 2395
all 10935
all 10936
imp 10937 864
imp 10938 89
imp 10939 89
imp 262 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 4220 2395
all 10949
all 10950
imp 10951 4241
imp 10952 89
imp 10953 89
imp 262 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10948 10962
all 10963
all 10964
imp 10147 10965
imp 1134 2484
all 10967
all 10968
imp 10969 1158
imp 10970 89
imp 10971 89
imp 262 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 4132 10980
all 10981
all 10982
imp 10341 10983
all 10984
spec 1175 599 2298
spec 10985 282 10986
spec 10966 127 10987
mp 10934 10988 2298
spec 10910 5 10989
spec 10879 1 10990
mp 9942 10991 2298
subst 10839 562 142 2298 10992
mp 10735 10810 10993
mp 10711 10994 2298
= 341 341
= 1428 1776
imp 10997 89
spec 10998 1 2298
mp 10996 10999 5270
intro 11000
subst 1287 341 17 10995 11001
mp 1802 2298 11002
intro 11003
gen 11004
mp 9944 10687 11005
intro 11006
dne 11007
mp 345 2298 11008
intro 11009
gen 11010
mp 146 2298 11011
intro 11012
dne 11013
intro 11014
intro 11015
intro 11016
gen 11017
gen 11018
gen 11019
gen 11020
gen 11021
mp 1232 10686 11022
intro 11023
imp 880 1115
all 11025
all 11026
imp 11027 996
imp 11028 89
imp 11029 89
imp 262 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
+ 777 876
= 184 11039
imp 11040 89
all 11041
imp 11042 89
imp 11043 1115
all 11044
all 11045
+ 599 648
s 11047
* 11048 5
s 11049
= 1140 11050
imp 11051 89
all 11052
imp 11053 89
* 1 11050
+ 11055 1138
= 17 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11054 11061
imp 11062 89
imp 11063 89
imp 11046 11064
imp 11065 89
imp 11066 89
imp 262 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11038 11075
all 11076
imp 1171 11077
all 11078
imp 266 1027
all 11080
all 11081
imp 11082 968
imp 11083 89
imp 11084 89
imp 262 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
+ 606 0
= 184 11094
imp 11095 89
all 11096
imp 11097 89
imp 11098 1027
all 11099
all 11100
+ 282 0
s 11102
* 11103 5
s 11104
= 4063 11105
imp 11106 89
all 11107
imp 11108 89
* 1 11105
+ 11110 1870
= 17 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 11109 11116
imp 11117 89
imp 11118 89
imp 11101 11119
imp 11120 89
imp 11121 89
imp 262 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11093 11130
all 11131
ind 1171
+ 777 0
= 184 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 1115
all 11139
all 11140
+ 599 0
s 11142
* 11143 5
s 11144
= 752 11145
imp 11146 89
all 11147
imp 11148 89
* 1 11145
+ 11150 127
= 17 11151
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 11149 11156
imp 11157 89
imp 11158 89
imp 11141 11159
imp 11160 89
imp 11161 89
imp 262 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
= 1 69
imp 266 1115
all 11172
all 11173
imp 11174 968
imp 11175 89
imp 11176 89
imp 262 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 980
spec 982 127 2298
spec 11186 1 11187
mp 11093 11188 2298
subst 5504 1 51 11189 6778
spec 53 5 2298
subst 5480 51 1 11190 11191
refl 59
law 11193
subst 11171 59 5 11192 11194
imp 598 1115
all 11196
all 11197
= 6514 10814
imp 11199 89
all 11200
imp 11201 89
+ 10819 282
= 17 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11202 11208
imp 11209 89
imp 11210 89
imp 11198 11211
imp 11212 89
imp 11213 89
imp 262 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
+ 17 0
= 1 5953
add0 17
law 11225
refl 11223
law 11227
subst 11224 11223 17 11226 11228
subst 11222 17 11223 11229 2298
subst 11170 5 59 11195 11230
intro 11231
gen 11232
mp 11132 11133 11233
= 5 6673
imp 11235 89
imp 1279 11236
imp 11237 89
imp 11238 89
all 11239
= 184 1296
imp 11241 89
all 11242
imp 11243 89
imp 11244 1265
all 11245
all 11246
s 650
* 11248 5
s 11249
= 752 11250
imp 11251 89
all 11252
imp 11253 89
* 1 11250
+ 11255 127
= 17 11256
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
imp 11254 11261
imp 11262 89
imp 11263 89
imp 11247 11264
imp 11265 89
imp 11266 89
imp 262 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
= 5 7309
imp 11276 89
imp 10417 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11275 11282
imp 880 1527
all 11284
all 11285
imp 11286 996
imp 11287 89
imp 11288 89
imp 262 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
= 5 7302
imp 11298 89
imp 9672 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11297 11304
all 11305
spec 1068 142 2298
spec 11306 5 11307
spec 11283 1 11308
mp 11038 11309 2298
+ 810 1296
= 184 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 1265
all 11316
all 11317
* 599 142
s 11319
+ 11320 1
+ 606 650
s 11322
* 11323 5
s 11324
= 11321 11325
imp 11326 89
all 11327
imp 11328 89
* 1 11325
+ 11330 11319
= 17 11331
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 11329 11336
imp 11337 89
imp 11338 89
imp 11318 11339
imp 11340 89
imp 11341 89
imp 262 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
+ 1249 2947
= 184 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 1527
all 11356
all 11357
s 11039
* 11359 5
s 11360
= 752 11361
imp 11362 89
all 11363
imp 11364 89
* 1 11361
+ 11366 127
= 17 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11365 11372
imp 11373 89
imp 11374 89
imp 11358 11375
imp 11376 89
imp 11377 89
imp 262 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
* 341 282
* 1776 599
= 11388 1
* 127 6673
* 142 937
= 11391 1428
subst 1622 5 6673 2298 5316
refl 11390
law 11394
subst 11392 6673 5 11393 11395
* 1 884
= 1 11391
= 11391 1
* 1058 282
spec 4373 282 4374
= 11388 7309
refl 11387
law 11403
subst 11402 341 1058 4379 11404
= 1 11388
spec 4386 282 4392
subst 11406 11387 11390 11407 11404
subst 11399 11387 11400 11405 11408
subst 11399 11400 11397 11401 11409
subst 11398 11390 11397 11410 11395
subst 11389 11400 11397 11401 11405
subst 11389 11397 11390 11411 11412
subst 11389 11390 163 11396 11413
imp 598 1527
all 11415
all 11416
* 10736 810
s 11418
+ 11419 1
= 11420 10814
imp 11421 89
all 11422
imp 11423 89
+ 10819 11418
= 17 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11424 11430
imp 11431 89
imp 11432 89
imp 11417 11433
imp 11434 89
imp 11435 89
imp 262 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
s 148
+ 142 183
+ 282 127
s 11447
= 11448 1
+ 51 7967
+ 282 386
= 1 11451
= 11451 1
+ 51 17
+ 142 11454
+ 51 127
+ 282 11456
= 11457 1
+ 51 148
+ 51 11447
= 11460 319
spec 7414 17 7415
refl 11459
law 11463
subst 11461 148 7967 11462 11464
+ 282 319
+ 51 1344
= 11466 11467
spec 7659 51 7660
spec 11468 17 11469
subst 11458 11459 11450 11465 11470
= 11451 1344
= 386 1
+ 17 51
spec 7703 51 7704
+ 127 51
= 1 11476
= 11476 1
s 11223
s 5953
= 11480 208
refl 11479
law 11482
subst 11481 11223 17 11226 11483
addS 17 0
law 11485
subst 11478 11479 183 11484 11486
refl 11474
law 11488
subst 11477 11474 183 11487 11489
subst 11473 11474 11454 11475 11490
refl 11446
law 11492
subst 11472 183 11454 11491 11493
subst 11453 11455 11450 11471 11494
subst 11452 11446 11450 11495 11493
+ 7967 51
+ 127 282
+ 11498 51
= 11499 1
+ 51 142
+ 17 11501
+ 127 319
+ 51 128
= 11503 11504
+ 142 8
+ 5 143
= 11506 11507
all 11508
spec 34 17 2298
spec 11509 51 11510
spec 11505 142 11511
+ 142 51
+ 17 11513
+ 282 51
+ 127 11515
= 11516 128
spec 7414 51 7415
refl 11514
law 11519
subst 11517 11513 11501 11518 11520
+ 11498 1
+ 127 1344
= 11522 11523
= 8183 11506
all 11525
spec 23 17 2298
spec 11526 142 11527
spec 11524 51 11528
subst 11500 11514 11502 11521 11529
subst 11500 11502 11450 11512 11530
s 7967
= 1 11499
+ 7967 0
s 11534
+ 11498 0
s 11536
= 11537 208
add0 7967
law 11539
refl 11535
law 11541
subst 11538 11534 7967 11540 11542
addS 7967 0
law 11544
subst 11500 11535 11532 11543 11545
refl 11497
law 11547
subst 11533 11497 11532 11546 11548
= 11448 208
refl 11445
law 11551
subst 11550 148 7967 11462 11552
subst 11449 11532 11497 11549 11553
subst 11449 11497 11450 11531 11554
subst 11449 11450 11446 11496 11555
+ 810 606
= 184 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 1265
all 11562
all 11563
+ 606 282
s 11565
* 11566 5
s 11567
= 4143 11568
imp 11569 89
all 11570
imp 11571 89
* 1 11568
+ 11573 4141
= 17 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11572 11579
imp 11580 89
imp 11581 89
imp 11564 11582
imp 11583 89
imp 11584 89
imp 262 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
+ 1249 777
= 184 11594
imp 11595 89
all 11596
imp 11597 89
imp 11598 1527
all 11599
all 11600
s 1130
* 11602 5
s 11603
= 752 11604
imp 11605 89
all 11606
imp 11607 89
* 1 11604
+ 11609 127
= 17 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 11608 11615
imp 11616 89
imp 11617 89
imp 11601 11618
imp 11619 89
imp 11620 89
imp 262 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
s 11594
= 184 11630
imp 11631 89
all 11632
imp 11633 89
imp 11634 1527
all 11635
all 11636
s 7783
+ 11638 1
s 11602
* 11640 5
s 11641
= 11639 11642
imp 11643 89
all 11644
imp 11645 89
* 1 11642
+ 11647 7783
= 17 11648
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
imp 11646 11653
imp 11654 89
imp 11655 89
imp 11637 11656
imp 11657 89
imp 11658 89
imp 262 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11629 11667
imp 880 2120
all 11669
all 11670
= 10302 889
imp 11672 89
all 11673
imp 11674 89
+ 894 10300
= 17 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11675 11681
imp 11682 89
imp 11683 89
imp 11671 11684
imp 11685 89
imp 11686 89
imp 262 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 9977 11695
all 11696
spec 917 282 2298
spec 11697 148 11698
spec 11668 341 11699
= 10849 11604
imp 11701 89
all 11702
imp 11703 89
+ 11609 7272
= 17 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 11704 11710
imp 11711 89
imp 11712 89
imp 11601 11713
imp 11714 89
imp 11715 89
imp 262 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 10417 11724
spec 11725 1 2298
mp 1279 11726 2298
mp 11593 11700 11727
subst 11444 11445 11446 11556 11728
subst 11386 11387 163 11414 11729
intro 11730
mp 11235 2298 2298
intro 11732
intro 11733
mp 11237 2298 11734
intro 11735
dne 11736
mp 11235 11731 11737
intro 11738
mp 1279 2298 2298
intro 11740
intro 11741
mp 11237 2298 11742
intro 11743
dne 11744
mp 1279 11739 11745
intro 11746
mp 11238 11747 2298
mp 11350 2298 11748
intro 11749
gen 11750
mp 11240 11310 11751
intro 11752
dne 11753
intro 11754
gen 11755
intro 11756
gen 11757
mp 11079 11234 11758
intro 11759
gen 11760
gen 11761
gen 11762
mp 1176 11024 11763
intro 11764
imp 11244 1027
all 11766
all 11767
= 649 11250
imp 11769 89
all 11770
imp 11771 89
+ 11255 142
= 17 11773
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 11772 11778
imp 11779 89
imp 11780 89
imp 11768 11781
imp 11782 89
imp 11783 89
imp 262 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11768 11264
imp 11793 89
imp 11794 89
imp 262 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 119
imp 11792 11804
all 11805
all 11806
imp 1097 11807
all 11808
imp 266 860
all 11810
all 11811
= 649 249
imp 11813 89
all 11814
imp 11815 89
+ 254 142
= 17 11817
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 11816 11822
imp 11823 89
imp 11824 89
imp 11812 11825
imp 11826 89
imp 11827 89
imp 262 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11812 968
imp 11837 89
imp 11838 89
imp 262 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 11847 119
imp 11836 11848
all 11849
all 11850
ind 1097
imp 11093 980
spec 982 17 2298
spec 11853 1 11854
mp 11847 11855 2298
subst 5504 1 51 11856 6778
spec 11853 5 11854
mp 11836 11858 2298
subst 1885 51 1 11857 11859
intro 11860
intro 11861
gen 11862
gen 11863
mp 11851 11852 11864
imp 1183 1367
imp 11866 89
imp 11867 89
imp 262 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
= 17 4362
imp 11877 89
imp 11876 11878
imp 11879 89
imp 11880 89
all 11881
imp 10054 1115
all 11883
all 11884
= 752 10062
imp 11886 89
all 11887
imp 11888 89
+ 10067 127
= 17 11890
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 11889 11895
imp 11896 89
imp 11897 89
imp 11885 11898
imp 11899 89
imp 11900 89
imp 262 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 1323 11236
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11909 11914
imp 880 1265
all 11916
all 11917
imp 11918 996
imp 11919 89
imp 11920 89
imp 262 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 1586 11277
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11929 11934
all 11935
spec 1068 127 2298
spec 11936 17 11937
spec 11915 5 11938
mp 11792 11939 2298
= 17 6673
imp 11941 89
imp 1323 11942
imp 11943 89
imp 11944 89
all 11945
= 649 10062
imp 11947 89
all 11948
imp 11949 89
+ 10067 142
= 17 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11950 11956
imp 11957 89
imp 11958 89
imp 11885 11959
imp 11960 89
imp 11961 89
imp 262 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 10099 1265
all 11971
all 11972
= 752 10108
imp 11974 89
all 11975
imp 11976 89
+ 10113 127
= 17 11978
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
imp 11977 11983
imp 11984 89
imp 11985 89
imp 11973 11986
imp 11987 89
imp 11988 89
imp 262 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 9961 11277
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 11997 12002
spec 11306 127 11307
spec 12003 5 12004
mp 11970 12005 2298
= 127 17
= 7283 1
mp 11941 2298 2298
intro 12009
intro 12010
mp 11943 2298 12011
intro 12012
dne 12013
subst 1659 17 6673 12014 6815
= 7283 7309
imp 1295 9794
imp 12017 89
imp 12018 89
imp 262 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
= 6514 2949
imp 12028 89
all 12029
imp 12030 89
+ 2954 282
= 17 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12031 12037
imp 12038 89
imp 12039 89
imp 9950 12040
imp 12041 89
imp 12042 89
imp 262 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 9961 1885
imp 12051 12052
imp 10136 10777
imp 12054 89
imp 12055 89
imp 262 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 10147 119
imp 12064 12065
all 12066
spec 12067 5 2298
spec 12053 1 12068
= 127 283
imp 12070 89
imp 12027 12071
mp 12027 2298 2298
intro 12073
intro 12074
mp 12072 2298 12075
intro 12076
dne 12077
mp 12027 12069 12078
mp 1323 2298 2298
intro 12080
intro 12081
mp 11943 2298 12082
intro 12083
dne 12084
mp 1323 12079 12085
refl 283
law 12087
subst 12016 5 1 12086 12088
subst 12008 6673 17 12015 12089
mp 12070 2298 2298
intro 12091
intro 12092
mp 12072 2298 12093
intro 12094
dne 12095
subst 8294 283 17 12090 12096
mp 12007 2298 12097
intro 12098
gen 12099
mp 11946 12006 12100
intro 12101
dne 12102
mp 37 2298 12103
intro 12104
gen 12105
mp 11882 11940 12106
intro 12107
dne 12108
intro 12109
intro 12110
gen 12111
gen 12112
intro 12113
gen 12114
mp 11809 11865 12115
gen 12116
mp 1099 11765 12117
intro 12118
imp 11882 89
= 127 6673
imp 12121 89
imp 1323 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
* 650 17
s 12128
= 7 12129
imp 12130 89
all 12131
imp 12132 89
* 1 12129
+ 12134 5
= 127 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12133 12140
imp 12141 89
imp 12142 89
all 12143
= 282 274
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 272 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
all 12154
spec 423 5 2298
spec 12155 1 12156
spec 421 127 12157
= 142 7309
imp 12159 89
imp 9961 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
spec 12163 1 2298
= 142 255
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 253 12171
imp 12172 89
= 599 274
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 272 12178
imp 12179 89
= 599 1107
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 1106 12185
imp 12186 89
imp 12180 12187
imp 1180 12188
all 12189
all 12190
= 184 1185
imp 12192 89
all 12193
imp 12194 89
+ 1190 17
= 142 12196
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 12195 12201
imp 12202 89
imp 12203 89
imp 12191 12204
imp 12205 89
imp 12206 89
imp 12173 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
spec 1321 17 2298
* 51 17
s 12214
= 247 12215
imp 12216 89
all 12217
imp 12218 89
* 1 12215
+ 12220 51
= 127 12221
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 12219 12226
imp 12227 89
* 286 142
s 12229
= 1014 12230
imp 12231 89
all 12232
imp 12233 89
* 1 12230
+ 12235 1012
= 282 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 12234 12241
imp 12242 89
imp 834 12243
imp 1011 12244
all 12245
all 12246
imp 12247 12143
imp 12248 89
imp 12249 89
imp 12228 12250
imp 12251 89
spec 12210 5 2298
mp 12228 2298 2298
= 752 2947
imp 12255 89
all 12256
imp 12257 89
= 7 471
imp 12259 89
all 12260
imp 12261 89
* 1 471
+ 12263 5
= 599 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12262 12269
imp 12270 89
s 386
* 12272 282
s 12273
= 1102 12274
imp 12275 89
all 12276
imp 12277 89
* 1 12274
+ 12279 1100
= 599 12280
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
imp 12278 12285
imp 12286 89
imp 12271 12287
imp 12258 12288
* 286 599
s 12290
= 1252 12291
imp 12292 89
all 12293
imp 12294 89
* 1 12291
+ 12296 1250
= 606 12297
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 12295 12302
imp 12303 89
imp 615 12304
imp 10099 12305
all 12306
spec 12307 5 2298
spec 12289 1 12308
= 2097 1296
imp 12310 89
all 12311
imp 12312 89
= 2300 5
imp 12314 89
all 12315
imp 12316 89
imp 12317 5558
imp 6263 12318
= 649 17
imp 12320 89
all 12321
imp 12322 89
imp 123 6426
imp 12323 12324
all 12325
spec 140 6 2298
spec 12326 599 12327
spec 12319 876 12328
mp 1011 12329 2298
spec 117 599 2298
mp 12313 12330 12331
mp 11244 12309 12332
mp 834 12333 2298
intro 12334
intro 12335
gen 12336
gen 12337
mp 12247 2298 12338
mp 12142 12339 2298
intro 12340
mp 12249 12254 12341
intro 12342
mp 12252 12253 12343
intro 12344
mp 12212 12213 12345
intro 12346
mp 1323 2298 12347
* 11248 17
s 12349
= 939 12350
imp 12351 89
all 12352
imp 12353 89
* 1 12350
+ 12355 937
= 127 12356
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 12354 12361
imp 12362 89
= 649 12350
imp 12364 89
all 12365
imp 12366 89
+ 12355 142
= 127 12368
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 12367 12373
imp 12374 89
* 10060 127
s 12376
= 6514 12377
imp 12378 89
all 12379
imp 12380 89
* 1 12377
+ 12382 282
= 142 12383
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
imp 12381 12388
imp 12389 89
= 7 12377
imp 12391 89
all 12392
imp 12393 89
+ 12382 5
= 142 12395
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 12394 12400
imp 12401 89
imp 12402 8294
imp 12390 12403
* 10106 142
s 12405
= 184 12406
imp 12407 89
all 12408
imp 12409 89
* 1 12406
+ 12411 17
= 282 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12410 12417
imp 12418 89
= 7 12406
imp 12420 89
all 12421
imp 12422 89
+ 12411 5
= 282 12424
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
imp 12423 12429
imp 12430 89
imp 12431 119
imp 12419 12432
all 12433
= 184 471
imp 12435 89
all 12436
imp 12437 89
+ 12263 17
= 599 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 12438 12444
imp 12445 89
imp 12271 119
imp 12446 12447
all 12448
all 12449
= 606 549
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 547 12455
imp 12456 89
= 606 704
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 703 12462
imp 12463 89
imp 12464 119
imp 12457 12465
all 12466
all 12467
all 12468
spec 717 17 2298
spec 12469 5 12470
spec 12450 648 12471
spec 12434 127 12472
spec 12404 6673 12473
mp 12375 12474 2298
= 6514 650
imp 12476 89
all 12477
imp 12478 89
= 6567 876
imp 12480 89
all 12481
imp 12482 89
* 876 127
s 12484
= 7 12485
imp 12486 89
all 12487
imp 12488 89
* 1 12485
+ 12490 5
= 142 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12489 12496
imp 12497 89
= 847 12377
imp 12499 89
all 12500
imp 12501 89
+ 12382 845
= 142 12503
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 12502 12508
imp 12509 89
imp 12498 12510
imp 12483 12511
imp 11244 12244
all 12513
spec 12514 142 2298
spec 12512 1 12515
spec 107 648 2298
mp 12479 12516 12517
mp 12142 12518 2298
mp 12363 12475 12519
mp 12121 12348 12520
intro 12521
mp 12124 12166 12522
intro 12523
mp 12165 2298 12524
intro 12525
gen 12526
mp 12144 12158 12527
intro 12528
dne 12529
intro 12530
mp 995 2298 2298
intro 12532
intro 12533
mp 997 2298 12534
intro 12535
dne 12536
mp 995 12531 12537
intro 12538
mp 883 2298 2298
intro 12540
intro 12541
mp 997 2298 12542
intro 12543
dne 12544
mp 883 12539 12545
intro 12546
mp 998 2298 2298
intro 12548
intro 12549
mp 1000 2298 12550
intro 12551
dne 12552
mp 998 12547 12553
intro 12554
mp 262 2298 2298
intro 12556
intro 12557
mp 1000 2298 12558
intro 12559
dne 12560
mp 262 12555 12561
intro 12562
mp 1001 12563 2298
mp 12127 2298 12564
intro 12565
gen 12566
mp 1003 2298 12567
intro 12568
dne 12569
mp 12120 2298 12570
intro 12571
gen 12572
mp 1006 2298 12573
intro 12574
dne 12575
intro 12576
gen 12577
gen 12578
gen 12579
mp 1069 12119 12580
intro 12581
= 5 51
= 17 51
= 649 12215
imp 12585 89
all 12586
imp 12587 89
+ 12220 142
= 127 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12588 12594
imp 12595 89
= 7 12215
imp 12597 89
all 12598
imp 12599 89
+ 12220 5
= 127 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12600 12606
imp 12607 89
imp 12608 6208
imp 12596 12609
* 51 127
s 12611
= 184 12612
imp 12613 89
all 12614
imp 12615 89
* 1 12612
+ 12617 17
= 142 12618
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 12616 12623
imp 12624 89
= 7 12612
imp 12626 89
all 12627
imp 12628 89
+ 12617 5
= 142 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12629 12635
imp 12636 89
imp 12637 119
imp 12625 12638
all 12639
= 599 549
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 547 12645
imp 12646 89
= 599 704
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 703 12652
imp 12653 89
imp 12654 119
imp 12647 12655
all 12656
all 12657
all 12658
spec 717 5 2298
spec 12659 1 12660
spec 715 0 12661
spec 12640 17 12662
spec 12610 51 12663
mp 967 12664 2298
mp 262 12665 2298
intro 12666
mp 967 2298 2298
intro 12668
intro 12669
mp 969 2298 12670
intro 12671
dne 12672
mp 967 12667 12673
intro 12674
mp 955 2298 2298
intro 12676
intro 12677
mp 969 2298 12678
intro 12679
dne 12680
mp 955 12675 12681
intro 12682
mp 970 2298 2298
intro 12684
intro 12685
mp 972 2298 12686
intro 12687
dne 12688
mp 970 12683 12689
intro 12690
mp 972 2298 12558
intro 12692
dne 12693
mp 262 12691 12694
intro 12695
mp 973 12696 2298
mp 12584 2298 12697
intro 12698
gen 12699
mp 975 2298 12700
intro 12701
dne 12702
mp 12583 2298 12703
intro 12704
gen 12705
mp 978 2298 12706
intro 12707
dne 12708
intro 12709
gen 12710
gen 12711
mp 983 12582 12712
intro 12713
= 4385 17
spec 8160 59 2298
* 282 69
= 12717 1
* 5203 5
= 12719 1
= 12719 64
refl 4384
law 12722
subst 12721 1776 127 2298 12723
subst 12720 341 17 2298 12724
= 1 12719
* 282 70
= 5204 12727
* 5212 1
* 599 59
= 12729 12730
all 12731
spec 86 142 2298
spec 12732 5 12733
spec 12728 1 12734
subst 12726 4384 4385 12735 12723
subst 12718 4384 17 12725 12736
mp 12715 12716 12737
intro 12738
mp 8162 2298 12739
intro 12740
gen 12741
mp 344 2298 12742
intro 12743
dne 12744
mp 8128 2298 12745
intro 12746
gen 12747
mp 344 2298 12748
intro 12749
dne 12750
intro 12751
intro 12752
gen 12753
gen 12754
gen 12755
mp 936 12714 12756
intro 12757
imp 1007 89
all 12759
imp 12760 89
imp 921 12761
all 12762
imp 979 89
all 12764
imp 12765 89
ind 921
spec 12764 51 2298
spec 317 1 2298
mp 317 12768 12769
intro 12770
mp 12766 12767 12771
imp 11803 89
all 12773
imp 12774 89
spec 12773 1379 2298
s 5049
+ 12777 1
= 12778 11250
imp 12779 89
all 12780
imp 12781 89
+ 11255 5049
= 17 12783
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12782 12788
imp 12789 89
imp 12790 89
imp 11768 12791
imp 12792 89
imp 12793 89
imp 262 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 1057 12802
s 7351
+ 12804 1
= 12805 889
imp 12806 89
all 12807
imp 12808 89
+ 894 7351
= 17 12810
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 12809 12815
imp 12816 89
imp 12817 89
imp 11027 12818
imp 12819 89
imp 12820 89
imp 262 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 1129 12829
all 12830
spec 917 17 2298
spec 12831 5 12832
spec 12803 1 12833
mp 875 12834 2298
mp 914 12776 12835
intro 12836
mp 12775 2298 12837
intro 12838
gen 12839
mp 920 2298 12840
intro 12841
dne 12842
intro 12843
gen 12844
mp 12763 12772 12845
gen 12846
mp 923 12758 12847
intro 12848
s 5063
+ 12850 1
= 12851 11250
imp 12852 89
all 12853
imp 12854 89
+ 11255 5063
= 17 12856
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
imp 12855 12861
imp 12862 89
imp 12863 89
imp 11768 12864
imp 12865 89
imp 12866 89
imp 262 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
s 5161
+ 12876 1
= 12877 10062
imp 12878 89
all 12879
imp 12880 89
+ 10067 5161
= 17 12882
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 12881 12887
imp 12888 89
imp 12889 89
imp 11885 12890
imp 12891 89
imp 12892 89
imp 262 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
= 7 468
imp 12902 89
all 12903
imp 12904 89
* 1 468
+ 12906 5
= 599 12907
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 12905 12912
imp 12913 89
imp 12914 281
imp 10054 12915
all 12916
all 12917
imp 12918 89
imp 12889 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 615 281
imp 10099 12927
all 12928
all 12929
imp 12930 89
imp 11985 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
= 810 779
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
imp 776 12944
imp 12945 89
imp 12946 281
imp 770 12947
all 12948
all 12949
imp 12950 89
imp 766 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
all 12959
all 12960
spec 802 5 2298
spec 12961 1 12962
spec 800 386 12963
spec 12939 1993 12964
* 599 777
s 12966
+ 12967 1
= 12968 10108
imp 12969 89
all 12970
imp 12971 89
+ 10113 12966
= 17 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 12972 12978
imp 12979 89
imp 12980 89
imp 11973 12981
imp 12982 89
imp 12983 89
imp 262 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 10158 1527
all 12993
all 12994
* 606 810
s 12996
+ 12997 1
= 12998 10164
imp 12999 89
all 13000
imp 13001 89
+ 10169 12996
= 17 13003
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 13002 13008
imp 13009 89
imp 13010 89
imp 12995 13011
imp 13012 89
imp 13013 89
imp 262 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
= 127 255
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
imp 253 13027
imp 13028 89
= 282 1257
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 1256 13034
imp 13035 89
imp 12151 13036
imp 10099 13037
all 13038
all 13039
= 127 12973
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 12972 13045
imp 13046 89
imp 13047 89
imp 13040 13048
imp 13049 89
imp 13050 89
imp 13029 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
spec 13020 5 2298
spec 13054 1 2298
= 247 12612
imp 13059 89
all 13060
imp 13061 89
+ 12617 51
= 142 13063
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 13062 13068
imp 13069 89
= 319 876
imp 13071 89
all 13072
imp 13073 89
= 319 1296
imp 13075 89
all 13076
imp 13077 89
* 51 142
s 13079
= 7 13080
imp 13081 89
all 13082
imp 13083 89
* 1 13080
+ 13085 5
= 282 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13084 13091
imp 13092 89
imp 13093 12608
imp 13078 13094
spec 12917 0 2298
spec 13095 51 13096
spec 323 282 2298
mp 13074 13097 13098
mp 13070 13099 2298
mp 262 2298 13100
= 5 606
imp 13102 89
* 286 282
s 13104
= 1102 13105
imp 13106 89
all 13107
imp 13108 89
* 1 13105
+ 13110 1100
= 599 13111
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 13109 13116
imp 13117 89
+ 286 1
= 13119 2947
imp 13120 89
all 13121
imp 13122 89
+ 12272 1
= 13124 2399
imp 13125 89
all 13126
imp 13127 89
* 12272 599
s 13129
= 7 13130
imp 13131 89
all 13132
imp 13133 89
* 1 13130
+ 13135 5
= 606 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13134 13141
imp 13142 89
* 12272 142
s 13144
= 7 13145
imp 13146 89
all 13147
imp 13148 89
* 1 13145
+ 13150 5
= 282 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13149 13156
imp 13157 89
imp 13143 13158
imp 13128 13159
imp 786 12914
imp 10158 13161
all 13162
spec 13163 6 2298
spec 13160 7676 13164
= 13124 6
imp 13166 89
all 13167
imp 13168 89
imp 5558 13169
spec 190 6 2298
spec 13170 606 13171
mp 1180 13172 2298
mp 13123 13165 13173
* 386 599
s 13175
= 7 13176
imp 13177 89
all 13178
imp 13179 89
* 1 13176
+ 13181 5
= 606 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 13180 13187
imp 13188 89
= 1252 13130
imp 13190 89
all 13191
imp 13192 89
+ 13135 1250
= 606 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13193 13199
imp 13200 89
imp 13189 13201
imp 6288 13202
* 286 606
s 13204
= 1514 13205
imp 13206 89
all 13207
imp 13208 89
* 1 13205
+ 13210 1512
= 777 13211
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 13209 13216
imp 13217 89
imp 786 13218
imp 2943 13219
all 13220
spec 13221 5 2298
spec 13203 1 13222
mp 1180 13223 2298
all 13163
imp 10216 820
all 13226
all 13227
= 752 2399
imp 13229 89
all 13230
imp 13231 89
imp 711 13189
imp 13232 13233
imp 13228 13234
s 2104
= 184 13236
imp 13237 89
all 13238
imp 13239 89
* 183 810
s 13241
= 7 13242
imp 13243 89
all 13244
imp 13245 89
* 1 13242
+ 13247 5
= 1249 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13246 13253
imp 13254 89
imp 13255 786
imp 13240 13256
all 13257
all 13258
imp 12914 786
imp 10158 13260
imp 13259 13261
all 13262
* 183 1249
s 13264
= 7 13265
imp 13266 89
all 13267
imp 13268 89
* 1 13265
+ 13270 5
= 1511 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13269 13276
imp 13277 89
imp 13278 819
imp 598 13279
all 13280
all 13281
imp 615 819
imp 827 13283
imp 13282 13284
all 13285
all 13286
* 183 1511
s 13288
= 7 13289
imp 13290 89
all 13291
imp 13292 89
* 1 13289
+ 13294 5
= 2104 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13293 13300
imp 13301 89
= 1249 608
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 605 13307
imp 13308 89
imp 13302 13309
imp 598 13310
all 13311
all 13312
= 777 730
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 728 13318
imp 13319 89
imp 13320 13255
imp 827 13321
imp 13313 13322
all 13323
all 13324
all 13325
* 183 2104
s 13327
= 7 13328
imp 13329 89
all 13330
imp 13331 89
* 1 13328
+ 13333 5
= 2306 13334
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 13332 13339
imp 13340 89
imp 13341 615
imp 598 13342
all 13343
all 13344
imp 834 13278
imp 827 13346
imp 13345 13347
all 13348
all 13349
all 13350
all 13351
= 2379 812
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 809 13357
imp 13358 89
imp 13359 615
imp 598 13360
all 13361
all 13362
= 2104 608
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
imp 605 13368
imp 13369 89
imp 834 13370
imp 827 13371
imp 13363 13372
all 13373
all 13374
all 13375
all 13376
all 13377
spec 843 282 2298
spec 13378 142 13379
spec 13352 127 13380
spec 13326 17 13381
spec 13287 1296 13382
spec 13263 5 13383
spec 13235 1 13384
mp 13225 13385 2298
mp 10054 13386 2298
mp 281 13387 2298
mp 12914 13224 13388
mp 13118 13174 13389
intro 13390
= 25 777
imp 13392 89
all 13393
imp 13394 89
imp 1886 5558
imp 136 13396
spec 225 5 2298
spec 13397 606 13398
= 752 6
imp 13400 89
all 13401
imp 13402 89
imp 13403 136
spec 355 5 2298
spec 13404 606 13405
mp 10054 13406 2298
mp 13395 13399 13407
mp 13103 13408 2298
mp 1180 13391 13409
mp 1114 2298 13410
intro 13411
* 17 1249
s 13413
+ 13414 1
s 6
* 13416 142
s 13417
= 13415 13418
imp 13419 89
all 13420
imp 13421 89
* 1 13418
+ 13423 13413
= 282 13424
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 13422 13429
imp 13430 89
subst 1622 5 606 2298 5316
* 10220 142
s 13433
= 1252 13434
imp 13435 89
all 13436
imp 13437 89
* 1 13434
+ 13439 1250
= 282 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13438 13445
imp 13446 89
* 2947 127
s 13448
= 7 13449
imp 13450 89
all 13451
imp 13452 89
* 1 13449
+ 13454 5
= 142 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 13453 13460
imp 13461 89
= 6580 13449
imp 13463 89
all 13464
imp 13465 89
+ 13454 606
= 142 13467
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
imp 13466 13472
imp 13473 89
+ 2947 1
* 2399 142
s 13476
= 13475 13477
imp 13478 89
all 13479
imp 13480 89
* 1 13477
+ 13482 777
= 282 13483
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 13481 13488
imp 13489 89
= 7 13477
imp 13491 89
all 13492
imp 13493 89
+ 13482 5
= 282 13495
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 13494 13500
imp 13501 89
imp 13502 6613
imp 13490 13503
* 3235 282
s 13505
= 184 13506
imp 13507 89
all 13508
imp 13509 89
* 1 13506
+ 13511 17
= 599 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13510 13517
imp 13518 89
= 7 13506
imp 13520 89
all 13521
imp 13522 89
+ 13511 5
= 599 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13523 13529
imp 13530 89
imp 13531 119
imp 13519 13532
all 13533
= 184 13176
imp 13535 89
all 13536
imp 13537 89
+ 13181 17
= 606 13539
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 13538 13544
imp 13545 89
imp 13189 119
imp 13546 13547
all 13548
all 13549
= 777 549
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 547 13555
imp 13556 89
= 777 704
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 703 13562
imp 13563 89
imp 13564 119
imp 13557 13565
all 13566
all 13567
all 13568
spec 717 127 2298
spec 13569 17 13570
spec 13550 606 13571
spec 13534 599 13572
spec 13504 1 13573
* 2947 282
s 13575
= 6580 13576
imp 13577 89
all 13578
imp 13579 89
* 1 13576
+ 13581 606
= 599 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 13580 13587
imp 13588 89
= 13475 2947
imp 13590 89
all 13591
imp 13592 89
+ 2399 1
= 13594 2399
imp 13595 89
all 13596
imp 13597 89
* 2399 599
s 13599
= 7 13600
imp 13601 89
all 13602
imp 13603 89
* 1 13600
+ 13605 5
= 606 13606
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 13604 13611
imp 13612 89
imp 13613 13502
imp 13598 13614
spec 13163 606 2298
spec 13615 599 13616
spec 107 1296 2298
mp 13593 13617 13618
mp 13589 13619 2298
mp 13474 13574 13620
= 184 512
imp 13622 89
all 13623
imp 13624 89
* 1 512
+ 13626 17
= 282 13627
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 13625 13632
imp 13633 89
subst 13634 5 606 2298 2298
mp 13462 13621 13635
subst 13447 599 1 13636 2298
subst 13431 606 5 13432 13637
mp 1114 2298 13638
intro 13639
mp 13103 13412 13640
intro 13641
dne 13642
intro 13643
intro 13644
gen 13645
gen 13646
mp 11885 2298 13647
mp 12889 13648 2298
intro 13649
mp 12892 13101 13650
intro 13651
mp 12895 13058 13652
intro 13653
mp 13056 13057 13654
intro 13655
intro 13656
mp 12918 2298 2298
intro 13658
intro 13659
mp 12920 2298 13660
intro 13661
dne 13662
mp 12918 13657 13663
intro 13664
mp 12889 2298 2298
intro 13666
intro 13667
mp 12920 2298 13668
intro 13669
dne 13670
mp 12889 13665 13671
intro 13672
mp 12921 13673 2298
mp 13022 2298 13674
intro 13675
gen 13676
mp 12923 2298 13677
intro 13678
dne 13679
mp 12992 2298 13680
intro 13681
gen 13682
mp 12926 12965 13683
intro 13684
dne 13685
intro 13686
mp 766 2298 2298
intro 13688
intro 13689
mp 865 2298 13690
intro 13691
dne 13692
mp 766 13687 13693
intro 13694
mp 863 2298 2298
intro 13696
intro 13697
mp 865 2298 13698
intro 13699
dne 13700
mp 863 13695 13701
intro 13702
mp 866 2298 2298
intro 13704
intro 13705
mp 868 2298 13706
intro 13707
dne 13708
mp 866 13703 13709
intro 13710
mp 868 2298 12558
intro 13712
dne 13713
mp 262 13711 13714
intro 13715
mp 869 13716 2298
mp 12901 2298 13717
intro 13718
gen 13719
mp 871 2298 13720
intro 13721
dne 13722
mp 12875 2298 13723
intro 13724
gen 13725
mp 874 2298 13726
intro 13727
dne 13728
intro 13729
gen 13730
gen 13731
gen 13732
mp 918 12849 13733
intro 13734
* 386 606
s 13736
= 7 13737
imp 13738 89
all 13739
imp 13740 89
* 1 13737
+ 13742 5
= 777 13743
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 13741 13748
imp 13749 89
imp 13750 89
all 13751
imp 819 89
all 13753
imp 13754 89
= 1249 274
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 272 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
all 13765
spec 423 599 2298
spec 13766 282 13767
spec 13755 5 13768
= 184 13737
imp 13770 89
all 13771
imp 13772 89
+ 13742 17
= 777 13774
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
imp 13773 13779
imp 13780 89
* 648 777
s 13782
= 7 13783
imp 13784 89
all 13785
imp 13786 89
* 1 13783
+ 13788 5
= 810 13789
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 13787 13794
imp 13795 89
* 648 599
s 13797
= 184 13798
imp 13799 89
all 13800
imp 13801 89
* 1 13798
+ 13803 17
= 606 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13802 13809
imp 13810 89
= 7 13798
imp 13812 89
all 13813
imp 13814 89
+ 13803 5
= 606 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13815 13821
imp 13822 89
imp 13823 119
imp 13811 13824
* 650 606
s 13826
= 184 13827
imp 13828 89
all 13829
imp 13830 89
* 1 13827
+ 13832 17
= 777 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
imp 13831 13838
imp 13839 89
= 7 13827
imp 13841 89
all 13842
imp 13843 89
+ 13832 5
= 777 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13844 13850
imp 13851 89
imp 13852 119
imp 13840 13853
all 13854
* 386 777
s 13856
= 184 13857
imp 13858 89
all 13859
imp 13860 89
* 1 13857
+ 13862 17
= 810 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
= 7 13857
imp 13871 89
all 13872
imp 13873 89
+ 13862 5
= 810 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13874 13880
imp 13881 89
imp 13882 119
imp 13870 13883
all 13884
all 13885
= 1249 549
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 547 13891
imp 13892 89
= 1249 704
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 703 13898
imp 13899 89
imp 13900 119
imp 13893 13901
all 13902
all 13903
all 13904
spec 717 282 2298
spec 13905 142 13906
spec 13886 17 13907
spec 13855 1 13908
spec 13825 5 13909
= 752 142
imp 13911 89
all 13912
imp 13913 89
= 649 282
imp 13915 89
all 13916
imp 13917 89
imp 13796 13823
imp 13918 13919
imp 770 13256
all 13921
spec 13922 17 2298
spec 13920 1 13923
mp 13914 13924 2298
mp 13750 13925 2298
mp 12271 13910 13926
mp 12446 13927 2298
subst 13796 1 5 13928 2298
mp 13781 2298 13929
intro 13930
gen 13931
mp 13752 13769 13932
intro 13933
dne 13934
intro 13935
intro 13936
intro 13937
gen 13938
gen 13939
gen 13940
gen 13941
gen 13942
gen 13943
gen 13944
mp 844 13735 13945
intro 13946
imp 451 371
imp 332 13948
all 13949
+ 282 17
+ 13951 1
= 13952 5
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 13950 13957
imp 13958 89
imp 13959 89
imp 332 13960
imp 13961 89
imp 13962 89
all 13963
+ 599 127
+ 13965 1
= 13966 5
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 374 13971
imp 13972 89
imp 13973 89
imp 332 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
spec 384 128 2298
spec 13979 5 13980
imp 819 281
imp 1011 13982
all 13983
all 13984
imp 13985 89
imp 1081 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 786 737
imp 770 13995
all 13996
all 13997
imp 13998 89
all 13999
imp 9064 371
imp 332 14001
all 14002
imp 819 737
imp 1011 14004
all 14005
all 14006
imp 14007 89
all 14008
imp 14009 89
imp 6478 14010
imp 14003 14011
imp 332 14012
imp 13255 737
imp 598 14014
all 14015
all 14016
imp 14017 89
all 14018
imp 14019 89
imp 9179 14020
imp 374 14021
imp 332 14022
all 14023
= 1511 608
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 605 14029
imp 14030 89
imp 14031 737
imp 598 14032
all 14033
all 14034
imp 14035 89
all 14036
imp 14037 89
imp 12317 14038
imp 374 14039
imp 332 14040
all 14041
all 14042
spec 750 142 2298
spec 14043 127 14044
spec 14024 17 14045
spec 14013 1 14046
mp 332 14047 2298
mp 13950 14048 2298
= 1344 13951
imp 14050 89
all 14051
imp 14052 89
= 1503 13965
imp 14054 89
all 14055
imp 14056 89
imp 13970 6478
imp 14057 14058
imp 123 9179
imp 9143 14060
all 14061
spec 140 142 2298
spec 14062 8048 14063
spec 14059 1 14064
= 8048 8048
spec 14051 5 2298
refl 8048
law 14068
mp 14066 14067 14069
intro 14070
mp 14053 14065 14071
mp 13956 14072 2298
mp 8273 14049 14073
= 6514 1185
imp 14075 89
all 14076
imp 14077 89
+ 1190 282
= 17 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 14078 14084
imp 14085 89
imp 13255 281
imp 1180 14087
all 14088
all 14089
imp 14090 89
imp 14086 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
* 650 127
s 14100
= 649 14101
imp 14102 89
all 14103
imp 14104 89
* 1 14101
+ 14106 142
= 5 14107
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 14105 14112
imp 14113 89
= 142 12907
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 12905 14119
imp 14120 89
= 127 12907
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 12905 14126
imp 14127 89
imp 14121 14128
imp 1011 14129
all 14130
all 14131
imp 14132 89
imp 14114 14133
imp 14134 89
imp 14135 89
all 14136
imp 9064 503
imp 332 14138
all 14139
imp 6482 584
imp 332 14141
all 14142
* 876 142
s 14144
= 184 14145
imp 14146 89
all 14147
imp 14148 89
* 1 14145
+ 14150 17
= 5 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14149 14156
imp 14157 89
= 282 608
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 605 14163
imp 14164 89
imp 14165 622
imp 1180 14166
all 14167
all 14168
imp 14169 89
imp 14158 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 367 14175
imp 14143 14176
imp 580 14177
imp 367 455
imp 332 14179
all 14180
= 5 12439
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 12438 14186
imp 14187 89
= 599 779
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 776 14193
imp 14194 89
= 127 779
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 776 14200
imp 14201 89
imp 14195 14202
imp 598 14203
all 14204
all 14205
imp 14206 89
imp 14188 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 451 14212
imp 14181 14213
imp 447 14214
all 14215
spec 638 1 2298
spec 637 5 14217
spec 14216 127 14218
spec 14178 17 14219
mp 328 14220 2298
mp 14140 14221 2298
= 13966 17
imp 14223 89
all 14224
imp 14225 89
= 128 13965
imp 14227 89
all 14228
imp 14229 89
+ 606 142
= 143 14231
imp 14232 89
all 14233
imp 14234 89
+ 14231 1
= 14236 5
imp 14237 89
all 14238
imp 14239 89
imp 14240 722
imp 14235 14241
imp 123 8273
imp 8202 14243
all 14244
spec 140 17 2298
spec 14245 13951 14246
spec 14242 5 14247
+ 17 282
= 14249 13951
spec 14228 282 2298
spec 7703 282 7704
mp 14250 14251 14252
intro 14253
mp 14230 14248 14254
mp 14226 14255 2298
mp 132 14222 14256
= 6567 1298
imp 14258 89
all 14259
imp 14260 89
+ 1303 599
= 17 14262
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14261 14267
imp 14268 89
imp 13278 281
imp 1292 14270
all 14271
all 14272
imp 14273 89
imp 14269 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
spec 14280 1 2298
imp 819 14128
imp 1011 14284
all 14285
all 14286
imp 14287 89
imp 14114 14288
imp 14289 89
spec 14094 17 2298
mp 14114 2298 2298
= 282 13182
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 13180 14297
imp 14298 89
= 142 13182
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
imp 13180 14304
imp 14305 89
imp 14299 14306
imp 6263 14307
= 282 779
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
imp 776 14313
imp 14314 89
imp 14195 14315
imp 1292 14316
all 14317
spec 14318 5 2298
spec 14308 1 14319
mp 1011 14320 2298
* 386 810
s 14322
= 7 14323
imp 14324 89
all 14325
imp 14326 89
* 1 14323
+ 14328 5
= 1249 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14327 14334
imp 14335 89
imp 14336 14299
imp 6263 14337
imp 13278 14195
imp 1292 14339
all 14340
spec 14341 5 2298
spec 14338 1 14342
mp 1011 14343 2298
mp 819 14344 2298
mp 14121 14321 14345
intro 14346
intro 14347
gen 14348
gen 14349
mp 14287 14292 14350
intro 14351
mp 14290 14291 14352
intro 14353
mp 14096 14283 14354
intro 14355
intro 14356
mp 14132 2298 2298
intro 14358
intro 14359
mp 14134 2298 14360
intro 14361
dne 14362
mp 14132 14357 14363
intro 14364
intro 14292
intro 14366
mp 14134 2298 14367
intro 14368
dne 14369
mp 14114 14365 14370
intro 14371
mp 14135 14372 2298
mp 14282 2298 14373
intro 14374
gen 14375
mp 14137 14257 14376
intro 14377
dne 14378
mp 14099 2298 14379
intro 14380
gen 14381
mp 14000 14074 14382
intro 14383
dne 14384
intro 14385
mp 13956 2298 2298
intro 14387
intro 14388
mp 13958 2298 14389
intro 14390
dne 14391
mp 13956 14386 14392
intro 14393
mp 13950 2298 2298
intro 14395
intro 14396
mp 13958 2298 14397
intro 14398
dne 14399
mp 13950 14394 14400
intro 14401
mp 13959 2298 2298
intro 14403
intro 14404
mp 13961 2298 14405
intro 14406
dne 14407
mp 13959 14402 14408
intro 14409
mp 332 2298 2298
intro 14411
intro 14412
mp 13961 2298 14413
intro 14414
dne 14415
mp 332 14410 14416
intro 14417
mp 13962 14418 2298
mp 13994 2298 14419
intro 14420
gen 14421
mp 13964 13981 14422
intro 14423
dne 14424
gen 14425
gen 14426
gen 14427
gen 14428
mp 803 13947 14429
intro 14430
imp 786 14128
imp 1927 14432
all 14433
all 14434
imp 14435 89
all 14436
imp 14437 89
imp 367 14438
all 14439
spec 14439 5 2298
mp 5422 14441 5448
intro 14442
= 184 648
imp 14444 89
all 14445
imp 14446 89
imp 14447 14432
all 14448
all 14449
imp 14450 89
all 14451
imp 14452 89
imp 510 14453
imp 14439 14454
all 14455
= 2 17
imp 14457 89
all 14458
imp 14459 89
imp 266 738
all 14461
all 14462
imp 14463 89
all 14464
imp 14465 89
imp 14460 14466
ind 14439
= 0 274
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 272 14473
imp 14474 89
imp 12914 14475
imp 266 14476
all 14477
all 14478
spec 14464 0 2298
= 184 17
imp 14481 89
all 14482
imp 14483 89
spec 196 5 2298
= 752 0
imp 14486 89
all 14487
imp 14488 89
imp 112 5558
imp 14489 14490
spec 12326 0 12327
spec 14491 5 14492
mp 266 14493 2298
spec 112 5 2298
mp 14460 14494 14495
mp 14484 14485 14496
intro 14497
dne 14498
intro 14499
intro 14500
gen 14501
gen 14502
mp 14479 14480 14503
intro 14504
intro 14505
mp 14467 14468 14506
mp 367 2298 2298
= 184 650
imp 14509 89
all 14510
imp 14511 89
imp 819 622
imp 14512 14513
all 14514
all 14515
imp 14516 89
all 14517
imp 14518 89
imp 13189 89
all 14520
imp 786 89
all 14522
imp 14523 89
= 810 274
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
imp 272 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
all 14534
spec 423 282 2298
spec 14535 142 14536
spec 14524 5 14537
imp 13255 14202
imp 880 14539
all 14540
all 14541
imp 14542 89
all 14543
imp 14544 89
* 648 282
s 14546
= 184 14547
imp 14548 89
all 14549
imp 14550 89
* 1 14547
+ 14552 17
= 5 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 14551 14558
imp 14559 89
imp 14315 14202
imp 770 14561
all 14562
all 14563
imp 14564 89
imp 14560 14565
imp 14566 89
imp 14567 89
all 14568
imp 9064 1978
imp 332 14570
all 14571
* 650 599
s 14573
= 184 14574
imp 14575 89
all 14576
imp 14577 89
* 1 14574
+ 14579 17
= 5 14580
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
imp 14578 14585
imp 14586 89
= 599 812
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 809 14592
imp 14593 89
= 127 812
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
imp 809 14599
imp 14600 89
imp 14594 14601
imp 1011 14602
all 14603
all 14604
imp 14605 89
imp 14587 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 9064 14611
imp 14572 14612
imp 5612 14613
imp 367 5225
imp 332 14615
all 14616
= 5 13774
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
imp 13773 14622
imp 14623 89
= 606 13248
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 13246 14629
imp 14630 89
= 127 13248
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 13246 14636
imp 14637 89
imp 14631 14638
imp 598 14639
all 14640
all 14641
imp 14642 89
imp 14624 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 6482 14648
imp 14617 14649
imp 5641 14650
all 14651
= 777 608
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 605 14657
imp 14658 89
imp 14659 622
imp 598 14660
all 14661
all 14662
imp 14663 89
imp 594 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 367 14669
imp 587 14670
imp 580 14671
all 14672
all 14673
spec 638 5 2298
spec 14674 127 14675
spec 14652 17 14676
spec 14614 1 14677
mp 447 14678 2298
= 8 606
imp 14680 89
all 14681
imp 14682 89
imp 14683 1978
imp 332 14684
spec 14685 1 2298
mp 332 14686 2298
= 143 599
imp 14688 89
all 14689
imp 14690 89
imp 8273 123
imp 5529 14692
spec 140 1 2298
spec 139 127 14694
spec 14693 282 14695
mp 451 14696 2298
mp 14691 14697 2298
mp 6482 14687 14698
intro 14699
intro 14700
gen 14701
mp 458 14679 14702
= 2097 142
imp 14704 89
all 14705
imp 14706 89
imp 12317 123
imp 13395 14708
spec 139 599 14694
spec 14709 127 14710
* 648 606
s 14712
= 7 14713
imp 14714 89
all 14715
imp 14716 89
* 1 14713
+ 14718 5
= 777 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14717 14724
imp 14725 89
= 8 777
imp 14727 89
all 14728
imp 14729 89
imp 14726 14730
= 8 810
imp 14732 89
all 14733
imp 14734 89
imp 819 14735
all 14736
= 8 1249
imp 14738 89
all 14739
imp 14740 89
imp 13762 14741
all 14742
all 14743
spec 643 599 2298
spec 14744 282 14745
spec 14737 17 14746
spec 14731 1 14747
mp 13189 14748 2298
mp 14683 14711 14749
mp 14707 14750 2298
mp 451 14703 14751
imp 13278 14601
imp 11244 14753
all 14754
all 14755
imp 14756 89
all 14757
imp 14758 89
spec 14757 1 2298
= 5 282
imp 14761 89
= 752 606
imp 14763 89
all 14764
imp 14765 89
= 599 13875
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 13874 14771
imp 14772 89
= 142 13875
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 13874 14778
imp 14779 89
imp 14773 14780
imp 14766 14781
= 282 13248
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
imp 13246 14787
imp 14788 89
imp 14631 14789
imp 1180 14790
all 14791
spec 14792 5 2298
spec 14782 1 14793
mp 770 14794 2298
* 386 1249
s 14796
= 7 14797
imp 14798 89
all 14799
imp 14800 89
* 1 14797
+ 14802 5
= 1511 14803
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 14801 14808
imp 14809 89
imp 14810 14773
imp 14766 14811
imp 13302 14631
imp 1180 14813
all 14814
spec 14815 5 2298
spec 14812 1 14816
mp 770 14817 2298
mp 13255 14818 2298
mp 14315 14795 14819
intro 14820
spec 13397 282 13398
spec 13404 282 13405
mp 880 14823 2298
mp 5534 14822 14824
mp 14762 14825 2298
mp 770 14821 14826
mp 14202 2298 14827
intro 14828
* 6 777
s 14830
= 184 14831
imp 14832 89
all 14833
imp 14834 89
* 1 14831
+ 14836 17
= 142 14837
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14835 14842
imp 14843 89
subst 1622 5 282 2298 5316
* 876 810
s 14846
= 7 14847
imp 14848 89
all 14849
imp 14850 89
* 1 14847
+ 14852 5
= 1249 14853
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
imp 14851 14858
imp 14859 89
* 1296 777
s 14861
= 7 14862
imp 14863 89
all 14864
imp 14865 89
* 1 14862
+ 14867 5
= 142 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14866 14873
imp 14874 89
= 649 14847
imp 14876 89
all 14877
imp 14878 89
+ 14852 142
= 1249 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 14879 14885
imp 14886 89
* 1296 1249
s 14888
= 6514 14889
imp 14890 89
all 14891
imp 14892 89
* 1 14889
+ 14894 282
= 1511 14895
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
imp 14893 14900
imp 14901 89
= 7 14889
imp 14903 89
all 14904
imp 14905 89
+ 14894 5
= 1511 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 14906 14912
imp 14913 89
imp 14914 8294
imp 14902 14915
* 2947 1511
s 14917
= 184 14918
imp 14919 89
all 14920
imp 14921 89
* 1 14918
+ 14923 17
= 2104 14924
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 14922 14929
imp 14930 89
= 7 14918
imp 14932 89
all 14933
imp 14934 89
+ 14923 5
= 2104 14936
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
imp 14935 14941
imp 14942 89
imp 14943 119
imp 14931 14944
all 14945
* 386 2104
s 14947
= 184 14948
imp 14949 89
all 14950
imp 14951 89
* 1 14948
+ 14953 17
= 2306 14954
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 14952 14959
imp 14960 89
= 7 14948
imp 14962 89
all 14963
imp 14964 89
+ 14953 5
= 2306 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 14965 14971
imp 14972 89
imp 14973 119
imp 14961 14974
all 14975
all 14976
= 2379 549
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 547 14982
imp 14983 89
= 2379 704
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 703 14989
imp 14990 89
imp 14991 119
imp 14984 14992
all 14993
all 14994
all 14995
spec 717 810 2298
spec 14996 777 14997
spec 14977 282 14998
spec 14946 127 14999
spec 14916 1 15000
mp 14887 15001 2298
mp 14860 15002 2298
subst 14875 127 1 15003 2298
intro 15004
* 6 1249
s 15006
= 184 15007
imp 15008 89
all 15009
imp 15010 89
* 1 15007
+ 15012 17
= 1511 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 15011 15018
imp 15019 89
refl 282
law 15021
subst 6048 282 5 14845 15022
subst 15020 5 282 15023 2298
mp 14860 15005 15024
subst 14844 282 5 14845 15025
mp 14202 2298 15026
intro 15027
mp 14762 14829 15028
intro 15029
dne 15030
intro 15031
intro 15032
gen 15033
gen 15034
mp 14542 14760 15035
intro 15036
intro 15037
mp 14564 2298 2298
intro 15039
intro 15040
mp 14566 2298 15041
intro 15042
dne 15043
mp 14564 15038 15044
intro 15045
mp 14560 2298 2298
intro 15047
intro 15048
mp 14566 2298 15049
intro 15050
dne 15051
mp 14560 15046 15052
intro 15053
mp 14567 15054 2298
mp 14759 2298 15055
intro 15056
gen 15057
mp 14569 14752 15058
intro 15059
dne 15060
mp 14545 2298 15061
intro 15062
gen 15063
mp 14521 14538 15064
intro 15065
dne 15066
mp 14519 2298 15067
intro 15068
gen 15069
mp 14437 14508 15070
intro 15071
dne 15072
intro 15073
= 25 183
imp 15075 89
all 15076
imp 15077 89
imp 201 123
imp 15078 15079
spec 139 208 14694
spec 15080 17 15081
spec 117 1 2298
mp 117 15082 15083
mp 510 15084 2298
mp 367 15074 15085
intro 15086
intro 15087
gen 15088
mp 14456 14507 15089
mp 14440 14443 15090
intro 15091
intro 15092
intro 15093
gen 15094
gen 15095
gen 15096
gen 15097
mp 751 14431 15098
intro 15099
+ 557 5
= 15101 282
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
imp 703 15106
imp 15107 89
+ 557 17
= 15109 282
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 547 15114
imp 15115 89
= 752 14547
imp 15117 89
all 15118
imp 15119 89
* 14547 1
+ 15121 127
= 15122 599
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
imp 15120 15127
imp 15128 89
= 7 14547
imp 15130 89
all 15131
imp 15132 89
+ 15121 5
= 15134 599
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 15133 15139
imp 15140 89
imp 15141 1885
imp 15129 15142
* 14574 1
+ 15144 17
= 15145 606
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 14578 15150
imp 15151 89
= 7 14574
imp 15153 89
all 15154
imp 15155 89
+ 15144 5
= 15157 606
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 15156 15162
imp 15163 89
imp 15164 119
imp 15152 15165
all 15166
= 674 777
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 673 15172
imp 15173 89
= 392 777
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 390 15179
imp 15180 89
imp 15181 119
imp 15174 15182
all 15183
all 15184
spec 693 142 2298
spec 15185 267 15186
spec 15167 5 15187
spec 15143 1 15188
+ 14552 5
= 599 15190
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
imp 15133 15195
imp 15196 89
imp 15197 15141
* 601 1
+ 15199 5
= 15200 606
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 605 15205
imp 15206 89
imp 615 15207
all 15208
= 777 274
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 272 15214
imp 15215 89
= 406 777
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
imp 272 15221
imp 15222 89
imp 15216 15223
all 15224
all 15225
spec 698 142 2298
spec 15226 127 15227
spec 15209 17 15228
spec 15198 5 15229
mp 556 15230 2298
mp 15116 15189 15231
spec 15198 1 15229
mp 711 15233 2298
mp 15108 15232 15234
intro 15235
intro 15236
gen 15237
gen 15238
gen 15239
gen 15240
gen 15241
mp 718 15100 15242
intro 15243
mp 272 2298 2298
intro 15245
intro 15246
mp 280 2298 15247
intro 15248
dne 15249
mp 272 2298 15250
mp 278 2298 2298
intro 15252
intro 15253
mp 280 2298 15254
intro 15255
dne 15256
spec 15111 1 2298
* 515 5
+ 15259 17
= 15260 1
subst 6021 142 274 2298 6616
= 15260 42
= 557 548
spec 66 268 2298
spec 15264 1 15265
refl 406
law 15267
subst 15263 405 273 15266 15268
subst 15261 274 142 15262 15269
mp 407 15258 15270
intro 15271
mp 15113 2298 15272
intro 15273
gen 15274
mp 277 15257 15275
intro 15276
dne 15277
mp 410 15251 15278
intro 15279
intro 15280
gen 15281
gen 15282
gen 15283
gen 15284
mp 699 15244 15285
intro 15286
imp 660 89
all 15288
+ 655 17
= 656 15290
= 6602 7702
= 142 127
imp 15292 15293
spec 6608 17 6609
spec 15294 655 15295
+ 12128 142
= 15297 1
= 599 1
* 650 1
+ 15300 127
+ 12128 127
= 15301 15302
imp 367 1885
imp 136 15304
spec 229 5 2298
spec 15305 1 15306
= 752 650
imp 15308 89
all 15309
imp 15310 89
= 649 876
imp 15312 89
all 15313
imp 15314 89
+ 1031 127
= 15316 599
+ 15300 142
= 15318 599
imp 15319 219
imp 15317 15320
imp 15315 15321
= 6514 1296
imp 15323 89
all 15324
imp 15325 89
+ 1184 142
= 15327 606
* 876 1
+ 15329 282
= 15330 606
imp 15331 219
imp 15328 15332
imp 15326 15333
all 15334
= 6567 2947
imp 15336 89
all 15337
imp 15338 89
+ 1297 282
= 15340 777
* 1296 1
+ 15342 17
= 15343 777
imp 15344 219
imp 15341 15345
imp 15339 15346
all 15347
all 15348
= 649 2399
imp 15350 89
all 15351
imp 15352 89
+ 2948 127
= 15354 810
* 2947 1
+ 15356 17
= 15357 810
imp 15358 219
imp 15355 15359
imp 15353 15360
all 15361
all 15362
all 15363
all 6535
spec 668 282 2298
spec 15365 142 15366
spec 15364 17 15367
spec 15349 127 15368
spec 15335 1 15369
spec 15322 5 15370
mp 15311 15371 2298
mp 660 15372 2298
mp 657 15373 2298
mp 123 15307 15374
= 6514 876
imp 15376 89
all 15377
imp 15378 89
= 15297 599
= 15301 599
imp 15381 367
imp 15380 15382
imp 15379 15383
= 6567 1296
imp 15385 89
all 15386
imp 15387 89
+ 1184 282
= 15389 606
+ 15329 142
= 15391 606
imp 15392 219
imp 15390 15393
imp 15388 15394
all 15395
= 6580 2947
imp 15397 89
all 15398
imp 15399 89
+ 1297 599
= 15401 777
imp 15402 15345
imp 15400 15403
all 15404
all 15405
spec 15364 127 15367
spec 15406 17 15407
spec 15396 5 15408
spec 15384 1 15409
mp 654 15410 2298
mp 657 15411 2298
mp 660 15412 2298
mp 219 15375 15413
subst 1622 5 1 15414 5316
subst 5504 1 5 15415 6778
refl 15290
law 15417
subst 15303 5 1 15416 15418
= 1 15316
refl 659
law 15421
subst 15420 659 282 2298 15422
subst 15299 659 15290 15419 15423
subst 15298 282 15290 15424 2298
mp 15291 15296 15425
mp 12007 2298 15426
intro 15427
gen 15428
mp 15289 2298 15429
intro 15430
dne 15431
mp 37 2298 15432
intro 15433
gen 15434
mp 677 2298 15435
intro 15436
dne 15437
intro 15438
mp 685 2298 2298
intro 15440
intro 15441
mp 687 2298 15442
intro 15443
dne 15444
mp 685 15439 15445
intro 15446
mp 390 2298 2298
intro 15448
intro 15449
mp 687 2298 15450
intro 15451
dne 15452
mp 390 15447 15453
intro 15454
mp 688 15455 2298
intro 15456
mp 678 2298 2298
intro 15458
intro 15459
mp 680 2298 15460
intro 15461
dne 15462
mp 678 15457 15463
intro 15464
intro 8715
intro 15466
mp 680 2298 15467
intro 15468
dne 15469
mp 673 15465 15470
intro 15471
mp 681 15472 2298
intro 15473
intro 15474
gen 15475
gen 15476
gen 15477
gen 15478
mp 694 15287 15479
intro 15480
s 15297
+ 15482 1
= 15483 15297
imp 15484 89
all 15485
imp 15486 89
spec 196 656 2298
+ 15316 1
= 15489 15297
imp 15490 89
all 15491
imp 15492 89
= 15483 15316
imp 15494 89
all 15495
imp 15496 89
+ 12484 282
s 15498
+ 15499 1
* 876 17
+ 15501 142
= 15500 15502
imp 15503 89
all 15504
imp 15505 89
+ 15502 1
= 15507 5
imp 15508 89
all 15509
imp 15510 89
= 15500 5
imp 15512 89
all 15513
imp 15514 89
imp 15511 15515
imp 15506 15516
* 1296 142
+ 15518 599
s 15519
+ 15520 1
= 15521 17
imp 15522 89
all 15523
imp 15524 89
= 15521 5
imp 15526 89
all 15527
imp 15528 89
imp 123 15529
imp 15525 15530
all 15531
s 656
spec 140 15533 2298
spec 15532 659 15534
spec 15517 656 15535
+ 12128 650
+ 15537 1
= 15538 15316
imp 15539 89
all 15540
imp 15541 89
= 15483 15537
imp 15543 89
all 15544
imp 15545 89
+ 12484 876
= 15500 15547
imp 15548 89
all 15549
imp 15550 89
+ 15547 1
= 15552 5
imp 15553 89
all 15554
imp 15555 89
imp 15556 15515
imp 15551 15557
+ 655 648
spec 15532 15559 15534
spec 15558 659 15560
+ 12128 648
+ 15562 1
= 15563 15537
imp 15564 89
all 15565
imp 15566 89
= 15483 15562
imp 15568 89
all 15569
imp 15570 89
+ 12484 650
= 15500 15572
imp 15573 89
all 15574
imp 15575 89
+ 15572 1
= 15577 5
imp 15578 89
all 15579
imp 15580 89
imp 15581 15515
imp 15576 15582
+ 655 386
spec 15532 15584 15534
spec 15583 15559 15585
= 15533 15584
= 15482 1
imp 15588 15515
spec 125 15533 2298
spec 15589 15584 15590
= 1 15562
addS 655 127
law 15593
refl 15584
law 15595
subst 15592 15584 15533 15594 15596
mp 15587 15591 15597
mp 15571 15586 15598
+ 12128 1
= 15600 12128
imp 15601 89
all 15602
imp 15603 89
+ 12484 1
= 15605 12484
imp 15606 89
all 15607
imp 15608 89
+ 12484 5
= 15577 15610
imp 15611 89
all 15612
imp 15613 89
imp 6672 15614
imp 15609 15615
+ 15518 1
= 15617 15518
imp 15618 89
all 15619
imp 15620 89
+ 15518 17
+ 15622 1
+ 15518 5
= 15623 15624
imp 15625 89
all 15626
imp 15627 89
imp 123 15628
imp 15621 15629
all 15630
+ 13575 1
= 15632 127
imp 15633 89
all 15634
imp 15635 89
+ 13575 17
+ 15637 1
= 15638 150
imp 15639 89
all 15640
imp 15641 89
imp 123 15642
imp 15636 15643
all 15644
all 15645
spec 159 655 2298
spec 15646 655 15647
spec 15631 386 15648
spec 15616 648 15649
spec 107 655 2298
mp 15604 15650 15651
mp 654 15652 2298
mp 15567 15599 15653
mp 15546 15561 15654
+ 1031 1
= 15656 15316
imp 15657 89
all 15658
imp 15659 89
= 15538 1031
imp 15661 89
all 15662
imp 15663 89
= 15552 15501
imp 15665 89
all 15666
imp 15667 89
+ 15501 1
= 15669 5
imp 15670 89
all 15671
imp 15672 89
imp 15673 15556
imp 15668 15674
+ 15518 1296
+ 15676 1
= 15677 17
imp 15678 89
all 15679
imp 15680 89
= 15677 5
imp 15682 89
all 15683
imp 15684 89
imp 123 15685
imp 15681 15686
all 15687
spec 140 15559 2298
spec 15688 658 15689
spec 15675 659 15690
* 650 183
+ 15692 1
= 15693 1031
imp 15694 89
all 15695
imp 15696 89
= 15538 15692
imp 15698 89
all 15699
imp 15700 89
* 876 386
= 15552 15702
imp 15703 89
all 15704
imp 15705 89
+ 15702 1
= 15707 5
imp 15708 89
all 15709
imp 15710 89
imp 15711 15556
imp 15706 15712
* 648 6
spec 15688 15714 15689
spec 15713 658 15715
= 15559 15714
= 15537 1
imp 15718 15556
spec 125 15559 2298
spec 15719 15714 15720
= 1 15692
mulS 648 5
law 15723
refl 15714
law 15725
subst 15722 15714 15559 15724 15726
mp 15717 15721 15727
mp 15701 15716 15728
= 15707 1184
imp 15730 89
all 15731
imp 15732 89
imp 5558 15733
imp 12483 15734
= 6580 1296
imp 15736 89
all 15737
imp 15738 89
* 1296 17
+ 15740 1
= 15741 1297
imp 15742 89
all 15743
imp 15744 89
imp 123 15745
imp 15739 15746
all 15747
= 13475 127
imp 15749 89
all 15750
imp 15751 89
* 2947 17
+ 15753 1
= 15754 163
imp 15755 89
all 15756
imp 15757 89
imp 123 15758
imp 15752 15759
all 15760
all 15761
spec 172 648 2298
spec 15762 648 15763
spec 15748 6 15764
spec 15735 1 15765
mp 12479 15766 12517
mp 201 15767 2298
mp 15697 15729 15768
mp 15664 15691 15769
= 659 659
spec 15658 17 2298
mp 15771 15772 15422
intro 15773
mp 15660 15770 15774
mp 15542 15655 15775
mp 15497 15536 15776
= 659 656
= 15316 1
imp 15779 15511
spec 125 659 2298
spec 15780 656 15781
= 1 15297
refl 656
law 15784
subst 15783 656 282 2298 15785
subst 15779 282 656 15786 2298
mp 15778 15782 15787
mp 15493 15777 15788
mp 15487 15488 15789
intro 15790
imp 219 89
spec 646 1 2298
spec 645 5 15793
mp 15792 15794 2298
mp 201 15791 15795
intro 15796
dne 15797
intro 15798
intro 15799
intro 15800
gen 15801
gen 15802
gen 15803
gen 15804
gen 15805
gen 15806
mp 669 15481 15807
intro 15808
imp 5504 89
spec 225 1 2298
spec 224 5 15811
mp 219 15812 8424
imp 1885 136
spec 125 5 2298
spec 15814 1 15815
subst 5504 1 5 2298 6778
mp 119 15816 15817
mp 123 2298 15818
intro 15819
mp 15810 15813 15820
intro 15821
gen 15822
gen 15823
mp 647 15809 15824
intro 15825
+ 5 273
= 15827 142
spec 5527 273 2298
* 5 515
+ 17 15830
= 15831 1
spec 6081 273 6082
subst 15832 274 142 15262 15833
mp 15828 15829 15834
intro 15835
mp 5529 2298 15836
intro 15837
gen 15838
mp 277 15257 15839
intro 15840
dne 15841
intro 15842
gen 15843
gen 15844
gen 15845
gen 15846
mp 644 15826 15847
intro 15848
s 6559
* 15850 1
* 14547 17
s 15852
= 15851 15853
imp 15854 89
all 15855
imp 15856 89
imp 1838 15857
all 15858
imp 15859 89
all 15860
imp 219 455
imp 332 15862
all 15863
* 6 599
s 15865
* 15866 1
* 13176 17
s 15868
= 15867 15869
imp 15870 89
all 15871
imp 15872 89
imp 510 15873
all 15874
imp 15875 89
all 15876
imp 15877 89
imp 15864 15878
imp 447 15879
spec 529 17 2298
spec 15880 5 15881
mp 580 15882 2298
mp 587 15883 2298
+ 14552 127
= 5 15885
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
imp 15120 15890
imp 15891 89
imp 786 14202
imp 770 15893
all 15894
all 15895
imp 15896 89
imp 15892 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
s 15259
* 514 282
+ 15904 17
* 15903 15905
+ 282 15906
= 15907 549
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 547 15912
imp 15913 89
* 14574 127
s 15915
* 14573 606
+ 15917 142
* 15916 15918
+ 606 15919
= 15920 608
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
imp 605 15925
imp 15926 89
imp 615 15927
imp 598 15928
all 15929
all 15930
imp 15931 89
imp 15914 15932
imp 15933 89
s 405
* 267 142
+ 15936 5
* 15935 15937
+ 142 15938
spec 15900 15939 2298
= 25 514
imp 15941 89
all 15942
imp 15943 89
imp 136 13403
spec 190 5 2298
spec 15945 267 15946
= 143 514
imp 15948 89
all 15949
imp 15950 89
imp 8273 136
imp 6470 15952
imp 123 722
imp 1329 15954
all 15955
spec 140 5 2298
spec 15956 127 15957
spec 15953 267 15958
mp 5442 15959 2298
+ 13079 1
= 15961 514
imp 15962 89
all 15963
imp 15964 89
= 143 13079
imp 15966 89
all 15967
imp 15968 89
* 51 282
= 1344 15970
imp 15971 89
all 15972
imp 15973 89
+ 15970 1
= 15975 5
imp 15976 89
all 15977
imp 15978 89
imp 15979 8273
imp 15974 15980
imp 123 6478
imp 9111 15982
all 15983
spec 140 127 2298
spec 15984 12611 15985
spec 15981 267 15986
= 127 12611
spec 8295 12611 8296
= 1 13079
spec 56 127 2298
refl 12611
law 15992
subst 15990 12611 127 15991 15993
mp 15988 15989 15994
mp 15969 15987 15995
= 143 142
imp 15997 89
all 15998
imp 15999 89
= 15975 655
imp 16001 89
all 16002
imp 16003 89
imp 8273 16004
imp 6422 16005
= 319 650
imp 16007 89
all 16008
imp 16009 89
+ 12214 1
= 16011 1031
imp 16012 89
all 16013
imp 16014 89
imp 123 16015
imp 16010 16016
all 16017
= 16011 163
imp 16019 89
all 16020
imp 16021 89
imp 123 16022
imp 580 16023
all 16024
all 16025
spec 172 51 2298
spec 16026 183 16027
spec 16018 127 16028
spec 16006 127 16029
spec 323 17 2298
mp 6418 16030 16031
spec 107 127 2298
mp 16000 16032 16033
mp 15965 15996 16034
mp 15951 15960 16035
mp 15944 15947 16036
mp 547 2298 16037
* 1 15937
+ 16039 142
* 16040 268
+ 16041 5
= 15939 16042
spec 15909 16040 2298
s 557
* 16045 15905
+ 282 16046
* 1 15905
+ 16048 282
* 16049 515
+ 16050 17
= 16047 16051
s 15121
* 14546 599
+ 16054 5
* 16053 16055
+ 599 16056
* 1 16055
+ 16058 599
* 16059 14547
+ 16060 5
= 16057 16061
all 16062
s 15144
* 14573 17
+ 16065 5
* 16064 16066
+ 17 16067
* 1 16066
+ 16069 17
* 16070 14574
+ 16071 5
= 16068 16072
all 16073
all 16074
spec 542 267 2298
spec 16075 142 16076
spec 16063 5 16077
spec 16052 1 16078
mp 16043 16044 16079
intro 16080
mp 15911 16038 16081
intro 16082
mp 15914 2298 16083
= 15199 15919
imp 16085 89
all 16086
imp 16087 89
* 13737 1
= 16089 5
imp 16090 89
all 16091
imp 16092 89
+ 777 5
= 16094 13774
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 13773 16099
imp 16100 89
imp 16093 16101
imp 13781 16102
+ 16054 127
* 15853 16104
= 184 13783
imp 16106 89
all 16107
imp 16108 89
+ 13788 17
= 810 16110
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 16109 16115
imp 16116 89
* 13783 1
= 16118 5
imp 16119 89
all 16120
imp 16121 89
+ 810 5
= 16123 16110
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 16109 16128
imp 16129 89
imp 16122 16130
imp 16117 16131
all 16132
= 184 14323
imp 16134 89
all 16135
imp 16136 89
+ 14328 17
= 1249 16138
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 16137 16143
imp 16144 89
* 14323 1
= 16146 5
imp 16147 89
all 16148
imp 16149 89
+ 1249 5
= 16151 16138
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
imp 16137 16156
imp 16157 89
imp 16150 16158
imp 16145 16159
all 16160
all 16161
= 1511 549
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 547 16167
imp 16168 89
+ 1511 5
= 16170 549
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
imp 547 16175
imp 16176 89
imp 561 16177
imp 16169 16178
all 16179
all 16180
all 16181
spec 575 599 2298
spec 16182 282 16183
spec 16162 5 16184
spec 16133 1 16185
spec 16103 16105 16186
mp 615 16187 2298
= 15199 15916
imp 16189 89
all 16190
imp 16191 89
* 876 606
s 16193
* 16194 142
s 16195
= 16089 16196
imp 16197 89
all 16198
imp 16199 89
* 16196 5
= 16089 16201
imp 16202 89
all 16203
imp 16204 89
imp 16200 16205
= 16118 17
imp 16207 89
all 16208
imp 16209 89
= 16118 69
imp 16211 89
all 16212
imp 16213 89
imp 16210 16214
all 16215
spec 352 15850 2298
spec 16216 15853 16217
spec 16206 16104 16218
* 6 606
s 16220
* 16221 1
= 16222 16196
imp 16223 89
all 16224
imp 16225 89
imp 6008 16226
spec 16227 5 2298
mp 598 16228 2298
mp 16192 16219 16229
mp 16088 16188 16230
intro 16231
intro 16232
gen 16233
gen 16234
mp 15931 16084 16235
intro 16236
mp 15934 15940 16237
intro 16238
mp 15902 2298 16239
intro 16240
gen 16241
mp 15861 15884 16242
intro 16243
dne 16244
intro 16245
intro 16246
intro 16247
gen 16248
gen 16249
gen 16250
gen 16251
mp 639 15849 16252
intro 16253
mp 547 2298 2298
intro 16255
intro 16256
mp 555 2298 16257
intro 16258
dne 16259
mp 547 2298 16260
mp 553 2298 2298
intro 16262
intro 16263
mp 555 2298 16264
intro 16265
dne 16266
= 3320 15885
imp 16268 89
all 16269
imp 16270 89
= 15121 17
imp 16272 89
all 16273
+ 606 127
+ 14579 142
= 16275 16276
imp 16277 89
all 16278
imp 16279 89
* 8 14547
+ 16281 127
= 3320 16282
spec 16278 8 2298
* 18 14574
+ 16285 142
= 7702 16286
* 5 14547
+ 16288 127
refl 599
law 16290
subst 2088 599 16289 2298 16291
* 17 14574
+ 16293 142
+ 16294 1
= 16295 16286
* 14574 5
= 1 16297
refl 15121
law 16299
subst 16298 15121 17 2298 16300
subst 1659 17 15121 16301 6815
+ 16294 16297
= 16303 1
* 1 5136
* 5 5136
+ 283 127
+ 16306 16307
+ 5 16308
+ 6673 16309
+ 16305 16310
+ 1 16311
= 1 16286
= 16286 1
+ 16306 283
+ 5 16315
+ 6673 16316
+ 16305 16317
+ 1 16318
+ 16319 127
* 5 5198
* 17 5198
+ 16322 7283
+ 17 16323
+ 937 16324
+ 16321 16325
+ 5 16326
+ 16327 142
= 16328 1
+ 16318 127
+ 1 16330
+ 16326 142
+ 5 16332
= 16333 8
= 16332 1
+ 16317 127
+ 16305 16336
+ 16325 142
+ 16321 16338
+ 16321 1
= 16339 16340
= 16338 1
+ 16316 127
+ 6673 16343
+ 16324 142
+ 937 16345
+ 937 1
= 16346 16347
= 16345 1
+ 16315 127
+ 5 16350
+ 16323 142
+ 17 16352
= 16353 25
+ 16323 1
+ 7283 1
+ 16322 16356
= 16355 16357
* 599 606
* 127 16359
+ 16360 5
+ 16361 1
+ 16360 8
= 16362 16363
all 16364
spec 23 16306 2298
spec 16365 283 16366
spec 16358 127 16367
refl 16351
law 16369
subst 16354 16350 16308 16368 16370
+ 16324 1
+ 17 16355
= 16372 16373
+ 127 8
= 174 16375
all 16376
spec 23 5 2298
spec 16377 16315 16378
spec 16374 127 16379
subst 16349 16351 16309 16371 16380
refl 16344
law 16382
subst 16348 16343 16309 16381 16383
+ 16325 1
+ 937 16372
= 16385 16386
+ 7423 5
+ 16388 1
+ 7423 8
= 16389 16390
all 16391
spec 23 6673 2298
spec 16392 16316 16393
spec 16387 127 16394
subst 16342 16344 16310 16384 16395
refl 16337
law 16397
subst 16341 16336 16310 16396 16398
+ 16326 1
+ 16321 16385
= 16400 16401
* 17 16359
+ 16403 5
+ 16404 1
+ 16403 8
= 16405 16406
all 16407
spec 23 16305 2298
spec 16408 16317 16409
spec 16402 127 16410
subst 16335 16337 16311 16399 16411
refl 16331
law 16413
subst 16334 16330 16311 16412 16414
+ 16327 1
+ 5 16400
= 16416 16417
spec 23 1 2298
spec 22 16318 16419
spec 16418 127 16420
subst 16329 16331 16312 16415 16421
= 16286 6602
= 16285 1
+ 5136 282
+ 51 16425
* 13 16426
+ 5198 599
+ 51 16428
* 8120 16429
= 16430 1
+ 16305 6673
+ 1 16432
+ 16433 16316
+ 16321 937
+ 5 16435
+ 16436 16324
= 16437 1
+ 16432 16316
+ 1 16439
+ 16435 16324
+ 5 16441
= 16442 8
+ 16435 1
+ 16321 16347
= 16444 16445
spec 16408 6673 16409
spec 16446 16316 16447
refl 16440
law 16449
subst 16443 16439 16318 16448 16450
+ 16436 1
+ 5 16444
= 16452 16453
spec 22 16432 16419
spec 16454 16316 16455
subst 16438 16440 16319 16451 16456
* 1 16426
* 5 16426
+ 16458 16459
* 5 16429
* 17 16429
+ 16461 16462
= 16463 1
+ 16433 16459
+ 16436 16462
= 16466 16452
= 16462 1
* 5 51
* 5 16425
+ 16469 16470
* 17 16428
+ 4900 16472
= 16473 1
+ 5 16470
+ 17 16472
= 16476 25
+ 5198 1
* 17 16478
+ 16322 70
= 16479 16480
* 127 8
+ 163 341
= 16482 16483
all 16484
spec 74 5 2298
spec 16485 5136 16486
spec 16481 282 16487
refl 16475
law 16489
subst 16477 16470 16315 16488 16490
+ 1 16472
= 16473 16492
refl 16471
law 16494
subst 16493 16469 5 11191 16495
subst 16474 16475 16316 16491 16496
* 17 319
+ 4900 70
= 16498 16499
spec 16485 51 16486
spec 16500 16425 16501
subst 16468 16471 16316 16497 16502
refl 16465
law 16504
subst 16467 16459 16316 16503 16505
+ 1 16462
= 16463 16507
= 16461 1
* 1 16425
+ 52 16510
* 5 16428
+ 16469 16512
= 16513 1
+ 1 16510
+ 5 16512
= 16516 8
* 5 16478
+ 16321 59
= 16518 16519
spec 74 1 2298
spec 73 5136 16521
spec 16520 282 16522
refl 16515
law 16524
subst 16517 16510 16432 16523 16525
+ 1 16512
= 16513 16527
spec 53 1 2298
refl 16511
law 16530
subst 16528 52 1 16529 16531
subst 16514 16515 16433 16526 16532
* 5 319
+ 16469 59
= 16534 16535
spec 73 51 16521
spec 16536 16425 16537
subst 16509 16511 16433 16533 16538
refl 16460
law 16540
subst 16508 16458 16433 16539 16541
subst 16464 16465 16434 16506 16542
* 8120 1
+ 59 70
= 16544 16545
spec 80 1 2298
spec 79 5 16547
spec 16546 16426 16548
subst 16431 16460 16434 16543 16549
subst 16431 16434 16319 16457 16550
* 13 14547
* 8120 14574
= 16553 16544
= 14574 1
+ 16425 51
+ 16428 51
= 16557 1
+ 51 282
+ 5136 16559
+ 5198 319
+ 51 16478
= 16561 16562
+ 16359 8
+ 16359 1
+ 5 16565
= 16564 16566
all 16567
spec 34 5136 2298
spec 16568 51 16569
spec 16563 282 16570
+ 5136 11515
+ 599 51
+ 5198 16573
= 16574 16478
spec 7774 51 7775
refl 16572
law 16577
subst 16575 11515 16559 16576 16578
+ 16428 1
+ 5198 1503
= 16580 16581
+ 16359 5
+ 16583 1
= 16584 16564
all 16585
spec 23 5136 2298
spec 16586 282 16587
spec 16582 51 16588
subst 16558 16572 16560 16579 16589
subst 16558 16560 16426 16571 16590
s 16425
= 1 16557
+ 16425 0
s 16594
+ 16428 0
s 16596
= 16597 208
add0 16425
law 16599
refl 16595
law 16601
subst 16598 16594 16425 16600 16602
addS 16425 0
law 16604
subst 16558 16595 16592 16603 16605
refl 16556
law 16607
subst 16593 16556 16592 16606 16608
= 14574 208
= 14573 1
* 11501 282
* 16559 599
= 16613 1
+ 282 5136
spec 7774 5136 7775
+ 15970 5136
* 51 599
+ 16618 5198
+ 1 5198
= 16619 16620
spec 56 282 2298
refl 16617
law 16623
subst 16621 15970 282 16622 16624
* 16559 1
+ 55 1283
= 16626 16627
+ 51 5
* 16629 1
+ 55 59
= 16630 16631
all 16632
spec 80 51 2298
spec 16633 142 16634
spec 16628 282 16635
subst 16614 16617 16615 16625 16636
subst 16614 16615 16425 16616 16637
= 14573 7309
= 650 1
= 1 11515
= 11515 1
+ 142 0
s 16643
= 11103 208
add0 142
law 16646
refl 16644
law 16648
subst 16645 16643 142 16647 16649
addS 142 0
law 16651
subst 16642 16644 648 16650 16652
refl 11513
law 16654
subst 16641 11513 648 16653 16655
subst 16640 11513 11501 11518 16656
refl 14546
law 16658
subst 16639 648 11501 16657 16659
subst 16611 16612 16425 16638 16660
refl 14547
law 16662
subst 16610 14546 16425 16661 16663
subst 16555 16592 16556 16609 16664
subst 16555 16556 16426 16591 16665
refl 16552
law 16667
subst 16554 14547 16426 16666 16668
= 16285 14579
refl 16281
law 16671
subst 16670 8 13 8146 16672
subst 16424 16552 16427 16669 16673
subst 16424 16427 16319 16551 16674
refl 16282
law 16676
subst 16423 16281 16319 16675 16677
subst 16314 16320 16312 16422 16678
subst 16313 16282 16312 16679 16677
+ 16309 16433
+ 7283 142
+ 16322 16682
+ 17 16683
+ 16684 16436
= 16685 1
+ 6673 16308
+ 16305 16687
+ 1 16688
+ 5 16689
+ 937 16683
+ 16321 16691
+ 5 16692
+ 17 16693
= 16694 1
+ 5 16688
+ 1 16696
+ 17 16692
+ 5 16698
= 16699 8
= 16698 1
+ 5 16687
+ 16305 16702
+ 17 16691
+ 16321 16704
= 16705 16340
+ 17 16347
+ 937 25
= 16707 16708
+ 5 128
= 16375 16710
all 16711
spec 34 5 2298
spec 16712 6673 16713
spec 16709 16308 16714
refl 16703
law 16716
subst 16706 16702 16310 16715 16717
+ 17 16340
+ 16321 25
= 16719 16720
spec 16712 16305 16713
spec 16721 16687 16722
subst 16701 16703 16311 16718 16723
refl 16697
law 16725
subst 16700 16696 16311 16724 16726
spec 16712 1 16713
spec 32 16688 16728
subst 16695 16697 16312 16727 16729
+ 16308 16433
+ 5 16731
+ 16683 16436
+ 17 16733
= 16734 25
= 16733 1
+ 6673 16307
+ 16305 16737
+ 1 16738
+ 16306 16739
+ 937 16682
+ 16321 16741
+ 5 16742
+ 16322 16743
= 16744 1
+ 16306 16738
+ 1 16746
+ 16322 16742
+ 5 16748
= 16749 8
= 16748 1
+ 16306 16737
+ 16305 16752
+ 16322 16741
+ 16321 16754
= 16755 16340
+ 16322 16347
+ 16322 1
+ 937 16758
= 16757 16759
+ 16360 1
+ 5 16761
= 16363 16762
all 16763
spec 34 16306 2298
spec 16764 6673 16765
spec 16760 16307 16766
refl 16753
law 16768
subst 16756 16752 16687 16767 16769
+ 16322 16340
+ 16321 16758
= 16771 16772
spec 16764 16305 16765
spec 16773 16737 16774
subst 16751 16753 16688 16770 16775
refl 16747
law 16777
subst 16750 16746 16688 16776 16778
+ 16322 8
+ 5 16758
= 16780 16781
spec 16764 1 16765
spec 16782 16738 16783
subst 16745 16747 16689 16779 16784
+ 16307 16433
+ 16306 16786
+ 16682 16436
+ 16322 16788
= 16789 16758
= 16788 1
+ 6673 127
+ 16305 16792
+ 1 16793
+ 283 16794
+ 937 142
+ 16321 16796
+ 5 16797
+ 7283 16798
= 16799 1
+ 283 16793
+ 1 16801
+ 7283 16797
+ 5 16803
= 16804 8
= 16803 1
+ 283 16792
+ 16305 16807
+ 7283 16796
+ 16321 16809
= 16810 16340
+ 7283 16347
+ 937 16356
= 16812 16813
+ 7351 8
+ 7351 1
+ 5 16816
= 16815 16817
all 16818
spec 34 283 2298
spec 16819 6673 16820
spec 16814 127 16821
refl 16808
law 16823
subst 16811 16807 16737 16822 16824
+ 7283 16340
+ 16321 16356
= 16826 16827
spec 16819 16305 16820
spec 16828 16792 16829
subst 16806 16808 16738 16825 16830
refl 16802
law 16832
subst 16805 16801 16738 16831 16833
+ 7283 8
+ 5 16356
= 16835 16836
spec 16819 1 16820
spec 16837 16793 16838
subst 16800 16802 16739 16834 16839
+ 127 16433
+ 283 16841
+ 142 16436
+ 7283 16843
= 16844 16356
= 16843 1
+ 127 16432
+ 1 16847
+ 142 16435
+ 5 16849
= 16850 8
= 16849 1
+ 127 6673
+ 16305 16853
+ 142 937
+ 16321 16855
= 16856 16340
spec 7291 6673 7292
refl 16854
law 16859
subst 16857 16853 16792 16858 16860
+ 142 16340
+ 16321 143
= 16862 16863
+ 282 8
+ 5 1344
= 16865 16866
all 16867
spec 34 127 2298
spec 16868 16305 16869
spec 16864 6673 16870
subst 16852 16854 16793 16861 16871
refl 16848
law 16873
subst 16851 16847 16793 16872 16874
spec 16868 1 16869
spec 11508 16432 16876
subst 16846 16848 16794 16875 16877
refl 16842
law 16879
subst 16845 16841 16794 16878 16880
+ 16682 1
+ 7283 143
= 16882 16883
+ 7351 5
+ 16885 1
= 16886 16815
all 16887
spec 23 283 2298
spec 16888 127 16889
spec 16884 16433 16890
subst 16791 16842 16795 16881 16891
subst 16791 16795 16739 16840 16892
refl 16787
law 16894
subst 16790 16786 16739 16893 16895
+ 16683 1
+ 16322 16882
= 16897 16898
spec 16365 16307 16366
spec 16899 16433 16900
subst 16736 16787 16740 16896 16901
subst 16736 16740 16689 16785 16902
refl 16732
law 16904
subst 16735 16731 16689 16903 16905
+ 16684 1
+ 17 16897
= 16907 16908
spec 16377 16308 16378
spec 16909 16433 16910
subst 16686 16732 16690 16906 16911
subst 16686 16690 16312 16730 16912
+ 16309 15121
+ 16684 16297
= 16915 16907
= 16297 1
* 16426 1
* 16429 5
= 16919 1
* 16425 1
+ 55 16921
* 16428 5
+ 248 16923
= 16924 1
+ 1 16921
+ 5 16923
= 16927 8
= 16923 1
+ 10647 1283
* 5198 5
+ 16931 5212
= 16932 1
+ 16305 1283
+ 16321 5212
= 16935 16340
= 1554 7309
spec 66 282 2298
spec 16937 1 16938
refl 16934
law 16940
subst 16936 1283 6673 16939 16941
= 16932 8444
= 16931 1
* 142 6673
* 282 937
= 16946 1
* 4362 282
* 283 1
* 5 1283
= 16949 16950
spec 85 142 4330
spec 16951 282 16952
* 1428 282
* 1744 599
= 16955 7309
spec 10617 1 10618
refl 16954
law 16958
subst 16956 1428 4362 16957 16959
= 1 16955
spec 12732 1 12733
spec 4389 282 16962
subst 16961 16954 16945 16963 16959
subst 16947 16954 16948 16960 16964
subst 16947 16948 16305 16953 16965
* 282 5212
= 16967 1283
refl 10648
law 16969
subst 16968 1283 6673 16939 16970
* 5198 1
* 282 1554
= 16972 16973
spec 12732 282 12733
spec 16974 1 16975
subst 16944 10648 16945 16971 16976
subst 16944 16945 16305 16966 16977
refl 16930
law 16979
subst 16943 10647 16305 16978 16980
subst 16933 16934 16432 16942 16981
* 16428 1
+ 16972 1554
= 16983 16984
* 16583 1
* 16359 1
+ 16987 59
= 16986 16988
all 16989
spec 80 5136 2298
spec 16990 282 16991
spec 16985 1 16992
subst 16929 16930 16432 16982 16993
refl 16926
law 16995
subst 16928 16921 16432 16994 16996
+ 1 16923
= 16924 16998
spec 56 1 2298
refl 16922
law 17001
subst 16999 55 1 17000 17002
subst 16925 16926 16433 16997 17003
* 16429 1
+ 55 16983
= 17005 17006
spec 16633 16425 16634
spec 17007 1 17008
subst 16920 16922 16433 17004 17009
= 16297 64
subst 17011 14547 16426 16666 16300
subst 16917 16918 16433 17010 17012
refl 16914
law 17014
subst 16916 15121 16433 17013 17015
+ 1 16297
= 16303 17017
= 16294 1
= 16294 6602
= 16293 1
= 16293 70
refl 16288
law 17023
subst 17022 14547 16426 16666 17024
subst 17021 16459 16316 16503 17025
refl 16289
law 17027
subst 17020 16288 16316 17026 17028
subst 17019 16343 16309 16381 17029
+ 16289 15121
refl 17031
law 17032
subst 17018 16289 16309 17030 17033
subst 16304 16914 16681 17016 17034
subst 16304 16681 16312 16913 17035
subst 16304 16312 16282 16680 17036
subst 16296 15121 17 16302 17037
subst 16287 16289 599 16292 17038
mp 16283 16284 17039
intro 17040
mp 16280 2298 17041
intro 17042
gen 17043
mp 16274 2298 17044
intro 17045
dne 17046
mp 16271 2298 17047
intro 17048
gen 17049
mp 552 16267 17050
intro 17051
dne 17052
mp 566 16261 17053
intro 17054
intro 17055
intro 17056
gen 17057
gen 17058
gen 17059
gen 17060
gen 17061
mp 576 16254 17062
intro 17063
* 753 1871
+ 127 17065
= 17066 1
* 127 127
* 17 17068
* 1 17069
+ 17 1998
+ 5 17071
+ 17070 17072
+ 4319 17073
+ 4310 17074
+ 64 17075
* 5 1871
+ 17077 127
* 17078 648
+ 17079 17
= 1 17080
= 17080 1
+ 17070 17071
+ 4319 17083
+ 4310 17084
+ 64 17085
+ 17086 5
* 5 1993
* 142 142
* 127 17089
* 5 17090
+ 127 4321
+ 17091 17092
+ 4322 17093
+ 17088 17094
+ 4326 17095
+ 17096 17
= 17097 1
+ 17085 5
+ 64 17099
+ 17095 17
+ 4326 17101
+ 4326 1
= 17102 17103
= 17101 1
+ 17084 5
+ 4310 17106
+ 17094 17
+ 17088 17108
+ 17088 1
= 17109 17110
= 17108 1
+ 17083 5
+ 4319 17113
+ 17093 17
+ 4322 17115
+ 4322 1
= 17116 17117
= 17115 1
+ 17071 5
+ 17070 17120
+ 17092 17
+ 17091 17122
+ 17091 1
= 17123 17124
= 17122 1
+ 5 1998
+ 17 17127
+ 127 25
+ 17 128
= 17129 17130
spec 11509 5 11510
spec 17131 1998 17132
+ 1998 5
+ 17 17134
+ 4321 17
+ 127 17136
= 17137 128
+ 4321 1
+ 1 4321
= 17139 17140
spec 15 1998 2298
spec 17141 5 17142
refl 17135
law 17144
subst 17138 17134 17127 17143 17145
+ 17092 1
+ 127 17139
= 17147 17148
spec 11526 1998 11527
spec 17149 5 17150
subst 17126 17135 17128 17146 17151
subst 17126 17128 17072 17133 17152
refl 17121
law 17154
subst 17125 17120 17072 17153 17155
+ 17093 1
+ 17091 17147
= 17157 17158
* 282 282
* 142 17160
* 17 17161
+ 17162 5
+ 17163 1
+ 17162 8
= 17164 17165
all 17166
spec 23 17070 2298
spec 17167 17071 17168
spec 17159 5 17169
subst 17119 17121 17073 17156 17170
refl 17114
law 17172
subst 17118 17113 17073 17171 17173
+ 17094 1
+ 4322 17157
= 17175 17176
* 17 5136
+ 17178 5
+ 17179 1
+ 17178 8
= 17180 17181
all 17182
spec 23 4319 2298
spec 17183 17083 17184
spec 17177 5 17185
subst 17112 17114 17074 17174 17186
refl 17107
law 17188
subst 17111 17106 17074 17187 17189
+ 17095 1
+ 17088 17175
= 17191 17192
* 17 884
+ 17194 5
+ 17195 1
+ 17194 8
= 17196 17197
all 17198
spec 23 4310 2298
spec 17199 17084 17200
spec 17193 5 17201
subst 17105 17107 17075 17190 17202
refl 17100
law 17204
subst 17104 17099 17075 17203 17205
+ 17096 1
+ 4326 17191
= 17207 17208
+ 17134 1
+ 1998 8
= 17210 17211
all 17212
spec 23 64 2298
spec 17213 17085 17214
spec 17209 5 17215
subst 17098 17100 17076 17206 17216
= 17080 42
= 17079 1
+ 4319 17
+ 64 17220
* 17221 11456
+ 4322 127
+ 4326 17223
* 17224 11501
= 17225 1
+ 64 4310
+ 17227 17084
+ 4326 17088
+ 17229 1
+ 4326 17110
= 17230 17231
spec 17213 4310 17214
spec 17232 17084 17233
* 64 11456
* 17220 11456
+ 17235 17236
* 4326 11501
* 17223 11501
+ 17238 17239
= 17240 1
+ 17227 17236
+ 17229 17239
= 17243 17230
= 17239 1
+ 4319 17070
+ 17246 17071
+ 4322 17091
+ 17248 1
+ 4322 17124
= 17249 17250
spec 17183 17070 17184
spec 17251 17071 17252
* 4319 11456
* 17 11456
+ 17254 17255
* 4322 11501
* 127 11501
+ 17257 17258
= 17259 1
+ 17246 17255
+ 17248 17258
= 17262 17249
= 17258 1
+ 4900 1998
* 127 51
+ 17266 4321
= 17267 17140
refl 17265
law 17269
subst 17268 4900 17 4901 17270
* 127 319
+ 17266 341
= 17272 17273
* 142 8
+ 1776 1428
= 17275 17276
all 17277
spec 74 17 2298
spec 17278 51 17279
spec 17274 127 17280
subst 17264 17265 17071 17271 17281
refl 17261
law 17283
subst 17263 17255 17071 17282 17284
+ 1 17258
= 17259 17286
= 17257 1
* 4319 51
* 4319 127
+ 17289 17290
* 4322 51
* 4322 142
+ 17292 17293
= 17294 1
+ 4319 17290
+ 4322 17293
= 17297 17117
= 17293 1
* 1998 127
* 1 17300
* 4321 142
* 5 17302
= 17303 59
spec 5393 127 5394
refl 17301
law 17306
subst 17304 17300 17069 17305 17307
* 4322 1
* 5 5391
= 17309 17310
spec 85 1998 4330
spec 17311 127 17312
subst 17299 17301 17070 17308 17313
refl 17296
law 17315
subst 17298 17290 17070 17314 17316
+ 1 17293
= 17294 17318
spec 53 4319 2298
refl 17291
law 17321
subst 17319 17289 4319 17320 17322
subst 17295 17296 17246 17317 17323
* 4322 319
+ 17292 17309
= 17325 17326
* 17178 8
* 17178 5
* 17178 1
+ 17329 17330
= 17328 17331
all 17332
spec 74 4319 2298
spec 17333 51 17334
spec 17327 127 17335
subst 17288 17291 17246 17324 17336
refl 17256
law 17338
subst 17287 17254 17246 17337 17339
subst 17260 17261 17247 17285 17340
* 17223 1
+ 17309 341
= 17342 17343
* 17179 1
+ 17330 59
= 17345 17346
all 17347
spec 80 4319 2298
spec 17348 17 17349
spec 17344 11456 17350
subst 17245 17256 17247 17341 17351
subst 17245 17247 17084 17253 17352
refl 17242
law 17354
subst 17244 17236 17084 17353 17355
+ 1 17239
= 17240 17357
= 17238 1
* 64 51
* 64 127
+ 17360 17361
* 4326 51
* 4326 142
+ 17363 17364
= 17365 1
+ 64 17361
+ 4326 17364
= 17368 17103
spec 4329 127 4331
refl 17367
law 17371
subst 17369 17361 4310 17370 17372
+ 1 17364
= 17365 17374
spec 53 64 2298
refl 17362
law 17377
subst 17375 17360 64 17376 17378
subst 17366 17367 17227 17373 17379
* 4326 319
+ 17363 4327
= 17381 17382
* 1998 8
* 1998 5
+ 17385 5359
= 17384 17386
all 17387
spec 74 64 2298
spec 17388 51 17389
spec 17383 127 17390
subst 17359 17362 17227 17380 17391
refl 17237
law 17393
subst 17358 17235 17227 17392 17394
subst 17241 17242 17228 17356 17395
* 17224 1
+ 4327 17342
= 17397 17398
* 17134 1
+ 5359 59
= 17400 17401
all 17402
spec 80 64 2298
spec 17403 17220 17404
spec 17399 11456 17405
subst 17226 17237 17228 17396 17406
subst 17226 17228 17086 17234 17407
* 17221 386
* 17224 648
= 17410 17397
= 648 1
spec 7291 51 7292
= 1 11513
= 11513 1
= 16644 208
refl 11480
law 17417
subst 17416 5953 127 5955 17418
addS 127 0
law 17420
subst 17415 11480 386 17419 17421
refl 11476
law 17423
subst 17414 11476 386 17422 17424
subst 17412 11476 11456 17413 17425
refl 17409
law 17427
subst 17411 386 11456 17426 17428
* 1 648
= 17079 17430
= 17078 1
+ 64 4319
+ 17433 17
+ 4326 4322
+ 17435 1
+ 4326 17117
= 17436 17437
spec 17213 4319 17214
spec 17438 17 17439
= 17078 7702
= 17077 1
* 1 17127
* 5 25
+ 4326 59
= 17444 17445
spec 73 5 16521
spec 17446 1998 17447
= 17077 59
= 1871 1
= 1871 42
refl 532
law 17452
subst 17451 436 1998 4365 17453
subst 17450 17134 17127 17143 17454
refl 535
law 17456
subst 17449 532 17127 17455 17457
subst 17442 17443 17433 17448 17458
refl 536
law 17460
subst 17441 535 17433 17459 17461
subst 17432 17434 17221 17440 17462
refl 537
law 17464
subst 17431 536 17221 17463 17465
subst 17219 17409 17222 17429 17466
subst 17219 17222 17086 17408 17467
refl 538
law 17469
subst 17218 537 17086 17468 17470
subst 17082 17087 17076 17217 17471
subst 17081 538 17076 17472 17470
+ 17070 17127
+ 4319 17474
+ 4310 17475
+ 64 17476
+ 17 17477
+ 17 4321
+ 17091 17479
+ 4322 17480
+ 17088 17481
+ 4326 17482
+ 127 17483
= 17484 1
+ 17 17476
+ 64 17486
+ 127 17482
+ 4326 17488
= 17489 17103
= 17488 1
+ 17 17475
+ 4310 17492
+ 127 17481
+ 17088 17494
= 17495 17110
= 17494 1
+ 17 17474
+ 4319 17498
+ 127 17480
+ 4322 17500
= 17501 17117
= 17500 1
+ 17070 17128
+ 127 17479
+ 17091 17505
= 17506 17124
refl 17504
law 17508
subst 17507 17128 17072 17133 17509
+ 127 17124
+ 17091 128
= 17511 17512
spec 11509 17070 11510
spec 17513 17127 17514
subst 17503 17504 17073 17510 17515
refl 17499
law 17517
subst 17502 17498 17073 17516 17518
+ 127 17117
+ 4322 128
= 17520 17521
spec 11509 4319 11510
spec 17522 17474 17523
subst 17497 17499 17074 17519 17524
refl 17493
law 17526
subst 17496 17492 17074 17525 17527
+ 127 17110
+ 17088 128
= 17529 17530
spec 11509 4310 11510
spec 17531 17475 17532
subst 17491 17493 17075 17528 17533
refl 17487
law 17535
subst 17490 17486 17075 17534 17536
+ 127 17103
+ 4326 128
= 17538 17539
spec 11509 64 11510
spec 17540 17476 17541
subst 17485 17487 17076 17537 17542
= 17066 128
= 17065 1
+ 1 1058
+ 51 17546
* 17547 17127
+ 5 4370
+ 51 17549
* 17550 17479
= 17551 1
+ 4310 17246
+ 64 17553
+ 17127 17554
+ 17088 17248
+ 4326 17556
+ 17479 17557
= 17558 1
+ 17070 1998
+ 4319 17560
+ 4310 17561
+ 64 17562
+ 5 17563
+ 17091 4321
+ 4322 17565
+ 17088 17566
+ 4326 17567
+ 17 17568
= 17569 1
+ 5 17562
+ 64 17571
+ 17 17567
+ 4326 17573
= 17574 17103
= 17573 1
+ 5 17561
+ 4310 17577
+ 17 17566
+ 17088 17579
= 17580 17110
= 17579 1
+ 5 17560
+ 4319 17583
+ 17 17565
+ 4322 17585
= 17586 17117
+ 17 17124
+ 17091 25
= 17588 17589
spec 16712 17070 16713
spec 17590 1998 17591
refl 17584
law 17593
subst 17587 17583 17474 17592 17594
+ 17 17117
+ 4322 25
= 17596 17597
spec 16712 4319 16713
spec 17598 17560 17599
subst 17582 17584 17475 17595 17600
refl 17578
law 17602
subst 17581 17577 17475 17601 17603
+ 17 17110
+ 17088 25
= 17605 17606
spec 16712 4310 16713
spec 17607 17561 17608
subst 17576 17578 17476 17604 17609
refl 17572
law 17611
subst 17575 17571 17476 17610 17612
+ 17 17103
+ 4326 25
= 17614 17615
spec 16712 64 16713
spec 17616 17562 17617
subst 17570 17572 17477 17613 17618
+ 1998 17554
+ 5 17620
+ 4321 17557
+ 17 17622
= 17623 25
= 17622 1
+ 1998 17553
+ 64 17626
+ 4321 17556
+ 4326 17628
= 17629 17103
= 17628 1
+ 1998 17246
+ 4310 17632
+ 4321 17248
+ 17088 17634
= 17635 17110
= 17634 1
+ 1998 17070
+ 4319 17638
+ 4321 17091
+ 4322 17640
= 17641 17117
spec 17141 17070 17142
refl 17639
law 17644
subst 17642 17638 17560 17643 17645
+ 4321 17117
+ 4322 17139
= 17647 17648
+ 5136 8
+ 5136 1
+ 5 17651
= 17650 17652
all 17653
spec 34 1998 2298
spec 17654 4319 17655
spec 17649 17070 17656
subst 17637 17639 17561 17646 17657
refl 17633
law 17659
subst 17636 17632 17561 17658 17660
+ 4321 17110
+ 17088 17139
= 17662 17663
spec 17654 4310 17655
spec 17664 17246 17665
subst 17631 17633 17562 17661 17666
refl 17627
law 17668
subst 17630 17626 17562 17667 17669
+ 4321 17103
+ 4326 17139
= 17671 17672
spec 17654 64 17655
spec 17673 17553 17674
subst 17625 17627 17563 17670 17675
refl 17621
law 17677
subst 17624 17620 17563 17676 17678
+ 17479 1
+ 17 17139
= 17680 17681
spec 16377 1998 16378
spec 17682 17554 17683
subst 17559 17621 17564 17679 17684
subst 17559 17564 17477 17619 17685
* 51 17127
* 17546 17127
+ 17687 17688
* 51 17479
* 17549 17479
+ 17690 17691
= 17692 1
+ 17127 17688
+ 17479 17691
= 17695 17680
= 17691 1
+ 4310 17070
+ 17433 17698
+ 17088 17091
+ 17435 17700
= 17701 1
+ 4319 17698
+ 64 17703
+ 4322 17700
+ 4326 17705
= 17706 17103
+ 4322 17110
+ 17088 17117
= 17708 17709
+ 17178 1
+ 5 17711
= 17181 17712
all 17713
spec 34 4319 2298
spec 17714 4310 17715
spec 17710 17070 17716
refl 17704
law 17718
subst 17707 17703 17553 17717 17719
spec 17438 17698 17439
subst 17702 17704 17554 17720 17721
* 1058 17127
+ 17443 17723
* 5 17479
* 4370 17479
+ 17725 17726
= 17727 1
+ 17433 17723
+ 17435 17726
= 17730 17436
= 17726 1
* 1058 5
* 1058 1998
+ 17733 17734
* 4370 17
* 4370 4321
+ 17736 17737
= 17738 1
+ 4310 17734
+ 17088 17737
= 17741 17110
= 17737 1
* 127 1998
* 1 17744
* 142 4321
* 5 17746
= 17747 59
= 17746 1
* 436 127
* 1870 142
= 17751 4362
refl 17750
law 17753
subst 17752 436 1998 4365 17754
= 1 17751
* 142 341
= 5340 17757
spec 4390 17 4391
spec 17758 127 17759
subst 17756 17750 17744 17760 17754
subst 17749 17750 17300 17755 17761
subst 17749 17300 17069 17305 17762
refl 17745
law 17764
subst 17748 17744 17069 17763 17765
spec 4373 1998 4374
subst 17743 17745 17070 17766 17767
refl 17740
law 17769
subst 17742 17734 17070 17768 17770
+ 1 17737
= 17738 17772
= 17736 1
* 5 161
= 17775 59
refl 3031
law 17777
subst 17776 163 4300 10629 17778
spec 4373 5 4374
subst 17774 3031 4310 17779 17780
refl 17735
law 17782
subst 17773 17733 4310 17781 17783
subst 17739 17740 17698 17771 17784
* 4370 25
+ 17736 4371
= 17786 17787
* 1988 8
* 1988 5
* 1988 1
+ 17790 17791
= 17789 17792
all 17793
spec 74 1058 2298
spec 17794 5 17795
spec 17788 1998 17796
subst 17732 17735 17698 17785 17797
refl 17729
law 17799
subst 17731 17723 17698 17798 17800
+ 1 17726
= 17727 17802
refl 17724
law 17804
subst 17803 17443 17433 17448 17805
subst 17728 17729 17699 17801 17806
* 17549 1
+ 59 4371
= 17808 17809
spec 79 1058 16547
spec 17810 17127 17811
subst 17697 17724 17699 17807 17812
subst 17697 17699 17554 17722 17813
refl 17694
law 17815
subst 17696 17688 17554 17814 17816
+ 1 17691
= 17692 17818
= 17690 1
* 51 1998
+ 248 17821
* 51 4321
+ 12214 17823
= 17824 1
+ 5 17821
+ 17 17823
= 17827 25
spec 56 1998 2298
refl 17826
law 17830
subst 17828 17821 1998 17829 17831
+ 1 17823
= 17824 17833
spec 56 5 2298
refl 17822
law 17836
subst 17834 248 5 17835 17837
subst 17825 17826 17127 17832 17838
* 51 25
+ 12214 55
= 17840 17841
* 51 8
+ 248 55
= 17843 17844
all 17845
spec 74 51 2298
spec 17846 5 17847
spec 17842 1998 17848
subst 17820 17822 17127 17839 17849
refl 17689
law 17851
subst 17819 17687 17127 17850 17852
subst 17693 17694 17555 17817 17853
* 17550 1
+ 55 17808
= 17855 17856
spec 16633 17546 16634
spec 17857 17127 17858
subst 17552 17689 17555 17854 17859
subst 17552 17555 17477 17686 17860
* 17547 532
* 17550 1871
= 17863 17855
refl 17862
law 17865
subst 17864 532 17127 17455 17866
* 1 1871
= 17065 17868
= 753 1
+ 17546 51
+ 17549 51
= 17872 1
+ 51 1058
+ 1 17874
+ 5 319
+ 51 8
= 17876 17877
spec 34 1 2298
spec 33 51 17879
spec 17878 1058 17880
+ 1058 51
+ 1 17882
+ 4370 51
+ 5 17884
= 17885 8
+ 4370 1
+ 1 4370
= 17887 17888
spec 15 1058 2298
spec 17889 51 17890
refl 17883
law 17892
subst 17886 17882 17874 17891 17893
+ 17549 1
+ 5 17887
= 17895 17896
spec 22 1058 16419
spec 17897 51 17898
subst 17873 17883 17875 17894 17899
subst 17873 17875 17547 17881 17900
s 17546
= 1 17872
+ 17546 0
s 17904
+ 17549 0
s 17906
= 17907 208
add0 17546
law 17909
refl 17905
law 17911
subst 17908 17904 17546 17910 17912
addS 17546 0
law 17914
subst 17873 17905 17902 17913 17915
refl 17871
law 17917
subst 17903 17871 17902 17916 17918
= 753 208
= 655 1
* 11456 1
* 11501 5
= 17923 1
+ 55 341
+ 248 1776
= 17926 1
+ 1 341
+ 5 1776
= 17929 8
refl 17928
law 17931
subst 17930 341 1058 4379 17932
+ 1 1776
= 17926 17934
refl 17925
law 17936
subst 17935 55 1 17000 17937
subst 17927 17928 17546 17933 17938
* 11501 1
+ 55 1428
= 17940 17941
spec 16633 127 16634
spec 17942 1 17943
subst 17924 17925 17546 17939 17944
= 655 64
refl 391
law 17947
subst 17946 386 11456 17426 17948
subst 17921 17922 17546 17945 17949
refl 531
law 17951
subst 17920 391 17546 17950 17952
subst 17870 17902 17871 17919 17953
subst 17870 17871 17547 17901 17954
refl 533
law 17956
subst 17869 531 17547 17955 17957
subst 17545 17862 17548 17867 17958
subst 17545 17548 17477 17861 17959
refl 534
law 17961
subst 17544 533 17477 17960 17962
subst 17067 17478 17076 17543 17963
subst 17067 17076 538 17473 17964
gen 17965
gen 17966
gen 17967
gen 17968
mp 543 17064 17969
intro 17970
imp 510 15857
all 17972
imp 17973 89
all 17974
imp 17975 89
imp 219 17976
all 17977
spec 17977 1 2298
spec 107 1 2298
mp 107 17979 17980
intro 17981
imp 390 15857
all 17983
imp 17984 89
all 17985
imp 17986 89
imp 466 17987
imp 17977 17988
all 17989
= 7 0
imp 17991 89
all 17992
imp 17993 89
imp 17994 521
all 17995
imp 17996 89
all 17997
imp 17998 89
imp 112 17999
ind 17977
s 6492
* 18002 1
* 268 0
s 18004
= 18003 18005
imp 18006 89
all 18007
imp 18008 89
imp 17994 18009
all 18010
spec 17997 0 2298
spec 196 1 2298
imp 112 201
imp 266 18014
spec 5561 0 5562
spec 18015 1 18016
mp 17994 18017 2298
mp 112 18018 6711
mp 195 18013 18019
intro 18020
dne 18021
intro 18022
gen 18023
mp 18011 18012 18024
intro 18025
intro 18026
mp 18000 18001 18027
spec 15080 5 15081
mp 117 18029 15083
mp 466 18030 2298
mp 219 2298 18031
* 14574 17
s 18033
= 15867 18034
imp 18035 89
all 18036
imp 18037 89
imp 5542 18038
all 18039
imp 18040 89
all 18041
imp 18042 89
* 471 5
= 18044 16053
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
* 601 5
= 18051 16064
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 1838 18058
imp 16000 18059
imp 14572 18060
imp 5612 18061
imp 6482 5225
imp 332 18063
all 18064
* 772 5
s 16089
= 18066 18067
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
all 18072
imp 18073 89
imp 466 18074
imp 5529 18075
imp 18065 18076
imp 5641 18077
all 18078
imp 451 2087
imp 332 18080
all 18081
* 805 5
* 13857 1
s 18084
= 18083 18085
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 466 18092
imp 462 18093
imp 18082 18094
imp 3999 18095
all 18096
all 18097
spec 487 127 2298
spec 18098 17 18099
spec 18079 17 18100
spec 18062 5 18101
mp 447 18102 2298
mp 458 18103 2298
spec 107 17 2298
mp 5426 18104 18105
mp 827 18106 2298
* 16194 17
s 18108
= 16222 18109
imp 18110 89
all 18111
imp 18112 89
imp 8699 18113
all 18114
imp 18115 89
all 18116
imp 18117 89
= 7 876
imp 18119 89
all 18120
imp 18121 89
* 14831 1
* 14862 17
s 18124
= 18123 18125
imp 18126 89
all 18127
imp 18128 89
imp 18122 18129
all 18130
imp 18131 89
all 18132
imp 18133 89
* 142 18109
+ 18135 17
* 16194 18136
s 18137
= 16222 18138
imp 18139 89
all 18140
imp 18141 89
imp 8699 18142
all 18143
* 17 16053
+ 18145 1
spec 18132 18146 2298
* 805 1
= 18148 5
imp 18149 89
all 18150
imp 18151 89
s 16297
* 15916 18153
* 127 18153
+ 18155 5
* 14574 18156
s 18157
= 1 18138
* 16194 1
s 18160
* 142 18161
+ 18162 1
* 16194 18163
s 18164
* 16196 18161
= 18165 18166
* 14862 1
s 18168
* 5 18169
+ 18170 1
* 14862 18171
s 18172
* 14862 5
s 18174
* 18175 18169
= 18173 18176
all 18177
spec 498 14574 2298
spec 18178 127 18179
spec 18167 5 18180
refl 18158
law 18182
subst 18159 18158 18154 18181 18183
imp 4795 89
* 16196 18109
= 16222 18186
imp 18187 89
all 18188
imp 18189 89
* 14862 282
s 18191
= 18148 18192
imp 18193 89
all 18194
imp 18195 89
* 18192 5
= 18148 18197
imp 18198 89
all 18199
imp 18200 89
imp 18196 18201
= 16146 17
imp 18203 89
all 18204
imp 18205 89
= 16146 69
imp 18207 89
all 18208
imp 18209 89
imp 18206 18210
all 18211
* 208 599
s 18213
spec 352 18214 2298
spec 18212 15916 18215
spec 18202 18153 18216
= 18123 18192
imp 18218 89
all 18219
imp 18220 89
imp 6008 18221
spec 18222 1 2298
spec 224 142 15811
spec 354 142 5543
mp 8699 18225 2298
mp 9064 18224 18226
mp 18185 18227 2298
mp 1879 18223 18228
mp 16226 18217 18229
mp 18190 2298 18230
intro 18231
* 14862 127
s 18233
* 18192 18234
= 18123 18235
imp 18236 89
all 18237
imp 18238 89
subst 5504 1 142 2298 6778
* 876 777
s 18241
* 18242 1
= 18243 5
imp 18244 89
all 18245
imp 18246 89
* 18153 15916
= 1 18186
* 16196 1
* 1 16196
= 18250 18251
spec 66 15916 2298
spec 18252 18153 18253
refl 18154
law 18255
subst 18249 18154 18248 18254 18256
* 13827 1
= 18258 18109
imp 18259 89
all 18260
imp 18261 89
= 18243 18234
imp 18263 89
all 18264
imp 18265 89
* 18234 5
= 18243 18267
imp 18268 89
all 18269
imp 18270 89
imp 18266 18271
* 1296 810
s 18273
* 18274 1
= 18275 17
imp 18276 89
all 18277
imp 18278 89
= 18275 69
imp 18280 89
all 18281
imp 18282 89
imp 18279 18283
all 18284
spec 352 13798 2298
spec 18285 18153 18286
spec 18272 15916 18287
* 13798 17
= 18289 18153
spec 18260 17 2298
mp 18290 18291 2298
intro 18292
mp 18262 18288 18293
subst 18247 18248 18154 18257 18294
subst 18239 142 1 18240 18295
mp 18190 2298 18296
intro 18297
mp 18185 18232 18298
intro 18299
dne 18300
subst 18152 18154 18158 18184 18301
intro 18302
gen 18303
mp 18144 18147 18304
intro 18305
mp 18134 2298 18306
intro 18307
gen 18308
mp 18047 2298 18309
intro 18310
dne 18311
mp 18118 2298 18312
intro 18313
gen 18314
mp 18050 18107 18315
intro 18316
dne 18317
mp 18043 2298 18318
intro 18319
gen 18320
mp 17975 18032 18321
intro 18322
dne 18323
intro 18324
intro 18325
gen 18326
mp 17990 18028 18327
mp 17978 17982 18328
intro 18329
intro 18330
gen 18331
gen 18332
mp 530 17971 18333
intro 18334
s 163
* 17 18336
+ 18337 5
* 127 18338
s 18339
= 18340 1
* 17 17
* 5 18342
* 1 18343
+ 1379 4326
+ 18344 18345
+ 51 18346
s 436
* 18348 18336
= 1 18349
= 18349 1
+ 51 4326
+ 51 1379
* 18352 18353
+ 51 1998
+ 51 4300
* 18355 18356
= 18357 1
+ 18344 4326
+ 18353 18359
* 5 17069
+ 18361 1998
+ 18356 18362
= 18363 1
+ 1379 18359
+ 51 18365
+ 4300 18362
+ 51 18367
= 18368 319
+ 18361 1
+ 4300 18370
+ 4300 1
+ 18361 18372
= 18371 18373
+ 1993 8
+ 1993 1
+ 5 18376
= 18375 18377
all 18378
spec 34 1379 2298
spec 18379 18344 18380
spec 18374 4326 18381
refl 18366
law 18383
subst 18369 18365 18346 18382 18384
+ 18356 1
+ 51 18372
= 18386 18387
+ 16629 1
= 18389 17877
all 18390
spec 23 51 2298
spec 18391 1379 18392
spec 18388 18359 18393
subst 18364 18366 18347 18385 18394
* 51 18353
* 4326 18353
+ 18396 18397
* 51 18356
* 1998 18356
+ 18399 18400
= 18401 1
+ 18353 18397
+ 18356 18400
= 18404 18386
= 18400 1
+ 4326 18344
+ 1998 1
+ 1 1998
= 18408 18409
spec 15 4326 2298
spec 18410 18344 18411
* 4326 1379
+ 17363 18413
* 1998 51
* 1998 4300
+ 18415 18416
= 18417 1
+ 4326 18413
+ 1998 18416
= 18420 18408
= 18416 1
* 1 18342
* 5 18423
* 5 17068
* 17 18425
= 18426 1
* 64 18342
spec 4329 18342 4331
* 59 18342
* 69 17068
* 1 17068
= 18431 18432
refl 18430
law 18434
subst 18433 59 64 4339 18435
= 1 18431
spec 84 18342 4349
subst 18437 18430 18424 18438 18435
subst 18427 18430 18428 18436 18439
subst 18427 18428 18344 18429 18440
* 17 1379
* 5 18442
* 127 4300
* 17 18444
= 18445 70
= 18444 1
* 1379 17
spec 5368 17 5369
* 70 17
* 163 127
= 18451 1058
refl 18450
law 18453
subst 18452 70 1379 4987 18454
= 1 18451
spec 4346 17 5380
subst 18456 18450 18442 18457 18454
subst 18447 18450 18448 18455 18458
subst 18447 18448 18423 18449 18459
refl 18443
law 18461
subst 18446 18442 18423 18460 18462
spec 7427 1379 7428
subst 18422 18443 18424 18463 18464
subst 18422 18424 18344 18441 18465
refl 18419
law 18467
subst 18421 18413 18344 18466 18468
+ 1 18416
= 18417 18470
spec 53 4326 2298
refl 18414
law 18473
subst 18471 17363 4326 18472 18474
subst 18418 18419 18407 18469 18475
* 1998 319
+ 18415 5359
= 18477 18478
* 4321 8
+ 5360 5391
= 18480 18481
all 18482
spec 74 4326 2298
spec 18483 51 18484
spec 18479 1379 18485
subst 18406 18414 18407 18476 18486
subst 18406 18407 18359 18412 18487
refl 18403
law 18489
subst 18405 18397 18359 18488 18490
+ 1 18400
= 18401 18492
= 18399 1
* 51 51
* 51 1379
+ 18495 18496
* 51 4300
+ 18495 18498
= 18499 1
+ 51 18496
+ 51 18498
= 18502 319
spec 56 1379 2298
refl 18501
law 18505
subst 18503 18496 1379 18504 18506
+ 1 18498
= 18499 18508
spec 56 51 2298
refl 18497
law 18511
subst 18509 18495 51 18510 18512
subst 18500 18501 18353 18507 18513
* 51 319
+ 18495 55
= 18515 18516
spec 17846 51 17847
spec 18517 1379 18518
subst 18494 18497 18353 18514 18519
refl 18398
law 18521
subst 18493 18396 18353 18520 18522
subst 18402 18403 18360 18491 18523
* 18355 1
+ 55 5359
= 18525 18526
spec 16633 4326 16634
spec 18527 18353 18528
subst 18358 18398 18360 18524 18529
subst 18358 18360 18347 18395 18530
* 18352 489
* 18355 18336
= 18533 18525
= 18336 1
+ 1379 51
+ 1 4300
= 18372 18537
spec 15 1379 2298
spec 18538 51 18539
s 1379
+ 4300 51
= 1 18542
= 18542 1
+ 1379 0
s 18545
+ 4300 0
s 18547
= 18548 208
add0 1379
law 18550
refl 18546
law 18552
subst 18549 18545 1379 18551 18553
addS 1379 0
law 18555
subst 18544 18546 18541 18554 18556
refl 18536
law 18558
subst 18543 18536 18541 18557 18559
= 18336 208
refl 489
law 18562
subst 18561 70 1379 4987 18563
subst 18535 18541 18536 18560 18564
subst 18535 18536 18353 18540 18565
refl 18532
law 18567
subst 18534 489 18353 18566 18568
* 1 18336
= 18349 18570
= 18348 1
+ 4326 51
spec 18410 51 18411
s 4326
+ 1998 51
= 1 18576
= 18576 1
+ 4326 0
s 18579
+ 1998 0
s 18581
= 18582 208
add0 4326
law 18584
refl 18580
law 18586
subst 18583 18579 4326 18585 18587
addS 4326 0
law 18589
subst 18578 18580 18575 18588 18590
refl 18573
law 18592
subst 18577 18573 18575 18591 18593
= 18348 208
refl 494
law 18596
subst 18595 69 4326 4868 18597
subst 18572 18575 18573 18594 18598
subst 18572 18573 18352 18574 18599
refl 495
law 18601
subst 18571 494 18352 18600 18602
subst 18351 18532 18354 18569 18603
subst 18351 18354 18347 18531 18604
subst 18350 495 18347 18605 18602
+ 18346 51
+ 4300 1998
+ 18361 18608
+ 18609 51
= 18610 1
+ 51 18345
+ 18344 18612
+ 18361 319
+ 51 18370
= 18614 18615
* 17 17090
+ 18617 8
+ 18617 1
+ 5 18619
= 18618 18620
all 18621
spec 34 18344 2298
spec 18622 51 18623
spec 18616 18345 18624
+ 18345 51
+ 18344 18626
+ 18608 51
+ 18361 18628
= 18629 18370
= 18628 1
+ 1379 18352
+ 4300 319
= 18633 18387
spec 18379 51 18380
spec 18634 4326 18635
+ 1379 18573
+ 4300 18576
= 18638 18372
refl 18637
law 18640
subst 18639 18573 18352 18574 18641
+ 18608 1
+ 4300 18408
= 18643 18644
+ 1993 5
+ 18646 1
= 18647 18375
all 18648
spec 23 1379 2298
spec 18649 4326 18650
spec 18645 51 18651
subst 18631 18637 18632 18642 18652
subst 18631 18632 18612 18636 18653
refl 18627
law 18655
subst 18630 18626 18612 18654 18656
+ 18609 1
+ 18361 18643
= 18658 18659
+ 18617 5
+ 18661 1
= 18662 18618
all 18663
spec 23 18344 2298
spec 18664 18345 18665
spec 18660 51 18666
subst 18611 18627 18613 18657 18667
subst 18611 18613 18347 18625 18668
s 18346
= 1 18610
+ 18346 0
s 18672
+ 18609 0
s 18674
= 18675 208
add0 18346
law 18677
refl 18673
law 18679
subst 18676 18672 18346 18678 18680
addS 18346 0
law 18682
subst 18611 18673 18670 18681 18683
refl 18607
law 18685
subst 18671 18607 18670 18684 18686
= 18340 208
= 18339 1
* 1 4326
+ 18690 5
+ 1 18691
* 17 18692
+ 4316 17
+ 5 18694
* 127 18695
= 18696 1
* 17 18691
+ 70 18698
* 127 18694
+ 163 18700
= 18701 1
+ 1379 18698
+ 4300 18700
= 18704 18372
= 18700 1
* 17 18690
+ 18707 69
* 127 4316
+ 18709 436
= 18710 1
+ 18344 69
+ 18361 436
= 18713 18370
refl 18712
law 18715
subst 18714 69 4326 4868 18716
+ 1 436
= 18710 18718
= 18709 1
* 17 4326
* 1 18721
* 5 17744
= 18723 59
= 17744 1
* 4326 17
spec 7427 17 7428
* 69 17
= 17750 1058
refl 18728
law 18730
subst 18729 69 4326 4868 18731
= 1 17750
spec 7437 17 7438
subst 18733 18728 18721 18734 18731
subst 18725 18728 18726 18732 18735
subst 18725 18726 18343 18727 18736
refl 18722
law 18738
subst 18724 18721 18343 18737 18739
* 1379 4326
spec 5368 4326 5369
* 70 4326
* 163 1998
= 18744 4319
refl 18743
law 18746
subst 18745 70 1379 4987 18747
= 1 18744
spec 4346 4326 5380
subst 18749 18743 18707 18750 18747
subst 18720 18743 18741 18748 18751
subst 18720 18741 18722 18742 18752
subst 18720 18722 18344 18740 18753
refl 18708
law 18755
subst 18719 18707 18344 18754 18756
subst 18711 18712 18359 18717 18757
+ 4316 1
* 127 18759
+ 18709 341
= 18760 18761
spec 17278 18690 17279
spec 18762 5 18763
subst 18706 18708 18359 18758 18764
refl 18703
law 18766
subst 18705 18698 18359 18765 18767
+ 1 18700
= 18701 18769
refl 18699
law 18771
subst 18770 70 1379 4987 18772
subst 18702 18703 18365 18768 18773
spec 17278 1 17279
spec 16484 18691 18775
subst 18697 18699 18365 18774 18776
subst 18697 18365 18346 18382 18777
= 18339 341
= 18338 1
+ 18691 1
+ 18694 5
= 18782 1
+ 18690 13
+ 4316 8
+ 5 18759
= 18785 18786
* 17 4321
+ 18788 8
+ 18788 1
+ 5 18790
= 18789 18791
all 18792
spec 34 18690 2298
spec 18793 1 18794
spec 18787 5 18795
+ 18690 8
+ 4316 18
= 18798 18759
refl 18797
law 18800
subst 18799 8 13 8146 18801
+ 18694 1
+ 4316 25
= 18803 18804
+ 18788 5
+ 18806 1
= 18807 18789
all 18808
spec 23 18690 2298
spec 18809 5 18810
spec 18805 1 18811
subst 18783 18797 18784 18802 18812
subst 18783 18784 18692 18796 18813
= 18338 13
= 18337 1
* 5 18353
* 17 18356
= 18818 1
+ 5 18690
spec 6081 18690 6082
* 5 1379
+ 16469 18822
* 17 4300
+ 4900 18824
= 18825 1
+ 5 18822
+ 17 18824
= 18828 25
= 18824 1
* 64 17
spec 4329 17 4331
* 59 17
* 69 127
= 18834 1058
refl 18833
law 18836
subst 18835 59 64 4339 18837
= 1 18834
spec 84 17 4349
subst 18839 18833 18822 18840 18837
subst 18830 18833 18831 18838 18841
subst 18830 18831 18690 18832 18842
refl 18827
law 18844
subst 18829 18822 18690 18843 18845
+ 1 18824
= 18825 18847
refl 18823
law 18849
subst 18848 16469 5 11191 18850
subst 18826 18827 18820 18846 18851
spec 16500 1379 16501
subst 18819 18823 18820 18852 18853
subst 18819 18820 18691 18821 18854
= 18337 70
refl 490
law 18857
subst 18856 489 18353 18566 18858
subst 18816 18817 18691 18855 18859
refl 491
law 18861
subst 18815 490 18691 18860 18862
subst 18780 18781 18692 18814 18863
refl 492
law 18865
subst 18779 491 18692 18864 18866
subst 18689 18693 18346 18778 18867
refl 493
law 18869
subst 18688 492 18346 18868 18870
subst 18341 18670 18607 18687 18871
subst 18341 18607 18347 18669 18872
subst 18341 18347 495 18606 18873
gen 18874
gen 18875
gen 18876
mp 499 18335 18877
intro 18878
* 13176 5
* 13798 1
s 18881
= 18880 18882
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
all 18887
imp 18888 89
= 58 282
imp 18890 89
all 18891
spec 14571 208 2298
spec 323 1 2298
mp 323 18893 18894
= 128 142
imp 18896 89
all 18897
imp 18898 89
spec 5550 127 5563
+ 208 5
= 18901 17
spec 508 5 2298
+ 6 17
= 18904 1
+ 51 13
+ 183 5
= 1 18907
= 18907 1
+ 11454 5
= 18910 1
+ 51 18
= 18912 319
refl 17877
law 18914
subst 18913 8 13 8146 18915
+ 11454 1
+ 51 25
= 18917 18918
spec 18391 5 18392
spec 18919 1 18920
subst 18911 17877 18906 18916 18921
= 18907 13
= 183 1
+ 5 51
spec 6081 51 6082
= 1 11474
= 11474 1
s 7207
= 11479 208
refl 18929
law 18931
subst 18930 7207 5 7209 18932
addS 5 0
law 18934
subst 18928 18929 6 18933 18935
refl 18925
law 18937
subst 18927 18925 6 18936 18938
subst 18924 18925 16629 18926 18939
refl 7
law 18941
subst 18923 6 16629 18940 18942
subst 18909 18389 18906 18922 18943
subst 18908 7 18906 18944 18942
+ 319 5
spec 18391 1 18392
spec 18390 5 18947
= 18904 42
= 6 1
+ 1 51
spec 15 1 2298
spec 14 51 18952
= 1 18925
= 18925 1
+ 1 0
s 18956
= 18929 208
add0 1
law 18959
refl 18957
law 18961
subst 18958 18956 1 18960 18962
addS 1 0
law 18964
subst 18955 18957 208 18963 18965
refl 18951
law 18967
subst 18954 18951 208 18966 18968
subst 18950 18951 319 18953 18969
refl 18901
law 18971
subst 18949 208 319 18970 18972
subst 18905 18946 18906 18948 18973
subst 18905 18906 7 18945 18974
subst 18905 7 17 2298 18975
mp 18902 18903 18976
intro 18977
mp 510 18900 18978
mp 18899 18979 2298
mp 1838 18895 18980
* 14713 5
s 18258
= 18982 18983
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
* 13176 1
* 13175 13175
* 13175 18992
s 18993
= 18991 18994
imp 18995 89
all 18996
= 319 13175
imp 18998 89
all 18999
imp 19000 89
spec 434 467 2298
= 319 655
imp 19003 89
all 19004
imp 19005 89
imp 332 19006
imp 6422 19007
spec 339 183 2298
spec 19008 282 19009
mp 6418 19010 16031
mp 5641 19011 2298
mp 19001 19002 19012
* 650 777
s 19014
* 19015 5
s 18243
= 19016 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
* 648 17
* 648 14712
* 19025 19026
+ 19027 5
* 14713 19028
= 19029 18983
imp 19030 89
all 19031
imp 19032 89
* 386 13175
* 6519 19034
+ 19035 1
spec 19022 19036 2298
* 13176 19036
* 13798 19035
s 19039
= 19038 19040
spec 19031 19035 2298
= 19029 1
* 13176 19035
+ 19044 18991
* 14713 19027
+ 19046 18982
= 19047 1
+ 19044 18994
* 14712 14712
* 14712 19050
s 19051
+ 19046 19052
= 19053 1
* 600 19035
s 19055
+ 19044 19056
* 13736 19027
s 19058
+ 19046 19059
= 19060 1
+ 13176 600
* 19062 19035
s 19063
+ 14713 13736
* 19065 19027
s 19066
* 1 19027
s 19068
= 19067 19069
= 1 13827
= 13827 1
+ 386 183
* 19073 599
s 19074
+ 648 386
* 19076 606
s 19077
= 19078 1
+ 13175 600
s 19080
= 1 19065
+ 14713 1
+ 14712 1
s 19084
= 19083 19085
spec 11 13175 2298
spec 19086 600 19087
refl 19062
law 19089
subst 19082 19062 19081 19088 19090
= 19078 208
* 19076 1
+ 658 391
= 19093 19094
+ 650 5
* 19096 1
+ 15300 59
= 19097 19098
all 19099
spec 80 386 2298
spec 19100 183 19101
spec 19095 599 19102
refl 19075
law 19104
subst 19092 19074 19080 19103 19105
subst 19079 19081 19062 19091 19106
s 7302
= 13827 19108
+ 386 17
s 19110
= 1 19076
addS 386 17
law 19113
refl 19073
law 19115
subst 19112 19073 19111 19114 19116
= 650 208
+ 648 127
= 1 19119
refl 19110
law 19121
subst 19120 19110 142 2298 19122
refl 648
law 19124
subst 19118 142 19110 19123 19125
subst 16640 19111 19073 19117 19126
refl 13798
law 19128
subst 19109 648 19073 19127 19129
subst 19072 19075 19062 19107 19130
subst 19071 13798 19062 19131 19129
refl 19064
law 19133
subst 19070 19062 13798 19132 19134
+ 19044 19055
s 19136
+ 19046 19058
s 19138
= 19139 208
= 1 19066
* 19065 1
* 14713 1
* 13736 1
+ 19143 19144
= 19142 19145
+ 19015 5
* 19147 1
* 19015 1
+ 19149 59
= 19148 19150
all 19151
spec 80 13176 2298
spec 19152 600 19153
spec 19146 19035 19154
refl 19063
law 19156
subst 19141 19063 19136 19155 19157
refl 19137
law 19159
subst 19140 19136 19063 19158 19160
addS 19044 19055
law 19162
subst 19061 19137 19064 19161 19163
subst 19061 19064 19040 19135 19164
+ 19046 208
= 19053 19166
= 1 19058
= 19058 1
* 183 6519
* 599 19034
* 19170 19171
* 606 19026
* 1 19173
= 19174 19051
* 386 19025
= 1 19176
= 19176 1
* 386 6504
* 386 17
* 648 19180
= 19181 658
refl 19179
law 19183
subst 19182 6504 599 2298 19184
+ 4316 4300
+ 4326 19186
+ 5 19187
= 1 19181
= 19181 1
+ 5 4326
* 11456 19191
* 11501 17071
= 19193 1
+ 19191 19186
+ 17071 1
+ 17 18408
= 19196 19197
spec 16377 4326 16378
spec 19198 19186 19199
* 51 19191
* 127 19191
+ 19201 19202
* 51 17071
* 142 17071
+ 19204 19205
= 19206 1
+ 19191 19202
+ 17071 19205
= 19209 19196
= 19205 1
+ 4300 4316
+ 1 1993
= 18376 19213
spec 15 4300 2298
spec 19214 4316 19215
* 127 4326
+ 163 19217
* 142 1998
+ 161 19219
= 19220 1
+ 4300 19217
+ 1993 19219
= 19223 18376
= 19219 1
* 5 436
* 17 1870
= 19227 70
refl 19226
law 19229
subst 19228 436 1998 4365 19230
* 4300 17
spec 4403 17 4404
* 163 17
* 161 127
= 19235 1058
refl 19234
law 19237
subst 19236 163 4300 10629 19238
= 1 19235
spec 10635 17 10636
subst 19240 19234 19217 19241 19238
subst 19225 19234 19232 19239 19242
subst 19225 19232 19226 19233 19243
subst 19225 19226 4316 19231 19244
refl 19222
law 19246
subst 19224 19217 4316 19245 19247
+ 1 19219
= 19220 19249
refl 19218
law 19251
subst 19250 163 4300 10629 19252
subst 19221 19222 19212 19248 19253
* 142 25
+ 161 1428
= 19255 19256
* 282 8
+ 1744 1283
= 19258 19259
all 19260
spec 74 127 2298
spec 19261 5 19262
spec 19257 4326 19263
subst 19211 19218 19212 19254 19264
subst 19211 19212 19186 19216 19265
refl 19208
law 19267
subst 19210 19202 19186 19266 19268
+ 1 19205
= 19206 19270
= 19204 1
* 51 4326
+ 248 19273
+ 12214 17821
= 19275 1
+ 5 19273
+ 17 17821
= 19278 25
spec 56 4326 2298
refl 19277
law 19281
subst 19279 19273 4326 19280 19282
+ 1 17821
= 19275 19284
refl 19274
law 19286
subst 19285 248 5 17835 19287
subst 19276 19277 19191 19283 19288
spec 17842 4326 17848
subst 19272 19274 19191 19289 19290
refl 19203
law 19292
subst 19271 19201 19191 19291 19293
subst 19207 19208 19195 19269 19294
spec 17942 19191 17943
subst 19194 19203 19195 19295 19296
subst 19194 19195 19188 19200 19297
* 11456 6504
* 11501 19180
= 19300 17940
= 19180 1
* 11454 5
* 11456 17
= 19304 1
+ 248 69
+ 12214 436
= 19307 1
+ 5 69
+ 17 436
= 19310 25
refl 19309
law 19312
subst 19311 69 4326 4868 19313
= 19307 18718
refl 19306
law 19316
subst 19315 248 5 17835 19317
subst 19308 19309 19191 19314 19318
= 17922 17925
spec 16633 17 16634
spec 19320 5 19321
subst 19305 19306 19191 19319 19322
= 19180 1379
refl 6504
law 19325
subst 19324 183 11454 11491 19326
subst 19302 19303 19191 19323 19327
refl 19299
law 19329
subst 19301 6504 19191 19328 19330
* 1 19180
= 19181 19332
subst 19333 386 11456 17426 19184
subst 19190 19299 19192 19331 19334
subst 19190 19192 19188 19298 19335
subst 19189 19179 19188 19336 19184
+ 5 4300
* 11454 19338
+ 17 1993
* 11456 19340
= 19341 1
+ 4326 4316
+ 19338 19343
+ 1998 18788
+ 19340 19345
= 19346 1
+ 4300 19343
+ 5 19348
+ 1993 19345
+ 17 19350
= 19351 25
= 19350 1
+ 4326 19212
+ 1993 18788
+ 1998 19355
= 19356 18408
refl 19354
law 19358
subst 19357 19212 19186 19216 19359
+ 1993 18408
+ 1998 18376
= 19361 19362
+ 884 8
+ 884 1
+ 5 19365
= 19364 19366
all 19367
spec 34 4300 2298
spec 19368 4326 19369
spec 19363 4316 19370
subst 19353 19354 19187 19360 19371
refl 19349
law 19373
subst 19352 19348 19187 19372 19374
+ 19340 1
+ 17 18376
= 19376 19377
spec 16377 4300 16378
spec 19378 19343 19379
subst 19347 19349 19188 19375 19380
* 51 19338
* 17 19338
+ 19382 19383
* 51 19340
* 127 19340
+ 19385 19386
= 19387 1
+ 19338 19383
+ 19340 19386
= 19390 19376
= 19386 1
+ 69 18824
* 127 1993
+ 436 19394
= 19395 1
+ 4326 18824
+ 1998 19394
= 19398 18408
= 19394 1
* 4326 127
spec 7427 127 7428
* 436 142
= 19403 4362
refl 18834
law 19405
subst 19404 69 4326 4868 19406
= 1 19403
spec 7437 127 7438
subst 19408 18834 18824 19409 19406
subst 19400 18834 19401 19407 19410
subst 19400 19401 4316 19402 19411
refl 19397
law 19413
subst 19399 18824 4316 19412 19414
+ 1 19394
= 19395 19416
refl 19393
law 19418
subst 19417 69 4326 4868 19419
subst 19396 19397 19343 19415 19420
* 127 25
+ 436 341
= 19422 19423
spec 17278 5 17279
spec 19424 4300 19425
subst 19392 19393 19343 19421 19426
refl 19389
law 19428
subst 19391 19383 19343 19427 19429
+ 1 19386
= 19387 19431
= 19385 1
+ 248 18498
* 51 1993
+ 12214 19435
= 19436 1
+ 5 18498
+ 17 19435
= 19439 25
spec 56 4300 2298
refl 19438
law 19442
subst 19440 18498 4300 19441 19443
+ 1 19435
= 19436 19445
refl 19434
law 19447
subst 19446 248 5 17835 19448
subst 19437 19438 19338 19444 19449
spec 17842 4300 17848
subst 19433 19434 19338 19450 19451
refl 19384
law 19453
subst 19432 19382 19338 19452 19454
subst 19388 19389 19344 19430 19455
spec 19320 19338 19321
subst 19342 19384 19344 19456 19457
subst 19342 19344 19188 19381 19458
* 11454 6519
* 11456 19025
= 19461 17922
= 19025 1
* 11456 5
* 11501 17
= 19465 1
+ 248 163
+ 12214 161
= 19468 1
+ 5 163
+ 17 161
= 19471 25
refl 19470
law 19473
subst 19472 163 4300 10629 19474
+ 1 161
= 19468 19476
refl 19467
law 19478
subst 19477 248 5 17835 19479
subst 19469 19470 19338 19475 19480
spec 17942 5 17943
subst 19466 19467 19338 19481 19482
= 19025 1379
refl 6519
law 19485
subst 19484 386 11456 17426 19486
subst 19463 19464 19338 19483 19487
refl 19460
law 19489
subst 19462 6519 19338 19488 19490
* 1 19025
= 19176 19492
refl 19170
law 19494
subst 19493 183 11454 11491 19495
subst 19178 19460 19339 19491 19496
subst 19178 19339 19188 19459 19497
subst 19178 19188 19179 19337 19498
subst 19178 19179 13175 19185 19499
subst 19177 19170 13175 19500 19495
* 14712 1
= 19502 19051
= 1 19173
= 19173 1
* 599 386
* 19506 13175
* 606 648
* 19508 14712
* 1 14712
= 19509 19510
spec 7303 386 7304
refl 19507
law 19513
subst 19511 19506 13175 19512 19514
= 1 19509
* 19508 1
* 606 658
= 19517 19518
spec 7330 386 7331
spec 19519 13175 19520
subst 19516 19507 19171 19521 19514
subst 19505 19507 18992 19515 19522
refl 19171
law 19524
subst 19504 19171 18992 19523 19525
refl 18993
law 19527
subst 19503 18992 19171 19526 19528
subst 19175 13175 19170 19501 19529
* 19025 1
* 13736 19531
* 19176 2142
= 19532 19533
* 13782 59
* 655 2346
= 19535 19536
all 19537
* 12128 59
* 1031 70
= 19539 19540
all 19541
all 19542
spec 442 183 2298
spec 19543 599 19544
spec 19538 6519 19545
spec 19534 19034 19546
subst 19169 19172 18993 19530 19547
refl 19055
law 19549
subst 19168 19055 18993 19548 19550
refl 19049
law 19552
subst 19167 18993 19055 19551 19553
subst 19054 19057 19040 19165 19554
+ 19046 1
= 19047 19556
refl 19045
law 19558
subst 19557 18991 18994 2298 19559
subst 19048 19049 19040 19555 19560
+ 19027 1
* 14713 19562
+ 19046 19143
= 19563 19564
* 19015 8
+ 19016 19149
= 19566 19567
all 19568
spec 74 13176 2298
spec 19569 19035 19570
spec 19565 1 19571
subst 19043 19045 19040 19561 19572
mp 19041 19042 19573
intro 19574
mp 19033 19037 19575
intro 19576
mp 19024 2298 19577
intro 19578
gen 19579
mp 18997 19013 19580
intro 19581
dne 19582
mp 18990 2298 19583
intro 19584
gen 19585
mp 18892 18981 19586
intro 19587
dne 19588
mp 18889 2298 19589
intro 19590
gen 19591
mp 465 2298 19592
intro 19593
dne 19594
intro 19595
intro 19596
intro 19597
intro 19598
gen 19599
gen 19600
gen 19601
gen 19602
mp 488 18879 19603
intro 19604
* 1870 69
= 19606 1
* 127 83
* 127 69
* 142 19609
= 19610 1
* 127 4328
* 161 163
= 1 19613
spec 10635 70 10636
refl 438
law 19616
subst 19614 438 19612 19615 19617
= 19610 1428
= 19609 1
* 17 163
= 1 19621
= 19621 1
= 19621 70
refl 4328
law 19625
subst 19624 70 1379 4987 19626
subst 19623 18822 18690 18843 19627
subst 19622 4328 18690 19628 19626
* 17 64
= 19217 1
= 19226 59
refl 2239
law 19633
subst 19632 69 4326 4868 19634
* 1379 5
spec 5368 5 5369
* 70 5
= 19234 1379
refl 19638
law 19640
subst 19639 70 1379 4987 19641
= 1 19234
spec 4346 5 5380
subst 19643 19638 19630 19644 19641
subst 19631 19638 19636 19642 19645
subst 19631 19636 2239 19637 19646
subst 19631 2239 18690 19635 19647
= 19609 341
refl 83
law 19650
subst 19649 59 64 4339 19651
subst 19620 19630 18690 19648 19652
subst 19620 18690 4328 19629 19653
refl 19608
law 19655
subst 19619 83 4328 19654 19656
subst 19611 19612 438 19618 19657
spec 17758 59 17759
subst 19607 19608 438 19658 19659
gen 19660
gen 19661
gen 19662
gen 19663
mp 443 19605 19664
intro 19665
* 17 18342
s 19667
= 6507 19668
imp 19669 89
all 19670
imp 19671 89
s 59
* 6 19673
= 19674 429
spec 19670 19673 2298
s 64
* 208 19677
* 1 1
* 1 19679
s 19680
= 19678 19681
* 6 5
s 19683
* 13416 19684
= 19685 1
+ 19679 19680
+ 19679 19687
+ 19679 19688
+ 1 19689
+ 1 19690
+ 1 19691
+ 51 19692
+ 51 19693
* 208 208
* 208 19695
s 19696
* 6 6
* 6 19698
s 19699
= 1 19700
= 19700 1
+ 19693 51
+ 427 428
+ 427 19704
+ 427 19705
+ 5 19706
+ 5 19707
+ 5 19708
+ 51 19709
+ 19710 51
= 19711 1
+ 19692 51
+ 51 19713
+ 19709 51
+ 51 19715
= 19716 319
= 19715 1
+ 51 19691
+ 1 19719
spec 17878 19691 17880
+ 19691 51
+ 1 19722
+ 19708 51
+ 5 19724
= 19725 8
= 19724 1
+ 51 19690
+ 1 19728
spec 17878 19690 17880
+ 19690 51
+ 1 19731
+ 19707 51
+ 5 19733
= 19734 8
= 19733 1
+ 51 19689
+ 1 19737
spec 17878 19689 17880
+ 19689 51
+ 1 19740
+ 19706 51
+ 5 19742
= 19743 8
= 19742 1
+ 51 19688
+ 19679 19746
+ 427 319
+ 427 1
+ 51 19749
= 19748 19750
+ 18342 8
+ 18342 1
+ 5 19753
= 19752 19754
all 19755
spec 34 19679 2298
spec 19756 51 19757
spec 19751 19688 19758
+ 19688 51
+ 19679 19760
+ 19705 51
+ 427 19762
= 19763 19749
= 19762 1
+ 51 19687
+ 19679 19766
spec 19751 19687 19758
+ 19687 51
+ 19679 19769
+ 19704 51
+ 427 19771
= 19772 19749
= 19771 1
+ 51 19680
+ 19679 19775
spec 19751 19680 19758
+ 19680 51
+ 19679 19778
+ 428 51
+ 427 19780
= 19781 19749
+ 428 1
+ 1 428
= 19783 19784
spec 15 19680 2298
spec 19785 51 19786
refl 19779
law 19788
subst 19782 19778 19775 19787 19789
+ 19704 1
+ 427 19783
= 19791 19792
+ 18342 5
+ 19794 1
= 19795 19752
all 19796
spec 23 19679 2298
spec 19797 19680 19798
spec 19793 51 19799
subst 19774 19779 19776 19790 19800
subst 19774 19776 19766 19777 19801
refl 19770
law 19803
subst 19773 19769 19766 19802 19804
+ 19705 1
+ 427 19791
= 19806 19807
spec 19797 19687 19798
spec 19808 51 19809
subst 19765 19770 19767 19805 19810
subst 19765 19767 19746 19768 19811
refl 19761
law 19813
subst 19764 19760 19746 19812 19814
+ 19706 1
+ 427 19806
= 19816 19817
spec 19797 19688 19798
spec 19818 51 19819
subst 19745 19761 19747 19815 19820
subst 19745 19747 19737 19759 19821
refl 19741
law 19823
subst 19744 19740 19737 19822 19824
+ 19707 1
+ 5 19816
= 19826 19827
spec 22 19689 16419
spec 19828 51 19829
subst 19736 19741 19738 19825 19830
subst 19736 19738 19728 19739 19831
refl 19732
law 19833
subst 19735 19731 19728 19832 19834
+ 19708 1
+ 5 19826
= 19836 19837
spec 22 19690 16419
spec 19838 51 19839
subst 19727 19732 19729 19835 19840
subst 19727 19729 19719 19730 19841
refl 19723
law 19843
subst 19726 19722 19719 19842 19844
+ 19709 1
+ 5 19836
= 19846 19847
spec 22 19691 16419
spec 19848 51 19849
subst 19718 19723 19720 19845 19850
subst 19718 19720 19693 19721 19851
refl 19714
law 19853
subst 19717 19713 19693 19852 19854
+ 19710 1
+ 51 19846
= 19856 19857
spec 18391 19692 18392
spec 19858 51 19859
subst 19712 19714 19694 19855 19860
s 19693
= 1 19711
+ 19693 0
s 19864
+ 19710 0
s 19866
= 19867 208
add0 19693
law 19869
refl 19865
law 19871
subst 19868 19864 19693 19870 19872
addS 19693 0
law 19874
subst 19712 19865 19862 19873 19875
refl 19703
law 19877
subst 19863 19703 19862 19876 19878
= 19700 208
= 19699 1
+ 1 19679
+ 1 19882
+ 51 19883
* 319 19884
+ 5 427
+ 5 19886
+ 51 19887
* 16629 19888
= 19889 1
+ 1 19688
+ 19884 19891
+ 5 19705
+ 19888 19893
= 19894 1
+ 19883 19891
+ 51 19896
+ 19887 19893
+ 51 19898
= 19899 319
= 19898 1
+ 19882 19891
+ 1 19902
+ 19886 19893
+ 5 19904
= 19905 8
= 19904 1
+ 19679 19891
+ 1 19908
+ 427 19893
+ 5 19910
= 19911 8
+ 427 8
+ 5 19749
= 19913 19914
spec 19756 1 19757
spec 19915 19688 19916
refl 19909
law 19918
subst 19912 19908 19690 19917 19919
+ 19886 1
= 19921 19914
spec 22 19679 16419
spec 19922 19891 19923
subst 19907 19909 19691 19920 19924
refl 19903
law 19926
subst 19906 19902 19691 19925 19927
+ 19887 1
+ 5 19921
= 19929 19930
spec 22 19882 16419
spec 19931 19891 19932
subst 19901 19903 19692 19928 19933
refl 19897
law 19935
subst 19900 19896 19692 19934 19936
+ 19888 1
+ 51 19929
= 19938 19939
spec 18391 19883 18392
spec 19940 19891 19941
subst 19895 19897 19693 19937 19942
* 51 19884
* 1 19884
+ 19944 19945
* 51 19888
* 5 19888
+ 19947 19948
= 19949 1
+ 19884 19945
+ 19888 19948
= 19952 19938
= 19948 1
* 1 19883
+ 52 19955
* 5 19887
+ 16469 19957
= 19958 1
+ 1 19955
+ 5 19957
= 19961 8
= 19957 1
* 1 19882
+ 19679 19964
* 5 19886
+ 427 19966
= 19967 19749
* 5 8
+ 427 59
= 19969 19970
spec 73 1 16521
spec 19971 19679 19972
refl 19965
law 19974
subst 19968 19964 19687 19973 19975
spec 19971 19882 19972
subst 19963 19965 19688 19976 19977
refl 19960
law 19979
subst 19962 19955 19688 19978 19980
+ 1 19957
= 19958 19982
refl 19956
law 19984
subst 19983 52 1 16529 19985
subst 19959 19960 19891 19981 19986
spec 16536 19883 16537
subst 19954 19956 19891 19987 19988
refl 19951
law 19990
subst 19953 19945 19891 19989 19991
+ 1 19948
= 19949 19993
= 19947 1
* 51 19883
+ 18495 19996
* 51 19887
+ 18495 19998
= 19999 1
+ 51 19996
+ 51 19998
= 20002 319
= 19998 1
* 51 19882
+ 55 20005
* 51 19886
+ 248 20007
= 20008 1
+ 1 20005
+ 5 20007
= 20011 8
= 20007 1
* 51 19679
+ 55 20014
* 51 427
+ 248 20016
= 20017 1
+ 1 20014
+ 5 20016
= 20020 8
spec 56 19679 2298
refl 20019
law 20023
subst 20021 20014 19679 20022 20024
+ 1 20016
= 20017 20026
refl 20015
law 20028
subst 20027 55 1 17000 20029
subst 20018 20019 19882 20025 20030
spec 17846 1 17847
spec 17845 19679 20032
subst 20013 20015 19882 20031 20033
refl 20010
law 20035
subst 20012 20005 19882 20034 20036
+ 1 20007
= 20008 20038
refl 20006
law 20040
subst 20039 55 1 17000 20041
subst 20009 20010 19883 20037 20042
spec 17845 19882 20032
subst 20004 20006 19883 20043 20044
refl 20001
law 20046
subst 20003 19996 19883 20045 20047
+ 1 19998
= 19999 20049
refl 19997
law 20051
subst 20050 18495 51 18510 20052
subst 20000 20001 19884 20048 20053
spec 18517 19883 18518
subst 19995 19997 19884 20054 20055
refl 19946
law 20057
subst 19994 19944 19884 20056 20058
subst 19950 19951 19892 19992 20059
spec 16633 1 16634
spec 16632 19884 20061
subst 19890 19946 19892 20060 20062
subst 19890 19892 19693 19943 20063
* 319 19695
* 16629 19698
= 20066 16630
= 19698 1
* 319 319
* 16629 16629
= 20070 1
+ 319 19882
spec 18390 19882 18947
* 1 319
+ 18515 20074
* 51 16629
* 5 16629
+ 20076 20077
= 20078 1
+ 319 20074
+ 16629 20077
= 20081 18389
= 20077 1
+ 52 19679
+ 16469 427
+ 1 427
= 20085 20086
refl 20084
law 20088
subst 20087 52 1 16529 20089
spec 16536 1 16537
subst 20083 20084 19882 20090 20091
refl 20080
law 20093
subst 20082 20074 19882 20092 20094
+ 1 20077
= 20078 20096
= 20076 1
+ 18495 248
= 20099 1
+ 51 55
+ 51 248
= 20102 319
refl 20101
law 20104
subst 20103 55 1 17000 20105
+ 1 248
= 20099 20107
refl 18516
law 20109
subst 20108 18495 51 18510 20110
subst 20100 20101 319 20106 20111
spec 18517 1 18518
subst 20098 18516 319 20112 20113
refl 20075
law 20115
subst 20097 18515 319 20114 20116
subst 20079 20080 20072 20095 20117
spec 16632 319 20061
subst 20071 20075 20072 20118 20119
subst 20071 20072 19884 20073 20120
* 319 208
* 16629 6
= 20123 16630
refl 20122
law 20125
subst 20124 208 319 18970 20126
* 1 6
= 19698 20128
refl 19695
law 20130
subst 20129 208 319 18970 20131
subst 20068 20122 20069 20127 20132
subst 20068 20069 19884 20121 20133
refl 20065
law 20135
subst 20067 19695 19884 20134 20136
* 1 19698
= 19699 20138
refl 19696
law 20140
subst 20139 208 319 18970 20141
subst 19881 20065 19885 20137 20142
subst 19881 19885 19693 20064 20143
refl 19697
law 20145
subst 19880 19696 19693 20144 20146
subst 19702 19862 19703 19879 20147
subst 19702 19703 19694 19861 20148
subst 19701 19697 19694 20149 20146
+ 51 319
+ 51 19882
* 20151 20152
+ 51 16629
+ 51 19886
* 20154 20155
= 20156 1
+ 1 19891
+ 51 20158
+ 20152 20159
+ 5 19893
+ 51 20161
+ 20155 20162
= 20163 1
+ 19882 20159
+ 51 20165
+ 19886 20162
+ 51 20167
= 20168 319
= 20167 1
+ 19679 20159
+ 1 20171
+ 427 20162
+ 5 20173
= 20174 8
= 20173 1
+ 19679 20158
+ 51 20177
+ 427 20161
+ 51 20179
= 20180 319
= 20179 1
spec 19915 19891 19916
subst 20182 19909 19691 19920 20183
refl 20178
law 20185
subst 20181 20177 19691 20184 20186
spec 19751 20158 19758
subst 20176 20178 19719 20187 20188
refl 20172
law 20190
subst 20175 20171 19719 20189 20191
spec 19922 20159 19923
subst 20170 20172 19720 20192 20193
subst 20170 19720 19693 19721 20194
refl 20166
law 20196
subst 20169 20165 19693 20195 20197
+ 20155 1
+ 51 19921
= 20199 20200
spec 18391 19882 18392
spec 20201 20159 20202
subst 20164 20166 19694 20198 20203
* 51 20152
* 319 20152
+ 20205 20206
* 51 20155
* 16629 20155
+ 20208 20209
= 20210 1
+ 20152 20206
+ 20155 20209
= 20213 20199
= 20209 1
+ 1 19687
+ 20152 20216
+ 5 19704
+ 20155 20218
= 20219 1
+ 19882 20216
+ 51 20221
+ 19886 20218
+ 51 20223
= 20224 319
= 20223 1
+ 19679 20216
+ 1 20227
+ 427 20218
+ 5 20229
= 20230 8
spec 19915 19687 19916
refl 20228
law 20233
subst 20231 20227 19891 20232 20234
spec 19922 20216 19923
subst 20226 20228 20158 20235 20236
refl 20222
law 20238
subst 20225 20221 20158 20237 20239
spec 20201 20216 20202
subst 20220 20222 20159 20240 20241
* 1 20152
+ 20205 20243
* 5 20155
+ 20208 20245
= 20246 1
+ 20152 20243
+ 20155 20245
= 20249 20199
= 20245 1
+ 52 19964
+ 16469 19966
= 20253 1
+ 1 19964
+ 5 19966
= 20256 8
refl 20255
law 20258
subst 20257 19964 19687 19973 20259
+ 1 19966
= 20253 20261
refl 20252
law 20263
subst 20262 52 1 16529 20264
subst 20254 20255 20216 20260 20265
spec 16536 19882 16537
subst 20251 20252 20216 20266 20267
refl 20248
law 20269
subst 20250 20243 20216 20268 20270
+ 1 20245
= 20246 20272
= 20208 1
+ 18495 20005
+ 18495 20007
= 20276 1
+ 51 20005
+ 51 20007
= 20279 319
refl 20278
law 20281
subst 20280 20005 19882 20034 20282
= 20276 20038
refl 20275
law 20285
subst 20284 18495 51 18510 20286
subst 20277 20278 20152 20283 20287
spec 18517 19882 18518
subst 20274 20275 20152 20288 20289
refl 20244
law 20291
subst 20273 20205 20152 20290 20292
subst 20247 20248 20217 20271 20293
spec 16632 20152 20061
subst 20215 20244 20217 20294 20295
subst 20215 20217 20159 20242 20296
refl 20212
law 20298
subst 20214 20206 20159 20297 20299
+ 1 20209
= 20210 20301
refl 20207
law 20303
subst 20302 20205 20152 20290 20304
subst 20211 20212 20160 20300 20305
* 20154 1
+ 55 16630
= 20307 20308
spec 16633 319 16634
spec 20309 20152 20310
subst 20157 20207 20160 20306 20311
subst 20157 20160 19694 20204 20312
* 208 1
s 20314
* 20151 20315
* 20154 19684
= 20317 20307
= 19684 1
+ 19882 51
+ 19886 51
= 20321 1
+ 51 19679
+ 1 20323
spec 17878 19679 17880
+ 19679 51
+ 1 20326
+ 427 51
+ 5 20328
= 20329 8
= 19749 20086
spec 15 19679 2298
spec 20331 51 20332
refl 20327
law 20334
subst 20330 20326 20323 20333 20335
spec 19922 51 19923
subst 20322 20327 20324 20336 20337
subst 20322 20324 20152 20325 20338
s 19882
= 1 20321
+ 19882 0
s 20342
+ 19886 0
s 20344
= 20345 208
add0 19882
law 20347
refl 20343
law 20349
subst 20346 20342 19882 20348 20350
addS 19882 0
law 20352
subst 20322 20343 20340 20351 20353
refl 20320
law 20355
subst 20341 20320 20340 20354 20356
= 19684 208
= 19683 1
* 319 1
* 16629 5
= 20361 1
+ 55 19679
+ 248 427
= 20364 20086
refl 20363
law 20366
subst 20365 55 1 17000 20367
spec 16632 1 20061
subst 20362 20363 19882 20368 20369
= 19683 64
refl 20314
law 20372
subst 20371 208 319 18970 20373
subst 20359 20360 19882 20370 20374
refl 20315
law 20376
subst 20358 20314 19882 20375 20377
subst 20319 20340 20320 20357 20378
subst 20319 20320 20152 20339 20379
refl 20316
law 20381
subst 20318 20315 20152 20380 20382
* 1 19684
= 19685 20384
s 208
= 13416 1
+ 319 51
+ 16629 51
= 20389 1
+ 51 18951
+ 51 18925
= 20392 319
refl 20391
law 20394
subst 20393 18951 319 18953 20395
spec 18390 51 18947
subst 20390 20391 20151 20396 20397
s 319
= 1 20389
+ 319 0
s 20401
+ 16629 0
s 20403
= 20404 208
add0 319
law 20406
refl 20402
law 20408
subst 20405 20401 319 20407 20409
addS 319 0
law 20411
subst 20390 20402 20399 20410 20412
refl 20388
law 20414
subst 20400 20388 20399 20413 20415
= 13416 208
refl 20386
law 20418
subst 20417 208 319 18970 20419
subst 20387 20399 20388 20416 20420
subst 20387 20388 20151 20398 20421
* 20386 20315
refl 20423
law 20424
subst 20385 20386 20151 20422 20425
subst 19686 20316 20153 20383 20426
subst 19686 20153 19694 20313 20427
subst 19686 19694 19697 20150 20428
subst 19682 208 5 8668 20429
mp 19675 19676 20430
intro 20431
mp 19672 2298 20432
intro 20433
gen 20434
mp 211 8661 20435
intro 20436
dne 20437
intro 20438
gen 20439
mp 435 19666 20440
intro 20441
spec 213 1 2298
mp 207 20443 6781
intro 20444
gen 20445
mp 426 20442 20446
intro 20447
imp 413 89
all 20449
= 15101 17
imp 20451 89
all 20452
imp 20453 89
imp 20454 89
imp 703 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
* 208 5
spec 403 20461 2298
spec 20460 17 20462
imp 711 89
all 20464
imp 20465 89
spec 20464 1 2298
imp 15108 711
* 468 1
+ 20469 5
= 20470 599
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 12905 20475
imp 20476 89
imp 20477 12914
all 20478
= 406 606
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
imp 272 20484
imp 20485 89
= 606 274
imp 20487 89
all 20488
imp 20489 89
imp 20490 89
imp 272 20491
imp 20492 89
imp 20486 20493
all 20494
all 20495
spec 417 127 2298
spec 20496 17 20497
spec 20479 5 20498
spec 20468 1 20499
mp 413 20500 2298
mp 281 20467 20501
intro 20502
mp 20466 2298 20503
intro 20504
gen 20505
mp 20450 20463 20506
intro 20507
dne 20508
gen 20509
gen 20510
gen 20511
mp 424 20448 20512
intro 20513
mp 412 2298 15247
intro 20515
dne 20516
mp 272 2298 20517
mp 410 2298 2298
intro 20519
intro 20520
mp 412 2298 20521
intro 20522
dne 20523
spec 551 1 2298
= 1 15260
subst 20526 406 142 2298 15268
subst 6483 406 274 15269 20527
mp 275 20525 20528
intro 20529
mp 553 2298 20530
intro 20531
gen 20532
mp 409 20524 20533
intro 20534
dne 20535
mp 278 20518 20536
intro 20537
intro 20538
gen 20539
gen 20540
gen 20541
gen 20542
mp 418 20514 20543
intro 20544
= 392 183
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
imp 390 20550
imp 20551 89
imp 20552 89
all 20553
imp 20554 89
imp 402 20555
all 20556
= 8673 0
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
imp 8672 20562
imp 20563 89
imp 20564 89
all 20565
imp 20566 89
ind 402
+ 58 0
= 20569 0
imp 20570 89
all 20571
imp 20572 89
imp 20573 89
imp 323 20574
imp 20575 89
spec 20565 0 2298
mp 323 2298 18894
* 208 0
+ 20579 0
= 20580 0
spec 20571 0 2298
* 6 0
+ 20583 0
= 20584 1
mul0 208
law 20586
add0 20579
law 20588
subst 20585 20579 0 20587 20589
mp 20581 20582 20590
intro 20591
mp 20573 20578 20592
intro 20593
mp 20576 20577 20594
intro 20595
mp 20567 20568 20596
+ 658 5
= 20598 386
imp 20599 89
all 20600
imp 20601 89
imp 20602 89
imp 5542 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
mp 396 2298 2298
intro 20609
intro 20610
mp 398 2298 20611
intro 20612
dne 20613
+ 15300 5
= 20615 648
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
imp 8699 20620
imp 20621 89
imp 20622 89
all 20623
imp 20624 89
= 6 386
imp 20626 89
= 13119 648
imp 20628 89
all 20629
imp 20630 89
+ 658 183
= 20632 386
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
imp 20631 20637
imp 20638 89
spec 20623 6 2298
imp 18924 89
= 13124 5
imp 20642 89
all 20643
imp 20644 89
imp 20641 20645
imp 5558 20646
spec 225 6 2298
spec 20647 386 20648
mp 14447 20649 2298
mp 20627 20650 2298
mp 20631 2298 20651
+ 391 6
= 20653 183
spec 20634 1 2298
+ 655 183
= 20656 1
s 392
s 15290
= 20659 208
refl 20658
law 20661
subst 20660 392 17 2298 20662
addS 391 5
law 20664
subst 20657 20658 183 20663 20665
mp 20654 20655 20666
intro 20667
mp 20636 20652 20668
intro 20669
mp 20639 20640 20670
intro 20671
mp 20625 2298 20672
intro 20673
+ 658 0
= 20675 386
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
imp 6422 20680
imp 20681 89
spec 20623 0 2298
spec 323 127 2298
mp 6422 2298 20684
* 386 208
+ 20686 0
= 20687 183
spec 20677 208 2298
+ 15714 0
= 20690 1
+ 391 386
= 15559 1
+ 64 1
+ 64 183
= 20694 20695
= 1 648
= 1 183
refl 6
law 20699
subst 20698 6 386 2298 20700
refl 386
law 20702
subst 20697 386 6 20701 20703
+ 58 6
refl 20705
law 20706
subst 20696 6 386 20704 20707
subst 20693 20653 183 20666 20708
mulS 386 1
law 20710
add0 20686
law 20712
subst 20691 20686 20692 20711 20713
subst 20691 20692 183 20709 20714
mp 20688 20689 20715
intro 20716
mp 20679 20685 20717
intro 20718
mp 20682 20683 20719
intro 20720
mp 20625 2298 20721
intro 20722
mp 20627 20674 20723
intro 20724
dne 20725
mp 20625 2298 20726
intro 20727
gen 20728
mp 395 20614 20729
intro 20730
dne 20731
intro 20732
mp 398 2298 15450
intro 20734
dne 20735
mp 390 20733 20736
mp 20608 2298 20737
intro 20738
gen 20739
mp 401 2298 20740
intro 20741
dne 20742
intro 20743
gen 20744
mp 20557 20597 20745
gen 20746
mp 404 20545 20747
intro 20748
= 8 386
imp 20750 89
all 20751
imp 20752 89
imp 20753 371
imp 332 20754
all 20755
imp 20756 375
imp 20757 89
imp 20758 89
imp 332 20759
imp 20760 89
imp 20761 89
all 20762
imp 20763 89
imp 383 20764
all 20765
imp 1632 371
imp 332 20767
all 20768
imp 20769 215
imp 20770 89
imp 20771 89
imp 332 20772
imp 20773 89
imp 20774 89
all 20775
imp 20776 89
ind 383
= 59 183
imp 20779 89
all 20780
imp 20781 89
imp 1632 20782
imp 332 20783
all 20784
imp 117 89
imp 20785 20786
imp 20787 89
imp 20788 89
imp 323 20789
imp 20790 89
spec 20775 208 2298
= 319 0
imp 20793 89
all 20794
imp 20795 89
spec 196 0 2298
spec 6431 1 6432
spec 6430 0 20798
mp 332 20799 2298
mp 1632 20800 2298
mp 20796 20797 20801
intro 20802
dne 20803
intro 20804
intro 20805
gen 20806
mp 20785 2298 20807
mp 117 20808 15083
intro 20809
mp 20788 20578 20810
intro 20811
mp 20791 20792 20812
intro 20813
mp 20777 20778 20814
= 8 648
imp 20816 89
all 20817
imp 20818 89
imp 20819 371
imp 332 20820
all 20821
imp 722 89
imp 20822 20823
imp 20824 89
imp 20825 89
imp 332 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
* 5 183
= 319 20832
imp 20833 89
all 20834
imp 20835 89
* 17 386
= 59 20837
imp 20838 89
all 20839
imp 20840 89
imp 20753 20841
imp 332 20842
all 20843
= 128 20832
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
imp 20844 20849
imp 20850 89
imp 20851 89
imp 20836 20852
imp 20853 89
spec 20829 20128 2298
spec 339 1 2298
spec 338 6 20856
mp 332 20857 2298
spec 323 5 2298
mp 6801 20858 20859
mp 20836 2298 20860
imp 20698 89
spec 4885 183 4887
imp 451 503
imp 332 20864
spec 20865 1 2298
mp 332 20866 2298
spec 354 17 5543
spec 224 183 15811
mp 20753 20869 2298
mp 20862 20870 2298
mp 390 20868 20871
mp 367 20867 20872
mp 371 20863 20873
mp 20841 2298 20874
intro 20875
= 64 20832
spec 20839 5 2298
= 1379 20837
subst 5504 1 183 2298 6778
* 1 386
= 391 20881
spec 66 183 2298
spec 20882 5 20883
subst 20879 183 1 20880 20884
mp 20877 20878 20885
intro 20886
mp 20841 2298 20887
intro 20888
mp 20862 20876 20889
intro 20890
dne 20891
intro 20892
intro 20893
gen 20894
mp 20844 2298 20895
= 8 20832
imp 20897 89
all 20898
imp 20899 89
spec 14245 1 14246
spec 15955 20128 20901
mp 136 20902 2298
spec 362 1 2298
spec 361 6 20904
mp 6801 20905 20859
mp 20900 20903 20906
mp 20848 20896 20907
intro 20908
mp 20851 20861 20909
intro 20910
mp 20854 20855 20911
intro 20912
intro 20913
mp 136 2298 2298
intro 20915
intro 20916
mp 376 2298 20917
intro 20918
dne 20919
mp 136 20914 20920
intro 20921
mp 374 2298 2298
intro 20923
intro 20924
mp 376 2298 20925
intro 20926
dne 20927
mp 374 20922 20928
intro 20929
mp 377 2298 2298
intro 20931
intro 20932
mp 379 2298 20933
intro 20934
dne 20935
mp 377 20930 20936
intro 20937
mp 379 2298 14413
intro 20939
dne 20940
mp 332 20938 20941
intro 20942
mp 380 20943 2298
mp 20831 2298 20944
intro 20945
gen 20946
mp 382 2298 20947
intro 20948
dne 20949
intro 20950
gen 20951
mp 20766 20815 20952
gen 20953
mp 385 20749 20954
intro 20955
+ 4900 1
= 20957 69
imp 20958 89
all 20959
imp 20960 89
= 25 4900
imp 20962 89
all 20963
imp 20964 89
= 128 17266
imp 20966 89
all 20967
imp 20968 89
+ 17266 1
= 20970 5
imp 20971 89
all 20972
imp 20973 89
imp 20974 136
imp 20969 20975
spec 15956 16469 15957
spec 20976 59 20977
= 5 16469
spec 15814 16469 15815
= 1 4900
refl 16469
law 20982
subst 20981 16469 5 11191 20983
mp 20979 20980 20984
mp 20965 20978 20985
= 20970 163
imp 20987 89
all 20988
imp 20989 89
imp 332 20990
imp 5426 20991
= 162 1776
imp 20993 89
all 20994
imp 20995 89
imp 123 20996
imp 16000 20997
all 20998
= 6009 163
imp 21000 89
all 21001
imp 21002 89
imp 123 21003
imp 6474 21004
all 21005
all 21006
spec 172 5 2298
spec 21007 5 21008
spec 20999 51 21009
spec 20992 1 21010
mp 5422 21011 5448
mp 332 21012 2298
mp 20961 20986 21013
intro 21014
gen 21015
gen 21016
mp 363 20956 21017
intro 21018
+ 11474 1
= 21020 18925
imp 21021 89
all 21022
imp 21023 89
= 8183 18
imp 21025 89
all 21026
imp 21027 89
imp 21028 1329
all 21029
spec 181 5 2298
spec 21030 1 21031
spec 179 51 21032
= 184 18925
imp 21034 89
all 21035
imp 21036 89
= 21020 183
imp 21038 89
all 21039
imp 21040 89
+ 11476 1
= 21042 386
imp 21043 89
all 21044
imp 21045 89
= 21042 5
imp 21047 89
all 21048
imp 21049 89
imp 5558 21050
imp 21046 21051
+ 11513 1
= 21053 17
imp 21054 89
all 21055
imp 21056 89
= 21053 5
imp 21058 89
all 21059
imp 21060 89
imp 123 21061
imp 21057 21062
all 21063
spec 140 18925 2298
spec 21064 6 21065
spec 21052 18951 21066
= 18925 6
imp 18928 21050
spec 125 18925 2298
spec 21069 6 21070
subst 20698 6 16629 18940 20700
subst 18928 16629 6 21072 18926
mp 21068 21071 21073
mp 21041 21067 21074
= 7 18925
imp 21076 89
all 21077
imp 21078 89
imp 201 5558
imp 6491 21080
spec 12326 208 12327
spec 21081 18951 21082
mp 188 21083 2298
= 208 18951
imp 18950 201
spec 125 208 2298
spec 21086 18951 21087
subst 18954 18951 319 18953 18968
subst 18950 319 18951 21089 18970
mp 21085 21088 21090
mp 21079 21084 21091
mp 21037 21075 21092
mp 21024 21033 21093
intro 21094
gen 21095
gen 21096
mp 356 21019 21097
intro 21098
= 1428 436
imp 21100 89
all 21101
imp 21102 89
* 127 64
= 21104 69
spec 21101 64 2298
* 142 4326
= 21107 1
* 341 5
* 1776 17
= 21110 1379
refl 21109
law 21112
subst 21111 341 17 2298 21113
= 1 21110
spec 4386 5 4392
subst 21115 21109 21104 21116 21113
subst 21108 21109 69 21114 21117
mp 21105 21106 21118
intro 21119
mp 21103 2298 21120
intro 21121
gen 21122
mp 344 2298 21123
intro 21124
dne 21125
intro 21126
gen 21127
gen 21128
gen 21129
mp 353 21099 21130
intro 21131
+ 18495 1
= 21133 69
imp 21134 89
all 21135
imp 21136 89
= 319 18495
imp 21138 89
all 21139
imp 21140 89
= 21133 5
imp 21142 89
all 21143
imp 21144 89
imp 21145 332
imp 21141 21146
spec 6431 18495 6432
spec 21147 59 21148
= 51 18495
= 51 1
imp 21151 332
spec 125 51 2298
spec 21152 18495 21153
= 1 18495
refl 18495
law 21156
subst 21155 18495 51 18510 21157
mp 21150 21154 21158
mp 21141 21149 21159
= 21133 163
imp 21161 89
all 21162
imp 21163 89
imp 332 21164
imp 580 21165
= 16011 1776
imp 21167 89
all 21168
imp 21169 89
imp 123 21170
imp 447 21171
all 21172
spec 16026 5 16027
spec 21173 51 21174
spec 21166 1 21175
mp 328 21176 2298
mp 332 21177 2298
mp 21137 21160 21178
intro 21179
intro 21180
gen 21181
gen 21182
mp 340 21132 21183
intro 21184
gen 6807
mp 324 21185 21186
intro 21187
= 51 255
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
imp 253 21193
imp 21194 89
= 51 274
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
imp 272 21200
imp 21201 89
s 4370
+ 21203 1
= 21204 288
imp 21205 89
all 21206
imp 21207 89
+ 293 4370
= 51 21209
imp 21210 89
all 21211
imp 21212 89
imp 21213 89
imp 21208 21214
imp 21215 89
imp 21202 21216
imp 266 21217
all 21218
all 21219
imp 21195 89
imp 21220 21221
imp 21222 89
imp 21223 89
imp 21195 21224
imp 21225 89
imp 21226 89
all 21227
imp 21228 89
spec 315 51 2298
s 18495
= 247 21231
imp 21232 89
all 21233
imp 21234 89
* 1 21231
+ 21236 51
= 51 21237
imp 21238 89
all 21239
imp 21240 89
imp 21241 89
imp 21235 21242
imp 21243 89
* 183 51
s 21245
= 7 21246
imp 21247 89
all 21248
imp 21249 89
* 1 21246
+ 21251 5
= 51 21252
imp 21253 89
all 21254
imp 21255 89
imp 21256 89
imp 21250 21257
imp 21258 89
s 4300
+ 21260 1
* 286 51
s 21262
= 21261 21263
imp 21264 89
all 21265
imp 21266 89
* 1 21263
+ 21268 4300
= 51 21269
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
imp 21267 21274
imp 21275 89
imp 21259 21276
imp 266 21277
all 21278
all 21279
imp 21244 89
imp 21280 21281
imp 21282 89
imp 21283 89
imp 21244 21284
imp 21285 89
spec 21227 51 2298
+ 246 0
= 21288 21231
spec 21233 0 2298
= 21288 1
+ 51 51
= 1 21231
= 21231 1
= 1 21292
= 21292 1
+ 51 0
s 21297
= 21298 208
add0 51
law 21300
refl 21298
law 21302
subst 21299 21297 51 21301 21303
addS 51 0
law 21305
subst 21296 21298 246 21304 21306
refl 21292
law 21308
subst 21295 21292 246 21307 21309
= 21231 208
refl 21231
law 21312
subst 21311 18495 51 18510 21313
subst 21294 246 21292 21310 21314
subst 21293 21231 21292 21315 21313
+ 21292 0
add0 21292
law 21318
= 21288 18956
refl 21288
law 21321
subst 21320 246 21292 21310 21322
subst 21291 21317 21292 21319 21323
subst 21291 21292 21231 21316 21324
mp 21289 21290 21325
intro 21326
mp 21235 2298 21327
* 0 21231
+ 21329 51
= 51 21330
spec 21239 0 2298
= 1 21330
= 21330 1
+ 0 51
spec 3 51 2298
= 21330 18951
= 21329 1
* 0 21292
spec 49 21292 2298
= 21329 48
refl 21329
law 21342
subst 21341 21231 21292 21315 21343
subst 21338 21339 0 21340 21344
refl 21330
law 21346
subst 21337 21329 0 21345 21347
subst 21334 21335 51 21336 21348
subst 21333 21330 51 21349 21347
mp 21331 21332 21350
intro 21351
mp 21241 21328 21352
intro 21353
mp 21244 2298 21354
mp 21280 2298 14503
mp 21244 21356 21354
intro 21357
mp 21283 21355 21358
intro 21359
mp 21286 21287 21360
intro 21361
mp 21229 21230 21362
intro 21363
gen 21364
mp 318 21188 21365
intro 21366
imp 132 89
= 236 235
= 235 10600
imp 21370 5607
imp 18899 21371
= 10600 236
imp 21373 1610
imp 1329 21374
all 21375
spec 241 5 2298
spec 21376 17 21377
spec 21372 1 21378
imp 20823 451
spec 221 17 2298
spec 21380 5 21381
mp 21368 21382 2298
mp 462 21379 21383
* 127 6
= 1 21385
refl 235
law 21387
subst 21386 235 236 2298 21388
mp 21369 21384 21389
subst 1622 5 17 21390 5316
mp 37 2298 21391
intro 21392
= 10600 235
imp 21394 12007
imp 147 21395
* 142 208
= 21397 236
imp 21398 6230
imp 8202 21399
all 21400
spec 241 17 2298
spec 21401 5 21402
spec 21396 1 21403
mp 132 21404 2298
mp 237 21405 2298
mp 37 2298 21406
intro 21407
mp 21368 21393 21408
intro 21409
dne 21410
intro 21411
gen 21412
gen 21413
gen 21414
mp 245 21367 21415
intro 21416
= 20128 0
= 142 143
= 1 16643
refl 5953
law 21421
subst 21420 5953 127 5955 21422
subst 21419 0 1 6779 21423
subst 8294 128 17 2298 21424
intro 21425
= 20694 0
= 17103 0
imp 21428 206
spec 233 64 2298
spec 21429 1 21430
+ 4326 5
= 21432 1
= 1 20832
mulS 1 5
law 21435
refl 20128
law 21437
subst 21434 20128 20694 21436 21438
subst 21433 20128 0 2298 21439
mp 21427 21431 21440
mp 206 21426 21441
intro 21442
+ 21385 20128
+ 21385 0
= 21444 21445
+ 1 20832
= 21447 18956
= 20832 0
imp 21448 21449
+ 1 20837
= 21451 13
= 20837 5
imp 21452 21453
all 21454
spec 46 20128 2298
spec 21455 0 21456
spec 21450 21385 21457
* 142 183
+ 21459 20832
= 21460 1
* 128 6
* 8048 183
= 21463 1
* 17 6
* 127 183
= 21466 1
+ 21459 0
= 1 21468
add0 21385
law 21470
refl 21445
law 21472
subst 21469 21445 21385 21471 21473
= 1 21459
refl 21385
law 21476
subst 21475 21385 21465 2298 21477
subst 21467 21385 21445 21474 21478
* 1 183
= 21463 21480
refl 21462
law 21482
subst 21481 128 17 2298 21483
subst 21464 21465 21445 21479 21484
+ 4300 127
+ 64 21486
+ 1 21487
= 1 21463
* 7702 16629
+ 5 142
* 21491 11454
= 21492 1
+ 1 64
+ 21494 21486
+ 19191 1
+ 5 17103
= 21496 21497
spec 22 64 16419
spec 21498 21486 21499
* 1 16629
* 127 16629
+ 21501 21502
* 5 11454
* 142 11454
+ 21504 21505
= 21506 1
+ 21494 21502
+ 19191 21505
= 21509 21496
= 21505 1
+ 127 4300
spec 7291 4300 7292
+ 17266 163
+ 4932 161
= 21515 1
+ 127 163
+ 142 161
= 21518 143
refl 21517
law 21520
subst 21519 163 4300 10629 21521
= 21515 19476
spec 53 127 2298
refl 21514
law 21525
subst 21523 17266 127 21524 21526
subst 21516 21517 21512 21522 21527
* 142 319
+ 4932 1428
= 21529 21530
spec 19261 51 19262
spec 21531 5 21532
subst 21511 21514 21512 21528 21533
subst 21511 21512 21486 21513 21534
refl 21508
law 21536
subst 21510 21502 21486 21535 21537
+ 1 21505
= 21506 21539
= 21504 1
+ 52 64
+ 16469 4326
+ 1 4326
= 21543 21544
refl 21542
law 21546
subst 21545 52 1 16529 21547
spec 16536 5 16537
subst 21541 21542 21494 21548 21549
refl 21503
law 21551
subst 21540 21501 21494 21550 21552
subst 21507 21508 21495 21538 21553
* 21491 1
+ 59 1428
= 21555 21556
spec 79 127 16547
spec 21557 16629 21558
subst 21493 21503 21495 21554 21559
subst 21493 21495 21488 21500 21560
* 7702 6
* 21491 183
= 21563 21555
refl 21562
law 21565
subst 21564 6 16629 18940 21566
spec 7291 1 7292
subst 21481 128 7702 21568 21483
subst 21464 21562 21490 21567 21569
subst 21464 21490 21488 21561 21570
subst 21489 21462 21488 21571 21483
+ 21486 21494
+ 1993 142
+ 21574 19191
= 21575 1
+ 64 127
+ 1 21577
+ 4300 21578
+ 4326 142
+ 5 21580
+ 1993 21581
= 21582 1
+ 4300 21577
+ 1 21584
+ 1993 21580
+ 5 21586
= 21587 8
+ 1993 17103
+ 4326 18376
= 21589 21590
spec 19368 64 19369
spec 21591 127 21592
refl 21585
law 21594
subst 21588 21584 21487 21593 21595
spec 19368 1 19369
spec 18378 21577 21597
subst 21583 21585 21488 21596 21598
+ 127 21494
+ 4300 21600
+ 142 19191
+ 1993 21602
= 21603 18376
= 21602 1
+ 127 64
+ 1 21606
+ 142 4326
+ 5 21608
= 21609 8
spec 7291 64 7292
refl 21607
law 21612
subst 21610 21606 21577 21611 21613
spec 11508 64 16876
subst 21605 21607 21578 21614 21615
refl 21601
law 21617
subst 21604 21600 21578 21616 21618
+ 21574 1
+ 1993 143
= 21620 21621
+ 884 5
+ 21623 1
= 21624 19364
all 21625
spec 23 4300 2298
spec 21626 127 21627
spec 21622 21494 21628
subst 21576 21601 21579 21619 21629
subst 21576 21579 21488 21599 21630
+ 21486 20128
+ 21574 20832
= 21633 21620
= 20832 1
= 20832 59
subst 21636 6 16629 18940 21438
subst 21635 21501 21494 21550 21637
refl 21632
law 21639
subst 21634 20128 21494 21638 21640
= 21460 21447
= 21459 1
= 21459 1428
subst 21644 6 16629 18940 21477
subst 21643 21502 21486 21535 21645
refl 21444
law 21647
subst 21642 21385 21486 21646 21648
subst 21461 21632 21573 21641 21649
subst 21461 21573 21488 21631 21650
subst 21461 21488 21462 21572 21651
subst 21461 21462 21445 21485 21652
mp 21446 21458 21653
mp 21418 21443 21654
mp 12007 2298 21655
intro 21656
gen 21657
mp 131 2298 21658
intro 21659
dne 21660
intro 21661
intro 21662
gen 21663
gen 21664
gen 21665
mp 242 21417 21666
intro 21667
+ 5 208
= 21669 0
= 208 0
imp 21670 21671
imp 232 21672
all 21673
= 18956 0
imp 21675 1468
ind 232
mp 21676 21677 6773
= 9 0
nz 8
law 21680
s 18
= 21682 1
+ 17 6
= 1 21684
addS 5 1
law 21686
refl 21669
law 21688
subst 21685 21669 9 21687 21689
subst 21683 21669 0 2298 21690
mp 21679 21681 21691
intro 21692
dne 21693
intro 21694
intro 21695
gen 21696
mp 21674 21678 21697
gen 21698
mp 234 21668 21699
intro 21700
spec 12326 1 12327
spec 5560 5 21702
spec 13397 1 13398
mp 123 21704 2298
mp 202 21705 2298
mp 201 21703 21706
mp 219 21707 2298
mp 14484 14485 21708
intro 21709
dne 21710
intro 21711
intro 21712
gen 21713
gen 21714
mp 230 21701 21715
intro 21716
mp 207 20443 2298
= 649 127
imp 21719 89
all 21720
imp 21721 89
spec 21720 1 2298
+ 648 5
= 21724 1
= 1 148
refl 150
law 21727
subst 21726 150 17 2298 21728
subst 1659 17 150 21729 6815
= 21724 143
+ 51 7702
+ 127 208
+ 142 6
= 1 21734
= 21734 1
+ 142 16629
= 21737 1
+ 51 8048
= 21739 319
refl 11504
law 21741
subst 21740 128 7702 21568 21742
+ 142 319
+ 51 143
= 21744 21745
spec 16868 51 16869
spec 21746 1 21747
subst 21738 11504 21732 21743 21748
= 21734 143
refl 21733
law 21751
subst 21750 208 319 18970 21752
subst 21736 11503 21732 21749 21753
subst 21735 21733 21732 21754 21752
+ 11456 1
+ 11501 5
= 21757 1
+ 11501 1
= 21759 21745
spec 18391 127 18392
spec 21760 1 21761
subst 21758 11504 21732 21743 21762
= 21724 13
refl 752
law 21765
subst 21764 386 11456 17426 21766
subst 21725 21756 21732 21763 21767
subst 21725 21732 21733 21755 21768
subst 21731 208 5 8668 21769
subst 21725 150 17 21730 21770
mp 5551 21723 21771
intro 21772
mp 21722 2298 21773
intro 21774
gen 21775
mp 211 21718 21776
intro 21777
dne 21778
mp 5554 2298 21779
intro 21780
= 127 128
subst 21782 0 1 6779 11229
subst 6208 25 5 2298 21783
mp 37 2298 21784
intro 21785
dne 21786
mp 5554 2298 21787
intro 21788
mp 207 21781 21789
intro 21790
dne 21791
mp 5554 2298 21792
intro 21793
gen 21794
mp 122 2298 21795
intro 21796
dne 21797
intro 21798
intro 21799
gen 21800
gen 21801
mp 226 21717 21802
intro 21803
imp 201 89
= 8 183
imp 21806 89
all 21807
imp 21808 89
imp 21805 21809
all 21810
imp 221 21811
all 21812
imp 112 89
imp 21814 1632
all 21815
ind 221
mp 112 2298 6711
intro 21818
dne 21819
intro 21820
gen 21821
mp 21816 21817 21822
spec 190 1 2298
spec 189 17 21824
spec 21380 1 2298
imp 722 6454
spec 190 17 2298
spec 21827 1 21828
mp 136 21829 2298
subst 6426 208 5 8668 21830
mp 5554 2298 21831
intro 21832
mp 375 21826 21833
mp 367 21825 21834
subst 20819 208 5 8668 21835
mp 5457 2298 21836
intro 21837
gen 21838
mp 211 21718 21839
intro 21840
dne 21841
mp 21809 2298 21842
intro 21843
spec 112 6 2298
subst 20753 0 1 6779 21845
mp 21809 2298 21846
intro 21847
mp 207 21844 21848
intro 21849
dne 21850
intro 21851
gen 21852
intro 21853
gen 21854
mp 21813 21823 21855
mp 222 21804 21856
intro 21857
imp 21671 89
= 6 208
imp 21860 89
all 21861
imp 21862 89
imp 21859 21863
imp 213 21864
all 21865
= 0 208
imp 21867 89
all 21868
imp 21869 89
imp 1481 21870
ind 213
dne 9570
intro 21873
mp 21871 21872 21874
= 208 208
spec 21861 1 2298
refl 208
law 21878
mp 21876 21877 21879
intro 21880
intro 21881
intro 21882
gen 21883
mp 21866 21875 21884
mp 214 21858 21885
intro 21886
mp 201 21703 2298
spec 125 1 2298
spec 124 5 21889
subst 1622 5 1 2298 5316
mp 5504 21890 21891
mp 219 21888 21892
mp 14484 14485 21893
intro 21894
intro 21895
gen 21896
gen 21897
mp 205 21887 21898
intro 21899
nz 1
law 21901
= 21669 7207
+ 1 6
= 21904 18956
= 6 0
imp 21905 21906
+ 1 183
= 21908 13
= 183 5
imp 21909 21910
all 21911
spec 46 208 2298
spec 21912 0 21913
spec 21907 5 21914
= 21684 1
= 1 11223
refl 7207
law 21918
subst 21917 7207 5 7209 21919
subst 18909 5 7207 21920 2298
+ 17 16629
= 21922 1
+ 17 319
= 21924 18918
spec 16712 51 16713
spec 21925 1 21926
subst 21923 17877 18906 18916 21927
= 21684 25
subst 21929 208 319 18970 21689
subst 21916 17876 18906 21928 21930
subst 21916 18906 7 18945 21931
subst 21916 7 7207 21921 21932
mp 21903 21915 21933
mp 21671 21902 21934
mp 89 2298 21935
intro 21936
gen 21937
mp 194 2298 21938
intro 21939
dne 21940
intro 21941
gen 21942
mp 197 21900 21943
intro 21944
spec 6489 1 2298
+ 386 5
= 21947 208
= 1 150
refl 25
law 21950
subst 21949 25 5 2298 21951
subst 1622 5 25 21952 5316
= 21947 1
+ 51 42
s 25
s 150
= 1 21957
= 21957 1
+ 42 51
+ 7667 51
= 21961 1
+ 1 11454
spec 17878 17 17880
+ 1 11474
+ 5 11476
= 21966 8
refl 21965
law 21968
subst 21967 11474 11454 11475 21969
+ 7667 1
= 21971 16710
spec 22 17 16419
spec 21972 51 21973
subst 21962 21965 21963 21970 21974
subst 21962 21963 21955 21964 21975
s 42
= 1 21961
+ 42 0
s 21979
+ 7667 0
s 21981
= 21982 208
add0 42
law 21984
refl 21980
law 21986
subst 21983 21979 42 21985 21987
addS 42 0
law 21989
subst 21962 21980 21977 21988 21990
refl 21960
law 21992
subst 21978 21960 21977 21991 21993
= 21957 208
refl 21956
law 21996
subst 21995 25 42 7705 21997
subst 21959 21977 21960 21994 21998
subst 21959 21960 21955 21976 21999
subst 21958 21956 21955 22000 21997
+ 11456 5
= 22002 1
+ 51 150
= 22004 319
refl 18918
law 22006
subst 22005 25 42 7705 22007
= 21756 11504
spec 18391 17 18392
spec 22009 1 22010
subst 22003 18918 21955 22008 22011
= 21947 13
refl 184
law 22014
subst 22013 183 11454 11491 22015
subst 21954 18917 21955 22012 22016
subst 21954 21955 21956 22001 22017
subst 21948 25 5 21953 22018
mp 185 21946 22019
intro 22020
mp 6491 2298 22021
intro 22022
gen 22023
mp 122 2298 22024
intro 22025
dne 22026
intro 22027
gen 22028
gen 22029
mp 191 21945 22030
intro 22031
spec 145 1 2298
+ 128 5
= 22034 18
= 8183 128
= 8048 127
imp 22036 22037
= 13952 8
= 13951 5
imp 22039 22040
all 22041
spec 40 128 2298
spec 22042 17 22043
spec 22038 5 22044
+ 8048 17
= 22046 1
+ 1 7667
+ 148 5
= 1 22049
= 22049 1
+ 7967 5
= 22052 1
+ 5 7702
spec 32 127 16728
+ 17 8048
= 22056 25
refl 16710
law 22058
subst 22057 128 7702 21568 22059
+ 7967 1
+ 17 143
= 22061 22062
spec 16377 127 16378
spec 22063 1 22064
subst 22053 16710 22054 22060 22065
subst 22053 22054 22048 22055 22066
= 22049 13
refl 174
law 22069
subst 22068 150 7667 7992 22070
subst 22051 21971 22048 22067 22071
subst 22050 174 22048 22072 22070
+ 7702 5
+ 21491 17
= 22075 1
+ 1 150
+ 5 148
= 22078 8
refl 22077
law 22080
subst 22079 150 7667 7992 22081
+ 21491 1
= 22083 11507
spec 22 127 16419
spec 22084 5 22085
subst 22076 22077 22048 22082 22086
= 22046 42
refl 22034
law 22089
subst 22088 128 7702 21568 22090
subst 22047 22074 22048 22087 22091
subst 22047 22048 174 22073 22092
subst 22047 174 18 2298 22093
mp 22035 22045 22094
mp 129 22033 22095
intro 22096
mp 147 2298 22097
intro 22098
gen 22099
mp 177 2298 22100
intro 22101
dne 22102
intro 22103
gen 22104
gen 22105
gen 22106
mp 182 22032 22107
intro 22108
+ 1138 1
= 22110 161
imp 22111 89
all 22112
imp 22113 89
+ 11319 1
= 22115 1138
imp 22116 89
all 22117
imp 22118 89
+ 4300 1428
+ 1138 22120
= 22121 161
spec 22117 22120 2298
+ 1993 64
+ 11319 22124
= 22125 1058
= 1 3320
refl 562
law 22128
subst 22127 562 142 2298 22129
subst 6021 142 562 22130 6616
* 3320 5
+ 1993 22132
+ 11319 22133
* 3320 1
= 22134 22135
= 1 8048
refl 128
law 22138
subst 22137 128 17 2298 22139
subst 1659 17 128 22140 6815
= 22134 1
+ 4300 884
+ 6673 22143
+ 64 22144
* 562 128
* 3320 8048
= 1 22147
= 22147 1
+ 5 282
* 22150 7702
+ 17 599
* 22152 21491
= 22153 1
+ 64 4300
+ 6673 884
+ 22155 22156
+ 4326 1993
+ 937 5063
+ 22158 22159
= 22160 1
+ 4300 22156
+ 64 22162
+ 1993 22159
+ 4326 22164
= 22165 17103
+ 1993 16347
+ 937 18376
= 22167 22168
spec 19368 6673 19369
spec 22169 884 22170
refl 22163
law 22172
subst 22166 22162 22144 22171 22173
+ 22158 1
= 22175 21590
spec 17213 4300 17214
spec 22176 22156 22177
subst 22161 22163 22145 22174 22178
* 5 7702
* 282 7702
+ 22180 22181
* 17 21491
* 599 21491
+ 22183 22184
= 22185 1
+ 22155 22181
+ 22158 22184
= 22188 22175
= 22184 1
+ 1283 1138
+ 5212 11319
= 22192 1
+ 6673 1138
+ 937 11319
= 22195 16347
spec 16937 127 16938
refl 22194
law 22198
subst 22196 1138 884 22197 22199
+ 1 11319
= 22192 22201
refl 22191
law 22203
subst 22202 1283 6673 16939 22204
subst 22193 22194 22156 22200 22205
* 599 8
+ 5212 1554
= 22207 22208
spec 8475 1 8476
spec 22209 127 22210
subst 22190 22191 22156 22206 22211
refl 22187
law 22213
subst 22189 22181 22156 22212 22214
+ 1 22184
= 22185 22216
= 22183 1
+ 59 4300
+ 69 1993
= 22220 19213
refl 22219
law 22222
subst 22221 59 64 4339 22223
spec 16485 1 16486
spec 72 127 22225
subst 22218 22219 22155 22224 22226
refl 22182
law 22228
subst 22217 22180 22155 22227 22229
subst 22186 22187 22157 22215 22230
* 22152 1
+ 70 1554
= 22232 22233
* 150 1
+ 341 59
= 22235 22236
all 22237
spec 80 5 2298
spec 22238 282 22239
spec 22234 7702 22240
subst 22154 22182 22157 22231 22241
subst 22154 22157 22145 22179 22242
* 22150 128
* 22152 8048
= 22245 22232
refl 22244
law 22247
subst 22246 128 7702 21568 22248
* 1 8048
= 22147 22250
spec 7774 5 7775
refl 22146
law 22253
subst 22251 562 22150 22252 22254
subst 22149 22244 22151 22249 22255
subst 22149 22151 22145 22243 22256
subst 22148 22146 22145 22257 22254
+ 6673 4300
+ 64 22259
+ 884 22260
+ 937 1993
+ 4326 22262
+ 5063 22263
= 22264 1
+ 884 22259
+ 64 22266
+ 5063 22262
+ 4326 22268
= 22269 17103
= 22268 1
+ 884 4300
+ 6673 22272
+ 5063 1993
+ 937 22274
= 22275 16347
+ 5063 1
+ 1 5063
= 22277 22278
spec 15 884 2298
spec 22279 4300 22280
refl 22273
law 22282
subst 22276 22272 22143 22281 22283
+ 5063 16347
+ 937 22277
= 22285 22286
+ 5161 8
+ 5161 1
+ 5 22289
= 22288 22290
all 22291
spec 34 884 2298
spec 22292 6673 22293
spec 22287 4300 22294
subst 22271 22273 22144 22284 22295
refl 22267
law 22297
subst 22270 22266 22144 22296 22298
+ 5063 17103
+ 4326 22277
= 22300 22301
spec 22292 64 22293
spec 22302 22259 22303
subst 22265 22267 22145 22299 22304
* 562 1
+ 4300 22306
+ 884 22307
+ 5063 22133
= 22309 22277
= 22133 1
+ 64 6673
+ 4300 22312
+ 4326 937
+ 1993 22314
= 22315 1
+ 4300 6673
+ 64 22317
+ 1993 937
+ 4326 22319
= 22320 17103
spec 19214 6673 19215
refl 22318
law 22323
subst 22321 22317 22259 22322 22324
spec 21591 6673 21592
subst 22316 22318 22260 22325 22326
= 22133 18376
= 22132 1
* 22150 1
* 22152 5
= 22331 1
+ 59 1283
+ 69 5212
= 22334 1
+ 64 1283
+ 4326 5212
= 22337 17103
refl 22336
law 22339
subst 22338 1283 6673 16939 22340
= 22334 8444
refl 22333
law 22343
subst 22342 59 64 4339 22344
subst 22335 22336 22312 22341 22345
spec 22234 1 22240
subst 22332 22333 22312 22346 22347
= 22132 64
refl 22306
law 22350
subst 22349 562 22150 22252 22351
subst 22329 22330 22312 22348 22352
refl 22307
law 22354
subst 22328 22306 22312 22353 22355
subst 22311 22313 22260 22327 22356
refl 22308
law 22358
subst 22310 22307 22260 22357 22359
+ 1 22133
= 22134 22361
+ 1138 22307
refl 22363
law 22364
subst 22362 1138 884 22197 22365
subst 22142 22308 22261 22360 22366
subst 22142 22261 22145 22305 22367
subst 22142 22145 22146 22258 22368
subst 22136 128 17 22141 22369
subst 22126 562 142 22131 22370
mp 22122 22123 22371
intro 22372
mp 22119 2298 22373
intro 22374
gen 22375
mp 131 2298 22376
intro 22377
dne 22378
mp 22114 2298 22379
intro 22380
gen 22381
mp 146 2298 22382
intro 22383
dne 22384
intro 22385
intro 22386
gen 22387
gen 22388
gen 22389
gen 22390
mp 173 22109 22391
intro 22392
+ 11447 1
= 22394 148
imp 22395 89
all 22396
imp 22397 89
+ 1141 1
= 22399 11447
imp 22400 89
all 22401
imp 22402 89
+ 11447 8
= 22404 148
spec 22401 8 2298
+ 1141 18
= 22407 7702
+ 3320 1
= 22407 22409
= 22407 1
+ 5 11498
+ 1 22412
+ 562 128
+ 3320 8048
= 1 22415
= 22415 1
+ 22150 7702
+ 22152 21491
= 22419 1
+ 1 11498
+ 5 22421
spec 32 11498 16728
+ 282 7702
+ 5 22424
+ 599 21491
+ 17 22426
= 22427 25
= 22426 1
+ 1 11447
+ 5 1141
= 22431 8
spec 7774 127 7775
refl 22430
law 22434
subst 22432 11447 11498 22433 22435
+ 606 8
+ 5 2097
= 22437 22438
all 22439
spec 34 282 2298
spec 22440 1 22441
spec 7658 127 22442
subst 22429 22430 22421 22436 22443
refl 22425
law 22445
subst 22428 22424 22421 22444 22446
+ 22152 1
+ 17 1503
= 22448 22449
spec 16377 282 16378
spec 22450 7702 22451
subst 22420 22425 22422 22447 22452
subst 22420 22422 22413 22423 22453
+ 22150 128
+ 22152 8048
= 22456 22448
refl 22455
law 22458
subst 22457 128 7702 21568 22459
+ 1 8048
= 22415 22461
refl 22414
law 22463
subst 22462 562 22150 22252 22464
subst 22417 22455 22418 22460 22465
subst 22417 22418 22413 22454 22466
subst 22416 22414 22413 22467 22464
+ 11498 13
+ 142 599
+ 22470 8120
= 22471 1
+ 1 22150
+ 127 22473
+ 5 22152
+ 142 22475
= 22476 1
+ 127 22150
+ 1 22478
+ 142 22152
+ 5 22480
= 22481 8
+ 142 25
= 22483 22062
spec 16868 5 16869
spec 22484 282 22485
refl 22479
law 22487
subst 22482 22478 22412 22486 22488
spec 11508 22150 16876
subst 22477 22479 22413 22489 22490
+ 282 13
+ 127 22492
+ 599 8120
+ 142 22494
= 22495 143
= 22494 1
+ 1 562
+ 5 3320
= 22499 8
refl 22498
law 22501
subst 22500 562 22150 22252 22502
spec 7658 5 22442
subst 22497 22498 22473 22503 22504
refl 22493
law 22506
subst 22496 22492 22473 22505 22507
+ 22470 1
+ 142 1503
= 22509 22510
= 8194 16865
all 22512
spec 23 127 2298
spec 22513 282 22514
spec 22511 13 22515
subst 22472 22493 22474 22508 22516
subst 22472 22474 22413 22491 22517
+ 11498 8
+ 22470 18
= 22520 22509
refl 22519
law 22522
subst 22521 8 13 8146 22523
+ 1 18
= 22407 22525
refl 22404
law 22527
subst 22526 11447 11498 22433 22528
subst 22411 22519 22469 22524 22529
subst 22411 22469 22413 22518 22530
subst 22411 22413 22414 22468 22531
subst 22410 128 17 22141 22532
subst 22408 562 142 22131 22533
mp 22405 22406 22534
intro 22535
mp 22403 2298 22536
intro 22537
gen 22538
mp 131 2298 22539
intro 22540
dne 22541
mp 22398 2298 22542
intro 22543
gen 22544
mp 146 2298 22545
intro 22546
dne 22547
intro 22548
intro 22549
gen 22550
gen 22551
gen 22552
gen 22553
mp 160 22393 22554
intro 22555
= 11506 17
spec 6472 8 2298
+ 282 18
= 22559 1
= 22559 13
= 1 13951
subst 22562 8048 127 2298 14069
refl 127
law 22564
subst 4795 127 8048 22563 22565
+ 1 21491
+ 13951 5
= 1 22568
= 22568 1
+ 14249 5
= 22571 1
+ 5 6602
spec 32 142 16728
+ 17 562
= 22575 25
spec 7414 1 7415
refl 11507
law 22578
subst 22576 143 6602 22577 22579
+ 14249 1
+ 17 1344
= 22581 22582
spec 16377 142 16378
spec 22583 1 22584
subst 22572 11507 22573 22580 22585
subst 22572 22573 22567 22574 22586
= 22568 13
spec 7414 5 7415
refl 8183
law 22590
subst 22588 8048 21491 22589 22591
subst 22570 22083 22567 22587 22592
subst 22569 8183 22567 22593 22591
+ 142 13
+ 282 8120
= 22596 1
+ 5 13951
= 22598 8
refl 22461
law 22600
subst 22599 8048 21491 22589 22601
spec 7659 1 7660
spec 16867 5 22603
subst 22597 22461 22567 22602 22604
= 22559 1344
refl 11506
law 22607
subst 22606 8 13 8146 22608
subst 22560 22595 22567 22605 22609
subst 22560 22567 8183 22594 22610
subst 22561 8048 127 22566 22611
subst 22560 128 17 22141 22612
mp 22557 22558 22613
intro 22614
mp 6474 2298 22615
intro 22616
gen 22617
mp 131 2298 22618
intro 22619
dne 22620
mp 1329 2298 22621
intro 22622
gen 22623
mp 131 2298 22624
intro 22625
dne 22626
intro 22627
intro 22628
gen 22629
gen 22630
gen 22631
mp 141 22556 22632
intro 22633
= 7207 1
spec 121 0 2298
= 11223 1
subst 22637 5 1 2298 7209
mp 22635 22636 22638
intro 22639
intro 22640
gen 22641
gen 22642
mp 126 22634 22643
intro 22644
= 18951 208
spec 115 51 2298
= 1 6
subst 22648 208 319 18970 21879
subst 18955 319 208 22649 18953
mp 22646 22647 22650
intro 22651
gen 22652
mp 118 22645 22653
intro 22654
spec 110 1 2298
mp 3 22656 6157
intro 22657
gen 22658
mp 113 22655 22659
intro 22660
= 18956 1
spec 105 0 2298
mp 22662 22663 18960
intro 22664
gen 22665
mp 108 22661 22666
intro 22667
* 1 0
= 22669 0
spec 100 0 2298
mul0 1
law 22672
mp 22670 22671 22673
intro 22674
gen 22675
mp 103 22668 22676
intro 22677
spec 95 1 2298
mp 56 22679 17000
intro 22680
gen 22681
mp 98 22678 22682
intro 22683
spec 90 51 2298
mp 53 22685 16529
intro 22686
gen 22687
mp 93 22684 22688
intro 22689
* 69 208
* 17 236
= 22691 22692
imp 84 22693
all 22694
* 59 0
* 5 22669
= 22696 22697
ind 84
* 69 0
= 22700 1
= 5942 70
= 1 6759
refl 22669
law 22704
subst 22703 22669 0 22673 22705
refl 6759
law 22707
subst 22702 0 22669 22706 22708
= 1 5942
mul0 5
law 22711
subst 22710 6759 0 22712 22708
subst 3991 6759 22697 22709 22713
mul0 59
law 22715
subst 22701 0 22697 22714 22716
mp 22698 22699 22717
* 436 6
= 22719 1
+ 82 69
* 436 5
+ 22722 436
= 22723 1
+ 83 69
+ 19609 436
= 22726 1
+ 59 5
* 17 22728
+ 69 17
* 127 22730
= 22731 341
= 1 21465
mulS 5 1
law 22734
refl 236
law 22736
subst 22733 236 22728 22735 22737
refl 22729
law 22739
subst 22732 22728 236 22738 22740
= 1 22731
* 127 1645
+ 19609 341
= 22743 22744
spec 17278 59 17279
spec 22745 5 22746
subst 22742 22729 22725 22747 22740
subst 22727 22729 22692 22741 22748
= 22723 18718
refl 22721
law 22751
subst 22750 82 83 2298 22752
subst 22724 22725 22692 22749 22753
mulS 69 1
law 22755
subst 22720 22721 22692 22754 22756
intro 22757
gen 22758
mp 22695 22718 22759
gen 22760
gen 22761
mp 87 22690 22762
intro 22763
* 2196 5
= 22765 1
* 1 18
* 5 2196
= 22768 1
+ 1379 64
+ 4300 4326
= 22771 1
+ 70 64
+ 163 4326
= 22774 5902
spec 66 1 2298
spec 65 5 22776
refl 22773
law 22778
subst 22775 64 59 22777 22779
= 22771 21544
spec 65 17 22776
refl 22770
law 22783
subst 22781 1379 70 22782 22784
subst 22772 22773 77 22780 22785
* 5 128
+ 4300 59
= 22787 22788
spec 73 17 16521
spec 22789 5 22790
subst 22769 22770 77 22786 22791
* 2196 1
* 1 2196
= 22793 22794
spec 66 18 2298
spec 22795 1 22796
subst 22766 22767 77 22792 22797
gen 22798
gen 22799
gen 22800
mp 81 22764 22801
intro 22802
* 17 21669
+ 69 235
= 22804 22805
imp 72 22806
all 22807
* 5 18956
+ 59 6759
= 22809 22810
ind 72
* 17 7207
= 22813 1
= 69 1
+ 59 0
+ 69 0
= 22817 1645
refl 22816
law 22819
subst 22818 0 6759 22713 22820
= 1 22817
add0 59
law 22823
subst 22822 22816 59 22824 22820
subst 22815 22816 22810 22821 22825
= 22813 70
refl 22809
law 22828
subst 22827 18956 1 18960 22829
subst 22814 59 22810 22826 22830
mp 22811 22812 22831
* 127 21684
= 22833 1
* 17 9
* 127 21682
= 22836 1
+ 68 17
* 127 18
+ 22839 127
= 22840 1
+ 71 17
+ 436 163
+ 22843 127
= 22844 1
+ 70 17
+ 69 22846
+ 163 127
+ 436 22848
= 22849 1839
mulS 17 1
law 22851
subst 21386 235 22846 22852 21388
refl 22847
law 22854
subst 22850 22846 235 22853 22855
+ 22843 1
+ 436 5902
= 22857 22858
+ 6211 1
+ 1870 8
= 22860 22861
all 22862
spec 23 69 2298
spec 22863 70 22864
spec 22859 17 22865
subst 22845 22847 22805 22856 22866
= 22840 7702
refl 22838
law 22869
subst 22868 68 71 2298 22870
subst 22841 22842 22805 22867 22871
mulS 17 8
law 22873
subst 22837 22838 22805 22872 22874
= 22833 341
refl 22804
law 22877
subst 22876 21669 9 21687 22878
subst 22834 22835 22805 22875 22879
intro 22880
gen 22881
mp 22808 22832 22882
gen 22883
gen 22884
mp 75 22803 22885
intro 22886
= 236 20461
imp 65 22888
all 22889
= 22669 48
ind 65
= 6759 1
= 1 6160
spec 49 1 2298
refl 48
law 22896
subst 22894 48 0 22895 22897
subst 22893 0 48 22898 22673
mp 22891 22892 22899
= 21465 1
= 22730 1
+ 64 5
* 6 17
= 1 22904
spec 62 1 2298
spec 61 5 22906
refl 20461
law 22908
subst 22905 20461 22903 22907 22909
= 22730 42
refl 22728
law 22912
subst 22911 59 64 2298 22913
subst 22902 22903 20461 22910 22914
subst 22901 22728 20461 22915 22735
intro 22916
gen 22917
mp 22890 22900 22918
gen 22919
mp 67 22887 22920
intro 22921
* 6 208
+ 236 208
= 22923 22924
imp 61 22925
all 22926
+ 22669 0
= 20579 22928
ind 61
= 20583 1
+ 6759 0
= 1 22932
add0 22669
law 22934
refl 22928
law 22936
subst 22933 22928 22669 22935 22937
subst 3991 22669 22928 22938 22706
subst 22931 0 22928 22939 20587
mp 22929 22930 22940
* 183 6
= 22942 1
+ 6504 183
= 22944 1
+ 60 6
+ 69 5
+ 22947 183
= 22948 1
+ 60 5
s 22950
+ 22947 17
s 22952
= 22953 1
+ 22728 1
s 22955
+ 22730 5
s 22957
= 22958 1
+ 22728 208
+ 22730 6
= 22961 21904
refl 22960
law 22963
subst 22962 22728 236 22738 22964
= 1 22961
addS 22728 1
law 22967
subst 22966 22960 22956 22968 22964
subst 22959 22960 22924 22965 22969
= 22953 208
+ 22947 1
+ 1645 5
= 22972 22973
+ 532 1
+ 1839 5
= 22975 22976
all 22977
spec 29 59 2298
spec 22978 1 22979
spec 22974 5 22980
refl 22951
law 22982
subst 22971 22950 22955 22981 22983
subst 22954 22956 22924 22970 22984
addS 60 5
law 22986
subst 22949 22951 22924 22985 22987
= 22944 21908
subst 22989 58 60 2298 20707
subst 22945 22946 22924 22988 22990
mulS 6 1
law 22992
subst 22943 20705 22924 22991 22993
intro 22994
gen 22995
mp 22927 22941 22996
gen 22997
mp 63 22922 22998
intro 22999
* 51 208
= 23001 208
imp 56 23002
all 23003
* 51 0
= 23005 0
ind 56
mul0 51
law 23008
mp 23006 23007 23009
* 51 6
= 23011 1
+ 55 51
+ 248 51
= 23014 1
+ 55 0
s 23016
+ 248 0
s 23018
= 23019 1
s 55
= 249 208
refl 23021
law 23023
subst 23022 55 1 2298 23024
= 23019 208
add0 55
law 23027
refl 23017
law 23029
subst 23026 23016 55 23028 23030
subst 23020 23021 208 23025 23031
addS 55 0
law 23033
subst 23015 23017 208 23032 23034
mulS 51 1
law 23036
subst 23012 23013 208 23035 23037
intro 23038
gen 23039
mp 23004 23010 23040
mp 57 23000 23041
intro 23042
= 16469 1
+ 22669 1
+ 6759 5
= 23046 1
= 23046 13
refl 23045
law 23049
subst 23048 22669 0 22673 23050
subst 23047 2 1 6157 23051
mulS 1 0
law 23053
subst 23044 23045 1 23052 23054
gen 23055
mp 54 23043 23056
intro 23057
* 0 208
= 23059 0
imp 49 23060
all 23061
* 0 0
= 23063 0
ind 49
mul0 0
law 23066
mp 23064 23065 23067
* 0 6
= 23069 1
+ 48 0
+ 6160 0
= 23072 1
add0 48
law 23074
subst 23073 48 0 2298 23075
mulS 0 1
law 23077
subst 23070 23071 0 23076 23078
intro 23079
gen 23080
mp 23062 23068 23081
mp 50 23058 23082
intro 23083
= 128 25
imp 23085 12007
= 143 8
imp 23087 6230
all 23088
spec 40 17 2298
spec 23089 5 23090
spec 23086 1 23091
= 150 1
= 7667 1
spec 14 5 18952
subst 23094 13 8 23095 2298
subst 23093 42 8 23096 7705
mp 36 23092 23097
intro 23098
gen 23099
gen 23100
gen 23101
mp 47 23084 23102
intro 23103
+ 17 208
= 23105 21669
imp 23106 37
imp 38 23107
all 23108
= 7207 18956
imp 23110 119
ind 38
subst 22637 18956 1 18960 2298
subst 1885 7207 1 23113 21920
intro 23114
mp 23111 23112 23115
= 21956 9
inj 25 8
law 23118
+ 127 6
= 23120 1
subst 23121 21669 9 21687 2298
= 1 23120
addS 17 1
law 23124
refl 23105
law 23126
subst 23123 23105 21956 23125 23127
subst 21959 23105 9 23122 23128
mp 23117 23119 23129
mp 36 2298 23130
intro 23131
intro 23132
gen 23133
mp 23109 23116 23134
gen 23135
gen 23136
mp 41 23104 23137
intro 23138
+ 127 18
= 23140 1
+ 2196 5
= 23142 1
+ 8120 1
+ 8247 1
= 23145 17130
spec 16377 17 16378
spec 23146 1 23147
= 23142 13
spec 7703 5 7704
refl 19
law 23151
subst 23149 18 8120 23150 23152
subst 23143 23144 31 23148 23153
= 1 23142
+ 2196 1
= 23156 17129
spec 11526 5 11527
spec 23157 1 23158
subst 23155 19 20 23159 23152
subst 23141 19 31 23154 23160
gen 23161
gen 23162
gen 23163
mp 35 23139 23164
intro 23165
+ 17 13
+ 150 17
= 1 23168
spec 11526 1 11527
spec 16376 5 23170
refl 26
law 23172
subst 23169 26 23167 23171 23173
= 23140 128
refl 20
law 23176
subst 23175 8 13 8146 23177
subst 23141 23167 26 23174 23178
subst 23143 20 26 23179 23159
gen 23180
gen 23181
gen 23182
mp 30 23166 23183
intro 23184
+ 18 208
+ 17 21669
= 23186 23187
imp 21 23188
all 23189
+ 8 0
+ 5 18956
= 23191 23192
ind 21
+ 18 0
= 23195 1
= 18 25
= 1 7207
refl 18956
law 23199
subst 23198 18956 1 18960 23200
refl 8
law 23202
subst 23197 1 18956 23201 23203
add0 8
law 23205
subst 23196 8 23192 23204 23206
mp 23193 23194 23207
+ 2196 6
= 23209 1
s 19
s 23142
= 23212 1
s 20
s 23140
= 23215 1
+ 17 9
+ 127 21682
= 23218 128
refl 23217
law 23220
subst 23219 9 21669 21690 23221
= 1 23218
addS 17 8
law 23224
subst 23223 23217 23214 23225 23221
subst 23216 23217 23187 23222 23226
= 23212 208
refl 23211
law 23229
subst 23228 19 20 2298 23230
subst 23213 23214 23187 23227 23231
addS 18 1
law 23233
subst 23210 23211 23187 23232 23234
intro 23235
gen 23236
mp 23190 23208 23237
gen 23238
gen 23239
mp 24 23185 23240
intro 23241
= 21669 18901
imp 14 23243
all 23244
= 18956 2
ind 14
= 1 8184
refl 2
law 23249
subst 23248 2 1 6157 23250
subst 22635 1 2 23251 18960
mp 23246 23247 23252
s 13
= 1 18904
spec 11 1 2298
spec 10 5 23256
subst 23255 18901 23254 23257 18972
= 21682 208
refl 9
law 23260
subst 23259 8 13 2298 23261
subst 21683 23254 18901 23258 23262
subst 21916 9 18901 23263 21687
intro 23264
gen 23265
mp 23245 23253 23266
gen 23267
mp 16 23242 23268
intro 23269
+ 6 208
s 21669
= 23271 23272
imp 10 23273
all 23274
+ 208 0
= 23276 18957
ind 10
+ 6 0
= 23279 1
subst 21860 1 18956 23201 21879
add0 208
law 23282
subst 23280 208 18957 23281 23283
mp 23277 23278 23284
+ 183 6
= 23286 1
s 7
s 18907
= 23289 1
s 9
s 21682
= 23292 208
refl 23291
law 23294
subst 23293 9 21669 21690 23295
= 23289 208
refl 23288
law 23298
subst 23297 7 9 2298 23299
subst 23290 23291 23272 23296 23300
addS 6 1
law 23302
subst 23287 23288 23272 23301 23303
intro 23304
gen 23305
mp 23275 23285 23306
gen 23307
mp 12 23270 23308
intro 23309
+ 0 208
= 23311 208
imp 3 23312
all 23313
+ 0 0
= 23315 0
ind 3
add0 0
law 23318
mp 23316 23317 23319
+ 0 6
= 23321 1
s 2
s 8184
= 23324 208
refl 23323
law 23326
subst 23325 2 1 2298 23327
addS 0 1
law 23329
subst 23322 23323 208 23328 23330
intro 23331
gen 23332
mp 23314 23320 23333
mp 4 23310 23334"
open KummerValKernel.ReplayBlock
theorem goalOk : allowed KummerValKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take KummerValKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take KummerValKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take KummerValKernel.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take KummerValKernel.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take KummerValKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take KummerValKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take KummerValKernel.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take KummerValKernel.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take KummerValKernel.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take KummerValKernel.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take KummerValKernel.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take KummerValKernel.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take KummerValKernel.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take KummerValKernel.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take KummerValKernel.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done KummerValKernel.Theory.pa target part14.rest := by decide +kernel
theorem verified : KummerValKernel.accept KummerValKernel.Theory.pa target certificate := 
  finish KummerValKernel.Theory.pa target certificate goalOk
    (link KummerValKernel.Theory.pa target (start certificate) 24 result0
    (link KummerValKernel.Theory.pa target part0.rest 11 result1
    (link KummerValKernel.Theory.pa target part1.rest 9 result2
    (link KummerValKernel.Theory.pa target part2.rest 5 result3
    (link KummerValKernel.Theory.pa target part3.rest 2 result4
    (link KummerValKernel.Theory.pa target part4.rest 2 result5
    (link KummerValKernel.Theory.pa target part5.rest 1 result6
    (link KummerValKernel.Theory.pa target part6.rest 5 result7
    (link KummerValKernel.Theory.pa target part7.rest 6 result8
    (link KummerValKernel.Theory.pa target part8.rest 7 result9
    (link KummerValKernel.Theory.pa target part9.rest 9 result10
    (link KummerValKernel.Theory.pa target part10.rest 11 result11
    (link KummerValKernel.Theory.pa target part11.rest 6 result12
    (link KummerValKernel.Theory.pa target part12.rest 9 result13
    (link KummerValKernel.Theory.pa target part13.rest 7 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 * n2) = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n1 * n2)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n1 * n2) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n2 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n4 + n5)))))))))))))) :=
  KummerValKernel.export_negative verified KummerValKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n1 = 0) → False) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 * n2) = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n1 * n2)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n1 * n2) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (n3 = (n4 + n5)))))))))))))) :=
  KummerValKernel.export_correct verified KummerValKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end KummerValReplay

-- KummerVal's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace KummerValReplay
open KummerValKernel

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

end KummerValReplay
