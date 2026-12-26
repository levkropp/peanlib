-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact KummerAuxFullReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace KummerAuxFullKernel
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

end KummerAuxFullKernel



namespace KummerAuxFullKernel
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

end KummerAuxFullKernel



namespace KummerAuxFullKernel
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

end KummerAuxFullKernel



namespace KummerAuxFullKernel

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

end KummerAuxFullKernel



namespace KummerAuxFullKernel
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

end KummerAuxFullKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace KummerAuxFullKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``KummerAuxFullKernel.Term.var
  | "z" => some ``KummerAuxFullKernel.Term.zero
  | "s" => some ``KummerAuxFullKernel.Term.succ
  | "+" => some ``KummerAuxFullKernel.Term.add
  | "*" => some ``KummerAuxFullKernel.Term.mul
  | "bot" => some ``KummerAuxFullKernel.Form.bot
  | "=" => some ``KummerAuxFullKernel.Form.eq
  | "in" => some ``KummerAuxFullKernel.Form.mem
  | "imp" => some ``KummerAuxFullKernel.Form.imp
  | "all" => some ``KummerAuxFullKernel.Form.allN
  | "allS" => some ``KummerAuxFullKernel.Form.allS
  | "refl" => some ``KummerAuxFullKernel.Law.refl
  | "inj" => some ``KummerAuxFullKernel.Law.injective
  | "nz" => some ``KummerAuxFullKernel.Law.nonzero
  | "add0" => some ``KummerAuxFullKernel.Law.addZero
  | "addS" => some ``KummerAuxFullKernel.Law.addSucc
  | "mul0" => some ``KummerAuxFullKernel.Law.mulZero
  | "mulS" => some ``KummerAuxFullKernel.Law.mulSucc
  | "?" => some ``KummerAuxFullKernel.Proof.hole
  | "hyp" => some ``KummerAuxFullKernel.Proof.hyp
  | "law" => some ``KummerAuxFullKernel.Proof.law
  | "intro" => some ``KummerAuxFullKernel.Proof.intro
  | "mp" => some ``KummerAuxFullKernel.Proof.app
  | "dne" => some ``KummerAuxFullKernel.Proof.dne
  | "gen" => some ``KummerAuxFullKernel.Proof.genN
  | "genS" => some ``KummerAuxFullKernel.Proof.genS
  | "spec" => some ``KummerAuxFullKernel.Proof.specN
  | "specS" => some ``KummerAuxFullKernel.Proof.specS
  | "subst" => some ``KummerAuxFullKernel.Proof.subst
  | "ind" => some ``KummerAuxFullKernel.Proof.ind
  | "comp" => some ``KummerAuxFullKernel.Proof.comp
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

end KummerAuxFullKernel.Export



namespace KummerAuxFullMeta.Direct
open KummerAuxFullKernel Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : KummerAuxFullKernel.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : KummerAuxFullKernel.Term → M Expr
  | .var n => do aM ``KummerAuxFullKernel.Term.var #[← natM n]
  | .zero => cM ``KummerAuxFullKernel.Term.zero
  | .succ x => do aM ``KummerAuxFullKernel.Term.succ #[← termM x]
  | .add x y => do aM ``KummerAuxFullKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``KummerAuxFullKernel.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end KummerAuxFullMeta.Direct

open KummerAuxFullKernel Lean
namespace KummerAuxFullMeta.Checked
open KummerAuxFullMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (KummerAuxFullKernel.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : KummerAuxFullKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : KummerAuxFullKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end KummerAuxFullMeta.Checked

namespace KummerAuxFullMeta.Checked
open KummerAuxFullKernel Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end KummerAuxFullMeta.Checked



namespace KummerAuxFullReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : KummerAuxFullKernel.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n7
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n8
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n5
* 1 22
s 23
= 3 24
imp 25 8
all 26
imp 27 8
v n6
* 2 24
+ 30 0
= 29 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 28 36
imp 37 8
v n3
* 1 39
s 40
= 3 41
imp 42 8
all 43
imp 44 8
v n4
* 2 41
+ 47 0
= 46 48
imp 49 8
all 50
imp 51 8
imp 52 8
imp 45 53
imp 54 8
v n1
* 1 56
s 57
= 3 58
imp 59 8
all 60
imp 61 8
v n2
* 2 58
+ 64 0
= 63 65
imp 66 8
all 67
imp 68 8
imp 69 8
imp 62 70
imp 71 8
v n12
s 73
+ 74 2
v n13
s 76
* 77 4
s 78
= 75 79
imp 80 8
all 81
imp 82 8
* 2 79
+ 84 73
= 12 85
imp 86 8
all 87
imp 88 8
imp 89 8
imp 83 90
imp 91 8
v n11
s 93
+ 94 2
* 77 22
s 96
= 95 97
imp 98 8
all 99
imp 100 8
* 2 97
+ 102 93
= 29 103
imp 104 8
all 105
imp 106 8
imp 107 8
imp 101 108
imp 109 8
v n10
s 111
+ 112 2
* 77 39
s 114
= 113 115
imp 116 8
all 117
imp 118 8
* 2 115
+ 120 111
= 46 121
imp 122 8
all 123
imp 124 8
imp 125 8
imp 119 126
imp 127 8
v n9
s 129
+ 130 2
* 77 56
s 132
= 131 133
imp 134 8
all 135
imp 136 8
* 2 133
+ 138 129
= 63 139
imp 140 8
all 141
imp 142 8
imp 143 8
imp 137 144
imp 145 8
s 22
+ 147 2
v n18
= 148 149
imp 150 8
all 151
imp 152 8
s 46
+ 154 2
* 147 73
s 156
= 155 157
imp 158 8
all 159
imp 160 8
* 2 157
+ 162 46
= 76 163
imp 164 8
all 165
imp 166 8
imp 167 8
imp 161 168
imp 169 8
s 39
+ 171 2
* 147 111
s 173
= 172 174
imp 175 8
all 176
imp 177 8
* 2 174
+ 179 39
= 93 180
imp 181 8
all 182
imp 183 8
imp 184 8
imp 178 185
imp 186 8
s 63
+ 188 2
* 147 12
s 190
= 189 191
imp 192 8
all 193
imp 194 8
* 2 191
+ 196 63
= 129 197
imp 198 8
all 199
imp 200 8
imp 201 8
imp 195 202
imp 203 8
s 56
+ 205 2
* 147 29
s 207
= 206 208
imp 209 8
all 210
imp 211 8
* 2 208
+ 213 56
= 4 214
imp 215 8
all 216
imp 217 8
imp 218 8
imp 212 219
imp 220 8
s 1
+ 222 2
= 223 58
imp 224 8
all 225
imp 226 8
+ 64 1
= 63 228
imp 229 8
all 230
imp 231 8
imp 232 8
imp 227 233
imp 234 8
v n17
s 236
= 189 237
imp 238 8
all 239
imp 240 8
* 188 39
s 242
= 206 243
imp 244 8
all 245
imp 246 8
* 2 243
+ 248 56
= 46 249
imp 250 8
all 251
imp 252 8
imp 253 8
imp 247 254
imp 255 8
v n33
* 56 257
s 258
+ 259 2
s 188
* 261 39
s 262
= 260 263
imp 264 8
all 265
imp 266 8
* 2 263
+ 268 258
= 46 269
imp 270 8
all 271
imp 272 8
imp 273 8
imp 267 274
imp 275 8
imp 256 276
imp 241 277
all 278
all 279
s 29
+ 281 2
v n15
s 283
s 284
* 285 56
s 286
= 282 287
imp 288 8
all 289
imp 290 8
* 2 287
+ 292 29
= 63 293
imp 294 8
all 295
imp 296 8
imp 297 8
imp 291 298
imp 299 8
imp 300 8
imp 280 301
imp 302 8
imp 303 8
imp 235 304
imp 305 8
imp 306 8
all 307
imp 308 8
imp 309 8
all 310
imp 311 8
= 172 46
imp 313 8
all 314
imp 315 8
* 39 4
+ 317 63
v n27
= 318 319
imp 320 8
imp 316 321
imp 322 8
= 189 46
imp 324 8
all 325
imp 326 8
* 39 29
+ 328 56
v n26
= 329 330
imp 331 8
imp 327 332
imp 333 8
= 206 46
imp 335 8
all 336
imp 337 8
* 39 22
+ 339 2
+ 319 330
= 340 341
imp 342 8
imp 338 343
imp 344 8
+ 39 63
s 346
+ 347 2
= 348 46
imp 349 8
all 350
imp 351 8
= 46 0
imp 352 353
+ 46 2
= 355 346
imp 356 8
all 357
imp 358 8
= 46 1
imp 359 360
+ 73 12
s 362
+ 363 2
s 77
v n20
* 365 366
s 367
= 364 368
imp 369 8
all 370
imp 371 8
v n21
* 2 368
+ 374 362
= 373 375
imp 376 8
all 377
imp 378 8
imp 379 8
imp 372 380
imp 381 8
+ 93 4
s 383
+ 384 2
* 365 149
s 386
= 385 387
imp 388 8
all 389
imp 390 8
v n19
* 2 387
+ 393 383
= 392 394
imp 395 8
all 396
imp 397 8
imp 398 8
imp 391 399
imp 400 8
+ 111 29
s 402
+ 403 2
v n16
* 365 405
s 406
= 404 407
imp 408 8
all 409
imp 410 8
* 2 407
+ 412 402
= 236 413
imp 414 8
all 415
imp 416 8
imp 417 8
imp 411 418
imp 419 8
+ 129 22
s 421
+ 422 2
v n14
* 365 424
s 425
= 423 426
imp 427 8
all 428
imp 429 8
* 2 426
+ 431 421
= 283 432
imp 433 8
all 434
imp 435 8
imp 436 8
imp 430 437
imp 438 8
imp 439 8
imp 420 440
imp 441 8
imp 442 8
imp 401 443
imp 444 8
imp 445 8
imp 382 446
imp 447 8
imp 448 8
imp 361 449
imp 450 8
imp 451 8
imp 354 452
imp 453 8
imp 454 8
imp 345 455
imp 456 8
imp 457 8
imp 334 458
imp 459 8
imp 460 8
imp 323 461
imp 462 8
imp 463 8
imp 312 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 8
all 473
imp 474 8
imp 475 8
all 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
imp 484 8
all 485
imp 486 8
imp 487 8
all 488
imp 489 8
imp 221 490
imp 204 491
imp 187 492
imp 170 493
imp 153 494
all 495
all 496
all 497
all 498
all 499
+ 93 111
+ 501 12
= 129 502
imp 500 503
imp 146 504
imp 128 505
imp 110 506
imp 92 507
imp 72 508
imp 55 509
imp 38 510
imp 21 511
all 512
all 513
all 514
all 515
all 516
all 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
all 526
all 527"
noncomputable def certificate : KummerAuxFullKernel.Proof :=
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
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
= 7 17
imp 207 80
all 208
imp 209 80
imp 191 210
all 211
all 212
s 118
+ 214 1
v n5
s 216
= 215 217
imp 218 80
all 219
imp 220 80
* 214 5
+ 222 103
= 223 216
* 214 1
+ 225 17
= 226 216
imp 227 195
imp 224 228
imp 221 229
all 230
all 231
all 232
all 233
all 234
all 235
s 103
= 160 237
imp 238 80
all 239
imp 240 80
* 237 1
+ 242 17
= 243 118
imp 244 80
all 245
imp 246 80
imp 247 80
imp 241 248
imp 249 80
= 7 237
imp 251 80
all 252
imp 253 80
+ 242 5
= 255 118
imp 256 80
all 257
imp 258 80
imp 259 80
imp 254 260
imp 261 80
imp 262 95
imp 250 263
all 264
all 265
all 266
all 267
* 159 103
s 269
= 7 270
imp 271 80
all 272
imp 273 80
* 1 270
+ 275 5
= 118 276
imp 277 80
all 278
imp 279 80
imp 280 80
imp 274 281
imp 282 80
* 270 1
+ 284 5
= 285 118
imp 286 80
all 287
imp 288 80
imp 289 80
imp 274 290
imp 291 80
imp 283 292
all 293
all 294
all 295
all 296
* 237 118
s 298
= 160 299
imp 300 80
all 301
imp 302 80
* 1 299
+ 304 17
= 216 305
imp 306 80
all 307
imp 308 80
imp 309 80
imp 303 310
imp 311 80
= 7 299
imp 313 80
all 314
imp 315 80
+ 304 5
= 216 317
imp 318 80
all 319
imp 320 80
imp 321 80
imp 316 322
imp 323 80
imp 324 95
imp 312 325
all 326
all 327
all 328
all 329
all 330
+ 51 1
= 332 6
imp 333 80
all 334
imp 335 80
all 336
= 255 17
imp 338 80
all 339
imp 340 80
imp 341 80
imp 254 342
imp 343 80
imp 344 80
all 345
imp 346 80
all 347
all 348
imp 292 283
all 350
all 351
all 352
all 353
imp 283 80
all 355
imp 356 80
all 357
all 358
all 359
= 332 5
imp 361 80
all 362
imp 363 80
imp 364 188
all 365
+ 237 1
= 367 216
imp 368 80
all 369
imp 370 80
* 118 103
+ 372 17
= 373 216
imp 374 80
imp 371 375
imp 376 80
= 7 216
imp 378 80
all 379
imp 380 80
* 118 5
+ 382 1
= 383 216
imp 384 80
imp 381 385
imp 386 80
= 103 5
= 17 1
imp 389 80
imp 388 390
imp 391 80
imp 387 392
imp 377 393
all 394
all 395
all 396
all 397
all 398
all 399
= 17 0
= 5 0
imp 401 402
= 332 103
imp 404 80
all 405
imp 406 80
= 7 118
imp 408 80
all 409
imp 410 80
* 103 17
+ 412 1
= 413 118
imp 414 80
imp 411 415
imp 416 80
imp 417 80
all 418
imp 419 80
imp 407 420
imp 421 80
imp 403 422
imp 423 80
imp 401 182
+ 139 1
= 426 118
imp 427 80
imp 411 428
imp 429 80
imp 430 80
all 431
imp 432 80
imp 407 433
imp 434 80
imp 425 435
imp 436 80
imp 437 95
imp 424 438
all 439
all 440
all 441
all 442
= 7 103
imp 444 80
all 445
imp 446 80
+ 66 1
= 448 103
imp 449 80
imp 447 450
imp 451 80
imp 452 424
all 453
all 454
all 455
all 456
s 126
+ 458 1
= 459 18
imp 460 80
all 461
imp 462 80
= 367 17
imp 464 80
all 465
imp 466 80
imp 463 467
all 468
all 469
all 470
= 215 103
imp 472 80
all 473
imp 474 80
s 124
+ 476 1
= 477 126
imp 478 80
all 479
imp 480 80
imp 99 481
imp 475 482
all 483
all 484
all 485
all 486
v n6
* 488 5
+ 489 1
* 488 216
+ 491 103
* 488 118
+ 493 17
+ 492 494
= 490 495
v n7
= 7 497
imp 498 80
all 499
imp 500 80
= 215 497
imp 502 80
all 503
imp 504 80
= 367 497
imp 506 80
all 507
imp 508 80
+ 118 103
s 510
+ 511 1
= 512 497
imp 513 80
all 514
imp 515 80
+ 216 118
= 5 517
imp 516 518
+ 497 1
= 520 510
imp 521 80
all 522
imp 523 80
+ 517 51
= 5 525
imp 524 526
imp 527 80
imp 519 528
imp 529 80
imp 509 530
imp 505 531
imp 501 532
imp 496 533
all 534
all 535
all 536
all 537
all 538
all 539
all 540
v n8
= 215 542
imp 543 80
all 544
imp 545 80
* 497 488
+ 547 103
v n9
= 548 549
imp 550 80
imp 546 551
imp 552 80
= 367 542
imp 554 80
all 555
imp 556 80
* 497 216
+ 558 17
= 559 542
imp 560 80
imp 557 561
imp 562 80
= 160 542
imp 564 80
all 565
imp 566 80
* 497 118
+ 568 5
+ 549 542
= 569 570
imp 571 80
imp 567 572
imp 573 80
= 512 542
imp 575 80
all 576
imp 577 80
imp 578 182
+ 542 1
= 580 510
imp 581 80
all 582
imp 583 80
= 1 51
imp 584 585
+ 488 216
+ 587 1
= 118 588
imp 586 589
imp 579 590
imp 574 591
imp 563 592
imp 553 593
all 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
all 602
all 603
v n14
= 8 605
imp 606 80
all 607
imp 608 80
v n12
* 217 610
s 611
= 215 612
imp 613 80
all 614
imp 615 80
v n13
* 1 612
+ 618 118
= 617 619
imp 620 80
all 621
imp 622 80
imp 623 80
imp 616 624
imp 625 80
v n10
* 217 627
s 628
= 367 629
imp 630 80
all 631
imp 632 80
v n11
* 1 629
+ 635 103
= 634 636
imp 637 80
all 638
imp 639 80
imp 640 80
imp 633 641
imp 642 80
* 217 542
s 644
= 160 645
imp 646 80
all 647
imp 648 80
* 1 645
+ 650 17
= 549 651
imp 652 80
all 653
imp 654 80
imp 655 80
imp 649 656
imp 657 80
* 217 488
s 659
= 7 660
imp 661 80
all 662
imp 663 80
* 1 660
+ 665 5
= 497 666
imp 667 80
all 668
imp 669 80
imp 670 80
imp 664 671
imp 672 80
+ 103 17
+ 674 1
= 5 675
imp 673 676
imp 658 677
imp 643 678
imp 626 679
all 680
all 681
all 682
all 683
imp 609 684
all 685
s 549
+ 687 1
s 617
* 689 5
s 690
= 688 691
imp 692 80
all 693
imp 694 80
* 1 691
+ 696 549
= 17 697
imp 698 80
all 699
imp 700 80
imp 701 80
imp 695 702
imp 703 80
s 627
+ 705 1
* 689 103
s 707
= 706 708
imp 709 80
all 710
imp 711 80
* 1 708
+ 713 627
= 118 714
imp 715 80
all 716
imp 717 80
imp 718 80
imp 712 719
imp 720 80
s 634
+ 722 1
* 689 216
s 724
= 723 725
imp 726 80
all 727
imp 728 80
* 1 725
+ 730 634
= 488 731
imp 732 80
all 733
imp 734 80
imp 735 80
imp 729 736
imp 737 80
s 610
+ 739 1
* 689 497
s 741
= 740 742
imp 743 80
all 744
imp 745 80
* 1 742
+ 747 610
= 542 748
imp 749 80
all 750
imp 751 80
imp 752 80
imp 746 753
imp 754 80
+ 689 1
s 605
* 757 542
s 758
= 756 759
imp 760 80
all 761
imp 762 80
* 1 759
+ 764 617
= 549 765
imp 766 80
all 767
imp 768 80
imp 769 80
imp 763 770
imp 771 80
* 757 488
s 773
= 740 774
imp 775 80
all 776
imp 777 80
* 1 774
+ 779 610
= 497 780
imp 781 80
all 782
imp 783 80
imp 784 80
imp 778 785
imp 786 80
* 757 118
s 788
= 723 789
imp 790 80
all 791
imp 792 80
* 1 789
+ 794 634
= 216 795
imp 796 80
all 797
imp 798 80
imp 799 80
imp 793 800
imp 801 80
* 757 17
s 803
= 7 804
imp 805 80
all 806
imp 807 80
* 1 804
+ 809 5
= 103 810
imp 811 80
all 812
imp 813 80
imp 814 80
imp 808 815
imp 816 80
+ 610 634
+ 818 1
= 627 819
imp 817 820
imp 802 821
imp 787 822
imp 772 823
+ 757 1
v n15
s 826
* 827 549
s 828
= 825 829
imp 830 80
all 831
imp 832 80
* 1 829
+ 834 605
= 627 835
imp 836 80
all 837
imp 838 80
imp 839 80
imp 833 840
imp 841 80
* 827 497
s 843
= 756 844
imp 845 80
all 846
imp 847 80
* 1 844
+ 849 617
= 542 850
imp 851 80
all 852
imp 853 80
imp 854 80
imp 848 855
imp 856 80
* 827 216
s 858
= 160 859
imp 860 80
all 861
imp 862 80
* 1 859
+ 864 17
= 488 865
imp 866 80
all 867
imp 868 80
imp 869 80
imp 863 870
imp 871 80
* 827 103
s 873
= 7 874
imp 875 80
all 876
imp 877 80
* 1 874
+ 879 5
= 118 880
imp 881 80
all 882
imp 883 80
imp 884 80
imp 878 885
imp 886 80
+ 617 610
+ 888 1
= 5 889
imp 887 890
imp 872 891
imp 857 892
imp 842 893
all 894
+ 827 1
v n16
s 897
* 898 627
s 899
= 896 900
imp 901 80
all 902
imp 903 80
* 1 900
+ 905 826
= 634 906
imp 907 80
all 908
imp 909 80
imp 910 80
imp 904 911
imp 912 80
* 898 542
s 914
= 367 915
imp 916 80
all 917
imp 918 80
* 1 915
+ 920 103
= 549 921
imp 922 80
all 923
imp 924 80
imp 925 80
imp 919 926
imp 927 80
* 898 488
s 929
= 160 930
imp 931 80
all 932
imp 933 80
* 1 930
+ 935 17
= 497 936
imp 937 80
all 938
imp 939 80
imp 940 80
imp 934 941
imp 942 80
* 898 118
s 944
= 7 945
imp 946 80
all 947
imp 948 80
* 1 945
+ 950 5
= 216 951
imp 952 80
all 953
imp 954 80
imp 955 80
imp 949 956
imp 957 80
+ 605 17
+ 959 1
= 5 960
imp 958 961
imp 943 962
imp 928 963
imp 913 964
all 965
all 966
v n17
s 968
* 969 634
s 970
= 215 971
imp 972 80
all 973
imp 974 80
* 1 971
+ 976 118
= 610 977
imp 978 80
all 979
imp 980 80
imp 981 80
imp 975 982
imp 983 80
* 969 549
s 985
= 367 986
imp 987 80
all 988
imp 989 80
* 1 986
+ 991 103
= 627 992
imp 993 80
all 994
imp 995 80
imp 996 80
imp 990 997
imp 998 80
* 969 497
s 1000
= 160 1001
imp 1002 80
all 1003
imp 1004 80
* 1 1001
+ 1006 17
= 542 1007
imp 1008 80
all 1009
imp 1010 80
imp 1011 80
imp 1005 1012
imp 1013 80
* 969 216
s 1015
= 7 1016
imp 1017 80
all 1018
imp 1019 80
* 1 1016
+ 1021 5
= 488 1022
imp 1023 80
all 1024
imp 1025 80
imp 1026 80
imp 1020 1027
imp 1028 80
imp 1029 676
imp 1014 1030
imp 999 1031
imp 984 1032
all 1033
all 1034
all 1035
+ 617 1
= 1037 617
imp 1038 80
all 1039
imp 1040 80
hyp
spec 685 610 1042
spec 83 610 1042
mp 1041 1043 1044
spec 1036 634 1045
spec 967 627 1046
spec 895 549 1047
spec 824 542 1048
mp 755 1049 1042
mp 738 1050 1042
mp 721 1051 1042
mp 704 1052 1042
intro 1053
= 7 605
imp 1055 80
all 1056
imp 1057 80
s 217
* 1059 610
s 1060
= 215 1061
imp 1062 80
all 1063
imp 1064 80
* 1 1061
+ 1066 118
= 617 1067
imp 1068 80
all 1069
imp 1070 80
imp 1071 80
imp 1065 1072
imp 1073 80
* 1059 627
s 1075
= 367 1076
imp 1077 80
all 1078
imp 1079 80
* 1 1076
+ 1081 103
= 634 1082
imp 1083 80
all 1084
imp 1085 80
imp 1086 80
imp 1080 1087
imp 1088 80
* 1059 542
s 1090
= 160 1091
imp 1092 80
all 1093
imp 1094 80
* 1 1091
+ 1096 17
= 549 1097
imp 1098 80
all 1099
imp 1100 80
imp 1101 80
imp 1095 1102
imp 1103 80
* 1059 488
s 1105
= 7 1106
imp 1107 80
all 1108
imp 1109 80
* 1 1106
+ 1111 5
= 497 1112
imp 1113 80
all 1114
imp 1115 80
imp 1116 80
imp 1110 1117
imp 1118 80
imp 1119 676
imp 1104 1120
imp 1089 1121
imp 1074 1122
all 1123
all 1124
all 1125
all 1126
imp 1058 1127
imp 685 1128
all 1129
= 2 617
imp 1131 80
all 1132
imp 1133 80
* 51 634
s 1135
= 215 1136
imp 1137 80
all 1138
imp 1139 80
* 1 1136
+ 1141 118
= 610 1142
imp 1143 80
all 1144
imp 1145 80
imp 1146 80
imp 1140 1147
imp 1148 80
* 51 549
s 1150
= 367 1151
imp 1152 80
all 1153
imp 1154 80
* 1 1151
+ 1156 103
= 627 1157
imp 1158 80
all 1159
imp 1160 80
imp 1161 80
imp 1155 1162
imp 1163 80
* 51 497
s 1165
= 160 1166
imp 1167 80
all 1168
imp 1169 80
* 1 1166
+ 1171 17
= 542 1172
imp 1173 80
all 1174
imp 1175 80
imp 1176 80
imp 1170 1177
imp 1178 80
* 51 216
s 1180
= 7 1181
imp 1182 80
all 1183
imp 1184 80
* 1 1181
+ 1186 5
= 488 1187
imp 1188 80
all 1189
imp 1190 80
imp 1191 80
imp 1185 1192
imp 1193 80
imp 1194 676
imp 1179 1195
imp 1164 1196
imp 1149 1197
all 1198
all 1199
all 1200
all 1201
imp 1134 1202
ind 685
+ 1 103
+ 1205 5
= 17 1206
= 1 118
= 332 1136
imp 1209 80
all 1210
imp 1211 80
+ 1141 0
= 610 1213
imp 1214 80
all 1215
imp 1216 80
imp 1217 80
imp 1212 1218
imp 1219 80
+ 217 1
* 51 610
s 1222
= 1221 1223
imp 1224 80
all 1225
imp 1226 80
* 1 1223
+ 1228 216
= 617 1229
imp 1230 80
all 1231
imp 1232 80
imp 1233 80
imp 1227 1234
imp 1235 80
= 7 1223
imp 1237 80
all 1238
imp 1239 80
+ 1228 5
= 617 1241
imp 1242 80
all 1243
imp 1244 80
imp 1245 80
imp 1240 1246
imp 1247 80
= 118 1
imp 1248 1249
imp 1236 1250
* 51 617
s 1252
= 160 1253
imp 1254 80
all 1255
imp 1256 80
* 1 1253
+ 1258 17
= 605 1259
imp 1260 80
all 1261
imp 1262 80
imp 1263 80
imp 1257 1264
imp 1265 80
= 7 1253
imp 1267 80
all 1268
imp 1269 80
+ 1258 5
= 605 1271
imp 1272 80
all 1273
imp 1274 80
imp 1275 80
imp 1270 1276
imp 1277 80
imp 1278 95
imp 1266 1279
all 1280
* 237 605
s 1282
= 160 1283
imp 1284 80
all 1285
imp 1286 80
* 1 1283
+ 1288 17
= 826 1289
imp 1290 80
all 1291
imp 1292 80
imp 1293 80
imp 1287 1294
imp 1295 80
= 7 1283
imp 1297 80
all 1298
imp 1299 80
+ 1288 5
= 826 1301
imp 1302 80
all 1303
imp 1304 80
imp 1305 80
imp 1300 1306
imp 1307 80
imp 1308 95
imp 1296 1309
all 1310
all 1311
= 897 305
imp 1313 80
all 1314
imp 1315 80
imp 1316 80
imp 303 1317
imp 1318 80
= 897 317
imp 1320 80
all 1321
imp 1322 80
imp 1323 80
imp 316 1324
imp 1325 80
imp 1326 95
imp 1319 1327
all 1328
all 1329
all 1330
spec 330 634 1042
spec 1331 627 1332
spec 1312 0 1333
spec 1281 103 1334
spec 1251 0 1335
mp 1149 1336 1042
mp 1220 1337 1042
refl 103
law 1339
subst 1208 103 0 1338 1340
+ 2 5
= 17 1342
= 1 103
= 332 1151
imp 1345 80
all 1346
imp 1347 80
+ 1156 0
= 627 1349
imp 1350 80
all 1351
imp 1352 80
imp 1353 80
imp 1348 1354
imp 1355 80
* 51 627
s 1357
= 215 1358
imp 1359 80
all 1360
imp 1361 80
* 1 1358
+ 1363 118
= 634 1364
imp 1365 80
all 1366
imp 1367 80
imp 1368 80
imp 1362 1369
imp 1370 80
= 7 1358
imp 1372 80
all 1373
imp 1374 80
+ 1363 5
= 634 1376
imp 1377 80
all 1378
imp 1379 80
imp 1380 80
imp 1375 1381
imp 1382 80
= 103 1
imp 1383 1384
imp 1371 1385
= 160 1136
imp 1387 80
all 1388
imp 1389 80
+ 1141 17
= 610 1391
imp 1392 80
all 1393
imp 1394 80
imp 1395 80
imp 1390 1396
imp 1397 80
= 7 1136
imp 1399 80
all 1400
imp 1401 80
+ 1141 5
= 610 1403
imp 1404 80
all 1405
imp 1406 80
imp 1407 80
imp 1402 1408
imp 1409 80
imp 1410 95
imp 1398 1411
all 1412
* 237 610
s 1414
= 160 1415
imp 1416 80
all 1417
imp 1418 80
* 1 1415
+ 1420 17
= 617 1421
imp 1422 80
all 1423
imp 1424 80
imp 1425 80
imp 1419 1426
imp 1427 80
= 7 1415
imp 1429 80
all 1430
imp 1431 80
+ 1420 5
= 617 1433
imp 1434 80
all 1435
imp 1436 80
imp 1437 80
imp 1432 1438
imp 1439 80
imp 1440 95
imp 1428 1441
all 1442
all 1443
= 605 305
imp 1445 80
all 1446
imp 1447 80
imp 1448 80
imp 303 1449
imp 1450 80
= 605 317
imp 1452 80
all 1453
imp 1454 80
imp 1455 80
imp 316 1456
imp 1457 80
imp 1458 95
imp 1451 1459
all 1460
all 1461
all 1462
spec 330 549 1042
spec 1463 542 1464
spec 1444 0 1465
spec 1413 17 1466
spec 1386 0 1467
mp 1164 1468 1042
mp 1356 1469 1042
refl 17
law 1471
subst 1344 17 0 1470 1472
+ 0 0
+ 1474 5
= 1 1475
= 1 17
= 332 1166
imp 1478 80
all 1479
imp 1480 80
+ 1171 0
= 542 1482
imp 1483 80
all 1484
imp 1485 80
imp 1486 80
imp 1481 1487
imp 1488 80
* 51 542
s 1490
= 367 1491
imp 1492 80
all 1493
imp 1494 80
* 1 1491
+ 1496 103
= 549 1497
imp 1498 80
all 1499
imp 1500 80
imp 1501 80
imp 1495 1502
imp 1503 80
= 7 1491
imp 1505 80
all 1506
imp 1507 80
+ 1496 5
= 549 1509
imp 1510 80
all 1511
imp 1512 80
imp 1513 80
imp 1508 1514
imp 1515 80
imp 1516 389
imp 1504 1517
= 160 1151
imp 1519 80
all 1520
imp 1521 80
+ 1156 17
= 627 1523
imp 1524 80
all 1525
imp 1526 80
imp 1527 80
imp 1522 1528
imp 1529 80
= 7 1151
imp 1531 80
all 1532
imp 1533 80
+ 1156 5
= 627 1535
imp 1536 80
all 1537
imp 1538 80
imp 1539 80
imp 1534 1540
imp 1541 80
imp 1542 95
imp 1530 1543
all 1544
* 237 627
s 1546
= 160 1547
imp 1548 80
all 1549
imp 1550 80
* 1 1547
+ 1552 17
= 634 1553
imp 1554 80
all 1555
imp 1556 80
imp 1557 80
imp 1551 1558
imp 1559 80
= 7 1547
imp 1561 80
all 1562
imp 1563 80
+ 1552 5
= 634 1565
imp 1566 80
all 1567
imp 1568 80
imp 1569 80
imp 1564 1570
imp 1571 80
imp 1572 95
imp 1560 1573
all 1574
all 1575
= 610 305
imp 1577 80
all 1578
imp 1579 80
imp 1580 80
imp 303 1581
imp 1582 80
= 610 317
imp 1584 80
all 1585
imp 1586 80
imp 1587 80
imp 316 1588
imp 1589 80
imp 1590 95
imp 1583 1591
all 1592
all 1593
all 1594
spec 330 497 1042
spec 1595 488 1596
spec 1576 0 1597
spec 1545 5 1598
spec 1518 0 1599
mp 1179 1600 1042
mp 1489 1601 1042
refl 5
law 1603
subst 1477 5 0 1602 1604
+ 1474 1
= 0 1606
= 1 5
= 332 1181
imp 1609 80
all 1610
imp 1611 80
+ 1186 0
= 488 1613
imp 1614 80
all 1615
imp 1616 80
imp 1617 80
imp 1612 1618
imp 1619 80
* 51 488
s 1621
= 160 1622
imp 1623 80
all 1624
imp 1625 80
* 1 1622
+ 1627 17
= 497 1628
imp 1629 80
all 1630
imp 1631 80
imp 1632 80
imp 1626 1633
imp 1634 80
= 7 1622
imp 1636 80
all 1637
imp 1638 80
+ 1627 5
= 497 1640
imp 1641 80
all 1642
imp 1643 80
imp 1644 80
imp 1639 1645
imp 1646 80
imp 1647 95
imp 1635 1648
= 7 1166
imp 1650 80
all 1651
imp 1652 80
+ 1171 5
= 542 1654
imp 1655 80
all 1656
imp 1657 80
imp 1658 80
imp 1653 1659
imp 1660 80
imp 1661 95
imp 1179 1662
all 1663
* 237 542
s 1665
= 160 1666
imp 1667 80
all 1668
imp 1669 80
* 1 1666
+ 1671 17
= 549 1672
imp 1673 80
all 1674
imp 1675 80
imp 1676 80
imp 1670 1677
imp 1678 80
= 7 1666
imp 1680 80
all 1681
imp 1682 80
+ 1671 5
= 549 1684
imp 1685 80
all 1686
imp 1687 80
imp 1688 80
imp 1683 1689
imp 1690 80
imp 1691 95
imp 1679 1692
all 1693
all 1694
= 627 305
imp 1696 80
all 1697
imp 1698 80
imp 1699 80
imp 303 1700
imp 1701 80
= 627 317
imp 1703 80
all 1704
imp 1705 80
imp 1706 80
imp 316 1707
imp 1708 80
imp 1709 95
imp 1702 1710
all 1711
all 1712
all 1713
spec 330 216 1042
spec 1714 118 1715
spec 1695 0 1716
spec 1664 1 1717
spec 1649 0 1718
mp 1194 1719 1042
mp 1620 1720 1042
refl 1
law 1722
subst 1608 1 0 1721 1723
+ 1474 0
= 1 1725
= 1725 1
add0 0
law 1728
+ 1 0
= 1725 1730
refl 1725
law 1732
subst 1731 1474 0 1729 1733
subst 1727 1474 0 1729 1734
subst 1726 1725 0 1735 1733
subst 1607 0 1 1724 1736
subst 1476 0 5 1605 1737
subst 1343 0 17 1473 1738
subst 1207 0 103 1341 1739
intro 1740
intro 1741
intro 1742
intro 1743
gen 1744
gen 1745
gen 1746
gen 1747
intro 1748
mp 1203 1204 1749
s 488
* 1751 617
s 1752
= 7 1753
imp 1754 80
all 1755
imp 1756 80
* 1 1753
+ 1758 5
= 605 1759
imp 1760 80
all 1761
imp 1762 80
imp 1763 80
imp 1757 1764
imp 1765 80
imp 1766 80
all 1767
* 159 605
s 1769
= 7 1770
imp 1771 80
all 1772
imp 1773 80
* 1 1770
+ 1775 5
= 826 1776
imp 1777 80
all 1778
imp 1779 80
imp 1780 80
imp 1774 1781
imp 1782 80
imp 1783 80
all 1784
imp 1785 80
= 897 276
imp 1787 80
all 1788
imp 1789 80
imp 1790 80
imp 274 1791
imp 1792 80
imp 1793 80
all 1794
imp 1795 80
all 1796
spec 359 610 1042
spec 1797 634 1798
spec 1786 118 1799
+ 510 5
= 17 1801
s 497
* 1803 610
s 1804
= 7 1805
imp 1806 80
all 1807
imp 1808 80
* 1 1805
+ 1810 5
= 617 1811
imp 1812 80
all 1813
imp 1814 80
imp 1815 80
imp 1809 1816
imp 1817 80
imp 1818 80
all 1819
* 159 617
s 1821
= 7 1822
imp 1823 80
all 1824
imp 1825 80
* 1 1822
+ 1827 5
= 605 1828
imp 1829 80
all 1830
imp 1831 80
imp 1832 80
imp 1826 1833
imp 1834 80
imp 1835 80
all 1836
imp 1837 80
= 826 276
imp 1839 80
all 1840
imp 1841 80
imp 1842 80
imp 274 1843
imp 1844 80
imp 1845 80
all 1846
imp 1847 80
all 1848
spec 359 634 1042
spec 1849 627 1850
spec 1838 216 1851
+ 517 17
= 103 1853
s 542
* 1855 634
s 1856
= 7 1857
imp 1858 80
all 1859
imp 1860 80
* 1 1857
+ 1862 5
= 610 1863
imp 1864 80
all 1865
imp 1866 80
imp 1867 80
imp 1861 1868
imp 1869 80
imp 1870 80
all 1871
* 159 610
s 1873
= 7 1874
imp 1875 80
all 1876
imp 1877 80
* 1 1874
+ 1879 5
= 617 1880
imp 1881 80
all 1882
imp 1883 80
imp 1884 80
imp 1878 1885
imp 1886 80
imp 1887 80
all 1888
imp 1889 80
= 605 276
imp 1891 80
all 1892
imp 1893 80
imp 1894 80
imp 274 1895
imp 1896 80
imp 1897 80
all 1898
imp 1899 80
all 1900
spec 359 627 1042
spec 1901 549 1902
spec 1890 488 1903
+ 587 103
= 118 1905
* 687 627
s 1907
= 7 1908
imp 1909 80
all 1910
imp 1911 80
* 1 1908
+ 1913 5
= 634 1914
imp 1915 80
all 1916
imp 1917 80
imp 1918 80
imp 1912 1919
imp 1920 80
imp 1921 80
all 1922
* 159 634
s 1924
= 7 1925
imp 1926 80
all 1927
imp 1928 80
* 1 1925
+ 1930 5
= 610 1931
imp 1932 80
all 1933
imp 1934 80
imp 1935 80
imp 1929 1936
imp 1937 80
imp 1938 80
all 1939
imp 1940 80
= 617 276
imp 1942 80
all 1943
imp 1944 80
imp 1945 80
imp 274 1946
imp 1947 80
imp 1948 80
all 1949
imp 1950 80
all 1951
spec 359 549 1042
spec 1952 542 1953
spec 1941 497 1954
+ 497 488
+ 1956 118
= 216 1957
s 51
+ 1959 1
* 51 5
s 1961
= 1960 1962
imp 1963 80
all 1964
imp 1965 80
* 1 1962
+ 1967 51
= 17 1968
imp 1969 80
all 1970
imp 1971 80
imp 1972 80
imp 1966 1973
imp 1974 80
v n21
s 1976
= 160 1977
imp 1978 80
all 1979
imp 1980 80
v n37
* 5 1982
s 1983
+ 1984 1
s 159
* 1986 103
s 1987
= 1985 1988
imp 1989 80
all 1990
imp 1991 80
* 1 1988
+ 1993 1983
= 118 1994
imp 1995 80
all 1996
imp 1997 80
imp 1998 80
imp 1992 1999
imp 2000 80
imp 283 2001
imp 1981 2002
all 2003
all 2004
+ 1751 1
v n19
s 2007
s 2008
* 2009 5
s 2010
= 2006 2011
imp 2012 80
all 2013
imp 2014 80
* 1 2011
+ 2016 488
= 17 2017
imp 2018 80
all 2019
imp 2020 80
imp 2021 80
imp 2015 2022
imp 2023 80
imp 2024 80
imp 2005 2025
imp 2026 80
imp 2027 80
imp 1975 2028
imp 2029 80
imp 2030 80
all 2031
imp 2032 80
imp 2033 80
all 2034
imp 2035 80
= 367 118
imp 2037 80
all 2038
imp 2039 80
* 103 497
+ 2041 17
v n31
= 2042 2043
imp 2044 80
imp 2040 2045
imp 2046 80
= 160 118
imp 2048 80
all 2049
imp 2050 80
* 103 488
+ 2052 5
v n30
= 2053 2054
imp 2055 80
imp 2051 2056
imp 2057 80
* 103 216
+ 2059 1
+ 2043 2054
= 2060 2061
imp 2062 80
imp 411 2063
imp 2064 80
s 674
+ 2066 1
= 2067 118
imp 2068 80
all 2069
imp 2070 80
= 118 0
imp 2071 2072
= 119 674
imp 2074 80
all 2075
imp 2076 80
= 118 51
imp 2077 2078
+ 610 542
s 2080
+ 2081 1
s 969
v n24
* 2083 2084
s 2085
= 2082 2086
imp 2087 80
all 2088
imp 2089 80
v n25
* 1 2086
+ 2092 2080
= 2091 2093
imp 2094 80
all 2095
imp 2096 80
imp 2097 80
imp 2090 2098
imp 2099 80
+ 634 497
s 2101
+ 2102 1
v n22
* 2083 2104
s 2105
= 2103 2106
imp 2107 80
all 2108
imp 2109 80
v n23
* 1 2106
+ 2112 2101
= 2111 2113
imp 2114 80
all 2115
imp 2116 80
imp 2117 80
imp 2110 2118
imp 2119 80
+ 627 488
s 2121
+ 2122 1
v n20
* 2083 2124
s 2125
= 2123 2126
imp 2127 80
all 2128
imp 2129 80
* 1 2126
+ 2131 2121
= 1976 2132
imp 2133 80
all 2134
imp 2135 80
imp 2136 80
imp 2130 2137
imp 2138 80
+ 549 216
s 2140
+ 2141 1
v n18
* 2083 2143
s 2144
= 2142 2145
imp 2146 80
all 2147
imp 2148 80
* 1 2145
+ 2150 2140
= 2007 2151
imp 2152 80
all 2153
imp 2154 80
imp 2155 80
imp 2149 2156
imp 2157 80
imp 2158 80
imp 2139 2159
imp 2160 80
imp 2161 80
imp 2120 2162
imp 2163 80
imp 2164 80
imp 2100 2165
imp 2166 80
imp 2167 80
imp 2079 2168
imp 2169 80
imp 2170 80
imp 2073 2171
imp 2172 80
imp 2173 80
imp 2065 2174
imp 2175 80
imp 2176 80
imp 2058 2177
imp 2178 80
imp 2179 80
imp 2047 2180
imp 2181 80
imp 2182 80
imp 2036 2183
imp 2184 80
imp 2185 80
all 2186
imp 2187 80
imp 2188 80
all 2189
imp 2190 80
imp 2191 80
all 2192
imp 2193 80
imp 2194 80
all 2195
imp 2196 80
imp 2197 80
all 2198
imp 2199 80
imp 2200 80
all 2201
imp 2202 80
imp 2203 80
all 2204
imp 2205 80
imp 2206 80
all 2207
* 687 610
s 2209
= 160 2210
imp 2211 80
all 2212
imp 2213 80
* 1 2210
+ 2215 17
= 617 2216
imp 2217 80
all 2218
imp 2219 80
imp 2220 80
imp 2214 2221
imp 2222 80
* 687 605
s 2224
= 367 2225
imp 2226 80
all 2227
imp 2228 80
* 1 2225
+ 2230 103
= 826 2231
imp 2232 80
all 2233
imp 2234 80
imp 2235 80
imp 2229 2236
imp 2237 80
* 687 897
s 2239
= 215 2240
imp 2241 80
all 2242
imp 2243 80
* 1 2240
+ 2245 118
= 968 2246
imp 2247 80
all 2248
imp 2249 80
imp 2250 80
imp 2244 2251
imp 2252 80
= 688 2104
imp 2254 80
all 2255
imp 2256 80
= 706 2111
imp 2258 80
all 2259
imp 2260 80
* 705 968
s 2262
= 1221 2263
imp 2264 80
all 2265
imp 2266 80
* 1 2263
+ 2268 216
= 2143 2269
imp 2270 80
all 2271
imp 2272 80
imp 2273 80
imp 2267 2274
imp 2275 80
* 705 826
s 2277
= 215 2278
imp 2279 80
all 2280
imp 2281 80
* 1 2278
+ 2283 118
= 897 2284
imp 2285 80
all 2286
imp 2287 80
imp 2288 80
imp 2282 2289
imp 2290 80
* 705 617
s 2292
= 367 2293
imp 2294 80
all 2295
imp 2296 80
* 1 2293
+ 2298 103
= 605 2299
imp 2300 80
all 2301
imp 2302 80
imp 2303 80
imp 2297 2304
imp 2305 80
* 705 634
s 2307
= 7 2308
imp 2309 80
all 2310
imp 2311 80
* 1 2308
+ 2313 5
= 610 2314
imp 2315 80
all 2316
imp 2317 80
imp 2318 80
imp 2312 2319
imp 2320 80
s 2104
= 160 2322
imp 2323 80
all 2324
imp 2325 80
v n38
* 5 2327
s 2328
+ 2329 1
= 2330 1988
imp 2331 80
all 2332
imp 2333 80
+ 1993 2328
= 118 2335
imp 2336 80
all 2337
imp 2338 80
imp 2339 80
imp 2334 2340
imp 2341 80
imp 283 2342
imp 2326 2343
all 2344
all 2345
s 2124
s 2347
* 2348 5
s 2349
= 2006 2350
imp 2351 80
all 2352
imp 2353 80
* 1 2350
+ 2355 488
= 17 2356
imp 2357 80
all 2358
imp 2359 80
imp 2360 80
imp 2354 2361
imp 2362 80
imp 2363 80
imp 2346 2364
imp 2365 80
imp 2366 80
imp 1975 2367
imp 2368 80
imp 2369 80
all 2370
imp 2371 80
imp 2372 80
all 2373
imp 2374 80
v n32
= 2042 2376
imp 2377 80
imp 2040 2378
imp 2379 80
= 2053 2043
imp 2381 80
imp 2051 2382
imp 2383 80
+ 2376 2043
= 2060 2385
imp 2386 80
imp 411 2387
imp 2388 80
+ 617 542
s 2390
+ 2391 1
s 2143
s 2393
* 2394 2091
s 2395
= 2392 2396
imp 2397 80
all 2398
imp 2399 80
v n26
* 1 2396
+ 2402 2390
= 2401 2403
imp 2404 80
all 2405
imp 2406 80
imp 2407 80
imp 2400 2408
imp 2409 80
+ 610 497
s 2411
+ 2412 1
* 2394 2111
s 2414
= 2413 2415
imp 2416 80
all 2417
imp 2418 80
* 1 2415
+ 2420 2411
= 2084 2421
imp 2422 80
all 2423
imp 2424 80
imp 2425 80
imp 2419 2426
imp 2427 80
+ 634 488
s 2429
+ 2430 1
* 2394 1976
s 2432
= 2431 2433
imp 2434 80
all 2435
imp 2436 80
* 1 2433
+ 2438 2429
= 2104 2439
imp 2440 80
all 2441
imp 2442 80
imp 2443 80
imp 2437 2444
imp 2445 80
* 2394 2007
s 2447
= 2142 2448
imp 2449 80
all 2450
imp 2451 80
* 1 2448
+ 2453 2140
= 2124 2454
imp 2455 80
all 2456
imp 2457 80
imp 2458 80
imp 2452 2459
imp 2460 80
imp 2461 80
imp 2446 2462
imp 2463 80
imp 2464 80
imp 2428 2465
imp 2466 80
imp 2467 80
imp 2410 2468
imp 2469 80
imp 2470 80
imp 2079 2471
imp 2472 80
imp 2473 80
imp 2073 2474
imp 2475 80
imp 2476 80
imp 2389 2477
imp 2478 80
imp 2479 80
imp 2384 2480
imp 2481 80
imp 2482 80
imp 2380 2483
imp 2484 80
imp 2485 80
imp 2375 2486
imp 2487 80
imp 2488 80
all 2489
imp 2490 80
imp 2491 80
all 2492
imp 2493 80
imp 2494 80
all 2495
imp 2496 80
imp 2497 80
all 2498
imp 2499 80
imp 2500 80
all 2501
imp 2502 80
imp 2503 80
all 2504
imp 2505 80
imp 2506 80
all 2507
imp 2508 80
imp 2509 80
all 2510
imp 2511 80
imp 2321 2512
imp 2306 2513
imp 2291 2514
imp 2276 2515
imp 2261 2516
= 723 2084
imp 2518 80
all 2519
imp 2520 80
* 722 2143
s 2522
= 2006 2523
imp 2524 80
all 2525
imp 2526 80
* 1 2523
+ 2528 488
= 2007 2529
imp 2530 80
all 2531
imp 2532 80
imp 2533 80
imp 2527 2534
imp 2535 80
* 722 897
s 2537
= 1221 2538
imp 2539 80
all 2540
imp 2541 80
* 1 2538
+ 2543 216
= 968 2544
imp 2545 80
all 2546
imp 2547 80
imp 2548 80
imp 2542 2549
imp 2550 80
* 722 605
s 2552
= 160 2553
imp 2554 80
all 2555
imp 2556 80
* 1 2553
+ 2558 17
= 826 2559
imp 2560 80
all 2561
imp 2562 80
imp 2563 80
imp 2557 2564
imp 2565 80
* 722 610
s 2567
= 7 2568
imp 2569 80
all 2570
imp 2571 80
* 1 2568
+ 2573 5
= 617 2574
imp 2575 80
all 2576
imp 2577 80
imp 2578 80
imp 2572 2579
imp 2580 80
s 2111
= 160 2582
imp 2583 80
all 2584
imp 2585 80
v n39
* 5 2587
s 2588
+ 2589 1
= 2590 1988
imp 2591 80
all 2592
imp 2593 80
+ 1993 2588
= 118 2595
imp 2596 80
all 2597
imp 2598 80
imp 2599 80
imp 2594 2600
imp 2601 80
imp 283 2602
imp 2586 2603
all 2604
all 2605
s 1977
* 2607 5
s 2608
= 2006 2609
imp 2610 80
all 2611
imp 2612 80
* 1 2609
+ 2614 488
= 17 2615
imp 2616 80
all 2617
imp 2618 80
imp 2619 80
imp 2613 2620
imp 2621 80
imp 2622 80
imp 2606 2623
imp 2624 80
imp 2625 80
imp 1975 2626
imp 2627 80
imp 2628 80
all 2629
imp 2630 80
imp 2631 80
all 2632
imp 2633 80
v n33
= 2042 2635
imp 2636 80
imp 2040 2637
imp 2638 80
= 2053 2376
imp 2640 80
imp 2051 2641
imp 2642 80
+ 2635 2376
= 2060 2644
imp 2645 80
imp 411 2646
imp 2647 80
+ 605 542
s 2649
+ 2650 1
* 2009 2401
s 2652
= 2651 2653
imp 2654 80
all 2655
imp 2656 80
v n27
* 1 2653
+ 2659 2649
= 2658 2660
imp 2661 80
all 2662
imp 2663 80
imp 2664 80
imp 2657 2665
imp 2666 80
+ 617 497
s 2668
+ 2669 1
* 2009 2084
s 2671
= 2670 2672
imp 2673 80
all 2674
imp 2675 80
* 1 2672
+ 2677 2668
= 2091 2678
imp 2679 80
all 2680
imp 2681 80
imp 2682 80
imp 2676 2683
imp 2684 80
* 2009 2104
s 2686
= 2123 2687
imp 2688 80
all 2689
imp 2690 80
* 1 2687
+ 2692 2121
= 2111 2693
imp 2694 80
all 2695
imp 2696 80
imp 2697 80
imp 2691 2698
imp 2699 80
* 2009 2124
s 2701
= 2142 2702
imp 2703 80
all 2704
imp 2705 80
* 1 2702
+ 2707 2140
= 1976 2708
imp 2709 80
all 2710
imp 2711 80
imp 2712 80
imp 2706 2713
imp 2714 80
imp 2715 80
imp 2700 2716
imp 2717 80
imp 2718 80
imp 2685 2719
imp 2720 80
imp 2721 80
imp 2667 2722
imp 2723 80
imp 2724 80
imp 2079 2725
imp 2726 80
imp 2727 80
imp 2073 2728
imp 2729 80
imp 2730 80
imp 2648 2731
imp 2732 80
imp 2733 80
imp 2643 2734
imp 2735 80
imp 2736 80
imp 2639 2737
imp 2738 80
imp 2739 80
imp 2634 2740
imp 2741 80
imp 2742 80
all 2743
imp 2744 80
imp 2745 80
all 2746
imp 2747 80
imp 2748 80
all 2749
imp 2750 80
imp 2751 80
all 2752
imp 2753 80
imp 2754 80
all 2755
imp 2756 80
imp 2757 80
all 2758
imp 2759 80
imp 2760 80
all 2761
imp 2762 80
imp 2763 80
all 2764
imp 2765 80
imp 2581 2766
imp 2566 2767
imp 2551 2768
imp 2536 2769
imp 2521 2770
all 2771
= 740 2091
imp 2773 80
all 2774
imp 2775 80
+ 1803 1
* 739 2007
s 2778
= 2777 2779
imp 2780 80
all 2781
imp 2782 80
* 1 2779
+ 2784 497
= 2124 2785
imp 2786 80
all 2787
imp 2788 80
imp 2789 80
imp 2783 2790
imp 2791 80
* 739 968
s 2793
= 367 2794
imp 2795 80
all 2796
imp 2797 80
* 1 2794
+ 2799 103
= 2143 2800
imp 2801 80
all 2802
imp 2803 80
imp 2804 80
imp 2798 2805
imp 2806 80
* 739 826
s 2808
= 160 2809
imp 2810 80
all 2811
imp 2812 80
* 1 2809
+ 2814 17
= 897 2815
imp 2816 80
all 2817
imp 2818 80
imp 2819 80
imp 2813 2820
imp 2821 80
* 739 617
s 2823
= 7 2824
imp 2825 80
all 2826
imp 2827 80
* 1 2824
+ 2829 5
= 605 2830
imp 2831 80
all 2832
imp 2833 80
imp 2834 80
imp 2828 2835
imp 2836 80
s 2084
= 160 2838
imp 2839 80
all 2840
imp 2841 80
v n40
* 5 2843
s 2844
+ 2845 1
= 2846 1988
imp 2847 80
all 2848
imp 2849 80
+ 1993 2844
= 118 2851
imp 2852 80
all 2853
imp 2854 80
imp 2855 80
imp 2850 2856
imp 2857 80
imp 283 2858
imp 2842 2859
all 2860
all 2861
s 2322
* 2863 5
s 2864
= 2006 2865
imp 2866 80
all 2867
imp 2868 80
* 1 2865
+ 2870 488
= 17 2871
imp 2872 80
all 2873
imp 2874 80
imp 2875 80
imp 2869 2876
imp 2877 80
imp 2878 80
imp 2862 2879
imp 2880 80
imp 2881 80
imp 1975 2882
imp 2883 80
imp 2884 80
all 2885
imp 2886 80
imp 2887 80
all 2888
imp 2889 80
v n34
= 2042 2891
imp 2892 80
imp 2040 2893
imp 2894 80
= 2053 2635
imp 2896 80
imp 2051 2897
imp 2898 80
+ 2891 2635
= 2060 2900
imp 2901 80
imp 411 2902
imp 2903 80
+ 826 542
s 2905
+ 2906 1
* 2348 2658
s 2908
= 2907 2909
imp 2910 80
all 2911
imp 2912 80
v n28
* 1 2909
+ 2915 2905
= 2914 2916
imp 2917 80
all 2918
imp 2919 80
imp 2920 80
imp 2913 2921
imp 2922 80
* 2348 2091
s 2924
= 2103 2925
imp 2926 80
all 2927
imp 2928 80
* 1 2925
+ 2930 2101
= 2401 2931
imp 2932 80
all 2933
imp 2934 80
imp 2935 80
imp 2929 2936
imp 2937 80
* 2348 2111
s 2939
= 2123 2940
imp 2941 80
all 2942
imp 2943 80
* 1 2940
+ 2945 2121
= 2084 2946
imp 2947 80
all 2948
imp 2949 80
imp 2950 80
imp 2944 2951
imp 2952 80
* 2348 1976
s 2954
= 2142 2955
imp 2956 80
all 2957
imp 2958 80
* 1 2955
+ 2960 2140
= 2104 2961
imp 2962 80
all 2963
imp 2964 80
imp 2965 80
imp 2959 2966
imp 2967 80
imp 2968 80
imp 2953 2969
imp 2970 80
imp 2971 80
imp 2938 2972
imp 2973 80
imp 2974 80
imp 2923 2975
imp 2976 80
imp 2977 80
imp 2079 2978
imp 2979 80
imp 2980 80
imp 2073 2981
imp 2982 80
imp 2983 80
imp 2904 2984
imp 2985 80
imp 2986 80
imp 2899 2987
imp 2988 80
imp 2989 80
imp 2895 2990
imp 2991 80
imp 2992 80
imp 2890 2993
imp 2994 80
imp 2995 80
all 2996
imp 2997 80
imp 2998 80
all 2999
imp 3000 80
imp 3001 80
all 3002
imp 3003 80
imp 3004 80
all 3005
imp 3006 80
imp 3007 80
all 3008
imp 3009 80
imp 3010 80
all 3011
imp 3012 80
imp 3013 80
all 3014
imp 3015 80
imp 3016 80
all 3017
imp 3018 80
imp 2837 3019
imp 2822 3020
imp 2807 3021
imp 2792 3022
imp 2776 3023
all 3024
all 3025
= 756 2401
imp 3027 80
all 3028
imp 3029 80
* 689 2124
s 3031
= 215 3032
imp 3033 80
all 3034
imp 3035 80
* 1 3032
+ 3037 118
= 1976 3038
imp 3039 80
all 3040
imp 3041 80
imp 3042 80
imp 3036 3043
imp 3044 80
* 689 2143
s 3046
= 367 3047
imp 3048 80
all 3049
imp 3050 80
* 1 3047
+ 3052 103
= 2007 3053
imp 3054 80
all 3055
imp 3056 80
imp 3057 80
imp 3051 3058
imp 3059 80
* 689 897
s 3061
= 160 3062
imp 3063 80
all 3064
imp 3065 80
* 1 3062
+ 3067 17
= 968 3068
imp 3069 80
all 3070
imp 3071 80
imp 3072 80
imp 3066 3073
imp 3074 80
* 689 605
s 3076
= 7 3077
imp 3078 80
all 3079
imp 3080 80
* 1 3077
+ 3082 5
= 826 3083
imp 3084 80
all 3085
imp 3086 80
imp 3087 80
imp 3081 3088
imp 3089 80
s 2091
= 160 3091
imp 3092 80
all 3093
imp 3094 80
v n41
* 5 3096
s 3097
+ 3098 1
= 3099 1988
imp 3100 80
all 3101
imp 3102 80
+ 1993 3097
= 118 3104
imp 3105 80
all 3106
imp 3107 80
imp 3108 80
imp 3103 3109
imp 3110 80
imp 283 3111
imp 3095 3112
all 3113
all 3114
s 2582
* 3116 5
s 3117
= 2006 3118
imp 3119 80
all 3120
imp 3121 80
* 1 3118
+ 3123 488
= 17 3124
imp 3125 80
all 3126
imp 3127 80
imp 3128 80
imp 3122 3129
imp 3130 80
imp 3131 80
imp 3115 3132
imp 3133 80
imp 3134 80
imp 1975 3135
imp 3136 80
imp 3137 80
all 3138
imp 3139 80
imp 3140 80
all 3141
imp 3142 80
v n35
= 2042 3144
imp 3145 80
imp 2040 3146
imp 3147 80
= 2053 2891
imp 3149 80
imp 2051 3150
imp 3151 80
+ 3144 2891
= 2060 3153
imp 3154 80
imp 411 3155
imp 3156 80
* 2607 2914
s 3158
= 2082 3159
imp 3160 80
all 3161
imp 3162 80
v n29
* 1 3159
+ 3165 2080
= 3164 3166
imp 3167 80
all 3168
imp 3169 80
imp 3170 80
imp 3163 3171
imp 3172 80
* 2607 2401
s 3174
= 2103 3175
imp 3176 80
all 3177
imp 3178 80
* 1 3175
+ 3180 2101
= 2658 3181
imp 3182 80
all 3183
imp 3184 80
imp 3185 80
imp 3179 3186
imp 3187 80
* 2607 2084
s 3189
= 2123 3190
imp 3191 80
all 3192
imp 3193 80
* 1 3190
+ 3195 2121
= 2091 3196
imp 3197 80
all 3198
imp 3199 80
imp 3200 80
imp 3194 3201
imp 3202 80
* 2607 2104
s 3204
= 2142 3205
imp 3206 80
all 3207
imp 3208 80
* 1 3205
+ 3210 2140
= 2111 3211
imp 3212 80
all 3213
imp 3214 80
imp 3215 80
imp 3209 3216
imp 3217 80
imp 3218 80
imp 3203 3219
imp 3220 80
imp 3221 80
imp 3188 3222
imp 3223 80
imp 3224 80
imp 3173 3225
imp 3226 80
imp 3227 80
imp 2079 3228
imp 3229 80
imp 3230 80
imp 2073 3231
imp 3232 80
imp 3233 80
imp 3157 3234
imp 3235 80
imp 3236 80
imp 3152 3237
imp 3238 80
imp 3239 80
imp 3148 3240
imp 3241 80
imp 3242 80
imp 3143 3243
imp 3244 80
imp 3245 80
all 3246
imp 3247 80
imp 3248 80
all 3249
imp 3250 80
imp 3251 80
all 3252
imp 3253 80
imp 3254 80
all 3255
imp 3256 80
imp 3257 80
all 3258
imp 3259 80
imp 3260 80
all 3261
imp 3262 80
imp 3263 80
all 3264
imp 3265 80
imp 3266 80
all 3267
imp 3268 80
imp 3090 3269
imp 3075 3270
imp 3060 3271
imp 3045 3272
imp 3030 3273
all 3274
all 3275
all 3276
= 1221 2658
imp 3278 80
all 3279
imp 3280 80
* 217 1976
s 3282
= 215 3283
imp 3284 80
all 3285
imp 3286 80
* 1 3283
+ 3288 118
= 2104 3289
imp 3290 80
all 3291
imp 3292 80
imp 3293 80
imp 3287 3294
imp 3295 80
* 217 2007
s 3297
= 367 3298
imp 3299 80
all 3300
imp 3301 80
* 1 3298
+ 3303 103
= 2124 3304
imp 3305 80
all 3306
imp 3307 80
imp 3308 80
imp 3302 3309
imp 3310 80
* 217 968
s 3312
= 160 3313
imp 3314 80
all 3315
imp 3316 80
* 1 3313
+ 3318 17
= 2143 3319
imp 3320 80
all 3321
imp 3322 80
imp 3323 80
imp 3317 3324
imp 3325 80
* 217 826
s 3327
= 7 3328
imp 3329 80
all 3330
imp 3331 80
* 1 3328
+ 3333 5
= 897 3334
imp 3335 80
all 3336
imp 3337 80
imp 3338 80
imp 3332 3339
imp 3340 80
= 160 969
imp 3342 80
all 3343
imp 3344 80
v n42
* 5 3346
s 3347
+ 3348 1
= 3349 1988
imp 3350 80
all 3351
imp 3352 80
+ 1993 3347
= 118 3354
imp 3355 80
all 3356
imp 3357 80
imp 3358 80
imp 3353 3359
imp 3360 80
imp 283 3361
imp 3345 3362
all 3363
all 3364
s 827
* 3366 5
s 3367
= 2006 3368
imp 3369 80
all 3370
imp 3371 80
* 1 3368
+ 3373 488
= 17 3374
imp 3375 80
all 3376
imp 3377 80
imp 3378 80
imp 3372 3379
imp 3380 80
imp 3381 80
imp 3365 3382
imp 3383 80
imp 3384 80
imp 1975 3385
imp 3386 80
imp 3387 80
all 3388
imp 3389 80
imp 3390 80
all 3391
imp 3392 80
v n36
= 2042 3394
imp 3395 80
imp 2040 3396
imp 3397 80
= 2053 3144
imp 3399 80
imp 2051 3400
imp 3401 80
+ 3394 3144
= 2060 3403
imp 3404 80
imp 411 3405
imp 3406 80
s 689
* 3408 3164
s 3409
= 2082 3410
imp 3411 80
all 3412
imp 3413 80
* 1 3410
+ 3415 2080
= 2054 3416
imp 3417 80
all 3418
imp 3419 80
imp 3420 80
imp 3414 3421
imp 3422 80
* 3408 2658
s 3424
= 2103 3425
imp 3426 80
all 3427
imp 3428 80
* 1 3425
+ 3430 2101
= 2914 3431
imp 3432 80
all 3433
imp 3434 80
imp 3435 80
imp 3429 3436
imp 3437 80
* 3408 2091
s 3439
= 2123 3440
imp 3441 80
all 3442
imp 3443 80
* 1 3440
+ 3445 2121
= 2401 3446
imp 3447 80
all 3448
imp 3449 80
imp 3450 80
imp 3444 3451
imp 3452 80
* 3408 2111
s 3454
= 2142 3455
imp 3456 80
all 3457
imp 3458 80
* 1 3455
+ 3460 2140
= 2084 3461
imp 3462 80
all 3463
imp 3464 80
imp 3465 80
imp 3459 3466
imp 3467 80
imp 3468 80
imp 3453 3469
imp 3470 80
imp 3471 80
imp 3438 3472
imp 3473 80
imp 3474 80
imp 3423 3475
imp 3476 80
imp 3477 80
imp 2079 3478
imp 3479 80
imp 3480 80
imp 2073 3481
imp 3482 80
imp 3483 80
imp 3407 3484
imp 3485 80
imp 3486 80
imp 3402 3487
imp 3488 80
imp 3489 80
imp 3398 3490
imp 3491 80
imp 3492 80
imp 3393 3493
imp 3494 80
imp 3495 80
all 3496
imp 3497 80
imp 3498 80
all 3499
imp 3500 80
imp 3501 80
all 3502
imp 3503 80
imp 3504 80
all 3505
imp 3506 80
imp 3507 80
all 3508
imp 3509 80
imp 3510 80
all 3511
imp 3512 80
imp 3513 80
all 3514
imp 3515 80
imp 3516 80
all 3517
imp 3518 80
imp 3341 3519
imp 3326 3520
imp 3311 3521
imp 3296 3522
imp 3281 3523
all 3524
all 3525
all 3526
all 3527
spec 3528 542 1042
spec 3277 103 3529
spec 3026 17 3530
spec 2772 5 3531
spec 2517 1 3532
mp 2257 3533 1042
mp 2253 3534 1042
mp 2238 3535 1042
mp 2223 3536 1042
mp 1921 3537 1042
+ 542 497
+ 3539 216
= 488 3540
+ 570 488
= 497 3542
+ 627 549
+ 3544 497
= 542 3545
+ 634 627
+ 3547 542
= 549 3548
+ 818 549
= 627 3550
+ 888 627
= 634 3552
+ 605 617
+ 3554 634
= 610 3555
+ 826 605
+ 3557 610
= 617 3558
+ 1 826
+ 3560 617
= 605 3561
= 1 897
+ 898 1
= 3564 2086
imp 3565 80
all 3566
imp 3567 80
+ 2092 897
= 2091 3569
imp 3570 80
all 3571
imp 3572 80
imp 3573 80
imp 3568 3574
imp 3575 80
+ 969 1
= 3577 2396
imp 3578 80
all 3579
imp 3580 80
+ 2402 968
= 2401 3582
imp 3583 80
all 3584
imp 3585 80
imp 3586 80
imp 3581 3587
imp 3588 80
= 7 2396
imp 3590 80
all 3591
imp 3592 80
+ 2402 5
= 2401 3594
imp 3595 80
all 3596
imp 3597 80
imp 3598 80
imp 3593 3599
imp 3600 80
= 897 1
imp 3601 3602
imp 3589 3603
= 160 2653
imp 3605 80
all 3606
imp 3607 80
+ 2659 17
= 2658 3609
imp 3610 80
all 3611
imp 3612 80
imp 3613 80
imp 3608 3614
imp 3615 80
= 7 2653
imp 3617 80
all 3618
imp 3619 80
+ 2659 5
= 2658 3621
imp 3622 80
all 3623
imp 3624 80
imp 3625 80
imp 3620 3626
imp 3627 80
imp 3628 95
imp 3616 3629
all 3630
* 237 2658
s 3632
= 160 3633
imp 3634 80
all 3635
imp 3636 80
* 1 3633
+ 3638 17
= 2914 3639
imp 3640 80
all 3641
imp 3642 80
imp 3643 80
imp 3637 3644
imp 3645 80
= 7 3633
imp 3647 80
all 3648
imp 3649 80
+ 3638 5
= 2914 3651
imp 3652 80
all 3653
imp 3654 80
imp 3655 80
imp 3650 3656
imp 3657 80
imp 3658 95
imp 3646 3659
all 3660
all 3661
= 3164 305
imp 3663 80
all 3664
imp 3665 80
imp 3666 80
imp 303 3667
imp 3668 80
= 3164 317
imp 3670 80
all 3671
imp 3672 80
imp 3673 80
imp 316 3674
imp 3675 80
imp 3676 95
imp 3669 3677
all 3678
all 3679
all 3680
spec 330 2084 1042
spec 3681 2111 3682
spec 3662 898 3683
spec 3631 826 3684
spec 3604 2101 3685
mp 3576 3686 1042
mp 2100 3687 1042
refl 826
law 3689
subst 3563 826 2101 3688 3690
+ 2080 1
+ 3692 617
= 605 3693
= 1 826
= 896 2106
imp 3696 80
all 3697
imp 3698 80
+ 2112 826
= 2111 3700
imp 3701 80
all 3702
imp 3703 80
imp 3704 80
imp 3699 3705
imp 3706 80
= 3564 2415
imp 3708 80
all 3709
imp 3710 80
+ 2420 897
= 2084 3712
imp 3713 80
all 3714
imp 3715 80
imp 3716 80
imp 3711 3717
imp 3718 80
= 7 2415
imp 3720 80
all 3721
imp 3722 80
+ 2420 5
= 2084 3724
imp 3725 80
all 3726
imp 3727 80
imp 3728 80
imp 3723 3729
imp 3730 80
= 826 1
imp 3731 3732
imp 3719 3733
= 160 2672
imp 3735 80
all 3736
imp 3737 80
+ 2677 17
= 2091 3739
imp 3740 80
all 3741
imp 3742 80
imp 3743 80
imp 3738 3744
imp 3745 80
= 7 2672
imp 3747 80
all 3748
imp 3749 80
+ 2677 5
= 2091 3751
imp 3752 80
all 3753
imp 3754 80
imp 3755 80
imp 3750 3756
imp 3757 80
imp 3758 95
imp 3746 3759
all 3760
* 237 2091
s 3762
= 160 3763
imp 3764 80
all 3765
imp 3766 80
* 1 3763
+ 3768 17
= 2401 3769
imp 3770 80
all 3771
imp 3772 80
imp 3773 80
imp 3767 3774
imp 3775 80
= 7 3763
imp 3777 80
all 3778
imp 3779 80
+ 3768 5
= 2401 3781
imp 3782 80
all 3783
imp 3784 80
imp 3785 80
imp 3780 3786
imp 3787 80
imp 3788 95
imp 3776 3789
all 3790
all 3791
= 2658 305
imp 3793 80
all 3794
imp 3795 80
imp 3796 80
imp 303 3797
imp 3798 80
= 2658 317
imp 3800 80
all 3801
imp 3802 80
imp 3803 80
imp 316 3804
imp 3805 80
imp 3806 95
imp 3799 3807
all 3808
all 3809
all 3810
spec 330 2104 1042
spec 3811 1976 3812
spec 3792 898 3813
spec 3761 605 3814
spec 3734 2121 3815
mp 3707 3816 1042
mp 2120 3817 1042
refl 605
law 3819
subst 3695 605 2121 3818 3820
+ 2080 2101
+ 3822 617
= 1 3823
= 1 605
= 825 2126
imp 3826 80
all 3827
imp 3828 80
+ 2131 605
= 1976 3830
imp 3831 80
all 3832
imp 3833 80
imp 3834 80
imp 3829 3835
imp 3836 80
= 896 2433
imp 3838 80
all 3839
imp 3840 80
+ 2438 826
= 2104 3842
imp 3843 80
all 3844
imp 3845 80
imp 3846 80
imp 3841 3847
imp 3848 80
= 7 2433
imp 3850 80
all 3851
imp 3852 80
+ 2438 5
= 2104 3854
imp 3855 80
all 3856
imp 3857 80
imp 3858 80
imp 3853 3859
imp 3860 80
= 605 1
imp 3861 3862
imp 3849 3863
= 160 2687
imp 3865 80
all 3866
imp 3867 80
+ 2692 17
= 2111 3869
imp 3870 80
all 3871
imp 3872 80
imp 3873 80
imp 3868 3874
imp 3875 80
= 7 2687
imp 3877 80
all 3878
imp 3879 80
+ 2692 5
= 2111 3881
imp 3882 80
all 3883
imp 3884 80
imp 3885 80
imp 3880 3886
imp 3887 80
imp 3888 95
imp 3876 3889
all 3890
* 237 2111
s 3892
= 160 3893
imp 3894 80
all 3895
imp 3896 80
* 1 3893
+ 3898 17
= 2084 3899
imp 3900 80
all 3901
imp 3902 80
imp 3903 80
imp 3897 3904
imp 3905 80
= 7 3893
imp 3907 80
all 3908
imp 3909 80
+ 3898 5
= 2084 3911
imp 3912 80
all 3913
imp 3914 80
imp 3915 80
imp 3910 3916
imp 3917 80
imp 3918 95
imp 3906 3919
all 3920
all 3921
= 2091 305
imp 3923 80
all 3924
imp 3925 80
imp 3926 80
imp 303 3927
imp 3928 80
= 2091 317
imp 3930 80
all 3931
imp 3932 80
imp 3933 80
imp 316 3934
imp 3935 80
imp 3936 95
imp 3929 3937
all 3938
all 3939
all 3940
spec 330 2124 1042
spec 3941 2007 3942
spec 3922 898 3943
spec 3891 617 3944
spec 3864 2140 3945
mp 3837 3946 1042
mp 2139 3947 1042
refl 617
law 3949
subst 3825 617 2140 3948 3950
+ 3822 1
= 2121 3952
+ 542 118
= 1 617
= 756 2145
imp 3956 80
all 3957
imp 3958 80
+ 2150 617
= 2007 3960
imp 3961 80
all 3962
imp 3963 80
imp 3964 80
imp 3959 3965
imp 3966 80
= 825 2448
imp 3968 80
all 3969
imp 3970 80
+ 2453 605
= 2124 3972
imp 3973 80
all 3974
imp 3975 80
imp 3976 80
imp 3971 3977
imp 3978 80
= 7 2448
imp 3980 80
all 3981
imp 3982 80
+ 2453 5
= 2124 3984
imp 3985 80
all 3986
imp 3987 80
imp 3988 80
imp 3983 3989
imp 3990 80
= 617 1
imp 3991 3992
imp 3979 3993
= 160 2702
imp 3995 80
all 3996
imp 3997 80
+ 2707 17
= 1976 3999
imp 4000 80
all 4001
imp 4002 80
imp 4003 80
imp 3998 4004
imp 4005 80
= 7 2702
imp 4007 80
all 4008
imp 4009 80
+ 2707 5
= 1976 4011
imp 4012 80
all 4013
imp 4014 80
imp 4015 80
imp 4010 4016
imp 4017 80
imp 4018 95
imp 4006 4019
all 4020
* 237 1976
s 4022
= 160 4023
imp 4024 80
all 4025
imp 4026 80
* 1 4023
+ 4028 17
= 2104 4029
imp 4030 80
all 4031
imp 4032 80
imp 4033 80
imp 4027 4034
imp 4035 80
= 7 4023
imp 4037 80
all 4038
imp 4039 80
+ 4028 5
= 2104 4041
imp 4042 80
all 4043
imp 4044 80
imp 4045 80
imp 4040 4046
imp 4047 80
imp 4048 95
imp 4036 4049
all 4050
all 4051
= 2111 305
imp 4053 80
all 4054
imp 4055 80
imp 4056 80
imp 303 4057
imp 4058 80
= 2111 317
imp 4060 80
all 4061
imp 4062 80
imp 4063 80
imp 316 4064
imp 4065 80
imp 4066 95
imp 4059 4067
all 4068
all 4069
all 4070
spec 330 2143 1042
spec 4071 968 4072
spec 4052 898 4073
spec 4021 610 4074
spec 3994 3954 4075
mp 3967 4076 1042
mp 2158 4077 1042
refl 610
law 4079
subst 3955 610 3954 4078 4080
+ 1 488
+ 3822 2140
= 4082 4083
= 1 627
* 969 2143
s 4086
= 688 4087
imp 4088 80
all 4089
imp 4090 80
* 1 4087
+ 4092 549
= 2007 4093
imp 4094 80
all 4095
imp 4096 80
imp 4097 80
imp 4091 4098
imp 4099 80
* 969 2124
s 4101
= 706 4102
imp 4103 80
all 4104
imp 4105 80
* 1 4102
+ 4107 627
= 1976 4108
imp 4109 80
all 4110
imp 4111 80
imp 4112 80
imp 4106 4113
imp 4114 80
* 969 2104
s 4116
= 723 4117
imp 4118 80
all 4119
imp 4120 80
* 1 4117
+ 4122 634
= 2111 4123
imp 4124 80
all 4125
imp 4126 80
imp 4127 80
imp 4121 4128
imp 4129 80
* 969 2084
s 4131
= 740 4132
imp 4133 80
all 4134
imp 4135 80
* 1 4132
+ 4137 610
= 2091 4138
imp 4139 80
all 4140
imp 4141 80
imp 4142 80
imp 4136 4143
imp 4144 80
* 2393 2091
s 4146
= 756 4147
imp 4148 80
all 4149
imp 4150 80
* 1 4147
+ 4152 617
= 2401 4153
imp 4154 80
all 4155
imp 4156 80
imp 4157 80
imp 4151 4158
imp 4159 80
* 2393 2111
s 4161
= 740 4162
imp 4163 80
all 4164
imp 4165 80
* 1 4162
+ 4167 610
= 2084 4168
imp 4169 80
all 4170
imp 4171 80
imp 4172 80
imp 4166 4173
imp 4174 80
* 2393 1976
s 4176
= 723 4177
imp 4178 80
all 4179
imp 4180 80
* 1 4177
+ 4182 634
= 2104 4183
imp 4184 80
all 4185
imp 4186 80
imp 4187 80
imp 4181 4188
imp 4189 80
* 2393 2007
s 4191
= 7 4192
imp 4193 80
all 4194
imp 4195 80
* 1 4192
+ 4197 5
= 2124 4198
imp 4199 80
all 4200
imp 4201 80
imp 4202 80
imp 4196 4203
imp 4204 80
imp 4205 820
imp 4190 4206
imp 4175 4207
imp 4160 4208
* 2008 2401
s 4210
= 825 4211
imp 4212 80
all 4213
imp 4214 80
* 1 4211
+ 4216 605
= 2658 4217
imp 4218 80
all 4219
imp 4220 80
imp 4221 80
imp 4215 4222
imp 4223 80
* 2008 2084
s 4225
= 756 4226
imp 4227 80
all 4228
imp 4229 80
* 1 4226
+ 4231 617
= 2091 4232
imp 4233 80
all 4234
imp 4235 80
imp 4236 80
imp 4230 4237
imp 4238 80
* 2008 2104
s 4240
= 160 4241
imp 4242 80
all 4243
imp 4244 80
* 1 4241
+ 4246 17
= 2111 4247
imp 4248 80
all 4249
imp 4250 80
imp 4251 80
imp 4245 4252
imp 4253 80
* 2008 2124
s 4255
= 7 4256
imp 4257 80
all 4258
imp 4259 80
* 1 4256
+ 4261 5
= 1976 4262
imp 4263 80
all 4264
imp 4265 80
imp 4266 80
imp 4260 4267
imp 4268 80
imp 4269 890
imp 4254 4270
imp 4239 4271
imp 4224 4272
all 4273
* 2347 2658
s 4275
= 896 4276
imp 4277 80
all 4278
imp 4279 80
* 1 4276
+ 4281 826
= 2914 4282
imp 4283 80
all 4284
imp 4285 80
imp 4286 80
imp 4280 4287
imp 4288 80
* 2347 2091
s 4290
= 367 4291
imp 4292 80
all 4293
imp 4294 80
* 1 4291
+ 4296 103
= 2401 4297
imp 4298 80
all 4299
imp 4300 80
imp 4301 80
imp 4295 4302
imp 4303 80
* 2347 2111
s 4305
= 160 4306
imp 4307 80
all 4308
imp 4309 80
* 1 4306
+ 4311 17
= 2084 4312
imp 4313 80
all 4314
imp 4315 80
imp 4316 80
imp 4310 4317
imp 4318 80
* 2347 1976
s 4320
= 7 4321
imp 4322 80
all 4323
imp 4324 80
* 1 4321
+ 4326 5
= 2104 4327
imp 4328 80
all 4329
imp 4330 80
imp 4331 80
imp 4325 4332
imp 4333 80
imp 4334 961
imp 4319 4335
imp 4304 4336
imp 4289 4337
all 4338
all 4339
* 1977 2914
s 4341
= 215 4342
imp 4343 80
all 4344
imp 4345 80
* 1 4342
+ 4347 118
= 3164 4348
imp 4349 80
all 4350
imp 4351 80
imp 4352 80
imp 4346 4353
imp 4354 80
* 1977 2401
s 4356
= 367 4357
imp 4358 80
all 4359
imp 4360 80
* 1 4357
+ 4362 103
= 2658 4363
imp 4364 80
all 4365
imp 4366 80
imp 4367 80
imp 4361 4368
imp 4369 80
* 1977 2084
s 4371
= 160 4372
imp 4373 80
all 4374
imp 4375 80
* 1 4372
+ 4377 17
= 2091 4378
imp 4379 80
all 4380
imp 4381 80
imp 4382 80
imp 4376 4383
imp 4384 80
* 1977 2104
s 4386
= 7 4387
imp 4388 80
all 4389
imp 4390 80
* 1 4387
+ 4392 5
= 2111 4393
imp 4394 80
all 4395
imp 4396 80
imp 4397 80
imp 4391 4398
imp 4399 80
imp 4400 676
imp 4385 4401
imp 4370 4402
imp 4355 4403
all 4404
all 4405
all 4406
+ 968 1
= 4408 2054
imp 4409 80
all 4410
imp 4411 80
= 3577 2054
imp 4413 80
all 4414
imp 4415 80
= 4408 969
imp 4417 80
all 4418
imp 4419 80
+ 2143 1
= 4421 2393
imp 4422 80
all 4423
imp 4424 80
+ 2393 1
= 4426 5
imp 4427 80
all 4428
imp 4429 80
= 4421 5
imp 4431 80
all 4432
imp 4433 80
imp 4430 4434
imp 4425 4435
+ 2007 1
= 4437 17
imp 4438 80
all 4439
imp 4440 80
= 4437 5
imp 4442 80
all 4443
imp 4444 80
imp 99 4445
imp 4441 4446
all 4447
spec 116 897 1042
spec 4448 898 4449
spec 4436 3164 4450
spec 93 897 1042
mp 4420 4451 4452
mp 4416 4453 1042
mp 4412 1042 4454
spec 4407 634 4455
spec 4340 627 4456
spec 4274 549 4457
spec 4209 542 4458
mp 4145 4459 1042
mp 4130 4460 1042
mp 4115 4461 1042
mp 4100 4462 1042
refl 549
law 4464
subst 4085 549 3548 4463 4465
+ 3550 1
= 4467 4083
= 1 488
= 215 216
imp 4470 80
all 4471
imp 4472 80
* 118 542
+ 4474 103
= 4475 2376
imp 4476 80
imp 4473 4477
imp 4478 80
* 118 497
+ 4480 17
= 4481 2043
imp 4482 80
imp 371 4483
imp 4484 80
= 160 216
imp 4486 80
all 4487
imp 4488 80
* 118 488
+ 4490 5
= 4491 2385
imp 4492 80
imp 4489 4493
imp 4494 80
= 512 216
imp 4496 80
all 4497
imp 4498 80
imp 4499 182
+ 216 1
= 4501 510
imp 4502 80
all 4503
imp 4504 80
imp 4505 585
+ 3539 1
= 488 4507
imp 4506 4508
imp 4500 4509
imp 4495 4510
imp 4485 4511
imp 4479 4512
= 1221 488
imp 4514 80
all 4515
imp 4516 80
* 216 549
+ 4518 118
= 4519 2635
imp 4520 80
imp 4517 4521
imp 4522 80
= 215 488
imp 4524 80
all 4525
imp 4526 80
* 216 542
+ 4528 103
= 4529 2376
imp 4530 80
imp 4527 4531
imp 4532 80
= 160 488
imp 4534 80
all 4535
imp 4536 80
* 216 497
+ 4538 5
= 4539 2644
imp 4540 80
imp 4537 4541
imp 4542 80
s 517
+ 4544 1
= 4545 488
imp 4546 80
all 4547
imp 4548 80
imp 4549 182
+ 488 1
= 4551 517
imp 4552 80
all 4553
imp 4554 80
imp 4555 585
+ 570 1
= 497 4557
imp 4556 4558
imp 4550 4559
imp 4543 4560
imp 4533 4561
imp 4523 4562
all 4563
= 2006 497
imp 4565 80
all 4566
imp 4567 80
* 488 627
+ 4569 216
= 4570 2891
imp 4571 80
imp 4568 4572
imp 4573 80
* 488 549
+ 4575 17
= 4576 2635
imp 4577 80
imp 509 4578
imp 4579 80
= 160 497
imp 4581 80
all 4582
imp 4583 80
* 488 542
+ 4585 5
= 4586 2900
imp 4587 80
imp 4584 4588
imp 4589 80
+ 488 103
s 4591
+ 4592 1
= 4593 497
imp 4594 80
all 4595
imp 4596 80
imp 4597 182
= 520 4591
imp 4599 80
all 4600
imp 4601 80
imp 4602 585
+ 3544 1
= 542 4604
imp 4603 4605
imp 4598 4606
imp 4590 4607
imp 4580 4608
imp 4574 4609
all 4610
all 4611
* 497 634
+ 4613 103
= 4614 3144
imp 4615 80
imp 546 4616
imp 4617 80
* 497 627
+ 4619 17
= 4620 2891
imp 4621 80
imp 557 4622
imp 4623 80
* 497 549
+ 4625 5
= 4626 3153
imp 4627 80
imp 567 4628
imp 4629 80
+ 3547 1
= 549 4631
imp 586 4632
imp 579 4633
imp 4630 4634
imp 4624 4635
imp 4618 4636
all 4637
all 4638
all 4639
= 215 549
imp 4641 80
all 4642
imp 4643 80
* 542 610
+ 4645 103
= 4646 3394
imp 4647 80
imp 4644 4648
imp 4649 80
= 367 549
imp 4651 80
all 4652
imp 4653 80
* 542 634
+ 4655 17
= 4656 3144
imp 4657 80
imp 4654 4658
imp 4659 80
= 160 549
imp 4661 80
all 4662
imp 4663 80
* 542 118
+ 4665 5
= 4666 3403
imp 4667 80
imp 4664 4668
imp 4669 80
= 512 549
imp 4671 80
all 4672
imp 4673 80
imp 4674 182
+ 549 1
= 4676 510
imp 4677 80
all 4678
imp 4679 80
imp 4680 585
= 118 819
imp 4681 4682
imp 4675 4683
imp 4670 4684
imp 4660 4685
imp 4650 4686
all 4687
all 4688
all 4689
all 4690
= 215 627
imp 4692 80
all 4693
imp 4694 80
* 549 617
+ 4696 103
= 4697 1982
imp 4698 80
imp 4695 4699
imp 4700 80
= 367 627
imp 4702 80
all 4703
imp 4704 80
* 549 216
+ 4706 17
= 4707 3394
imp 4708 80
imp 4705 4709
imp 4710 80
= 160 627
imp 4712 80
all 4713
imp 4714 80
* 549 118
+ 4716 5
+ 1982 3394
= 4717 4718
imp 4719 80
imp 4715 4720
imp 4721 80
= 512 627
imp 4723 80
all 4724
imp 4725 80
imp 4726 182
+ 627 1
= 4728 510
imp 4729 80
all 4730
imp 4731 80
imp 4732 585
+ 617 216
+ 4734 1
= 118 4735
imp 4733 4736
imp 4727 4737
imp 4722 4738
imp 4711 4739
imp 4701 4740
all 4741
all 4742
all 4743
all 4744
all 4745
= 215 634
imp 4747 80
all 4748
imp 4749 80
* 627 488
+ 4751 103
= 4752 2327
imp 4753 80
imp 4750 4754
imp 4755 80
= 367 634
imp 4757 80
all 4758
imp 4759 80
* 627 216
+ 4761 17
= 4762 1982
imp 4763 80
imp 4760 4764
imp 4765 80
= 160 634
imp 4767 80
all 4768
imp 4769 80
* 627 118
+ 4771 5
+ 2327 1982
= 4772 4773
imp 4774 80
imp 4770 4775
imp 4776 80
= 512 634
imp 4778 80
all 4779
imp 4780 80
imp 4781 182
+ 634 1
= 4783 510
imp 4784 80
all 4785
imp 4786 80
imp 4787 585
imp 4788 589
imp 4782 4789
imp 4777 4790
imp 4766 4791
imp 4756 4792
all 4793
all 4794
all 4795
all 4796
all 4797
all 4798
= 548 2587
imp 4800 80
imp 546 4801
imp 4802 80
= 559 2327
imp 4804 80
imp 557 4805
imp 4806 80
+ 2587 2327
= 569 4808
imp 4809 80
imp 567 4810
imp 4811 80
imp 4812 591
imp 4807 4813
imp 4803 4814
all 4815
all 4816
all 4817
all 4818
all 4819
all 4820
all 4821
= 548 2843
imp 4823 80
imp 546 4824
imp 4825 80
+ 2843 542
= 569 4827
imp 4828 80
imp 567 4829
imp 4830 80
imp 4831 591
imp 563 4832
imp 4826 4833
all 4834
all 4835
all 4836
all 4837
all 4838
all 4839
all 4840
all 4841
spec 603 2043 1042
spec 4842 2054 4843
spec 4822 103 4844
spec 4799 497 4845
spec 4746 488 4846
spec 4691 216 4847
spec 4640 17 4848
spec 4612 5 4849
spec 4564 1 4850
spec 4513 118 4851
mp 2047 4852 1042
mp 2058 4853 1042
mp 2065 4854 1042
mp 2073 4855 1042
mp 2079 4856 1042
refl 216
law 4858
subst 4469 216 1957 4857 4859
+ 3550 3540
= 4861 1
+ 627 634
+ 542 4863
+ 497 4864
+ 488 4865
+ 118 4866
+ 2101 2121
+ 4868 3954
= 1 4083
= 4083 1
+ 497 4863
+ 488 4872
+ 118 542
+ 4873 4874
+ 634 610
+ 542 4876
+ 497 4877
+ 216 549
+ 4878 4879
= 4880 1
+ 118 4865
+ 488 4882
+ 497 4501
+ 216 520
= 4884 4885
+ 542 8
+ 5 580
= 4887 4888
all 4889
spec 34 488 1042
spec 4890 118 4891
spec 4886 4865 4892
+ 4872 4874
+ 488 4894
+ 4877 4879
+ 497 4896
= 4897 520
= 4896 1
+ 118 4864
+ 497 4900
+ 542 4501
+ 216 580
= 4902 4903
+ 549 8
+ 5 4676
= 4905 4906
all 4907
spec 34 497 1042
spec 4908 118 4909
spec 4904 4864 4910
+ 4863 4874
+ 497 4912
+ 4876 4879
+ 542 4914
= 4915 580
= 4914 1
+ 542 634
+ 118 4918
+ 627 4919
+ 549 610
+ 216 4921
+ 634 4922
= 4923 1
+ 627 4918
+ 118 4925
+ 634 4921
+ 216 4927
= 4928 4501
+ 634 4676
+ 549 4783
= 4930 4931
+ 610 8
+ 610 1
+ 5 4934
= 4933 4935
all 4936
spec 34 627 1042
spec 4937 542 4938
spec 4932 634 4939
refl 4926
law 4941
subst 4929 4925 4864 4940 4942
+ 634 4501
+ 216 4783
= 4944 4945
spec 4937 118 4938
spec 4946 4918 4947
subst 4924 4926 4900 4943 4948
+ 634 4874
+ 627 4950
+ 610 4879
+ 634 4952
= 4953 4783
= 4952 1
+ 634 542
+ 118 4956
+ 610 549
+ 216 4958
= 4959 4501
+ 1 610
= 4934 4961
spec 15 634 1042
spec 4962 542 4963
refl 4957
law 4965
subst 4960 4956 4918 4964 4966
+ 610 4501
+ 216 4934
= 4968 4969
+ 617 8
+ 5 1037
= 4971 4972
all 4973
spec 34 634 1042
spec 4974 118 4975
spec 4970 542 4976
subst 4955 4957 4919 4967 4977
refl 4951
law 4979
subst 4954 4950 4919 4978 4980
+ 4876 1
+ 634 4934
= 4982 4983
+ 610 5
+ 4985 1
= 4986 4933
all 4987
spec 23 627 1042
spec 4988 634 4989
spec 4984 4874 4990
subst 4917 4951 4920 4981 4991
subst 4917 4920 4900 4949 4992
refl 4913
law 4994
subst 4916 4912 4900 4993 4995
+ 4877 1
+ 542 4982
= 4997 4998
+ 549 5
+ 5000 1
= 5001 4905
all 5002
spec 23 497 1042
spec 5003 4863 5004
spec 4999 4874 5005
subst 4899 4913 4901 4996 5006
subst 4899 4901 4882 4911 5007
refl 4895
law 5009
subst 4898 4894 4882 5008 5010
+ 4878 1
+ 497 4997
= 5012 5013
+ 542 5
+ 5015 1
= 5016 4887
all 5017
spec 23 488 1042
spec 5018 4872 5019
spec 5014 4874 5020
subst 4881 4895 4883 5011 5021
subst 4881 4883 4867 4893 5022
+ 4873 3954
+ 4878 2140
= 5025 5012
+ 1 549
= 4676 5027
spec 15 542 1042
spec 5028 118 5029
refl 5024
law 5031
subst 5026 3954 4874 5030 5032
+ 1 2140
= 4083 5034
= 3822 1
+ 497 634
+ 488 627
+ 5037 5038
+ 542 610
+ 5040 5037
= 5041 1
+ 488 4863
+ 497 5043
+ 542 520
+ 497 580
= 5045 5046
spec 4908 488 4909
spec 5047 4863 5048
+ 634 5038
+ 497 5050
+ 610 5037
+ 542 5052
= 5053 580
= 5052 1
+ 488 3547
+ 497 818
= 5057 520
spec 4962 627 4963
refl 5056
law 5060
subst 5058 3547 4863 5059 5061
+ 610 520
+ 497 4934
= 5063 5064
spec 4974 488 4975
spec 5065 627 5066
subst 5055 5056 5043 5062 5067
refl 5051
law 5069
subst 5054 5050 5043 5068 5070
+ 5040 1
+ 542 4934
= 5072 5073
spec 5003 634 5004
spec 5074 5038 5075
subst 5042 5051 5044 5071 5076
subst 5042 5044 4873 5049 5077
+ 5037 2121
+ 5040 2101
= 5080 5072
+ 1 634
= 4783 5082
spec 15 627 1042
spec 5083 488 5084
refl 5079
law 5086
subst 5081 2121 5038 5085 5087
+ 1 2101
= 3822 5089
spec 4962 497 4963
refl 4868
law 5092
subst 5090 2101 5037 5091 5093
subst 5036 5079 5039 5088 5094
subst 5036 5039 4873 5078 5095
refl 4869
law 5097
subst 5035 4868 4873 5096 5098
subst 4871 5024 4875 5033 5099
subst 4871 4875 4867 5023 5100
subst 4870 4869 4867 5101 5098
+ 488 497
+ 118 5103
+ 4864 5104
+ 549 4876
+ 497 542
+ 216 5107
+ 5106 5108
= 5109 1
+ 118 4873
+ 542 5111
+ 216 4878
+ 549 5113
= 5114 1
+ 542 4873
+ 118 5116
+ 549 4878
+ 216 5118
= 5119 4501
= 5118 1
+ 542 4872
+ 488 5122
+ 549 4877
+ 497 5124
= 5125 520
+ 549 580
+ 542 4676
= 5127 5128
+ 627 8
+ 5 4728
= 5130 5131
all 5132
spec 34 542 1042
spec 5133 497 5134
spec 5129 4863 5135
refl 5123
law 5137
subst 5126 5122 4865 5136 5138
+ 549 520
+ 497 4676
= 5140 5141
spec 5133 488 5134
spec 5142 4872 5143
subst 5121 5123 4866 5139 5144
refl 5117
law 5146
subst 5120 5116 4866 5145 5147
+ 549 4501
+ 216 4676
= 5149 5150
spec 5133 118 5134
spec 5151 4873 5152
subst 5115 5117 4867 5148 5153
+ 4863 5104
+ 542 5155
+ 4876 5108
+ 549 5157
= 5158 4676
= 5157 1
+ 488 5037
+ 118 5161
+ 627 5162
+ 497 5040
+ 216 5164
+ 634 5165
= 5166 1
+ 627 5161
+ 118 5168
+ 634 5164
+ 216 5170
= 5171 4501
= 5170 1
+ 627 5037
+ 488 5174
+ 634 5040
+ 497 5176
= 5177 520
+ 634 580
+ 542 4783
= 5179 5180
spec 4937 497 4938
spec 5181 634 5182
refl 5175
law 5184
subst 5178 5174 4872 5183 5185
+ 634 520
+ 497 4783
= 5187 5188
spec 4937 488 4938
spec 5189 5037 5190
subst 5173 5175 4873 5186 5191
refl 5169
law 5193
subst 5172 5168 4873 5192 5194
spec 4946 5161 4947
subst 5167 5169 5111 5195 5196
+ 634 5104
+ 627 5198
+ 610 5108
+ 634 5200
= 5201 4783
= 5200 1
+ 634 5103
+ 118 5204
+ 610 5107
+ 216 5206
= 5207 4501
= 5206 1
+ 488 2101
+ 497 2080
= 5211 520
refl 5210
law 5213
subst 5212 2101 5037 5091 5214
spec 5065 497 5066
subst 5209 5210 5161 5215 5216
refl 5205
law 5218
subst 5208 5204 5161 5217 5219
spec 4970 5103 4976
subst 5203 5205 5162 5220 5221
refl 5199
law 5223
subst 5202 5198 5162 5222 5224
spec 4984 5104 4990
subst 5160 5199 5163 5225 5226
subst 5160 5163 5111 5197 5227
refl 5156
law 5229
subst 5159 5155 5111 5228 5230
+ 5106 1
+ 549 4982
= 5232 5233
+ 627 5
+ 5235 1
= 5236 5130
all 5237
spec 23 542 1042
spec 5238 4863 5239
spec 5234 5104 5240
subst 5110 5156 5112 5231 5241
subst 5110 5112 4867 5154 5242
+ 4864 1957
+ 5106 3540
= 5245 5232
= 3540 1
+ 5103 118
+ 5107 216
= 5249 1
+ 118 497
+ 488 5251
spec 4886 497 4892
+ 497 118
+ 488 5254
+ 542 216
+ 497 5256
= 5257 520
+ 1 542
= 580 5259
spec 15 497 1042
spec 5260 118 5261
refl 5255
law 5263
subst 5258 5254 5251 5262 5264
+ 5107 1
= 5266 5046
spec 5018 497 5019
spec 5267 118 5268
subst 5250 5255 5252 5265 5269
subst 5250 5252 5104 5253 5270
+ 1 216
= 3540 5272
spec 5260 488 5261
refl 1957
law 5275
subst 5273 1956 5103 5274 5276
subst 5247 5248 5104 5271 5277
refl 5244
law 5279
subst 5246 1957 5104 5278 5280
+ 1 3540
= 4861 5282
= 3550 1
+ 4863 542
+ 4876 549
= 5286 1
+ 627 4956
+ 634 4958
= 5289 4783
refl 5288
law 5291
subst 5290 4956 4918 4964 5292
spec 4984 542 4990
subst 5287 5288 4925 5293 5294
subst 5287 4925 4864 4940 5295
= 3550 5027
refl 3548
law 5298
subst 5297 3547 4863 5059 5299
subst 5284 5285 4864 5296 5300
+ 3548 1957
refl 5302
law 5303
subst 5283 3548 4864 5301 5304
subst 4862 5244 5105 5281 5305
subst 4862 5105 4867 5243 5306
subst 4862 4867 4869 5102 5307
subst 4468 1957 216 4860 5308
subst 4084 3548 549 4466 5309
subst 3953 3954 610 4081 5310
subst 3824 2140 617 3951 5311
subst 3694 2121 605 3821 5312
subst 3562 2101 826 3691 5313
intro 5314
mp 2158 1042 1042
intro 5316
intro 5317
mp 2160 1042 5318
intro 5319
dne 5320
mp 2158 5315 5321
intro 5322
mp 2139 1042 1042
intro 5324
intro 5325
mp 2160 1042 5326
intro 5327
dne 5328
mp 2139 5323 5329
intro 5330
mp 2161 1042 1042
intro 5332
intro 5333
mp 2163 1042 5334
intro 5335
dne 5336
mp 2161 5331 5337
intro 5338
mp 2120 1042 1042
intro 5340
intro 5341
mp 2163 1042 5342
intro 5343
dne 5344
mp 2120 5339 5345
intro 5346
mp 2164 1042 1042
intro 5348
intro 5349
mp 2166 1042 5350
intro 5351
dne 5352
mp 2164 5347 5353
intro 5354
mp 2100 1042 1042
intro 5356
intro 5357
mp 2166 1042 5358
intro 5359
dne 5360
mp 2100 5355 5361
intro 5362
mp 2167 1042 1042
intro 5364
intro 5365
mp 2169 1042 5366
intro 5367
dne 5368
mp 2167 5363 5369
intro 5370
mp 2079 1042 1042
intro 5372
intro 5373
mp 2169 1042 5374
intro 5375
dne 5376
mp 2079 5371 5377
intro 5378
mp 2170 1042 1042
intro 5380
intro 5381
mp 2172 1042 5382
intro 5383
dne 5384
mp 2170 5379 5385
intro 5386
mp 2073 1042 1042
intro 5388
intro 5389
mp 2172 1042 5390
intro 5391
dne 5392
mp 2073 5387 5393
intro 5394
mp 2173 1042 1042
intro 5396
intro 5397
mp 2175 1042 5398
intro 5399
dne 5400
mp 2173 5395 5401
intro 5402
mp 2065 1042 1042
intro 5404
intro 5405
mp 2175 1042 5406
intro 5407
dne 5408
mp 2065 5403 5409
intro 5410
mp 2176 1042 1042
intro 5412
intro 5413
mp 2178 1042 5414
intro 5415
dne 5416
mp 2176 5411 5417
intro 5418
mp 2058 1042 1042
intro 5420
intro 5421
mp 2178 1042 5422
intro 5423
dne 5424
mp 2058 5419 5425
intro 5426
mp 2179 1042 1042
intro 5428
intro 5429
mp 2181 1042 5430
intro 5431
dne 5432
mp 2179 5427 5433
intro 5434
mp 2047 1042 1042
intro 5436
intro 5437
mp 2181 1042 5438
intro 5439
dne 5440
mp 2047 5435 5441
intro 5442
mp 2182 1042 1042
intro 5444
intro 5445
mp 2184 1042 5446
intro 5447
dne 5448
mp 2182 5443 5449
intro 5450
mp 2036 1042 1042
intro 5452
intro 5453
mp 2184 1042 5454
intro 5455
dne 5456
mp 2036 5451 5457
intro 5458
mp 2185 5459 1042
mp 3559 1042 5460
intro 5461
gen 5462
mp 2187 1042 5463
intro 5464
dne 5465
mp 3556 1042 5466
intro 5467
gen 5468
mp 2190 1042 5469
intro 5470
dne 5471
mp 3553 1042 5472
intro 5473
gen 5474
mp 2193 1042 5475
intro 5476
dne 5477
mp 3551 1042 5478
intro 5479
gen 5480
mp 2196 1042 5481
intro 5482
dne 5483
mp 3549 1042 5484
intro 5485
gen 5486
mp 2199 1042 5487
intro 5488
dne 5489
mp 3546 1042 5490
intro 5491
gen 5492
mp 2202 1042 5493
intro 5494
dne 5495
mp 3543 1042 5496
intro 5497
gen 5498
mp 2205 1042 5499
intro 5500
dne 5501
mp 3541 1042 5502
intro 5503
gen 5504
mp 2208 3538 5505
intro 5506
dne 5507
mp 1958 1042 5508
intro 5509
gen 5510
mp 1923 1955 5511
intro 5512
dne 5513
mp 1906 1042 5514
intro 5515
gen 5516
mp 1872 1904 5517
intro 5518
dne 5519
mp 1854 1042 5520
intro 5521
gen 5522
mp 1820 1852 5523
intro 5524
dne 5525
mp 1802 1042 5526
intro 5527
gen 5528
mp 1768 1800 5529
intro 5530
dne 5531
intro 5532
intro 5533
intro 5534
intro 5535
gen 5536
gen 5537
gen 5538
gen 5539
intro 5540
intro 5541
gen 5542
mp 1130 1750 5543
mp 686 1054 5544
intro 5545
intro 5546
intro 5547
intro 5548
intro 5549
intro 5550
intro 5551
intro 5552
intro 5553
gen 5554
gen 5555
gen 5556
gen 5557
gen 5558
gen 5559
gen 5560
gen 5561
gen 5562
gen 5563
gen 5564
gen 5565
gen 5566
gen 5567
gen 5568
gen 5569
intro 5570
+ 548 559
= 569 5572
= 118 587
imp 578 5574
+ 587 51
= 118 5576
imp 584 5577
imp 5578 80
imp 5575 5579
imp 5580 80
imp 584 80
= 216 1
+ 1956 1
= 1956 5584
= 4676 5
imp 5586 80
all 5587
imp 5588 80
imp 5589 80
= 7 549
imp 5591 80
all 5592
imp 5593 80
imp 5590 5594
spec 212 497 1042
spec 5595 674 5596
mp 5582 5597 1042
mp 578 1042 5598
subst 1608 1 0 5599 1723
= 1956 1
+ 216 488
+ 587 0
+ 1956 0
= 1 5604
= 5604 1
+ 5602 0
add0 5602
law 5608
= 5604 1730
+ 1 497
= 520 5611
spec 15 488 1042
spec 5612 216 5613
refl 5603
law 5615
subst 5610 587 5602 5614 5616
subst 5606 5607 5602 5609 5617
subst 5605 5603 5602 5618 5616
subst 5601 5602 5603 5619 5614
subst 5585 0 1 5600 5620
subst 5583 587 588 5621 5599
mp 589 1042 5622
intro 5623
+ 1956 51
= 5625 5584
mp 584 1042 1042
subst 1608 1 51 5627 1723
refl 5576
law 5629
subst 5626 51 1 5628 5630
subst 5583 5576 588 5631 5627
mp 589 1042 5632
intro 5633
mp 5582 5624 5634
intro 5635
dne 5636
intro 5637
mp 5578 1042 1042
intro 5639
intro 5640
mp 5580 1042 5641
intro 5642
dne 5643
mp 5578 5638 5644
intro 5645
mp 5575 1042 1042
intro 5647
intro 5648
mp 5580 1042 5649
intro 5650
dne 5651
mp 5575 5646 5652
intro 5653
* 542 216
+ 5655 1
* 542 497
+ 5657 118
* 542 488
+ 5659 103
+ 5658 5660
= 5656 5661
= 1221 549
imp 5663 80
all 5664
imp 5665 80
= 4545 549
imp 5667 80
all 5668
imp 5669 80
= 216 1956
imp 5670 5671
= 4676 517
imp 5673 80
all 5674
imp 5675 80
= 216 5625
imp 5676 5677
imp 5678 80
imp 5672 5679
imp 5680 80
imp 4644 5681
imp 5666 5682
imp 5594 5683
imp 5662 5684
* 549 5
+ 5686 1
* 549 542
+ 5688 216
* 549 497
+ 5690 118
+ 5689 5691
= 5687 5692
= 7 627
imp 5694 80
all 5695
imp 5696 80
= 2006 627
imp 5698 80
all 5699
imp 5700 80
= 1221 627
imp 5702 80
all 5703
imp 5704 80
s 587
+ 5706 1
= 5707 627
imp 5708 80
all 5709
imp 5710 80
= 5 3539
imp 5711 5712
= 4728 587
imp 5714 80
all 5715
imp 5716 80
+ 3539 51
= 5 5718
imp 5717 5719
imp 5720 80
imp 5713 5721
imp 5722 80
imp 5705 5723
imp 5701 5724
imp 5697 5725
imp 5693 5726
all 5727
* 627 5
+ 5729 1
* 627 549
+ 5731 488
* 627 542
+ 5733 17
+ 5732 5734
= 5730 5735
= 7 634
imp 5737 80
all 5738
imp 5739 80
= 2777 634
imp 5741 80
all 5742
imp 5743 80
+ 497 103
s 5745
+ 5746 1
= 5747 634
imp 5748 80
all 5749
imp 5750 80
= 5 570
imp 5751 5752
= 4783 5745
imp 5754 80
all 5755
imp 5756 80
+ 570 51
= 5 5758
imp 5757 5759
imp 5760 80
imp 5753 5761
imp 5762 80
imp 4760 5763
imp 5744 5764
imp 5740 5765
imp 5736 5766
all 5767
all 5768
* 634 5
+ 5770 1
* 634 627
+ 5772 103
* 634 549
+ 5774 17
+ 5773 5775
= 5771 5776
= 7 610
imp 5778 80
all 5779
imp 5780 80
= 215 610
imp 5782 80
all 5783
imp 5784 80
= 367 610
imp 5786 80
all 5787
imp 5788 80
= 512 610
imp 5790 80
all 5791
imp 5792 80
= 5 3544
imp 5793 5794
= 4934 510
imp 5796 80
all 5797
imp 5798 80
+ 3544 51
= 5 5800
imp 5799 5801
imp 5802 80
imp 5795 5803
imp 5804 80
imp 5789 5805
imp 5785 5806
imp 5781 5807
imp 5777 5808
all 5809
all 5810
all 5811
* 610 5
+ 5813 1
* 610 634
+ 5815 103
* 610 118
+ 5817 17
+ 5816 5818
= 5814 5819
= 7 617
imp 5821 80
all 5822
imp 5823 80
= 215 617
imp 5825 80
all 5826
imp 5827 80
= 367 617
imp 5829 80
all 5830
imp 5831 80
= 512 617
imp 5833 80
all 5834
imp 5835 80
+ 634 118
= 5 5837
imp 5836 5838
= 1037 510
imp 5840 80
all 5841
imp 5842 80
+ 5837 51
= 5 5844
imp 5843 5845
imp 5846 80
imp 5839 5847
imp 5848 80
imp 5832 5849
imp 5828 5850
imp 5824 5851
imp 5820 5852
all 5853
all 5854
all 5855
all 5856
* 617 5
+ 5858 1
* 617 216
+ 5860 103
* 617 118
+ 5862 17
+ 5861 5863
= 5859 5864
= 215 605
imp 5866 80
all 5867
imp 5868 80
= 367 605
imp 5870 80
all 5871
imp 5872 80
= 512 605
imp 5874 80
all 5875
imp 5876 80
imp 5877 518
+ 605 1
= 5879 510
imp 5880 80
all 5881
imp 5882 80
imp 5883 526
imp 5884 80
imp 5878 5885
imp 5886 80
imp 5873 5887
imp 5869 5888
imp 1058 5889
imp 5865 5890
all 5891
all 5892
all 5893
all 5894
all 5895
spec 540 497 1042
spec 5896 488 5897
spec 5857 216 5898
spec 5812 103 5899
spec 5769 17 5900
spec 5728 118 5901
spec 5685 5 5902
mp 5573 5903 1042
mp 567 5904 1042
mp 546 5905 1042
mp 557 5906 1042
mp 5581 5654 5907
intro 5908
+ 5655 17
= 5910 1
= 3544 1
+ 548 542
+ 5658 549
+ 5658 1
= 5914 5915
= 1 5660
refl 559
law 5918
subst 5917 559 542 1042 5919
refl 5913
law 5921
subst 5916 542 559 5920 5922
= 3544 5027
= 1 5658
refl 548
law 5926
subst 5925 548 549 1042 5927
refl 570
law 5929
subst 5924 549 548 5928 5930
subst 5912 5913 5572 5923 5931
subst 5911 570 5572 5932 1042
mp 5573 5909 5933
intro 5934
mp 571 1042 1042
intro 5936
intro 5937
mp 573 1042 5938
intro 5939
dne 5940
mp 571 5935 5941
intro 5942
mp 567 1042 1042
intro 5944
intro 5945
mp 573 1042 5946
intro 5947
dne 5948
mp 567 5943 5949
intro 5950
mp 574 5951 1042
intro 5952
mp 560 1042 1042
intro 5954
intro 5955
mp 562 1042 5956
intro 5957
dne 5958
mp 560 5953 5959
intro 5960
mp 557 1042 1042
intro 5962
intro 5963
mp 562 1042 5964
intro 5965
dne 5966
mp 557 5961 5967
intro 5968
mp 563 5969 1042
intro 5970
mp 550 1042 1042
intro 5972
intro 5973
mp 552 1042 5974
intro 5975
dne 5976
mp 550 5971 5977
intro 5978
mp 546 1042 1042
intro 5980
intro 5981
mp 552 1042 5982
intro 5983
dne 5984
mp 546 5979 5985
intro 5986
mp 553 5987 1042
intro 5988
intro 5989
intro 5990
intro 5991
intro 5992
gen 5993
gen 5994
gen 5995
gen 5996
gen 5997
gen 5998
gen 5999
gen 6000
gen 6001
gen 6002
mp 604 5571 6003
intro 6004
= 488 0
= 517 0
imp 6006 6007
= 332 497
imp 6009 80
all 6010
imp 6011 80
= 7 542
imp 6013 80
all 6014
imp 6015 80
* 497 587
+ 6017 1
+ 547 118
+ 558 103
+ 6019 6020
= 6018 6021
imp 6022 80
imp 6016 6023
imp 6024 80
imp 6025 80
all 6026
imp 6027 80
imp 6012 6028
imp 6029 80
imp 6008 6030
imp 6031 80
imp 6006 402
* 497 17
+ 6034 1
= 6035 6021
imp 6036 80
imp 6016 6037
imp 6038 80
imp 6039 80
all 6040
imp 6041 80
imp 6012 6042
imp 6043 80
imp 6033 6044
imp 6045 80
= 497 0
imp 6047 401
= 332 542
imp 6049 80
all 6050
imp 6051 80
* 542 103
+ 6053 1
+ 5657 216
+ 5659 118
+ 6055 6056
= 6054 6057
imp 6058 80
imp 5594 6059
imp 6060 80
imp 6061 80
all 6062
imp 6063 80
imp 6052 6064
imp 6065 80
imp 6048 6066
imp 6067 80
imp 6047 182
* 542 5
+ 6070 1
= 6071 6057
imp 6072 80
imp 5594 6073
imp 6074 80
imp 6075 80
all 6076
imp 6077 80
imp 6052 6078
imp 6079 80
imp 6069 6080
imp 6081 80
imp 6082 389
imp 6068 6083
= 542 0
imp 6085 402
= 332 549
imp 6087 80
all 6088
imp 6089 80
* 549 17
+ 6091 1
+ 5688 488
+ 5690 216
+ 6093 6094
= 6092 6095
imp 6096 80
imp 5697 6097
imp 6098 80
imp 6099 80
all 6100
imp 6101 80
imp 6090 6102
imp 6103 80
imp 6086 6104
imp 6105 80
imp 6085 182
= 5687 6095
imp 6108 80
imp 5697 6109
imp 6110 80
imp 6111 80
all 6112
imp 6113 80
imp 6090 6114
imp 6115 80
imp 6107 6116
imp 6117 80
imp 6118 95
imp 6106 6119
all 6120
+ 5731 497
+ 5733 488
+ 6122 6123
= 413 6124
imp 6125 80
imp 411 6126
imp 6127 80
imp 6128 80
all 6129
imp 6130 80
imp 407 6131
imp 6132 80
imp 403 6133
imp 6134 80
= 426 6124
imp 6136 80
imp 411 6137
imp 6138 80
imp 6139 80
all 6140
imp 6141 80
imp 407 6142
imp 6143 80
imp 425 6144
imp 6145 80
imp 6146 95
imp 6135 6147
all 6148
all 6149
spec 442 495 1042
spec 6150 488 6151
spec 6121 5 6152
spec 6084 517 6153
imp 496 80
imp 501 6155
imp 6156 80
imp 6039 6068
imp 6075 6106
all 6159
= 448 6095
imp 6161 80
imp 447 6162
imp 6163 80
imp 6164 6135
all 6165
all 6166
spec 456 495 1042
spec 6167 488 6168
spec 6160 5 6169
spec 6158 1 6170
mp 501 1042 1042
mp 496 6172 1042
intro 6173
mp 6157 6171 6174
mp 6046 6154 6175
* 488 517
+ 6177 674
= 6178 495
imp 6179 80
imp 516 6180
imp 6181 80
= 587 0
imp 6047 6183
* 542 1956
+ 6185 1
= 6186 6057
imp 6187 80
imp 5594 6188
imp 6189 80
imp 6190 80
all 6191
imp 6192 80
imp 6052 6193
imp 6194 80
imp 6184 6195
imp 6196 80
imp 6025 6197
spec 6160 517 6169
spec 6198 674 6199
mp 516 1042 1042
+ 6017 510
= 6202 1
* 216 488
+ 4490 6204
+ 103 6205
+ 17 6206
= 1 6021
= 6021 1
+ 103 6204
+ 17 4490
+ 6210 6211
* 488 497
+ 118 6213
+ 103 4538
+ 6214 6215
= 6216 1
+ 17 6205
+ 103 6218
+ 118 104
+ 103 119
= 6220 6221
+ 216 8
+ 5 4501
= 6223 6224
all 6225
spec 34 103 1042
spec 6226 17 6227
spec 6222 6205 6228
+ 6204 6211
+ 103 6230
+ 6213 6215
+ 118 6232
= 6233 119
= 6232 1
+ 6204 4490
+ 17 6236
+ 6213 4538
+ 103 6238
= 6239 104
+ 6213 1
+ 1 6213
= 6241 6242
spec 15 6204 1042
spec 6243 4490 6244
refl 6237
law 6246
subst 6240 6236 6205 6245 6247
+ 6213 104
+ 103 6241
= 6249 6250
* 497 542
+ 6252 8
+ 6252 1
+ 5 6254
= 6253 6255
all 6256
spec 34 6204 1042
spec 6257 17 6258
spec 6251 4490 6259
subst 6235 6237 6218 6248 6260
refl 6231
law 6262
subst 6234 6230 6218 6261 6263
+ 6214 1
+ 118 6241
= 6265 6266
+ 216 5
+ 6268 1
= 6269 6223
all 6270
spec 23 103 1042
spec 6271 6204 6272
spec 6267 6211 6273
subst 6217 6231 6219 6264 6274
subst 6217 6219 6207 6229 6275
+ 6210 494
+ 6214 6020
= 6278 6265
= 6020 1
+ 4490 17
+ 4538 1
+ 1 4538
= 6282 6283
spec 15 4490 1042
spec 6284 17 6285
= 6020 1205
* 497 1
* 1 497
= 6288 6289
spec 63 488 1042
spec 6290 118 6291
refl 494
law 6293
subst 6287 493 4490 6292 6294
subst 6280 6281 6211 6286 6295
refl 6277
law 6297
subst 6279 494 6211 6296 6298
+ 1 6020
= 6021 6300
= 6019 1
+ 6204 103
spec 6243 103 6244
+ 1 118
= 6019 6305
spec 6290 216 6291
refl 492
law 6308
subst 6306 491 6204 6307 6309
subst 6302 6303 6210 6304 6310
refl 495
law 6312
subst 6301 492 6210 6311 6313
subst 6209 6277 6212 6299 6314
subst 6209 6212 6207 6276 6315
subst 6208 495 6207 6316 6313
+ 17 103
+ 6205 6318
+ 4538 6213
+ 103 118
+ 6320 6321
= 6322 1
+ 17 6210
+ 4490 6324
+ 103 6214
+ 4538 6326
= 6327 1
+ 4490 6210
+ 17 6329
+ 4538 6214
+ 103 6331
= 6332 104
+ 4538 119
+ 118 6282
= 6334 6335
+ 4585 8
+ 4585 1
+ 5 6338
= 6337 6339
all 6340
spec 34 4490 1042
spec 6341 103 6342
spec 6336 6204 6343
refl 6330
law 6345
subst 6333 6329 6206 6344 6346
+ 4538 104
+ 103 6282
= 6348 6349
spec 6341 17 6342
spec 6350 6210 6351
subst 6328 6330 6207 6347 6352
+ 6204 6318
+ 4490 6354
+ 6213 6321
+ 4538 6356
= 6357 6282
= 6356 1
+ 17 6303
+ 6213 118
+ 103 6361
= 6362 104
refl 6360
law 6364
subst 6363 6303 6210 6304 6365
spec 6251 103 6259
subst 6359 6360 6324 6366 6367
refl 6355
law 6369
subst 6358 6354 6324 6368 6370
+ 6320 1
+ 4538 6241
= 6372 6373
+ 4586 1
= 6375 6337
all 6376
spec 23 4490 1042
spec 6377 6204 6378
spec 6374 6318 6379
subst 6323 6355 6325 6371 6380
subst 6323 6325 6207 6353 6381
+ 6205 674
+ 6320 510
= 6384 6372
= 119 6305
spec 15 103 1042
spec 6386 17 6387
refl 6383
law 6389
subst 6385 674 6318 6388 6390
+ 1 510
= 6202 6392
= 6017 1
+ 118 216
* 488 6395
* 497 5602
= 6397 1
+ 493 491
+ 558 547
= 6400 1
+ 4490 491
+ 4538 547
= 6403 6282
refl 6402
law 6405
subst 6404 491 6204 6307 6406
+ 1 547
= 6400 6408
refl 6399
law 6410
subst 6409 493 4490 6292 6411
subst 6401 6402 6205 6407 6412
* 497 4501
+ 558 6288
= 6414 6415
* 542 8
* 542 1
+ 6070 6418
= 6417 6419
all 6420
spec 71 488 1042
spec 6421 118 6422
spec 6416 216 6423
subst 6398 6399 6205 6413 6424
= 6017 6288
= 4551 4082
spec 15 216 1042
spec 6427 118 6428
refl 6177
law 6430
subst 6426 517 6395 6429 6431
subst 6394 6396 6205 6425 6432
refl 6178
law 6434
subst 6393 6177 6205 6433 6435
subst 6203 6383 6319 6391 6436
subst 6203 6319 6207 6382 6437
subst 6203 6207 495 6317 6438
mp 6179 6201 6439
intro 6440
mp 6182 6200 6441
mp 6032 6176 6442
intro 6443
mp 519 1042 6444
= 17 5576
= 5576 0
imp 6047 6447
* 542 5625
+ 6449 1
= 6450 6057
imp 6451 80
imp 5594 6452
imp 6453 80
imp 6454 80
all 6455
imp 6456 80
imp 6052 6457
imp 6458 80
imp 6448 6459
imp 6460 80
= 103 0
imp 6085 6462
+ 4716 1
= 6464 6095
imp 6465 80
imp 5697 6466
imp 6467 80
imp 6468 80
all 6469
imp 6470 80
imp 6090 6471
imp 6472 80
imp 6463 6473
imp 6474 80
imp 6118 1384
imp 6475 6476
= 549 0
imp 6478 402
= 332 627
imp 6480 80
all 6481
imp 6482 80
* 627 17
+ 6484 1
= 6485 6124
imp 6486 80
imp 5740 6487
imp 6488 80
imp 6489 80
all 6490
imp 6491 80
imp 6483 6492
imp 6493 80
imp 6479 6494
imp 6495 80
imp 6478 182
= 5730 6124
imp 6498 80
imp 5740 6499
imp 6500 80
imp 6501 80
all 6502
imp 6503 80
imp 6483 6504
imp 6505 80
imp 6497 6506
imp 6507 80
imp 6508 95
imp 6496 6509
all 6510
+ 5772 542
+ 5774 497
+ 6512 6513
= 413 6514
imp 6515 80
imp 411 6516
imp 6517 80
imp 6518 80
all 6519
imp 6520 80
imp 407 6521
imp 6522 80
imp 403 6523
imp 6524 80
= 426 6514
imp 6526 80
imp 411 6527
imp 6528 80
imp 6529 80
all 6530
imp 6531 80
imp 407 6532
imp 6533 80
imp 425 6534
imp 6535 80
imp 6536 95
imp 6525 6537
all 6538
all 6539
spec 442 6021 1042
spec 6540 497 6541
spec 6511 17 6542
spec 6477 5576 6543
+ 6034 5
= 6545 6021
imp 6546 80
imp 567 6547
imp 6548 80
imp 6061 6475
imp 6111 6496
all 6551
= 448 6124
imp 6553 80
imp 447 6554
imp 6555 80
imp 6556 6525
all 6557
all 6558
spec 456 6021 1042
spec 6559 497 6560
spec 6552 17 6561
spec 6550 5 6562
mp 6546 5944 1042
intro 6564
mp 6549 6563 6565
mp 6068 6544 6566
* 497 5576
+ 6568 1
= 6569 6021
imp 6570 80
imp 6016 6571
imp 6572 80
= 5625 0
imp 6085 6574
* 549 5718
+ 6576 1
= 6577 6095
imp 6578 80
imp 5697 6579
imp 6580 80
imp 6581 80
all 6582
imp 6583 80
imp 6090 6584
imp 6585 80
imp 6575 6586
imp 6587 80
imp 6454 6588
spec 6552 5576 6561
spec 6589 1 6590
+ 5 542
s 6592
+ 6593 1
+ 542 542
= 6594 6595
imp 6596 80
all 6597
imp 6598 80
s 18
+ 6600 1
= 6601 5000
imp 6602 80
all 6603
imp 6604 80
imp 6605 4664
spec 470 1 1042
spec 469 497 6607
spec 6606 497 6608
+ 549 549
= 7 6610
imp 6611 80
all 6612
imp 6613 80
= 517 1
spec 5260 1 5261
= 1 5015
refl 520
law 6618
subst 6617 520 510 1042 6619
subst 6615 520 5611 6616 6620
= 119 542
imp 6622 80
all 6623
imp 6624 80
= 1221 542
imp 6626 80
all 6627
imp 6628 80
= 2006 549
imp 6630 80
all 6631
imp 6632 80
= 4501 5
imp 6634 80
all 6635
imp 6636 80
= 5707 5000
imp 6638 80
all 6639
imp 6640 80
imp 6637 6641
imp 6633 6642
= 2777 627
imp 6644 80
all 6645
imp 6646 80
+ 497 17
s 6648
+ 6649 1
= 6650 5235
imp 6651 80
all 6652
imp 6653 80
imp 99 6654
imp 6647 6655
all 6656
+ 1855 1
= 6658 103
imp 6659 80
all 6660
imp 6661 80
+ 542 17
s 6663
+ 6664 1
= 6665 126
imp 6666 80
all 6667
imp 6668 80
imp 99 6669
imp 6662 6670
all 6671
all 6672
spec 486 118 1042
spec 6673 497 6674
spec 6657 103 6675
spec 6643 497 6676
mp 6629 6677 1042
= 119 214
imp 6679 80
all 6680
imp 6681 80
= 4501 217
imp 6683 80
all 6684
imp 6685 80
= 1221 5
imp 6687 80
all 6688
imp 6689 80
imp 6690 6637
imp 6686 6691
= 4551 17
imp 6693 80
all 6694
imp 6695 80
= 4551 5
imp 6697 80
all 6698
imp 6699 80
imp 99 6700
imp 6696 6701
all 6702
spec 116 103 1042
spec 6703 237 6704
spec 6692 497 6705
spec 93 103 1042
mp 6682 6706 6707
mp 546 6708 1042
mp 6625 6678 6709
subst 6614 510 5611 6621 6710
mp 6599 6609 6711
mp 6016 1042 6712
+ 6449 5
= 6714 1
+ 6017 520
+ 6185 5015
= 6717 1
+ 6185 517
= 6719 1
+ 118 6320
+ 103 6721
= 1 6057
= 6057 1
+ 216 6252
+ 118 4585
+ 6725 6726
= 6727 1
+ 103 6320
+ 118 6729
+ 216 119
+ 118 4501
= 6731 6732
+ 488 8
+ 5 4551
= 6734 6735
all 6736
spec 34 118 1042
spec 6737 103 6738
spec 6733 6320 6739
+ 6252 6726
+ 216 6741
= 6742 4501
= 6741 1
+ 6252 4585
+ 118 6745
= 6746 119
+ 1 6252
= 6254 6748
spec 15 6213 1042
spec 6749 4538 6750
refl 6239
law 6752
subst 6747 6238 6320 6751 6753
+ 6252 119
+ 118 6254
= 6755 6756
* 542 549
+ 6758 8
+ 6758 1
+ 5 6760
= 6759 6761
all 6762
spec 34 6213 1042
spec 6763 103 6764
spec 6757 4538 6765
subst 6744 6239 6729 6754 6766
refl 6233
law 6768
subst 6743 6232 6729 6767 6769
+ 6725 1
+ 216 6254
= 6771 6772
+ 488 5
+ 6774 1
= 6775 6734
all 6776
spec 23 118 1042
spec 6777 6213 6778
spec 6773 6215 6779
subst 6728 6233 6730 6770 6780
subst 6728 6730 6722 6740 6781
+ 6725 6056
= 6783 6771
= 6056 1
+ 4538 103
+ 1 4585
= 6338 6787
spec 15 4538 1042
spec 6788 103 6789
= 6056 6305
* 1 542
= 6418 6792
spec 63 497 1042
spec 6793 216 6794
refl 6020
law 6796
subst 6791 558 4538 6795 6797
subst 6785 6786 6215 6790 6798
refl 6278
law 6800
subst 6784 6020 6215 6799 6801
+ 1 6056
= 6057 6803
= 6055 1
spec 6749 118 6750
= 6055 5272
spec 6793 488 6794
refl 6019
law 6809
subst 6807 547 6213 6808 6810
subst 6805 6361 6214 6806 6811
refl 6021
law 6813
subst 6804 6019 6214 6812 6814
subst 6724 6278 6216 6802 6815
subst 6724 6216 6722 6782 6816
subst 6723 6021 6722 6817 6814
+ 4585 6252
+ 6819 6395
= 6820 1
+ 118 6725
+ 4585 6822
= 6823 1
+ 4585 6725
+ 118 6825
= 6826 119
+ 4585 4501
+ 216 6338
= 6828 6829
+ 4625 8
+ 4625 1
+ 5 6832
= 6831 6833
all 6834
spec 34 4538 1042
spec 6835 118 6836
spec 6830 6213 6837
refl 6332
law 6839
subst 6827 6331 6721 6838 6840
+ 4585 119
+ 118 6338
= 6842 6843
spec 6835 103 6836
spec 6844 6214 6845
subst 6824 6332 6722 6841 6846
+ 6252 6395
+ 4585 6848
= 6849 6338
= 6848 1
+ 6252 216
+ 118 6852
= 6853 119
refl 6362
law 6855
subst 6854 6361 6214 6806 6856
spec 6757 118 6765
subst 6851 6362 6326 6857 6858
refl 6357
law 6860
subst 6850 6356 6326 6859 6861
+ 6819 1
+ 4585 6254
= 6863 6864
+ 4626 1
= 6866 6831
all 6867
spec 23 4538 1042
spec 6868 6213 6869
spec 6865 6321 6870
subst 6821 6357 6327 6862 6871
subst 6821 6327 6722 6847 6872
+ 6819 517
= 6874 6863
= 4501 5272
spec 15 118 1042
spec 6876 103 6877
refl 6384
law 6879
subst 6875 510 6321 6878 6880
+ 1 517
= 6719 6882
= 6185 1
* 542 5103
= 6885 1
+ 5659 5657
= 6887 1
+ 4585 5657
= 6889 6338
refl 6403
law 6891
subst 6890 547 6213 6808 6892
+ 1 5657
= 6887 6894
refl 6400
law 6896
subst 6895 558 4538 6795 6897
subst 6888 6403 6320 6893 6898
* 542 4551
+ 5659 6418
= 6900 6901
* 549 8
* 549 1
+ 5686 6904
= 6903 6905
all 6906
spec 71 497 1042
spec 6907 216 6908
spec 6902 488 6909
subst 6886 6400 6320 6899 6910
= 6185 6418
refl 6017
law 6913
subst 6912 587 5602 5614 6914
subst 6884 6397 6320 6911 6915
refl 6202
law 6917
subst 6883 6017 6320 6916 6918
subst 6720 6384 6322 6881 6919
subst 6720 6322 6722 6873 6920
subst 6720 6722 6021 6818 6921
= 6717 6186
refl 6716
law 6924
subst 6923 520 510 1042 6925
subst 6718 6202 6021 6922 6926
+ 6213 497
+ 4538 6928
+ 1 6929
= 1 6717
+ 6320 5611
+ 6819 6592
= 6933 1
+ 1 6928
+ 4538 6935
spec 6835 1 6836
spec 6340 6928 6937
+ 6213 5611
+ 4538 6939
+ 6252 6592
+ 4585 6941
= 6942 6338
spec 6763 1 6764
spec 6256 497 6944
refl 6940
law 6946
subst 6943 6939 6935 6945 6947
spec 6865 5611 6870
subst 6934 6940 6936 6948 6949
subst 6934 6936 6930 6938 6950
+ 6320 520
+ 6819 5015
= 6953 6863
refl 6952
law 6955
subst 6954 520 5611 6616 6956
+ 1 5015
= 6717 6958
subst 6959 6017 6320 6916 6925
subst 6718 6952 6932 6957 6960
subst 6718 6932 6930 6951 6961
subst 6931 6716 6930 6962 6925
+ 6929 1
+ 6252 542
+ 4585 6965
+ 6966 5
= 6967 1
+ 6928 1
+ 4538 6969
+ 6965 5
+ 4585 6971
= 6972 6338
= 6971 1
+ 6213 520
+ 6252 5015
= 6976 6254
refl 6975
law 6978
subst 6977 520 5611 6616 6979
+ 6965 1
+ 6252 580
= 6981 6982
+ 6758 5
+ 6984 1
= 6985 6759
all 6986
spec 23 6213 1042
spec 6987 497 6988
spec 6983 1 6989
subst 6974 6975 6939 6980 6990
subst 6974 6939 6935 6945 6991
refl 6970
law 6993
subst 6973 6969 6935 6992 6994
+ 6966 1
+ 4585 6981
= 6996 6997
spec 6868 6928 6869
spec 6998 1 6999
subst 6968 6970 6936 6995 7000
subst 6968 6936 6930 6938 7001
= 6714 13
= 6449 1
+ 51 5602
* 497 7005
+ 51 5103
* 542 7007
= 7008 1
+ 497 6320
+ 542 6819
= 7011 1
+ 497 6213
+ 4538 7013
+ 542 6252
+ 4585 7015
= 7016 6338
spec 5260 6213 5261
refl 7014
law 7019
subst 7017 7013 6928 7018 7020
+ 542 6338
+ 4585 580
= 7022 7023
spec 4908 4538 4909
spec 7024 6213 7025
subst 7012 7014 6929 7021 7026
* 497 51
+ 7028 6397
* 542 51
+ 7030 6885
= 7031 1
+ 497 6397
+ 542 6885
= 7034 580
refl 7033
law 7036
subst 7035 6397 6320 6911 7037
+ 1 6885
= 7031 7039
spec 53 497 1042
refl 7029
law 7042
subst 7040 7028 497 7041 7043
subst 7032 7033 7010 7038 7044
* 542 332
+ 7030 6418
= 7046 7047
spec 6907 51 6908
spec 7048 5602 7049
subst 7009 7029 7010 7045 7050
subst 7009 7010 6929 7027 7051
= 6449 6418
= 5625 1
+ 5602 51
+ 5103 51
= 7056 1
+ 51 488
+ 216 7058
+ 488 332
+ 51 4551
= 7060 7061
+ 497 8
+ 5 520
= 7063 7064
all 7065
spec 34 216 1042
spec 7066 51 7067
spec 7062 488 7068
+ 488 51
+ 216 7070
+ 497 51
+ 488 7072
= 7073 4551
spec 5612 51 5613
refl 7071
law 7076
subst 7074 7070 7058 7075 7077
+ 5103 1
+ 488 520
= 7079 7080
+ 497 5
+ 7082 1
= 7083 7063
all 7084
spec 23 216 1042
spec 7085 488 7086
spec 7081 51 7087
subst 7057 7071 7059 7078 7088
subst 7057 7059 7005 7069 7089
+ 1 51
= 5625 7091
subst 7092 587 5602 5614 5630
subst 7054 7055 7005 7090 7093
refl 6568
law 7095
subst 7053 5576 7005 7094 7096
subst 7004 7006 6929 7052 7097
refl 6569
law 7099
subst 7003 6568 6929 7098 7100
subst 6715 6964 6930 7002 7101
subst 6715 6930 6716 6963 7102
subst 6715 6716 6021 6927 7103
mp 6570 6713 7104
intro 7105
mp 6573 6591 7106
mp 6461 6567 7107
mp 6446 1042 7108
intro 7109
gen 7110
mp 523 1042 7111
intro 7112
dne 7113
intro 7114
mp 527 6445 7115
intro 7116
intro 7117
intro 7118
intro 7119
intro 7120
gen 7121
gen 7122
gen 7123
gen 7124
gen 7125
gen 7126
gen 7127
mp 541 6005 7128
intro 7129
+ 214 17
+ 7131 1
= 7132 126
imp 7133 80
all 7134
imp 7135 80
= 477 7131
imp 7137 80
all 7138
imp 7139 80
+ 216 103
s 7141
+ 7142 1
+ 217 103
= 7143 7144
imp 7145 80
all 7146
imp 7147 80
+ 7144 1
= 7149 5
imp 7150 80
all 7151
imp 7152 80
= 7143 5
imp 7154 80
all 7155
imp 7156 80
imp 7153 7157
imp 7148 7158
+ 488 118
s 7160
+ 7161 1
= 7162 17
imp 7163 80
all 7164
imp 7165 80
= 7162 5
imp 7167 80
all 7168
imp 7169 80
imp 99 7170
imp 7166 7171
all 7172
+ 237 5
spec 116 458 1042
spec 7173 7174 7175
spec 7159 25 7176
= 458 7174
= 476 1
imp 7179 7157
spec 101 458 1042
spec 7180 7174 7181
= 1 7131
s 119
= 215 7184
spec 11 103 1042
spec 7185 5 7186
refl 7174
law 7188
subst 7183 7174 458 7187 7189
mp 7178 7182 7190
mp 7140 7177 7191
= 1221 118
imp 7193 80
all 7194
imp 7195 80
+ 118 5
= 7149 7197
imp 7198 80
all 7199
imp 7200 80
imp 112 7201
imp 7196 7202
= 2006 216
imp 7204 80
all 7205
imp 7206 80
+ 1751 17
+ 7208 1
= 7209 6268
imp 7210 80
all 7211
imp 7212 80
imp 99 7213
imp 7207 7214
all 7215
= 2777 103
imp 7217 80
all 7218
imp 7219 80
+ 1803 17
+ 7221 1
= 7222 126
imp 7223 80
all 7224
imp 7225 80
imp 99 7226
imp 7220 7227
all 7228
all 7229
spec 135 237 1042
spec 7230 17 7231
spec 7216 5 7232
spec 7203 1 7233
mp 475 7234 1042
mp 99 7235 1042
mp 7136 7192 7236
intro 7237
intro 7238
gen 7239
gen 7240
gen 7241
gen 7242
mp 487 7130 7243
intro 7244
+ 7174 1
= 7246 18
imp 7247 80
all 7248
imp 7249 80
+ 214 5
+ 7251 1
= 7252 126
imp 7253 80
all 7254
imp 7255 80
imp 7256 475
+ 217 5
+ 7258 1
= 7259 18
imp 7260 80
all 7261
imp 7262 80
= 1221 17
imp 7264 80
all 7265
imp 7266 80
imp 7263 7267
all 7268
spec 157 159 1042
spec 7269 5 7270
spec 7257 1 7271
= 7246 458
imp 7273 80
all 7274
imp 7275 80
= 7132 476
imp 7277 80
all 7278
imp 7279 80
= 477 5
imp 7281 80
all 7282
imp 7283 80
= 7132 5
imp 7285 80
all 7286
imp 7287 80
imp 7284 7288
imp 7280 7289
= 7149 17
imp 7291 80
all 7292
imp 7293 80
imp 99 7153
imp 7294 7295
all 7296
s 25
spec 116 160 1042
spec 7297 7298 7299
spec 7290 8 7300
= 160 7298
= 7174 1
imp 7303 7288
spec 101 160 1042
spec 7304 7298 7305
s 104
= 367 7307
spec 11 17 1042
spec 7308 1 7309
mp 7302 7306 7310
mp 7276 7301 7311
mp 463 7312 1042
mp 7250 7272 7313
intro 7314
gen 7315
gen 7316
gen 7317
mp 471 7245 7318
intro 7319
= 0 17
= 0 1
imp 7322 80
imp 364 7323
spec 180 0 1042
spec 7324 17 7325
= 332 159
imp 7327 80
all 7328
imp 7329 80
imp 177 364
imp 7330 7331
= 332 17
imp 7333 80
all 7334
imp 7335 80
imp 99 364
imp 7336 7337
all 7338
spec 116 51 1042
spec 7339 184 7340
spec 7332 17 7341
imp 88 336
spec 166 0 1042
spec 7343 1 7344
spec 88 1 1042
mp 88 7345 7346
mp 336 7342 7347
mp 447 1042 1042
intro 7349
intro 7350
mp 451 1042 7351
intro 7352
dne 7353
mp 447 7348 7354
mp 407 7326 7355
subst 1344 17 0 1042 1472
mp 7321 7356 7357
intro 7358
dne 7359
intro 7360
mp 403 1042 7361
spec 418 1 1042
mp 452 7363 1042
intro 7364
intro 7365
mp 421 7362 7366
intro 7367
intro 7368
gen 7369
gen 7370
gen 7371
gen 7372
mp 457 7320 7373
intro 7374
imp 401 80
mp 421 1042 1042
intro 7377
intro 7378
mp 423 1042 7379
intro 7380
dne 7381
imp 7321 80
= 2 103
imp 7384 80
all 7385
imp 7386 80
imp 7323 364
imp 88 7388
spec 201 0 1042
spec 7389 17 7390
spec 88 17 1042
mp 7387 7391 7392
refl 0
law 7394
subst 182 0 17 1042 7395
mp 401 1042 7396
intro 7397
mp 7383 7393 7398
mp 407 7382 7399
= 138 216
imp 7401 80
imp 381 7402
imp 7403 80
imp 7404 80
all 7405
= 332 118
imp 7407 80
all 7408
imp 7409 80
imp 6462 402
imp 7406 80
imp 7410 7412
imp 7413 80
imp 7411 7414
mp 7413 1042 1042
intro 7416
intro 7417
mp 7415 1042 7418
intro 7419
dne 7420
= 0 103
imp 7422 80
= 2 118
imp 7424 80
all 7425
imp 7426 80
spec 7389 103 7390
spec 88 103 1042
mp 7427 7428 7429
subst 182 0 103 1042 7395
mp 6462 1042 7431
intro 7432
mp 7423 7430 7433
mp 7410 7421 7434
= 103 17
imp 7436 178
+ 372 5
= 7438 216
imp 7439 80
imp 4489 7440
imp 7441 80
= 367 488
imp 7443 80
all 7444
imp 7445 80
* 216 118
+ 7447 17
= 7448 488
imp 7449 80
imp 7446 7450
imp 7451 80
= 7 488
imp 7453 80
all 7454
imp 7455 80
* 216 103
+ 7457 1
= 7458 488
imp 7459 80
imp 7456 7460
imp 7461 80
= 118 103
imp 7463 390
imp 7464 80
imp 7462 7465
imp 7452 7466
= 492 497
imp 7468 80
imp 505 7469
imp 7470 80
= 490 497
imp 7472 80
imp 501 7473
imp 7474 80
= 216 5
imp 1384 80
imp 7476 7477
imp 7478 80
imp 7475 7479
imp 7471 7480
all 7481
+ 547 17
= 7483 542
imp 7484 80
imp 557 7485
imp 7486 80
* 497 5
+ 7488 1
= 7489 542
imp 7490 80
imp 6016 7491
imp 7492 80
= 488 5
imp 7494 390
imp 7495 80
imp 7493 7496
imp 7487 7497
all 7498
all 7499
+ 6053 17
= 7501 549
imp 7502 80
imp 4654 7503
imp 7504 80
= 6071 549
imp 7506 80
imp 5594 7507
imp 7508 80
imp 7509 392
imp 7505 7510
all 7511
all 7512
all 7513
= 373 627
imp 7515 80
imp 371 7516
imp 7517 80
= 383 627
imp 7519 80
imp 381 7520
imp 7521 80
imp 7522 392
imp 7518 7523
all 7524
all 7525
all 7526
all 7527
spec 399 216 1042
spec 7528 118 7529
spec 7514 103 7530
spec 7500 5 7531
spec 7482 17 7532
spec 7467 1 7533
mp 7442 7534 1042
mp 7404 7535 1042
mp 7436 1042 1042
intro 7537
intro 7538
mp 7437 7536 7539
intro 7540
dne 7541
intro 7542
mp 7401 1042 1042
intro 7544
intro 7545
mp 7403 1042 7546
intro 7547
dne 7548
mp 7401 7543 7549
intro 7550
mp 381 1042 1042
intro 7552
intro 7553
mp 7403 1042 7554
intro 7555
dne 7556
mp 381 7551 7557
intro 7558
mp 7404 7559 1042
mp 7436 1042 7560
intro 7561
gen 7562
mp 7406 7435 7563
intro 7564
dne 7565
intro 7566
mp 414 1042 1042
intro 7568
intro 7569
mp 416 1042 7570
intro 7571
dne 7572
mp 414 7567 7573
intro 7574
mp 411 1042 1042
intro 7576
intro 7577
mp 416 1042 7578
intro 7579
dne 7580
mp 411 7575 7581
intro 7582
mp 417 7583 1042
mp 37 1042 7584
intro 7585
gen 7586
mp 419 7400 7587
intro 7588
dne 7589
mp 95 1042 7590
intro 7591
mp 425 1042 1042
intro 7593
intro 7594
mp 436 1042 7595
intro 7596
dne 7597
mp 401 7598 1042
subst 1608 1 0 7599 1723
mp 403 1042 1042
intro 7601
intro 7602
mp 423 1042 7603
intro 7604
dne 7605
mp 401 7606 1042
subst 389 0 1 7600 7607
mp 95 1042 7608
intro 7609
mp 7376 7592 7610
intro 7611
dne 7612
intro 7613
intro 7614
gen 7615
gen 7616
gen 7617
gen 7618
mp 443 7375 7619
intro 7620
= 216 184
imp 7622 80
all 7623
= 332 216
imp 7625 80
all 7626
imp 7627 80
spec 365 118 1042
= 332 237
imp 7630 80
all 7631
imp 7632 80
= 332 214
imp 7634 80
all 7635
imp 7636 80
= 215 5
imp 7638 80
all 7639
imp 7640 80
imp 7641 364
imp 7637 7642
spec 7339 159 7340
spec 7643 118 7644
spec 7343 17 7344
mp 7387 7646 7392
mp 7633 7645 7647
mp 371 1042 1042
intro 7649
intro 7650
mp 376 1042 7651
intro 7652
dne 7653
mp 371 7648 7654
mp 7628 7629 7655
= 118 17
imp 388 80
imp 7657 7658
imp 7659 80
= 215 6
imp 7661 80
all 7662
imp 7663 80
* 184 118
+ 7665 103
= 7666 488
imp 7667 80
imp 7664 7668
imp 7669 80
* 184 17
+ 7671 5
= 7672 488
imp 7673 80
imp 164 7674
imp 7675 80
= 104 216
imp 7677 80
all 7678
imp 7679 80
= 4501 103
imp 7681 80
all 7682
imp 7683 80
= 8 488
imp 7685 80
all 7686
imp 7687 80
imp 7688 5583
imp 6700 7689
spec 205 118 1042
spec 7690 17 7691
= 367 159
imp 7693 80
all 7694
imp 7695 80
* 6 103
+ 7697 17
= 7698 497
+ 55 118
= 7700 497
= 8 118
imp 7702 80
all 7703
imp 7704 80
imp 7701 7705
imp 7699 7706
imp 7696 7707
= 215 237
imp 7709 80
all 7710
imp 7711 80
* 159 5
+ 7713 103
= 7714 542
* 159 1
+ 7716 216
= 7717 542
imp 7718 195
imp 7715 7719
imp 7712 7720
all 7721
= 1221 214
imp 7723 80
all 7724
imp 7725 80
* 237 5
+ 7727 118
= 7728 549
= 243 549
imp 7730 195
imp 7729 7731
imp 7726 7732
all 7733
all 7734
= 223 627
= 226 627
imp 7737 195
imp 7736 7738
imp 221 7739
all 7740
all 7741
all 7742
= 223 634
= 226 634
imp 7745 195
imp 7744 7746
imp 221 7747
all 7748
all 7749
all 7750
all 7751
spec 235 488 1042
spec 7752 1 7753
spec 7743 5 7754
spec 7735 103 7755
spec 7722 17 7756
spec 7708 118 7757
mp 164 7758 1042
mp 7673 7759 1042
mp 7667 7760 1042
mp 7684 7692 7761
= 1221 159
imp 7763 80
all 7764
imp 7765 80
* 6 216
+ 7767 118
= 7768 497
+ 55 17
= 7770 497
imp 7771 7688
imp 7769 7772
imp 7766 7773
= 2006 237
imp 7775 80
all 7776
imp 7777 80
+ 7713 216
= 7779 542
+ 7716 103
= 7781 542
imp 7782 195
imp 7780 7783
imp 7778 7784
all 7785
= 2777 214
imp 7787 80
all 7788
imp 7789 80
+ 7727 488
= 7791 549
imp 7792 7731
imp 7790 7793
all 7794
all 7795
spec 7743 103 7754
spec 7796 5 7797
spec 7786 118 7798
spec 7774 17 7799
mp 7664 7800 1042
mp 7667 7801 1042
mp 7673 7802 1042
mp 7680 7762 7803
mp 7657 1042 7804
+ 7665 5
= 7666 7806
= 6305 42
imp 7808 7657
= 5272 13
imp 7810 7476
all 7811
spec 46 103 1042
spec 7812 5 7813
spec 7809 7665 7814
= 7768 1
= 497 1
= 7698 7770
= 1 216
refl 118
law 7820
subst 7819 118 17 7804 7821
refl 7672
law 7823
subst 7818 17 118 7822 7824
= 1 7698
subst 7826 7672 488 1042 7824
subst 7817 7672 7806 7825 7827
subst 7816 488 7806 7828 1042
mp 7807 7815 7829
mp 388 7805 7830
intro 7831
intro 7832
mp 7673 1042 1042
intro 7834
intro 7835
mp 7675 1042 7836
intro 7837
dne 7838
mp 7673 7833 7839
intro 7840
mp 164 1042 1042
intro 7842
intro 7843
mp 7675 1042 7844
intro 7845
dne 7846
mp 164 7841 7847
intro 7848
= 367 5
imp 7850 80
all 7851
imp 7852 80
* 1 103
+ 7854 17
= 7855 497
imp 7856 80
imp 7853 7857
imp 7858 80
subst 7859 216 184 1042 1042
mp 7676 7849 7860
intro 7861
mp 7667 1042 1042
intro 7863
intro 7864
mp 7669 1042 7865
intro 7866
dne 7867
mp 7667 7862 7868
intro 7869
mp 7664 1042 1042
intro 7871
intro 7872
mp 7669 1042 7873
intro 7874
dne 7875
mp 7664 7870 7876
intro 7877
* 1 216
+ 7879 118
= 7880 497
imp 7881 80
imp 6690 7882
imp 7883 80
subst 7884 216 184 1042 1042
mp 7670 7878 7885
mp 7660 1042 7886
intro 7887
gen 7888
mp 7624 7656 7889
intro 7890
dne 7891
intro 7892
intro 7893
gen 7894
gen 7895
gen 7896
gen 7897
gen 7898
gen 7899
mp 400 7621 7900
intro 7901
spec 189 1 1042
spec 7324 1 7325
mp 364 7904 1042
subst 1608 1 0 1042 1723
mp 7322 7905 7906
intro 7907
mp 183 7903 7908
intro 7909
gen 7910
mp 366 7902 7911
intro 7912
imp 292 80
all 7914
* 299 1
+ 7916 5
= 7917 17
imp 7918 80
all 7919
imp 7920 80
imp 7921 80
imp 316 7922
imp 7923 80
imp 7924 80
all 7925
imp 7926 80
* 184 5
spec 348 7928 1042
spec 7927 17 7929
imp 324 80
all 7931
imp 7932 80
spec 7931 1 1042
= 7917 216
imp 7935 80
all 7936
imp 7937 80
imp 7938 80
imp 316 7939
imp 7940 80
imp 7941 324
* 159 216
s 7943
= 7 7944
imp 7945 80
all 7946
imp 7947 80
* 7944 1
+ 7949 5
= 7950 488
imp 7951 80
all 7952
imp 7953 80
imp 7954 80
imp 7948 7955
imp 7956 80
* 1 7944
+ 7958 5
= 488 7959
imp 7960 80
all 7961
imp 7962 80
imp 7963 80
imp 7948 7964
imp 7965 80
imp 7957 7966
all 7967
= 285 497
imp 7969 80
all 7970
imp 7971 80
imp 7972 80
imp 274 7973
imp 7974 80
= 497 276
imp 7976 80
all 7977
imp 7978 80
imp 7979 80
imp 274 7980
imp 7981 80
imp 7975 7982
all 7983
all 7984
spec 353 103 1042
spec 7985 17 7986
spec 7968 5 7987
spec 7942 1 7988
mp 292 7989 1042
mp 283 7934 7990
intro 7991
mp 7933 1042 7992
intro 7993
gen 7994
mp 7915 7930 7995
intro 7996
dne 7997
gen 7998
gen 7999
gen 8000
mp 360 7913 8001
intro 8002
mp 274 1042 1042
intro 8004
intro 8005
mp 291 1042 8006
intro 8007
dne 8008
mp 274 1042 8009
mp 289 1042 1042
intro 8011
intro 8012
mp 291 1042 8013
intro 8014
dne 8015
spec 307 1 1042
* 299 5
+ 8018 17
= 8019 42
= 7916 304
spec 63 270 1042
spec 8021 1 8022
refl 285
law 8024
subst 8020 284 275 8023 8025
= 1 8019
subst 8027 285 118 1042 8025
subst 5583 285 276 8026 8028
mp 277 8017 8029
intro 8030
mp 309 1042 8031
intro 8032
gen 8033
mp 288 8016 8034
intro 8035
dne 8036
mp 280 8010 8037
intro 8038
intro 8039
gen 8040
gen 8041
gen 8042
gen 8043
mp 354 8003 8044
intro 8045
= 255 159
imp 8047 80
all 8048
imp 8049 80
imp 8050 80
imp 254 8051
imp 8052 80
imp 8053 80
all 8054
imp 8055 80
imp 347 8056
all 8057
= 7 159
imp 8059 80
all 8060
imp 8061 80
+ 7716 5
= 8063 0
imp 8064 80
all 8065
imp 8066 80
imp 8067 80
imp 8062 8068
imp 8069 80
imp 8070 80
all 8071
imp 8072 80
ind 347
+ 55 0
= 8075 0
imp 8076 80
all 8077
imp 8078 80
imp 8079 80
imp 336 8080
imp 8081 80
spec 8071 0 1042
spec 336 1 1042
mp 336 1042 8084
* 184 0
+ 8086 0
= 8087 0
spec 8077 0 1042
* 6 0
+ 8090 0
= 8091 1
mul0 184
law 8093
add0 8086
law 8095
subst 8092 8086 0 8094 8096
mp 8088 8089 8097
intro 8098
mp 8079 8085 8099
intro 8100
mp 8082 8083 8101
intro 8102
mp 8073 8074 8103
= 7 214
imp 8105 80
all 8106
imp 8107 80
+ 225 5
= 8109 237
imp 8110 80
all 8111
imp 8112 80
imp 8113 80
imp 8108 8114
imp 8115 80
imp 8116 80
all 8117
imp 8118 80
mp 341 1042 1042
intro 8120
intro 8121
mp 343 1042 8122
intro 8123
dne 8124
= 7 217
imp 8126 80
all 8127
imp 8128 80
* 217 1
+ 8130 5
= 8131 214
imp 8132 80
all 8133
imp 8134 80
imp 8135 80
imp 8129 8136
imp 8137 80
imp 8138 80
all 8139
imp 8140 80
= 6 237
imp 8142 80
+ 1986 1
= 8144 214
imp 8145 80
all 8146
imp 8147 80
+ 225 159
= 8149 237
imp 8150 80
all 8151
imp 8152 80
imp 8153 80
imp 8148 8154
imp 8155 80
spec 8139 6 1042
= 160 214
imp 8158 80
all 8159
imp 8160 80
= 159 1
imp 8162 80
s 237
+ 8164 1
= 8165 5
imp 8166 80
all 8167
imp 8168 80
imp 8163 8169
imp 7853 8170
spec 201 6 1042
spec 8171 237 8172
mp 8161 8173 1042
mp 8143 8174 1042
mp 8148 1042 8175
+ 242 6
= 8177 159
spec 8151 1 1042
+ 222 159
= 8180 1
s 255
+ 222 17
s 8183
= 8184 184
refl 8182
law 8186
subst 8185 255 17 1042 8187
addS 242 5
law 8189
subst 8181 8182 159 8188 8190
mp 8178 8179 8191
intro 8192
mp 8153 8176 8193
intro 8194
mp 8156 8157 8195
intro 8196
mp 8141 1042 8197
intro 8198
+ 225 0
= 8200 237
imp 8201 80
all 8202
imp 8203 80
imp 8204 80
imp 7637 8205
imp 8206 80
spec 8139 0 1042
spec 336 103 1042
mp 7637 1042 8209
* 237 184
+ 8211 0
= 8212 159
spec 8202 184 1042
* 214 6
+ 8215 0
= 8216 1
+ 242 237
+ 222 214
= 8219 1
+ 61 1
+ 61 159
= 8221 8222
= 1 214
= 1 159
refl 6
law 8226
subst 8225 6 237 1042 8227
refl 237
law 8229
subst 8224 237 6 8228 8230
+ 55 6
refl 8232
law 8233
subst 8223 6 237 8231 8234
subst 8220 8177 159 8191 8235
mulS 237 1
law 8237
add0 8211
law 8239
subst 8217 8211 8218 8238 8240
subst 8217 8218 159 8236 8241
mp 8213 8214 8242
intro 8243
mp 8204 8210 8244
intro 8245
mp 8207 8208 8246
intro 8247
mp 8141 1042 8248
intro 8249
mp 8143 8199 8250
intro 8251
dne 8252
mp 8141 1042 8253
intro 8254
gen 8255
mp 340 8125 8256
intro 8257
dne 8258
intro 8259
mp 254 1042 1042
intro 8261
intro 8262
mp 343 1042 8263
intro 8264
dne 8265
mp 254 8260 8266
mp 8119 1042 8267
intro 8268
gen 8269
mp 346 1042 8270
intro 8271
dne 8272
intro 8273
gen 8274
mp 8058 8104 8275
gen 8276
mp 349 8046 8277
intro 8278
gen 7347
mp 337 8279 8280
intro 8281
+ 7916 17
= 8283 216
imp 8284 80
all 8285
imp 8286 80
imp 8287 80
imp 303 8288
imp 8289 80
* 214 216
s 8291
= 367 8292
imp 8293 80
all 8294
imp 8295 80
* 8292 1
+ 8297 103
= 8298 488
imp 8299 80
all 8300
imp 8301 80
imp 8302 80
imp 8296 8303
imp 8304 80
= 7 8292
imp 8306 80
all 8307
imp 8308 80
+ 8297 5
= 8310 488
imp 8311 80
all 8312
imp 8313 80
imp 8314 80
imp 8309 8315
imp 8316 80
imp 8317 389
imp 8305 8318
= 160 660
imp 8320 80
all 8321
imp 8322 80
* 660 1
+ 8324 17
= 8325 497
imp 8326 80
all 8327
imp 8328 80
imp 8329 80
imp 8323 8330
imp 8331 80
+ 8324 5
= 8333 497
imp 8334 80
all 8335
imp 8336 80
imp 8337 80
imp 664 8338
imp 8339 80
imp 8340 95
imp 8332 8341
all 8342
= 243 542
imp 8344 80
all 8345
imp 8346 80
imp 8347 80
imp 241 8348
imp 8349 80
= 255 542
imp 8351 80
all 8352
imp 8353 80
imp 8354 80
imp 254 8355
imp 8356 80
imp 8357 95
imp 8350 8358
all 8359
all 8360
spec 267 118 1042
spec 8361 269 8362
spec 8343 5 8363
spec 8319 1 8364
* 1 8292
+ 8366 5
= 488 8367
imp 8368 80
all 8369
imp 8370 80
imp 8371 80
imp 8309 8372
imp 8373 80
imp 8374 8317
* 159 488
s 8376
= 7 8377
imp 8378 80
all 8379
imp 8380 80
* 1 8377
+ 8382 5
= 497 8383
imp 8384 80
all 8385
imp 8386 80
imp 8387 80
imp 8381 8388
imp 8389 80
* 8377 1
+ 8391 5
= 8392 497
imp 8393 80
all 8394
imp 8395 80
imp 8396 80
imp 8381 8397
imp 8398 80
imp 8390 8399
all 8400
= 542 276
imp 8402 80
all 8403
imp 8404 80
imp 8405 80
imp 274 8406
imp 8407 80
= 285 542
imp 8409 80
all 8410
imp 8411 80
imp 8412 80
imp 274 8413
imp 8414 80
imp 8408 8415
all 8416
all 8417
spec 296 118 1042
spec 8418 103 8419
spec 8401 17 8420
spec 8375 5 8421
mp 312 8422 1042
mp 8290 8365 8423
spec 8375 1 8421
mp 324 8425 1042
mp 7941 8424 8426
intro 8427
intro 8428
gen 8429
gen 8430
gen 8431
gen 8432
gen 8433
mp 331 8282 8434
intro 8435
mp 282 1042 8006
intro 8437
dne 8438
mp 274 1042 8439
mp 280 1042 1042
intro 8441
intro 8442
mp 282 1042 8443
intro 8444
dne 8445
spec 8285 1 1042
= 8019 1
subst 7819 118 276 1042 7821
subst 8448 276 118 8449 8026
mp 286 8447 8450
intro 8451
mp 8287 1042 8452
intro 8453
gen 8454
mp 279 8446 8455
intro 8456
dne 8457
mp 289 8440 8458
intro 8459
intro 8460
gen 8461
gen 8462
gen 8463
gen 8464
mp 297 8436 8465
intro 8466
imp 227 80
all 8468
= 223 8183
= 6305 1205
imp 8471 7463
spec 7812 17 7813
spec 8472 222 8473
* 217 17
+ 8475 118
= 8476 1
= 488 1
+ 8130 103
+ 8475 103
= 8479 8480
= 8 103
imp 8482 80
all 8483
imp 8484 80
imp 8485 389
imp 112 8486
spec 205 5 1042
spec 8487 1 8488
= 367 217
imp 8490 80
all 8491
imp 8492 80
= 215 1751
imp 8494 80
all 8495
imp 8496 80
* 217 5
+ 8498 103
= 8499 488
+ 8130 118
= 8501 488
imp 8502 195
imp 8500 8503
imp 8497 8504
= 1221 1803
imp 8506 80
all 8507
imp 8508 80
* 1751 5
+ 8510 118
= 8511 497
* 1751 1
+ 8513 216
= 8514 497
imp 8515 195
imp 8512 8516
imp 8509 8517
all 8518
= 2006 1855
imp 8520 80
all 8521
imp 8522 80
* 1803 5
+ 8524 216
= 8525 542
* 1803 1
+ 8527 17
= 8528 542
imp 8529 195
imp 8526 8530
imp 8523 8531
all 8532
all 8533
= 215 687
imp 8535 80
all 8536
imp 8537 80
* 1855 5
+ 8539 103
= 8540 549
* 1855 1
+ 8542 17
= 8543 549
imp 8544 195
imp 8541 8545
imp 8538 8546
all 8547
all 8548
all 8549
all 7743
spec 235 216 1042
spec 8551 118 8552
spec 8550 17 8553
spec 8534 103 8554
spec 8519 1 8555
spec 8505 5 8556
mp 8493 8557 1042
mp 227 8558 1042
mp 224 8559 1042
mp 99 8489 8560
= 1221 1751
imp 8562 80
all 8563
imp 8564 80
= 8476 488
= 8479 488
imp 8567 8485
imp 8566 8568
imp 8565 8569
= 2006 1803
imp 8571 80
all 8572
imp 8573 80
+ 8510 216
= 8575 497
+ 8513 118
= 8577 497
imp 8578 195
imp 8576 8579
imp 8574 8580
all 8581
= 2777 1855
imp 8583 80
all 8584
imp 8585 80
+ 8524 488
= 8587 542
imp 8588 8530
imp 8586 8589
all 8590
all 8591
spec 8550 103 8553
spec 8592 17 8593
spec 8582 5 8594
spec 8570 1 8595
mp 221 8596 1042
mp 224 8597 1042
mp 227 8598 1042
mp 195 8561 8599
subst 1477 5 1 8600 1604
subst 1608 1 5 8601 1723
refl 8183
law 8603
subst 8481 5 1 8602 8604
= 1 8499
refl 226
law 8607
subst 8606 226 216 1042 8608
subst 8478 226 8183 8605 8609
subst 8477 216 8183 8610 1042
mp 8470 8474 8611
mp 7436 1042 8612
intro 8613
gen 8614
mp 8469 1042 8615
intro 8616
dne 8617
mp 37 1042 8618
intro 8619
gen 8620
mp 246 1042 8621
intro 8622
dne 8623
intro 8624
mp 259 1042 1042
intro 8626
intro 8627
mp 261 1042 8628
intro 8629
dne 8630
mp 259 8625 8631
intro 8632
mp 261 1042 8263
intro 8634
dne 8635
mp 254 8633 8636
intro 8637
mp 262 8638 1042
intro 8639
mp 247 1042 1042
intro 8641
intro 8642
mp 249 1042 8643
intro 8644
dne 8645
mp 247 8640 8646
intro 8647
mp 241 1042 1042
intro 8649
intro 8650
mp 249 1042 8651
intro 8652
dne 8653
mp 241 8648 8654
intro 8655
mp 250 8656 1042
intro 8657
intro 8658
gen 8659
gen 8660
gen 8661
gen 8662
mp 268 8467 8663
intro 8664
s 8476
+ 8666 1
= 8667 8476
imp 8668 80
all 8669
imp 8670 80
spec 172 223 1042
+ 8499 1
= 8673 8476
imp 8674 80
all 8675
imp 8676 80
= 8667 8499
imp 8678 80
all 8679
imp 8680 80
* 1751 103
+ 8682 216
s 8683
+ 8684 1
* 1751 17
+ 8686 118
= 8685 8687
imp 8688 80
all 8689
imp 8690 80
+ 8687 1
= 8692 5
imp 8693 80
all 8694
imp 8695 80
= 8685 5
imp 8697 80
all 8698
imp 8699 80
imp 8696 8700
imp 8691 8701
* 1803 118
+ 8703 488
s 8704
+ 8705 1
= 8706 17
imp 8707 80
all 8708
imp 8709 80
= 8706 5
imp 8711 80
all 8712
imp 8713 80
imp 99 8714
imp 8710 8715
all 8716
s 223
spec 116 8718 1042
spec 8717 226 8719
spec 8702 223 8720
+ 8475 217
+ 8722 1
= 8723 8499
imp 8724 80
all 8725
imp 8726 80
= 8667 8722
imp 8728 80
all 8729
imp 8730 80
+ 8682 1751
= 8685 8732
imp 8733 80
all 8734
imp 8735 80
+ 8732 1
= 8737 5
imp 8738 80
all 8739
imp 8740 80
imp 8741 8700
imp 8736 8742
spec 8717 8219 8719
spec 8743 226 8744
+ 8475 214
+ 8746 1
= 8747 8722
imp 8748 80
all 8749
imp 8750 80
= 8667 8746
imp 8752 80
all 8753
imp 8754 80
+ 8682 217
= 8685 8756
imp 8757 80
all 8758
imp 8759 80
+ 8756 1
= 8761 5
imp 8762 80
all 8763
imp 8764 80
imp 8765 8700
imp 8760 8766
+ 222 237
spec 8717 8768 8719
spec 8767 8219 8769
= 8718 8768
= 8666 1
imp 8772 8700
spec 101 8718 1042
spec 8773 8768 8774
= 1 8746
addS 222 103
law 8777
refl 8768
law 8779
subst 8776 8768 8718 8778 8780
mp 8771 8775 8781
mp 8755 8770 8782
+ 8475 1
= 8784 8475
imp 8785 80
all 8786
imp 8787 80
+ 8682 1
= 8789 8682
imp 8790 80
all 8791
imp 8792 80
+ 8682 5
= 8761 8794
imp 8795 80
all 8796
imp 8797 80
imp 6690 8798
imp 8793 8799
+ 8703 1
= 8801 8703
imp 8802 80
all 8803
imp 8804 80
+ 8703 17
+ 8806 1
+ 8703 5
= 8807 8808
imp 8809 80
all 8810
imp 8811 80
imp 99 8812
imp 8805 8813
all 8814
* 1855 216
+ 8816 1
= 8817 103
imp 8818 80
all 8819
imp 8820 80
+ 8816 17
+ 8822 1
= 8823 126
imp 8824 80
all 8825
imp 8826 80
imp 99 8827
imp 8821 8828
all 8829
all 8830
spec 135 222 1042
spec 8831 222 8832
spec 8815 237 8833
spec 8800 214 8834
spec 83 222 1042
mp 8788 8835 8836
mp 221 8837 1042
mp 8751 8783 8838
mp 8731 8745 8839
+ 8498 1
= 8841 8499
imp 8842 80
all 8843
imp 8844 80
= 8723 8498
imp 8846 80
all 8847
imp 8848 80
= 8737 8686
imp 8850 80
all 8851
imp 8852 80
+ 8686 1
= 8854 5
imp 8855 80
all 8856
imp 8857 80
imp 8858 8741
imp 8853 8859
+ 8703 1803
+ 8861 1
= 8862 17
imp 8863 80
all 8864
imp 8865 80
= 8862 5
imp 8867 80
all 8868
imp 8869 80
imp 99 8870
imp 8866 8871
all 8872
spec 116 8219 1042
spec 8873 225 8874
spec 8860 226 8875
* 217 159
+ 8877 1
= 8878 8498
imp 8879 80
all 8880
imp 8881 80
= 8723 8877
imp 8883 80
all 8884
imp 8885 80
* 1751 237
= 8737 8887
imp 8888 80
all 8889
imp 8890 80
+ 8887 1
= 8892 5
imp 8893 80
all 8894
imp 8895 80
imp 8896 8741
imp 8891 8897
spec 8873 8215 8874
spec 8898 225 8899
= 8219 8215
= 8722 1
imp 8902 8741
spec 101 8219 1042
spec 8903 8215 8904
= 1 8877
mulS 214 5
law 8907
refl 8215
law 8909
subst 8906 8215 8219 8908 8910
mp 8901 8905 8911
mp 8886 8900 8912
= 1221 217
imp 8914 80
all 8915
imp 8916 80
= 2006 1751
imp 8918 80
all 8919
imp 8920 80
= 8892 8510
imp 8922 80
all 8923
imp 8924 80
imp 7853 8925
imp 8921 8926
= 2777 1803
imp 8928 80
all 8929
imp 8930 80
* 1803 17
+ 8932 1
= 8933 8524
imp 8934 80
all 8935
imp 8936 80
imp 99 8937
imp 8931 8938
all 8939
* 1855 17
+ 8941 1
= 8942 139
imp 8943 80
all 8944
imp 8945 80
imp 99 8946
imp 6662 8947
all 8948
all 8949
spec 148 214 1042
spec 8950 214 8951
spec 8940 6 8952
spec 8927 1 8953
spec 83 214 1042
mp 8917 8954 8955
mp 177 8956 1042
mp 8882 8913 8957
mp 8849 8876 8958
= 226 226
spec 8843 17 1042
mp 8960 8961 8608
intro 8962
mp 8845 8959 8963
mp 8727 8840 8964
mp 8681 8721 8965
= 226 223
= 8499 1
imp 8968 8696
spec 101 226 1042
spec 8969 223 8970
= 1 8476
refl 223
law 8973
subst 8972 223 216 1042 8974
subst 8968 216 223 8975 1042
mp 8967 8971 8976
mp 8677 8966 8977
mp 8671 8672 8978
intro 8979
imp 195 80
spec 212 1 1042
spec 211 5 8982
mp 8981 8983 1042
mp 177 8980 8984
intro 8985
dne 8986
intro 8987
intro 8988
intro 8989
gen 8990
gen 8991
gen 8992
gen 8993
gen 8994
gen 8995
mp 236 8665 8996
intro 8997
imp 1608 80
spec 201 1 1042
spec 200 5 9000
imp 112 80
imp 9002 8485
spec 197 5 1042
spec 9003 1 9004
mp 191 9005 1042
mp 195 9001 9006
imp 389 112
spec 101 5 1042
spec 9008 1 9009
subst 1608 1 5 1042 1723
mp 95 9010 9011
mp 99 1042 9012
intro 9013
mp 8999 9007 9014
intro 9015
gen 9016
gen 9017
mp 213 8998 9018
intro 9019
= 160 17
imp 9021 80
all 9022
imp 9023 80
spec 172 5 1042
imp 99 7853
imp 467 9026
= 215 17
imp 9028 80
all 9029
imp 9030 80
imp 99 7641
imp 9031 9032
all 9033
spec 116 6 1042
spec 9034 1 9035
spec 9027 5 9036
imp 390 7853
imp 112 9038
spec 201 5 1042
spec 9039 1 9040
mp 99 9041 1042
mp 178 9042 1042
mp 177 9037 9043
mp 195 9044 1042
mp 9024 9025 9045
intro 9046
dne 9047
intro 9048
intro 9049
gen 9050
gen 9051
mp 206 9020 9052
intro 9053
mp 183 7903 1042
spec 473 1 1042
= 7251 1
= 1 124
refl 126
law 9059
subst 9058 126 17 1042 9060
subst 1344 17 126 9061 1472
= 7251 119
subst 1477 5 184 1042 1604
+ 51 1205
+ 103 184
+ 118 6
= 1 9067
= 9067 1
+ 103 332
+ 51 5
+ 118 9071
= 9072 1
+ 51 104
+ 51 7197
= 9075 332
spec 6386 1 6387
refl 9074
law 9078
subst 9076 104 1205 9077 9079
+ 118 332
+ 51 119
= 9081 9082
spec 6226 51 6227
spec 9083 1 9084
subst 9073 9074 9065 9080 9085
= 9067 119
= 6 1
spec 15 1 1042
spec 14 51 9089
+ 5 51
= 1 9091
= 9091 1
s 1730
+ 5 0
s 9095
= 9096 184
add0 1
law 9098
refl 9094
law 9100
subst 9097 1730 1 9099 9101
addS 1 0
law 9103
subst 9093 9094 184 9102 9104
refl 7091
law 9106
subst 9092 7091 184 9105 9107
subst 9088 7091 332 9090 9108
refl 9066
law 9110
subst 9087 184 332 9109 9111
subst 9069 9070 9065 9086 9112
subst 9068 9066 9065 9113 9111
+ 51 103
+ 9115 1
+ 51 118
+ 9117 5
= 9118 1
+ 9117 1
= 9120 9082
+ 9071 1
+ 51 8
= 9122 9123
all 9124
spec 23 51 1042
spec 9125 103 9126
spec 9121 1 9127
subst 9119 9074 9065 9080 9128
= 7251 13
= 214 1
+ 103 51
spec 6386 51 6387
+ 118 51
= 1 9134
= 9134 1
+ 103 0
s 9137
+ 118 0
s 9139
= 9140 184
add0 103
law 9142
refl 9138
law 9144
subst 9141 9137 103 9143 9145
addS 103 0
law 9147
subst 9136 9138 237 9146 9148
refl 9132
law 9150
subst 9135 9132 237 9149 9151
subst 9131 9132 9115 9133 9152
refl 367
law 9154
subst 9130 237 9115 9153 9155
subst 9057 9116 9065 9129 9156
subst 9057 9065 9066 9114 9157
subst 9063 184 5 9064 9158
subst 9057 126 17 9062 9159
mp 464 9056 9160
intro 9161
mp 475 1042 9162
intro 9163
gen 9164
mp 187 9055 9165
intro 9166
dne 9167
mp 467 1042 9168
intro 9169
= 103 104
= 1 9137
+ 17 0
add0 17
law 9174
refl 9173
law 9176
subst 9172 9173 17 9175 9177
subst 9171 0 1 7906 9178
subst 1384 25 5 1042 9179
mp 37 1042 9180
intro 9181
dne 9182
mp 467 1042 9183
intro 9184
mp 183 9170 9185
intro 9186
dne 9187
mp 467 1042 9188
intro 9189
gen 9190
mp 98 1042 9191
intro 9192
dne 9193
intro 9194
intro 9195
gen 9196
gen 9197
mp 202 9054 9198
intro 9199
imp 177 80
= 8 159
imp 9202 80
all 9203
imp 9204 80
imp 9201 9205
all 9206
imp 197 9207
all 9208
imp 88 80
= 8 0
imp 9211 80
all 9212
imp 9213 80
imp 9210 9214
all 9215
ind 197
mp 88 1042 7346
intro 9218
dne 9219
intro 9220
gen 9221
mp 9216 9217 9222
= 25 237
imp 9224 80
all 9225
imp 9226 80
= 8 214
imp 9228 80
all 9229
imp 9230 80
spec 166 1 1042
spec 165 17 9232
= 119 5
imp 9234 80
all 9235
imp 9236 80
imp 9237 80
imp 9238 7705
spec 9239 1 1042
imp 9237 7664
spec 166 17 1042
spec 9241 1 9242
mp 112 9243 1042
subst 7641 184 5 9064 9244
mp 467 1042 9245
intro 9246
mp 9002 9240 9247
mp 8485 9233 9248
subst 9231 184 5 9064 9249
mp 9227 1042 9250
intro 9251
gen 9252
mp 187 9055 9253
intro 9254
dne 9255
mp 9205 1042 9256
intro 9257
= 8 237
imp 9259 80
all 9260
imp 9261 80
spec 88 6 1042
subst 9262 0 1 7906 9263
mp 9205 1042 9264
intro 9265
mp 183 9258 9266
intro 9267
dne 9268
intro 9269
gen 9270
intro 9271
gen 9272
mp 9209 9223 9273
mp 198 9200 9274
intro 9275
= 184 0
imp 9277 80
= 6 184
imp 9279 80
all 9280
imp 9281 80
imp 9278 9282
imp 189 9283
all 9284
= 0 0
imp 9286 80
= 0 184
imp 9288 80
all 9289
imp 9290 80
imp 9287 9291
ind 189
mp 9286 1042 7395
intro 9294
dne 9295
intro 9296
mp 9292 9293 9297
= 184 184
spec 9280 1 1042
refl 184
law 9301
mp 9299 9300 9302
intro 9303
intro 9304
intro 9305
gen 9306
mp 9285 9298 9307
mp 190 9276 9308
intro 9309
mp 177 9037 1042
spec 101 1 1042
spec 100 5 9312
subst 1477 5 1 1042 1604
mp 1608 9313 9314
mp 195 9311 9315
mp 9024 9025 9316
intro 9317
intro 9318
gen 9319
gen 9320
mp 181 9310 9321
intro 9322
nz 1
law 9324
+ 5 184
= 9326 9095
+ 1 6
= 9328 1730
= 6 0
imp 9329 9330
+ 1 159
= 9332 13
= 159 5
imp 9333 9334
all 9335
spec 46 184 1042
spec 9336 0 9337
spec 9331 5 9338
+ 17 6
= 9340 1
+ 159 5
= 9342 1
= 1 9173
add0 5
law 9345
refl 9095
law 9347
subst 9344 9095 5 9346 9348
subst 9343 5 9095 9349 1042
+ 51 13
= 1 9342
+ 51 17
+ 9353 5
= 9354 1
+ 51 18
= 9356 332
= 25 42
spec 15 5 1042
spec 9358 1 9359
refl 9123
law 9361
subst 9357 8 13 9360 9362
+ 9353 1
+ 51 25
= 9364 9365
spec 9125 5 9126
spec 9366 1 9367
subst 9355 9123 9351 9363 9368
= 9342 13
spec 9358 51 9359
+ 17 51
= 1 9372
= 9372 1
s 9173
= 9375 184
refl 9096
law 9377
subst 9376 9095 5 9346 9378
addS 5 0
law 9380
subst 9374 9096 6 9379 9381
refl 9091
law 9383
subst 9373 9091 6 9382 9384
subst 8162 9091 9071 9371 9385
refl 7
law 9387
subst 9370 6 9071 9386 9388
subst 9343 9122 9351 9369 9389
subst 9352 7 9351 9390 9388
+ 5 332
+ 17 9071
= 9393 1
+ 17 332
= 9395 9365
+ 103 8
+ 5 104
= 9397 9398
all 9399
spec 34 5 1042
spec 9400 51 9401
spec 9396 1 9402
subst 9394 9123 9351 9363 9403
= 9340 25
refl 9326
law 9406
subst 9405 184 332 9109 9407
subst 9341 9392 9351 9404 9408
subst 9341 9351 7 9391 9409
subst 9341 7 9095 9350 9410
mp 9327 9339 9411
mp 9277 9325 9412
mp 80 1042 9413
intro 9414
gen 9415
mp 170 1042 9416
intro 9417
dne 9418
intro 9419
gen 9420
mp 173 9323 9421
intro 9422
spec 7694 1 1042
= 7174 184
= 1 126
refl 25
law 9427
subst 9426 25 5 1042 9428
subst 1477 5 25 9429 1604
+ 51 42
= 1 458
= 458 1
+ 42 51
+ 5 103
+ 9435 51
= 9436 1
+ 1 9353
= 9392 9123
spec 34 1 1042
spec 33 51 9440
spec 9439 17 9441
+ 1 9372
+ 5 9132
= 9444 8
= 104 1205
spec 15 17 1042
spec 9446 51 9447
refl 9443
law 9449
subst 9445 9372 9353 9448 9450
+ 9435 1
= 9452 9398
spec 23 1 1042
spec 22 17 9454
spec 9453 51 9455
subst 9437 9443 9438 9451 9456
subst 9437 9438 9431 9442 9457
s 42
= 1 9436
+ 42 0
s 9461
+ 9435 0
s 9463
= 9464 184
add0 42
law 9466
refl 9462
law 9468
subst 9465 9461 42 9467 9469
addS 42 0
law 9471
subst 9437 9462 9459 9470 9472
refl 9434
law 9474
subst 9460 9434 9459 9473 9475
= 458 184
spec 9446 1 9447
refl 7298
law 9479
subst 9477 25 42 9478 9480
subst 9433 9459 9434 9476 9481
subst 9433 9434 9431 9458 9482
subst 9432 7298 9431 9483 9480
+ 9115 5
= 9485 1
+ 51 126
= 9487 332
refl 9365
law 9489
subst 9488 25 42 9478 9490
= 9116 9074
spec 9125 17 9126
spec 9492 1 9493
subst 9486 9365 9431 9491 9494
= 7174 13
= 237 1
= 1 9132
= 9132 1
= 9138 184
refl 9375
law 9501
subst 9500 9173 17 9175 9502
addS 17 0
law 9504
subst 9499 9375 159 9503 9505
refl 9372
law 9507
subst 9498 9372 159 9506 9508
subst 9497 9372 9353 9448 9509
refl 160
law 9511
subst 9496 159 9353 9510 9512
subst 7303 9364 9431 9495 9513
subst 7303 9431 7298 9484 9514
subst 9425 25 5 9430 9515
mp 161 9424 9516
intro 9517
mp 7696 1042 9518
intro 9519
gen 9520
mp 98 1042 9521
intro 9522
dne 9523
intro 9524
gen 9525
gen 9526
mp 167 9423 9527
intro 9528
spec 121 1 1042
+ 104 5
= 9531 18
+ 7197 1
= 9533 104
= 7197 103
imp 9534 9535
+ 216 17
+ 9537 1
= 9538 8
= 9537 5
imp 9539 9540
all 9541
spec 40 104 1042
spec 9542 17 9543
spec 9536 5 9544
+ 7197 17
= 9546 1
+ 1 9435
+ 124 5
= 1 9549
= 9549 1
+ 17 118
+ 9552 5
= 9553 1
+ 5 1205
spec 9400 1 9401
spec 32 103 9556
+ 17 7197
= 9558 25
refl 9398
law 9560
subst 9559 104 1205 9077 9561
+ 9552 1
+ 17 119
= 9563 9564
= 150 9397
all 9566
spec 23 5 1042
spec 9567 103 9568
spec 9565 1 9569
subst 9554 9398 9555 9562 9570
subst 9554 9555 9548 9557 9571
= 9549 13
spec 6386 5 6387
refl 150
law 9575
subst 9573 126 9435 9574 9576
subst 9551 9452 9548 9572 9577
subst 9550 150 9548 9578 9576
+ 5 118
+ 9580 17
= 9581 1
+ 1 126
+ 5 124
= 9584 8
refl 9583
law 9586
subst 9585 126 9435 9574 9587
+ 9580 1
+ 5 119
= 9589 9590
spec 22 103 9454
spec 9591 5 9592
subst 9582 9583 9548 9588 9593
= 9546 42
refl 9531
law 9596
subst 9595 104 1205 9077 9597
subst 9547 1206 9548 9594 9598
subst 9547 9548 150 9579 9599
subst 9547 150 18 1042 9600
mp 9532 9545 9601
mp 105 9530 9602
intro 9603
mp 123 1042 9604
intro 9605
gen 9606
mp 153 1042 9607
intro 9608
dne 9609
intro 9610
gen 9611
gen 9612
gen 9613
mp 158 9529 9614
intro 9615
= 7458 137
imp 9617 80
all 9618
imp 9619 80
+ 493 1
= 9621 7457
imp 9622 80
all 9623
imp 9624 80
* 5 103
* 118 1
+ 9626 9627
+ 7457 9628
= 9629 137
spec 9623 9628 1042
* 17 118
+ 9632 61
+ 493 9633
= 9634 7854
+ 488 17
= 1 9636
refl 6268
law 9638
subst 9637 6268 118 1042 9639
subst 7819 118 6268 9640 7821
* 9636 5
+ 9632 9642
+ 493 9643
* 9636 1
= 9644 9645
= 1 7197
refl 104
law 9648
subst 9647 104 17 1042 9649
subst 1344 17 104 9650 1472
= 9644 1
+ 9626 2059
+ 7879 9653
+ 61 9654
* 6268 104
* 9636 7197
= 1 9657
= 9657 1
+ 5 216
* 9660 1205
+ 17 488
* 9662 9580
= 9663 1
+ 61 9626
+ 7879 2059
+ 9665 9666
* 5 17
+ 9668 9632
* 5 488
+ 9670 4490
+ 9669 9671
= 9672 1
+ 9626 9666
+ 61 9674
+ 9632 9671
+ 9668 9676
+ 9668 1
= 9677 9678
+ 9670 1
+ 9632 9680
+ 9632 1
+ 9670 9682
= 9681 9683
+ 2059 8
+ 5 2060
= 9685 9686
all 9687
spec 34 9626 1042
spec 9688 7879 9689
spec 9684 2059 9690
refl 9675
law 9692
subst 9679 9674 9654 9691 9693
+ 9669 1
+ 9668 9682
= 9695 9696
* 17 103
+ 9698 5
+ 9699 1
+ 9698 8
= 9700 9701
all 9702
spec 23 61 1042
spec 9703 9626 9704
spec 9697 9666 9705
subst 9673 9675 9655 9694 9706
* 5 1205
* 216 1205
+ 9708 9709
* 17 9580
* 488 9580
+ 9711 9712
= 9713 1
+ 9665 9709
+ 9669 9712
= 9716 9695
= 9712 1
* 216 1
+ 9719 7457
+ 489 493
= 9721 1
+ 7879 7457
+ 9670 493
= 9724 9680
* 488 1
* 1 488
= 9726 9727
spec 63 216 1042
spec 9728 103 9729
refl 9723
law 9731
subst 9725 7457 2059 9730 9732
+ 1 493
= 9721 9734
spec 9728 1 9729
refl 9720
law 9737
subst 9735 9719 7879 9736 9738
subst 9722 9723 9666 9733 9739
* 488 8
+ 489 9726
= 9741 9742
* 497 8
+ 7488 6288
= 9744 9745
all 9746
spec 71 216 1042
spec 9747 1 9748
spec 9743 103 9749
subst 9718 9720 9666 9740 9750
refl 9715
law 9752
subst 9717 9709 9666 9751 9753
+ 1 9712
= 9713 9755
= 9711 1
+ 56 9626
+ 66 9632
+ 1 9632
= 9759 9760
* 1 17
= 67 9762
spec 63 5 1042
spec 9763 1 9764
refl 9758
law 9766
subst 9761 56 61 9765 9767
* 103 8
* 103 1
+ 139 9770
= 9769 9771
all 9772
spec 71 5 1042
spec 9773 1 9774
spec 69 103 9775
subst 9757 9758 9665 9768 9776
refl 9710
law 9778
subst 9756 9708 9665 9777 9779
subst 9714 9715 9667 9754 9780
* 9662 1
+ 67 9726
= 9782 9783
* 126 1
+ 9770 56
= 9785 9786
all 9787
spec 77 5 1042
spec 9788 216 9789
spec 9784 1205 9790
subst 9664 9710 9667 9781 9791
subst 9664 9667 9655 9707 9792
* 9660 104
* 9662 7197
= 9795 9782
refl 9794
law 9797
subst 9796 104 1205 9077 9798
* 1 7197
= 9657 9800
spec 6427 5 6428
refl 9656
law 9803
subst 9801 6268 9660 9802 9804
subst 9659 9794 9661 9799 9805
subst 9659 9661 9655 9793 9806
subst 9658 9656 9655 9807 9804
+ 7879 9626
+ 61 9809
+ 2059 9810
+ 9670 9632
+ 9668 9812
+ 4490 9813
= 9814 1
+ 2059 9809
+ 61 9816
+ 4490 9812
+ 9668 9818
= 9819 9678
= 9818 1
+ 2059 9626
+ 7879 9822
+ 4490 9632
+ 9670 9824
= 9825 9680
+ 4490 1
+ 1 4490
= 9827 9828
spec 15 2059 1042
spec 9829 9626 9830
refl 9823
law 9832
subst 9826 9822 9653 9831 9833
+ 4490 9680
+ 9670 9827
= 9835 9836
+ 4538 8
+ 5 6282
= 9838 9839
all 9840
spec 34 2059 1042
spec 9841 7879 9842
spec 9837 9626 9843
subst 9821 9823 9654 9834 9844
refl 9817
law 9846
subst 9820 9816 9654 9845 9847
+ 4490 9678
+ 9668 9827
= 9849 9850
spec 9841 61 9842
spec 9851 9809 9852
subst 9815 9817 9655 9848 9853
* 6268 1
+ 9626 9855
+ 2059 9856
+ 4490 9643
= 9858 9827
= 9643 1
+ 61 7879
+ 9626 9861
+ 9668 9670
+ 9632 9863
= 9864 1
+ 9626 7879
+ 61 9866
+ 9632 9670
+ 9668 9868
= 9869 9678
= 9682 9760
spec 15 9626 1042
spec 9871 7879 9872
refl 9867
law 9874
subst 9870 9866 9809 9873 9875
+ 9632 9678
= 9877 9696
spec 9688 61 9689
spec 9878 7879 9879
subst 9865 9867 9810 9876 9880
= 9643 9682
= 9642 1
* 9660 1
* 9662 5
= 9885 1
+ 56 9719
+ 66 489
= 9888 1
+ 61 9719
+ 9668 489
= 9891 9678
refl 9890
law 9893
subst 9892 9719 7879 9736 9894
+ 1 489
= 9888 9896
refl 9887
law 9898
subst 9897 56 61 9765 9899
subst 9889 9890 9861 9895 9900
spec 9784 1 9790
subst 9886 9887 9861 9901 9902
= 9642 61
refl 9855
law 9905
subst 9904 6268 9660 9802 9906
subst 9883 9884 9861 9903 9907
refl 9856
law 9909
subst 9882 9855 9861 9908 9910
subst 9860 9862 9810 9881 9911
refl 9857
law 9913
subst 9859 9856 9810 9912 9914
+ 1 9643
= 9644 9916
+ 7457 9856
refl 9918
law 9919
subst 9917 7457 2059 9730 9920
subst 9652 9857 9811 9915 9921
subst 9652 9811 9655 9854 9922
subst 9652 9655 9656 9808 9923
subst 9646 104 17 9651 9924
subst 9635 6268 118 9641 9925
mp 9630 9631 9926
intro 9927
mp 9625 1042 9928
intro 9929
gen 9930
mp 107 1042 9931
intro 9932
dne 9933
mp 9620 1042 9934
intro 9935
gen 9936
mp 122 1042 9937
intro 9938
dne 9939
intro 9940
intro 9941
gen 9942
gen 9943
gen 9944
gen 9945
mp 149 9616 9946
intro 9947
+ 7141 1
= 9949 124
imp 9950 80
all 9951
imp 9952 80
+ 7160 1
= 9954 7141
imp 9955 80
all 9956
imp 9957 80
+ 7141 8
= 9959 124
spec 9956 8 1042
+ 7160 18
= 9962 1205
+ 9636 1
= 9962 9964
= 9962 1
+ 103 216
+ 5 9967
+ 1 9968
+ 6268 104
+ 9636 7197
= 1 9971
= 9971 1
+ 9660 1205
+ 9662 9580
= 9975 1
+ 1 9967
+ 5 9977
spec 32 9967 9556
+ 216 1205
+ 5 9980
+ 488 9580
+ 17 9982
= 9983 25
= 9982 1
+ 1 7141
+ 5 7160
= 9987 8
spec 6427 103 6428
refl 9986
law 9990
subst 9988 7141 9967 9989 9991
spec 7066 1 7067
spec 6736 103 9993
subst 9985 9986 9977 9992 9994
refl 9981
law 9996
subst 9984 9980 9977 9995 9997
+ 9662 1
+ 17 4551
= 9999 10000
spec 9567 216 9568
spec 10001 1205 10002
subst 9976 9981 9978 9998 10003
subst 9976 9978 9969 9979 10004
+ 9660 104
+ 9662 7197
= 10007 9999
refl 10006
law 10009
subst 10008 104 1205 9077 10010
+ 1 7197
= 9971 10012
refl 9970
law 10014
subst 10013 6268 9660 9802 10015
subst 9973 10006 9974 10011 10016
subst 9973 9974 9969 10005 10017
subst 9972 9970 9969 10018 10015
+ 9967 13
+ 118 488
+ 5 17
+ 10021 10022
= 10023 1
+ 1 9660
+ 103 10025
+ 5 9662
+ 118 10027
= 10028 1
+ 103 9660
+ 1 10030
+ 118 9662
+ 5 10032
= 10033 8
+ 118 25
= 10035 9564
spec 6226 5 6227
spec 10036 216 10037
refl 10031
law 10039
subst 10034 10030 9968 10038 10040
+ 118 8
= 10042 9590
spec 6226 1 6227
spec 10043 9660 10044
subst 10029 10031 9969 10041 10045
+ 216 13
+ 103 10047
+ 488 10022
+ 118 10049
= 10050 119
= 10049 1
+ 1 6268
+ 5 9636
= 10054 8
refl 10053
law 10056
subst 10055 6268 9660 9802 10057
spec 6736 5 9993
subst 10052 10053 10025 10058 10059
refl 10048
law 10061
subst 10051 10047 10025 10060 10062
+ 10021 1
+ 118 4551
= 10064 10065
spec 6271 216 6272
spec 10066 13 10067
subst 10024 10048 10026 10063 10068
subst 10024 10026 9969 10046 10069
+ 9967 8
+ 10021 18
= 10072 10064
refl 10071
law 10074
subst 10073 8 13 9360 10075
+ 1 18
= 9962 10077
refl 9959
law 10079
subst 10078 7141 9967 9989 10080
subst 9966 10071 10020 10076 10081
subst 9966 10020 9969 10070 10082
subst 9966 9969 9970 10019 10083
subst 9965 104 17 9651 10084
subst 9963 6268 118 9641 10085
mp 9960 9961 10086
intro 10087
mp 9958 1042 10088
intro 10089
gen 10090
mp 107 1042 10091
intro 10092
dne 10093
mp 9953 1042 10094
intro 10095
gen 10096
mp 122 1042 10097
intro 10098
dne 10099
intro 10100
intro 10101
gen 10102
gen 10103
gen 10104
gen 10105
mp 136 9948 10106
intro 10107
= 119 17
imp 10109 80
all 10110
imp 10111 80
= 10042 17
spec 7682 8 1042
+ 216 18
= 10115 1
= 10115 13
= 1 9537
refl 7197
law 10119
subst 10118 7197 103 1042 10120
subst 1208 103 7197 10121 1340
+ 1 9580
+ 9537 5
= 1 10124
= 10124 1
+ 17 216
+ 10127 5
= 10128 1
+ 5 6305
spec 32 118 9556
+ 17 6268
= 10132 25
spec 6876 1 6877
refl 9590
law 10135
subst 10133 119 6305 10134 10136
+ 10127 1
+ 17 4501
= 10138 10139
spec 9567 118 9568
spec 10140 1 10141
subst 10129 9590 10130 10137 10142
subst 10129 10130 10123 10131 10143
= 10124 13
spec 6876 5 6877
refl 9533
law 10147
subst 10145 7197 9580 10146 10148
subst 10126 9589 10123 10144 10149
subst 10125 9533 10123 10150 10148
+ 118 13
+ 216 10022
= 10153 1
+ 5 9537
= 10155 8
refl 10012
law 10157
subst 10156 7197 9580 10146 10158
spec 6737 1 6738
spec 6225 5 10160
subst 10154 10012 10123 10159 10161
= 10115 4501
refl 10042
law 10164
subst 10163 8 13 9360 10165
subst 10116 10152 10123 10162 10166
subst 10116 10123 9533 10151 10167
subst 10117 7197 103 10122 10168
subst 10116 104 17 9651 10169
mp 10113 10114 10170
intro 10171
mp 7684 1042 10172
intro 10173
gen 10174
mp 107 1042 10175
intro 10176
dne 10177
mp 10112 1042 10178
intro 10179
gen 10180
mp 107 1042 10181
intro 10182
dne 10183
intro 10184
intro 10185
gen 10186
gen 10187
gen 10188
mp 117 10108 10189
intro 10190
= 9095 1
spec 97 0 1042
= 9173 1
subst 10194 5 1 1042 9346
mp 10192 10193 10195
intro 10196
intro 10197
gen 10198
gen 10199
mp 102 10191 10200
intro 10201
= 7091 184
spec 91 51 1042
= 1 6
subst 10205 184 332 9109 9302
subst 9093 332 184 10206 9090
mp 10203 10204 10207
intro 10208
gen 10209
mp 94 10202 10210
intro 10211
spec 86 1 1042
spec 3 1 1042
mp 3 10213 10214
intro 10215
gen 10216
mp 89 10212 10217
intro 10218
= 1730 1
spec 81 0 1042
mp 10220 10221 9099
intro 10222
gen 10223
mp 84 10219 10224
intro 10225
* 674 5
= 10227 1
* 1 18
* 5 674
= 10230 1
+ 9762 61
+ 9626 9668
= 10233 1
+ 67 61
+ 139 9668
= 10236 426
spec 63 1 1042
spec 62 5 10238
refl 10235
law 10240
subst 10237 61 56 10239 10241
+ 1 9668
= 10233 10243
spec 62 17 10238
refl 10232
law 10246
subst 10244 9762 67 10245 10247
subst 10234 10235 74 10242 10248
* 5 104
+ 9626 56
= 10250 10251
spec 71 1 1042
spec 70 17 10253
spec 10252 5 10254
subst 10231 10232 74 10249 10255
* 674 1
* 1 674
= 10257 10258
spec 63 18 1042
spec 10259 1 10260
subst 10228 10229 74 10256 10261
gen 10262
gen 10263
gen 10264
mp 78 10226 10265
intro 10266
* 17 9326
* 17 184
+ 66 10269
= 10268 10270
imp 69 10271
all 10272
* 5 1730
* 5 0
+ 56 10275
= 10274 10276
ind 69
* 17 9095
= 10279 1
= 66 1
+ 56 0
+ 66 0
= 10283 448
* 17 0
= 1 10285
mul0 5
law 10287
refl 10275
law 10289
subst 10286 10275 0 10288 10290
refl 10282
law 10292
subst 10284 0 10275 10291 10293
= 1 10283
add0 56
law 10296
subst 10295 10282 56 10297 10293
subst 10281 10282 10276 10294 10298
= 10279 67
refl 10274
law 10301
subst 10300 1730 1 9099 10302
subst 10280 56 10276 10299 10303
mp 10277 10278 10304
* 103 9340
= 10306 1
* 17 9
* 103 6600
= 10309 1
+ 65 17
* 103 18
+ 10312 103
= 10313 1
+ 68 17
+ 412 139
+ 10316 103
= 10317 1
+ 67 17
+ 66 10319
+ 139 103
+ 412 10321
= 10322 413
* 103 6
= 1 10324
mulS 17 1
law 10326
refl 10269
law 10328
subst 10325 10269 10319 10327 10329
refl 10320
law 10331
subst 10323 10319 10269 10330 10332
+ 10316 1
+ 412 426
= 10334 10335
+ 7438 1
+ 372 8
= 10337 10338
all 10339
spec 23 66 1042
spec 10340 67 10341
spec 10336 17 10342
subst 10318 10320 10270 10333 10343
= 10313 1205
refl 10311
law 10346
subst 10345 65 68 1042 10347
subst 10314 10315 10270 10344 10348
mulS 17 8
law 10350
subst 10310 10311 10270 10349 10351
= 10306 9770
addS 5 1
law 10354
refl 10268
law 10356
subst 10353 9326 9 10355 10357
subst 10307 10308 10270 10352 10358
intro 10359
gen 10360
mp 10273 10305 10361
gen 10362
gen 10363
mp 72 10267 10364
intro 10365
* 5 184
= 10367 7928
imp 62 10368
all 10369
* 1 0
= 10371 48
ind 62
= 10275 1
* 0 5
= 1 10375
spec 49 1 1042
refl 48
law 10378
subst 10376 48 0 10377 10379
mul0 1
law 10381
subst 10374 0 48 10380 10382
mp 10372 10373 10383
* 17 6
= 10385 1
+ 56 5
+ 66 17
= 10388 1
+ 61 5
* 6 17
= 1 10391
spec 59 1 1042
spec 58 5 10393
refl 7928
law 10395
subst 10392 7928 10390 10394 10396
= 10388 42
refl 10387
law 10399
subst 10398 56 61 1042 10400
subst 10389 10390 7928 10397 10401
mulS 5 1
law 10403
subst 10386 10387 7928 10402 10404
intro 10405
gen 10406
mp 10370 10384 10407
gen 10408
mp 64 10366 10409
intro 10410
* 6 184
+ 10367 184
= 10412 10413
imp 58 10414
all 10415
+ 10371 0
= 8086 10417
ind 58
= 8090 1
+ 10275 0
= 1 10421
add0 10371
law 10423
refl 10417
law 10425
subst 10422 10417 10371 10424 10426
= 1 10275
refl 10371
law 10429
subst 10428 10371 0 10382 10430
subst 7322 10371 10417 10427 10431
subst 10420 0 10417 10432 8094
mp 10418 10419 10433
* 159 6
= 10435 1
+ 7713 159
= 10437 1
+ 57 6
+ 66 5
+ 10440 159
= 10441 1
+ 57 5
s 10443
+ 10440 17
s 10445
= 10446 1
+ 10387 1
s 10448
+ 10388 5
s 10450
= 10451 1
+ 10387 184
+ 10388 6
= 10454 9328
= 1 10385
refl 10367
law 10457
subst 10456 10367 10387 10404 10458
refl 10453
law 10460
subst 10455 10387 10367 10459 10461
= 1 10454
addS 10387 1
law 10464
subst 10463 10453 10449 10465 10461
subst 10452 10453 10413 10462 10466
= 10446 184
+ 10440 1
+ 448 5
= 10469 10470
+ 412 5
+ 10472 1
+ 413 5
= 10473 10474
all 10475
spec 29 56 1042
spec 10476 1 10477
spec 10471 5 10478
refl 10444
law 10480
subst 10468 10443 10448 10479 10481
subst 10447 10449 10413 10467 10482
addS 57 5
law 10484
subst 10442 10444 10413 10483 10485
= 10437 9332
subst 10487 55 57 1042 8234
subst 10438 10439 10413 10486 10488
mulS 6 1
law 10490
subst 10436 8232 10413 10489 10491
intro 10492
gen 10493
mp 10416 10434 10494
gen 10495
mp 60 10411 10496
intro 10497
* 5 51
= 10499 1
+ 10371 1
+ 10275 5
= 10502 1
= 10502 13
refl 10501
law 10505
subst 10504 10371 0 10382 10506
subst 10503 2 1 10214 10507
mulS 1 0
law 10509
subst 10500 10501 1 10508 10510
gen 10511
mp 54 10498 10512
intro 10513
* 0 184
= 10515 0
imp 49 10516
all 10517
* 0 0
= 10519 0
ind 49
mul0 0
law 10522
mp 10520 10521 10523
* 0 6
= 10525 1
+ 48 0
+ 10375 0
= 10528 1
add0 48
law 10530
subst 10529 48 0 1042 10531
mulS 0 1
law 10533
subst 10526 10527 0 10532 10534
intro 10535
gen 10536
mp 10518 10524 10537
mp 50 10514 10538
intro 10539
= 104 25
imp 10541 7436
= 119 8
= 118 5
imp 10543 10544
all 10545
spec 40 17 1042
spec 10546 5 10547
spec 10542 1 10548
= 126 1
= 9435 1
spec 14 5 9089
subst 10551 13 8 10552 1042
subst 10550 42 8 10553 9478
mp 36 10549 10554
intro 10555
gen 10556
gen 10557
gen 10558
mp 47 10540 10559
intro 10560
+ 17 184
= 10562 9326
imp 10563 37
imp 38 10564
all 10565
= 9095 1730
imp 10567 95
ind 38
subst 10194 1730 1 9099 1042
subst 389 9095 1 10570 9349
intro 10571
mp 10568 10569 10572
= 7298 9
inj 25 8
law 10575
+ 103 6
= 10577 1
subst 10578 9326 9 10355 1042
= 1 10577
addS 17 1
law 10581
refl 10562
law 10583
subst 10580 10562 7298 10582 10584
subst 9433 10562 9 10579 10585
mp 10574 10576 10586
mp 36 1042 10587
intro 10588
intro 10589
gen 10590
mp 10566 10573 10591
gen 10592
gen 10593
mp 41 10561 10594
intro 10595
+ 103 18
= 10597 1
+ 674 5
= 10599 1
+ 10022 1
+ 6318 1
+ 17 104
= 10602 10603
spec 9567 17 9568
spec 10604 1 10605
= 10599 13
spec 9446 5 9447
refl 19
law 10609
subst 10607 18 10022 10608 10610
subst 10600 10601 31 10606 10611
= 1 10599
+ 103 25
= 675 10614
= 9533 10042
all 10616
spec 23 17 1042
spec 10617 5 10618
spec 10615 1 10619
subst 10613 19 20 10620 10610
subst 10598 19 31 10612 10621
gen 10622
gen 10623
gen 10624
mp 35 10596 10625
intro 10626
+ 17 13
+ 126 17
= 1 10629
spec 10617 1 10618
spec 9566 5 10631
refl 26
law 10633
subst 10630 26 10628 10632 10634
= 10597 104
refl 20
law 10637
subst 10636 8 13 9360 10638
subst 10598 10628 26 10635 10639
subst 10600 20 26 10640 10620
gen 10641
gen 10642
gen 10643
mp 30 10627 10644
intro 10645
+ 18 184
+ 17 9326
= 10647 10648
imp 21 10649
all 10650
+ 8 0
+ 5 1730
= 10652 10653
ind 21
+ 18 0
= 10656 1
= 18 25
= 1 9095
refl 1730
law 10660
subst 10659 1730 1 9099 10661
refl 8
law 10663
subst 10658 1 1730 10662 10664
add0 8
law 10666
subst 10657 8 10653 10665 10667
mp 10654 10655 10668
+ 674 6
= 10670 1
s 19
s 10599
= 10673 1
s 20
s 10597
= 10676 1
+ 17 9
+ 103 6600
= 10679 104
= 1 9340
subst 10681 9326 9 10355 9407
refl 10678
law 10683
subst 10680 9 9326 10682 10684
= 1 10679
addS 17 8
law 10687
subst 10686 10678 10675 10688 10684
subst 10677 10678 10648 10685 10689
= 10673 184
refl 10672
law 10692
subst 10691 19 20 1042 10693
subst 10674 10675 10648 10690 10694
addS 18 1
law 10696
subst 10671 10672 10648 10695 10697
intro 10698
gen 10699
mp 10651 10669 10700
gen 10701
gen 10702
mp 24 10646 10703
intro 10704
+ 184 5
= 9326 10706
imp 14 10707
all 10708
= 1730 2
ind 14
+ 0 5
= 1 10712
refl 2
law 10714
subst 10713 2 1 10214 10715
subst 10192 1 2 10716 9099
mp 10710 10711 10717
= 6600 1
s 13
+ 6 17
= 1 10721
spec 11 1 1042
spec 10 5 10723
refl 10706
law 10725
subst 10722 10706 10720 10724 10726
= 6600 184
refl 9
law 10729
subst 10728 8 13 1042 10730
subst 10719 10720 10706 10727 10731
subst 9341 9 10706 10732 10355
intro 10733
gen 10734
mp 10709 10718 10735
gen 10736
mp 16 10705 10737
intro 10738
+ 6 184
s 9326
= 10740 10741
imp 10 10742
all 10743
+ 184 0
= 10745 9094
ind 10
+ 6 0
= 10748 1
subst 9279 1 1730 10662 9302
add0 184
law 10751
subst 10749 184 9094 10750 10752
mp 10746 10747 10753
+ 159 6
= 10755 1
s 7
s 9342
= 10758 1
s 9
s 6600
= 10761 184
refl 10760
law 10763
subst 10762 9 9326 10682 10764
= 10758 184
refl 10757
law 10767
subst 10766 7 9 1042 10768
subst 10759 10760 10741 10765 10769
addS 6 1
law 10771
subst 10756 10757 10741 10770 10772
intro 10773
gen 10774
mp 10744 10754 10775
gen 10776
mp 12 10739 10777
intro 10778
+ 0 184
= 10780 184
imp 3 10781
all 10782
= 1474 0
ind 3
mp 10784 10785 1729
+ 0 6
= 10787 1
s 2
s 10712
= 10790 184
refl 10789
law 10792
subst 10791 2 1 1042 10793
addS 0 1
law 10795
subst 10788 10789 184 10794 10796
intro 10797
gen 10798
mp 10783 10786 10799
mp 4 10779 10800"
run_cmd KummerAuxFullMeta.Checked.install ``target ``certificate `KummerAuxFullReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ KummerAuxFullKernel.Derives .pa [] target :=
  (KummerAuxFullKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : KummerAuxFullKernel.Env) : KummerAuxFullKernel.Holds ρ target :=
  KummerAuxFullKernel.accept_sound verified ρ
theorem paConsistent : ¬ KummerAuxFullKernel.Derives .pa [] .bot := KummerAuxFullKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n16 : Nat, ((n10 = ((n16 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n16 : Nat, ((n10 = ((n16 * (Nat.succ ((Nat.succ n3) * n11))) + n5)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n3) * n13))) + n6)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n3) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n7)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n16) + n21) = n3) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n16) * n9))) → False)) → False) → (((∀ n21 : Nat, ((n8 = ((n21 * (Nat.succ ((Nat.succ n16) * n9))) + n17)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n16) * n11))) → False)) → False) → (((∀ n21 : Nat, ((n10 = ((n21 * (Nat.succ ((Nat.succ n16) * n11))) + n18)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n16) * n13))) → False)) → False) → (((∀ n21 : Nat, ((n12 = ((n21 * (Nat.succ ((Nat.succ n16) * n13))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n21 : Nat, ((n14 = ((n21 * (Nat.succ ((Nat.succ n16) * n15))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, (∀ n32 : Nat, (((∀ n33 : Nat, ((((Nat.succ n31) + n33) = (Nat.succ n16)) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, ((((Nat.succ (n32 * n0)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + (n32 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n31 : Nat, ((((Nat.succ n25) + n31) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n30))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n25) → False)) → False) → ((((n25 * n21) + n26) = n1) → False)) → False) → (((((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n25) → False)) → False) → ((((n25 * n22) + n27) = n2) → False)) → False) → (((((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = n25) → False)) → False) → ((((n25 * n23) + n28) = (n1 + n2)) → False)) → False) → ((((((∀ n29 : Nat, ((((Nat.succ (n26 + n27)) + n29) = n25) → False)) → False) → (n24 = 0)) → ((((((∀ n29 : Nat, (((n25 + n29) = (n26 + n27)) → False)) → False) → (n24 = (Nat.succ 0))) → (((((((∀ n29 : Nat, ((((Nat.succ (n17 + n21)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n9))) → False)) → False) → (((∀ n29 : Nat, ((n8 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n9))) + (n17 + n21))) → False)) → False) → False)) → False) → (((((((∀ n29 : Nat, ((((Nat.succ (n18 + n22)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n11))) → False)) → False) → (((∀ n29 : Nat, ((n10 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n11))) + (n18 + n22))) → False)) → False) → False)) → False) → (((((((∀ n29 : Nat, ((((Nat.succ (n19 + n23)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) → False)) → False) → (((∀ n29 : Nat, ((n12 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) + (n19 + n23))) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ (n20 + n24)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n29 : Nat, ((n14 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n20 + n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (n6 = ((n4 + n5) + n7))))))))))))))))))))))))))) :=
  KummerAuxFullKernel.export_negative verified KummerAuxFullKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) → (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n16 : Nat, (n10 = ((n16 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) → (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) → (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) → (((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))) → (((∃ n16 : Nat, (((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n16 : Nat, (n10 = ((n16 * (Nat.succ ((Nat.succ n3) * n11))) + n5)))) → (((∃ n16 : Nat, (((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n3) * n13))) + n6)))) → (((∃ n16 : Nat, (((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n3) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n7)))) → ((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n16) + n21) = n3)) → (((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n16) * n9)))) ∧ (∃ n21 : Nat, (n8 = ((n21 * (Nat.succ ((Nat.succ n16) * n9))) + n17)))) → (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n16) * n11)))) ∧ (∃ n21 : Nat, (n10 = ((n21 * (Nat.succ ((Nat.succ n16) * n11))) + n18)))) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n16) * n13)))) ∧ (∃ n21 : Nat, (n12 = ((n21 * (Nat.succ ((Nat.succ n16) * n13))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n21 : Nat, (n14 = ((n21 * (Nat.succ ((Nat.succ n16) * n15))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))))) ∧ ((∀ n31 : Nat, (∀ n32 : Nat, ((∃ n33 : Nat, (((Nat.succ n31) + n33) = (Nat.succ n16))) → (((∃ n33 : Nat, (((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)))) → ((∃ n33 : Nat, (((Nat.succ (n32 * n0)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + (n32 * n0))))))))) ∧ ((∃ n31 : Nat, (((Nat.succ n25) + n31) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n30))) + n25)))))))) ∧ (((∃ n29 : Nat, (((Nat.succ n26) + n29) = n25)) ∧ (((n25 * n21) + n26) = n1)) ∧ (((∃ n29 : Nat, (((Nat.succ n27) + n29) = n25)) ∧ (((n25 * n22) + n27) = n2)) ∧ (((∃ n29 : Nat, (((Nat.succ n28) + n29) = n25)) ∧ (((n25 * n23) + n28) = (n1 + n2))) ∧ (((∃ n29 : Nat, (((Nat.succ (n26 + n27)) + n29) = n25)) → (n24 = 0)) ∧ (((∃ n29 : Nat, ((n25 + n29) = (n26 + n27))) → (n24 = (Nat.succ 0))) ∧ (((∃ n29 : Nat, (((Nat.succ (n17 + n21)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n9)))) ∧ (∃ n29 : Nat, (n8 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n9))) + (n17 + n21))))) ∧ (((∃ n29 : Nat, (((Nat.succ (n18 + n22)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n11)))) ∧ (∃ n29 : Nat, (n10 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n11))) + (n18 + n22))))) ∧ (((∃ n29 : Nat, (((Nat.succ (n19 + n23)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n13)))) ∧ (∃ n29 : Nat, (n12 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) + (n19 + n23))))) ∧ ((∃ n29 : Nat, (((Nat.succ (n20 + n24)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n29 : Nat, (n14 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n20 + n24)))))))))))))))))))))))))))))))) → (n6 = ((n4 + n5) + n7))))))))))))))))))))))))))) :=
  KummerAuxFullKernel.export_correct verified KummerAuxFullKernel.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end KummerAuxFullReplay
