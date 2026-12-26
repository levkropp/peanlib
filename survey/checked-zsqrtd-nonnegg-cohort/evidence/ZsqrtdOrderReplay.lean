-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact ZsqrtdOrderReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace ZsqrtdOrderPA.Peanis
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

end ZsqrtdOrderPA.Peanis



namespace ZsqrtdOrderPA.Peanis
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

end ZsqrtdOrderPA.Peanis



namespace ZsqrtdOrderPA.Peanis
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

end ZsqrtdOrderPA.Peanis



namespace ZsqrtdOrderPA.Peanis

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

end ZsqrtdOrderPA.Peanis



namespace ZsqrtdOrderPA.Peanis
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

end ZsqrtdOrderPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace ZsqrtdOrderPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``ZsqrtdOrderPA.Peanis.Term.var
  | "z" => some ``ZsqrtdOrderPA.Peanis.Term.zero
  | "s" => some ``ZsqrtdOrderPA.Peanis.Term.succ
  | "+" => some ``ZsqrtdOrderPA.Peanis.Term.add
  | "*" => some ``ZsqrtdOrderPA.Peanis.Term.mul
  | "bot" => some ``ZsqrtdOrderPA.Peanis.Form.bot
  | "=" => some ``ZsqrtdOrderPA.Peanis.Form.eq
  | "in" => some ``ZsqrtdOrderPA.Peanis.Form.mem
  | "imp" => some ``ZsqrtdOrderPA.Peanis.Form.imp
  | "all" => some ``ZsqrtdOrderPA.Peanis.Form.allN
  | "allS" => some ``ZsqrtdOrderPA.Peanis.Form.allS
  | "refl" => some ``ZsqrtdOrderPA.Peanis.Law.refl
  | "inj" => some ``ZsqrtdOrderPA.Peanis.Law.injective
  | "nz" => some ``ZsqrtdOrderPA.Peanis.Law.nonzero
  | "add0" => some ``ZsqrtdOrderPA.Peanis.Law.addZero
  | "addS" => some ``ZsqrtdOrderPA.Peanis.Law.addSucc
  | "mul0" => some ``ZsqrtdOrderPA.Peanis.Law.mulZero
  | "mulS" => some ``ZsqrtdOrderPA.Peanis.Law.mulSucc
  | "?" => some ``ZsqrtdOrderPA.Peanis.Proof.hole
  | "hyp" => some ``ZsqrtdOrderPA.Peanis.Proof.hyp
  | "law" => some ``ZsqrtdOrderPA.Peanis.Proof.law
  | "intro" => some ``ZsqrtdOrderPA.Peanis.Proof.intro
  | "mp" => some ``ZsqrtdOrderPA.Peanis.Proof.app
  | "dne" => some ``ZsqrtdOrderPA.Peanis.Proof.dne
  | "gen" => some ``ZsqrtdOrderPA.Peanis.Proof.genN
  | "genS" => some ``ZsqrtdOrderPA.Peanis.Proof.genS
  | "spec" => some ``ZsqrtdOrderPA.Peanis.Proof.specN
  | "specS" => some ``ZsqrtdOrderPA.Peanis.Proof.specS
  | "subst" => some ``ZsqrtdOrderPA.Peanis.Proof.subst
  | "ind" => some ``ZsqrtdOrderPA.Peanis.Proof.ind
  | "comp" => some ``ZsqrtdOrderPA.Peanis.Proof.comp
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

elab "zsqrtd_order_pa_table% " table:str : term => readTable constructorName table.getString

end ZsqrtdOrderPA.Peanis.Export



namespace ZsqrtdOrderPA.PeanisMeta.Direct
open ZsqrtdOrderPA.Peanis Lean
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
  | term (t : ZsqrtdOrderPA.Peanis.Term)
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

def termM : ZsqrtdOrderPA.Peanis.Term → M Expr
  | .var n => do aM ``ZsqrtdOrderPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``ZsqrtdOrderPA.Peanis.Term.zero
  | .succ x => do aM ``ZsqrtdOrderPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``ZsqrtdOrderPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``ZsqrtdOrderPA.Peanis.Term.mul #[← termM x,← termM y]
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

end ZsqrtdOrderPA.PeanisMeta.Direct

open ZsqrtdOrderPA.Peanis Lean
namespace ZsqrtdOrderPA.PeanisMeta.Checked
open ZsqrtdOrderPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (ZsqrtdOrderPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : ZsqrtdOrderPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : ZsqrtdOrderPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end ZsqrtdOrderPA.PeanisMeta.Checked

namespace ZsqrtdOrderPA.PeanisMeta.Checked
open ZsqrtdOrderPA.Peanis Lean Direct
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
end ZsqrtdOrderPA.PeanisMeta.Checked



namespace ZsqrtdOrderReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : ZsqrtdOrderPA.Peanis.Form :=
  zsqrtd_order_pa_table% "v n2
z
= 0 1
bot
imp 2 3
v n0
= 5 1
imp 4 6
v n5
v n3
* 8 9
* 10 9
+ 11 5
v n6
* 13 0
* 14 0
= 12 15
imp 16 3
all 17
imp 18 3
imp 4 19
imp 6 3
v n1
* 13 22
* 23 22
+ 24 5
v n4
* 8 26
* 27 26
= 25 28
imp 29 3
all 30
imp 31 3
imp 21 32
imp 33 3
imp 20 34
imp 35 3
imp 36 3
imp 7 37
imp 38 3
imp 21 2
imp 20 3
imp 33 41
imp 42 3
imp 43 3
imp 40 44
imp 45 3
imp 39 46
imp 46 39
imp 48 3
imp 47 49
imp 50 3
all 51
all 52
all 53
all 54
all 55
all 56
= 1 1
imp 58 3
imp 59 58
* 9 1
* 61 1
+ 62 5
* 26 22
* 64 22
= 63 65
imp 66 3
all 67
imp 68 3
imp 59 69
* 26 1
* 71 1
+ 72 5
* 9 0
* 74 0
= 73 75
imp 76 3
all 77
imp 78 3
imp 59 79
imp 80 3
imp 70 81
imp 82 3
imp 83 3
imp 60 84
imp 85 3
all 86
all 87
all 88
all 89
= 22 1
imp 91 3
imp 92 58
+ 75 5
= 94 65
imp 95 3
all 96
imp 97 3
imp 92 98
= 73 62
imp 100 3
all 101
imp 102 3
imp 59 103
imp 104 3
imp 99 105
imp 106 3
imp 107 3
imp 93 108
imp 109 3
imp 110 98
imp 98 110
imp 112 3
imp 111 113
imp 114 3
all 115
all 116
all 117
all 118
imp 59 6
= 63 72
imp 121 3
all 122
imp 123 3
imp 59 124
+ 65 5
= 126 75
imp 127 3
all 128
imp 129 3
imp 21 130
imp 131 3
imp 125 132
imp 133 3
imp 134 3
imp 120 135
imp 136 3
imp 137 130
imp 130 137
imp 139 3
imp 138 140
imp 141 3
all 142
all 143
all 144
all 145
imp 39 7
all 147
all 148
all 149
all 150
all 151
all 152
imp 110 3
imp 154 137
all 155
all 156
all 157
all 158
= 74 1
* 22 5
= 161 1
imp 39 3
= 9 1
imp 164 3
imp 165 91
+ 28 5
= 167 24
imp 168 3
all 169
imp 170 3
imp 165 171
+ 15 5
= 173 11
imp 174 3
all 175
imp 176 3
imp 92 177
imp 178 3
imp 172 179
imp 180 3
imp 181 3
imp 166 182
imp 183 3
imp 163 184
imp 162 185
imp 160 186
all 187
all 188
all 189
all 190
all 191
all 192
s 1
+ 194 5
= 195 9
imp 196 3
all 197
imp 198 3
s 22
* 9 200
* 201 200
+ 202 5
* 0 1
* 204 1
= 203 205
imp 206 3
all 207
imp 208 3
imp 209 3
imp 199 210
all 211
all 212
all 213
imp 214 3
imp 193 215
imp 216 3
imp 217 3
imp 159 218
imp 219 3
imp 220 3
imp 153 221
imp 222 3
imp 223 3
imp 146 224
imp 225 3
imp 226 3
imp 119 227
imp 228 3
imp 229 3
imp 90 230
imp 231 3
imp 232 3
imp 57 233
imp 234 3"
noncomputable def certificate : ZsqrtdOrderPA.Peanis.Proof :=
  zsqrtd_order_pa_table% "z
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
* 51 1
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
* 108 17
+ 114 1
* 93 5
= 115 116
imp 117 80
all 118
imp 119 80
imp 89 120
imp 113 121
all 122
all 123
all 124
all 125
s 17
+ 127 1
= 128 6
imp 129 80
all 130
imp 131 80
imp 89 132
all 133
all 134
= 7 5
imp 136 80
all 137
imp 138 80
imp 139 80
all 140
= 128 5
imp 142 80
all 143
imp 144 80
imp 85 80
imp 145 146
all 147
all 148
= 1 0
imp 150 80
s 1
= 5 152
imp 153 80
all 154
imp 155 80
imp 151 156
all 157
imp 89 80
= 8 17
imp 160 80
all 161
imp 162 80
imp 159 163
all 164
all 165
imp 146 145
imp 89 167
all 168
all 169
= 17 0
imp 171 80
imp 172 150
v n5
* 174 93
* 175 93
+ 176 1
v n6
* 178 17
* 179 17
= 177 180
imp 181 80
all 182
imp 183 80
imp 172 184
* 178 5
* 186 5
+ 187 1
* 174 108
* 189 108
= 188 190
imp 191 80
all 192
imp 193 80
imp 151 194
imp 195 80
imp 185 196
imp 197 80
imp 198 80
imp 173 199
imp 200 80
imp 151 171
imp 185 80
imp 195 203
imp 204 80
imp 205 80
imp 202 206
imp 207 80
imp 201 208
imp 208 201
imp 210 80
imp 209 211
imp 212 80
all 213
all 214
all 215
all 216
all 217
all 218
= 0 0
imp 220 80
imp 221 220
* 93 0
* 223 0
+ 224 1
* 108 5
* 226 5
= 225 227
imp 228 80
all 229
imp 230 80
imp 221 231
* 108 0
* 233 0
+ 234 1
* 93 17
* 236 17
= 235 237
imp 238 80
all 239
imp 240 80
imp 221 241
imp 242 80
imp 232 243
imp 244 80
imp 245 80
imp 222 246
imp 247 80
all 248
all 249
all 250
all 251
= 5 0
imp 253 80
imp 254 220
+ 237 1
= 256 227
imp 257 80
all 258
imp 259 80
imp 254 260
= 235 224
imp 262 80
all 263
imp 264 80
imp 221 265
imp 266 80
imp 261 267
imp 268 80
imp 269 80
imp 255 270
imp 271 80
imp 272 260
imp 260 272
imp 274 80
imp 273 275
imp 276 80
all 277
all 278
all 279
all 280
imp 221 150
= 225 234
imp 283 80
all 284
imp 285 80
imp 221 286
+ 227 1
= 288 237
imp 289 80
all 290
imp 291 80
imp 151 292
imp 293 80
imp 287 294
imp 295 80
imp 296 80
imp 282 297
imp 298 80
imp 299 292
imp 292 299
imp 301 80
imp 300 302
imp 303 80
all 304
all 305
all 306
all 307
imp 201 173
all 309
all 310
all 311
all 312
all 313
all 314
imp 272 80
imp 316 299
all 317
all 318
all 319
all 320
+ 51 1
= 322 17
imp 323 80
all 324
imp 325 80
= 322 5
imp 327 80
all 328
imp 329 80
= 322 66
imp 331 80
all 332
imp 333 80
imp 330 334
imp 326 335
all 336
all 337
= 56 0
imp 254 150
imp 339 340
all 341
all 342
= 236 0
imp 201 80
= 93 0
imp 346 80
imp 347 253
+ 190 1
= 349 187
imp 350 80
all 351
imp 352 80
imp 347 353
+ 180 1
= 355 176
imp 356 80
all 357
imp 358 80
imp 254 359
imp 360 80
imp 354 361
imp 362 80
imp 363 80
imp 348 364
imp 365 80
imp 345 366
imp 339 367
imp 344 368
all 369
all 370
all 371
all 372
all 373
all 374
= 322 93
imp 376 80
all 377
imp 378 80
* 93 6
* 380 6
+ 381 1
* 17 0
* 383 0
= 382 384
imp 385 80
all 386
imp 387 80
imp 388 80
imp 379 389
all 390
all 391
all 392
imp 393 80
imp 375 394
imp 395 80
imp 396 80
imp 321 397
imp 398 80
imp 399 80
imp 315 400
imp 401 80
imp 402 80
imp 308 403
imp 404 80
imp 405 80
imp 281 406
imp 407 80
imp 408 80
imp 252 409
imp 410 80
hyp
mp 219 412 412
mp 252 412 412
mp 281 412 412
mp 308 412 412
mp 315 412 412
mp 321 412 412
mp 375 412 412
mp 393 419 412
intro 420
mp 396 418 421
intro 422
mp 399 417 423
intro 424
mp 402 416 425
intro 426
mp 405 415 427
intro 428
mp 408 414 429
intro 430
mp 411 413 431
intro 432
intro 433
= 322 0
imp 435 80
all 436
imp 437 80
spec 140 0 412
= 382 0
imp 440 80
all 441
imp 442 80
= 322 381
imp 444 80
all 445
imp 446 80
* 108 127
* 448 127
= 322 449
imp 450 80
all 451
imp 452 80
+ 449 1
= 454 5
imp 455 80
all 456
imp 457 80
imp 458 330
imp 453 459
imp 89 330
imp 326 461
all 462
* 17 152
* 464 152
spec 106 51 412
spec 463 465 466
spec 460 0 467
= 322 6
imp 469 80
all 470
imp 471 80
= 322 380
imp 473 80
all 474
imp 475 80
= 322 448
imp 477 80
all 478
imp 479 80
* 448 5
= 322 481
imp 482 80
all 483
imp 484 80
imp 330 485
imp 480 486
spec 337 464 412
spec 487 152 488
= 322 108
imp 490 80
all 491
imp 492 80
= 322 226
imp 494 80
all 495
imp 496 80
imp 330 497
imp 493 498
spec 337 17 412
spec 499 152 500
mp 379 501 412
imp 83 472
spec 134 0 412
spec 503 1 504
spec 83 1 412
mp 83 505 506
mp 472 502 507
mp 476 489 508
mp 472 509 507
mp 447 468 510
* 5 0
* 512 0
= 384 1
* 0 0
mul0 0
law 516
* 1 0
= 384 518
mul0 5
law 520
refl 513
law 522
subst 519 512 0 521 523
subst 514 515 0 517 524
subst 458 513 0 525 412
mp 443 511 526
mp 438 439 527
intro 528
intro 529
gen 530
gen 531
gen 532
mp 393 434 533
intro 534
imp 347 171
* 174 0
* 537 0
+ 538 1
= 539 180
imp 540 80
all 541
imp 542 80
imp 221 543
* 178 0
* 545 0
+ 546 1
= 547 190
imp 548 80
all 549
imp 550 80
imp 221 551
imp 552 80
imp 544 553
imp 554 80
imp 555 80
imp 222 556
imp 557 80
imp 558 80
= 108 0
imp 560 80
imp 561 171
* 178 174
* 563 174
+ 564 1
v n7
* 566 17
* 567 17
= 565 568
imp 569 80
all 570
imp 571 80
imp 561 572
* 566 93
* 574 93
+ 575 1
= 576 187
imp 577 80
all 578
imp 579 80
imp 172 580
imp 581 80
imp 573 582
imp 583 80
imp 584 80
imp 562 585
imp 586 80
= 1 93
refl 17
law 589
subst 588 17 0 412 590
* 566 5
* 592 5
= 565 593
imp 594 80
all 595
imp 596 80
imp 561 597
= 576 546
imp 599 80
all 600
imp 601 80
imp 172 602
imp 603 80
imp 598 604
imp 605 80
imp 606 80
imp 562 607
imp 608 80
= 1 5
refl 1
law 611
subst 610 1 0 412 612
= 547 593
imp 614 80
all 615
imp 616 80
imp 221 617
* 566 0
* 619 0
+ 620 1
= 621 564
imp 622 80
all 623
imp 624 80
imp 221 625
imp 626 80
imp 618 627
imp 628 80
imp 629 80
imp 222 630
imp 631 80
v n8
* 633 5
* 634 5
= 621 635
imp 636 80
all 637
imp 638 80
imp 221 639
* 633 0
* 641 0
+ 642 1
= 643 568
imp 644 80
all 645
imp 646 80
imp 221 647
imp 648 80
imp 640 649
imp 650 80
imp 651 80
imp 222 652
imp 653 80
all 654
v n9
* 656 5
* 657 5
= 225 658
imp 659 80
all 660
imp 661 80
imp 221 662
* 656 0
* 664 0
+ 665 1
= 666 237
imp 667 80
all 668
imp 669 80
imp 221 670
imp 671 80
imp 663 672
imp 673 80
imp 674 80
imp 222 675
imp 676 80
all 677
all 678
spec 251 174 412
spec 679 108 680
spec 655 93 681
spec 632 5 682
mp 558 412 683
intro 684
dne 685
subst 609 0 1 613 686
subst 587 0 17 591 687
intro 688
= 547 575
imp 690 80
all 691
imp 692 80
imp 221 693
+ 593 1
= 695 564
imp 696 80
all 697
imp 698 80
imp 151 699
imp 700 80
imp 694 701
imp 702 80
imp 703 80
imp 282 704
imp 705 80
imp 706 80
imp 151 253
= 188 575
imp 709 80
all 710
imp 711 80
imp 151 712
+ 568 1
= 714 564
imp 715 80
all 716
imp 717 80
imp 254 718
imp 719 80
imp 713 720
imp 721 80
imp 722 80
imp 708 723
imp 724 80
imp 725 80
subst 726 17 0 412 412
subst 707 1 0 412 727
mp 559 689 728
intro 729
mp 254 412 412
mp 150 730 731
mp 366 412 732
intro 733
= 539 546
imp 735 80
all 736
imp 737 80
imp 221 738
imp 739 196
imp 740 80
imp 741 80
imp 282 742
imp 743 80
imp 744 80
imp 561 150
= 695 546
imp 747 80
all 748
imp 749 80
imp 151 750
imp 751 80
imp 573 752
imp 753 80
imp 754 80
imp 746 755
imp 756 80
= 1 17
refl 5
law 759
subst 758 5 0 412 760
imp 347 220
= 547 538
imp 763 80
all 764
imp 765 80
imp 221 766
imp 767 80
imp 354 768
imp 769 80
imp 770 80
imp 762 771
imp 772 80
imp 773 353
imp 353 773
imp 775 80
imp 774 776
imp 561 220
= 621 546
imp 779 80
all 780
imp 781 80
imp 221 782
imp 783 80
imp 598 784
imp 785 80
imp 786 80
imp 778 787
imp 788 80
imp 789 597
imp 597 789
imp 791 80
imp 790 792
imp 793 80
= 714 635
imp 795 80
all 796
imp 797 80
imp 254 798
= 643 620
imp 800 80
all 801
imp 802 80
imp 221 803
imp 804 80
imp 799 805
imp 806 80
imp 807 80
imp 255 808
imp 809 80
imp 810 798
imp 798 810
imp 812 80
imp 811 813
imp 814 80
all 815
= 256 658
imp 817 80
all 818
imp 819 80
imp 254 820
= 666 224
imp 822 80
all 823
imp 824 80
imp 221 825
imp 826 80
imp 821 827
imp 828 80
imp 829 80
imp 255 830
imp 831 80
imp 832 820
imp 820 832
imp 834 80
imp 833 835
imp 836 80
all 837
all 838
spec 280 174 412
spec 839 108 840
spec 816 93 841
spec 794 1 842
mp 775 412 412
intro 844
intro 845
mp 777 843 846
intro 847
dne 848
imp 194 80
= 714 5
imp 851 80
all 852
imp 853 80
imp 854 80
= 8 568
imp 856 80
all 857
imp 858 80
imp 855 859
* 108 93
* 861 93
* 174 1
* 863 1
spec 165 864 412
spec 860 862 865
imp 744 194
imp 194 744
imp 868 80
imp 867 869
= 547 620
imp 871 80
all 872
imp 873 80
imp 221 874
imp 875 701
imp 876 80
imp 877 80
imp 282 878
imp 879 80
imp 880 699
imp 699 880
imp 882 80
imp 881 883
imp 884 80
= 621 642
imp 886 80
all 887
imp 888 80
imp 221 889
+ 635 1
= 891 568
imp 892 80
all 893
imp 894 80
imp 151 895
imp 896 80
imp 890 897
imp 898 80
imp 899 80
imp 282 900
imp 901 80
imp 902 895
imp 895 902
imp 904 80
imp 903 905
imp 906 80
all 907
= 225 665
imp 909 80
all 910
imp 911 80
imp 221 912
+ 658 1
= 914 237
imp 915 80
all 916
imp 917 80
imp 151 918
imp 919 80
imp 913 920
imp 921 80
imp 922 80
imp 282 923
imp 924 80
imp 925 918
imp 918 925
imp 927 80
imp 926 928
imp 929 80
all 930
all 931
spec 307 174 412
spec 932 108 933
spec 908 93 934
spec 885 1 935
mp 868 412 412
intro 937
intro 938
mp 870 936 939
intro 940
dne 941
mp 194 942 412
mp 744 412 943
intro 944
mp 850 866 945
mp 353 849 946
subst 757 0 5 761 947
subst 587 0 17 591 948
intro 949
imp 221 253
imp 618 720
imp 952 80
imp 953 80
imp 951 954
imp 955 80
imp 956 80
subst 957 5 0 412 727
mp 745 950 958
mp 366 412 959
intro 960
mp 254 734 961
intro 962
dne 963
intro 964
= 67 0
imp 966 173
spec 342 5 412
spec 967 1 968
mp 339 969 412
mp 340 965 970
intro 971
mp 347 412 412
mp 171 972 973
mp 366 412 974
intro 975
imp 172 220
imp 185 768
imp 978 80
imp 979 80
imp 977 980
imp 981 80
imp 982 80
= 188 568
imp 984 80
all 985
imp 986 80
imp 151 987
* 178 108
* 989 108
= 576 990
imp 991 80
all 992
imp 993 80
imp 172 994
imp 995 80
imp 988 996
imp 997 80
imp 998 80
imp 202 999
imp 1000 80
= 1 108
refl 93
law 1003
subst 1002 93 0 412 1004
imp 221 171
imp 618 996
imp 1007 80
imp 1008 80
imp 1006 1009
imp 1010 80
+ 990 1
= 1012 593
imp 1013 80
all 1014
imp 1015 80
imp 347 1016
imp 1017 784
imp 1018 80
imp 1019 80
imp 762 1020
imp 1021 80
imp 1022 80
= 695 990
imp 1024 80
all 1025
imp 1026 80
imp 151 1027
imp 1028 80
imp 875 1029
imp 1030 80
imp 1031 80
imp 282 1032
imp 1033 80
imp 1023 1034
imp 810 80
imp 1036 902
all 1037
imp 832 80
imp 1039 925
all 1040
all 1041
spec 320 174 412
spec 1042 108 1043
spec 1038 17 1044
spec 1035 5 1045
mp 983 1046 412
subst 1011 0 1 613 1047
subst 1001 0 93 1005 1048
intro 1049
imp 347 150
= 1012 575
imp 1052 80
all 1053
imp 1054 80
imp 347 1055
imp 1056 752
imp 1057 80
imp 1058 80
imp 1051 1059
imp 1060 80
imp 1061 80
= 714 187
imp 1063 80
all 1064
imp 1065 80
imp 254 1066
imp 1067 80
imp 1056 1068
imp 1069 80
imp 1070 80
imp 348 1071
imp 1072 80
imp 1073 80
subst 1074 93 0 412 412
subst 1062 1 0 412 1075
mp 983 1050 1076
intro 1077
mp 150 1078 731
mp 366 412 1079
intro 1080
= 177 546
imp 1082 80
all 1083
imp 1084 80
imp 172 1085
= 188 538
imp 1087 80
all 1088
imp 1089 80
imp 151 1090
imp 1091 80
imp 1086 1092
imp 1093 80
imp 1094 80
imp 173 1095
imp 1096 80
imp 1097 80
= 547 568
imp 1099 80
all 1100
imp 1101 80
imp 221 1102
imp 1103 1029
imp 1104 80
imp 1105 80
imp 282 1106
imp 1107 80
= 621 990
imp 1109 80
all 1110
imp 1111 80
imp 221 1112
imp 1113 80
imp 618 1114
imp 1115 80
imp 1116 80
imp 222 1117
imp 1118 80
spec 655 17 681
spec 1119 1 1120
subst 1108 0 5 761 1121
subst 1001 0 93 1005 1122
intro 1123
= 714 546
imp 1125 80
all 1126
imp 1127 80
imp 254 1128
imp 1129 80
imp 1017 1130
imp 1131 80
imp 1132 80
imp 348 1133
imp 1134 80
imp 1135 80
subst 1136 5 0 412 1075
mp 1098 1124 1137
mp 366 412 1138
intro 1139
mp 254 1081 1140
intro 1141
dne 1142
intro 1143
mp 340 1144 970
mp 366 412 1145
intro 1146
mp 347 976 1147
intro 1148
dne 1149
intro 1150
* 108 1
= 1152 0
imp 1153 746
spec 342 93 412
spec 1154 17 1155
mp 344 1156 412
mp 536 1151 1157
intro 1158
intro 1159
intro 1160
gen 1161
gen 1162
gen 1163
gen 1164
gen 1165
gen 1166
mp 375 535 1167
intro 1168
= 0 56
= 0 1
imp 1171 80
imp 330 1172
spec 148 0 412
spec 1173 56 1174
= 322 116
imp 1176 80
all 1177
imp 1178 80
imp 330 1179
imp 379 1180
spec 337 5 412
spec 1181 1 1182
= 0 5
imp 1184 80
= 2 17
imp 1186 80
all 1187
imp 1188 80
imp 1172 330
imp 83 1190
spec 169 0 412
spec 1191 5 1192
spec 83 5 412
mp 1189 1193 1194
refl 0
law 1196
subst 150 0 5 412 1197
mp 253 412 1198
intro 1199
mp 1185 1195 1200
mp 326 1183 1201
spec 1191 1 1192
mp 83 1203 506
subst 150 0 1 412 1197
mp 150 412 1205
intro 1206
mp 1172 1204 1207
mp 330 1202 1208
mp 334 1175 1209
= 1 66
refl 56
law 1212
subst 1211 56 0 412 1213
mp 1170 1210 1214
intro 1215
dne 1216
mp 150 412 1217
intro 1218
mp 253 412 412
intro 1220
dne 1221
mp 150 412 1222
intro 1223
mp 254 1219 1224
intro 1225
dne 1226
intro 1227
intro 1228
gen 1229
gen 1230
mp 343 1169 1231
intro 1232
* 51 51
+ 1234 1
= 1235 66
imp 1236 80
all 1237
imp 1238 80
= 322 1234
imp 1240 80
all 1241
imp 1242 80
= 1235 5
imp 1244 80
all 1245
imp 1246 80
imp 1247 330
imp 1243 1248
spec 463 1234 466
spec 1249 56 1250
= 51 1234
= 51 1
imp 1253 330
spec 91 51 412
spec 1254 1234 1255
= 1 1234
spec 53 51 412
refl 1234
law 1259
subst 1257 1234 51 1258 1260
mp 1252 1256 1261
mp 1243 1251 1262
= 1235 116
imp 1264 80
all 1265
imp 1266 80
imp 330 1267
imp 379 1268
* 51 17
+ 1270 1
= 1271 226
imp 1272 80
all 1273
imp 1274 80
imp 89 1275
imp 493 1276
all 1277
= 1271 116
imp 1279 80
all 1280
imp 1281 80
imp 89 1282
imp 379 1283
all 1284
all 1285
spec 125 51 412
spec 1286 5 1287
spec 1278 51 1288
spec 1269 1 1289
mp 326 1290 412
mp 330 1291 412
mp 1239 1263 1292
intro 1293
intro 1294
gen 1295
gen 1296
mp 338 1233 1297
intro 1298
= 235 538
imp 1300 80
all 1301
imp 1302 80
imp 221 1303
* 174 5
* 1305 5
+ 1306 1
= 1307 862
imp 1308 80
all 1309
imp 1310 80
imp 151 1311
imp 1312 80
imp 1304 1313
imp 1314 80
imp 1315 80
imp 282 1316
imp 1317 80
imp 1318 1311
imp 1311 1318
imp 1320 80
imp 1319 1321
imp 1322 80
* 174 17
* 1324 17
= 188 1325
imp 1326 80
all 1327
imp 1328 80
imp 151 1329
imp 1330 80
imp 739 1331
imp 1332 80
imp 1333 80
imp 282 1334
imp 1335 80
imp 1336 1329
imp 1329 1336
imp 1338 80
imp 1337 1339
imp 1340 80
all 1341
= 225 620
imp 1343 80
all 1344
imp 1345 80
imp 221 1346
= 695 237
imp 1348 80
all 1349
imp 1350 80
imp 151 1351
imp 1352 80
imp 1347 1353
imp 1354 80
imp 1355 80
imp 282 1356
imp 1357 80
imp 1358 1351
imp 1351 1358
imp 1360 80
imp 1359 1361
imp 1362 80
all 1363
all 1364
spec 307 93 412
spec 1365 17 1366
spec 1342 5 1367
spec 1323 1 1368
mp 301 412 412
intro 1370
intro 1371
mp 303 1369 1372
intro 1373
dne 1374
imp 260 80
+ 862 1
= 1377 5
imp 1378 80
all 1379
imp 1380 80
imp 1381 80
= 8 862
imp 1383 80
all 1384
imp 1385 80
imp 1382 1386
* 93 1
* 1388 1
* 66 5
spec 165 1390 412
spec 1387 1389 1391
= 1377 1306
imp 1393 80
all 1394
imp 1395 80
imp 172 1396
= 539 234
imp 1398 80
all 1399
imp 1400 80
imp 221 1401
imp 1402 80
imp 1397 1403
imp 1404 80
imp 1405 80
imp 977 1406
imp 1407 80
imp 1408 1396
imp 1396 1408
imp 1410 80
imp 1409 1411
imp 1412 80
+ 1325 1
= 1414 187
imp 1415 80
all 1416
imp 1417 80
imp 254 1418
imp 1419 768
imp 1420 80
imp 1421 80
imp 255 1422
imp 1423 80
imp 1424 1418
imp 1418 1424
imp 1426 80
imp 1425 1427
imp 1428 80
all 1429
= 256 593
imp 1431 80
all 1432
imp 1433 80
imp 254 1434
= 621 224
imp 1436 80
all 1437
imp 1438 80
imp 221 1439
imp 1440 80
imp 1435 1441
imp 1442 80
imp 1443 80
imp 255 1444
imp 1445 80
imp 1446 1434
imp 1434 1446
imp 1448 80
imp 1447 1449
imp 1450 80
all 1451
all 1452
spec 280 93 412
spec 1453 17 1454
spec 1430 5 1455
spec 1413 1 1456
mp 274 412 412
intro 1458
intro 1459
mp 276 1457 1460
intro 1461
dne 1462
mp 260 1463 412
mp 272 412 1464
intro 1465
mp 1376 1392 1466
mp 292 1375 1467
intro 1468
gen 1469
gen 1470
gen 1471
gen 1472
mp 321 1299 1473
intro 1474
mp 173 412 412
intro 1476
intro 1477
mp 200 412 1478
intro 1479
dne 1480
intro 1481
gen 1482
gen 1483
gen 1484
gen 1485
gen 1486
gen 1487
mp 315 1475 1488
intro 1489
imp 151 220
imp 287 80
imp 293 1492
imp 1493 80
imp 1494 80
imp 1491 1495
imp 1496 80
imp 1497 292
imp 292 1497
imp 1499 80
imp 1498 1500
= 1414 227
imp 1502 80
all 1503
imp 1504 80
imp 254 1505
imp 1304 80
imp 1506 1507
imp 1508 80
imp 1509 80
imp 255 1510
imp 1511 80
imp 1512 1505
imp 1505 1512
imp 1514 80
imp 1513 1515
imp 1516 80
= 355 1306
imp 1518 80
all 1519
imp 1520 80
imp 254 1521
imp 739 80
imp 1522 1523
imp 1524 80
imp 1525 80
imp 255 1526
imp 1527 80
imp 1528 1521
imp 1521 1528
imp 1530 80
imp 1529 1531
imp 1532 80
all 1533
= 256 187
imp 1535 80
all 1536
imp 1537 80
imp 254 1538
= 547 224
imp 1540 80
all 1541
imp 1542 80
imp 221 1543
imp 1544 80
imp 1539 1545
imp 1546 80
imp 1547 80
imp 255 1548
imp 1549 80
imp 1550 1538
imp 1538 1550
imp 1552 80
imp 1551 1553
imp 1554 80
all 1555
all 1556
spec 280 17 412
spec 1557 93 1558
spec 1534 1 1559
spec 1517 5 1560
mp 1498 412 412
intro 1562
intro 1563
mp 1501 1561 1564
intro 1565
dne 1566
imp 299 1497
imp 1497 299
imp 1569 80
imp 1568 1570
imp 1312 1507
imp 1572 80
imp 1573 80
imp 1491 1574
imp 1575 80
imp 1318 1576
imp 1576 1318
imp 1578 80
imp 1577 1579
imp 1580 80
imp 544 196
imp 1582 80
imp 1583 80
imp 282 1584
imp 1585 80
imp 544 80
imp 195 1587
imp 1588 80
imp 1589 80
imp 1491 1590
imp 1591 80
imp 1586 1592
imp 1592 1586
imp 1594 80
imp 1593 1595
imp 1596 80
all 1597
* 178 93
* 1599 93
+ 1600 1
= 1601 568
imp 1602 80
all 1603
imp 1604 80
imp 172 1605
imp 1606 701
imp 1607 80
imp 1608 80
imp 173 1609
imp 1610 80
imp 1606 80
imp 700 1612
imp 1613 80
imp 1614 80
imp 202 1615
imp 1616 80
imp 1611 1617
imp 1617 1611
imp 1619 80
imp 1618 1620
imp 1621 80
all 1622
all 1623
* 633 17
* 1625 17
= 576 1626
imp 1627 80
all 1628
imp 1629 80
imp 172 1630
* 566 108
* 1632 108
= 891 1633
imp 1634 80
all 1635
imp 1636 80
imp 151 1637
imp 1638 80
imp 1631 1639
imp 1640 80
imp 1641 80
imp 173 1642
imp 1643 80
imp 1631 80
imp 1638 1645
imp 1646 80
imp 1647 80
imp 202 1648
imp 1649 80
imp 1644 1650
imp 1650 1644
imp 1652 80
imp 1651 1653
imp 1654 80
all 1655
all 1656
all 1657
* 656 17
* 1659 17
= 177 1660
imp 1661 80
all 1662
imp 1663 80
imp 172 1664
= 914 190
imp 1666 80
all 1667
imp 1668 80
imp 151 1669
imp 1670 80
imp 1665 1671
imp 1672 80
imp 1673 80
imp 173 1674
imp 1675 80
imp 1665 80
imp 1670 1677
imp 1678 80
imp 1679 80
imp 202 1680
imp 1681 80
imp 1676 1682
imp 1682 1676
imp 1684 80
imp 1683 1685
imp 1686 80
all 1687
all 1688
all 1689
all 1690
spec 218 93 412
spec 1691 17 1692
spec 1658 5 1693
spec 1624 0 1694
spec 1598 0 1695
spec 1581 1 1696
mp 1568 412 412
intro 1698
intro 1699
mp 1571 1697 1700
intro 1701
dne 1702
mp 299 1703 412
mp 1497 1567 1704
intro 1705
mp 300 412 1706
mp 1569 412 412
intro 1708
intro 1709
mp 1571 1697 1710
intro 1711
dne 1712
mp 1499 412 412
intro 1714
intro 1715
mp 1501 1561 1716
intro 1717
dne 1718
mp 292 1719 412
mp 1497 1713 1720
intro 1721
mp 301 1707 1722
intro 1723
gen 1724
gen 1725
gen 1726
gen 1727
mp 308 1490 1728
intro 1729
mp 260 412 731
intro 1731
= 288 1325
imp 1733 80
all 1734
imp 1735 80
= 8 1325
imp 1737 80
all 1738
imp 1739 80
= 1 224
= 224 1
= 224 518
mul0 17
law 1744
refl 384
law 1746
subst 1743 383 0 1745 1747
subst 1742 515 0 517 1748
subst 1741 384 0 1749 1747
spec 83 1389 412
subst 1740 0 384 1750 1751
subst 1736 0 5 761 1752
mp 260 412 1753
intro 1754
mp 254 1732 1755
intro 1756
dne 1757
intro 1758
mp 266 412 412
intro 1760
intro 1761
mp 268 412 1762
intro 1763
dne 1764
mp 266 1759 1765
intro 1766
mp 261 412 412
intro 1768
intro 1769
mp 268 412 1770
intro 1771
dne 1772
mp 261 1767 1773
intro 1774
mp 269 412 412
intro 1776
intro 1777
mp 271 412 1778
intro 1779
dne 1780
mp 269 1775 1781
intro 1782
mp 255 412 412
intro 1784
intro 1785
mp 271 412 1786
intro 1787
dne 1788
mp 255 1783 1789
intro 1790
mp 272 1791 412
intro 1792
mp 273 412 1793
intro 1197
mp 255 412 1795
intro 412
mp 261 412 1797
mp 220 412 1197
intro 1799
dne 1800
intro 1801
mp 266 1798 1802
intro 1803
mp 269 1796 1804
intro 1805
intro 1806
mp 274 1794 1807
intro 1808
gen 1809
gen 1810
gen 1811
gen 1812
mp 281 1730 1813
intro 1814
mp 222 412 1802
mp 232 412 1802
mp 242 1817 1802
intro 1818
mp 245 1816 1819
intro 1820
gen 1821
gen 1822
gen 1823
gen 1824
mp 252 1815 1825
intro 1826
mp 172 412 412
mp 150 412 1828
intro 1829
dne 1830
intro 1831
mp 202 412 1832
mp 195 412 412
mp 185 1834 412
intro 1835
mp 205 1833 1836
intro 1837
intro 1838
intro 1834
intro 1840
mp 197 412 1841
intro 1842
dne 1843
mp 195 1839 1844
intro 1845
mp 185 412 412
intro 1847
intro 1848
mp 197 412 1849
intro 1850
dne 1851
mp 185 1846 1852
intro 1853
mp 198 412 412
intro 1855
intro 1856
mp 200 412 1857
intro 1858
dne 1859
mp 198 1854 1860
intro 1861
mp 173 1862 1481
intro 1863
mp 201 1864 412
intro 1865
mp 209 412 1866
mp 151 412 412
mp 171 412 1868
intro 1869
dne 1870
intro 1871
mp 173 412 1872
mp 195 1847 412
intro 1874
mp 198 1873 1875
intro 1876
intro 1877
mp 204 412 1849
intro 1879
dne 1880
mp 185 1878 1881
intro 1882
mp 204 412 1841
intro 1884
dne 1885
mp 195 1883 1886
intro 1887
mp 205 412 412
intro 1889
intro 1890
mp 207 412 1891
intro 1892
dne 1893
mp 205 1888 1894
intro 1895
mp 202 412 412
intro 1897
intro 1898
mp 207 412 1899
intro 1900
dne 1901
mp 202 1896 1902
intro 1903
mp 208 1904 412
intro 1905
mp 210 1867 1906
intro 1907
gen 1908
gen 1909
gen 1910
gen 1911
gen 1912
gen 1913
mp 219 1827 1914
intro 1915
s 93
+ 1917 1
= 1918 17
imp 1919 80
all 1920
imp 1921 80
spec 157 1 412
mp 151 1923 412
s 108
+ 1925 1
= 1926 93
imp 1927 80
all 1928
imp 1929 80
spec 1928 1 412
+ 1925 5
= 1932 1
+ 93 5
+ 108 17
= 1 1935
refl 1934
law 1937
subst 1936 1934 17 412 1938
subst 588 17 1934 1939 590
= 1932 109
subst 758 5 152 412 760
+ 1 93
+ 51 1943
+ 93 152
+ 108 6
= 1 1946
= 1946 1
+ 93 322
+ 51 5
+ 108 1950
= 1951 1
+ 51 94
+ 108 5
+ 51 1954
= 1955 322
+ 1 108
= 109 1957
spec 15 93 412
spec 1958 1 1959
refl 1953
law 1961
subst 1956 94 1943 1960 1962
+ 108 322
+ 51 109
= 1964 1965
+ 174 8
+ 174 1
+ 5 1968
= 1967 1969
all 1970
spec 34 93 412
spec 1971 51 1972
spec 1966 1 1973
subst 1952 1953 1944 1963 1974
= 1946 109
= 6 1
+ 1 51
spec 15 1 412
spec 14 51 1979
+ 5 51
= 1 1981
= 1981 1
+ 1 0
s 1984
+ 5 0
s 1986
= 1987 152
add0 1
law 1989
refl 1985
law 1991
subst 1988 1984 1 1990 1992
addS 1 0
law 1994
subst 1983 1985 152 1993 1995
refl 1978
law 1997
subst 1982 1978 152 1996 1998
subst 1977 1978 322 1980 1999
refl 1945
law 2001
subst 1976 152 322 2000 2002
subst 1948 1949 1944 1975 2003
subst 1947 1945 1944 2004 2002
+ 51 93
+ 2006 1
+ 51 108
+ 2008 5
= 2009 1
+ 2008 1
= 2011 1965
+ 1950 1
+ 51 8
= 2013 2014
all 2015
spec 23 51 412
spec 2016 93 2017
spec 2012 1 2018
subst 2010 1953 1944 1963 2019
= 1932 13
= 1925 1
+ 93 51
spec 1958 51 1959
+ 108 51
= 1 2025
= 2025 1
+ 93 0
s 2028
+ 108 0
s 2030
= 2031 152
add0 93
law 2033
refl 2029
law 2035
subst 2032 2028 93 2034 2036
addS 93 0
law 2038
subst 2027 2029 1917 2037 2039
refl 2023
law 2041
subst 2026 2023 1917 2040 2042
subst 2022 2023 2006 2024 2043
refl 1918
law 2045
subst 2021 1917 2006 2044 2046
subst 1933 2007 1944 2020 2047
subst 1933 1944 1945 2005 2048
subst 1941 152 5 1942 2049
subst 1933 1934 17 1940 2050
mp 1919 1931 2051
intro 2052
mp 1930 412 2053
intro 2054
gen 2055
mp 155 1924 2056
intro 2057
dne 2058
mp 1922 412 2059
intro 2060
= 93 1
= 93 94
= 1 2028
+ 17 0
add0 17
law 2066
refl 2065
law 2068
subst 2064 2065 17 2067 2069
subst 2063 0 1 613 2070
subst 2062 25 5 412 2071
mp 37 412 2072
intro 2073
dne 2074
mp 1922 412 2075
intro 2076
mp 151 2061 2077
intro 2078
dne 2079
mp 1922 412 2080
intro 2081
gen 2082
mp 88 412 2083
intro 2084
dne 2085
intro 2086
intro 2087
gen 2088
gen 2089
mp 170 1916 2090
intro 2091
imp 145 80
= 8 127
imp 2094 80
all 2095
imp 2096 80
imp 2093 2097
all 2098
imp 165 2099
all 2100
imp 83 80
= 8 0
imp 2103 80
all 2104
imp 2105 80
imp 2102 2106
all 2107
ind 165
mp 83 412 506
intro 2110
dne 2111
intro 2112
gen 2113
mp 2108 2109 2114
= 25 1917
imp 2116 80
all 2117
imp 2118 80
= 8 1925
imp 2120 80
all 2121
imp 2122 80
= 8 93
imp 2124 80
all 2125
imp 2126 80
spec 134 1 412
spec 133 17 2128
imp 102 80
= 109 5
imp 2131 80
all 2132
imp 2133 80
imp 2134 80
= 8 108
imp 2136 80
all 2137
imp 2138 80
imp 2135 2139
spec 2140 1 412
= 1926 5
imp 2142 80
all 2143
imp 2144 80
= 1926 6
imp 2146 80
all 2147
imp 2148 80
imp 2134 2149
spec 134 17 412
spec 2150 1 2151
mp 102 2152 412
subst 2145 152 5 1942 2153
mp 1922 412 2154
intro 2155
mp 2130 2141 2156
mp 2127 2129 2157
subst 2123 152 5 1942 2158
mp 2119 412 2159
intro 2160
gen 2161
mp 155 1924 2162
intro 2163
dne 2164
mp 2097 412 2165
intro 2166
= 8 1917
imp 2168 80
all 2169
imp 2170 80
spec 83 6 412
subst 2171 0 1 613 2172
mp 2097 412 2173
intro 2174
mp 151 2167 2175
intro 2176
dne 2177
intro 2178
gen 2179
intro 2180
gen 2181
mp 2101 2115 2182
mp 166 2092 2183
intro 2184
= 152 0
imp 2186 80
= 6 152
imp 2188 80
all 2189
imp 2190 80
imp 2187 2191
imp 157 2192
all 2193
= 0 152
imp 2195 80
all 2196
imp 2197 80
imp 221 2198
ind 157
mp 2199 2200 1802
= 152 152
spec 2189 1 412
refl 152
law 2204
mp 2202 2203 2205
intro 2206
intro 2207
intro 2208
gen 2209
mp 2194 2201 2210
mp 158 2185 2211
intro 2212
= 128 17
imp 2214 80
all 2215
imp 2216 80
spec 140 5 412
= 1918 5
imp 2219 80
all 2220
imp 2221 80
imp 89 2222
imp 1922 2223
= 1926 17
imp 2225 80
all 2226
imp 2227 80
imp 89 2145
imp 2228 2229
all 2230
spec 106 6 412
spec 2231 1 2232
spec 2224 5 2233
mp 145 2234 412
spec 91 1 412
spec 90 5 2236
subst 758 5 1 412 760
mp 610 2237 2238
mp 163 2235 2239
mp 2217 2218 2240
intro 2241
intro 2242
gen 2243
gen 2244
mp 149 2213 2245
intro 2246
nz 1
law 2248
+ 5 152
= 2250 1986
+ 1 6
= 2252 1984
= 6 0
imp 2253 2254
+ 1 127
= 2256 13
= 127 5
imp 2257 2258
all 2259
spec 46 152 412
spec 2260 0 2261
spec 2255 5 2262
+ 17 6
= 2264 1
+ 127 5
= 2266 1
= 1 2065
add0 5
law 2269
refl 1986
law 2271
subst 2268 1986 5 2270 2272
subst 2267 5 1986 2273 412
+ 51 13
= 1 2266
+ 51 17
+ 2277 5
= 2278 1
+ 51 18
= 2280 322
= 25 42
spec 15 5 412
spec 2282 1 2283
refl 2014
law 2285
subst 2281 8 13 2284 2286
+ 2277 1
+ 51 25
= 2288 2289
spec 2016 5 2017
spec 2290 1 2291
subst 2279 2014 2275 2287 2292
= 2266 13
= 127 1
spec 2282 51 2283
+ 17 51
= 1 2297
= 2297 1
s 2065
= 2300 152
refl 1987
law 2302
subst 2301 1986 5 2270 2303
addS 5 0
law 2305
subst 2299 1987 6 2304 2306
refl 1981
law 2308
subst 2298 1981 6 2307 2309
subst 2295 1981 1950 2296 2310
refl 7
law 2312
subst 2294 6 1950 2311 2313
subst 2267 2013 2275 2293 2314
subst 2276 7 2275 2315 2313
+ 5 322
+ 17 1950
= 2318 1
+ 17 322
= 2320 2289
+ 93 8
+ 5 94
= 2322 2323
all 2324
spec 34 5 412
spec 2325 51 2326
spec 2321 1 2327
subst 2319 2014 2275 2287 2328
= 2264 25
refl 2250
law 2331
subst 2330 152 322 2000 2332
subst 2265 2317 2275 2329 2333
subst 2265 2275 7 2316 2334
subst 2265 7 1986 2274 2335
mp 2251 2263 2336
mp 2186 2249 2337
mp 80 412 2338
intro 2339
gen 2340
mp 138 412 2341
intro 2342
dne 2343
intro 2344
gen 2345
mp 141 2247 2346
intro 2347
= 1918 127
imp 2349 80
all 2350
imp 2351 80
spec 2350 1 412
+ 1917 5
= 2354 152
= 1 1934
refl 25
law 2357
subst 2356 25 5 412 2358
subst 758 5 25 2359 760
= 2354 1
+ 51 42
s 25
s 1934
= 1 2364
= 2364 1
+ 42 51
+ 5 93
+ 2368 51
= 2369 1
+ 1 2277
= 2317 2014
spec 34 1 412
spec 33 51 2373
spec 2372 17 2374
+ 1 2297
+ 5 2023
= 2377 8
= 94 1943
spec 15 17 412
spec 2379 51 2380
refl 2376
law 2382
subst 2378 2297 2277 2381 2383
+ 2368 1
= 2385 2323
spec 23 1 412
spec 22 17 2387
spec 2386 51 2388
subst 2370 2376 2371 2384 2389
subst 2370 2371 2362 2375 2390
s 42
= 1 2369
+ 42 0
s 2394
+ 2368 0
s 2396
= 2397 152
add0 42
law 2399
refl 2395
law 2401
subst 2398 2394 42 2400 2402
addS 42 0
law 2404
subst 2370 2395 2392 2403 2405
refl 2367
law 2407
subst 2393 2367 2392 2406 2408
= 2364 152
spec 2379 1 2380
refl 2363
law 2412
subst 2410 25 42 2411 2413
subst 2366 2392 2367 2409 2414
subst 2366 2367 2362 2391 2415
subst 2365 2363 2362 2416 2413
+ 2006 5
= 2418 1
+ 51 1934
= 2420 322
refl 2289
law 2422
subst 2421 25 42 2411 2423
= 2007 1953
spec 2016 17 2017
spec 2425 1 2426
subst 2419 2289 2362 2424 2427
= 2354 13
= 1917 1
= 1 2023
= 2023 1
= 2029 152
refl 2300
law 2434
subst 2433 2065 17 2067 2435
addS 17 0
law 2437
subst 2432 2300 127 2436 2438
refl 2297
law 2440
subst 2431 2297 127 2439 2441
subst 2430 2297 2277 2381 2442
refl 128
law 2444
subst 2429 127 2277 2443 2445
subst 2361 2288 2362 2428 2446
subst 2361 2362 2363 2417 2447
subst 2355 25 5 2360 2448
mp 129 2353 2449
intro 2450
mp 2352 412 2451
intro 2452
gen 2453
mp 88 412 2454
intro 2455
dne 2456
intro 2457
gen 2458
gen 2459
mp 135 2348 2460
intro 2461
+ 175 1
= 2463 114
imp 2464 80
all 2465
imp 2466 80
+ 989 1
= 2468 175
imp 2469 80
all 2470
imp 2471 80
* 5 93
+ 2473 1152
+ 175 2474
= 2475 114
spec 2470 2474 412
* 17 108
+ 2478 61
+ 989 2479
* 1 93
= 2480 2481
+ 174 5
= 1 174
+ 178 17
= 1 2485
refl 2483
law 2487
subst 2486 2483 108 412 2488
refl 108
law 2490
subst 2484 108 2483 2489 2491
* 2485 5
+ 2478 2493
+ 989 2494
* 2485 1
= 2495 2496
= 1 1954
refl 94
law 2499
subst 2498 94 17 412 2500
subst 588 17 94 2501 590
= 2495 1
* 1 174
* 93 174
+ 2473 2505
+ 2504 2506
+ 61 2507
* 2483 94
* 2485 1954
= 1 2510
= 2510 1
+ 5 174
* 2513 1943
+ 17 178
+ 5 108
* 2515 2516
= 2517 1
+ 61 2473
+ 2504 2505
+ 2519 2520
* 5 17
+ 2522 2478
* 5 178
* 108 178
+ 2524 2525
+ 2523 2526
= 2527 1
+ 2473 2520
+ 61 2529
+ 2478 2526
+ 2522 2531
+ 2522 1
= 2532 2533
+ 2524 1
+ 2478 2535
+ 2478 1
+ 2524 2537
= 2536 2538
+ 2505 8
+ 2505 1
+ 5 2541
= 2540 2542
all 2543
spec 34 2473 412
spec 2544 2504 2545
spec 2539 2505 2546
refl 2530
law 2548
subst 2534 2529 2507 2547 2549
+ 2523 1
+ 2522 2537
= 2551 2552
* 17 93
+ 2554 5
+ 2555 1
+ 2554 8
= 2556 2557
all 2558
spec 23 61 412
spec 2559 2473 2560
spec 2553 2520 2561
subst 2528 2530 2508 2550 2562
* 5 1943
* 174 1943
+ 2564 2565
* 17 2516
* 178 2516
+ 2567 2568
= 2569 1
+ 2519 2565
+ 2523 2568
= 2572 2551
= 2568 1
+ 863 175
+ 186 989
= 2576 1
+ 2504 175
+ 2524 989
= 2579 2535
* 178 1
* 1 178
= 2581 2582
spec 63 174 412
spec 2583 93 2584
refl 2578
law 2586
subst 2580 175 2505 2585 2587
+ 1 989
= 2576 2589
spec 2583 1 2584
refl 2575
law 2592
subst 2590 863 2504 2591 2593
subst 2577 2578 2520 2588 2594
* 178 8
+ 186 2581
= 2596 2597
* 566 8
* 566 1
+ 592 2600
= 2599 2601
all 2602
spec 71 174 412
spec 2603 1 2604
spec 2598 93 2605
subst 2574 2575 2520 2595 2606
refl 2571
law 2608
subst 2573 2565 2520 2607 2609
+ 1 2568
= 2569 2611
= 2567 1
+ 56 2473
+ 66 2478
+ 1 2478
= 2615 2616
* 1 17
= 67 2618
spec 63 5 412
spec 2619 1 2620
refl 2614
law 2622
subst 2617 56 61 2621 2623
* 93 8
+ 116 1388
= 2625 2626
all 2627
spec 71 5 412
spec 2628 1 2629
spec 69 93 2630
subst 2613 2614 2519 2624 2631
refl 2566
law 2633
subst 2612 2564 2519 2632 2634
subst 2570 2571 2521 2610 2635
* 2515 1
+ 67 2581
= 2637 2638
* 1934 1
+ 1388 56
= 2640 2641
all 2642
spec 77 5 412
spec 2643 174 2644
spec 2639 1943 2645
subst 2518 2566 2521 2636 2646
subst 2518 2521 2508 2563 2647
* 2513 94
* 2515 1954
= 2650 2637
refl 2649
law 2652
subst 2651 94 1943 1960 2653
* 1 1954
= 2510 2655
+ 178 1
+ 1 178
= 2657 2658
spec 15 174 412
spec 2659 5 2660
refl 2509
law 2662
subst 2656 2483 2513 2661 2663
subst 2512 2649 2514 2654 2664
subst 2512 2514 2508 2648 2665
subst 2511 2509 2508 2666 2663
+ 2504 2473
+ 61 2668
+ 2505 2669
+ 2524 2478
+ 2522 2671
+ 2525 2672
= 2673 1
+ 2505 2668
+ 61 2675
+ 2525 2671
+ 2522 2677
= 2678 2533
= 2677 1
+ 2505 2473
+ 2504 2681
+ 2525 2478
+ 2524 2683
= 2684 2535
+ 2525 1
+ 1 2525
= 2686 2687
spec 15 2505 412
spec 2688 2473 2689
refl 2682
law 2691
subst 2685 2681 2506 2690 2692
+ 2525 2535
+ 2524 2686
= 2694 2695
* 174 566
+ 2697 8
+ 2697 1
+ 5 2699
= 2698 2700
all 2701
spec 34 2505 412
spec 2702 2504 2703
spec 2696 2473 2704
subst 2680 2682 2507 2693 2705
refl 2676
law 2707
subst 2679 2675 2507 2706 2708
+ 2525 2533
+ 2522 2686
= 2710 2711
spec 2702 61 2703
spec 2712 2668 2713
subst 2674 2676 2508 2709 2714
* 2483 1
+ 2473 2716
+ 2505 2717
+ 2525 2494
= 2719 2686
= 2494 1
+ 61 2504
+ 2473 2722
+ 2522 2524
+ 2478 2724
= 2725 1
+ 2473 2504
+ 61 2727
+ 2478 2524
+ 2522 2729
= 2730 2533
= 2537 2616
spec 15 2473 412
spec 2732 2504 2733
refl 2728
law 2735
subst 2731 2727 2668 2734 2736
+ 2478 2533
= 2738 2552
spec 2544 61 2545
spec 2739 2504 2740
subst 2726 2728 2669 2737 2741
= 2494 2537
= 2493 1
* 2513 1
* 2515 5
= 2746 1
+ 56 863
+ 66 186
= 2749 1
+ 61 863
+ 2522 186
= 2752 2533
refl 2751
law 2754
subst 2753 863 2504 2591 2755
+ 1 186
= 2749 2757
refl 2748
law 2759
subst 2758 56 61 2621 2760
subst 2750 2751 2722 2756 2761
spec 2639 1 2645
subst 2747 2748 2722 2762 2763
= 2493 61
refl 2716
law 2766
subst 2765 2483 2513 2661 2767
subst 2744 2745 2722 2764 2768
refl 2717
law 2770
subst 2743 2716 2722 2769 2771
subst 2721 2723 2669 2742 2772
refl 2718
law 2774
subst 2720 2717 2669 2773 2775
+ 1 2494
= 2495 2777
+ 175 2717
refl 2779
law 2780
subst 2778 175 2505 2585 2781
subst 2503 2718 2670 2776 2782
subst 2503 2670 2508 2715 2783
subst 2503 2508 2509 2667 2784
subst 2497 94 17 2502 2785
subst 2482 2483 108 2492 2786
mp 2476 2477 2787
intro 2788
mp 2472 412 2789
intro 2790
gen 2791
mp 97 412 2792
intro 2793
dne 2794
mp 2467 412 2795
intro 2796
gen 2797
mp 112 412 2798
intro 2799
dne 2800
intro 2801
intro 2802
gen 2803
gen 2804
gen 2805
gen 2806
mp 126 2462 2807
intro 2808
= 109 17
imp 2810 80
all 2811
imp 2812 80
= 1968 93
imp 2814 80
all 2815
imp 2816 80
+ 108 8
= 2818 17
spec 2815 8 412
+ 174 18
= 2821 1
= 2821 13
+ 174 17
= 1 2824
refl 1954
law 2826
subst 2825 1954 93 412 2827
subst 1002 93 1954 2828 1004
+ 1 2516
+ 1954 1
+ 2824 5
= 1 2832
= 2832 1
+ 2516 1
+ 17 174
+ 2836 5
= 2837 1
+ 5 1957
spec 2325 1 2326
spec 32 108 2840
+ 5 109
+ 17 2483
= 2843 25
+ 1 174
= 1968 2845
spec 15 108 412
spec 2846 1 2847
refl 2842
law 2849
subst 2844 109 1957 2848 2850
+ 2836 1
+ 17 1968
= 2852 2853
+ 1934 1
= 2855 2322
all 2856
spec 23 5 412
spec 2857 108 2858
spec 2854 1 2859
subst 2838 2842 2839 2851 2860
subst 2838 2839 2830 2841 2861
= 2832 13
spec 2846 5 2847
refl 2831
law 2865
subst 2863 1954 2516 2864 2866
subst 2834 2835 2830 2862 2867
subst 2833 2831 2830 2868 2866
+ 108 13
+ 5 17
+ 174 2871
= 2872 1
+ 1 1954
+ 5 2824
= 2875 8
refl 2874
law 2877
subst 2876 1954 2516 2864 2878
+ 178 8
+ 5 2657
= 2880 2881
all 2882
spec 34 108 412
spec 2883 1 2884
spec 1970 5 2885
subst 2873 2874 2830 2879 2886
= 2821 1968
refl 2818
law 2889
subst 2888 8 13 2284 2890
subst 2822 2870 2830 2887 2891
subst 2822 2830 2831 2869 2892
subst 2823 1954 93 2829 2893
subst 2822 94 17 2502 2894
mp 2819 2820 2895
intro 2896
mp 2817 412 2897
intro 2898
gen 2899
mp 97 412 2900
intro 2901
dne 2902
mp 2813 412 2903
intro 2904
gen 2905
mp 97 412 2906
intro 2907
dne 2908
intro 2909
intro 2910
gen 2911
gen 2912
gen 2913
mp 107 2809 2914
intro 2915
= 1986 1
spec 87 0 412
= 2065 1
subst 2919 5 1 412 2270
mp 2917 2918 2920
intro 2921
intro 2922
gen 2923
gen 2924
mp 92 2916 2925
intro 2926
spec 81 1 412
spec 3 1 412
mp 3 2928 2929
intro 2930
gen 2931
mp 84 2927 2932
intro 2933
+ 93 17
* 2935 5
= 2936 1
* 1 18
* 5 2935
= 2939 1
+ 2618 61
+ 2473 2522
= 2942 1
+ 67 61
+ 116 2522
+ 116 1
= 2945 2946
spec 63 1 412
spec 62 5 2948
refl 2944
law 2950
subst 2947 61 56 2949 2951
+ 1 2522
= 2942 2953
spec 62 17 2948
refl 2941
law 2956
subst 2954 2618 67 2955 2957
subst 2943 2944 74 2952 2958
* 5 94
+ 2473 56
= 2960 2961
spec 71 1 412
spec 70 17 2963
spec 2962 5 2964
subst 2940 2941 74 2959 2965
* 2935 1
* 1 2935
= 2967 2968
spec 63 18 412
spec 2969 1 2970
subst 2937 2938 74 2966 2971
gen 2972
gen 2973
gen 2974
mp 78 2934 2975
intro 2976
* 17 2250
+ 66 464
= 2978 2979
imp 69 2980
all 2981
* 5 1984
+ 56 512
= 2983 2984
ind 69
* 17 1986
= 2987 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2991 2992
= 1 383
refl 512
law 2995
subst 2994 512 0 521 2996
refl 2990
law 2998
subst 2993 0 512 2997 2999
= 1 2991
add0 56
law 3002
subst 3001 2990 56 3003 2999
subst 2989 2990 2984 3000 3004
= 2987 67
refl 2983
law 3007
subst 3006 1984 1 1990 3008
subst 2988 56 2984 3005 3009
mp 2985 2986 3010
* 93 2264
= 3012 1
* 17 9
s 18
* 93 3015
= 3016 1
+ 65 17
* 93 18
+ 3019 93
= 3020 1
+ 68 17
+ 236 116
+ 3023 93
= 3024 1
+ 67 17
+ 66 3026
+ 116 93
+ 236 3028
+ 236 1
= 3029 3030
= 1 380
mulS 17 1
law 3033
refl 464
law 3035
subst 3032 464 3026 3034 3036
refl 3027
law 3038
subst 3031 3026 464 3037 3039
+ 3023 1
+ 236 2946
= 3041 3042
+ 861 5
+ 3044 1
+ 861 8
= 3045 3046
all 3047
spec 23 66 412
spec 3048 67 3049
spec 3043 17 3050
subst 3025 3027 2979 3040 3051
= 3020 1943
refl 3018
law 3054
subst 3053 65 68 412 3055
subst 3021 3022 2979 3052 3056
mulS 17 8
law 3058
subst 3017 3018 2979 3057 3059
= 3012 1388
addS 5 1
law 3062
refl 2978
law 3064
subst 3061 2250 9 3063 3065
subst 3013 3014 2979 3060 3066
intro 3067
gen 3068
mp 2982 3011 3069
gen 3070
gen 3071
mp 72 2977 3072
intro 3073
* 5 152
* 152 5
= 3075 3076
imp 62 3077
all 3078
= 518 48
ind 62
= 512 1
* 0 5
= 1 3083
spec 49 1 412
refl 48
law 3086
subst 3084 48 0 3085 3087
mul0 1
law 3089
subst 3082 0 48 3088 3090
mp 3080 3081 3091
* 17 6
= 3093 1
+ 56 5
+ 66 17
= 3096 1
+ 61 5
* 6 17
= 1 3099
spec 59 1 412
spec 58 5 3101
refl 3076
law 3103
subst 3100 3076 3098 3102 3104
= 3096 42
refl 3095
law 3107
subst 3106 56 61 412 3108
subst 3097 3098 3076 3105 3109
mulS 5 1
law 3111
subst 3094 3095 3076 3110 3112
intro 3113
gen 3114
mp 3079 3092 3115
gen 3116
mp 64 3074 3117
intro 3118
* 6 152
+ 3075 152
= 3120 3121
imp 58 3122
all 3123
* 152 0
+ 518 0
= 3125 3126
ind 58
* 6 0
= 3129 1
+ 512 0
= 1 3131
add0 518
law 3133
refl 3126
law 3135
subst 3132 3126 518 3134 3136
= 1 512
refl 518
law 3139
subst 3138 518 0 3090 3140
subst 1171 518 3126 3137 3141
mul0 152
law 3143
subst 3130 0 3126 3142 3144
mp 3127 3128 3145
* 127 6
= 3147 1
+ 55 6
* 127 5
+ 3150 127
= 3151 1
+ 57 6
+ 66 5
+ 3154 127
= 3155 1
+ 57 5
s 3157
+ 3154 17
s 3159
= 3160 1
+ 3095 1
s 3162
+ 3096 5
s 3164
= 3165 1
+ 3095 152
+ 3096 6
= 3168 2252
= 1 3093
refl 3075
law 3171
subst 3170 3075 3095 3112 3172
refl 3167
law 3174
subst 3169 3095 3075 3173 3175
= 1 3168
addS 3095 1
law 3178
subst 3177 3167 3163 3179 3175
subst 3166 3167 3121 3176 3180
= 3160 152
+ 3154 1
+ 2992 5
= 3183 3184
+ 236 5
+ 3186 1
+ 3030 5
= 3187 3188
all 3189
spec 29 56 412
spec 3190 1 3191
spec 3185 5 3192
refl 3158
law 3194
subst 3182 3157 3162 3193 3195
subst 3161 3163 3121 3181 3196
addS 57 5
law 3198
subst 3156 3158 3121 3197 3199
= 3151 2256
refl 3149
law 3202
subst 3201 55 57 412 3203
subst 3152 3153 3121 3200 3204
mulS 6 1
law 3206
subst 3148 3149 3121 3205 3207
intro 3208
gen 3209
mp 3124 3146 3210
gen 3211
mp 60 3119 3212
intro 3213
* 51 152
= 3215 152
imp 53 3216
all 3217
* 51 0
= 3219 0
ind 53
mul0 51
law 3222
mp 3220 3221 3223
* 51 6
= 3225 1
+ 52 51
* 51 5
+ 3228 51
= 3229 1
+ 52 0
s 3231
+ 3228 0
s 3233
= 3234 1
s 52
s 3228
= 3237 152
refl 3236
law 3239
subst 3238 52 1 412 3240
= 3234 152
add0 52
law 3243
refl 3232
law 3245
subst 3242 3231 52 3244 3246
subst 3235 3236 152 3241 3247
addS 52 0
law 3249
subst 3230 3232 152 3248 3250
mulS 51 1
law 3252
subst 3226 3227 152 3251 3253
intro 3254
gen 3255
mp 3218 3224 3256
mp 54 3214 3257
intro 3258
* 0 152
= 3260 0
imp 49 3261
all 3262
= 515 0
ind 49
mp 3264 3265 517
* 0 6
= 3267 1
+ 48 0
+ 3083 0
= 3270 1
add0 48
law 3272
subst 3271 48 0 412 3273
mulS 0 1
law 3275
subst 3268 3269 0 3274 3276
intro 3277
gen 3278
mp 3263 3266 3279
mp 50 3259 3280
intro 3281
= 94 25
= 93 17
imp 3283 3284
= 109 8
= 108 5
imp 3286 3287
all 3288
spec 40 17 412
spec 3289 5 3290
spec 3285 1 3291
= 1934 1
= 2368 1
spec 14 5 1979
subst 3294 13 8 3295 412
subst 3293 42 8 3296 2411
mp 36 3292 3297
intro 3298
gen 3299
gen 3300
gen 3301
mp 47 3282 3302
intro 3303
+ 17 152
= 3305 2250
imp 3306 37
imp 38 3307
all 3308
= 1986 1984
imp 3310 85
ind 38
= 17 1
subst 2919 1984 1 1990 412
subst 3313 1986 1 3314 2273
intro 3315
mp 3311 3312 3316
= 2363 9
inj 25 8
law 3319
+ 93 6
= 3321 1
subst 3322 2250 9 3063 412
= 1 3321
addS 17 1
law 3325
refl 3305
law 3327
subst 3324 3305 2363 3326 3328
subst 2366 3305 9 3323 3329
mp 3318 3320 3330
mp 36 412 3331
intro 3332
intro 3333
gen 3334
mp 3309 3317 3335
gen 3336
gen 3337
mp 41 3304 3338
intro 3339
+ 93 18
= 3341 1
+ 2935 5
= 3343 1
+ 2871 1
+ 17 93
+ 3346 1
+ 17 94
= 3347 3348
spec 2857 17 2858
spec 3349 1 3350
= 3343 13
spec 2379 5 2380
refl 19
law 3354
subst 3352 18 2871 3353 3355
subst 3344 3345 31 3351 3356
= 1 3343
+ 2935 1
+ 93 25
= 3359 3360
= 2831 2818
all 3362
spec 23 17 412
spec 3363 5 3364
spec 3361 1 3365
subst 3358 19 20 3366 3355
subst 3342 19 31 3357 3367
gen 3368
gen 3369
gen 3370
mp 35 3340 3371
intro 3372
+ 17 13
+ 1934 17
= 1 3375
spec 3363 1 3364
spec 2856 5 3377
refl 26
law 3379
subst 3376 26 3374 3378 3380
= 3341 94
refl 20
law 3383
subst 3382 8 13 2284 3384
subst 3342 3374 26 3381 3385
subst 3344 20 26 3386 3366
gen 3387
gen 3388
gen 3389
mp 30 3373 3390
intro 3391
+ 18 152
+ 17 2250
= 3393 3394
imp 21 3395
all 3396
+ 8 0
+ 5 1984
= 3398 3399
ind 21
+ 18 0
= 3402 1
= 18 25
= 1 1986
refl 1984
law 3406
subst 3405 1984 1 1990 3407
refl 8
law 3409
subst 3404 1 1984 3408 3410
add0 8
law 3412
subst 3403 8 3399 3411 3413
mp 3400 3401 3414
+ 2935 6
= 3416 1
s 19
s 3343
= 3419 1
s 20
s 3341
= 3422 1
+ 17 9
+ 93 3015
= 3425 94
= 1 2264
subst 3427 2250 9 3063 2332
refl 3424
law 3429
subst 3426 9 2250 3428 3430
= 1 3425
addS 17 8
law 3433
subst 3432 3424 3421 3434 3430
subst 3423 3424 3394 3431 3435
= 3419 152
refl 3418
law 3438
subst 3437 19 20 412 3439
subst 3420 3421 3394 3436 3440
addS 18 1
law 3442
subst 3417 3418 3394 3441 3443
intro 3444
gen 3445
mp 3397 3415 3446
gen 3447
gen 3448
mp 24 3392 3449
intro 3450
+ 152 5
= 2250 3452
imp 14 3453
all 3454
= 1984 2
ind 14
+ 0 5
= 1 3458
refl 2
law 3460
subst 3459 2 1 2929 3461
subst 2917 1 2 3462 1990
mp 3456 3457 3463
= 3015 1
s 13
+ 6 17
= 1 3467
spec 11 1 412
spec 10 5 3469
refl 3452
law 3471
subst 3468 3452 3466 3470 3472
= 3015 152
refl 9
law 3475
subst 3474 8 13 412 3476
subst 3465 3466 3452 3473 3477
subst 2265 9 3452 3478 3063
intro 3479
gen 3480
mp 3455 3464 3481
gen 3482
mp 16 3451 3483
intro 3484
+ 6 152
s 2250
= 3486 3487
imp 10 3488
all 3489
+ 152 0
= 3491 1985
ind 10
+ 6 0
= 3494 1
subst 2188 1 1984 3408 2205
add0 152
law 3497
subst 3495 152 1985 3496 3498
mp 3492 3493 3499
+ 127 6
= 3501 1
s 7
s 2266
= 3504 1
s 9
s 3015
= 3507 152
refl 3506
law 3509
subst 3508 9 2250 3428 3510
= 3504 152
refl 3503
law 3513
subst 3512 7 9 412 3514
subst 3505 3506 3487 3511 3515
addS 6 1
law 3517
subst 3502 3503 3487 3516 3518
intro 3519
gen 3520
mp 3490 3500 3521
gen 3522
mp 12 3485 3523
intro 3524
+ 0 152
= 3526 152
imp 3 3527
all 3528
+ 0 0
= 3530 0
ind 3
add0 0
law 3533
mp 3531 3532 3534
+ 0 6
= 3536 1
s 2
s 3458
= 3539 152
refl 3538
law 3541
subst 3540 2 1 412 3542
addS 0 1
law 3544
subst 3537 3538 152 3543 3545
intro 3546
gen 3547
mp 3529 3535 3548
mp 4 3525 3549"
run_cmd ZsqrtdOrderPA.PeanisMeta.Checked.install ``target ``certificate `ZsqrtdOrderReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ ZsqrtdOrderPA.Peanis.Derives .pa [] target :=
  (ZsqrtdOrderPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : ZsqrtdOrderPA.Peanis.Env) : ZsqrtdOrderPA.Peanis.Holds ρ target :=
  ZsqrtdOrderPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ ZsqrtdOrderPA.Peanis.Derives .pa [] .bot := ZsqrtdOrderPA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((((n3 = 0) → False) → (n5 = 0)) → ((((((n3 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)) → False)) → False)) → ((((n5 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False) → (((((n5 = 0) → False) → (n3 = 0)) → ((((((n5 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)) → False)) → False)) → ((((n3 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)) → False)) → False)) → False)) → False) → False)) → False)) → (((((((n5 = 0) → False) → (n3 = 0)) → ((((((n5 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)) → False)) → False)) → ((((n3 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)) → False)) → False)) → False)) → False) → False)) → False) → (((((n3 = 0) → False) → (n5 = 0)) → ((((((n3 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)) → False)) → False)) → ((((n5 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((0 = 0) → False) → (0 = 0)) → ((((((0 = 0) → False) → ((∀ n4 : Nat, (((((n1 * 0) * 0) + n4) = ((n0 * n3) * n3)) → False)) → False)) → ((((0 = 0) → False) → ((∀ n4 : Nat, (((((n0 * 0) * 0) + n4) = ((n1 * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((((n2 = 0) → False) → (0 = 0)) → ((((((n2 = 0) → False) → ((∀ n4 : Nat, (((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3)) → False)) → False)) → ((((0 = 0) → False) → ((∀ n4 : Nat, (((((n0 * 0) * 0) + n4) = ((n1 * 0) * 0)) → False)) → False)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3)) → False)) → False)) → ((((∀ n4 : Nat, (((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3)) → False)) → False) → (((((n2 = 0) → False) → (0 = 0)) → ((((((n2 = 0) → False) → ((∀ n4 : Nat, (((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3)) → False)) → False)) → ((((0 = 0) → False) → ((∀ n4 : Nat, (((((n0 * 0) * 0) + n4) = ((n1 * 0) * 0)) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((((0 = 0) → False) → (n3 = 0)) → ((((((0 = 0) → False) → ((∀ n4 : Nat, (((((n1 * 0) * 0) + n4) = ((n0 * 0) * 0)) → False)) → False)) → ((((n3 = 0) → False) → ((∀ n4 : Nat, (((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2)) → False)) → False)) → ((((∀ n4 : Nat, (((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2)) → False)) → False) → (((((0 = 0) → False) → (n3 = 0)) → ((((((0 = 0) → False) → ((∀ n4 : Nat, (((((n1 * 0) * 0) + n4) = ((n0 * 0) * 0)) → False)) → False)) → ((((n3 = 0) → False) → ((∀ n4 : Nat, (((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n3 = 0) → False) → (n5 = 0)) → ((((((n3 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)) → False)) → False)) → ((((n5 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False) → (((n3 = 0) → False) → (n5 = 0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((n2 = 0) → False) → (0 = 0)) → ((((((n2 = 0) → False) → ((∀ n4 : Nat, (((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3)) → False)) → False)) → ((((0 = 0) → False) → ((∀ n4 : Nat, (((((n0 * 0) * 0) + n4) = ((n1 * 0) * 0)) → False)) → False)) → False)) → False) → False)) → False) → False) → (((((0 = 0) → False) → (n3 = 0)) → ((((((0 = 0) → False) → ((∀ n4 : Nat, (((((n1 * 0) * 0) + n4) = ((n0 * 0) * 0)) → False)) → False)) → ((((n3 = 0) → False) → ((∀ n4 : Nat, (((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((((n3 = 0) → False) → (n5 = 0)) → ((((((n3 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)) → False)) → False)) → ((((n5 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False) → False) → (((((n2 = 0) → False) → (n4 = 0)) → ((((((n2 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n2) * n2) + n6) = ((n0 * n5) * n5)) → False)) → False)) → ((((n4 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n4) * n4) + n6) = ((n1 * n3) * n3)) → False)) → False)) → False)) → False) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((((n0 * (Nat.succ n2)) * (Nat.succ n2)) + n3) = ((n1 * 0) * 0)) → False)) → False) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  ZsqrtdOrderPA.Peanis.export_negative verified ZsqrtdOrderPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n3 = 0) → False) → (n5 = 0)) ∧ ((((n3 = 0) → False) → (∃ n6 : Nat, ((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)))) ∧ (((n5 = 0) → False) → (∃ n6 : Nat, ((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)))))) → ((((n5 = 0) → False) → (n3 = 0)) ∧ ((((n5 = 0) → False) → (∃ n6 : Nat, ((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)))) ∧ (((n3 = 0) → False) → (∃ n6 : Nat, ((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4))))))) ∧ (((((n5 = 0) → False) → (n3 = 0)) ∧ ((((n5 = 0) → False) → (∃ n6 : Nat, ((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)))) ∧ (((n3 = 0) → False) → (∃ n6 : Nat, ((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)))))) → ((((n3 = 0) → False) → (n5 = 0)) ∧ ((((n3 = 0) → False) → (∃ n6 : Nat, ((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)))) ∧ (((n5 = 0) → False) → (∃ n6 : Nat, ((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((0 = 0) → False) → (0 = 0)) ∧ ((((0 = 0) → False) → (∃ n4 : Nat, ((((n1 * 0) * 0) + n4) = ((n0 * n3) * n3)))) ∧ (((0 = 0) → False) → (∃ n4 : Nat, ((((n0 * 0) * 0) + n4) = ((n1 * n2) * n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n2 = 0) → False) → (0 = 0)) ∧ ((((n2 = 0) → False) → (∃ n4 : Nat, ((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3)))) ∧ (((0 = 0) → False) → (∃ n4 : Nat, ((((n0 * 0) * 0) + n4) = ((n1 * 0) * 0)))))) → (∃ n4 : Nat, ((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3)))) ∧ ((∃ n4 : Nat, ((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3))) → ((((n2 = 0) → False) → (0 = 0)) ∧ ((((n2 = 0) → False) → (∃ n4 : Nat, ((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3)))) ∧ (((0 = 0) → False) → (∃ n4 : Nat, ((((n0 * 0) * 0) + n4) = ((n1 * 0) * 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((0 = 0) → False) → (n3 = 0)) ∧ ((((0 = 0) → False) → (∃ n4 : Nat, ((((n1 * 0) * 0) + n4) = ((n0 * 0) * 0)))) ∧ (((n3 = 0) → False) → (∃ n4 : Nat, ((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2)))))) → (∃ n4 : Nat, ((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2)))) ∧ ((∃ n4 : Nat, ((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2))) → ((((0 = 0) → False) → (n3 = 0)) ∧ ((((0 = 0) → False) → (∃ n4 : Nat, ((((n1 * 0) * 0) + n4) = ((n0 * 0) * 0)))) ∧ (((n3 = 0) → False) → (∃ n4 : Nat, ((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n3 = 0) → False) → (n5 = 0)) ∧ ((((n3 = 0) → False) → (∃ n6 : Nat, ((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)))) ∧ (((n5 = 0) → False) → (∃ n6 : Nat, ((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)))))) → (((n3 = 0) → False) → (n5 = 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n2 = 0) → False) → (0 = 0)) ∧ ((((n2 = 0) → False) → (∃ n4 : Nat, ((((n1 * n2) * n2) + n4) = ((n0 * n3) * n3)))) ∧ (((0 = 0) → False) → (∃ n4 : Nat, ((((n0 * 0) * 0) + n4) = ((n1 * 0) * 0)))))) → False) → ((((0 = 0) → False) → (n3 = 0)) ∧ ((((0 = 0) → False) → (∃ n4 : Nat, ((((n1 * 0) * 0) + n4) = ((n0 * 0) * 0)))) ∧ (((n3 = 0) → False) → (∃ n4 : Nat, ((((n0 * n3) * n3) + n4) = ((n1 * n2) * n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n3 = 0) → False) → (n5 = 0)) ∧ ((((n3 = 0) → False) → (∃ n6 : Nat, ((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)))) ∧ (((n5 = 0) → False) → (∃ n6 : Nat, ((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)))))) → False) → ((((n2 = 0) → False) → (n4 = 0)) ∧ ((((n2 = 0) → False) → (∃ n6 : Nat, ((((n1 * n2) * n2) + n6) = ((n0 * n5) * n5)))) ∧ (((n4 = 0) → False) → (∃ n6 : Nat, ((((n0 * n4) * n4) + n6) = ((n1 * n3) * n3))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, ((((n0 * (Nat.succ n2)) * (Nat.succ n2)) + n3) = ((n1 * 0) * 0))) → False)))))))))))) :=
  ZsqrtdOrderPA.Peanis.export_correct verified ZsqrtdOrderPA.Peanis.emptyEnv em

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
end ZsqrtdOrderReplay
