-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact ZsqrtdMulReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace ZsqrtdMulPA.Peanis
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

end ZsqrtdMulPA.Peanis



namespace ZsqrtdMulPA.Peanis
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

end ZsqrtdMulPA.Peanis



namespace ZsqrtdMulPA.Peanis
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

end ZsqrtdMulPA.Peanis



namespace ZsqrtdMulPA.Peanis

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

end ZsqrtdMulPA.Peanis



namespace ZsqrtdMulPA.Peanis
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

end ZsqrtdMulPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace ZsqrtdMulPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``ZsqrtdMulPA.Peanis.Term.var
  | "z" => some ``ZsqrtdMulPA.Peanis.Term.zero
  | "s" => some ``ZsqrtdMulPA.Peanis.Term.succ
  | "+" => some ``ZsqrtdMulPA.Peanis.Term.add
  | "*" => some ``ZsqrtdMulPA.Peanis.Term.mul
  | "bot" => some ``ZsqrtdMulPA.Peanis.Form.bot
  | "=" => some ``ZsqrtdMulPA.Peanis.Form.eq
  | "in" => some ``ZsqrtdMulPA.Peanis.Form.mem
  | "imp" => some ``ZsqrtdMulPA.Peanis.Form.imp
  | "all" => some ``ZsqrtdMulPA.Peanis.Form.allN
  | "allS" => some ``ZsqrtdMulPA.Peanis.Form.allS
  | "refl" => some ``ZsqrtdMulPA.Peanis.Law.refl
  | "inj" => some ``ZsqrtdMulPA.Peanis.Law.injective
  | "nz" => some ``ZsqrtdMulPA.Peanis.Law.nonzero
  | "add0" => some ``ZsqrtdMulPA.Peanis.Law.addZero
  | "addS" => some ``ZsqrtdMulPA.Peanis.Law.addSucc
  | "mul0" => some ``ZsqrtdMulPA.Peanis.Law.mulZero
  | "mulS" => some ``ZsqrtdMulPA.Peanis.Law.mulSucc
  | "?" => some ``ZsqrtdMulPA.Peanis.Proof.hole
  | "hyp" => some ``ZsqrtdMulPA.Peanis.Proof.hyp
  | "law" => some ``ZsqrtdMulPA.Peanis.Proof.law
  | "intro" => some ``ZsqrtdMulPA.Peanis.Proof.intro
  | "mp" => some ``ZsqrtdMulPA.Peanis.Proof.app
  | "dne" => some ``ZsqrtdMulPA.Peanis.Proof.dne
  | "gen" => some ``ZsqrtdMulPA.Peanis.Proof.genN
  | "genS" => some ``ZsqrtdMulPA.Peanis.Proof.genS
  | "spec" => some ``ZsqrtdMulPA.Peanis.Proof.specN
  | "specS" => some ``ZsqrtdMulPA.Peanis.Proof.specS
  | "subst" => some ``ZsqrtdMulPA.Peanis.Proof.subst
  | "ind" => some ``ZsqrtdMulPA.Peanis.Proof.ind
  | "comp" => some ``ZsqrtdMulPA.Peanis.Proof.comp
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

elab "zsqrtd_mul_pa_table% " table:str : term => readTable constructorName table.getString

end ZsqrtdMulPA.Peanis.Export



namespace ZsqrtdMulPA.PeanisMeta.Direct
open ZsqrtdMulPA.Peanis Lean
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
  | term (t : ZsqrtdMulPA.Peanis.Term)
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

def termM : ZsqrtdMulPA.Peanis.Term → M Expr
  | .var n => do aM ``ZsqrtdMulPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``ZsqrtdMulPA.Peanis.Term.zero
  | .succ x => do aM ``ZsqrtdMulPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``ZsqrtdMulPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``ZsqrtdMulPA.Peanis.Term.mul #[← termM x,← termM y]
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

end ZsqrtdMulPA.PeanisMeta.Direct

open ZsqrtdMulPA.Peanis Lean
namespace ZsqrtdMulPA.PeanisMeta.Checked
open ZsqrtdMulPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (ZsqrtdMulPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : ZsqrtdMulPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : ZsqrtdMulPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end ZsqrtdMulPA.PeanisMeta.Checked

namespace ZsqrtdMulPA.PeanisMeta.Checked
open ZsqrtdMulPA.Peanis Lean Direct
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
end ZsqrtdMulPA.PeanisMeta.Checked



namespace ZsqrtdMulReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : ZsqrtdMulPA.Peanis.Form :=
  zsqrtd_mul_pa_table% "v n2
z
= 0 1
bot
imp 2 3
v n0
= 5 1
imp 4 6
s 1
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
* 26 0
= 40 1
imp 41 3
* 26 5
= 43 1
imp 42 44
v n5
* 46 9
* 8 47
* 48 47
+ 49 5
* 46 0
* 13 51
* 52 51
= 50 53
imp 54 3
all 55
imp 56 3
imp 42 57
imp 44 3
* 46 22
* 13 60
* 61 60
+ 62 5
* 46 26
* 8 64
* 65 64
= 63 66
imp 67 3
all 68
imp 69 3
imp 59 70
imp 71 3
imp 58 72
imp 73 3
imp 74 3
imp 45 75
imp 76 3
imp 39 77
all 78
all 79
all 80
all 81
all 82
all 83
* 51 0
= 12 85
imp 86 3
all 87
imp 88 3
imp 4 89
* 60 22
+ 91 5
= 92 28
imp 93 3
all 94
imp 95 3
imp 21 96
imp 97 3
imp 90 98
imp 99 3
imp 100 3
imp 7 101
imp 102 3
imp 59 2
* 8 60
* 105 60
+ 106 5
* 64 26
= 107 108
imp 109 3
all 110
imp 111 3
imp 59 112
* 47 9
+ 114 5
* 8 51
* 116 51
= 115 117
imp 118 3
all 119
imp 120 3
imp 4 121
imp 122 3
imp 113 123
imp 124 3
imp 125 3
imp 104 126
imp 127 3
imp 103 128
all 129
all 130
all 131
all 132
all 133
v n11
v n10
* 135 136
= 137 1
v n9
v n8
* 139 140
= 141 1
v n7
* 143 13
= 144 1
= 64 1
= 136 1
imp 147 3
= 140 1
imp 148 149
* 8 135
* 151 135
+ 152 5
v n13
* 154 136
* 155 136
= 153 156
imp 157 3
all 158
imp 159 3
imp 148 160
imp 149 3
* 154 139
* 163 139
+ 164 5
v n12
* 8 166
* 167 166
= 165 168
imp 169 3
all 170
imp 171 3
imp 162 172
imp 173 3
imp 161 174
imp 175 3
imp 176 3
imp 150 177
imp 178 3
= 13 1
imp 180 3
= 26 1
imp 181 182
* 8 143
* 184 143
+ 185 5
* 154 13
* 187 13
= 186 188
imp 189 3
all 190
imp 191 3
imp 181 192
imp 182 3
* 154 46
* 195 46
+ 196 5
* 8 140
* 198 140
= 197 199
imp 200 3
all 201
imp 202 3
imp 194 203
imp 204 3
imp 193 205
imp 206 3
imp 207 3
imp 183 208
imp 209 3
* 9 0
= 211 1
* 22 5
= 213 1
* 135 143
* 136 13
+ 215 216
* 166 139
* 1 140
+ 218 219
* 220 46
* 1 139
* 166 140
+ 222 223
* 224 26
+ 221 225
+ 217 226
+ 227 0
* 136 143
* 135 13
+ 229 230
* 224 46
* 220 26
+ 232 233
+ 231 234
+ 235 9
= 228 236
* 135 46
* 136 26
+ 238 239
* 139 143
* 140 13
+ 241 242
+ 240 243
+ 244 5
* 136 46
* 135 26
+ 246 247
* 140 143
* 139 13
+ 249 250
+ 248 251
+ 252 22
= 245 253
* 154 0
* 255 0
= 12 256
imp 257 3
all 258
imp 259 3
imp 4 260
* 154 22
* 262 22
+ 263 5
= 264 28
imp 265 3
all 266
imp 267 3
imp 21 268
imp 269 3
imp 261 270
imp 271 3
imp 272 3
imp 7 273
imp 274 3
imp 254 275
imp 237 276
imp 214 277
imp 212 278
imp 210 279
imp 179 280
imp 146 281
imp 145 282
imp 142 283
imp 138 284
all 285
all 286
all 287
all 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
all 297
imp 298 3
imp 134 299
imp 300 3
imp 301 3
imp 84 302
imp 303 3"
noncomputable def certificate : ZsqrtdMulPA.Peanis.Proof :=
  zsqrtd_mul_pa_table% "z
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
v n5
* 212 112
* 213 112
+ 214 1
* 146 17
= 215 216
imp 217 89
all 218
imp 219 89
* 5 112
* 212 221
* 222 221
+ 223 1
* 5 17
* 127 225
* 226 225
= 224 227
imp 228 89
all 229
imp 230 89
imp 220 231
all 232
all 233
all 234
all 235
all 236
= 17 0
imp 238 89
imp 239 191
* 51 112
* 241 112
+ 242 1
v n6
* 244 17
* 245 17
= 243 246
imp 247 89
all 248
imp 249 89
imp 239 250
* 244 5
* 252 5
+ 253 1
* 51 127
* 255 127
= 254 256
imp 257 89
all 258
imp 259 89
imp 192 260
imp 261 89
imp 251 262
imp 263 89
imp 264 89
imp 240 265
imp 266 89
= 146 0
imp 268 89
* 127 1
= 270 0
imp 269 271
* 51 213
* 273 213
+ 274 1
* 212 17
* 244 276
* 277 276
= 275 278
imp 279 89
all 280
imp 281 89
imp 269 282
imp 271 89
* 212 5
* 244 285
* 286 285
+ 287 1
* 212 127
* 51 289
* 290 289
= 288 291
imp 292 89
all 293
imp 294 89
imp 284 295
imp 296 89
imp 283 297
imp 298 89
imp 299 89
imp 272 300
imp 301 89
imp 267 302
all 303
all 304
all 305
all 306
all 307
all 308
* 276 17
= 243 310
imp 311 89
all 312
imp 313 89
imp 239 314
* 285 5
+ 316 1
= 317 256
imp 318 89
all 319
imp 320 89
imp 192 321
imp 322 89
imp 315 323
imp 324 89
imp 325 89
imp 240 326
imp 327 89
imp 284 238
* 51 285
* 330 285
+ 331 1
* 289 127
= 332 333
imp 334 89
all 335
imp 336 89
imp 284 337
* 51 276
* 339 276
= 215 340
imp 341 89
all 342
imp 343 89
imp 239 344
imp 345 89
imp 338 346
imp 347 89
imp 348 89
imp 329 349
imp 350 89
imp 328 351
all 352
all 353
all 354
all 355
all 356
+ 51 1
= 358 17
imp 359 89
all 360
imp 361 89
= 358 5
imp 363 89
all 364
imp 365 89
= 358 69
imp 367 89
all 368
imp 369 89
imp 366 370
imp 362 371
all 372
all 373
= 59 0
= 5 0
imp 376 89
imp 377 191
imp 375 378
all 379
all 380
imp 192 376
imp 375 382
all 383
all 384
= 113 18
= 17 113
imp 376 387
imp 386 388
all 389
all 390
all 391
all 392
= 112 18
imp 191 394
imp 386 395
all 396
all 397
all 398
all 399
+ 0 5
= 25 401
= 5 17
imp 403 89
imp 191 404
imp 405 89
imp 402 406
imp 375 407
all 408
all 409
all 410
= 25 127
imp 412 89
all 413
imp 414 89
* 244 127
* 416 127
+ 417 1
= 418 214
imp 419 89
all 420
imp 421 89
+ 246 1
= 423 316
imp 424 89
all 425
imp 426 89
imp 422 427
imp 121 428
imp 415 429
all 430
all 431
all 432
all 433
all 434
all 435
* 112 17
= 437 0
+ 244 17
+ 0 112
= 439 440
+ 212 5
= 128 442
v n8
* 444 244
* 445 244
+ 446 1
v n7
* 51 448
* 449 448
= 447 450
imp 451 89
all 452
imp 453 89
* 444 17
* 455 17
= 243 456
imp 457 89
all 458
imp 459 89
imp 239 460
* 444 5
* 462 5
+ 463 1
= 464 256
imp 465 89
all 466
imp 467 89
imp 192 468
imp 469 89
imp 461 470
imp 471 89
imp 472 89
imp 240 473
imp 474 89
imp 454 475
imp 443 476
imp 441 477
imp 375 478
imp 438 479
all 480
all 481
all 482
all 483
all 484
all 485
all 486
all 487
* 127 5
+ 489 437
+ 490 1
+ 146 148
= 491 492
imp 493 89
all 494
imp 495 89
imp 108 496
imp 132 497
all 498
all 499
all 500
all 501
+ 256 1
= 503 214
imp 504 89
all 505
imp 506 89
* 51 17
* 508 17
+ 509 1
= 510 316
imp 511 89
all 512
imp 513 89
* 212 490
* 515 490
+ 516 1
* 213 5
+ 146 518
* 51 519
* 520 519
= 517 521
imp 522 89
all 523
imp 524 89
imp 514 525
imp 507 526
all 527
all 528
all 529
all 530
all 531
= 0 0
imp 377 533
* 148 5
= 510 535
imp 536 89
all 537
imp 538 89
imp 377 539
imp 533 89
* 112 0
* 542 0
+ 543 1
* 51 0
* 545 0
= 544 546
imp 547 89
all 548
imp 549 89
imp 541 550
imp 551 89
imp 540 552
imp 553 89
imp 554 89
imp 534 555
imp 556 89
imp 557 539
all 558
all 559
all 560
= 448 0
imp 562 89
imp 563 533
* 51 444
* 565 444
+ 566 1
v n9
* 568 448
* 569 448
= 567 570
imp 571 89
all 572
imp 573 89
imp 563 574
* 568 0
* 576 0
+ 577 1
= 578 546
imp 579 89
all 580
imp 581 89
imp 541 582
imp 583 89
imp 575 584
imp 585 89
imp 586 89
imp 564 587
imp 588 89
= 212 0
imp 590 89
imp 591 533
* 51 244
* 593 244
+ 594 1
* 568 212
* 596 212
= 595 597
imp 598 89
all 599
imp 600 89
imp 591 601
imp 602 584
imp 603 89
imp 604 89
imp 592 605
imp 606 89
* 0 0
* 448 212
+ 608 609
+ 445 608
* 611 127
* 0 244
* 444 0
+ 613 614
* 615 0
+ 612 616
+ 610 617
+ 618 17
* 448 0
* 0 212
+ 620 621
* 615 127
* 611 0
+ 623 624
+ 622 625
+ 626 112
= 619 627
* 0 127
+ 629 620
* 244 0
+ 631 621
+ 630 632
+ 633 1
* 448 127
+ 635 608
* 244 212
+ 608 637
+ 636 638
+ 639 5
= 634 640
* 568 17
* 642 17
= 243 643
imp 644 89
all 645
imp 646 89
imp 239 647
* 568 5
* 649 5
+ 650 1
= 651 256
imp 652 89
all 653
imp 654 89
imp 192 655
imp 656 89
imp 648 657
imp 658 89
imp 659 89
imp 240 660
imp 661 89
imp 641 662
imp 628 663
imp 375 664
imp 438 665
imp 607 666
imp 589 667
all 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
+ 212 112
= 439 678
= 128 401
* 444 212
* 681 212
= 595 682
imp 683 89
all 684
imp 685 89
imp 686 475
imp 680 687
imp 679 688
imp 375 689
imp 438 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
= 317 509
imp 700 89
all 701
imp 702 89
+ 521 1
= 704 516
imp 705 89
all 706
imp 707 89
imp 703 708
imp 507 709
all 710
all 711
all 712
all 713
all 714
imp 541 191
+ 546 1
= 717 543
imp 718 89
all 719
imp 720 89
imp 541 721
+ 535 1
= 723 509
imp 724 89
all 725
imp 726 89
imp 192 727
imp 728 89
imp 722 729
imp 730 89
imp 731 89
imp 716 732
imp 733 89
imp 734 727
all 735
all 736
all 737
= 127 0
imp 541 739
= 717 577
imp 741 89
all 742
imp 743 89
imp 541 744
imp 739 89
+ 597 1
= 747 594
imp 748 89
all 749
imp 750 89
imp 746 751
imp 752 89
imp 745 753
imp 754 89
imp 755 89
imp 740 756
imp 757 89
+ 621 620
+ 624 623
+ 759 760
+ 761 17
+ 609 608
+ 616 612
+ 763 764
+ 765 112
= 762 766
+ 608 635
+ 637 608
+ 768 769
+ 770 1
+ 620 629
+ 621 631
+ 772 773
+ 774 5
= 771 775
imp 776 662
imp 767 777
imp 375 778
imp 438 779
imp 758 780
imp 589 781
all 782
all 783
all 784
all 785
all 786
all 787
all 788
all 789
all 790
= 7 17
imp 792 89
all 793
imp 794 89
imp 200 795
all 796
all 797
imp 186 89
imp 799 204
all 800
all 801
* 5 5
s 803
+ 804 1
* 6 6
= 805 806
imp 807 89
all 808
imp 809 89
all 810
* 17 17
+ 812 1
= 813 803
imp 814 89
all 815
imp 816 89
imp 817 108
all 818
all 819
* 244 146
+ 821 1
* 212 148
= 822 823
imp 824 89
all 825
imp 826 89
imp 427 827
imp 422 828
all 829
all 830
all 831
all 832
all 833
all 834
* 244 133
* 836 133
+ 837 1
* 212 135
* 839 135
= 838 840
imp 841 89
all 842
imp 843 89
imp 427 844
imp 422 845
all 846
all 847
all 848
all 849
all 850
all 851
+ 0 0
+ 853 17
+ 448 212
+ 855 112
= 854 856
+ 244 127
+ 858 1
+ 853 5
= 859 860
imp 861 662
imp 857 862
imp 375 863
imp 438 864
imp 607 865
imp 589 866
all 867
all 868
all 869
all 870
all 871
all 872
all 873
all 874
all 875
* 609 212
+ 877 1
= 878 594
imp 879 89
all 880
imp 881 89
* 448 112
* 883 112
= 503 884
imp 885 89
all 886
imp 887 89
= 112 442
= 127 25
imp 377 89
imp 890 891
imp 889 892
imp 888 893
imp 882 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
+ 570 1
= 903 566
imp 904 89
all 905
imp 906 89
+ 448 17
= 908 678
+ 244 5
= 128 910
imp 911 240
imp 909 912
imp 375 913
imp 438 914
imp 601 915
imp 907 916
all 917
all 918
all 919
all 920
all 921
all 922
all 923
all 924
all 925
s 127
+ 927 1
= 928 112
imp 929 89
all 930
imp 931 89
s 133
+ 933 1
= 934 135
imp 935 89
all 936
imp 937 89
imp 108 938
imp 932 939
all 940
all 941
all 942
all 943
= 215 417
imp 945 89
all 946
imp 947 89
imp 844 427
imp 948 949
all 950
all 951
all 952
all 953
all 954
all 955
imp 911 662
imp 909 957
imp 375 958
imp 438 959
imp 601 960
imp 907 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
all 969
all 970
+ 0 212
+ 972 17
+ 448 0
+ 974 112
= 973 975
+ 244 0
+ 977 1
+ 0 127
+ 979 5
= 978 980
imp 981 662
imp 976 982
imp 375 983
imp 438 984
imp 758 985
imp 589 986
all 987
all 988
all 989
all 990
all 991
all 992
all 993
all 994
all 995
imp 541 533
= 717 597
imp 998 89
all 999
imp 1000 89
imp 541 1001
= 578 594
imp 1003 89
all 1004
imp 1005 89
imp 541 1006
imp 1007 89
imp 1002 1008
imp 1009 89
imp 1010 89
imp 997 1011
imp 1012 89
imp 976 862
imp 375 1014
imp 438 1015
imp 1013 1016
imp 589 1017
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
= 244 0
imp 541 1028
imp 1028 89
imp 1030 907
imp 1031 89
imp 745 1032
imp 1033 89
imp 1034 89
imp 1029 1035
imp 1036 89
+ 974 17
+ 972 112
= 1038 1039
+ 979 1
+ 977 5
= 1041 1042
imp 1043 662
imp 1040 1044
imp 375 1045
imp 438 1046
imp 607 1047
imp 1037 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
+ 855 17
+ 853 112
= 1059 1060
+ 853 1
+ 858 5
= 1062 1063
imp 1064 662
imp 1061 1065
imp 375 1066
imp 438 1067
imp 758 1068
imp 1037 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
all 1078
imp 1061 1044
imp 375 1080
imp 438 1081
imp 1013 1082
imp 1037 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
= 717 570
imp 1094 89
all 1095
imp 1096 89
imp 541 1097
= 578 566
imp 1099 89
all 1100
imp 1101 89
imp 541 1102
imp 1103 89
imp 1098 1104
imp 1105 89
imp 1106 89
imp 997 1107
imp 1108 89
imp 1040 862
imp 375 1110
imp 438 1111
imp 607 1112
imp 1109 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
imp 1061 982
imp 375 1124
imp 438 1125
imp 758 1126
imp 1109 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
all 1134
all 1135
all 1136
+ 212 17
= 1138 440
* 448 17
* 1140 17
= 243 1141
imp 1142 89
all 1143
imp 1144 89
imp 239 1145
* 448 5
* 1147 5
+ 1148 1
= 1149 256
imp 1150 89
all 1151
imp 1152 89
imp 192 1153
imp 1154 89
imp 1146 1155
imp 1156 89
imp 1157 89
imp 240 1158
imp 1159 89
imp 680 1160
imp 1139 1161
imp 375 1162
imp 438 1163
all 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
imp 1061 862
imp 375 1172
imp 438 1173
imp 1013 1174
imp 1109 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
all 1184
v n11
v n10
* 1186 1187
= 1188 0
* 568 444
= 1190 0
* 448 244
= 1192 0
= 289 0
= 1187 0
imp 1195 89
= 444 0
imp 1196 1197
* 51 1186
* 1199 1186
+ 1200 1
v n13
* 1202 1187
* 1203 1187
= 1201 1204
imp 1205 89
all 1206
imp 1207 89
imp 1196 1208
imp 1197 89
* 1202 568
* 1211 568
+ 1212 1
v n12
* 51 1214
* 1215 1214
= 1213 1216
imp 1217 89
all 1218
imp 1219 89
imp 1210 1220
imp 1221 89
imp 1209 1222
imp 1223 89
imp 1224 89
imp 1198 1225
imp 1226 89
imp 1030 739
+ 450 1
* 1202 244
* 1230 244
= 1229 1231
imp 1232 89
all 1233
imp 1234 89
imp 1030 1235
* 1202 212
* 1237 212
+ 1238 1
= 1239 566
imp 1240 89
all 1241
imp 1242 89
imp 746 1243
imp 1244 89
imp 1236 1245
imp 1246 89
imp 1247 89
imp 1228 1248
imp 1249 89
+ 1186 448
+ 1251 17
+ 1187 244
+ 1253 112
= 1252 1254
+ 568 212
+ 1256 1
+ 444 127
+ 1258 5
= 1257 1259
* 1202 17
* 1261 17
= 243 1262
imp 1263 89
all 1264
imp 1265 89
imp 239 1266
* 1202 5
* 1268 5
+ 1269 1
= 1270 256
imp 1271 89
all 1272
imp 1273 89
imp 192 1274
imp 1275 89
imp 1267 1276
imp 1277 89
imp 1278 89
imp 240 1279
imp 1280 89
imp 1260 1281
imp 1255 1282
imp 375 1283
imp 438 1284
imp 1250 1285
imp 1227 1286
imp 1194 1287
imp 1193 1288
imp 1191 1289
imp 1189 1290
all 1291
all 1292
all 1293
all 1294
all 1295
all 1296
all 1297
all 1298
all 1299
all 1300
all 1301
all 1302
all 1303
* 69 70
= 1305 0
imp 375 1306
all 1307
all 1308
all 1309
* 1186 244
* 1311 244
= 1229 1312
imp 1313 89
all 1314
imp 1315 89
imp 1030 1316
* 1186 212
* 1318 212
+ 1319 1
= 1320 566
imp 1321 89
all 1322
imp 1323 89
imp 746 1324
imp 1325 89
imp 1317 1326
imp 1327 89
imp 1328 89
imp 1228 1329
imp 1330 89
+ 569 613
* 1187 444
+ 1333 608
* 1334 212
* 0 444
* 1187 0
+ 1336 1337
* 1338 127
+ 1335 1339
+ 1332 1340
+ 1341 17
* 0 448
* 568 244
+ 1343 1344
* 1338 212
* 1334 127
+ 1346 1347
+ 1345 1348
+ 1349 112
= 1342 1350
+ 596 629
* 444 448
+ 1353 613
+ 1352 1354
+ 1355 1
* 568 127
+ 621 1357
+ 1343 445
+ 1358 1359
+ 1360 5
= 1356 1361
* 1186 17
* 1363 17
= 243 1364
imp 1365 89
all 1366
imp 1367 89
imp 239 1368
* 1186 5
* 1370 5
+ 1371 1
= 1372 256
imp 1373 89
all 1374
imp 1375 89
imp 192 1376
imp 1377 89
imp 1369 1378
imp 1379 89
imp 1380 89
imp 240 1381
imp 1382 89
imp 1362 1383
imp 1351 1384
imp 375 1385
imp 438 1386
imp 1331 1387
imp 1194 1388
imp 1193 1389
all 1390
all 1391
all 1392
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
all 1399
all 1400
= 215 256
imp 1402 89
all 1403
imp 1404 89
imp 514 708
imp 1405 1406
all 1407
all 1408
all 1409
all 1410
all 1411
+ 614 613
* 1413 127
+ 608 445
* 1415 0
+ 1414 1416
+ 622 1417
+ 1418 17
* 1415 127
* 1413 0
+ 1420 1421
+ 610 1422
+ 1423 112
= 1419 1424
+ 639 1
+ 633 5
= 1426 1427
imp 1428 662
imp 1425 1429
imp 375 1430
imp 438 1431
imp 607 1432
imp 1037 1433
all 1434
all 1435
all 1436
all 1437
all 1438
all 1439
all 1440
all 1441
all 1442
imp 703 525
imp 1405 1444
all 1445
all 1446
all 1447
all 1448
all 1449
+ 1421 1420
+ 763 1451
+ 1452 17
+ 1416 1414
+ 759 1454
+ 1455 112
= 1453 1456
+ 774 1
+ 770 5
= 1458 1459
imp 1460 662
imp 1457 1461
imp 375 1462
imp 438 1463
imp 758 1464
imp 1037 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
all 1472
all 1473
all 1474
* 1186 448
* 1187 244
+ 1476 1477
* 1214 568
+ 1479 1336
* 1480 212
* 0 568
* 1214 444
+ 1482 1483
* 1484 127
+ 1481 1485
+ 1478 1486
+ 1487 17
* 1187 448
+ 1489 1311
* 1484 212
* 1480 127
+ 1491 1492
+ 1490 1493
+ 1494 112
= 1488 1495
* 1187 127
+ 1318 1497
+ 569 445
+ 1498 1499
+ 1500 1
* 1187 212
* 1186 127
+ 1502 1503
+ 1353 1344
+ 1504 1505
+ 1506 5
= 1501 1507
imp 1508 1281
imp 1496 1509
imp 375 1510
imp 438 1511
imp 1250 1512
imp 1227 1513
imp 1194 1514
imp 1193 1515
imp 1191 1516
imp 1189 1517
all 1518
all 1519
all 1520
all 1521
all 1522
all 1523
all 1524
all 1525
all 1526
all 1527
all 1528
all 1529
all 1530
imp 1531 89
imp 357 1532
imp 1533 89
hyp
mp 309 1535 1535
mp 357 1535 1535
mp 1531 1537 1535
intro 1538
mp 1534 1536 1539
intro 1540
intro 1541
= 1186 0
* 0 1187
= 1544 0
= 576 0
= 613 0
* 212 0
= 1548 0
imp 1196 533
* 1202 0
* 1551 0
+ 1552 1
= 1553 546
imp 1554 89
all 1555
imp 1556 89
imp 541 1557
imp 1558 89
imp 1209 1559
imp 1560 89
imp 1561 89
imp 1550 1562
imp 1563 89
imp 1030 533
imp 1236 1559
imp 1566 89
imp 1567 89
imp 1565 1568
imp 1569 89
+ 608 1477
+ 1479 608
* 1572 212
* 1214 0
+ 1482 1574
* 1575 0
+ 1573 1576
+ 1571 1577
+ 1578 17
+ 1337 613
* 1575 212
* 1572 0
+ 1581 1582
+ 1580 1583
+ 1584 112
= 1579 1585
+ 621 1337
+ 576 613
+ 1587 1588
+ 1589 1
+ 1502 608
+ 608 1344
+ 1591 1592
+ 1593 5
= 1590 1594
imp 1543 89
imp 1596 533
+ 1216 1
v n14
* 1599 1186
* 1600 1186
= 1598 1601
imp 1602 89
all 1603
imp 1604 89
imp 1596 1605
* 1599 0
* 1607 0
+ 1608 1
= 1609 546
imp 1610 89
all 1611
imp 1612 89
imp 541 1613
imp 1614 89
imp 1606 1615
imp 1616 89
imp 1617 89
imp 1597 1618
imp 1619 89
* 1599 448
* 1621 448
= 567 1622
imp 1623 89
all 1624
imp 1625 89
imp 563 1626
imp 1627 1615
imp 1628 89
imp 1629 89
imp 564 1630
imp 1631 89
* 127 112
= 1633 0
= 70 0
+ 608 1476
+ 1203 608
* 1637 244
+ 1544 1551
* 1639 0
+ 1638 1640
+ 1636 1641
+ 1642 112
* 1186 0
+ 1644 1343
* 1639 244
* 1637 0
+ 1646 1647
+ 1645 1648
+ 1649 127
= 1643 1650
+ 613 1644
+ 1337 1343
+ 1652 1653
+ 1654 1
+ 1311 608
+ 608 1489
+ 1656 1657
+ 1658 17
= 1655 1659
= 112 0
imp 1661 89
imp 1662 191
* 1599 112
* 1664 112
= 503 1665
imp 1666 89
all 1667
imp 1668 89
imp 1662 1669
* 1599 5
* 1671 5
+ 1672 1
* 51 212
* 1674 212
= 1673 1675
imp 1676 89
all 1677
imp 1678 89
imp 192 1679
imp 1680 89
imp 1670 1681
imp 1682 89
imp 1683 89
imp 1663 1684
imp 1685 89
imp 1660 1686
imp 1651 1687
imp 1635 1688
imp 1634 1689
imp 1632 1690
imp 1620 1691
= 1214 0
imp 1693 89
imp 1694 533
* 51 1202
* 1696 1202
+ 1697 1
v n15
* 1699 1214
* 1700 1214
= 1698 1701
imp 1702 89
all 1703
imp 1704 89
imp 1694 1705
* 1699 0
* 1707 0
+ 1708 1
= 1709 546
imp 1710 89
all 1711
imp 1712 89
imp 541 1713
imp 1714 89
imp 1706 1715
imp 1716 89
imp 1717 89
imp 1695 1718
imp 1719 89
imp 1210 533
* 51 568
* 1722 568
+ 1723 1
* 1699 444
* 1725 444
= 1724 1726
imp 1727 89
all 1728
imp 1729 89
imp 1210 1730
imp 1731 1715
imp 1732 89
imp 1733 89
imp 1721 1734
imp 1735 89
+ 608 1483
+ 1600 608
* 1738 448
* 0 1186
+ 1740 1607
* 1741 0
+ 1739 1742
+ 1737 1743
+ 1744 127
+ 1574 1336
* 1741 448
* 1738 0
+ 1747 1748
+ 1746 1749
+ 1750 212
= 1745 1751
+ 1343 1574
+ 1644 1336
+ 1753 1754
+ 1755 1
* 1214 448
+ 1757 608
* 1186 444
+ 608 1759
+ 1758 1760
+ 1761 5
= 1756 1762
imp 746 191
+ 1675 1
* 1699 17
* 1766 17
= 1765 1767
imp 1768 89
all 1769
imp 1770 89
imp 746 1771
* 1699 5
* 1773 5
+ 1774 1
= 1775 594
imp 1776 89
all 1777
imp 1778 89
imp 192 1779
imp 1780 89
imp 1772 1781
imp 1782 89
imp 1783 89
imp 1764 1784
imp 1785 89
imp 1763 1786
imp 1752 1787
imp 375 1788
imp 1194 1789
imp 1736 1790
imp 1720 1791
all 1792
= 1202 0
imp 1794 89
imp 1795 533
* 51 1599
* 1797 1599
+ 1798 1
v n16
* 1800 1202
* 1801 1202
= 1799 1802
imp 1803 89
all 1804
imp 1805 89
imp 1795 1806
* 1800 0
* 1808 0
+ 1809 1
= 1810 546
imp 1811 89
all 1812
imp 1813 89
imp 541 1814
imp 1815 89
imp 1807 1816
imp 1817 89
imp 1818 89
imp 1796 1819
imp 1820 89
= 568 0
imp 1822 89
imp 1823 533
* 51 1187
* 1825 1187
+ 1826 1
* 1800 568
* 1828 568
= 1827 1829
imp 1830 89
all 1831
imp 1832 89
imp 1823 1833
imp 1834 1816
imp 1835 89
imp 1836 89
imp 1824 1837
imp 1838 89
= 245 0
+ 608 1211
+ 1700 608
* 1842 444
* 0 1214
+ 1844 1707
* 1845 0
+ 1843 1846
+ 1841 1847
+ 1848 17
+ 1551 1482
* 1845 444
* 1842 0
+ 1851 1852
+ 1850 1853
+ 1854 244
= 1849 1855
+ 1336 1551
+ 1574 1482
+ 1857 1858
+ 1859 1
* 1202 444
+ 1861 608
+ 608 1479
+ 1862 1863
+ 1864 5
= 1860 1865
* 1800 17
* 1867 17
= 243 1868
imp 1869 89
all 1870
imp 1871 89
imp 239 1872
* 1800 5
* 1874 5
+ 1875 1
= 1876 450
imp 1877 89
all 1878
imp 1879 89
imp 192 1880
imp 1881 89
imp 1873 1882
imp 1883 89
imp 1884 89
imp 240 1885
imp 1886 89
imp 1866 1887
imp 1856 1888
imp 375 1889
imp 1840 1890
imp 1839 1891
imp 1821 1892
all 1893
all 1894
= 1599 0
imp 1896 89
imp 1897 533
* 51 1699
* 1899 1699
+ 1900 1
v n17
* 1902 1599
* 1903 1599
= 1901 1904
imp 1905 89
all 1906
imp 1907 89
imp 1897 1908
* 1902 0
* 1910 0
+ 1911 1
= 1912 546
imp 1913 89
all 1914
imp 1915 89
imp 541 1916
imp 1917 89
imp 1909 1918
imp 1919 89
imp 1920 89
imp 1898 1921
imp 1922 89
* 1902 1187
* 1924 1187
= 1201 1925
imp 1926 89
all 1927
imp 1928 89
imp 1196 1929
imp 1930 1918
imp 1931 89
imp 1932 89
imp 1550 1933
imp 1934 89
* 1599 1187
+ 608 1936
+ 1801 608
* 1938 568
* 0 1202
+ 1940 1808
* 1941 0
+ 1939 1942
+ 1937 1943
+ 1944 17
+ 1607 1544
* 1941 568
* 1938 0
+ 1947 1948
+ 1946 1949
+ 1950 112
= 1945 1951
+ 1482 1607
+ 1551 1544
+ 1953 1954
+ 1955 1
* 1599 568
+ 1957 608
+ 608 1203
+ 1958 1959
+ 1960 5
= 1956 1961
* 1902 17
* 1963 17
= 243 1964
imp 1965 89
all 1966
imp 1967 89
imp 239 1968
* 1902 5
* 1970 5
+ 1971 1
= 1972 256
imp 1973 89
all 1974
imp 1975 89
imp 192 1976
imp 1977 89
imp 1969 1978
imp 1979 89
imp 1980 89
imp 240 1981
imp 1982 89
imp 1962 1983
imp 1952 1984
imp 375 1985
imp 438 1986
imp 1935 1987
imp 1923 1988
all 1989
all 1990
all 1991
= 1699 0
imp 1993 89
imp 1994 533
* 51 1800
* 1996 1800
+ 1997 1
v n18
* 1999 1699
* 2000 1699
= 1998 2001
imp 2002 89
all 2003
imp 2004 89
imp 1994 2005
* 1999 0
* 2007 0
+ 2008 1
= 2009 546
imp 2010 89
all 2011
imp 2012 89
imp 541 2013
imp 2014 89
imp 2006 2015
imp 2016 89
imp 2017 89
imp 1995 2018
imp 2019 89
* 1999 212
* 2021 212
= 1598 2022
imp 2023 89
all 2024
imp 2025 89
imp 1596 2026
imp 2027 2015
imp 2028 89
imp 2029 89
imp 1597 2030
imp 2031 89
* 1699 1186
+ 608 2033
+ 1903 608
* 2035 127
* 0 1599
+ 2037 1910
* 2038 0
+ 2036 2039
+ 2034 2040
+ 2041 17
+ 1707 1740
* 2038 127
* 2035 0
+ 2044 2045
+ 2043 2046
+ 2047 112
= 2042 2048
+ 629 1707
+ 1607 1740
+ 2050 2051
+ 2052 1
* 1699 127
+ 2054 608
+ 608 1600
+ 2055 2056
+ 2057 5
= 2053 2058
* 1999 17
* 2060 17
= 243 2061
imp 2062 89
all 2063
imp 2064 89
imp 239 2065
* 1999 5
* 2067 5
+ 2068 1
= 2069 256
imp 2070 89
all 2071
imp 2072 89
imp 192 2073
imp 2074 89
imp 2066 2075
imp 2076 89
imp 2077 89
imp 240 2078
imp 2079 89
imp 2059 2080
imp 2049 2081
imp 375 2082
imp 438 2083
imp 2032 2084
imp 2020 2085
all 2086
all 2087
all 2088
all 2089
= 1800 0
imp 2091 89
imp 2092 533
* 51 1902
* 2094 1902
+ 2095 1
v n19
* 2097 1800
* 2098 1800
= 2096 2099
imp 2100 89
all 2101
imp 2102 89
imp 2092 2103
* 2097 0
* 2105 0
+ 2106 1
= 2107 546
imp 2108 89
all 2109
imp 2110 89
imp 541 2111
imp 2112 89
imp 2104 2113
imp 2114 89
imp 2115 89
imp 2093 2116
imp 2117 89
* 2097 212
* 2119 212
= 595 2120
imp 2121 89
all 2122
imp 2123 89
imp 591 2124
imp 2125 2113
imp 2126 89
imp 2127 89
imp 592 2128
imp 2129 89
* 1800 212
+ 608 2131
+ 2000 608
* 2133 127
* 0 1699
+ 2135 2007
* 2136 0
+ 2134 2137
+ 2132 2138
+ 2139 17
+ 1808 621
* 2136 127
* 2133 0
+ 2142 2143
+ 2141 2144
+ 2145 112
= 2140 2146
+ 629 1808
+ 1707 621
+ 2148 2149
+ 2150 1
* 1800 127
+ 2152 608
* 1699 212
+ 608 2154
+ 2153 2155
+ 2156 5
= 2151 2157
* 2097 17
* 2159 17
= 243 2160
imp 2161 89
all 2162
imp 2163 89
imp 239 2164
* 2097 5
* 2166 5
+ 2167 1
= 2168 256
imp 2169 89
all 2170
imp 2171 89
imp 192 2172
imp 2173 89
imp 2165 2174
imp 2175 89
imp 2176 89
imp 240 2177
imp 2178 89
imp 2158 2179
imp 2147 2180
imp 375 2181
imp 438 2182
imp 2130 2183
imp 2118 2184
all 2185
all 2186
all 2187
all 2188
all 2189
= 1902 0
imp 2191 89
imp 2192 533
* 51 1999
* 2194 1999
+ 2195 1
v n20
* 2197 448
* 2198 448
= 2196 2199
imp 2200 89
all 2201
imp 2202 89
imp 2192 2203
* 2197 0
* 2205 0
+ 2206 1
= 2207 546
imp 2208 89
all 2209
imp 2210 89
imp 541 2211
imp 2212 89
imp 2204 2213
imp 2214 89
imp 2215 89
imp 2193 2216
imp 2217 89
* 2197 212
* 2219 212
= 595 2220
imp 2221 89
all 2222
imp 2223 89
imp 591 2224
imp 2225 2213
imp 2226 89
imp 2227 89
imp 592 2228
imp 2229 89
* 1902 212
+ 608 2231
* 2097 244
+ 2233 608
* 2234 127
+ 613 2105
* 2236 0
+ 2235 2237
+ 2232 2238
+ 2239 17
+ 1910 621
* 2236 127
* 2234 0
+ 2242 2243
+ 2241 2244
+ 2245 112
= 2240 2246
+ 629 1910
+ 2248 632
+ 2249 1
* 1902 127
+ 2251 608
+ 2252 638
+ 2253 5
= 2250 2254
* 2197 17
* 2256 17
= 243 2257
imp 2258 89
all 2259
imp 2260 89
imp 239 2261
* 2197 5
* 2263 5
+ 2264 1
= 2265 256
imp 2266 89
all 2267
imp 2268 89
imp 192 2269
imp 2270 89
imp 2262 2271
imp 2272 89
imp 2273 89
imp 240 2274
imp 2275 89
imp 2255 2276
imp 2247 2277
imp 375 2278
imp 438 2279
imp 2230 2280
imp 2218 2281
all 2282
all 2283
all 2284
all 2285
all 2286
all 2287
v n21
* 2289 448
* 2290 448
= 567 2291
imp 2292 89
all 2293
imp 2294 89
imp 563 2295
* 2289 0
* 2297 0
+ 2298 1
= 2299 546
imp 2300 89
all 2301
imp 2302 89
imp 541 2303
imp 2304 89
imp 2296 2305
imp 2306 89
imp 2307 89
imp 564 2308
imp 2309 89
* 2289 212
* 2311 212
= 595 2312
imp 2313 89
all 2314
imp 2315 89
imp 591 2316
imp 2317 2305
imp 2318 89
imp 2319 89
imp 592 2320
imp 2321 89
* 2197 244
+ 2323 608
* 2324 127
+ 613 2205
* 2326 0
+ 2325 2327
+ 610 2328
+ 2329 17
* 2326 127
* 2324 0
+ 2331 2332
+ 622 2333
+ 2334 112
= 2330 2335
* 2289 17
* 2337 17
= 243 2338
imp 2339 89
all 2340
imp 2341 89
imp 239 2342
* 2289 5
* 2344 5
+ 2345 1
= 2346 256
imp 2347 89
all 2348
imp 2349 89
imp 192 2350
imp 2351 89
imp 2343 2352
imp 2353 89
imp 2354 89
imp 240 2355
imp 2356 89
imp 641 2357
imp 2336 2358
imp 375 2359
imp 438 2360
imp 2322 2361
imp 2310 2362
all 2363
all 2364
all 2365
all 2366
all 2367
all 2368
all 2369
spec 676 1214 1535
spec 2370 1187 2371
spec 2288 568 2372
spec 2190 244 2373
spec 2090 212 2374
spec 1992 112 2375
spec 1895 17 2376
spec 1793 5 2377
spec 1692 1 2378
mp 1564 2379 1535
mp 1570 2380 1535
mp 438 2381 1535
mp 375 2382 1535
mp 1586 2383 1535
mp 1595 2384 1535
intro 2385
* 1186 1
+ 613 2387
+ 2388 1653
+ 2389 5
+ 1311 48
+ 2391 1657
+ 2392 17
= 2390 2393
+ 613 1318
* 1187 1
+ 2396 1343
+ 2395 2397
+ 2398 5
+ 1311 621
+ 48 1489
+ 2400 2401
+ 2402 17
= 2399 2403
* 1 448
+ 1333 2405
+ 2395 2406
+ 2407 5
* 1 444
+ 2409 1489
+ 2400 2410
+ 2411 17
= 2408 2412
* 1 244
+ 2414 1318
+ 1333 569
+ 2415 2416
+ 2417 5
* 1 212
+ 1311 2419
+ 1190 1489
+ 2420 2421
+ 2422 17
= 2418 2423
subst 2424 1186 0 1535 1535
subst 2413 444 0 1535 2425
subst 2404 448 0 1535 2426
subst 2394 127 0 1535 2427
mp 1595 2386 2428
intro 2429
* 1639 1
+ 1638 2431
+ 1636 2432
+ 2433 112
* 1637 1
+ 1646 2435
+ 1645 2436
+ 2437 127
= 2434 2438
+ 48 1476
* 1639 212
+ 1638 2441
+ 2440 2442
+ 2443 112
+ 2387 1343
* 1637 212
+ 1646 2446
+ 2445 2447
+ 2448 127
= 2444 2449
+ 1336 1476
+ 1203 48
* 2452 244
* 1202 1
+ 1544 2454
* 2455 212
+ 2453 2456
+ 2451 2457
+ 2458 112
+ 1759 1343
* 2455 244
* 2452 212
+ 2461 2462
+ 2460 2463
+ 2464 127
= 2459 2465
+ 2409 1476
+ 1203 1482
* 2468 244
+ 1544 1211
* 2470 212
+ 2469 2471
+ 2467 2472
+ 2473 112
+ 1759 2405
* 2470 244
* 2468 212
+ 2476 2477
+ 2475 2478
+ 2479 127
= 2474 2480
subst 2481 1186 0 1535 1535
subst 2466 444 0 1535 2482
subst 2450 448 0 1535 2483
subst 2439 127 0 1535 2484
mp 1586 2430 2485
intro 2486
imp 563 191
= 1673 546
imp 2489 89
all 2490
imp 2491 89
imp 192 2492
imp 2493 89
imp 1627 2494
imp 2495 89
imp 2496 89
imp 2488 2497
imp 2498 89
imp 563 590
* 1599 244
* 2501 244
+ 2502 1
* 51 5
* 2504 5
= 2503 2505
imp 2506 89
all 2507
imp 2508 89
imp 591 2509
imp 2510 89
imp 1627 2511
imp 2512 89
imp 2513 89
imp 2500 2514
imp 2515 89
= 2503 1723
imp 2517 89
all 2518
imp 2519 89
imp 591 2520
imp 2521 89
imp 1627 2522
imp 2523 89
imp 2524 89
imp 2500 2525
imp 2526 89
subst 2527 1186 0 1535 1535
subst 2527 444 0 1535 2528
subst 2516 448 0 1535 2529
subst 2499 127 0 1535 2530
mp 1570 2487 2531
intro 2532
imp 1596 191
imp 1606 2494
imp 2535 89
imp 2536 89
imp 2534 2537
imp 2538 89
imp 1596 1822
* 1936 1187
+ 2541 1
= 2542 2505
imp 2543 89
all 2544
imp 2545 89
imp 1823 2546
imp 2547 89
imp 1606 2548
imp 2549 89
imp 2550 89
imp 2540 2551
imp 2552 89
subst 2553 1186 0 1535 1535
subst 2539 444 0 1535 2554
subst 1620 448 0 1535 2555
subst 1620 127 0 1535 2556
mp 1564 2533 2557
intro 2558
* 244 1
= 2560 0
= 637 0
subst 2562 1186 0 1535 1535
subst 2562 444 0 1535 2563
subst 2562 448 0 1535 2564
subst 2561 127 0 1535 2565
mp 1549 2559 2566
intro 2567
= 1343 0
= 2405 0
= 1353 0
subst 2571 1186 0 1535 1535
subst 2571 444 0 1535 2572
subst 2570 448 0 1535 2573
subst 2569 127 0 1535 2574
mp 1547 2568 2575
intro 2576
= 1337 0
= 2396 0
* 1187 568
= 2580 0
subst 2581 1186 0 1535 1535
subst 2579 444 0 1535 2582
subst 2578 448 0 1535 2583
subst 2578 127 0 1535 2584
mp 1546 2577 2585
intro 2586
= 1740 0
* 1 1186
= 2589 0
subst 2590 1186 0 1535 1535
subst 2588 444 0 1535 2591
subst 2588 448 0 1535 2592
subst 2588 127 0 1535 2593
mp 1545 2587 2594
intro 2595
* 444 1
= 2597 0
imp 192 1197
imp 2598 2599
spec 384 448 1535
spec 2600 244 2601
mp 1193 2602 1535
mp 1030 2603 1535
mp 562 2596 2604
intro 2605
mp 1228 1535 1535
intro 2607
intro 2608
mp 1249 1535 2609
intro 2610
dne 2611
mp 1030 2612 1535
mp 739 2606 2613
mp 1281 1535 2614
intro 2615
= 620 0
= 629 0
= 717 1552
imp 2619 89
all 2620
imp 2621 89
imp 541 2622
imp 2623 1245
imp 2624 89
imp 2625 89
imp 740 2626
imp 2627 89
+ 1343 1337
* 1575 127
+ 1582 2630
+ 2629 2631
+ 2632 17
+ 1489 608
* 1572 127
+ 1576 2635
+ 2634 2636
+ 2637 112
= 2633 2638
+ 608 1497
+ 569 608
+ 2640 2641
+ 2642 1
+ 1337 629
+ 1343 576
+ 2644 2645
+ 2646 5
= 2643 2647
imp 541 590
= 717 1608
imp 2650 89
all 2651
imp 2652 89
imp 541 2653
imp 2654 2522
imp 2655 89
imp 2656 89
imp 2649 2657
imp 2658 89
+ 1336 1644
+ 1647 2441
+ 2660 2661
+ 2662 112
+ 1759 608
+ 1640 2446
+ 2664 2665
+ 2666 127
= 2663 2667
+ 608 1318
+ 2669 1334
+ 2670 1
+ 1644 621
+ 2672 1338
+ 2673 17
= 2671 2674
imp 2675 1686
imp 2668 2676
imp 1635 2677
imp 1634 2678
imp 2659 2679
imp 1620 2680
= 717 1708
imp 2682 89
all 2683
imp 2684 89
imp 541 2685
* 1699 448
* 2687 448
+ 2688 1
= 2689 1826
imp 2690 89
all 2691
imp 2692 89
imp 1030 2693
imp 2694 89
imp 2686 2695
imp 2696 89
imp 2697 89
imp 1029 2698
imp 2699 89
* 1741 244
+ 1748 2701
+ 1575 2702
+ 2703 127
* 1738 244
+ 1742 2705
+ 1572 2706
+ 2707 212
= 2704 2708
* 1214 244
+ 608 2710
* 1186 568
+ 2712 608
+ 2711 2713
+ 2714 1
+ 1574 613
+ 1482 1644
+ 2716 2717
+ 2718 5
= 2715 2719
imp 2720 1786
imp 2709 2721
imp 375 2722
imp 1194 2723
imp 2700 2724
imp 1720 2725
all 2726
imp 541 562
= 717 1809
imp 2729 89
all 2730
imp 2731 89
imp 541 2732
* 1800 444
* 2734 444
+ 2735 1
= 2736 1200
imp 2737 89
all 2738
imp 2739 89
imp 563 2740
imp 2741 89
imp 2733 2742
imp 2743 89
imp 2744 89
imp 2728 2745
imp 2746 89
* 1845 448
+ 1852 2748
+ 1639 2749
+ 2750 17
* 1842 448
+ 1846 2752
+ 1637 2753
+ 2754 244
= 2751 2755
* 1202 448
+ 608 2757
* 1214 1187
+ 2759 608
+ 2758 2760
+ 2761 1
+ 1551 1343
+ 1544 1574
+ 2763 2764
+ 2765 5
= 2762 2766
imp 2767 1887
imp 2756 2768
imp 375 2769
imp 1840 2770
imp 2747 2771
imp 1821 2772
all 2773
all 2774
imp 541 1197
= 717 1911
imp 2777 89
all 2778
imp 2779 89
imp 541 2780
* 1902 568
* 2782 568
+ 2783 1
= 2784 1216
imp 2785 89
all 2786
imp 2787 89
imp 1210 2788
imp 2789 89
imp 2781 2790
imp 2791 89
imp 2792 89
imp 2776 2793
imp 2794 89
* 1941 444
+ 1948 2796
+ 1741 2797
+ 2798 17
* 1938 444
+ 1942 2800
+ 1738 2801
+ 2802 112
= 2799 2803
* 1599 444
+ 608 2805
* 1202 1186
+ 2807 608
+ 2806 2808
+ 2809 1
+ 1607 1336
+ 1740 1551
+ 2811 2812
+ 2813 5
= 2810 2814
imp 2815 1983
imp 2804 2816
imp 375 2817
imp 438 2818
imp 2795 2819
imp 1923 2820
all 2821
all 2822
all 2823
= 717 2008
imp 2825 89
all 2826
imp 2827 89
imp 541 2828
+ 2022 1
= 2830 1697
imp 2831 89
all 2832
imp 2833 89
imp 746 2834
imp 2835 89
imp 2829 2836
imp 2837 89
imp 2838 89
imp 740 2839
imp 2840 89
+ 2045 2044
+ 1845 2842
+ 2843 17
+ 2039 2036
+ 1842 2845
+ 2846 112
= 2844 2847
+ 608 2054
* 1599 1214
+ 2850 608
+ 2849 2851
+ 2852 1
+ 1707 629
+ 1844 1607
+ 2854 2855
+ 2856 5
= 2853 2857
imp 2858 2080
imp 2848 2859
imp 375 2860
imp 438 2861
imp 2841 2862
imp 2020 2863
all 2864
all 2865
all 2866
all 2867
= 717 2106
imp 2869 89
all 2870
imp 2871 89
imp 541 2872
+ 2120 1
= 2874 594
imp 2875 89
all 2876
imp 2877 89
imp 746 2878
imp 2879 89
imp 2873 2880
imp 2881 89
imp 2882 89
imp 740 2883
imp 2884 89
+ 621 1808
+ 2143 2142
+ 2886 2887
+ 2888 17
+ 2131 608
+ 2137 2134
+ 2890 2891
+ 2892 112
= 2889 2893
+ 608 2152
+ 2154 608
+ 2895 2896
+ 2897 1
+ 1808 629
+ 621 1707
+ 2899 2900
+ 2901 5
= 2898 2902
imp 2903 2179
imp 2894 2904
imp 375 2905
imp 438 2906
imp 2885 2907
imp 2118 2908
all 2909
all 2910
all 2911
all 2912
all 2913
= 717 2206
imp 2915 89
all 2916
imp 2917 89
imp 541 2918
+ 2220 1
= 2920 594
imp 2921 89
all 2922
imp 2923 89
imp 746 2924
imp 2925 89
imp 2919 2926
imp 2927 89
imp 2928 89
imp 740 2929
imp 2930 89
+ 621 1910
+ 2243 2242
+ 2932 2933
+ 2934 17
+ 2231 608
+ 2237 2235
+ 2936 2937
+ 2938 112
= 2935 2939
+ 608 2251
+ 2941 769
+ 2942 1
+ 1910 629
+ 2944 773
+ 2945 5
= 2943 2946
imp 2947 2276
imp 2940 2948
imp 375 2949
imp 438 2950
imp 2931 2951
imp 2218 2952
all 2953
all 2954
all 2955
all 2956
all 2957
all 2958
= 717 2298
imp 2960 89
all 2961
imp 2962 89
imp 541 2963
+ 2312 1
= 2965 594
imp 2966 89
all 2967
imp 2968 89
imp 746 2969
imp 2970 89
imp 2964 2971
imp 2972 89
imp 2973 89
imp 740 2974
imp 2975 89
+ 2332 2331
+ 759 2977
+ 2978 17
+ 2327 2325
+ 763 2980
+ 2981 112
= 2979 2982
imp 776 2357
imp 2983 2984
imp 375 2985
imp 438 2986
imp 2976 2987
imp 2310 2988
all 2989
all 2990
all 2991
all 2992
all 2993
all 2994
all 2995
spec 790 1214 1535
spec 2996 1187 2997
spec 2959 568 2998
spec 2914 448 2999
spec 2868 127 3000
spec 2824 112 3001
spec 2775 17 3002
spec 2727 5 3003
spec 2681 1 3004
mp 1564 3005 1535
mp 2628 3006 1535
mp 438 3007 1535
mp 375 3008 1535
mp 2639 3009 1535
mp 2648 3010 1535
intro 3011
+ 48 1318
+ 3013 1334
+ 3014 5
+ 2387 621
+ 3016 1338
+ 3017 17
= 3015 3018
+ 1333 48
+ 2395 3020
+ 3021 5
+ 1336 2396
+ 2400 3023
+ 3024 17
= 3022 3025
subst 3026 244 0 1535 2426
subst 3019 212 0 1535 3027
mp 2648 3012 3028
intro 3029
+ 2435 2441
+ 2660 3031
+ 3032 112
+ 2431 2446
+ 2664 3034
+ 3035 127
= 3033 3036
+ 1336 2387
+ 3038 2442
+ 3039 112
+ 1759 48
+ 3041 2447
+ 3042 127
= 3040 3043
subst 3044 244 0 1535 2483
subst 3037 212 0 1535 3045
mp 2639 3030 3046
intro 3047
= 717 1672
imp 3049 89
all 3050
imp 3051 89
imp 541 3052
imp 3053 2522
imp 3054 89
imp 3055 89
imp 2649 3056
imp 3057 89
imp 192 590
+ 2505 1
= 3060 1622
imp 3061 89
all 3062
imp 3063 89
imp 192 3064
imp 3065 2522
imp 3066 89
imp 3067 89
imp 3059 3068
imp 3069 89
subst 3070 244 0 1535 2529
subst 3058 212 0 1535 3071
mp 2628 3048 3072
intro 3073
subst 1620 244 0 1535 2555
subst 1620 212 0 1535 3075
mp 1564 3074 3076
intro 3077
= 2419 0
subst 2562 244 0 1535 2564
subst 3079 212 0 1535 3080
mp 2618 3078 3081
intro 3082
= 614 0
subst 2598 244 0 1535 2573
subst 3084 212 0 1535 3085
mp 2617 3083 3086
intro 3087
subst 2578 244 0 1535 2583
subst 2578 212 0 1535 3089
mp 1546 3088 3090
intro 3091
subst 2588 244 0 1535 2592
subst 2588 212 0 1535 3093
mp 1545 3092 3094
intro 3095
imp 192 1028
imp 2561 3097
spec 384 212 1535
spec 3098 127 3099
mp 1194 3100 1535
mp 746 3101 1535
mp 590 3096 3102
mp 1281 1535 3103
intro 3104
= 717 1231
imp 3106 89
all 3107
imp 3108 89
imp 541 3109
= 1553 566
imp 3111 89
all 3112
imp 3113 89
imp 541 3114
imp 3115 89
imp 3110 3116
imp 3117 89
imp 3118 89
imp 997 3119
imp 3120 89
+ 2629 1577
+ 3122 17
+ 2634 1583
+ 3124 112
= 3123 3125
+ 1587 2641
+ 3127 1
+ 1591 2645
+ 3129 5
= 3128 3130
* 448 568
+ 3132 608
+ 1548 1544
+ 3133 3134
+ 3135 1
+ 1482 620
* 212 1187
+ 608 3138
+ 3137 3139
+ 3140 5
= 3136 3141
+ 620 1544
* 1214 212
+ 3144 608
* 3145 568
+ 621 1574
* 3147 0
+ 3146 3148
+ 3143 3149
+ 3150 17
* 448 1187
+ 608 3152
* 3147 568
* 3145 0
+ 3154 3155
+ 3153 3156
+ 3157 112
= 3151 3158
+ 614 1740
+ 1230 608
* 3161 1187
+ 613 1551
* 3163 0
+ 3162 3164
+ 3160 3165
+ 3166 112
* 444 1186
+ 608 3168
* 3163 1187
* 3161 0
+ 3170 3171
+ 3169 3172
+ 3173 127
= 3167 3174
* 444 1187
+ 3176 608
+ 631 1740
+ 3177 3178
+ 3179 1
+ 1544 614
* 244 1186
+ 608 3182
+ 3181 3183
+ 3184 17
= 3180 3185
imp 3186 1686
imp 3175 3187
imp 1635 3188
imp 1634 3189
imp 1620 3190
imp 2578 3191
imp 2588 3192
= 1844 0
= 1644 0
+ 576 1844
+ 1621 608
* 3197 1186
+ 1343 1607
* 3199 0
+ 3198 3200
+ 3196 3201
+ 3202 127
* 568 1214
+ 608 3204
* 3199 1186
* 3197 0
+ 3206 3207
+ 3205 3208
+ 3209 212
= 3203 3210
* 568 1186
+ 3212 608
+ 620 1844
+ 3213 3214
+ 3215 1
+ 1740 576
* 448 1214
+ 608 3218
+ 3217 3219
+ 3220 5
= 3216 3221
imp 3222 1786
imp 3211 3223
imp 375 3224
imp 1194 3225
imp 1720 3226
imp 3195 3227
imp 3194 3228
all 3229
= 1940 0
= 1574 0
+ 1337 1940
+ 1725 608
* 3234 1214
+ 1336 1707
* 3236 0
+ 3235 3237
+ 3233 3238
+ 3239 17
* 1187 1202
+ 608 3241
* 3236 1214
* 3234 0
+ 3243 3244
+ 3242 3245
+ 3246 244
= 3240 3247
* 1187 1214
+ 3249 608
+ 614 1940
+ 3250 3251
+ 3252 1
+ 1844 1337
* 444 1202
+ 608 3255
+ 3254 3256
+ 3257 5
= 3253 3258
imp 3259 1887
imp 3248 3260
imp 375 3261
imp 1840 3262
imp 1821 3263
imp 3232 3264
imp 3231 3265
all 3266
all 3267
= 2037 0
= 1551 0
+ 1644 2037
+ 1828 608
* 3272 1202
+ 1482 1808
* 3274 0
+ 3273 3275
+ 3271 3276
+ 3277 17
* 1186 1599
+ 608 3279
* 3274 1202
* 3272 0
+ 3281 3282
+ 3280 3283
+ 3284 112
= 3278 3285
* 1186 1202
+ 3287 608
+ 576 2037
+ 3288 3289
+ 3290 1
+ 1940 1644
* 568 1599
+ 608 3293
+ 3292 3294
+ 3295 5
= 3291 3296
imp 3297 1983
imp 3286 3298
imp 375 3299
imp 438 3300
imp 1923 3301
imp 3270 3302
imp 3269 3303
all 3304
all 3305
all 3306
= 2135 0
* 1599 127
= 3309 0
imp 1994 739
= 2830 546
imp 3312 89
all 3313
imp 3314 89
imp 746 3315
imp 3316 89
imp 2006 3317
imp 3318 89
imp 3319 89
imp 3311 3320
imp 3321 89
+ 1574 2135
+ 1924 608
* 3324 1599
+ 1544 1910
* 3326 127
+ 3325 3327
+ 3323 3328
+ 3329 17
* 1214 1699
+ 608 3331
* 3326 1599
* 3324 127
+ 3333 3334
+ 3332 3335
+ 3336 112
= 3330 3337
* 1214 1599
+ 3339 629
+ 1337 2135
+ 3340 3341
+ 3342 1
* 1214 127
+ 2037 3344
* 1187 1699
+ 608 3346
+ 3345 3347
+ 3348 5
= 3343 3349
imp 3350 2080
imp 3338 3351
imp 375 3352
imp 438 3353
imp 3322 3354
imp 3310 3355
imp 3308 3356
all 3357
all 3358
all 3359
all 3360
* 0 1800
= 3362 0
imp 2092 739
* 2233 244
= 2096 3365
imp 3366 89
all 3367
imp 3368 89
imp 2092 3369
= 2874 546
imp 3371 89
all 3372
imp 3373 89
imp 746 3374
imp 3375 89
imp 3370 3376
imp 3377 89
imp 3378 89
imp 3364 3379
imp 3380 89
+ 1551 3362
* 1999 1186
+ 3383 608
* 3384 212
+ 1740 2007
* 3386 127
+ 3385 3387
+ 3382 3388
+ 3389 17
* 1202 1800
+ 608 3391
* 3386 212
* 3384 127
+ 3393 3394
+ 3392 3395
+ 3396 112
= 3390 3397
+ 1237 629
+ 1644 3362
+ 3399 3400
+ 3401 1
* 1202 127
+ 621 3403
* 1186 1800
+ 608 3405
+ 3404 3406
+ 3407 5
= 3402 3408
imp 3409 2179
imp 3398 3410
imp 375 3411
imp 438 3412
imp 3381 3413
imp 1194 3414
imp 3363 3415
all 3416
all 3417
all 3418
all 3419
all 3420
* 2323 244
= 1229 3422
imp 3423 89
all 3424
imp 3425 89
imp 1030 3426
= 2920 546
imp 3428 89
all 3429
imp 3430 89
imp 746 3431
imp 3432 89
imp 3427 3433
imp 3434 89
imp 3435 89
imp 1228 3436
imp 3437 89
+ 1607 613
* 2097 1214
+ 3440 608
* 3441 212
+ 1844 2105
* 3443 127
+ 3442 3444
+ 3439 3445
+ 3446 17
+ 608 2501
* 3443 212
* 3441 127
+ 3449 3450
+ 3448 3451
+ 3452 112
= 3447 3453
* 1599 212
+ 3455 629
+ 3456 2716
+ 3457 1
+ 621 3309
+ 3459 2711
+ 3460 5
= 3458 3461
imp 3462 2276
imp 3454 3463
imp 375 3464
imp 438 3465
imp 3438 3466
imp 1194 3467
imp 1547 3468
all 3469
all 3470
all 3471
all 3472
all 3473
all 3474
* 2289 244
* 3476 244
= 1229 3477
imp 3478 89
all 3479
imp 3480 89
imp 1030 3481
= 2965 566
imp 3483 89
all 3484
imp 3485 89
imp 746 3486
imp 3487 89
imp 3482 3488
imp 3489 89
imp 3490 89
imp 1228 3491
imp 3492 89
+ 2687 613
* 2197 1202
+ 3495 608
* 3496 212
+ 1940 2205
* 3498 127
+ 3497 3499
+ 3494 3500
+ 3501 17
* 1699 244
+ 1343 3503
* 3498 212
* 3496 127
+ 3505 3506
+ 3504 3507
+ 3508 112
= 3502 3509
+ 2154 629
+ 2757 613
+ 3511 3512
+ 3513 1
+ 621 2054
+ 1343 1230
+ 3515 3516
+ 3517 5
= 3514 3518
imp 3519 2357
imp 3510 3520
imp 375 3521
imp 438 3522
imp 3493 3523
imp 1194 3524
imp 1193 3525
all 3526
all 3527
all 3528
all 3529
all 3530
all 3531
all 3532
v n22
* 3534 244
* 3535 244
= 1229 3536
imp 3537 89
all 3538
imp 3539 89
imp 1030 3540
* 3534 212
* 3542 212
+ 3543 1
= 3544 566
imp 3545 89
all 3546
imp 3547 89
imp 746 3548
imp 3549 89
imp 3541 3550
imp 3551 89
imp 3552 89
imp 1228 3553
imp 3554 89
* 1800 448
+ 3556 613
* 2289 444
+ 3558 608
* 3559 212
+ 1336 2297
* 3561 127
+ 3560 3562
+ 3557 3563
+ 3564 17
* 1800 244
+ 1343 3566
* 3561 212
* 3559 127
+ 3568 3569
+ 3567 3570
+ 3571 112
= 3565 3572
+ 2131 629
+ 3574 1354
+ 3575 1
+ 621 2152
+ 3577 1359
+ 3578 5
= 3576 3579
* 3534 17
* 3581 17
= 243 3582
imp 3583 89
all 3584
imp 3585 89
imp 239 3586
* 3534 5
* 3588 5
+ 3589 1
= 3590 256
imp 3591 89
all 3592
imp 3593 89
imp 192 3594
imp 3595 89
imp 3587 3596
imp 3597 89
imp 3598 89
imp 240 3599
imp 3600 89
imp 3580 3601
imp 3573 3602
imp 375 3603
imp 438 3604
imp 3555 3605
imp 1194 3606
imp 1193 3607
all 3608
all 3609
all 3610
all 3611
all 3612
all 3613
all 3614
all 3615
v n23
* 3617 244
* 3618 244
= 1229 3619
imp 3620 89
all 3621
imp 3622 89
imp 1030 3623
* 3617 212
* 3625 212
+ 3626 1
= 3627 566
imp 3628 89
all 3629
imp 3630 89
imp 746 3631
imp 3632 89
imp 3624 3633
imp 3634 89
imp 3635 89
imp 1228 3636
imp 3637 89
* 3534 444
+ 3639 608
* 3640 212
* 3534 0
+ 1336 3642
* 3643 127
+ 3641 3644
+ 1332 3645
+ 3646 17
* 3643 212
* 3640 127
+ 3648 3649
+ 1345 3650
+ 3651 112
= 3647 3652
* 3617 17
* 3654 17
= 243 3655
imp 3656 89
all 3657
imp 3658 89
imp 239 3659
* 3617 5
* 3661 5
+ 3662 1
= 3663 256
imp 3664 89
all 3665
imp 3666 89
imp 192 3667
imp 3668 89
imp 3660 3669
imp 3670 89
imp 3671 89
imp 240 3672
imp 3673 89
imp 1362 3674
imp 3653 3675
imp 375 3676
imp 438 3677
imp 3638 3678
imp 1194 3679
imp 1193 3680
all 3681
all 3682
all 3683
all 3684
all 3685
all 3686
all 3687
all 3688
all 3689
spec 1400 1214 1535
spec 3690 448 3691
spec 3616 212 3692
spec 3533 0 3693
spec 3475 1187 3694
spec 3421 568 3695
spec 3361 0 3696
spec 3307 112 3697
spec 3268 17 3698
spec 3230 5 3699
spec 3193 1 3700
mp 1545 3701 1535
mp 1546 3702 1535
mp 1564 3703 1535
mp 438 3704 1535
mp 375 3705 1535
+ 1 127
= 3167 3707
+ 2664 1648
= 3709 1
= 1 3173
= 3173 1
+ 3152 0
add0 3152
law 3714
+ 3152 3156
+ 3168 3172
+ 3168 1
= 3717 3718
= 3172 1
add0 0
law 3721
+ 0 3155
+ 0 3171
= 3724 2
= 3171 1
* 212 1214
* 3727 0
mul0 3727
law 3729
* 1 0
= 3171 3731
= 3161 1
+ 3727 0
add0 3727
law 3735
+ 3727 608
* 244 1202
+ 3738 608
+ 3738 1
= 3739 3740
mul0 0
law 3742
refl 3737
law 3744
subst 3741 608 0 3743 3745
+ 1 608
= 3161 3747
* 1 1202
= 2454 3749
spec 66 1214 1535
spec 3750 212 3751
refl 3145
law 3753
subst 3748 3144 3727 3752 3754
subst 3733 3737 3734 3746 3755
subst 3733 3734 3727 3736 3756
refl 3155
law 3758
subst 3732 3145 3727 3757 3759
subst 3726 3728 0 3730 3760
refl 3723
law 3762
subst 3725 3155 0 3761 3763
+ 1 3171
= 3172 3765
= 3170 1
spec 49 568 1535
* 1 1187
= 3170 3769
= 3163 1
+ 0 1574
+ 0 1551
= 3773 2
mul0 1214
law 3775
refl 3772
law 3777
subst 3774 1574 0 3776 3778
+ 1 1551
= 3163 3780
spec 49 212 1535
refl 3147
law 3783
subst 3781 621 0 3782 3784
subst 3771 3772 853 3779 3785
subst 3771 853 0 3722 3786
refl 3154
law 3788
subst 3770 3147 0 3787 3789
subst 3767 1482 0 3768 3790
refl 3156
law 3792
subst 3766 3154 0 3791 3793
subst 3720 3723 853 3764 3794
subst 3720 853 0 3722 3795
refl 3716
law 3797
subst 3719 3156 0 3796 3798
+ 1 3172
= 3173 3800
= 3169 1
+ 0 3152
spec 3 3152 1535
+ 1 3168
= 3169 3805
refl 3153
law 3807
subst 3806 608 0 3743 3808
subst 3802 3803 3152 3804 3809
refl 3157
law 3811
subst 3801 3153 3152 3810 3812
subst 3712 3716 3713 3799 3813
subst 3712 3713 3152 3715 3814
subst 3711 3157 3152 3815 3812
+ 3152 1583
+ 3168 1648
= 3818 3718
= 1648 1
+ 0 1582
+ 0 1647
= 3822 2
= 1647 1
* 3204 0
mul0 3204
law 3826
= 1647 3731
= 1637 1
+ 3204 0
add0 3204
law 3831
+ 3204 608
+ 3241 608
+ 3241 1
= 3834 3835
refl 3833
law 3837
subst 3836 608 0 3743 3838
= 1637 3747
spec 3750 568 3751
refl 1572
law 3842
subst 3840 1479 3204 3841 3843
subst 3829 3833 3830 3839 3844
subst 3829 3830 3204 3832 3845
refl 1582
law 3847
subst 3828 1572 3204 3846 3848
subst 3824 3825 0 3827 3849
refl 3821
law 3851
subst 3823 1582 0 3850 3852
+ 1 1647
= 1648 3854
= 1646 1
= 1646 2414
= 1639 1
= 1639 3780
refl 1575
law 3860
subst 3859 1482 0 3768 3861
subst 3858 3772 853 3779 3862
subst 3858 853 0 3722 3863
refl 1581
law 3865
subst 3857 1575 0 3864 3866
subst 3856 621 0 3782 3867
refl 1583
law 3869
subst 3855 1581 0 3868 3870
subst 3820 3821 853 3853 3871
subst 3820 853 0 3722 3872
refl 3817
law 3874
subst 3819 1583 0 3873 3875
+ 1 1648
= 3709 3877
= 2664 1
+ 3152 608
+ 3168 608
= 3881 3718
refl 3880
law 3883
subst 3882 608 0 3743 3884
= 2664 3747
= 2387 2589
spec 66 1187 1535
spec 3887 448 3888
refl 2634
law 3890
subst 3886 1489 3152 3889 3891
subst 3879 3880 3713 3885 3892
subst 3879 3713 3152 3715 3893
refl 3124
law 3895
subst 3878 2634 3152 3894 3896
subst 3710 3817 3713 3876 3897
subst 3710 3713 3152 3715 3898
subst 3710 3152 3157 3816 3899
+ 1 112
+ 3709 127
= 3901 3902
+ 2660 1641
= 3904 1
* 212 3204
= 1 3166
= 3166 1
+ 0 3906
spec 3 3906 1535
+ 0 3149
+ 0 3165
= 3912 2
= 3165 1
+ 3906 0
add0 3906
law 3916
+ 3906 3148
* 244 3241
+ 3919 3164
+ 3919 1
= 3920 3921
= 3164 1
= 3164 3731
refl 3148
law 3925
subst 3924 3147 0 3787 3926
subst 3923 608 0 3743 3927
refl 3918
law 3929
subst 3922 3148 0 3928 3930
+ 1 3164
= 3165 3932
= 3162 1
* 3727 568
* 3738 1187
= 3936 1
* 212 1479
* 244 1203
= 3939 2560
refl 3938
law 3941
subst 3940 1479 3204 3841 3942
* 3738 1
* 244 2454
= 3944 3945
* 1147 1
* 448 59
= 3947 3948
all 3949
spec 86 212 1535
spec 3950 1214 3951
spec 3946 568 3952
subst 3937 3938 3906 3943 3953
= 3162 3769
refl 3146
law 3956
subst 3955 3145 3727 3757 3957
subst 3934 3935 3906 3954 3958
refl 3149
law 3960
subst 3933 3146 3906 3959 3961
subst 3914 3918 3915 3931 3962
subst 3914 3915 3906 3917 3963
refl 3911
law 3965
subst 3913 3149 3906 3964 3966
+ 1 3165
= 3166 3968
= 3160 1
+ 0 1544
+ 0 1740
= 3972 2
spec 49 1187 1535
refl 3971
law 3975
subst 3973 1544 0 3974 3976
+ 1 1740
= 3160 3978
mul0 448
law 3980
refl 3143
law 3982
subst 3979 620 0 3981 3983
subst 3970 3971 853 3977 3984
subst 3970 853 0 3722 3985
refl 3150
law 3987
subst 3969 3143 0 3986 3988
subst 3908 3911 3909 3967 3989
subst 3908 3909 3906 3910 3990
subst 3907 3150 3906 3991 3988
+ 0 1577
+ 0 1641
= 3994 2
= 1641 1
+ 3906 1576
+ 3919 1640
= 3998 3921
= 1640 1
= 1640 3731
refl 1576
law 4002
subst 4001 1575 0 3864 4003
subst 4000 608 0 3743 4004
refl 3997
law 4006
subst 3999 1576 0 4005 4007
+ 1 1640
= 1641 4009
= 1638 1
* 3204 212
* 3241 244
= 4013 1
* 568 3727
* 1187 3738
= 4016 1
* 212 568
* 4018 1214
* 244 1187
* 4020 1
* 244 2396
= 4021 4022
spec 3950 568 3951
spec 4023 1214 4024
* 596 1214
* 1477 1202
= 4027 3749
= 2396 3769
spec 66 568 1535
spec 4029 212 4030
refl 4026
law 4032
subst 4028 596 4018 4031 4033
= 1 4027
* 1477 1
* 1187 2560
= 4036 4037
* 1370 1
* 1186 59
= 4039 4040
all 4041
spec 86 568 1535
spec 4042 212 4043
spec 4038 1214 4044
subst 4035 4026 4015 4045 4033
subst 4017 4026 4019 4034 4046
subst 4017 4019 3906 4025 4047
* 568 3144
* 1187 1230
= 4050 2396
refl 4049
law 4052
subst 4051 3144 3727 3752 4053
* 3241 1
* 1187 2454
= 4055 4056
spec 4042 1214 4043
spec 4057 212 4058
subst 4014 4049 4015 4054 4059
subst 4014 4015 3906 4048 4060
= 1638 2414
refl 1573
law 4063
subst 4062 1572 3204 3846 4064
subst 4011 4012 3906 4061 4065
refl 1577
law 4067
subst 4010 1573 3906 4066 4068
subst 3996 3997 3915 4008 4069
subst 3996 3915 3906 3917 4070
refl 3993
law 4072
subst 3995 1577 3906 4071 4073
+ 1 1641
= 3904 4075
= 2660 1
+ 0 1337
+ 0 1644
= 4079 2
mul0 1187
law 4081
refl 4078
law 4083
subst 4080 1337 0 4082 4084
+ 1 1644
= 2660 4086
spec 49 448 1535
refl 2629
law 4089
subst 4087 1343 0 4088 4090
subst 4077 4078 853 4085 4091
subst 4077 853 0 3722 4092
refl 3122
law 4094
subst 4076 2629 0 4093 4095
subst 3905 3993 3909 4074 4096
subst 3905 3909 3906 3910 4097
subst 3905 3906 3150 3992 4098
subst 3903 3122 3150 4099 1535
subst 3708 3124 3157 3900 4100
mp 3159 3706 4101
+ 3179 5
= 4103 42
+ 1656 1338
= 4105 1
= 1 3184
= 3184 1
+ 0 3138
spec 3 3138 1535
+ 0 3139
+ 0 3183
= 4112 2
= 3183 1
+ 1 3182
= 3183 4115
refl 3139
law 4117
subst 4116 608 0 3743 4118
subst 4114 4109 3138 4110 4119
refl 4111
law 4121
subst 4113 3139 3138 4120 4122
+ 1 3183
= 3184 4124
= 3181 1
+ 0 620
+ 0 614
= 4128 2
refl 4127
law 4130
subst 4129 620 0 3981 4131
+ 1 614
= 3181 4133
refl 3137
law 4135
subst 4134 1482 0 3768 4136
subst 4126 4127 853 4132 4137
subst 4126 853 0 3722 4138
refl 3140
law 4140
subst 4125 3137 0 4139 4141
subst 4108 4111 4109 4123 4142
subst 4108 4109 3138 4110 4143
subst 4107 3140 3138 4144 4141
+ 3138 0
add0 3138
law 4147
+ 3138 2645
+ 3182 1338
+ 3182 1
= 4150 4151
= 1338 1
+ 0 576
= 4078 2
mul0 568
law 4156
refl 4154
law 4158
subst 4155 576 0 4157 4159
+ 1 1337
= 1338 4161
refl 2645
law 4163
subst 4162 1343 0 4088 4164
subst 4153 4154 853 4160 4165
subst 4153 853 0 3722 4166
refl 4149
law 4168
subst 4152 2645 0 4167 4169
+ 1 1338
= 4105 4171
= 1656 1
+ 3138 608
+ 3182 608
= 4175 4151
refl 4174
law 4177
subst 4176 608 0 3743 4178
= 1656 3747
spec 3887 212 3888
refl 1591
law 4182
subst 4180 1502 3138 4181 4183
subst 4173 4174 4146 4179 4184
subst 4173 4146 3138 4148 4185
refl 3129
law 4187
subst 4172 1591 3138 4186 4188
subst 4106 4149 4146 4170 4189
subst 4106 4146 3138 4148 4190
subst 4106 3138 3140 4145 4191
+ 4105 17
= 13 4193
+ 1652 1334
= 4195 1
= 1 3179
= 3179 1
+ 3132 0
add0 3132
law 4200
+ 3132 3134
+ 3176 3178
+ 3176 1
= 4203 4204
= 3178 1
= 3178 3978
mul0 212
law 4208
refl 3134
law 4210
subst 4207 1548 0 4209 4211
subst 4206 3971 853 3977 4212
subst 4206 853 0 3722 4213
refl 4202
law 4215
subst 4205 3134 0 4214 4216
+ 1 3178
= 3179 4218
= 3177 1
= 3177 4204
refl 3133
law 4222
subst 4221 608 0 3743 4223
subst 4220 4199 3132 4201 4224
refl 3135
law 4226
subst 4219 3133 3132 4225 4227
subst 4198 4202 4199 4217 4228
subst 4198 4199 3132 4201 4229
subst 4197 3135 3132 4230 4227
+ 0 3132
spec 3 3132 1535
+ 0 2641
+ 0 1334
= 4235 2
= 1334 1
= 1334 3747
spec 4029 448 4030
refl 2641
law 4240
subst 4238 569 3132 4239 4241
subst 4237 3133 4199 4224 4242
subst 4237 4199 3132 4201 4243
refl 4234
law 4245
subst 4236 2641 3132 4244 4246
+ 1 1334
= 4195 4248
= 1652 1
= 1652 4086
refl 1587
law 4252
subst 4251 621 0 3782 4253
subst 4250 4078 853 4085 4254
subst 4250 853 0 3722 4255
refl 3127
law 4257
subst 4249 1587 0 4256 4258
subst 4196 4234 4232 4247 4259
subst 4196 4232 3132 4233 4260
subst 4196 3132 3135 4231 4261
subst 4194 3127 3135 4262 1535
subst 4104 3129 3140 4192 4263
mp 3142 4102 4264
intro 4265
+ 2388 1334
+ 4267 5
+ 2391 1338
+ 4269 17
= 4268 4270
subst 4271 127 0 1535 3027
mp 3131 4266 4272
intro 4273
+ 2660 2432
+ 4275 112
+ 2664 2436
+ 4277 127
= 4276 4278
subst 4279 127 0 1535 3045
mp 3126 4274 4280
intro 4281
= 717 1622
imp 4283 89
all 4284
imp 4285 89
imp 541 4286
= 1673 1723
imp 4288 89
all 4289
imp 4290 89
imp 192 4291
imp 4292 89
imp 4287 4293
imp 4294 89
imp 4295 89
imp 716 4296
imp 4297 89
subst 4298 127 0 1535 3071
mp 3121 4282 4299
intro 4300
subst 1620 127 0 1535 3075
mp 1564 4301 4302
intro 4303
subst 2561 127 0 1535 3080
mp 1549 4304 4305
intro 4306
subst 3084 127 0 1535 3085
mp 2617 4307 4308
intro 4309
subst 2578 127 0 1535 3089
mp 1546 4310 4311
intro 4312
subst 2588 127 0 1535 3093
mp 1545 4313 4314
mp 1281 1535 4315
intro 4316
mp 746 3105 4317
intro 4318
dne 4319
mp 1281 1535 4320
intro 4321
mp 1030 2616 4322
intro 4323
dne 4324
intro 4325
* 1214 1
= 4327 0
imp 192 1693
imp 4328 4329
spec 384 1186 1535
spec 4330 1187 4331
mp 1189 4332 1535
mp 1196 4333 1535
mp 1543 4326 4334
intro 4335
mp 1198 1535 1535
intro 4337
intro 4338
mp 1226 1535 4339
intro 4340
dne 4341
mp 1196 4342 1535
mp 1197 4336 4343
mp 1281 1535 4344
intro 4345
= 1336 0
imp 2623 1222
imp 4348 89
imp 4349 89
imp 2776 4350
imp 4351 89
+ 1644 613
* 1746 212
* 1737 0
+ 4354 4355
+ 4353 4356
+ 4357 17
+ 608 1311
* 1737 212
* 1746 0
+ 4360 4361
+ 4359 4362
+ 4363 112
= 4358 4364
+ 1318 608
+ 4366 1415
+ 4367 1
+ 621 1644
+ 4369 1413
+ 4370 5
= 4368 4371
imp 541 1822
= 2542 1697
imp 4374 89
all 4375
imp 4376 89
imp 1823 4377
imp 4378 89
imp 2654 4379
imp 4380 89
imp 4381 89
imp 4373 4382
imp 4383 89
+ 1574 1343
* 1850 244
* 1841 0
+ 4386 4387
+ 4385 4388
+ 4389 112
+ 608 1757
* 1841 244
* 1850 0
+ 4392 4393
+ 4391 4394
+ 4395 127
= 4390 4396
+ 2710 608
+ 608 569
+ 4398 4399
+ 4400 1
+ 613 1574
+ 576 1343
+ 4402 4403
+ 4404 17
= 4401 4405
imp 4406 1686
imp 4397 4407
imp 1635 4408
imp 1634 4409
imp 1632 4410
imp 4384 4411
imp 541 1195
* 2033 1186
+ 4414 1
= 4415 1798
imp 4416 89
all 4417
imp 4418 89
imp 1196 4419
imp 4420 89
imp 2686 4421
imp 4422 89
imp 4423 89
imp 4413 4424
imp 4425 89
+ 1551 1336
* 1946 448
* 1937 0
+ 4428 4429
+ 4427 4430
+ 4431 127
+ 608 1861
* 1937 448
* 1946 0
+ 4434 4435
+ 4433 4436
+ 4437 212
= 4432 4438
+ 2757 608
+ 608 1333
+ 4440 4441
+ 4442 1
+ 1343 1551
+ 1337 1336
+ 4444 4445
+ 4446 5
= 4443 4447
imp 4448 1786
imp 4439 4449
imp 375 4450
imp 1194 4451
imp 1736 4452
imp 4426 4453
all 4454
imp 541 1543
* 1800 1214
* 4457 1214
+ 4458 1
= 4459 1900
imp 4460 89
all 4461
imp 4462 89
imp 1596 4463
imp 4464 89
imp 2733 4465
imp 4466 89
imp 4467 89
imp 4456 4468
imp 4469 89
+ 1607 1482
* 2043 444
* 2034 0
+ 4472 4473
+ 4471 4474
+ 4475 17
+ 608 1957
* 2034 444
* 2043 0
+ 4478 4479
+ 4477 4480
+ 4481 244
= 4476 4482
+ 2805 608
+ 608 2712
+ 4484 4485
+ 4486 1
+ 1336 1607
+ 1644 1482
+ 4488 4489
+ 4490 5
= 4487 4491
imp 4492 1887
imp 4483 4493
imp 375 4494
imp 1840 4495
imp 1839 4496
imp 4470 4497
all 4498
all 4499
imp 541 1693
* 1902 1202
* 4502 1202
+ 4503 1
= 4504 1997
imp 4505 89
all 4506
imp 4507 89
imp 1694 4508
imp 4509 89
imp 2781 4510
imp 4511 89
imp 4512 89
imp 4501 4513
imp 4514 89
+ 1707 1544
+ 1808 1844
* 4517 568
+ 608 4457
* 4519 0
+ 4518 4520
+ 4516 4521
+ 4522 17
* 1699 1187
+ 608 4524
* 4519 568
* 4517 0
+ 4526 4527
+ 4525 4528
+ 4529 112
= 4523 4530
* 1699 568
+ 4532 608
+ 608 2759
+ 4533 4534
+ 4535 1
+ 1482 1707
+ 1574 1544
+ 4537 4538
+ 4539 5
= 4536 4540
imp 4541 1983
imp 4531 4542
imp 375 4543
imp 438 4544
imp 1935 4545
imp 4515 4546
all 4547
all 4548
all 4549
imp 541 1794
* 1999 1599
* 4552 1599
+ 4553 1
= 4554 2095
imp 4555 89
all 4556
imp 4557 89
imp 1795 4558
imp 4559 89
imp 2829 4560
imp 4561 89
imp 4562 89
imp 4551 4563
imp 4564 89
+ 1808 1740
+ 1910 1940
* 4567 127
+ 608 4502
* 4569 0
+ 4568 4570
+ 4566 4571
+ 4572 17
* 1800 1186
+ 608 4574
* 4569 127
* 4567 0
+ 4576 4577
+ 4575 4578
+ 4579 112
= 4573 4580
+ 608 2807
+ 2153 4582
+ 4583 1
+ 1551 1740
+ 2148 4585
+ 4586 5
= 4584 4587
imp 4588 2080
imp 4581 4589
imp 375 4590
imp 438 4591
imp 2032 4592
imp 4565 4593
all 4594
all 4595
all 4596
all 4597
imp 541 1896
* 2097 1699
* 4600 1699
+ 4601 1
= 4602 2195
imp 4603 89
all 4604
imp 4605 89
imp 1897 4606
imp 4607 89
imp 2873 4608
imp 4609 89
imp 4610 89
imp 4599 4611
imp 4612 89
+ 2007 2037
* 4614 127
+ 608 4552
* 4616 0
+ 4615 4617
+ 2241 4618
+ 4619 17
* 4616 127
* 4614 0
+ 4621 4622
+ 2232 4623
+ 4624 112
= 4620 4625
+ 608 3455
+ 2252 4627
+ 4628 1
+ 1607 621
+ 2248 4630
+ 4631 5
= 4629 4632
imp 4633 2179
imp 4626 4634
imp 375 4635
imp 438 4636
imp 2130 4637
imp 4613 4638
all 4639
all 4640
all 4641
all 4642
all 4643
+ 2199 1
* 51 2097
* 4646 2097
= 4645 4647
imp 4648 89
all 4649
imp 4650 89
imp 1030 4651
imp 4652 89
imp 2919 4653
imp 4654 89
imp 4655 89
imp 1029 4656
imp 4657 89
+ 2007 621
+ 2105 613
* 4660 127
+ 608 2233
* 4662 0
+ 4661 4663
+ 4659 4664
+ 4665 17
+ 608 2021
* 4662 127
* 4660 0
+ 4668 4669
+ 4667 4670
+ 4671 112
= 4666 4672
* 1999 127
+ 4674 608
+ 4675 638
+ 4676 1
+ 629 2007
+ 4678 632
+ 4679 5
= 4677 4680
imp 4681 2276
imp 4673 4682
imp 375 4683
imp 438 4684
imp 2230 4685
imp 4658 4686
all 4687
all 4688
all 4689
all 4690
all 4691
all 4692
+ 2291 1
= 4694 566
imp 4695 89
all 4696
imp 4697 89
imp 1030 4698
imp 4699 89
imp 2964 4700
imp 4701 89
imp 4702 89
imp 1029 4703
imp 4704 89
+ 2205 613
* 4706 127
+ 608 2323
* 4708 0
+ 4707 4709
+ 622 4710
+ 4711 17
* 4708 127
* 4706 0
+ 4713 4714
+ 610 4715
+ 4716 112
= 4712 4717
imp 1428 2357
imp 4718 4719
imp 375 4720
imp 438 4721
imp 2322 4722
imp 4705 4723
all 4724
all 4725
all 4726
all 4727
all 4728
all 4729
all 4730
spec 1442 1214 1535
spec 4731 1186 4732
spec 4693 444 4733
spec 4644 244 4734
spec 4598 212 4735
spec 4550 112 4736
spec 4500 17 4737
spec 4455 5 4738
spec 4412 1 4739
mp 4352 4740 1535
mp 1570 4741 1535
mp 438 4742 1535
mp 375 4743 1535
mp 4365 4744 1535
mp 4372 4745 1535
intro 4746
+ 2710 48
+ 4748 4399
+ 4749 5
+ 613 4327
+ 4751 4403
+ 4752 17
= 4750 4753
+ 2710 621
+ 48 569
+ 4755 4756
+ 4757 5
+ 613 3144
* 568 1
+ 4760 1343
+ 4759 4761
+ 4762 17
= 4758 4763
+ 2409 569
+ 4755 4765
+ 4766 5
+ 1190 2405
+ 4759 4768
+ 4769 17
= 4767 4770
+ 2710 2419
+ 4772 2416
+ 4773 5
+ 2414 3144
+ 4775 2421
+ 4776 17
= 4774 4777
subst 4778 1187 0 1535 1535
subst 4771 568 0 1535 4779
subst 4764 448 0 1535 4780
subst 4754 127 0 1535 4781
mp 4372 4747 4782
intro 4783
* 1841 1
+ 4386 4785
+ 4385 4786
+ 4787 112
* 1850 1
+ 4392 4789
+ 4391 4790
+ 4791 127
= 4788 4792
+ 4327 1343
* 1841 212
+ 4386 4795
+ 4794 4796
+ 4797 112
+ 48 1757
* 1850 212
+ 4392 4800
+ 4799 4801
+ 4802 127
= 4798 4803
+ 1483 1343
+ 2454 1482
* 4806 244
+ 48 1211
* 4808 212
+ 4807 4809
+ 4805 4810
+ 4811 112
+ 1336 1757
* 4808 244
* 4806 212
+ 4814 4815
+ 4813 4816
+ 4817 127
= 4812 4818
+ 1483 2405
+ 4820 2472
+ 4821 112
+ 2409 1757
+ 4823 2478
+ 4824 127
= 4822 4825
subst 4826 1187 0 1535 1535
subst 4819 568 0 1535 4827
subst 4804 448 0 1535 4828
subst 4793 127 0 1535 4829
mp 4365 4784 4830
intro 4831
subst 2527 1187 0 1535 1535
subst 2527 568 0 1535 4833
subst 2516 448 0 1535 4834
subst 2499 127 0 1535 4835
mp 1570 4832 4836
intro 4837
imp 3053 4379
imp 4839 89
imp 4840 89
imp 4373 4841
imp 4842 89
imp 192 1822
= 3060 1601
imp 4845 89
all 4846
imp 4847 89
imp 192 4848
imp 4849 4379
imp 4850 89
imp 4851 89
imp 4844 4852
imp 4853 89
subst 4854 1187 0 1535 1535
subst 4843 568 0 1535 4855
subst 4384 448 0 1535 4856
subst 4384 127 0 1535 4857
mp 4352 4838 4858
intro 4859
subst 2562 1187 0 1535 1535
subst 2562 568 0 1535 4861
subst 2562 448 0 1535 4862
subst 2561 127 0 1535 4863
mp 1549 4860 4864
intro 4865
subst 2571 1187 0 1535 1535
subst 2571 568 0 1535 4867
subst 2570 448 0 1535 4868
subst 2569 127 0 1535 4869
mp 1547 4866 4870
intro 4871
= 1482 0
* 1 568
= 4874 0
subst 2581 1187 0 1535 1535
subst 4875 568 0 1535 4876
subst 4873 448 0 1535 4877
subst 4873 127 0 1535 4878
mp 4347 4872 4879
intro 4880
subst 4328 1187 0 1535 1535
subst 3232 568 0 1535 4882
subst 3232 448 0 1535 4883
subst 3232 127 0 1535 4884
mp 3195 4881 4885
intro 4886
mp 562 4887 2604
intro 4888
mp 739 4889 2613
mp 1281 1535 4890
intro 4891
+ 1476 608
* 1737 127
+ 4361 4894
+ 4893 4895
+ 4896 17
+ 1343 1644
* 1746 127
+ 4355 4899
+ 4898 4900
+ 4901 112
= 4897 4902
+ 1644 629
+ 1343 614
+ 4904 4905
+ 4906 1
+ 608 1503
+ 1353 608
+ 4908 4909
+ 4910 5
= 4907 4911
+ 1483 608
+ 4393 4795
+ 4913 4914
+ 4915 112
+ 1336 1574
+ 4387 4800
+ 4917 4918
+ 4919 127
= 4916 4920
+ 1574 621
+ 1336 576
+ 4922 4923
+ 4924 1
+ 608 3144
+ 1190 608
+ 4926 4927
+ 4928 17
= 4925 4929
imp 4930 1686
imp 4921 4931
imp 1635 4932
imp 1634 4933
imp 2659 4934
imp 4384 4935
+ 1211 608
* 1937 244
+ 4435 4938
+ 4937 4939
+ 4940 127
+ 1482 1551
* 1946 244
+ 4429 4943
+ 4942 4944
+ 4945 212
= 4941 4946
+ 1551 613
+ 1482 1337
+ 4948 4949
+ 4950 1
+ 608 1230
+ 2580 608
+ 4952 4953
+ 4954 5
= 4951 4955
imp 4956 1786
imp 4947 4957
imp 375 4958
imp 1194 4959
imp 2700 4960
imp 4426 4961
all 4962
+ 1936 608
* 2034 448
+ 4479 4965
+ 4964 4966
+ 4967 17
+ 1544 1607
* 2043 448
+ 4473 4970
+ 4969 4971
+ 4972 244
= 4968 4973
+ 1607 1343
+ 1544 1644
+ 4975 4976
+ 4977 1
+ 608 1621
+ 1188 608
+ 4979 4980
+ 4981 5
= 4978 4982
imp 4983 1887
imp 4974 4984
imp 375 4985
imp 1840 4986
imp 2747 4987
imp 4470 4988
all 4989
all 4990
+ 2033 608
* 4519 444
+ 4527 4993
+ 4992 4994
+ 4995 17
+ 1740 1707
* 4517 444
+ 4520 4998
+ 4997 4999
+ 5000 112
= 4996 5001
+ 1707 1336
+ 1740 1574
+ 5003 5004
+ 5005 1
+ 608 1725
* 1214 1186
+ 5008 608
+ 5007 5009
+ 5010 5
= 5006 5011
imp 5012 1983
imp 5002 5013
imp 375 5014
imp 438 5015
imp 2795 5016
imp 4515 5017
all 5018
all 5019
all 5020
+ 4457 608
+ 4577 4576
+ 5022 5023
+ 5024 17
+ 1844 1808
+ 4570 4568
+ 5026 5027
+ 5028 112
= 5025 5029
+ 1844 1551
+ 2899 5031
+ 5032 1
* 1202 1214
+ 5034 608
+ 2895 5035
+ 5036 5
= 5033 5037
imp 5038 2080
imp 5030 5039
imp 375 5040
imp 438 5041
imp 2841 5042
imp 4565 5043
all 5044
all 5045
all 5046
all 5047
+ 4622 4621
+ 2936 5049
+ 5050 17
+ 4617 4615
+ 2932 5052
+ 5053 112
= 5051 5054
+ 621 1607
+ 2944 5056
+ 5057 1
+ 3455 608
+ 2941 5059
+ 5060 5
= 5058 5061
imp 5062 2179
imp 5055 5063
imp 375 5064
imp 438 5065
imp 2885 5066
imp 4613 5067
all 5068
all 5069
all 5070
all 5071
all 5072
+ 2021 608
+ 4669 4668
+ 5074 5075
+ 5076 17
+ 621 2007
+ 4663 4661
+ 5078 5079
+ 5080 112
= 5077 5081
+ 2007 629
+ 5083 773
+ 5084 1
+ 608 4674
+ 5086 769
+ 5087 5
= 5085 5088
imp 5089 2276
imp 5082 5090
imp 375 5091
imp 438 5092
imp 2931 5093
imp 4658 5094
all 5095
all 5096
all 5097
all 5098
all 5099
all 5100
+ 4714 4713
+ 763 5102
+ 5103 17
+ 4709 4707
+ 759 5105
+ 5106 112
= 5104 5107
imp 1460 2357
imp 5108 5109
imp 375 5110
imp 438 5111
imp 2976 5112
imp 4705 5113
all 5114
all 5115
all 5116
all 5117
all 5118
all 5119
all 5120
spec 1474 1214 1535
spec 5121 1186 5122
spec 5101 444 5123
spec 5073 448 5124
spec 5048 127 5125
spec 5021 112 5126
spec 4991 17 5127
spec 4963 5 5128
spec 4936 1 5129
mp 4352 5130 1535
mp 2628 5131 1535
mp 438 5132 1535
mp 375 5133 1535
mp 4903 5134 1535
mp 4912 5135 1535
intro 5136
+ 4327 621
+ 5138 4923
+ 5139 5
+ 48 3144
+ 5141 4927
+ 5142 17
= 5140 5143
+ 1336 4760
+ 4755 5145
+ 5146 5
+ 1190 48
+ 4759 5148
+ 5149 17
= 5147 5150
subst 5151 244 0 1535 4780
subst 5144 212 0 1535 5152
mp 4912 5137 5153
intro 5154
+ 4789 4795
+ 4913 5156
+ 5157 112
+ 4785 4800
+ 4917 5159
+ 5160 127
= 5158 5161
+ 1483 48
+ 5163 4796
+ 5164 112
+ 1336 4327
+ 5166 4801
+ 5167 127
= 5165 5168
subst 5169 244 0 1535 4828
subst 5162 212 0 1535 5170
mp 4903 5155 5171
intro 5172
subst 3070 244 0 1535 4834
subst 3058 212 0 1535 5174
mp 2628 5173 5175
intro 5176
subst 4384 244 0 1535 4856
subst 4384 212 0 1535 5178
mp 4352 5177 5179
intro 5180
subst 2562 244 0 1535 4862
subst 3079 212 0 1535 5182
mp 2618 5181 5183
intro 5184
subst 2598 244 0 1535 4868
subst 3084 212 0 1535 5186
mp 2617 5185 5187
intro 5188
subst 4873 244 0 1535 4877
subst 4873 212 0 1535 5190
mp 4347 5189 5191
intro 5192
subst 3232 244 0 1535 4883
subst 3232 212 0 1535 5194
mp 3195 5193 5195
intro 5196
mp 590 5197 3102
mp 1281 1535 5198
intro 5199
+ 4893 4356
+ 5201 17
+ 4898 4362
+ 5203 112
= 5202 5204
+ 4366 4905
+ 5206 1
+ 4369 4909
+ 5208 5
= 5207 5209
+ 620 1336
* 212 1186
+ 5212 608
+ 5211 5213
+ 5214 1
* 448 444
+ 608 5216
+ 1740 1548
+ 5217 5218
+ 5219 5
= 5215 5220
* 448 1186
+ 5222 608
* 3147 444
+ 3155 5224
+ 5223 5225
+ 5226 17
+ 1740 620
* 3145 444
+ 3148 5229
+ 5228 5230
+ 5231 112
= 5227 5232
* 444 1214
+ 5234 608
* 3163 568
+ 3171 5236
+ 5235 5237
+ 5238 112
+ 1844 614
* 3161 568
+ 3164 5241
+ 5240 5242
+ 5243 127
= 5239 5244
+ 614 1482
* 244 1214
+ 5247 608
+ 5246 5248
+ 5249 1
* 444 568
+ 608 5251
+ 1844 631
+ 5252 5253
+ 5254 17
= 5250 5255
imp 5256 1686
imp 5245 5257
imp 1635 5258
imp 1634 5259
imp 4384 5260
imp 4873 5261
imp 3232 5262
* 568 1202
+ 5264 608
* 3199 1187
+ 3207 5266
+ 5265 5267
+ 5268 127
+ 1940 576
* 3197 1187
+ 3200 5271
+ 5270 5272
+ 5273 212
= 5269 5274
+ 576 1544
* 448 1202
+ 5277 608
+ 5276 5278
+ 5279 1
* 568 1187
+ 608 5281
+ 1940 620
+ 5282 5283
+ 5284 5
= 5280 5285
imp 5286 1786
imp 5275 5287
imp 375 5288
imp 1194 5289
imp 4426 5290
imp 1545 5291
imp 3270 5292
all 5293
= 1607 0
* 1187 1599
+ 5296 608
* 3236 1186
+ 3244 5298
+ 5297 5299
+ 5300 17
+ 2037 1337
* 3234 1186
+ 3237 5303
+ 5302 5304
+ 5305 244
= 5301 5306
+ 1337 1740
* 444 1599
+ 5309 608
+ 5308 5310
+ 5311 1
* 1187 1186
+ 608 5313
+ 2037 614
+ 5314 5315
+ 5316 5
= 5312 5317
imp 5318 1887
imp 5307 5319
imp 375 5320
imp 1840 5321
imp 4470 5322
imp 2588 5323
imp 5295 5324
all 5325
all 5326
= 1707 0
* 1186 1699
+ 5329 608
* 3274 1214
+ 3282 5331
+ 5330 5332
+ 5333 17
+ 2135 1644
* 3272 1214
+ 3275 5336
+ 5335 5337
+ 5338 112
= 5334 5339
+ 1644 1844
* 568 1699
+ 5342 608
+ 5341 5343
+ 5344 1
* 1186 1214
+ 608 5346
+ 2135 576
+ 5347 5348
+ 5349 5
= 5345 5350
imp 5351 1983
imp 5340 5352
imp 375 5353
imp 438 5354
imp 4515 5355
imp 3194 5356
imp 5328 5357
all 5358
all 5359
all 5360
= 1808 0
= 2830 2095
imp 5363 89
all 5364
imp 5365 89
imp 746 5366
imp 5367 89
imp 2829 5368
imp 5369 89
imp 5370 89
imp 740 5371
imp 5372 89
* 1214 1800
+ 5374 608
* 3324 0
+ 5376 3327
+ 5375 5377
+ 5378 17
+ 3362 1574
* 3326 0
+ 5381 3334
+ 5380 5382
+ 5383 112
= 5379 5384
+ 1574 629
* 1187 1800
+ 5387 608
+ 5386 5388
+ 5389 1
+ 608 3344
+ 3362 1337
+ 5391 5392
+ 5393 5
= 5390 5394
imp 5395 2080
imp 5385 5396
imp 375 5397
imp 438 5398
imp 5373 5399
imp 2618 5400
imp 5362 5401
all 5402
all 5403
all 5404
all 5405
= 1910 0
= 717 3365
imp 5408 89
all 5409
imp 5410 89
imp 541 5411
= 2874 2195
imp 5413 89
all 5414
imp 5415 89
imp 746 5416
imp 5417 89
imp 5412 5418
imp 5419 89
imp 5420 89
imp 740 5421
imp 5422 89
* 1202 1902
+ 5424 608
+ 5425 3388
+ 5426 17
* 0 1902
+ 5428 1551
+ 5429 3395
+ 5430 112
= 5427 5431
* 1186 1902
+ 5433 608
+ 3399 5434
+ 5435 1
+ 5428 1644
+ 3404 5437
+ 5438 5
= 5436 5439
imp 5440 2179
imp 5432 5441
imp 375 5442
imp 438 5443
imp 5423 5444
imp 1194 5445
imp 5407 5446
all 5447
all 5448
all 5449
all 5450
all 5451
* 1999 244
= 5453 0
= 2920 4647
imp 5455 89
all 5456
imp 5457 89
imp 746 5458
imp 5459 89
imp 3427 5460
imp 5461 89
imp 5462 89
imp 1228 5463
imp 5464 89
* 1599 1999
+ 5466 613
+ 5467 3445
+ 5468 17
* 0 1999
+ 5470 2501
+ 5471 3451
+ 5472 112
= 5469 5473
* 1214 1999
+ 5475 613
+ 3456 5476
+ 5477 1
+ 5470 2710
+ 3459 5479
+ 5480 5
= 5478 5481
imp 5482 2276
imp 5474 5483
imp 375 5484
imp 438 5485
imp 5465 5486
imp 1194 5487
imp 5454 5488
all 5489
all 5490
all 5491
all 5492
all 5493
all 5494
spec 3533 1186 3693
spec 5495 0 5496
spec 5452 0 5497
spec 5406 444 5498
spec 5361 112 5499
spec 5327 17 5500
spec 5294 5 5501
spec 5263 1 5502
mp 3195 5503 1535
mp 4347 5504 1535
mp 4352 5505 1535
mp 438 5506 1535
mp 375 5507 1535
= 5239 3707
+ 4917 4394
= 5510 1
* 212 5234
= 1 5243
= 5243 1
+ 0 5512
spec 3 5512 1535
+ 0 5230
+ 0 5242
= 5518 2
= 5242 1
+ 0 5229
+ 0 5241
= 5522 2
= 5241 1
* 3727 444
* 3738 568
= 5526 1
* 212 1483
* 244 1211
= 5529 2560
spec 3750 444 3751
refl 5528
law 5532
subst 5530 1483 5234 5531 5533
spec 3946 444 3952
subst 5527 5528 5512 5534 5535
= 5241 4874
refl 5229
law 5538
subst 5537 3145 3727 3757 5539
subst 5524 5525 5512 5536 5540
refl 5521
law 5542
subst 5523 5229 5512 5541 5543
+ 1 5241
= 5242 5545
refl 5230
law 5547
subst 5546 3148 0 3928 5548
subst 5520 5521 5515 5544 5549
subst 5520 5515 5512 5516 5550
refl 5517
law 5552
subst 5519 5230 5512 5551 5553
+ 1 5242
= 5243 5555
= 5240 1
= 5240 4133
spec 49 1186 1535
refl 5228
law 5560
subst 5558 1740 0 5559 5561
subst 5557 4127 853 4132 5562
subst 5557 853 0 3722 5563
refl 5231
law 5565
subst 5556 5228 0 5564 5566
subst 5514 5517 5515 5554 5567
subst 5514 5515 5512 5516 5568
subst 5513 5231 5512 5569 5566
+ 0 4362
+ 0 4394
= 5572 2
= 4394 1
+ 5512 0
add0 5512
law 5576
+ 5512 4361
* 244 5264
+ 5579 4393
+ 5579 1
= 5580 5581
= 4393 1
= 4393 3731
= 1850 1
+ 0 1336
+ 0 1482
= 5587 2
spec 49 444 1535
refl 5586
law 5590
subst 5588 1336 0 5589 5591
+ 1 1482
= 1850 5593
refl 1746
law 5595
subst 5594 1574 0 3776 5596
subst 5585 5586 853 5592 5597
subst 5585 853 0 3722 5598
refl 4361
law 5600
subst 5584 1746 0 5599 5601
subst 5583 608 0 3743 5602
refl 5578
law 5604
subst 5582 4361 0 5603 5605
+ 1 4393
= 4394 5607
= 4392 1
* 5234 212
* 5264 244
= 5611 1
* 444 3727
* 568 3738
= 5614 1
* 212 444
* 5616 1214
* 244 568
* 5618 1
* 244 4760
= 5619 5620
spec 3950 444 3951
spec 5621 1214 5622
* 681 1214
* 1344 1202
= 5625 3749
= 4760 4874
spec 66 444 1535
spec 5627 212 5628
refl 5624
law 5630
subst 5626 681 5616 5629 5631
= 1 5625
* 1344 1
* 568 2560
= 5634 5635
* 1187 5
* 5637 1
* 1187 59
= 5638 5639
all 5640
spec 86 444 1535
spec 5641 212 5642
spec 5636 1214 5643
subst 5633 5624 5613 5644 5631
subst 5615 5624 5617 5632 5645
subst 5615 5617 5512 5623 5646
* 444 3144
* 568 1230
= 5649 4760
refl 5648
law 5651
subst 5650 3144 3727 3752 5652
* 5264 1
* 568 2454
= 5654 5655
spec 5641 1214 5642
spec 5656 212 5657
subst 5612 5648 5613 5653 5658
subst 5612 5613 5512 5647 5659
= 4392 2414
= 1841 1
+ 0 5234
spec 3 5234 1535
+ 0 1483
+ 0 1211
= 5666 2
refl 5665
law 5668
subst 5667 1483 5234 5531 5669
+ 1 1211
= 1841 5671
refl 1737
law 5673
subst 5672 608 0 3743 5674
subst 5662 5665 5663 5670 5675
subst 5662 5663 5234 5664 5676
refl 4360
law 5678
subst 5661 1737 5234 5677 5679
subst 5609 5610 5512 5660 5680
refl 4362
law 5682
subst 5608 4360 5512 5681 5683
subst 5574 5578 5575 5606 5684
subst 5574 5575 5512 5577 5685
refl 5571
law 5687
subst 5573 4362 5512 5686 5688
+ 1 4394
= 5510 5690
= 4917 1
= 3772 2
mul0 1186
law 5694
refl 4079
law 5696
subst 5693 1644 0 5695 5697
+ 1 1574
= 4917 5699
refl 4898
law 5701
subst 5700 1343 0 4088 5702
subst 5692 4079 853 5698 5703
subst 5692 853 0 3722 5704
refl 5203
law 5706
subst 5691 4898 0 5705 5707
subst 5511 5571 5515 5689 5708
subst 5511 5515 5512 5516 5709
subst 5511 5512 5231 5570 5710
+ 5510 127
= 3901 5712
+ 4913 4388
= 5714 1
= 1 5238
= 5238 1
+ 5222 0
add0 5222
law 5719
+ 5222 5225
+ 5234 5237
+ 5234 1
= 5722 5723
= 5237 1
+ 0 5224
+ 0 5236
= 5727 2
= 5236 1
= 5236 4874
refl 5224
law 5731
subst 5730 3147 0 3787 5732
subst 5729 1336 0 5589 5733
refl 5726
law 5735
subst 5728 5224 0 5734 5736
+ 1 5236
= 5237 5738
refl 5225
law 5740
subst 5739 3155 0 3761 5741
subst 5725 5726 853 5737 5742
subst 5725 853 0 3722 5743
refl 5721
law 5745
subst 5724 5225 0 5744 5746
+ 1 5237
= 5238 5748
= 5235 1
= 5235 5723
refl 5223
law 5752
subst 5751 608 0 3743 5753
subst 5750 5718 5222 5720 5754
refl 5226
law 5756
subst 5749 5223 5222 5755 5757
subst 5717 5721 5718 5747 5758
subst 5717 5718 5222 5720 5759
subst 5716 5226 5222 5760 5757
+ 5222 4356
+ 5234 4388
= 5763 5723
= 4388 1
+ 0 4355
+ 0 4387
= 5767 2
= 4387 1
* 5234 0
mul0 5234
law 5771
= 4387 3731
refl 4355
law 5774
subst 5773 1737 5234 5677 5775
subst 5769 5770 0 5772 5776
refl 5766
law 5778
subst 5768 4355 0 5777 5779
+ 1 4387
= 4388 5781
= 4386 1
= 4386 2414
refl 4354
law 5785
subst 5784 1746 0 5599 5786
subst 5783 621 0 3782 5787
refl 4356
law 5789
subst 5782 4354 0 5788 5790
subst 5765 5766 853 5780 5791
subst 5765 853 0 3722 5792
refl 5762
law 5794
subst 5764 4356 0 5793 5795
+ 1 4388
= 5714 5797
= 4913 1
= 4913 3747
* 1 1214
= 4327 5801
spec 66 1186 1535
spec 5802 448 5803
refl 4893
law 5805
subst 5800 1476 5222 5804 5806
subst 5799 5223 5718 5754 5807
subst 5799 5718 5222 5720 5808
refl 5201
law 5810
subst 5798 4893 5222 5809 5811
subst 5715 5762 5718 5796 5812
subst 5715 5718 5222 5720 5813
subst 5715 5222 5226 5761 5814
subst 5713 5201 5226 5815 1535
subst 5509 5203 5231 5711 5816
mp 5233 5508 5817
+ 5249 5
= 5819 42
+ 4402 4927
= 5821 1
= 1 5254
= 5254 1
+ 5216 0
add0 5216
law 5826
+ 5216 5218
+ 5251 5253
+ 5251 1
= 5829 5830
= 5253 1
+ 0 1548
+ 0 631
= 5834 2
refl 5833
law 5836
subst 5835 1548 0 4209 5837
+ 1 631
= 5253 5839
refl 5218
law 5841
subst 5840 1740 0 5559 5842
subst 5832 5833 853 5838 5843
subst 5832 853 0 3722 5844
refl 5828
law 5846
subst 5831 5218 0 5845 5847
+ 1 5253
= 5254 5849
= 5252 1
+ 0 5216
spec 3 5216 1535
+ 1 5251
= 5252 5854
refl 5217
law 5856
subst 5855 608 0 3743 5857
subst 5851 5852 5216 5853 5858
refl 5219
law 5860
subst 5850 5217 5216 5859 5861
subst 5824 5828 5825 5848 5862
subst 5824 5825 5216 5827 5863
subst 5823 5219 5216 5864 5861
+ 0 4909
+ 0 4927
= 5867 2
= 4927 1
+ 5216 608
+ 5251 608
= 5871 5830
refl 5870
law 5873
subst 5872 608 0 3743 5874
= 4927 3747
spec 5627 448 5628
refl 4909
law 5878
subst 5876 1353 5216 5877 5879
subst 5869 5870 5825 5875 5880
subst 5869 5825 5216 5827 5881
refl 5866
law 5883
subst 5868 4909 5216 5882 5884
+ 1 4927
= 5821 5886
= 4402 1
= 4402 5699
refl 4369
law 5890
subst 5889 621 0 3782 5891
subst 5888 4079 853 5698 5892
subst 5888 853 0 3722 5893
refl 5208
law 5895
subst 5887 4369 0 5894 5896
subst 5822 5866 5852 5885 5897
subst 5822 5852 5216 5853 5898
subst 5822 5216 5219 5865 5899
+ 5821 17
= 13 5901
+ 4398 4923
= 5903 1
= 1 5249
= 5249 1
+ 0 5212
spec 3 5212 1535
+ 0 5213
+ 0 5248
= 5910 2
= 5248 1
+ 5212 0
add0 5212
law 5914
+ 5247 1
= 5248 5916
refl 5213
law 5918
subst 5917 608 0 3743 5919
subst 5912 5913 5212 5915 5920
refl 5909
law 5922
subst 5911 5213 5212 5921 5923
+ 1 5248
= 5249 5925
= 5246 1
= 5246 5593
refl 5211
law 5929
subst 5928 620 0 3981 5930
subst 5927 5586 853 5592 5931
subst 5927 853 0 3722 5932
refl 5214
law 5934
subst 5926 5211 0 5933 5935
subst 5906 5909 5907 5924 5936
subst 5906 5907 5212 5908 5937
subst 5905 5214 5212 5938 5935
+ 5212 4905
+ 5247 4923
= 5941 5916
= 4923 1
= 4154 2
mul0 444
law 5945
refl 4128
law 5947
subst 5944 614 0 5946 5948
+ 1 576
= 4923 5950
refl 4905
law 5952
subst 5951 1343 0 4088 5953
subst 5943 4128 853 5949 5954
subst 5943 853 0 3722 5955
refl 5940
law 5957
subst 5942 4905 0 5956 5958
+ 1 4923
= 5903 5960
= 4398 1
= 4398 3747
spec 5802 212 5803
refl 4366
law 5965
subst 5963 1318 5212 5964 5966
subst 5962 5213 5913 5920 5967
subst 5962 5913 5212 5915 5968
refl 5206
law 5970
subst 5961 4366 5212 5969 5971
subst 5904 5940 5913 5959 5972
subst 5904 5913 5212 5915 5973
subst 5904 5212 5214 5939 5974
subst 5902 5206 5214 5975 1535
subst 5820 5208 5219 5900 5976
mp 5221 5818 5977
intro 5978
+ 4748 4923
+ 5980 5
+ 4751 4927
+ 5982 17
= 5981 5983
subst 5984 127 0 1535 5152
mp 5210 5979 5985
intro 5986
+ 4913 4786
+ 5988 112
+ 4917 4790
+ 5990 127
= 5989 5991
subst 5992 127 0 1535 5170
mp 5205 5987 5993
intro 5994
subst 4298 127 0 1535 5174
mp 3121 5995 5996
intro 5997
subst 4384 127 0 1535 5178
mp 4352 5998 5999
intro 6000
subst 2561 127 0 1535 5182
mp 1549 6001 6002
intro 6003
subst 3084 127 0 1535 5186
mp 2617 6004 6005
intro 6006
subst 4873 127 0 1535 5190
mp 4347 6007 6008
intro 6009
subst 3232 127 0 1535 5194
mp 3195 6010 6011
mp 1281 1535 6012
intro 6013
mp 746 5200 6014
intro 6015
dne 6016
mp 1281 1535 6017
intro 6018
mp 1030 4892 6019
intro 6020
dne 6021
intro 6022
imp 192 1195
imp 2579 6024
spec 384 568 1535
spec 6025 444 6026
mp 1191 6027 1535
mp 1210 6028 1535
mp 1822 6023 6029
mp 1281 1535 6030
intro 6031
= 717 1204
imp 6033 89
all 6034
imp 6035 89
imp 541 6036
= 1553 1216
imp 6038 89
all 6039
imp 6040 89
imp 541 6041
imp 6042 89
imp 6037 6043
imp 6044 89
imp 6045 89
imp 997 6046
imp 6047 89
+ 4353 1577
+ 6049 17
+ 4359 1583
+ 6051 112
= 6050 6052
+ 4366 1588
+ 6054 1
+ 4369 1592
+ 6056 5
= 6055 6057
= 631 0
+ 4385 1641
+ 6060 112
+ 4391 1648
+ 6062 127
= 6061 6063
+ 4398 1653
+ 6065 1
+ 4402 1657
+ 6067 17
= 6066 6068
imp 6069 1686
imp 6064 6070
imp 1635 6071
imp 1634 6072
imp 1632 6073
imp 6059 6074
imp 2569 6075
+ 4427 1743
+ 6077 127
+ 4433 1749
+ 6079 212
= 6078 6080
+ 4440 1754
+ 6082 1
+ 4444 1760
+ 6084 5
= 6083 6085
imp 6086 1786
imp 6081 6087
imp 375 6088
imp 1194 6089
imp 1736 6090
imp 2617 6091
imp 4347 6092
all 6093
+ 4471 1847
+ 6095 17
+ 4477 1853
+ 6097 244
= 6096 6098
+ 4484 1858
+ 6100 1
+ 4488 1863
+ 6102 5
= 6101 6103
imp 6104 1887
imp 6099 6105
imp 375 6106
imp 1840 6107
imp 1839 6108
imp 3084 6109
imp 4873 6110
all 6111
all 6112
+ 4516 1943
+ 6114 17
+ 4525 1949
+ 6116 112
= 6115 6117
+ 4533 1954
+ 6119 1
+ 4537 1959
+ 6121 5
= 6120 6122
imp 6123 1983
imp 6118 6124
imp 375 6125
imp 438 6126
imp 1935 6127
imp 1546 6128
imp 1545 6129
all 6130
all 6131
all 6132
= 1497 0
imp 1596 739
* 3383 1186
= 1598 6136
imp 6137 89
all 6138
imp 6139 89
imp 1596 6140
imp 6141 3317
imp 6142 89
imp 6143 89
imp 6135 6144
imp 6145 89
* 2035 1187
+ 6147 2044
+ 4566 6148
+ 6149 17
* 2038 1187
+ 6151 2036
+ 4575 6152
+ 6153 112
= 6150 6154
* 1800 1187
+ 6156 629
+ 6157 2051
+ 6158 1
+ 1544 2152
+ 6160 2056
+ 6161 5
= 6159 6162
imp 6163 2080
imp 6155 6164
imp 375 6165
imp 438 6166
imp 6146 6167
imp 6134 6168
imp 2588 6169
all 6170
all 6171
all 6172
all 6173
imp 1694 739
= 1698 3365
imp 6176 89
all 6177
imp 6178 89
imp 1694 6179
imp 6180 3376
imp 6181 89
imp 6182 89
imp 6175 6183
imp 6184 89
+ 1910 1844
* 2133 212
+ 6187 2142
+ 6186 6188
+ 6189 17
* 1902 1214
+ 608 6191
* 2136 212
+ 6193 2134
+ 6192 6194
+ 6195 112
= 6190 6196
+ 2231 629
+ 1707 1844
+ 6198 6199
+ 6200 1
+ 621 2251
+ 608 1700
+ 6202 6203
+ 6204 5
= 6201 6205
imp 6206 2179
imp 6197 6207
imp 375 6208
imp 438 6209
imp 6185 6210
imp 1194 6211
imp 3194 6212
all 6213
all 6214
all 6215
all 6216
all 6217
+ 2007 613
+ 2098 608
* 6220 212
+ 3362 2105
* 6222 127
+ 6221 6223
+ 6219 6224
+ 6225 17
+ 608 5453
* 6222 212
* 6220 127
+ 6228 6229
+ 6227 6230
+ 6231 112
= 6226 6232
+ 2021 629
+ 1808 613
+ 6234 6235
+ 6236 1
+ 621 4674
+ 608 3566
+ 6238 6239
+ 6240 5
= 6237 6241
imp 6242 2276
imp 6233 6243
imp 375 6244
imp 438 6245
imp 3438 6246
imp 1194 6247
imp 1547 6248
all 6249
all 6250
all 6251
all 6252
all 6253
all 6254
* 2097 448
+ 6256 613
* 2197 1902
+ 6258 608
* 6259 212
+ 5428 2205
* 6261 127
+ 6260 6262
+ 6257 6263
+ 6264 17
+ 1343 2233
* 6261 212
* 6259 127
+ 6267 6268
+ 6266 6269
+ 6270 112
= 6265 6271
+ 2119 629
* 1902 448
+ 6274 613
+ 6273 6275
+ 6276 1
* 2097 127
+ 621 6278
* 1902 244
+ 1343 6280
+ 6279 6281
+ 6282 5
= 6277 6283
imp 6284 2357
imp 6272 6285
imp 375 6286
imp 438 6287
imp 3493 6288
imp 1194 6289
imp 1193 6290
all 6291
all 6292
all 6293
all 6294
all 6295
all 6296
all 6297
+ 2198 613
+ 6299 3563
+ 6300 17
+ 1343 2323
+ 6302 3570
+ 6303 112
= 6301 6304
+ 2219 629
+ 6306 1354
+ 6307 1
* 2197 127
+ 621 6309
+ 6310 1359
+ 6311 5
= 6308 6312
imp 6313 3601
imp 6305 6314
imp 375 6315
imp 438 6316
imp 3555 6317
imp 1194 6318
imp 1193 6319
all 6320
all 6321
all 6322
all 6323
all 6324
all 6325
all 6326
all 6327
spec 3690 1186 3691
spec 6328 568 6329
spec 6298 0 6330
spec 6255 244 6331
spec 6218 212 6332
spec 6174 0 6333
spec 6133 112 6334
spec 6113 17 6335
spec 6094 5 6336
spec 6076 1 6337
mp 1547 6338 1535
mp 1549 6339 1535
mp 1570 6340 1535
mp 438 6341 1535
mp 375 6342 1535
mp 6053 6343 1535
mp 6058 6344 1535
intro 6345
+ 4748 1653
+ 6347 5
+ 4751 1657
+ 6349 17
= 6348 6350
+ 4755 2397
+ 6352 5
+ 4759 2401
+ 6354 17
= 6353 6355
+ 4755 2406
+ 6357 5
+ 4759 2410
+ 6359 17
= 6358 6360
subst 6361 444 0 1535 4779
subst 6356 448 0 1535 6362
subst 6351 127 0 1535 6363
mp 6058 6346 6364
intro 6365
+ 4385 2432
+ 6367 112
+ 4391 2436
+ 6369 127
= 6368 6370
+ 4794 2442
+ 6372 112
+ 4799 2447
+ 6374 127
= 6373 6375
+ 4805 2457
+ 6377 112
+ 4813 2463
+ 6379 127
= 6378 6380
subst 6381 444 0 1535 4827
subst 6376 448 0 1535 6382
subst 6371 127 0 1535 6383
mp 6053 6366 6384
intro 6385
subst 2527 444 0 1535 4833
subst 2516 448 0 1535 6387
subst 2499 127 0 1535 6388
mp 1570 6386 6389
intro 6390
= 717 1601
imp 6392 89
all 6393
imp 6394 89
imp 541 6395
= 1609 1697
imp 6397 89
all 6398
imp 6399 89
imp 541 6400
imp 6401 89
imp 6396 6402
imp 6403 89
imp 6404 89
imp 997 6405
imp 6406 89
= 1673 1697
imp 6408 89
all 6409
imp 6410 89
imp 192 6411
imp 6412 89
imp 6396 6413
imp 6414 89
imp 6415 89
imp 716 6416
imp 6417 89
subst 6418 444 0 1535 4855
subst 6407 448 0 1535 6419
subst 6407 127 0 1535 6420
mp 6048 6391 6421
intro 6422
subst 2562 444 0 1535 4861
subst 2562 448 0 1535 6424
subst 2561 127 0 1535 6425
mp 1549 6423 6426
intro 6427
subst 2571 444 0 1535 4867
subst 2570 448 0 1535 6429
subst 2569 127 0 1535 6430
mp 1547 6428 6431
intro 6432
subst 2579 444 0 1535 4876
subst 2578 448 0 1535 6434
subst 2578 127 0 1535 6435
mp 1546 6433 6436
intro 6437
subst 3232 444 0 1535 4882
subst 3232 448 0 1535 6439
subst 3232 127 0 1535 6440
mp 3195 6438 6441
intro 6442
mp 562 6443 2604
intro 6444
mp 739 6445 2613
mp 1281 1535 6446
intro 6447
+ 4893 2631
+ 6449 17
+ 4898 2636
+ 6451 112
= 6450 6452
+ 4904 2641
+ 6454 1
+ 4908 2645
+ 6456 5
= 6455 6457
= 621 0
+ 4913 2661
+ 6460 112
+ 4917 2665
+ 6462 127
= 6461 6463
+ 4922 1334
+ 6465 1
+ 4926 1338
+ 6467 17
= 6466 6468
imp 6469 1686
imp 6464 6470
imp 1635 6471
imp 1634 6472
imp 2659 6473
imp 6459 6474
imp 3084 6475
+ 4937 2702
+ 6477 127
+ 4942 2706
+ 6479 212
= 6478 6480
+ 4948 2713
+ 6482 1
+ 4952 2717
+ 6484 5
= 6483 6485
imp 6486 1786
imp 6481 6487
imp 375 6488
imp 1194 6489
imp 2700 6490
imp 1547 6491
imp 1546 6492
all 6493
+ 4964 2749
+ 6495 17
+ 4969 2753
+ 6497 244
= 6496 6498
+ 4975 2760
+ 6500 1
+ 4979 2764
+ 6502 5
= 6501 6503
imp 6504 1887
imp 6499 6505
imp 375 6506
imp 1840 6507
imp 2747 6508
imp 2569 6509
imp 2578 6510
all 6511
all 6512
+ 4992 2797
+ 6514 17
+ 4997 2801
+ 6516 112
= 6515 6517
+ 5003 2808
+ 6519 1
+ 5007 2812
+ 6521 5
= 6520 6522
imp 6523 1983
imp 6518 6524
imp 375 6525
imp 438 6526
imp 2795 6527
imp 4347 6528
imp 3195 6529
all 6530
all 6531
all 6532
+ 5022 2842
+ 6534 17
+ 5026 2845
+ 6536 112
= 6535 6537
+ 2899 2851
+ 6539 1
+ 2895 2855
+ 6541 5
= 6540 6542
imp 6543 2080
imp 6538 6544
imp 375 6545
imp 438 6546
imp 2841 6547
imp 2618 6548
imp 3232 6549
all 6550
all 6551
all 6552
all 6553
= 2874 1798
imp 6555 89
all 6556
imp 6557 89
imp 746 6558
imp 6559 89
imp 5412 6560
imp 6561 89
imp 6562 89
imp 740 6563
imp 6564 89
+ 4502 608
+ 6566 6188
+ 6567 17
+ 1940 1910
+ 6569 6194
+ 6570 112
= 6568 6571
* 1699 1202
+ 6573 608
+ 6198 6574
+ 6575 1
+ 1940 1707
+ 6202 6577
+ 6578 5
= 6576 6579
imp 6580 2179
imp 6572 6581
imp 375 6582
imp 438 6583
imp 6565 6584
imp 1194 6585
imp 3270 6586
all 6587
all 6588
all 6589
all 6590
all 6591
= 2501 0
= 2920 1900
imp 6594 89
all 6595
imp 6596 89
imp 746 6597
imp 6598 89
imp 3427 6599
imp 6600 89
imp 6601 89
imp 1228 6602
imp 6603 89
+ 4552 613
+ 6605 6224
+ 6606 17
+ 2037 5453
+ 6608 6230
+ 6609 112
= 6607 6610
* 1800 1599
+ 6612 613
+ 6234 6613
+ 6614 1
+ 2037 3566
+ 6238 6616
+ 6617 5
= 6615 6618
imp 6619 2276
imp 6611 6620
imp 375 6621
imp 438 6622
imp 6604 6623
imp 1194 6624
imp 6593 6625
all 6626
all 6627
all 6628
all 6629
all 6630
all 6631
spec 6298 448 6330
spec 6632 0 6633
spec 6592 0 6634
spec 6554 127 6635
spec 6533 112 6636
spec 6513 17 6637
spec 6494 5 6638
spec 6476 1 6639
mp 2617 6640 1535
mp 2618 6641 1535
mp 2628 6642 1535
mp 438 6643 1535
mp 375 6644 1535
mp 6453 6645 1535
mp 6458 6646 1535
intro 6647
+ 5138 1334
+ 6649 5
+ 5141 1338
+ 6651 17
= 6650 6652
+ 4755 3020
+ 6654 5
+ 4759 3023
+ 6656 17
= 6655 6657
subst 6658 244 0 1535 6362
subst 6653 212 0 1535 6659
mp 6458 6648 6660
intro 6661
+ 4913 3031
+ 6663 112
+ 4917 3034
+ 6665 127
= 6664 6666
+ 5163 2442
+ 6668 112
+ 5166 2447
+ 6670 127
= 6669 6671
subst 6672 244 0 1535 6382
subst 6667 212 0 1535 6673
mp 6453 6662 6674
intro 6675
subst 3070 244 0 1535 6387
subst 3058 212 0 1535 6677
mp 2628 6676 6678
intro 6679
subst 6407 244 0 1535 6419
subst 6407 212 0 1535 6681
mp 6048 6680 6682
intro 6683
subst 2562 244 0 1535 6424
subst 3079 212 0 1535 6685
mp 2618 6684 6686
intro 6687
subst 2598 244 0 1535 6429
subst 3084 212 0 1535 6689
mp 2617 6688 6690
intro 6691
subst 2578 244 0 1535 6434
subst 2578 212 0 1535 6693
mp 1546 6692 6694
intro 6695
subst 3232 244 0 1535 6439
subst 3232 212 0 1535 6697
mp 3195 6696 6698
intro 6699
mp 590 6700 3102
mp 1281 1535 6701
intro 6702
+ 4893 1577
+ 6704 17
+ 4898 1583
+ 6706 112
= 6705 6707
+ 4366 2641
+ 6709 1
+ 4369 2645
+ 6711 5
= 6710 6712
= 1609 1723
imp 6714 89
all 6715
imp 6716 89
imp 541 6717
imp 6718 89
imp 4287 6719
imp 6720 89
imp 6721 89
imp 997 6722
imp 6723 89
+ 4913 1641
+ 6725 112
+ 4917 1648
+ 6727 127
= 6726 6728
+ 4398 1334
+ 6730 1
+ 4402 1338
+ 6732 17
= 6731 6733
imp 6734 1686
imp 6729 6735
imp 1635 6736
imp 1634 6737
imp 6724 6738
imp 6059 6739
imp 3084 6740
= 717 1726
imp 6742 89
all 6743
imp 6744 89
imp 541 6745
= 1709 1826
imp 6747 89
all 6748
imp 6749 89
imp 541 6750
imp 6751 89
imp 6746 6752
imp 6753 89
imp 6754 89
imp 997 6755
imp 6756 89
+ 4937 1743
+ 6758 127
+ 4942 1749
+ 6760 212
= 6759 6761
+ 4440 2713
+ 6763 1
+ 4444 2717
+ 6765 5
= 6764 6766
imp 6767 1786
imp 6762 6768
imp 375 6769
imp 1194 6770
imp 6757 6771
imp 2617 6772
imp 1546 6773
all 6774
= 717 1829
imp 6776 89
all 6777
imp 6778 89
imp 541 6779
= 1810 1200
imp 6781 89
all 6782
imp 6783 89
imp 541 6784
imp 6785 89
imp 6780 6786
imp 6787 89
imp 6788 89
imp 997 6789
imp 6790 89
+ 4964 1847
+ 6792 17
+ 4969 1853
+ 6794 244
= 6793 6795
+ 4484 2760
+ 6797 1
+ 4488 2764
+ 6799 5
= 6798 6800
imp 6801 1887
imp 6796 6802
imp 375 6803
imp 1840 6804
imp 6791 6805
imp 3084 6806
imp 2578 6807
all 6808
all 6809
= 717 1925
imp 6811 89
all 6812
imp 6813 89
imp 541 6814
= 1912 1216
imp 6816 89
all 6817
imp 6818 89
imp 541 6819
imp 6820 89
imp 6815 6821
imp 6822 89
imp 6823 89
imp 997 6824
imp 6825 89
+ 4992 1943
+ 6827 17
+ 4997 1949
+ 6829 112
= 6828 6830
+ 4533 2808
+ 6832 1
+ 4537 2812
+ 6834 5
= 6833 6835
imp 6836 1983
imp 6831 6837
imp 375 6838
imp 438 6839
imp 6826 6840
imp 1546 6841
imp 3195 6842
all 6843
all 6844
all 6845
= 717 6136
imp 6847 89
all 6848
imp 6849 89
imp 541 6850
imp 6851 2836
imp 6852 89
imp 6853 89
imp 740 6854
imp 6855 89
+ 5022 6148
+ 6857 17
+ 5026 6152
+ 6859 112
= 6858 6860
+ 6157 2851
+ 6862 1
+ 6160 2855
+ 6864 5
= 6863 6865
imp 6866 2080
imp 6861 6867
imp 375 6868
imp 438 6869
imp 6856 6870
imp 6134 6871
imp 3232 6872
all 6873
all 6874
all 6875
all 6876
spec 6592 212 6634
spec 6877 0 6878
spec 6846 112 6879
spec 6810 17 6880
spec 6775 5 6881
spec 6741 1 6882
mp 2617 6883 1535
mp 1549 6884 1535
mp 3121 6885 1535
mp 438 6886 1535
mp 375 6887 1535
mp 6708 6888 1535
mp 6713 6889 1535
intro 6890
+ 4748 1334
+ 6892 5
+ 4751 1338
+ 6894 17
= 6893 6895
subst 6896 127 0 1535 6659
mp 6713 6891 6897
intro 6898
+ 4913 2432
+ 6900 112
+ 4917 2436
+ 6902 127
= 6901 6903
subst 6904 127 0 1535 6673
mp 6708 6899 6905
intro 6906
subst 4298 127 0 1535 6677
mp 3121 6907 6908
intro 6909
subst 6407 127 0 1535 6681
mp 6048 6910 6911
intro 6912
subst 2561 127 0 1535 6685
mp 1549 6913 6914
intro 6915
subst 3084 127 0 1535 6689
mp 2617 6916 6917
intro 6918
subst 2578 127 0 1535 6693
mp 1546 6919 6920
intro 6921
subst 3232 127 0 1535 6697
mp 3195 6922 6923
mp 1281 1535 6924
intro 6925
mp 746 6703 6926
intro 6927
dne 6928
mp 1281 1535 6929
intro 6930
mp 1030 6448 6931
intro 6932
dne 6933
mp 1281 1535 6934
intro 6935
mp 1210 6032 6936
intro 6937
dne 6938
mp 1281 1535 6939
intro 6940
mp 1196 4346 6941
intro 6942
dne 6943
intro 6944
intro 6945
intro 6946
intro 6947
intro 6948
intro 6949
intro 6950
intro 6951
intro 6952
intro 6953
gen 6954
gen 6955
gen 6956
gen 6957
gen 6958
gen 6959
gen 6960
gen 6961
gen 6962
gen 6963
gen 6964
gen 6965
gen 6966
mp 1531 1542 6967
intro 6968
+ 681 1192
* 568 6970
* 6971 6970
+ 6972 1
* 569 212
+ 445 6974
* 51 6975
* 6976 6975
= 6973 6977
imp 6978 89
all 6979
imp 6980 89
+ 635 637
+ 6982 5
= 2 6983
* 445 127
+ 609 6985
+ 6986 17
= 6987 440
+ 6975 112
= 6989 979
+ 6970 17
= 2 6991
+ 1344 1353
* 1187 6993
* 6994 6993
+ 6995 1
* 1333 244
+ 569 6997
* 51 6998
* 6999 6998
= 6996 7000
imp 7001 89
all 7002
imp 7003 89
* 1187 112
* 7005 112
= 503 7006
imp 7007 89
all 7008
imp 7009 89
imp 1662 7010
* 5637 5
+ 7012 1
= 7013 1675
imp 7014 89
all 7015
imp 7016 89
imp 192 7017
imp 7018 89
imp 7011 7019
imp 7020 89
imp 7021 89
imp 1663 7022
imp 7023 89
imp 7004 7024
imp 6992 7025
imp 6990 7026
imp 1635 7027
imp 1634 7028
+ 6998 127
= 7030 972
+ 6993 5
= 2 7032
+ 1489 1190
* 1186 7034
* 7035 7034
+ 7036 1
* 2712 448
+ 1333 7038
* 51 7039
* 7040 7039
= 7037 7041
imp 7042 89
all 7043
imp 7044 89
= 1765 1364
imp 7046 89
all 7047
imp 7048 89
imp 746 7049
= 1372 594
imp 7051 89
all 7052
imp 7053 89
imp 192 7054
imp 7055 89
imp 7050 7056
imp 7057 89
imp 7058 89
imp 1764 7059
imp 7060 89
imp 7045 7061
imp 7033 7062
imp 7031 7063
imp 375 7064
imp 1194 7065
all 7066
+ 7039 17
+ 0 244
= 7068 7069
+ 7034 5
= 2 7071
+ 1759 2580
* 1214 7073
* 7074 7073
+ 7075 1
* 2759 444
+ 2712 7077
* 51 7078
* 7079 7078
= 7076 7080
imp 7081 89
all 7082
imp 7083 89
* 1214 17
* 7085 17
= 243 7086
imp 7087 89
all 7088
imp 7089 89
imp 239 7090
* 1214 5
* 7092 5
+ 7093 1
= 7094 450
imp 7095 89
all 7096
imp 7097 89
imp 192 7098
imp 7099 89
imp 7091 7100
imp 7101 89
imp 7102 89
imp 240 7103
imp 7104 89
imp 7084 7105
imp 7072 7106
imp 7070 7107
imp 375 7108
imp 1840 7109
all 7110
all 7111
+ 7078 17
= 7113 440
+ 7073 5
= 2 7115
+ 1479 1188
* 1202 7117
* 7118 7117
+ 7119 1
* 2807 568
+ 2759 7121
* 51 7122
* 7123 7122
= 7120 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 1281
imp 7116 7129
imp 7114 7130
imp 375 7131
imp 438 7132
all 7133
all 7134
all 7135
+ 7122 17
= 7137 440
+ 7117 5
= 128 7139
+ 1203 5008
* 1599 7141
* 7142 7141
+ 7143 1
* 2850 1187
+ 2807 7145
* 51 7146
* 7147 7146
= 7144 7148
imp 7149 89
all 7150
imp 7151 89
* 1599 17
* 7153 17
= 243 7154
imp 7155 89
all 7156
imp 7157 89
imp 239 7158
= 1673 256
imp 7160 89
all 7161
imp 7162 89
imp 192 7163
imp 7164 89
imp 7159 7165
imp 7166 89
imp 7167 89
imp 240 7168
imp 7169 89
imp 7152 7170
imp 7140 7171
imp 7138 7172
imp 375 7173
imp 438 7174
all 7175
all 7176
all 7177
all 7178
+ 7146 17
= 7180 440
* 3503 244
+ 7182 1
* 6573 1186
+ 2850 7184
* 51 7185
* 7186 7185
= 7183 7187
imp 7188 89
all 7189
imp 7190 89
= 243 1767
imp 7192 89
all 7193
imp 7194 89
imp 239 7195
= 1775 256
imp 7197 89
all 7198
imp 7199 89
imp 192 7200
imp 7201 89
imp 7196 7202
imp 7203 89
imp 7204 89
imp 240 7205
imp 7206 89
imp 7191 7207
imp 443 7208
imp 7181 7209
imp 375 7210
imp 438 7211
all 7212
all 7213
all 7214
all 7215
all 7216
* 3566 244
+ 7218 1
= 7219 450
imp 7220 89
all 7221
imp 7222 89
= 1876 256
imp 7224 89
all 7225
imp 7226 89
imp 192 7227
imp 7228 89
imp 1873 7229
imp 7230 89
imp 7231 89
imp 240 7232
imp 7233 89
imp 7223 7234
imp 443 7235
imp 441 7236
imp 375 7237
imp 438 7238
all 7239
all 7240
all 7241
all 7242
all 7243
all 7244
spec 487 444 1535
spec 7245 6986 7246
spec 7217 6982 7247
spec 7179 0 7248
spec 7136 112 7249
spec 7112 17 7250
spec 7067 5 7251
spec 7029 1 7252
mp 438 7253 1535
mp 375 7254 1535
= 6989 3707
* 4399 0
* 4403 212
+ 7257 7258
+ 615 7259
= 7260 1
+ 0 1454
+ 0 7259
= 7263 2
= 7259 1
+ 0 1414
+ 0 7258
= 7267 2
= 7258 1
spec 49 127 1535
= 7258 2419
= 4403 1
+ 0 613
+ 0 1343
= 7274 2
spec 49 244 1535
refl 7273
law 7277
subst 7275 613 0 7276 7278
+ 1 1343
= 4403 7280
refl 1413
law 7282
subst 7281 614 0 5946 7283
subst 7272 7273 853 7279 7284
subst 7272 853 0 3722 7285
refl 1414
law 7287
subst 7271 1413 0 7286 7288
subst 7269 629 0 7270 7289
refl 7266
law 7291
subst 7268 1414 0 7290 7292
+ 1 7258
= 7259 7294
= 7257 1
* 244 444
* 7297 0
mul0 7297
law 7299
= 7257 3731
= 4399 1
+ 0 7297
spec 3 7297 1535
+ 0 445
+ 0 569
= 7306 2
spec 5627 244 5628
refl 7305
law 7309
subst 7307 445 7297 7308 7310
+ 1 569
= 4399 7312
refl 1415
law 7314
subst 7313 608 0 3743 7315
subst 7302 7305 7303 7311 7316
subst 7302 7303 7297 7304 7317
refl 1416
law 7319
subst 7301 1415 7297 7318 7320
subst 7296 7298 0 7300 7321
refl 1454
law 7323
subst 7295 1416 0 7322 7324
subst 7265 7266 853 7293 7325
subst 7265 853 0 3722 7326
refl 7262
law 7328
subst 7264 1454 0 7327 7329
+ 1 7259
= 7260 7331
= 615 1
= 615 4133
refl 759
law 7335
subst 7334 621 0 3782 7336
subst 7333 4127 853 4132 7337
subst 7333 853 0 3722 7338
refl 1455
law 7340
subst 7332 759 0 7339 7341
subst 7261 7262 853 7330 7342
subst 7261 853 0 3722 7343
+ 7260 127
= 3901 7345
* 4403 0
* 4399 212
+ 7347 7348
+ 611 7349
= 7350 1
* 127 7297
* 212 448
+ 7352 7353
= 1 6975
= 6975 1
+ 7353 7352
+ 7297 1
+ 1 7297
= 7358 7359
spec 15 7353 1535
spec 7360 7352 7361
+ 7353 6985
+ 7297 6974
= 7364 7358
= 6974 1
* 7297 127
* 3132 212
= 7368 1
* 127 444
* 244 7370
* 448 4018
= 7372 1
* 127 244
* 7374 444
* 7353 1
* 448 1
* 212 7377
= 7376 7378
* 252 1
* 244 59
= 7380 7381
all 7382
spec 86 127 1535
spec 7383 244 7384
spec 7379 444 7385
* 416 444
* 609 568
= 7388 4874
= 7377 2405
spec 66 244 1535
spec 7390 127 7391
refl 7387
law 7393
subst 7389 416 7374 7392 7394
= 1 7388
* 609 1
* 212 1
* 448 7398
= 7397 7399
* 462 1
* 444 59
= 7401 7402
all 7403
spec 86 244 1535
spec 7404 127 7405
spec 7400 444 7406
subst 7396 7387 7371 7407 7394
subst 7373 7387 7375 7395 7408
subst 7373 7375 7352 7386 7409
* 444 127
* 244 7411
* 448 596
= 7413 7377
spec 5627 127 5628
refl 7412
law 7416
subst 7414 7411 7370 7415 7417
* 3132 1
* 448 4760
= 7419 7420
spec 7404 444 7405
spec 7421 127 7422
subst 7369 7412 7371 7418 7423
subst 7369 7371 7352 7410 7424
= 6974 2419
refl 6985
law 7427
subst 7426 445 7297 7308 7428
subst 7366 7367 7352 7425 7429
refl 7363
law 7431
subst 7365 6985 7352 7430 7432
+ 1 6974
= 6975 7434
= 2597 2409
spec 66 448 1535
spec 7436 212 7437
refl 6986
law 7439
subst 7435 609 7353 7438 7440
subst 7356 7363 7357 7433 7441
subst 7356 7357 7354 7362 7442
subst 7355 6986 7354 7443 7440
+ 7353 1451
+ 7297 7349
= 7446 7358
= 7349 1
+ 0 7352
spec 3 7352 1535
+ 0 1420
+ 0 7348
= 7452 2
= 7348 1
= 7348 2419
refl 1420
law 7456
subst 7455 1415 7297 7318 7457
subst 7454 7367 7352 7425 7458
refl 7451
law 7460
subst 7453 1420 7352 7459 7461
+ 1 7348
= 7349 7463
= 7347 1
= 7347 3731
refl 1421
law 7467
subst 7466 1413 0 7286 7468
subst 7465 608 0 3743 7469
refl 1451
law 7471
subst 7464 1421 0 7470 7472
subst 7448 7451 7449 7462 7473
subst 7448 7449 7352 7450 7474
refl 7445
law 7476
subst 7447 1451 7352 7475 7477
+ 1 7349
= 7350 7479
= 611 1
+ 7353 0
add0 7353
law 7483
+ 7353 608
+ 7297 608
= 7486 7358
refl 7485
law 7488
subst 7487 608 0 3743 7489
= 611 3747
refl 763
law 7492
subst 7491 609 7353 7438 7493
subst 7481 7485 7482 7490 7494
subst 7481 7482 7353 7484 7495
refl 1452
law 7497
subst 7480 763 7353 7496 7498
subst 7351 7445 7357 7478 7499
subst 7351 7357 7354 7362 7500
subst 7351 7354 6986 7444 7501
subst 7346 1452 6986 7502 1535
subst 7256 1455 0 7344 7503
mp 6988 7255 7504
= 401 42
+ 608 681
+ 1192 608
+ 7507 7508
= 7509 1
* 127 448
* 212 244
+ 7511 7512
= 1 6970
= 6970 1
+ 7511 637
+ 5616 1192
+ 5616 1
= 7517 7518
spec 7390 212 7391
refl 7516
law 7521
subst 7519 637 7512 7520 7522
+ 1 1192
= 6970 7524
spec 7436 127 7437
refl 6982
law 7527
subst 7525 635 7511 7526 7528
subst 7515 7516 7513 7523 7529
subst 7514 6982 7513 7530 7528
+ 7511 769
+ 5616 7508
= 7533 7518
= 7508 1
+ 7512 0
add0 7512
law 7537
+ 7512 608
* 244 448
+ 7540 608
+ 7540 1
= 7541 7542
refl 7539
law 7544
subst 7543 608 0 3743 7545
= 7508 3747
refl 769
law 7548
subst 7547 637 7512 7520 7549
subst 7535 7539 7536 7546 7550
subst 7535 7536 7512 7538 7551
refl 7532
law 7553
subst 7534 769 7512 7552 7554
+ 1 7508
= 7509 7556
= 7507 1
+ 0 7511
spec 3 7511 1535
+ 0 635
+ 0 681
= 7562 2
refl 7561
law 7564
subst 7563 635 7511 7526 7565
+ 1 681
= 7507 7567
refl 768
law 7569
subst 7568 608 0 3743 7570
subst 7558 7561 7559 7566 7571
subst 7558 7559 7511 7560 7572
refl 770
law 7574
subst 7557 768 7511 7573 7575
subst 7510 7532 7513 7555 7576
subst 7510 7513 6982 7531 7577
+ 7509 17
= 13 7579
+ 614 621
+ 613 620
+ 7581 7582
= 7583 1
+ 0 773
+ 0 7582
= 7586 2
= 7582 1
= 4127 2
mul0 244
law 7590
refl 5834
law 7592
subst 7589 631 0 7591 7593
+ 1 620
= 7582 7595
refl 773
law 7597
subst 7596 621 0 3782 7598
subst 7588 5834 853 7594 7599
subst 7588 853 0 3722 7600
refl 7585
law 7602
subst 7587 773 0 7601 7603
+ 1 7582
= 7583 7605
= 7581 1
+ 0 629
+ 0 621
= 7609 2
refl 7608
law 7611
subst 7610 629 0 7270 7612
+ 1 621
= 7581 7614
refl 772
law 7616
subst 7615 620 0 3981 7617
subst 7607 7608 853 7613 7618
subst 7607 853 0 3722 7619
refl 774
law 7621
subst 7606 772 0 7620 7622
subst 7584 7585 853 7604 7623
subst 7584 853 0 3722 7624
subst 7580 774 0 7625 1535
subst 7506 770 6982 7578 7626
mp 6984 7505 7627
* 1333 444
+ 7629 1
= 7630 1723
imp 7631 89
all 7632
imp 7633 89
= 7013 450
imp 7635 89
all 7636
imp 7637 89
+ 649 1353
* 1187 7639
* 7640 7639
+ 7641 1
* 1333 5
+ 569 7643
* 51 7644
* 7645 7644
= 7642 7646
imp 7647 89
all 7648
imp 7649 89
imp 7638 7650
imp 7634 7651
* 2712 568
+ 7653 1
= 7654 1826
imp 7655 89
all 7656
imp 7657 89
= 1372 509
imp 7659 89
all 7660
imp 7661 89
+ 5637 642
* 1186 7663
* 7664 7663
+ 7665 1
* 1187 17
* 2712 5
+ 7667 7668
* 51 7669
* 7670 7669
= 7666 7671
imp 7672 89
all 7673
imp 7674 89
imp 7662 7675
imp 7658 7676
all 7677
* 1214 112
* 7679 112
+ 7680 1
= 7681 1200
imp 7682 89
all 7683
imp 7684 89
= 7094 509
imp 7686 89
all 7687
imp 7688 89
+ 1370 437
* 1214 7690
* 7691 7690
+ 7692 1
* 7679 5
+ 1363 7694
* 51 7695
* 7696 7695
= 7693 7697
imp 7698 89
all 7699
imp 7700 89
imp 7689 7701
imp 7685 7702
all 7703
all 7704
* 1202 112
* 7706 112
+ 7707 1
= 7708 256
imp 7709 89
all 7710
imp 7711 89
= 1270 509
imp 7713 89
all 7714
imp 7715 89
* 1202 490
* 7717 490
+ 7718 1
* 7706 5
+ 146 7720
* 51 7721
* 7722 7721
= 7719 7723
imp 7724 89
all 7725
imp 7726 89
imp 7716 7727
imp 7712 7728
all 7729
all 7730
all 7731
spec 1449 444 1535
spec 7732 448 7733
spec 7705 244 7734
spec 7678 212 7735
spec 7652 127 7736
* 1337 0
= 717 7738
imp 7739 89
all 7740
imp 7741 89
imp 541 7742
= 7013 1723
imp 7744 89
all 7745
imp 7746 89
imp 192 7747
imp 7748 89
imp 7743 7749
imp 7750 89
imp 7751 89
imp 716 7752
imp 7753 89
imp 7754 7747
* 1644 0
= 717 7756
imp 7757 89
all 7758
imp 7759 89
imp 541 7760
imp 192 7662
imp 7762 89
imp 7761 7763
imp 7764 89
imp 7765 89
imp 716 7766
imp 7767 89
imp 7768 7662
all 7769
spec 737 444 1535
spec 7770 448 7771
spec 7755 244 7772
mp 1037 7773 1535
mp 907 7737 7774
imp 192 7638
imp 7776 89
imp 7743 7777
imp 7778 89
imp 7779 89
imp 716 7780
imp 7781 89
imp 7782 7638
spec 7770 212 7771
spec 7783 127 7784
mp 758 7785 1535
mp 751 7775 7786
mp 6981 7628 7787
intro 7788
intro 7789
intro 7790
intro 7791
intro 7792
intro 7793
gen 7794
gen 7795
gen 7796
gen 7797
gen 7798
gen 7799
gen 7800
gen 7801
gen 7802
mp 1475 6969 7803
intro 7804
* 256 316
* 214 509
+ 7806 7807
+ 516 7808
+ 7809 1
+ 521 7808
= 7810 7811
imp 7812 89
all 7813
imp 7814 89
+ 276 1633
* 244 7816
* 7817 7816
+ 7818 5
+ 7819 1
* 416 17
+ 213 7821
* 51 7822
* 7823 7822
+ 7824 5
= 7820 7825
imp 7826 89
all 7827
imp 7828 89
+ 7818 1
= 7830 7824
imp 7831 89
all 7832
imp 7833 89
imp 7829 7834
* 270 1
* 242 7836
* 216 2505
+ 7837 7838
* 244 112
+ 7840 289
* 448 7841
* 7842 7841
+ 7843 5
+ 7844 1
= 7845 18
imp 7846 89
all 7847
imp 7848 89
+ 7843 1
= 7850 17
imp 7851 89
all 7852
imp 7853 89
imp 7849 7854
all 7855
* 146 1
+ 148 7857
* 51 7858
* 7859 7858
* 112 1
+ 7861 69
* 127 7862
* 7863 7862
spec 166 7864 1535
spec 7856 7860 7865
spec 7835 7839 7866
+ 7807 7806
+ 7868 516
+ 7869 1
= 7870 7811
imp 7871 89
all 7872
imp 7873 89
= 7810 7869
imp 7875 89
all 7876
imp 7877 89
* 1675 246
* 417 242
+ 7879 7880
+ 7818 7881
+ 7882 1
+ 7880 7879
+ 7884 7818
= 7883 7885
imp 7886 89
all 7887
imp 7888 89
+ 7885 1
= 7890 5
imp 7891 89
all 7892
imp 7893 89
= 7883 5
imp 7895 89
all 7896
imp 7897 89
imp 7894 7898
imp 7889 7899
+ 7860 7839
* 594 884
* 877 256
+ 7902 7903
+ 7843 7904
+ 7905 1
= 7906 17
imp 7907 89
all 7908
imp 7909 89
= 7906 5
imp 7911 89
all 7912
imp 7913 89
imp 108 7914
imp 7910 7915
all 7916
+ 7838 7837
+ 7918 7864
+ 7864 7839
spec 125 7920 1535
spec 7917 7919 7921
spec 7900 7901 7922
= 7920 7919
= 7809 1
imp 7925 7898
spec 110 7920 1535
spec 7926 7919 7927
* 112 127
* 112 7929
* 1 7930
* 1 7931
* 17 7929
* 5 7933
* 1 7934
* 17 127
* 17 7936
* 5 7937
* 5 7938
+ 7939 7939
+ 7935 7940
+ 7935 7941
+ 7932 7942
+ 7932 7943
= 1 7869
= 7869 1
+ 7932 7939
+ 7935 7939
+ 7935 7948
+ 7932 7949
+ 7947 7950
* 127 212
* 127 7952
* 5 7953
* 5 7954
* 112 212
* 112 7956
* 17 7957
* 17 7958
+ 7955 7959
* 112 7952
* 17 7961
* 5 7962
+ 7963 7959
+ 7963 7964
+ 7955 7965
+ 7960 7966
= 7967 1
+ 7939 7950
+ 7932 7969
+ 7959 7966
+ 7955 7971
+ 7955 1
= 7972 7973
= 7971 1
+ 7939 7949
+ 7932 7976
+ 7959 7965
+ 7955 7978
= 7979 7973
= 7978 1
+ 7939 7948
+ 7935 7982
+ 7959 7964
+ 7963 7984
+ 7963 1
= 7985 7986
+ 7959 7986
+ 7959 1
+ 7963 7989
= 7988 7990
* 127 7374
* 112 7992
* 112 7993
+ 7994 8
+ 7994 1
+ 5 7996
= 7995 7997
all 7998
spec 34 7939 1535
spec 7999 7935 8000
spec 7991 7939 8001
refl 7983
law 8003
subst 7987 7982 7941 8002 8004
spec 7991 7948 8001
subst 7981 7983 7942 8005 8006
refl 7977
law 8008
subst 7980 7976 7942 8007 8009
+ 7959 7973
+ 7955 7989
= 8011 8012
spec 7999 7932 8000
spec 8013 7949 8014
subst 7975 7977 7943 8010 8015
refl 7970
law 8017
subst 7974 7969 7943 8016 8018
+ 7960 1
= 8020 8012
* 212 7512
* 17 8022
* 17 8023
+ 8024 5
+ 8025 1
+ 8024 8
= 8026 8027
all 8028
spec 23 7932 1535
spec 8029 7939 8030
spec 8021 7950 8031
subst 7968 7970 7944 8019 8032
+ 7947 7864
+ 7960 516
= 8035 8020
= 516 1
* 1 7929
* 5 7936
+ 8038 8039
* 1 112
+ 8041 225
* 8040 8042
* 5 7952
* 17 7956
+ 8044 8045
* 5 127
* 17 112
+ 8047 8048
* 8046 8049
= 8050 1
+ 7932 7935
+ 8052 7948
+ 7955 7963
+ 8054 1
+ 7955 7986
= 8055 8056
spec 8029 7935 8030
spec 8057 7948 8058
* 8038 8042
* 8039 8042
+ 8060 8061
* 8044 8049
* 8045 8049
+ 8063 8064
= 8065 1
+ 8052 8061
+ 8054 8064
= 8068 8055
= 8064 1
* 8039 8041
* 8039 225
+ 8071 8072
* 8045 8047
* 8045 8048
+ 8074 8075
= 8076 1
+ 7935 8072
+ 7963 8075
= 8079 7986
= 8075 1
* 7936 225
* 5 8082
* 7956 8048
* 17 8084
= 8085 70
= 8084 1
* 17 8039
* 112 8045
= 8089 1
* 225 7936
* 8048 1
* 17 7861
= 8092 8093
* 148 1
* 112 59
= 8095 8096
all 8097
spec 86 5 1535
spec 8098 17 8099
spec 8094 7936 8100
* 69 7936
* 437 7956
* 1 7956
= 8103 8104
= 7861 8041
spec 66 17 1535
spec 8106 5 8107
refl 8102
law 8109
subst 8105 69 225 8108 8110
= 1 8103
* 437 1
* 112 70
= 8113 8114
* 489 1
* 127 59
= 8116 8117
all 8118
spec 86 17 1535
spec 8119 5 8120
spec 8115 7936 8121
subst 8112 8102 8088 8122 8110
subst 8090 8102 8091 8111 8123
subst 8090 8091 7938 8101 8124
* 17 226
* 212 8048
* 112 8127
= 8128 7861
= 8127 1
* 5 146
* 17 213
= 8132 70
= 7398 2419
spec 66 127 1535
spec 8134 17 8135
refl 8131
law 8137
subst 8133 146 7936 8136 8138
* 8047 17
* 17 212
* 8141 1
* 17 7398
= 8142 8143
spec 8098 127 8099
spec 8144 17 8145
* 489 17
* 276 112
= 8148 8041
spec 8134 5 8135
refl 8147
law 8151
subst 8149 489 8047 8150 8152
= 1 8148
* 276 1
* 212 70
= 8155 8156
spec 7383 5 7384
spec 8157 17 8158
subst 8154 8147 226 8159 8152
subst 8130 8147 8140 8153 8160
subst 8130 8140 8131 8146 8161
subst 8130 8131 8039 8139 8162
refl 8126
law 8164
subst 8129 226 8039 8163 8165
* 7956 1
* 112 7398
= 8167 8168
spec 8119 127 8120
spec 8169 225 8170
subst 8087 8126 8088 8166 8171
subst 8087 8088 7938 8125 8172
refl 8083
law 8174
subst 8086 8082 7938 8173 8175
* 8045 1
* 17 8167
= 8177 8178
spec 8098 7936 8099
spec 8179 225 8180
subst 8081 8083 7939 8176 8181
refl 8078
law 8183
subst 8080 8072 7939 8182 8184
+ 1 8075
= 8076 8186
= 8074 1
* 1 7933
* 5 8189
* 5 7961
* 17 8191
= 8192 1
* 64 7933
* 225 1
* 5 70
= 8195 8196
spec 86 1 1535
spec 85 5 8198
spec 8197 7933 8199
* 59 7933
* 69 7961
* 1 7961
= 8202 8203
* 1 17
= 70 8205
spec 66 5 1535
spec 8206 1 8207
refl 8201
law 8209
subst 8204 59 64 8208 8210
= 1 8202
spec 8098 1 8099
spec 84 7933 8213
subst 8212 8201 8190 8214 8210
subst 8193 8201 8194 8211 8215
subst 8193 8194 7935 8200 8216
* 7936 8041
* 5 8218
* 7956 8047
* 17 8220
= 8221 70
= 8220 1
* 17 8038
* 112 8044
= 8225 1
* 8205 7929
* 221 1
* 5 7861
= 8228 8229
spec 85 17 8198
spec 8230 7929 8231
* 70 7929
* 148 7952
* 1 7952
= 8234 8235
spec 8106 1 8107
refl 8233
law 8238
subst 8236 70 8205 8237 8239
= 1 8234
spec 8119 1 8120
spec 8097 7929 8242
subst 8241 8233 8224 8243 8239
subst 8226 8233 8227 8240 8244
subst 8226 8227 8189 8232 8245
* 127 8041
* 17 8247
* 212 8047
* 112 8249
= 8250 7861
= 8249 1
* 1 1633
* 5 289
= 8254 59
spec 8134 112 8135
refl 8253
law 8257
subst 8255 1633 7929 8256 8258
* 1 127
* 8260 112
* 5 212
* 8262 1
* 5 7398
= 8263 8264
spec 85 127 8198
spec 8265 112 8266
* 270 112
* 285 127
= 8269 8260
spec 8134 1 8135
refl 8268
law 8272
subst 8270 270 8260 8271 8273
= 1 8269
* 285 1
* 212 59
= 8276 8277
spec 7383 1 7384
spec 8278 112 8279
subst 8275 8268 8247 8280 8273
subst 8252 8268 8261 8274 8281
subst 8252 8261 8253 8267 8282
subst 8252 8253 8038 8259 8283
refl 8248
law 8285
subst 8251 8247 8038 8284 8286
spec 8169 8041 8170
subst 8223 8248 8224 8287 8288
subst 8223 8224 8189 8246 8289
refl 8219
law 8291
subst 8222 8218 8189 8290 8292
spec 8179 8041 8180
subst 8188 8219 8190 8293 8294
subst 8188 8190 7935 8217 8295
refl 8073
law 8297
subst 8187 8071 7935 8296 8298
subst 8077 8078 7948 8185 8299
+ 8047 1
* 8045 8301
+ 8074 8177
= 8302 8303
* 112 7374
* 8305 8
* 8305 5
* 8305 1
+ 8307 8308
= 8306 8309
all 8310
spec 74 8039 1535
spec 8311 8041 8312
spec 8304 225 8313
subst 8070 8073 7948 8300 8314
refl 8067
law 8316
subst 8069 8061 7948 8315 8317
+ 1 8064
= 8065 8319
= 8063 1
* 8038 8041
* 8038 225
+ 8322 8323
* 8044 8047
* 8044 8048
+ 8325 8326
= 8327 1
+ 7932 8323
+ 7955 8326
= 8330 7973
= 8326 1
* 7929 225
* 1 8333
* 7952 8048
* 5 8335
= 8336 59
= 8335 1
* 112 8039
* 127 8045
= 8340 1
* 112 7936
* 5 8342
* 127 7956
* 17 8344
= 8345 70
= 8344 1
* 8048 127
* 7929 1
* 112 270
= 8349 8350
spec 8119 112 8120
spec 8351 127 8352
* 437 127
* 1633 212
= 8355 2419
= 270 8260
spec 66 112 1535
spec 8357 17 8358
refl 8354
law 8360
subst 8356 437 8048 8359 8361
= 1 8355
* 1633 1
* 127 7861
= 8364 8365
all 8278
spec 86 112 1535
spec 8367 17 8368
spec 8366 127 8369
subst 8363 8354 8342 8370 8361
subst 8347 8354 8348 8362 8371
subst 8347 8348 7933 8353 8372
refl 8343
law 8374
subst 8346 8342 7933 8373 8375
* 221 7936
* 7936 1
* 17 270
= 8378 8379
spec 8098 112 8099
spec 8380 7936 8381
* 148 7936
* 146 7956
= 8384 8104
spec 8357 5 8358
refl 8383
law 8387
subst 8385 148 221 8386 8388
= 1 8384
* 127 70
= 7857 8391
spec 8367 5 8368
spec 8392 7936 8393
subst 8390 8383 8339 8394 8388
subst 8341 8383 8377 8389 8395
subst 8341 8377 8343 8382 8396
subst 8341 8343 7934 8376 8397
* 112 226
* 127 8127
= 8400 270
refl 8399
law 8402
subst 8401 226 8039 8163 8403
* 7952 1
* 127 7398
= 8405 8406
spec 8367 127 8368
spec 8407 225 8408
subst 8338 8399 8339 8404 8409
subst 8338 8339 7934 8398 8410
refl 8334
law 8412
subst 8337 8333 7934 8411 8413
* 8044 1
* 5 8405
= 8415 8416
spec 85 7929 8198
spec 8417 225 8418
subst 8332 8334 7935 8414 8419
refl 8329
law 8421
subst 8331 8323 7935 8420 8422
+ 1 8326
= 8327 8424
= 8325 1
* 7929 8041
* 1 8427
* 7952 8047
* 5 8429
= 8430 59
= 8429 1
* 112 8038
* 127 8044
= 8434 1
* 8041 7929
* 8047 1
* 5 270
= 8437 8438
spec 85 112 8198
spec 8439 7929 8440
* 7861 7929
* 489 7952
= 8443 8235
spec 8357 1 8358
refl 8442
law 8446
subst 8444 7861 8041 8445 8447
= 1 8443
spec 8367 1 8368
spec 8118 7929 8450
subst 8449 8442 8433 8451 8447
subst 8435 8442 8436 8448 8452
subst 8435 8436 7931 8441 8453
* 112 8247
* 127 8249
= 8456 270
refl 8455
law 8458
subst 8457 8247 8038 8284 8459
spec 8407 8041 8408
subst 8432 8455 8433 8460 8461
subst 8432 8433 7931 8454 8462
refl 8428
law 8464
subst 8431 8427 7931 8463 8465
spec 8417 8041 8418
subst 8426 8428 7932 8466 8467
refl 8324
law 8469
subst 8425 8322 7932 8468 8470
subst 8328 8329 8052 8423 8471
* 8044 8301
+ 8325 8415
= 8473 8474
* 17 7512
* 8476 8
* 8476 5
* 8476 1
+ 8478 8479
= 8477 8480
all 8481
spec 74 8038 1535
spec 8482 8041 8483
spec 8475 225 8484
subst 8321 8324 8052 8472 8485
refl 8062
law 8487
subst 8320 8060 8052 8486 8488
subst 8066 8067 8053 8318 8489
* 8046 1
+ 8415 8177
= 8491 8492
+ 8476 5
* 8494 1
+ 8479 59
= 8495 8496
all 8497
spec 80 8038 1535
spec 8498 8039 8499
spec 8493 8042 8500
subst 8051 8062 8053 8490 8501
subst 8051 8053 7950 8059 8502
* 8040 7862
* 8046 490
= 8505 8491
= 490 1
+ 8041 69
+ 8047 437
= 8509 8301
refl 8508
law 8511
subst 8510 69 225 8108 8512
+ 1 437
= 490 8514
refl 7862
law 8516
subst 8515 7861 8041 8445 8517
subst 8507 8508 8042 8513 8518
refl 8504
law 8520
subst 8506 7862 8042 8519 8521
* 1 490
= 516 8523
= 515 1
* 127 8042
* 212 8049
= 8527 1
+ 8247 226
+ 8249 8127
= 8530 1
+ 8038 226
+ 8044 8127
+ 8044 1
= 8533 8534
refl 8532
law 8536
subst 8535 226 8039 8163 8537
+ 1 8127
= 8530 8539
refl 8529
law 8541
subst 8540 8247 8038 8284 8542
subst 8531 8532 8040 8538 8543
* 212 8301
+ 8249 7398
= 8545 8546
* 244 8
+ 252 2560
= 8548 8549
all 8550
spec 74 127 1535
spec 8551 8041 8552
spec 8547 225 8553
subst 8528 8529 8040 8544 8554
= 515 7398
refl 7863
law 8557
subst 8556 7862 8042 8519 8558
subst 8525 8526 8040 8555 8559
refl 7864
law 8561
subst 8524 7863 8040 8560 8562
subst 8037 8504 8043 8522 8563
subst 8037 8043 7950 8503 8564
refl 8034
law 8566
subst 8036 7864 7950 8565 8567
+ 1 516
= 7869 8569
= 7868 1
+ 7939 7932
+ 1 7959
= 7989 8573
spec 15 7939 1535
spec 8574 7932 8575
+ 7939 7837
+ 7959 7806
= 8578 7989
= 7806 1
* 112 112
* 1 8260
* 8581 8582
* 127 127
* 5 8262
* 8584 8585
= 8586 1
* 1 8038
* 112 8588
* 5 8044
* 127 8590
= 8591 1
* 1 8433
* 5 8434
= 8594 59
refl 8593
law 8596
subst 8595 8433 7931 8454 8597
* 8041 8038
spec 8439 8038 8440
* 7861 8038
* 489 8044
* 1 8044
= 8602 8603
refl 8601
law 8605
subst 8604 7861 8041 8445 8606
= 1 8602
spec 8118 8038 8450
subst 8608 8601 8589 8609 8606
subst 8592 8601 8599 8607 8610
subst 8592 8599 8593 8600 8611
subst 8592 8593 7932 8598 8612
* 112 8582
* 112 8614
* 127 8585
* 127 8616
= 8617 270
= 8616 1
* 112 8260
* 1 8620
* 127 8262
* 5 8622
= 8623 59
= 8622 1
* 8041 127
spec 8439 127 8440
* 7861 127
* 489 212
= 8629 2419
refl 8628
law 8631
subst 8630 7861 8041 8445 8632
= 1 8629
spec 8118 127 8450
subst 8634 8628 8620 8635 8632
subst 8625 8628 8626 8633 8636
subst 8625 8626 8038 8627 8637
refl 8621
law 8639
subst 8624 8620 8038 8638 8640
* 8041 8260
spec 8439 8260 8440
* 7861 8260
* 489 8262
* 1 8262
= 8645 8646
refl 8644
law 8648
subst 8647 7861 8041 8445 8649
= 1 8645
spec 8118 8260 8450
subst 8651 8644 8614 8652 8649
subst 8619 8644 8642 8650 8653
subst 8619 8642 8621 8643 8654
subst 8619 8621 8588 8641 8655
refl 8615
law 8657
subst 8618 8614 8588 8656 8658
* 8584 1
* 127 270
= 8660 8661
spec 8367 112 8368
spec 8662 8582 8663
subst 8587 8615 8589 8659 8664
subst 8587 8589 7932 8613 8665
* 8581 7836
* 8584 316
= 8668 8660
= 316 1
* 8260 1
* 8262 5
= 8672 1
* 1 270
* 5 285
= 8675 59
refl 8674
law 8677
subst 8676 270 8260 8271 8678
spec 8265 1 8266
subst 8673 8674 8582 8679 8680
= 316 64
refl 7836
law 8683
subst 8682 270 8260 8271 8684
subst 8670 8671 8582 8681 8685
refl 8667
law 8687
subst 8669 7836 8582 8686 8688
* 1 316
= 7806 8690
= 256 8260
spec 56 112 1535
refl 242
law 8694
subst 8692 241 112 8693 8695
refl 7837
law 8697
subst 8691 242 8581 8696 8698
subst 8580 8667 8583 8689 8699
subst 8580 8583 7932 8666 8700
refl 8577
law 8702
subst 8579 7837 7932 8701 8703
+ 1 7806
= 7868 8705
= 7807 1
* 7937 803
* 7957 812
= 8709 1
* 5 8039
* 17 8711
* 17 8045
* 112 8713
= 8714 1
* 5 8088
* 17 8089
= 8717 70
refl 8716
law 8719
subst 8718 8088 7938 8125 8720
* 225 8039
spec 8094 8039 8100
* 69 8039
* 437 8045
* 1 8045
= 8725 8726
refl 8724
law 8728
subst 8727 69 225 8108 8729
= 1 8725
spec 8115 8039 8121
subst 8731 8724 8712 8732 8729
subst 8715 8724 8722 8730 8733
subst 8715 8722 8716 8723 8734
subst 8715 8716 7939 8721 8735
* 7936 803
* 17 8737
* 7956 812
* 112 8739
= 8740 7861
= 8739 1
* 5 8047
* 17 8743
* 17 8141
* 112 8745
= 8746 1
* 17 8047
* 5 8748
* 112 8141
* 17 8750
= 8751 70
= 8750 1
* 225 127
spec 8094 127 8100
* 69 127
* 437 212
= 8757 2419
refl 8756
law 8759
subst 8758 69 225 8108 8760
= 1 8757
spec 8115 127 8121
subst 8762 8756 8748 8763 8760
subst 8753 8756 8754 8761 8764
subst 8753 8754 8039 8755 8765
refl 8749
law 8767
subst 8752 8748 8039 8766 8768
* 225 8047
spec 8094 8047 8100
* 69 8047
* 437 8141
* 1 8141
= 8773 8774
refl 8772
law 8776
subst 8775 69 225 8108 8777
= 1 8773
spec 8115 8047 8121
subst 8779 8772 8744 8780 8777
subst 8747 8772 8770 8778 8781
subst 8747 8770 8749 8771 8782
subst 8747 8749 8711 8769 8783
* 127 803
* 17 8785
* 212 812
* 112 8787
= 8788 7861
= 8787 1
* 5 489
* 17 276
= 8792 70
refl 8791
law 8794
subst 8793 489 8047 8150 8795
* 8047 5
spec 8144 5 8145
* 489 5
= 310 8205
refl 8799
law 8801
subst 8800 489 8047 8150 8802
= 1 310
spec 8157 5 8158
subst 8804 8799 8785 8805 8802
subst 8790 8799 8797 8803 8806
subst 8790 8797 8791 8798 8807
subst 8790 8791 8743 8796 8808
refl 8786
law 8810
subst 8789 8785 8743 8809 8811
spec 8169 803 8170
subst 8742 8786 8744 8812 8813
subst 8742 8744 8711 8784 8814
refl 8738
law 8816
subst 8741 8737 8711 8815 8817
* 7957 1
* 112 8167
= 8819 8820
spec 8119 7936 8120
spec 8821 803 8822
subst 8710 8738 8712 8818 8823
subst 8710 8712 7939 8736 8824
* 7937 2505
* 7957 509
= 8827 8819
= 509 8205
spec 56 5 1535
refl 2505
law 8831
subst 8829 2504 5 8830 8832
refl 8826
law 8834
subst 8828 2505 803 8833 8835
* 1 509
= 7807 8837
= 214 1
* 7936 17
* 7956 112
= 8841 1
* 17 146
* 112 213
= 8844 7861
refl 8843
law 8846
subst 8845 146 7936 8136 8847
spec 8169 17 8170
subst 8842 8843 7937 8848 8849
= 214 8041
refl 216
law 8852
subst 8851 146 7936 8136 8853
subst 8839 8840 7937 8850 8854
refl 7838
law 8856
subst 8838 216 7937 8855 8857
subst 8707 8826 8708 8836 8858
subst 8707 8708 7939 8825 8859
refl 7918
law 8861
subst 8706 7838 7939 8860 8862
subst 8571 8577 8572 8704 8863
subst 8571 8572 7947 8576 8864
refl 7919
law 8866
subst 8570 7918 7947 8865 8867
subst 7946 8034 7951 8568 8868
subst 7946 7951 7944 8033 8869
subst 7945 7919 7944 8870 8867
+ 7950 7947
+ 7966 7960
= 8873 1
+ 7949 7947
+ 7932 8875
+ 7965 7960
+ 7955 8877
= 8878 7973
= 8877 1
+ 7932 7941
+ 7935 8881
+ 7963 7973
= 8883 8056
* 127 7512
* 112 8885
* 17 8886
+ 8887 8
+ 8887 1
+ 5 8889
= 8888 8890
all 8891
spec 34 7935 1535
spec 8892 7932 8893
spec 8884 7941 8894
+ 7948 7947
+ 7935 8896
+ 7964 7960
+ 7963 8898
= 8899 7986
= 8898 1
+ 7932 7940
+ 7935 8902
spec 8884 7940 8894
+ 7939 7947
+ 7935 8905
+ 7959 7960
+ 7963 8907
= 8908 7986
spec 8013 7939 8014
refl 8906
law 8911
subst 8909 8905 8902 8910 8912
+ 7964 1
= 8914 7990
+ 8887 5
+ 8916 1
= 8917 8888
all 8918
spec 23 7935 1535
spec 8919 7939 8920
spec 8915 7947 8921
subst 8901 8906 8903 8913 8922
subst 8901 8903 8881 8904 8923
refl 8897
law 8925
subst 8900 8896 8881 8924 8926
+ 7965 1
+ 7963 8914
= 8928 8929
spec 8919 7948 8920
spec 8930 7947 8931
subst 8880 8897 8882 8927 8932
subst 8880 8882 7943 8895 8933
refl 8876
law 8935
subst 8879 8875 7943 8934 8936
+ 7966 1
+ 7955 8928
= 8938 8939
spec 8029 7949 8030
spec 8940 7947 8941
subst 8874 8876 7944 8937 8942
+ 7950 7839
+ 7966 7808
= 8945 8938
= 7808 1
+ 7932 7838
+ 7955 7807
= 8949 7973
refl 8948
law 8951
subst 8950 7838 7939 8860 8952
+ 1 7807
= 7808 8954
refl 7839
law 8956
subst 8955 7837 7932 8701 8957
subst 8947 8948 7947 8953 8958
refl 8944
law 8960
subst 8946 7839 7947 8959 8961
+ 1 7808
= 7809 8963
refl 7920
law 8965
subst 8964 7864 7950 8565 8966
subst 7925 8944 8872 8962 8967
subst 7925 8872 7944 8943 8968
subst 7925 7944 7919 8871 8969
mp 7924 7928 8970
mp 7878 7923 8971
* 214 316
* 256 509
+ 8973 8974
+ 8975 516
+ 8976 1
= 8977 7811
imp 8978 89
all 8979
imp 8980 89
= 7870 8976
imp 8982 89
all 8983
imp 8984 89
* 417 246
* 1675 242
+ 8986 8987
+ 8988 7818
= 7890 8989
imp 8990 89
all 8991
imp 8992 89
+ 8989 1
= 8994 5
imp 8995 89
all 8996
imp 8997 89
imp 8998 7894
imp 8993 8999
+ 7903 7902
+ 9001 7843
+ 9002 1
= 9003 17
imp 9004 89
all 9005
imp 9006 89
= 9003 5
imp 9008 89
all 9009
imp 9010 89
imp 108 9011
imp 9007 9012
all 9013
* 216 7836
* 242 2505
+ 9015 9016
+ 9017 7864
spec 125 7919 1535
spec 9014 9018 9019
spec 9000 7901 9020
= 517 516
imp 9022 89
all 9023
imp 9024 89
+ 7868 1
= 9026 8975
imp 9027 89
all 9028
imp 9029 89
+ 7884 1
= 9031 8988
imp 9032 89
all 9033
imp 9034 89
= 7830 5
imp 9036 89
all 9037
imp 9038 89
+ 8988 5
= 7890 9040
imp 9041 89
all 9042
imp 9043 89
imp 9039 9044
imp 9035 9045
+ 9001 1
* 877 884
* 594 256
+ 9048 9049
= 9047 9050
imp 9051 89
all 9052
imp 9053 89
+ 9001 17
+ 9055 1
+ 9050 5
= 9056 9057
imp 9058 89
all 9059
imp 9060 89
imp 108 9061
imp 9054 9062
all 9063
* 446 1675
* 7411 127
* 450 9066
+ 9065 9067
+ 9068 1
= 9069 112
imp 9070 89
all 9071
imp 9072 89
+ 9068 17
+ 9074 1
= 9075 135
imp 9076 89
all 9077
imp 9078 89
imp 108 9079
imp 9073 9080
all 9081
all 9082
spec 144 7918 1535
spec 9083 9017 9084
spec 9064 7864 9085
spec 9046 7864 9086
= 418 1675
imp 9088 89
all 9089
imp 9090 89
= 423 5
imp 9092 89
all 9093
imp 9094 89
* 417 5
+ 9096 7879
+ 9097 1
* 1675 5
+ 8986 9099
= 9098 9100
imp 9101 89
all 9102
imp 9103 89
imp 9095 9104
imp 9091 9105
* 877 5
* 594 17
+ 9107 9108
+ 9109 1
* 877 17
* 594 5
+ 9111 9112
= 9110 9113
imp 9114 89
all 9115
imp 9116 89
imp 108 9117
imp 882 9118
all 9119
= 447 112
imp 9121 89
all 9122
imp 9123 89
* 446 5
+ 9125 437
+ 9126 1
* 446 17
+ 9128 148
= 9127 9129
imp 9130 89
all 9131
imp 9132 89
imp 108 9133
imp 9124 9134
all 9135
all 9136
spec 501 216 1535
spec 9137 242 9138
spec 9120 7836 9139
spec 9106 2505 9140
mp 1405 9141 1535
mp 703 9142 1535
mp 9030 9087 9143
spec 92 7864 1535
mp 9025 9144 9145
mp 8985 9021 9146
= 9018 7901
= 8976 1
imp 9149 8998
spec 110 9018 1535
spec 9150 7901 9151
* 17 8584
* 17 9153
* 1 9154
* 1 9155
* 5 8581
* 5 9157
+ 7939 9158
+ 7935 9159
+ 7935 9160
+ 7932 9161
+ 9156 9162
= 1 7811
= 7811 1
+ 7935 9158
+ 7935 9166
+ 9156 9167
+ 9168 7947
* 212 212
* 112 9170
* 112 9171
* 5 9172
* 5 9173
+ 7963 9154
+ 7963 9175
+ 9174 9176
+ 9177 7960
= 9178 1
+ 9167 7947
+ 9156 9180
+ 9176 7960
+ 9174 9182
+ 9174 1
= 9183 9184
= 9182 1
+ 7932 9160
+ 7935 9187
spec 8884 9160 8894
+ 9166 7947
+ 7935 9190
+ 9175 7960
+ 7963 9192
= 9193 7986
= 9192 1
+ 7932 9159
+ 7935 9196
spec 8884 9159 8894
+ 9158 7947
+ 7935 9199
+ 9154 7960
+ 7963 9201
= 9202 7986
= 9201 1
+ 9158 7939
+ 7932 9205
+ 9154 7959
+ 7955 9207
= 9208 7973
+ 9154 1
+ 1 9154
= 9210 9211
spec 15 9158 1535
spec 9212 7939 9213
refl 9206
law 9215
subst 9209 9205 9159 9214 9216
+ 9154 7973
+ 7955 9210
= 9218 9219
+ 9172 8
+ 9172 1
+ 5 9222
= 9221 9223
all 9224
spec 34 9158 1535
spec 9225 7932 9226
spec 9220 7939 9227
subst 9204 9206 9196 9217 9228
refl 9200
law 9230
subst 9203 9199 9196 9229 9231
+ 9175 1
+ 7963 9210
= 9233 9234
spec 8919 9158 8920
spec 9235 7947 9236
subst 9195 9200 9197 9232 9237
subst 9195 9197 9187 9198 9238
refl 9191
law 9240
subst 9194 9190 9187 9239 9241
+ 9176 1
+ 7963 9233
= 9243 9244
spec 8919 9166 8920
spec 9245 7947 9246
subst 9186 9191 9188 9242 9247
subst 9186 9188 9162 9189 9248
refl 9181
law 9250
subst 9185 9180 9162 9249 9251
+ 9177 1
+ 9174 9243
= 9253 9254
* 244 244
* 127 9256
* 127 9257
* 17 9258
* 17 9259
+ 9260 5
+ 9261 1
+ 9260 8
= 9262 9263
all 9264
spec 23 9156 1535
spec 9265 9167 9266
spec 9255 7947 9267
subst 9179 9181 9163 9252 9268
+ 9168 7839
+ 9177 7808
= 9271 9253
refl 9270
law 9273
subst 9272 7839 7947 8959 9274
= 7811 8963
= 521 1
* 1 7936
+ 9278 221
* 9279 9279
* 5 7956
+ 9281 7936
* 9282 9282
= 9283 1
+ 9156 7935
+ 9285 9166
+ 9174 7963
+ 9287 1
+ 9174 7986
= 9288 9289
spec 9265 7935 9266
spec 9290 9166 9291
* 9278 9279
* 221 9279
+ 9293 9294
* 9281 9282
* 7936 9282
+ 9296 9297
= 9298 1
+ 9285 9294
+ 9287 9297
= 9301 9288
= 9297 1
* 221 9278
* 221 221
+ 9304 9305
* 7936 9281
* 7936 7936
+ 9307 9308
= 9309 1
+ 7935 9305
+ 7963 9308
= 9312 7986
= 9308 1
* 112 221
* 5 9315
* 127 7936
* 17 9317
= 9318 70
= 9317 1
* 221 112
spec 8380 112 8381
* 148 112
* 146 127
= 9324 8260
refl 9323
law 9326
subst 9325 148 221 8386 9327
= 1 9324
spec 8392 112 8393
subst 9329 9323 9315 9330 9327
subst 9320 9323 9321 9328 9331
subst 9320 9321 9157 9322 9332
refl 9316
law 9334
subst 9319 9315 9157 9333 9335
spec 8380 221 8381
subst 9314 9316 9158 9336 9337
refl 9311
law 9339
subst 9313 9305 9158 9338 9340
+ 1 9308
= 9309 9342
= 9307 1
* 112 9278
* 5 9345
* 127 9281
* 17 9347
= 9348 70
= 9347 1
* 1 8342
* 5 8344
= 9352 59
refl 9351
law 9354
subst 9353 8342 7933 8373 9355
* 8041 7936
spec 8439 7936 8440
* 7861 7936
* 489 7956
= 9360 8104
refl 9359
law 9362
subst 9361 7861 8041 8445 9363
= 1 9360
spec 8118 7936 8450
subst 9365 9359 9345 9366 9363
subst 9350 9359 9357 9364 9367
subst 9350 9357 9351 9358 9368
subst 9350 9351 8189 9356 9369
refl 9346
law 9371
subst 9349 9345 8189 9370 9372
spec 8380 9278 8381
subst 9344 9346 8190 9373 9374
subst 9344 8190 7935 8217 9375
refl 9306
law 9377
subst 9343 9304 7935 9376 9378
subst 9310 9311 9166 9341 9379
+ 9281 1
* 7936 9381
+ 9307 8378
= 9382 9383
* 7956 8
* 7956 5
+ 9386 8167
= 9385 9387
all 9388
spec 74 221 1535
spec 9389 9278 9390
spec 9384 221 9391
subst 9303 9306 9166 9380 9392
refl 9300
law 9394
subst 9302 9294 9166 9393 9395
+ 1 9297
= 9298 9397
= 9296 1
* 9278 9278
* 9278 221
+ 9400 9401
* 9281 9281
* 9281 7936
+ 9403 9404
= 9405 1
+ 9156 9401
+ 9174 9404
= 9408 9184
= 9404 1
* 7936 221
* 1 9411
* 7956 7936
* 5 9413
= 9414 59
= 9413 1
* 5 7929
* 17 9417
* 17 7952
* 112 9419
= 9420 1
* 225 7929
spec 8094 7929 8100
* 69 7929
* 437 7952
= 9425 8235
refl 9424
law 9427
subst 9426 69 225 8108 9428
= 1 9425
spec 8115 7929 8121
subst 9430 9424 9418 9431 9428
subst 9421 9424 9422 9429 9432
subst 9421 9422 7934 9423 9433
* 127 221
* 17 9435
* 212 7936
* 112 9437
= 9438 7861
= 9437 1
* 5 1633
* 17 289
= 9442 70
refl 9441
law 9444
subst 9443 1633 7929 8256 9445
* 8047 112
spec 8144 112 8145
* 489 112
* 276 127
= 9450 8260
refl 9449
law 9452
subst 9451 489 8047 8150 9453
= 1 9450
spec 8157 112 8158
subst 9455 9449 9435 9456 9453
subst 9440 9449 9447 9454 9457
subst 9440 9447 9441 9448 9458
subst 9440 9441 9417 9446 9459
refl 9436
law 9461
subst 9439 9435 9417 9460 9462
spec 8169 221 8170
subst 9416 9436 9418 9463 9464
subst 9416 9418 7934 9434 9465
refl 9412
law 9467
subst 9415 9411 7934 9466 9468
* 9281 1
* 5 8167
= 9470 9471
spec 85 7936 8198
spec 9472 221 9473
subst 9410 9412 7935 9469 9474
refl 9407
law 9476
subst 9409 9401 7935 9475 9477
+ 1 9404
= 9405 9479
= 9403 1
* 7936 9278
* 1 9482
* 7956 9281
* 5 9484
= 9485 59
= 9484 1
* 1 9153
* 17 9488
* 5 9171
* 112 9490
= 9491 1
* 8205 9153
spec 8230 9153 8231
* 70 9153
* 148 9171
* 1 9171
= 9496 9497
refl 9495
law 9499
subst 9498 70 8205 8237 9500
= 1 9496
spec 8097 9153 8242
subst 9502 9495 9489 9503 9500
subst 9492 9495 9493 9501 9504
subst 9492 9493 9155 9494 9505
* 127 9278
* 17 9507
* 212 9281
* 112 9509
= 9510 7861
= 9509 1
* 1 9317
* 212 7956
* 5 9514
= 9515 59
= 9514 1
* 7936 127
spec 8169 127 8170
* 213 212
= 9520 2419
refl 9324
law 9522
subst 9521 146 7936 8136 9523
= 1 9520
* 213 1
* 212 7861
= 9526 9527
spec 7383 17 7384
spec 9528 127 9529
subst 9525 9324 9317 9530 9523
subst 9517 9324 9518 9524 9531
subst 9517 9518 9153 9519 9532
refl 9513
law 9534
subst 9516 9317 9153 9533 9535
* 8260 7936
spec 8265 7936 8266
* 270 7936
* 285 7956
= 9540 8104
refl 9539
law 9542
subst 9541 270 8260 8271 9543
= 1 9540
spec 8278 7936 8279
subst 9545 9539 9507 9546 9543
subst 9512 9539 9537 9544 9547
subst 9512 9537 9513 9538 9548
subst 9512 9513 9488 9536 9549
refl 9508
law 9551
subst 9511 9507 9488 9550 9552
spec 8169 9278 8170
subst 9487 9508 9489 9553 9554
subst 9487 9489 9155 9506 9555
refl 9483
law 9557
subst 9486 9482 9155 9556 9558
spec 9472 9278 9473
subst 9481 9483 9156 9559 9560
refl 9402
law 9562
subst 9480 9400 9156 9561 9563
subst 9406 9407 9285 9478 9564
* 9281 9381
+ 9403 9470
= 9566 9567
* 17 7374
* 9569 8
* 9569 5
* 9569 1
+ 9571 9572
= 9570 9573
all 9574
spec 74 9278 1535
spec 9575 9278 9576
spec 9568 221 9577
subst 9399 9402 9285 9565 9578
refl 9295
law 9580
subst 9398 9293 9285 9579 9581
subst 9299 9300 9286 9396 9582
* 9282 1
+ 9470 8378
= 9584 9585
+ 9569 5
* 9587 1
+ 9572 59
= 9588 9589
all 9590
spec 80 9278 1535
spec 9591 221 9592
spec 9586 9279 9593
subst 9284 9295 9286 9583 9594
subst 9284 9286 9168 9292 9595
* 9279 7858
* 9282 519
= 9598 9584
= 519 1
+ 221 9278
+ 7936 1
+ 1 7936
= 9602 9603
spec 15 221 1535
spec 9604 9278 9605
+ 221 7857
+ 7936 518
= 9608 9602
= 518 1
= 9386 1
* 17 8260
* 112 8262
= 9613 1
* 8205 127
spec 8230 127 8231
* 70 127
* 148 212
= 9618 2419
refl 9617
law 9620
subst 9619 70 8205 8237 9621
= 1 9618
spec 8097 127 8242
subst 9623 9617 9612 9624 9621
subst 9614 9617 9615 9622 9625
subst 9614 9615 9278 9616 9626
* 112 285
= 9628 7861
refl 8379
law 9630
subst 9629 270 8260 8271 9631
spec 8169 1 8170
subst 9611 8379 9612 9632 9633
subst 9611 9612 9278 9627 9634
= 518 64
refl 7857
law 9637
subst 9636 146 7936 8136 9638
subst 9610 8378 9278 9635 9639
refl 9607
law 9641
subst 9609 7857 9278 9640 9642
+ 1 518
= 519 9644
refl 7858
law 9646
subst 9645 148 221 8386 9647
subst 9600 9607 9601 9643 9648
subst 9600 9601 9279 9606 9649
refl 9597
law 9651
subst 9599 7858 9279 9650 9652
* 1 519
= 521 9654
= 520 1
* 51 9279
* 51 9282
= 9658 1
* 51 9278
* 51 221
+ 9660 9661
* 51 9281
* 51 7936
+ 9663 9664
= 9665 1
+ 9278 9661
+ 9281 9664
= 9668 9381
spec 56 221 1535
refl 9667
law 9671
subst 9669 9661 221 9670 9672
+ 1 9664
= 9665 9674
spec 56 9278 1535
refl 9662
law 9677
subst 9675 9660 9278 9676 9678
subst 9666 9667 9279 9673 9679
* 51 9381
+ 9663 55
= 9681 9682
* 51 8
+ 2504 55
= 9684 9685
all 9686
spec 74 51 1535
spec 9687 9278 9688
spec 9683 221 9689
subst 9659 9662 9279 9680 9690
= 520 55
refl 7859
law 9693
subst 9692 7858 9279 9650 9694
subst 9656 9657 9279 9691 9695
refl 7860
law 9697
subst 9655 7859 9279 9696 9698
subst 9277 9597 9280 9653 9699
subst 9277 9280 9168 9596 9700
refl 7901
law 9702
subst 9276 7860 9168 9701 9703
subst 9165 9270 9169 9275 9704
subst 9165 9169 9163 9269 9705
subst 9164 7901 9163 9706 9703
+ 9156 9158
+ 9708 7950
+ 9174 9154
+ 9710 7966
= 9711 1
+ 9158 7950
+ 9156 9713
+ 9154 7966
+ 9174 9715
= 9716 9184
= 9715 1
+ 9158 7949
+ 7932 9719
+ 9154 7965
+ 7955 9721
= 9722 7973
= 9721 1
+ 9158 7948
+ 7935 9725
+ 9154 7964
+ 7963 9727
= 9728 7986
= 9727 1
+ 7935 9205
+ 7963 9207
= 9732 7986
refl 9731
law 9734
subst 9733 9205 9159 9214 9735
+ 9154 7986
= 9737 9234
spec 9225 7935 9226
spec 9738 7939 9739
subst 9730 9731 9160 9736 9740
refl 9726
law 9742
subst 9729 9725 9160 9741 9743
spec 9738 7948 9739
subst 9724 9726 9161 9744 9745
refl 9720
law 9747
subst 9723 9719 9161 9746 9748
spec 9220 7949 9227
subst 9718 9720 9162 9749 9750
refl 9714
law 9752
subst 9717 9713 9162 9751 9753
+ 9710 1
+ 9174 9210
= 9755 9756
spec 9265 9158 9266
spec 9757 7950 9758
subst 9712 9714 9163 9754 9759
+ 9708 7864
+ 9710 516
= 9762 9755
refl 9761
law 9764
subst 9763 7864 7950 8565 9765
= 8976 8569
= 8975 1
+ 9156 9016
+ 9174 8974
= 9770 9184
= 8974 1
* 8581 803
* 8584 812
= 9774 1
* 5 221
* 112 9776
* 127 7937
= 9778 1
* 148 221
* 146 7936
= 9781 9278
refl 9780
law 9783
subst 9782 148 221 8386 9784
= 1 9781
spec 8392 221 8393
subst 9786 9780 9777 9787 9784
subst 9779 9780 9305 9785 9788
subst 9779 9305 9316 9337 9789
subst 9779 9316 9158 9336 9790
* 112 803
* 112 9792
* 127 812
* 127 9794
= 9795 270
= 9794 1
* 5 148
= 8843 70
refl 9798
law 9800
subst 9799 148 221 8386 9801
* 221 5
spec 8380 5 8381
= 216 8205
refl 535
law 9806
subst 9805 148 221 8386 9807
= 1 216
spec 8392 5 8393
subst 9809 535 9792 9810 9807
subst 9797 535 9803 9808 9811
subst 9797 9803 9798 9804 9812
subst 9797 9798 9776 9802 9813
refl 9793
law 9815
subst 9796 9792 9776 9814 9816
spec 8662 803 8663
subst 9775 9793 9777 9817 9818
subst 9775 9777 9158 9791 9819
* 8581 2505
* 8584 509
= 9822 8660
refl 9821
law 9824
subst 9823 2505 803 8833 9825
= 8974 8837
refl 9016
law 9828
subst 9827 242 8581 8696 9829
subst 9772 9821 9773 9826 9830
subst 9772 9773 9158 9820 9831
refl 9769
law 9833
subst 9771 9016 9158 9832 9834
+ 1 8974
= 8975 9836
= 8973 1
* 7937 8582
* 7957 8585
= 9840 1
* 1 9488
* 17 9842
* 5 9490
* 112 9844
= 9845 1
* 1 9489
* 5 9491
= 9848 59
refl 9847
law 9850
subst 9849 9489 9155 9506 9851
* 8205 9488
spec 8230 9488 8231
* 70 9488
* 148 9490
* 1 9490
= 9856 9857
refl 9855
law 9859
subst 9858 70 8205 8237 9860
= 1 9856
spec 8097 9488 8242
subst 9862 9855 9843 9863 9860
subst 9846 9855 9853 9861 9864
subst 9846 9853 9847 9854 9865
subst 9846 9847 9156 9852 9866
* 7936 8582
* 17 9868
* 7956 8585
* 112 9870
= 9871 7861
= 9870 1
* 1 8584
* 1 9874
* 17 9875
* 5 9170
* 5 9877
* 112 9878
= 9879 1
* 17 9874
* 1 9881
* 112 9877
* 5 9883
= 9884 59
= 9883 1
* 8205 8584
spec 8230 8584 8231
* 70 8584
* 148 9170
* 1 9170
= 9890 9891
refl 9889
law 9893
subst 9892 70 8205 8237 9894
= 1 9890
spec 8097 8584 8242
subst 9896 9889 9881 9897 9894
subst 9886 9889 9887 9895 9898
subst 9886 9887 9488 9888 9899
refl 9882
law 9901
subst 9885 9881 9488 9900 9902
* 8205 9874
spec 8230 9874 8231
* 70 9874
* 148 9877
* 1 9877
= 9907 9908
refl 9906
law 9910
subst 9909 70 8205 8237 9911
= 1 9907
spec 8097 9874 8242
subst 9913 9906 9876 9914 9911
subst 9880 9906 9904 9912 9915
subst 9880 9904 9882 9905 9916
subst 9880 9882 9842 9903 9917
* 127 8582
* 17 9919
* 212 8585
* 112 9921
= 9922 7861
= 9921 1
* 127 8260
* 1 9925
* 212 8262
* 5 9927
= 9928 59
= 9927 1
* 8260 127
spec 8265 127 8266
* 270 127
* 285 212
= 9934 2419
refl 9933
law 9936
subst 9935 270 8260 8271 9937
= 1 9934
spec 8278 127 8279
subst 9939 9933 9925 9940 9937
subst 9930 9933 9931 9938 9941
subst 9930 9931 9874 9932 9942
refl 9926
law 9944
subst 9929 9925 9874 9943 9945
* 8260 8260
spec 8265 8260 8266
* 270 8260
* 285 8262
= 9950 8646
refl 9949
law 9952
subst 9951 270 8260 8271 9953
= 1 9950
spec 8278 8260 8279
subst 9955 9949 9919 9956 9953
subst 9924 9949 9947 9954 9957
subst 9924 9947 9926 9948 9958
subst 9924 9926 9875 9946 9959
refl 9920
law 9961
subst 9923 9919 9875 9960 9962
spec 8169 8582 8170
subst 9873 9920 9876 9963 9964
subst 9873 9876 9842 9918 9965
refl 9869
law 9967
subst 9872 9868 9842 9966 9968
spec 8821 8582 8822
subst 9841 9869 9843 9969 9970
subst 9841 9843 9156 9867 9971
* 7937 7836
* 7957 316
= 9974 8819
refl 9973
law 9976
subst 9975 7836 8582 8686 9977
= 8973 8690
refl 9015
law 9980
subst 9979 216 7937 8855 9981
subst 9838 9973 9839 9978 9982
subst 9838 9839 9156 9972 9983
refl 9017
law 9985
subst 9837 9015 9156 9984 9986
subst 9768 9769 9708 9835 9987
refl 9018
law 9989
subst 9767 9017 9708 9988 9990
subst 9149 9761 9709 9766 9991
subst 9149 9709 9163 9760 9992
subst 9149 9163 7901 9707 9993
mp 9148 9152 9994
mp 8981 9147 9995
mp 7874 8972 9996
mp 7815 7867 9997
intro 9998
intro 9999
gen 10000
gen 10001
gen 10002
gen 10003
gen 10004
mp 1450 7805 10005
intro 10006
+ 6977 1
= 10008 6972
imp 10009 89
all 10010
imp 10011 89
+ 6982 1
= 10013 401
+ 0 17
+ 6986 112
= 10015 10016
+ 6975 127
= 440 10018
+ 6970 1
= 10020 10015
+ 7000 1
= 10022 6995
imp 10023 89
all 10024
imp 10025 89
imp 10026 7024
imp 10021 10027
imp 10019 10028
imp 1635 10029
imp 1634 10030
+ 6998 212
= 979 10032
+ 6993 1
= 10034 401
+ 7041 1
= 10036 7036
imp 10037 89
all 10038
imp 10039 89
imp 10040 7061
imp 10035 10041
imp 10033 10042
imp 375 10043
imp 1194 10044
all 10045
+ 7039 244
= 10015 10047
+ 7034 1
= 10049 401
+ 7080 1
= 10051 7075
imp 10052 89
all 10053
imp 10054 89
imp 10055 7105
imp 10050 10056
imp 10048 10057
imp 375 10058
imp 1840 10059
all 10060
all 10061
+ 7078 112
= 10015 10063
+ 7073 1
= 10065 401
+ 7124 1
= 10067 7119
imp 10068 89
all 10069
imp 10070 89
imp 10071 1281
imp 10066 10072
imp 10064 10073
imp 375 10074
imp 438 10075
all 10076
all 10077
all 10078
+ 7122 112
= 10015 10080
+ 7148 1
* 3455 212
= 10082 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 7170
imp 680 10088
imp 10081 10089
imp 375 10090
imp 438 10091
all 10092
all 10093
all 10094
all 10095
= 10015 678
* 2154 212
= 595 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 7207
imp 680 10103
imp 10097 10104
imp 375 10105
imp 438 10106
all 10107
all 10108
all 10109
all 10110
all 10111
* 2131 212
= 595 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 7234
imp 680 10118
imp 679 10119
imp 375 10120
imp 438 10121
all 10122
all 10123
all 10124
all 10125
all 10126
all 10127
spec 698 444 1535
spec 10128 0 10129
spec 10112 6986 10130
spec 10096 6982 10131
spec 10079 112 10132
spec 10062 17 10133
spec 10046 5 10134
spec 10031 1 10135
mp 438 10136 1535
mp 375 10137 1535
= 440 3707
+ 7348 7347
+ 1415 10140
= 10141 1
+ 7353 1422
+ 7297 10140
= 10144 7358
= 10140 1
+ 7352 0
add0 7352
law 10148
+ 7352 1421
* 212 3132
+ 10151 7347
+ 10151 1
= 10152 10153
refl 10150
law 10155
subst 10154 1421 0 7470 10156
+ 1 7347
= 10140 10158
refl 1422
law 10160
subst 10159 1420 7352 7459 10161
subst 10146 10150 10147 10157 10162
subst 10146 10147 7352 10149 10163
refl 10143
law 10165
subst 10145 1422 7352 10164 10166
+ 1 10140
= 10141 10168
= 1415 1
+ 0 7353
spec 3 7353 1535
+ 0 609
= 7305 2
refl 10173
law 10175
subst 10174 609 7353 7438 10176
+ 1 445
= 1415 10178
refl 610
law 10180
subst 10179 608 0 3743 10181
subst 10170 10173 10171 10177 10182
subst 10170 10171 7353 10172 10183
refl 1423
law 10185
subst 10169 610 7353 10184 10186
subst 10142 10143 7357 10167 10187
subst 10142 7357 7354 7362 10188
subst 10142 7354 6986 7444 10189
+ 10141 127
= 3901 10191
+ 7258 7257
+ 1413 10193
= 10194 1
+ 0 1417
+ 0 10193
= 10197 2
= 10193 1
+ 0 1416
+ 0 7257
= 10201 2
refl 10200
law 10203
subst 10202 1416 0 7322 10204
+ 1 7257
= 10193 10206
refl 1417
law 10208
subst 10207 1414 0 7290 10209
subst 10199 10200 853 10205 10210
subst 10199 853 0 3722 10211
refl 10196
law 10213
subst 10198 1417 0 10212 10214
+ 1 10193
= 10194 10216
= 1413 1
= 7273 2
refl 7609
law 10220
subst 10219 621 0 3782 10221
+ 1 613
= 1413 10223
refl 622
law 10225
subst 10224 620 0 3981 10226
subst 10218 7609 853 10222 10227
subst 10218 853 0 3722 10228
refl 1418
law 10230
subst 10217 622 0 10229 10231
subst 10195 10196 853 10215 10232
subst 10195 853 0 3722 10233
subst 10192 1418 0 10234 1535
subst 10139 1423 6986 10190 10235
mp 10017 10138 10236
+ 6970 5
= 10238 42
+ 621 614
+ 620 613
+ 10240 10241
= 10242 1
+ 0 632
+ 0 10241
= 10245 2
= 10241 1
= 10241 10223
refl 632
law 10249
subst 10248 631 0 7591 10250
subst 10247 7609 853 10222 10251
subst 10247 853 0 3722 10252
refl 10244
law 10254
subst 10246 632 0 10253 10255
+ 1 10241
= 10242 10257
= 10240 1
= 10240 4133
refl 630
law 10261
subst 10260 629 0 7270 10262
subst 10259 4127 853 4132 10263
subst 10259 853 0 3722 10264
refl 633
law 10266
subst 10258 630 0 10265 10267
subst 10243 10244 853 10256 10268
subst 10243 853 0 3722 10269
+ 10242 17
= 13 10271
+ 681 608
+ 608 1192
+ 10273 10274
= 10275 1
+ 7511 638
+ 5616 10274
= 10278 7518
= 10274 1
+ 0 7512
spec 3 7512 1535
+ 0 637
+ 0 1192
= 10284 2
refl 10283
law 10286
subst 10285 637 7512 7520 10287
= 10274 7524
refl 638
law 10290
subst 10289 608 0 3743 10291
subst 10280 10283 10281 10288 10292
subst 10280 10281 7512 10282 10293
refl 10277
law 10295
subst 10279 638 7512 10294 10296
+ 1 10274
= 10275 10298
= 10273 1
+ 7511 0
add0 7511
law 10302
+ 7511 608
+ 5616 608
= 10305 7518
refl 10304
law 10307
subst 10306 608 0 3743 10308
= 10273 3747
refl 636
law 10311
subst 10310 635 7511 7526 10312
subst 10300 10304 10301 10309 10313
subst 10300 10301 7511 10303 10314
refl 639
law 10316
subst 10299 636 7511 10315 10317
subst 10276 10277 7513 10297 10318
subst 10276 7513 6982 7531 10319
subst 10272 639 6982 10320 1535
subst 10239 633 0 10270 10321
mp 10014 10237 10322
= 1229 7012
imp 10324 89
all 10325
imp 10326 89
+ 7646 1
= 10328 7641
imp 10329 89
all 10330
imp 10331 89
imp 10327 10332
imp 7634 10333
= 510 1371
imp 10335 89
all 10336
imp 10337 89
+ 7671 1
= 10339 7665
imp 10340 89
all 10341
imp 10342 89
imp 10338 10343
imp 7658 10344
all 10345
= 510 7093
imp 10347 89
all 10348
imp 10349 89
+ 7697 1
= 10351 7692
imp 10352 89
all 10353
imp 10354 89
imp 10350 10355
imp 7685 10356
all 10357
all 10358
= 510 1269
imp 10360 89
all 10361
imp 10362 89
+ 7723 1
= 10364 7718
imp 10365 89
all 10366
imp 10367 89
imp 10363 10368
imp 7712 10369
all 10370
all 10371
all 10372
spec 1411 444 1535
spec 10373 448 10374
spec 10359 244 10375
spec 10346 212 10376
spec 10334 127 10377
mp 907 10378 7774
imp 1030 10327
+ 7738 1
= 10381 546
imp 10382 89
all 10383
imp 10384 89
imp 541 10385
imp 10386 89
imp 10380 10387
imp 10388 89
imp 10389 89
imp 1565 10390
imp 10391 89
imp 10392 10327
imp 377 10338
+ 7756 1
= 10395 546
imp 10396 89
all 10397
imp 10398 89
imp 541 10399
imp 10400 89
imp 10394 10401
imp 10402 89
imp 10403 89
imp 534 10404
imp 10405 89
imp 10406 10338
all 10407
spec 560 444 1535
spec 10408 212 10409
spec 10393 127 10410
mp 607 10411 1535
mp 601 10379 10412
mp 10012 10323 10413
intro 10414
intro 10415
intro 10416
intro 10417
intro 10418
intro 10419
gen 10420
gen 10421
gen 10422
gen 10423
gen 10424
gen 10425
gen 10426
gen 10427
gen 10428
mp 1443 10007 10429
intro 10430
+ 8974 8973
+ 521 10432
+ 10433 1
+ 516 10432
= 10434 10435
imp 10436 89
all 10437
imp 10438 89
+ 7825 1
= 10440 7819
imp 10441 89
all 10442
imp 10443 89
+ 7824 1
= 10445 7818
imp 10446 89
all 10447
imp 10448 89
imp 10444 10449
+ 9016 9015
* 609 112
+ 416 10452
* 51 10453
* 10454 10453
+ 10455 5
+ 10456 1
= 10457 18
imp 10458 89
all 10459
imp 10460 89
+ 10455 1
= 10462 17
imp 10463 89
all 10464
imp 10465 89
imp 10461 10466
all 10467
spec 166 7860 1535
spec 10468 7864 10469
spec 10450 10451 10470
+ 8975 521
+ 10472 1
= 10473 10435
imp 10474 89
all 10475
imp 10476 89
= 10434 10472
imp 10478 89
all 10479
imp 10480 89
+ 8987 8986
+ 7824 10482
+ 10483 1
+ 8988 7824
= 10484 10485
imp 10486 89
all 10487
imp 10488 89
+ 10485 1
= 10490 5
imp 10491 89
all 10492
imp 10493 89
= 10484 5
imp 10495 89
all 10496
imp 10497 89
imp 10494 10498
imp 10489 10499
+ 7864 10451
+ 9049 9048
+ 10455 10502
+ 10503 1
= 10504 17
imp 10505 89
all 10506
imp 10507 89
= 10504 5
imp 10509 89
all 10510
imp 10511 89
imp 108 10512
imp 10508 10513
all 10514
+ 9017 7860
+ 7860 10451
spec 125 10517 1535
spec 10515 10516 10518
spec 10500 10501 10519
= 10517 10516
= 10433 1
imp 10522 10498
spec 110 10517 1535
spec 10523 10516 10524
+ 9158 9158
+ 7935 10526
+ 7935 10527
+ 9156 10528
+ 9156 10529
= 1 10472
= 10472 1
+ 9708 9168
+ 9710 9177
= 10534 1
+ 9158 9168
+ 9156 10536
+ 9154 9177
+ 9174 10538
= 10539 9184
= 10538 1
+ 9158 9167
+ 9156 10542
+ 9154 9176
+ 9174 10544
= 10545 9184
= 10544 1
+ 9158 9166
+ 7935 10548
+ 9154 9175
+ 7963 10550
= 10551 7986
spec 9738 9158 9739
refl 10549
law 10554
subst 10552 10548 10527 10553 10555
spec 9738 9166 9739
subst 10547 10549 10528 10556 10557
refl 10543
law 10559
subst 10546 10542 10528 10558 10560
+ 9154 9184
= 10562 9756
spec 9225 9156 9226
spec 10563 9167 10564
subst 10541 10543 10529 10561 10565
refl 10537
law 10567
subst 10540 10536 10529 10566 10568
spec 9757 9168 9758
subst 10535 10537 10530 10569 10570
+ 9708 7860
+ 9710 521
= 10573 9755
refl 10572
law 10575
subst 10574 7860 9168 9701 10576
+ 1 521
= 10472 10578
refl 10516
law 10580
subst 10579 9017 9708 9988 10581
subst 10532 10572 10533 10577 10582
subst 10532 10533 10530 10571 10583
subst 10531 10516 10530 10584 10581
+ 9168 9708
+ 9177 9710
= 10587 1
+ 9167 9708
+ 9156 10589
+ 9176 9710
+ 9174 10591
= 10592 9184
= 10591 1
+ 9156 10527
+ 7935 10595
+ 7963 9184
= 10597 9289
spec 8892 9156 8893
spec 10598 10527 10599
+ 9166 9708
+ 7935 10601
+ 9175 9710
+ 7963 10603
= 10604 7986
= 10603 1
+ 9156 10526
+ 7935 10607
spec 10598 10526 10599
+ 9158 9708
+ 7935 10610
+ 9154 9710
+ 7963 10612
= 10613 7986
spec 10563 9158 10564
refl 10611
law 10616
subst 10614 10610 10607 10615 10617
spec 9235 9708 9236
subst 10606 10611 10608 10618 10619
subst 10606 10608 10595 10609 10620
refl 10602
law 10622
subst 10605 10601 10595 10621 10623
spec 9245 9708 9246
subst 10594 10602 10596 10624 10625
subst 10594 10596 10529 10600 10626
refl 10590
law 10628
subst 10593 10589 10529 10627 10629
spec 9255 9708 9267
subst 10588 10590 10530 10630 10631
+ 9168 10451
+ 9177 10432
= 10634 9253
= 10432 1
+ 9158 9156
spec 9212 9156 9213
+ 9158 9015
+ 9154 8973
= 10640 9210
refl 10639
law 10642
subst 10641 9015 9156 9984 10643
+ 1 8973
= 10432 10645
refl 10451
law 10647
subst 10646 9016 9158 9832 10648
subst 10636 10639 10637 10644 10649
subst 10636 10637 9708 10638 10650
refl 10633
law 10652
subst 10635 10451 9708 10651 10653
+ 1 10432
= 10433 10655
refl 10517
law 10657
subst 10656 7860 9168 9701 10658
subst 10522 10633 10586 10654 10659
subst 10522 10586 10530 10632 10660
subst 10522 10530 10516 10585 10661
mp 10521 10525 10662
mp 10481 10520 10663
+ 7868 521
+ 10665 1
= 10666 10435
imp 10667 89
all 10668
imp 10669 89
= 10473 10665
imp 10671 89
all 10672
imp 10673 89
+ 7884 7824
= 10490 10675
imp 10676 89
all 10677
imp 10678 89
+ 10675 1
= 10680 5
imp 10681 89
all 10682
imp 10683 89
imp 10684 10494
imp 10679 10685
+ 9050 10455
+ 10687 1
= 10688 17
imp 10689 89
all 10690
imp 10691 89
= 10688 5
imp 10693 89
all 10694
imp 10695 89
imp 108 10696
imp 10692 10697
all 10698
+ 7918 7860
spec 125 10516 1535
spec 10699 10700 10701
spec 10686 10501 10702
= 704 521
imp 10704 89
all 10705
imp 10706 89
+ 8975 1
= 10708 7868
imp 10709 89
all 10710
imp 10711 89
+ 8988 1
= 10713 7884
imp 10714 89
all 10715
imp 10716 89
= 10445 5
imp 10718 89
all 10719
imp 10720 89
+ 7884 5
= 10490 10722
imp 10723 89
all 10724
imp 10725 89
imp 10721 10726
imp 10717 10727
+ 9050 1
= 10729 9001
imp 10730 89
all 10731
imp 10732 89
+ 9050 17
+ 10734 1
+ 9001 5
= 10735 10736
imp 10737 89
all 10738
imp 10739 89
imp 108 10740
imp 10733 10741
all 10742
* 446 9066
* 450 1675
+ 10744 10745
+ 10746 1
= 10747 112
imp 10748 89
all 10749
imp 10750 89
+ 10746 17
+ 10752 1
= 10753 135
imp 10754 89
all 10755
imp 10756 89
imp 108 10757
imp 10751 10758
all 10759
all 10760
spec 144 9017 1535
spec 10761 7918 10762
spec 10743 7860 10763
spec 10728 7860 10764
= 243 5
imp 10766 89
all 10767
imp 10768 89
+ 9096 8987
+ 10770 1
+ 7880 9099
= 10771 10772
imp 10773 89
all 10774
imp 10775 89
imp 10769 10776
imp 9091 10777
spec 9120 2505 9139
spec 10778 7836 10779
mp 1405 10780 1535
mp 514 10781 1535
mp 10712 10765 10782
spec 92 7860 1535
mp 10707 10783 10784
mp 10674 10703 10785
= 10700 10501
= 10665 1
imp 10788 10684
spec 110 10700 1535
spec 10789 10501 10790
= 1 10435
= 10435 1
+ 7950 9708
+ 7966 9710
= 10795 1
+ 9156 9161
+ 7932 10797
+ 7955 9184
+ 9174 7973
= 10799 10800
+ 8024 1
+ 5 10802
= 8027 10803
all 10804
spec 34 7932 1535
spec 10805 9156 10806
spec 10801 9161 10807
+ 7949 9708
+ 7932 10809
+ 7965 9710
+ 7955 10811
= 10812 7973
= 10811 1
+ 9156 9160
+ 7935 10815
spec 10598 9160 10599
+ 7948 9708
+ 7935 10818
+ 7964 9710
+ 7963 10820
= 10821 7986
= 10820 1
+ 9156 9159
+ 7935 10824
spec 10598 9159 10599
+ 7939 9708
+ 7935 10827
+ 7959 9710
+ 7963 10829
= 10830 7986
+ 7959 9184
+ 9174 7989
= 10832 10833
spec 7999 9156 8000
spec 10834 9158 10835
refl 10828
law 10837
subst 10831 10827 10824 10836 10838
spec 8915 9708 8921
subst 10823 10828 10825 10839 10840
subst 10823 10825 10815 10826 10841
refl 10819
law 10843
subst 10822 10818 10815 10842 10844
spec 8930 9708 8931
subst 10814 10819 10816 10845 10846
subst 10814 10816 10797 10817 10847
refl 10810
law 10849
subst 10813 10809 10797 10848 10850
spec 8940 9708 8941
subst 10796 10810 10798 10851 10852
subst 10796 10798 9163 10808 10853
+ 7950 10451
+ 7966 10432
= 10856 8938
refl 10855
law 10858
subst 10857 10451 9708 10651 10859
= 10435 10655
refl 10501
law 10862
subst 10861 7864 7950 8565 10863
subst 10793 10855 10794 10860 10864
subst 10793 10794 9163 10854 10865
subst 10792 10501 9163 10866 10863
+ 7947 9168
+ 7960 9177
= 10869 1
+ 7939 9168
+ 7932 10871
+ 7959 9177
+ 7955 10873
= 10874 7973
= 10873 1
+ 7939 9167
+ 9156 10877
+ 7959 9176
+ 9174 10879
= 10880 9184
= 10879 1
+ 7939 9166
+ 7935 10883
+ 7959 9175
+ 7963 10885
= 10886 7986
spec 7991 9158 8001
refl 10884
law 10889
subst 10887 10883 9160 10888 10890
spec 7991 9166 8001
subst 10882 10884 9161 10891 10892
refl 10878
law 10894
subst 10881 10877 9161 10893 10895
spec 10834 9167 10835
subst 10876 10878 10797 10896 10897
refl 10872
law 10899
subst 10875 10871 10797 10898 10900
spec 8021 9168 8031
subst 10870 10872 10798 10901 10902
subst 10870 10798 9163 10808 10903
+ 7947 7860
+ 7960 521
= 10906 8020
refl 10905
law 10908
subst 10907 7860 9168 9701 10909
= 10665 10578
refl 10700
law 10912
subst 10911 7918 7947 8865 10913
subst 10788 10905 10868 10910 10914
subst 10788 10868 9163 10904 10915
subst 10788 9163 10501 10867 10916
mp 10787 10791 10917
mp 10670 10786 10918
mp 10477 10664 10919
mp 10439 10471 10920
intro 10921
intro 10922
gen 10923
gen 10924
gen 10925
gen 10926
gen 10927
mp 1412 10431 10928
intro 10929
+ 596 1353
+ 10931 1
+ 1357 445
+ 10933 5
= 10932 10934
* 444 1502
+ 569 10936
+ 10937 17
* 444 1497
+ 1344 10939
+ 10940 112
= 10938 10941
= 10939 0
imp 10943 89
= 445 0
imp 10944 10945
* 568 1318
* 51 10947
* 10948 10947
+ 10949 1
* 1186 1190
* 10951 1190
= 10950 10952
imp 10953 89
all 10954
imp 10955 89
imp 10944 10956
imp 10945 89
* 1186 569
* 10959 569
+ 10960 1
* 568 1311
* 51 10962
* 10963 10962
= 10961 10964
imp 10965 89
all 10966
imp 10967 89
imp 10958 10968
imp 10969 89
imp 10957 10970
imp 10971 89
imp 10972 89
imp 10946 10973
imp 10974 89
= 1344 0
imp 10976 89
= 1357 0
imp 10977 10978
* 51 1489
* 10980 1489
+ 10981 1
* 1186 1477
* 10983 1477
= 10982 10984
imp 10985 89
all 10986
imp 10987 89
imp 10977 10988
imp 10978 89
* 1186 1502
* 10991 1502
+ 10992 1
* 51 1333
* 10994 1333
= 10993 10995
imp 10996 89
all 10997
imp 10998 89
imp 10990 10999
imp 11000 89
imp 10989 11001
imp 11002 89
imp 11003 89
imp 10979 11004
imp 11005 89
* 1353 445
= 11007 0
* 10936 10939
= 11009 0
* 596 1357
= 11011 0
* 569 1344
= 11013 0
* 1333 1489
= 11015 0
* 1477 1502
= 11017 0
* 10962 10947
= 11019 0
* 1190 569
= 11021 0
= 1489 0
imp 11023 89
= 1502 0
imp 11024 11025
* 51 1759
* 11027 1759
+ 11028 1
* 1214 1476
* 11030 1476
= 11029 11031
imp 11032 89
all 11033
imp 11034 89
imp 11024 11035
imp 11025 89
* 1214 1311
* 11038 1311
+ 11039 1
* 51 2712
* 11041 2712
= 11040 11042
imp 11043 89
all 11044
imp 11045 89
imp 11037 11046
imp 11047 89
imp 11036 11048
imp 11049 89
imp 11050 89
imp 11026 11051
imp 11052 89
= 10947 0
imp 11054 89
= 569 0
imp 11055 11056
* 1187 2710
* 51 11058
* 11059 11058
+ 11060 1
* 1214 2580
* 11062 2580
= 11061 11063
imp 11064 89
all 11065
imp 11066 89
imp 11055 11067
imp 11056 89
* 1214 1333
* 11070 1333
+ 11071 1
* 1187 1757
* 51 11073
* 11074 11073
= 11072 11075
imp 11076 89
all 11077
imp 11078 89
imp 11069 11079
imp 11080 89
imp 11068 11081
imp 11082 89
imp 11083 89
imp 11057 11084
imp 11085 89
+ 1333 10962
+ 11087 112
+ 1489 10947
+ 11089 127
= 11088 11090
+ 1477 1190
+ 11092 1
+ 1502 569
+ 11094 17
= 11093 11095
= 503 7680
imp 11097 89
all 11098
imp 11099 89
imp 1662 11100
= 7094 1675
imp 11102 89
all 11103
imp 11104 89
imp 192 11105
imp 11106 89
imp 11101 11107
imp 11108 89
imp 11109 89
imp 1663 11110
imp 11111 89
imp 11096 11112
imp 11091 11113
imp 1635 11114
imp 1634 11115
imp 11086 11116
imp 11053 11117
imp 11022 11118
imp 11020 11119
imp 11018 11120
imp 11016 11121
* 2712 1759
= 11123 0
* 1476 1311
= 11125 0
* 11073 11058
= 11127 0
* 2580 1333
= 11129 0
= 1759 0
imp 11131 89
= 1311 0
imp 11132 11133
* 51 1479
* 11135 1479
+ 11136 1
* 1202 1483
* 11138 1483
= 11137 11139
imp 11140 89
all 11141
imp 11142 89
imp 11132 11143
imp 11133 89
* 1202 1757
* 11146 1757
+ 11147 1
* 51 2759
* 11149 2759
= 11148 11150
imp 11151 89
all 11152
imp 11153 89
imp 11145 11154
imp 11155 89
imp 11144 11156
imp 11157 89
imp 11158 89
imp 11134 11159
imp 11160 89
= 11058 0
imp 11162 89
= 1333 0
imp 11163 11164
* 1186 2757
* 51 11166
* 11167 11166
+ 11168 1
* 1202 1188
* 11170 1188
= 11169 11171
imp 11172 89
all 11173
imp 11174 89
imp 11163 11175
imp 11164 89
* 1202 2712
* 11178 2712
+ 11179 1
* 1186 1861
* 51 11181
* 11182 11181
= 11180 11183
imp 11184 89
all 11185
imp 11186 89
imp 11177 11187
imp 11188 89
imp 11176 11189
imp 11190 89
imp 11191 89
imp 11165 11192
imp 11193 89
+ 2712 11073
+ 11195 127
+ 1759 11058
+ 11197 212
= 11196 11198
+ 1476 2580
+ 11200 1
+ 1311 1333
+ 11202 5
= 11201 11203
= 1765 1262
imp 11205 89
all 11206
imp 11207 89
imp 746 11208
= 1270 594
imp 11210 89
all 11211
imp 11212 89
imp 192 11213
imp 11214 89
imp 11209 11215
imp 11216 89
imp 11217 89
imp 1764 11218
imp 11219 89
imp 11204 11220
imp 11199 11221
imp 375 11222
imp 1194 11223
imp 11194 11224
imp 11161 11225
imp 11130 11226
imp 11128 11227
imp 11126 11228
imp 11124 11229
all 11230
* 2759 1479
= 11232 0
* 1483 1757
= 11234 0
* 11181 11166
= 11236 0
* 1188 2712
= 11238 0
= 1479 0
imp 11240 89
= 1757 0
imp 11241 11242
* 51 1203
* 11244 1203
+ 11245 1
* 1599 1211
* 11247 1211
= 11246 11248
imp 11249 89
all 11250
imp 11251 89
imp 11241 11252
imp 11242 89
* 1599 1861
* 11255 1861
+ 11256 1
* 51 2807
* 11258 2807
= 11257 11259
imp 11260 89
all 11261
imp 11262 89
imp 11254 11263
imp 11264 89
imp 11253 11265
imp 11266 89
imp 11267 89
imp 11243 11268
imp 11269 89
= 11166 0
imp 11271 89
= 2712 0
imp 11272 11273
* 1214 2805
* 51 11275
* 11276 11275
+ 11277 1
* 1599 5008
* 11279 5008
= 11278 11280
imp 11281 89
all 11282
imp 11283 89
imp 11272 11284
imp 11273 89
* 1599 2759
* 11287 2759
+ 11288 1
* 1214 1957
* 51 11290
* 11291 11290
= 11289 11292
imp 11293 89
all 11294
imp 11295 89
imp 11286 11296
imp 11297 89
imp 11285 11298
imp 11299 89
imp 11300 89
imp 11274 11301
imp 11302 89
+ 2759 11181
+ 11304 17
+ 1479 11166
+ 11306 244
= 11305 11307
+ 1483 1188
+ 11309 1
+ 1757 2712
+ 11311 5
= 11310 11312
= 1673 450
imp 11314 89
all 11315
imp 11316 89
imp 192 11317
imp 11318 89
imp 7159 11319
imp 11320 89
imp 11321 89
imp 240 11322
imp 11323 89
imp 11313 11324
imp 11308 11325
imp 375 11326
imp 1840 11327
imp 11303 11328
imp 11270 11329
imp 11239 11330
imp 11237 11331
imp 11235 11332
imp 11233 11333
all 11334
all 11335
* 2807 1203
= 11337 0
* 1211 1861
= 11339 0
* 11290 11275
= 11341 0
* 5008 2759
= 11343 0
= 1203 0
imp 11345 89
= 1861 0
imp 11346 11347
* 51 1600
* 11349 1600
+ 11350 1
* 1699 1936
* 11352 1936
= 11351 11353
imp 11354 89
all 11355
imp 11356 89
imp 11346 11357
imp 11347 89
* 1699 1957
* 11360 1957
+ 11361 1
* 51 2850
* 11363 2850
= 11362 11364
imp 11365 89
all 11366
imp 11367 89
imp 11359 11368
imp 11369 89
imp 11358 11370
imp 11371 89
imp 11372 89
imp 11348 11373
imp 11374 89
= 11275 0
imp 11376 89
= 2759 0
imp 11377 11378
* 1202 4532
* 51 11380
* 11381 11380
+ 11382 1
* 1699 5034
* 11384 5034
= 11383 11385
imp 11386 89
all 11387
imp 11388 89
imp 11377 11389
imp 11378 89
* 1699 2807
* 11392 2807
+ 11393 1
* 1202 4524
* 51 11395
* 11396 11395
= 11394 11397
imp 11398 89
all 11399
imp 11400 89
imp 11391 11401
imp 11402 89
imp 11390 11403
imp 11404 89
imp 11405 89
imp 11379 11406
imp 11407 89
+ 2807 11290
+ 11409 17
+ 1203 11275
+ 11411 112
= 11410 11412
+ 1211 5008
+ 11414 1
+ 1861 2759
+ 11416 5
= 11415 11417
imp 11418 7207
imp 11413 11419
imp 375 11420
imp 438 11421
imp 11408 11422
imp 11375 11423
imp 11344 11424
imp 11342 11425
imp 11340 11426
imp 11338 11427
all 11428
all 11429
all 11430
* 2850 1600
= 11432 0
* 1936 1957
= 11434 0
* 11395 11380
= 11436 0
* 5034 127
= 11438 0
= 1600 0
imp 11440 89
= 1957 0
imp 11441 11442
* 51 1700
* 11444 1700
+ 11445 1
* 1800 2033
* 11447 2033
= 11446 11448
imp 11449 89
all 11450
imp 11451 89
imp 11441 11452
imp 11442 89
* 1800 4524
* 11455 4524
+ 11456 1
* 51 6573
* 11458 6573
= 11457 11459
imp 11460 89
all 11461
imp 11462 89
imp 11454 11463
imp 11464 89
imp 11453 11465
imp 11466 89
imp 11467 89
imp 11443 11468
imp 11469 89
= 11380 0
imp 11471 89
imp 11472 739
* 1599 6156
* 51 11474
* 11475 11474
+ 11476 1
* 1599 1202
* 1800 11478
* 11479 11478
= 11477 11480
imp 11481 89
all 11482
imp 11483 89
imp 11472 11484
+ 10113 1
* 1599 4574
* 51 11487
* 11488 11487
= 11486 11489
imp 11490 89
all 11491
imp 11492 89
imp 746 11493
imp 11494 89
imp 11485 11495
imp 11496 89
imp 11497 89
imp 11473 11498
imp 11499 89
+ 2850 11395
+ 11501 17
+ 1600 11380
+ 11503 112
= 11502 11504
+ 1936 5034
+ 11506 1
+ 1957 127
+ 11508 5
= 11507 11509
imp 11510 7234
imp 11505 11511
imp 375 11512
imp 438 11513
imp 11500 11514
imp 11470 11515
imp 11439 11516
imp 11437 11517
imp 11435 11518
imp 11433 11519
all 11520
all 11521
all 11522
all 11523
* 6573 1700
= 11525 0
* 2033 4524
= 11527 0
* 11487 11474
= 11529 0
= 1700 0
imp 11531 89
= 4524 0
imp 11532 11533
* 51 1801
* 11535 1801
+ 11536 1
* 1902 4457
* 11538 4457
= 11537 11539
imp 11540 89
all 11541
imp 11542 89
imp 11532 11543
imp 11533 89
* 1902 4574
* 11546 4574
+ 11547 1
* 51 6612
* 11549 6612
= 11548 11550
imp 11551 89
all 11552
imp 11553 89
imp 11545 11554
imp 11555 89
imp 11544 11556
imp 11557 89
imp 11558 89
imp 11534 11559
imp 11560 89
= 11474 0
imp 11562 89
imp 11563 739
* 1902 1186
* 1699 11565
* 51 11566
* 11567 11566
+ 11568 1
* 6280 244
= 11569 11570
imp 11571 89
all 11572
imp 11573 89
imp 11563 11574
* 2231 212
+ 11576 1
* 1699 6191
* 51 11578
* 11579 11578
= 11577 11580
imp 11581 89
all 11582
imp 11583 89
imp 746 11584
imp 11585 89
imp 11575 11586
imp 11587 89
imp 11588 89
imp 11564 11589
imp 11590 89
+ 6573 11487
+ 11592 17
+ 1700 11474
+ 11594 112
= 11593 11595
+ 2033 212
+ 11597 1
+ 4524 127
+ 11599 5
= 11598 11600
imp 11601 1983
imp 11596 11602
imp 375 11603
imp 438 11604
imp 11591 11605
imp 11561 11606
imp 1194 11607
imp 11530 11608
imp 11528 11609
imp 11526 11610
all 11611
all 11612
all 11613
all 11614
all 11615
* 6612 1801
= 11617 0
* 4457 4574
= 11619 0
* 11578 244
= 11621 0
= 1801 0
imp 11623 89
= 4574 0
imp 11624 11625
* 51 1903
* 11627 1903
+ 11628 1
* 1999 4502
* 11630 4502
= 11629 11631
imp 11632 89
all 11633
imp 11634 89
imp 11624 11635
imp 11625 89
* 1999 6191
* 11638 6191
+ 11639 1
* 1902 1699
* 51 11641
* 11642 11641
= 11640 11643
imp 11644 89
all 11645
imp 11646 89
imp 11637 11647
imp 11648 89
imp 11636 11649
imp 11650 89
imp 11651 89
imp 11626 11652
imp 11653 89
* 5453 244
= 1229 11655
imp 11656 89
all 11657
imp 11658 89
imp 1030 11659
* 1999 1202
* 1800 11661
* 51 11662
* 11663 11662
= 2830 11664
imp 11665 89
all 11666
imp 11667 89
imp 746 11668
imp 11669 89
imp 11660 11670
imp 11671 89
imp 11672 89
imp 1228 11673
imp 11674 89
+ 6612 11578
+ 11676 17
+ 1801 244
+ 11678 112
= 11677 11679
+ 4457 212
+ 11681 1
+ 4574 127
+ 11683 5
= 11682 11684
imp 11685 2080
imp 11680 11686
imp 375 11687
imp 438 11688
imp 11675 11689
imp 11654 11690
imp 1194 11691
imp 11622 11692
imp 11620 11693
imp 11618 11694
all 11695
all 11696
all 11697
all 11698
all 11699
all 11700
* 11641 1903
= 11702 0
* 4502 6191
= 11704 0
= 1903 0
imp 11706 89
= 6191 0
imp 11707 11708
* 51 2000
* 11710 2000
+ 11711 1
* 2097 4552
* 11713 4552
= 11712 11714
imp 11715 89
all 11716
imp 11717 89
imp 11707 11718
imp 11708 89
* 2097 11661
* 11721 11661
+ 11722 1
* 1999 1800
* 51 11724
* 11725 11724
= 11723 11726
imp 11727 89
all 11728
imp 11729 89
imp 11720 11730
imp 11731 89
imp 11719 11732
imp 11733 89
imp 11734 89
imp 11709 11735
imp 11736 89
= 1229 3365
imp 11738 89
all 11739
imp 11740 89
imp 1030 11741
= 2874 566
imp 11743 89
all 11744
imp 11745 89
imp 746 11746
imp 11747 89
imp 11742 11748
imp 11749 89
imp 11750 89
imp 1228 11751
imp 11752 89
+ 11641 448
+ 11754 17
+ 1903 244
+ 11756 112
= 11755 11757
+ 4502 212
+ 11759 1
+ 6191 127
+ 11761 5
= 11760 11762
imp 11763 2179
imp 11758 11764
imp 375 11765
imp 438 11766
imp 11753 11767
imp 11737 11768
imp 1194 11769
imp 1193 11770
imp 11705 11771
imp 11703 11772
all 11773
all 11774
all 11775
all 11776
all 11777
all 11778
all 11779
* 11724 2000
= 11781 0
* 4552 444
= 11783 0
= 2000 0
imp 11785 89
imp 11786 1197
* 51 2098
* 11788 2098
+ 11789 1
* 2197 4600
* 11791 4600
= 11790 11792
imp 11793 89
all 11794
imp 11795 89
imp 11786 11796
* 2197 568
* 11798 568
+ 11799 1
* 2097 1902
* 51 11801
* 11802 11801
= 11800 11803
imp 11804 89
all 11805
imp 11806 89
imp 1210 11807
imp 11808 89
imp 11797 11809
imp 11810 89
imp 11811 89
imp 11787 11812
imp 11813 89
= 2920 566
imp 11815 89
all 11816
imp 11817 89
imp 746 11818
imp 11819 89
imp 3427 11820
imp 11821 89
imp 11822 89
imp 1228 11823
imp 11824 89
+ 11724 448
+ 11826 17
+ 2000 244
+ 11828 112
= 11827 11829
+ 4552 212
+ 11831 1
= 11832 1259
imp 11833 2276
imp 11830 11834
imp 375 11835
imp 438 11836
imp 11825 11837
imp 11814 11838
imp 1194 11839
imp 1193 11840
imp 11784 11841
imp 11782 11842
all 11843
all 11844
all 11845
all 11846
all 11847
all 11848
all 11849
all 11850
* 11801 2098
= 11852 0
= 2098 0
imp 11854 89
imp 11855 1197
* 51 6258
* 11857 6258
+ 11858 1
* 2289 1187
* 11860 1187
= 11859 11861
imp 11862 89
all 11863
imp 11864 89
imp 11855 11865
* 2289 568
* 11867 568
+ 11868 1
* 2197 1999
* 51 11870
* 11871 11870
= 11869 11872
imp 11873 89
all 11874
imp 11875 89
imp 1210 11876
imp 11877 89
imp 11866 11878
imp 11879 89
imp 11880 89
imp 11856 11881
imp 11882 89
+ 11801 448
+ 11884 17
+ 2098 244
+ 11886 112
= 11885 11887
imp 1260 2357
imp 11888 11889
imp 375 11890
imp 438 11891
imp 3493 11892
imp 11883 11893
imp 1194 11894
imp 1193 11895
imp 1191 11896
imp 11853 11897
all 11898
all 11899
all 11900
all 11901
all 11902
all 11903
all 11904
all 11905
all 11906
* 11870 1187
= 11908 0
* 3534 1187
* 11910 1187
= 1201 11911
imp 11912 89
all 11913
imp 11914 89
imp 1196 11915
* 3534 568
* 11917 568
+ 11918 1
* 2289 2097
* 51 11920
* 11921 11920
= 11919 11922
imp 11923 89
all 11924
imp 11925 89
imp 1210 11926
imp 11927 89
imp 11916 11928
imp 11929 89
imp 11930 89
imp 1198 11931
imp 11932 89
+ 11870 448
+ 11934 17
= 11935 1254
imp 1260 3601
imp 11936 11937
imp 375 11938
imp 438 11939
imp 3555 11940
imp 11933 11941
imp 1194 11942
imp 1193 11943
imp 1191 11944
imp 11909 11945
all 11946
all 11947
all 11948
all 11949
all 11950
all 11951
all 11952
all 11953
all 11954
all 11955
* 3617 1187
* 11957 1187
= 1201 11958
imp 11959 89
all 11960
imp 11961 89
imp 1196 11962
* 3617 568
* 11964 568
+ 11965 1
= 11966 1216
imp 11967 89
all 11968
imp 11969 89
imp 1210 11970
imp 11971 89
imp 11963 11972
imp 11973 89
imp 11974 89
imp 1198 11975
imp 11976 89
imp 1260 3674
imp 1255 11978
imp 375 11979
imp 438 11980
imp 3638 11981
imp 11977 11982
imp 1194 11983
imp 1193 11984
imp 1191 11985
imp 1189 11986
all 11987
all 11988
all 11989
all 11990
all 11991
all 11992
all 11993
all 11994
all 11995
all 11996
all 11997
spec 1303 1187 1535
spec 11998 569 11999
spec 11956 1344 12000
spec 11907 596 12001
spec 11851 1357 12002
spec 11780 10936 12003
spec 11701 10939 12004
spec 11616 1353 12005
spec 11524 445 12006
spec 11431 112 12007
spec 11336 17 12008
spec 11231 5 12009
spec 11122 1 12010
* 1333 2396
= 12012 0
imp 2598 12013
* 1370 2387
= 12015 0
imp 375 12016
all 12017
spec 1309 568 1535
spec 12018 448 12019
spec 12014 244 12020
mp 1193 12021 1535
mp 11014 12011 12022
* 1477 2396
= 12024 0
imp 2561 12025
spec 12018 212 12019
spec 12026 127 12027
mp 1194 12028 1535
mp 11012 12023 12029
* 1502 1497
= 12031 0
* 1311 1
= 12033 0
* 10962 4760
= 12035 0
imp 12034 12036
* 5637 2396
= 12038 0
imp 375 12039
all 12040
spec 1309 444 1535
spec 12041 1502 12042
spec 12037 1497 12043
* 1311 2387
= 12045 0
imp 2561 12046
* 7092 4327
= 12048 0
imp 375 12049
all 12050
spec 1309 1187 1535
spec 12051 212 12052
spec 12047 127 12053
mp 1194 12054 1535
mp 12032 12044 12055
mp 11010 12030 12056
* 1190 4760
= 12058 0
imp 2598 12059
spec 12041 448 12042
spec 12060 244 12061
mp 1193 12062 1535
mp 11008 12057 12063
* 1757 448
= 567 12065
imp 12066 89
all 12067
imp 12068 89
imp 563 12069
= 7094 1723
imp 12071 89
all 12072
imp 12073 89
imp 192 12074
imp 12075 89
imp 12070 12076
imp 12077 89
imp 12078 89
imp 2488 12079
imp 12080 89
imp 11024 2579
imp 2579 89
* 1214 1370
* 12084 1370
+ 12085 1
= 12086 11042
imp 12087 89
all 12088
imp 12089 89
imp 12083 12090
imp 12091 89
imp 11036 12092
imp 12093 89
imp 12094 89
imp 12082 12095
imp 12096 89
imp 12081 12097
imp 1210 191
= 1724 1262
imp 12100 89
all 12101
imp 12102 89
imp 1210 12103
= 1270 1826
imp 12105 89
all 12106
imp 12107 89
imp 192 12108
imp 12109 89
imp 12104 12110
imp 12111 89
imp 12112 89
imp 12099 12113
imp 12114 89
= 2387 0
imp 11132 12116
* 1202 7085
* 12118 7085
= 11137 12119
imp 12120 89
all 12121
imp 12122 89
imp 11132 12123
imp 12116 89
* 1202 7092
* 12126 7092
+ 12127 1
= 12128 11150
imp 12129 89
all 12130
imp 12131 89
imp 12125 12132
imp 12133 89
imp 12124 12134
imp 12135 89
imp 12136 89
imp 12117 12137
imp 12138 89
imp 12115 12139
all 12140
= 1673 1200
imp 12142 89
all 12143
imp 12144 89
imp 192 12145
imp 12146 89
imp 7159 12147
imp 12148 89
imp 12149 89
imp 240 12150
imp 12151 89
= 7085 0
imp 12153 89
imp 12154 4328
* 51 7706
* 12156 7706
+ 12157 1
* 1599 1261
* 12159 1261
= 12158 12160
imp 12161 89
all 12162
imp 12163 89
imp 12154 12164
imp 4328 89
* 1599 1268
* 12167 1268
+ 12168 1
= 12169 11259
imp 12170 89
all 12171
imp 12172 89
imp 12166 12173
imp 12174 89
imp 12165 12175
imp 12176 89
imp 12177 89
imp 12155 12178
imp 12179 89
imp 12152 12180
all 12181
all 12182
= 1261 0
imp 12184 89
= 2454 0
imp 12185 12186
* 51 1664
* 12188 1664
+ 12189 1
* 1699 7153
* 12191 7153
= 12190 12192
imp 12193 89
all 12194
imp 12195 89
imp 12185 12196
imp 12186 89
* 1699 1671
* 12199 1671
+ 12200 1
* 51 3309
* 12202 3309
= 12201 12203
imp 12204 89
all 12205
imp 12206 89
imp 12198 12207
imp 12208 89
imp 12197 12209
imp 12210 89
imp 12211 89
imp 12187 12212
imp 12213 89
imp 7207 12214
all 12215
all 12216
all 12217
* 1800 276
* 12219 276
= 275 12220
imp 12221 89
all 12222
imp 12223 89
imp 269 12224
* 1800 285
* 12226 285
+ 12227 1
= 12228 291
imp 12229 89
all 12230
imp 12231 89
imp 284 12232
imp 12233 89
imp 12225 12234
imp 12235 89
imp 12236 89
imp 272 12237
imp 12238 89
imp 7234 12239
all 12240
all 12241
all 12242
all 12243
spec 308 1187 1535
spec 12244 568 12245
spec 12218 448 12246
spec 12183 244 12247
spec 12141 212 12248
spec 12098 127 12249
mp 1331 12250 1535
mp 11006 12064 12251
imp 6134 89
imp 12253 1028
* 51 1318
* 12255 1318
+ 12256 1
* 1759 444
= 12257 12258
imp 12259 89
all 12260
imp 12261 89
imp 12253 12262
* 1476 448
+ 12264 1
* 51 1311
* 12266 1311
= 12265 12267
imp 12268 89
all 12269
imp 12270 89
imp 1030 12271
imp 12272 89
imp 12263 12273
imp 12274 89
imp 12275 89
imp 12254 12276
imp 12277 89
= 1318 0
imp 12279 89
imp 12280 191
* 51 2710
* 12282 2710
+ 12283 1
* 1479 568
= 12284 12285
imp 12286 89
all 12287
imp 12288 89
imp 12280 12289
* 51 1757
* 12291 1757
= 7094 12292
imp 12293 89
all 12294
imp 12295 89
imp 192 12296
imp 12297 89
imp 12290 12298
imp 12299 89
imp 12300 89
imp 12281 12301
imp 12302 89
= 4760 0
imp 11055 12304
imp 12304 89
* 1214 5637
* 12307 5637
+ 12308 1
= 12309 11075
imp 12310 89
all 12311
imp 12312 89
imp 12306 12313
imp 12314 89
imp 11068 12315
imp 12316 89
imp 12317 89
imp 12305 12318
imp 12319 89
imp 12303 12320
= 2710 0
imp 12322 89
imp 12323 191
* 51 2757
* 12325 2757
+ 12326 1
= 12327 1262
imp 12328 89
all 12329
imp 12330 89
imp 12323 12331
* 51 1861
* 12333 1861
= 1270 12334
imp 12335 89
all 12336
imp 12337 89
imp 192 12338
imp 12339 89
imp 12332 12340
imp 12341 89
imp 12342 89
imp 12324 12343
imp 12344 89
imp 11163 2579
* 1202 1363
* 12347 1363
= 11169 12348
imp 12349 89
all 12350
imp 12351 89
imp 11163 12352
* 1202 1370
* 12354 1370
+ 12355 1
= 12356 11183
imp 12357 89
all 12358
imp 12359 89
imp 12083 12360
imp 12361 89
imp 12353 12362
imp 12363 89
imp 12364 89
imp 12346 12365
imp 12366 89
imp 12345 12367
all 12368
* 51 1957
* 12370 1957
= 1673 12371
imp 12372 89
all 12373
imp 12374 89
imp 192 12375
imp 12376 89
imp 7159 12377
imp 12378 89
imp 12379 89
imp 240 12380
imp 12381 89
= 1363 0
imp 12383 89
imp 12384 12116
* 51 7679
* 12386 7679
+ 12387 1
* 1599 7085
* 12389 7085
= 12388 12390
imp 12391 89
all 12392
imp 12393 89
imp 12384 12394
* 1599 7092
* 12396 7092
+ 12397 1
= 12398 11292
imp 12399 89
all 12400
imp 12401 89
imp 12125 12402
imp 12403 89
imp 12395 12404
imp 12405 89
imp 12406 89
imp 12385 12407
imp 12408 89
imp 12382 12409
all 12410
all 12411
* 1699 1261
* 12413 1261
= 12158 12414
imp 12415 89
all 12416
imp 12417 89
imp 12154 12418
* 1699 1268
* 12420 1268
+ 12421 1
* 51 3403
* 12423 3403
= 12422 12424
imp 12425 89
all 12426
imp 12427 89
imp 12166 12428
imp 12429 89
imp 12419 12430
imp 12431 89
imp 12432 89
imp 12155 12433
imp 12434 89
imp 7207 12435
all 12436
all 12437
all 12438
spec 12244 444 12245
spec 12439 1502 12440
spec 12412 1497 12441
spec 12369 448 12442
spec 12321 244 12443
imp 12125 562
* 51 7092
* 12446 7092
+ 12447 1
= 12448 12285
imp 12449 89
all 12450
imp 12451 89
imp 12125 12452
* 1483 444
+ 12454 1
= 12455 12292
imp 12456 89
all 12457
imp 12458 89
imp 563 12459
imp 12460 89
imp 12453 12461
imp 12462 89
imp 12463 89
imp 12445 12464
imp 12465 89
imp 12081 12466
imp 12166 1197
* 51 1268
* 12469 1268
+ 12470 1
= 12471 1204
imp 12472 89
all 12473
imp 12474 89
imp 12166 12475
* 51 1261
* 12477 1261
= 1213 12478
imp 12479 89
all 12480
imp 12481 89
imp 1210 12482
imp 12483 89
imp 12476 12484
imp 12485 89
imp 12486 89
imp 12468 12487
imp 12488 89
imp 12115 12489
all 12490
imp 12198 238
* 51 1671
* 12493 1671
+ 12494 1
= 12495 1601
imp 12496 89
all 12497
imp 12498 89
imp 12198 12499
+ 1665 1
* 51 7153
* 12502 7153
= 12501 12503
imp 12504 89
all 12505
imp 12506 89
imp 239 12507
imp 12508 89
imp 12500 12509
imp 12510 89
imp 12511 89
imp 12492 12512
imp 12513 89
imp 12152 12514
all 12515
all 12516
* 1599 1
= 12518 0
imp 12519 89
imp 12520 238
* 51 1773
* 12522 1773
+ 12523 1
* 2054 127
= 12524 12525
imp 12526 89
all 12527
imp 12528 89
imp 12520 12529
* 1699 112
* 12531 112
+ 12532 1
* 51 1766
* 12534 1766
= 12533 12535
imp 12536 89
all 12537
imp 12538 89
imp 239 12539
imp 12540 89
imp 12530 12541
imp 12542 89
imp 12543 89
imp 12521 12544
imp 12545 89
imp 7207 12546
all 12547
all 12548
all 12549
spec 356 1187 1535
spec 12550 448 12551
spec 12517 244 12552
spec 12491 212 12553
spec 12467 127 12554
mp 1331 12555 1535
mp 12278 12444 12556
mp 10975 12252 12557
mp 438 12558 1535
mp 375 12559 1535
= 11088 3707
+ 1336 1489
* 2717 244
* 2713 212
+ 12563 12564
+ 12562 12565
= 12566 1
* 127 3176
+ 12568 5618
= 1 11089
= 11089 1
+ 5618 12568
+ 3152 1
+ 1 3152
= 12573 12574
spec 15 5618 1535
spec 12575 12568 12576
+ 5618 10939
+ 3152 10947
= 12579 12573
= 10947 1
* 127 1187
* 444 12582
* 568 5212
= 12584 1
* 7370 1187
* 4018 1
* 212 4760
= 12587 12588
spec 7383 444 7384
spec 12589 1187 12590
* 7411 1187
* 596 1186
= 12593 2589
refl 12592
law 12595
subst 12594 7411 7370 7415 12596
= 1 12593
* 596 1
* 568 7398
= 12599 12600
spec 5641 127 5642
spec 12601 1187 12602
subst 12598 12592 12583 12603 12596
subst 12585 12592 12586 12597 12604
subst 12585 12586 12568 12591 12605
= 10947 4760
spec 3887 127 3888
refl 10939
law 12609
subst 12607 1497 12582 12608 12610
subst 12581 12583 12568 12606 12611
refl 12578
law 12613
subst 12580 10939 12568 12612 12614
+ 1 10947
= 11089 12616
spec 4029 244 4030
refl 10940
law 12619
subst 12617 1344 5618 12618 12620
subst 12571 12578 12572 12615 12621
subst 12571 12572 12569 12577 12622
subst 12570 10940 12569 12623 12620
+ 5618 1348
+ 3152 12565
= 12626 12573
= 12565 1
+ 0 12568
spec 3 12568 1535
+ 0 1347
+ 0 12564
= 12632 2
= 12564 1
* 3176 127
* 3212 212
= 12636 1
* 3212 1
* 568 2387
= 12638 12639
spec 5641 1187 5642
spec 12640 127 12641
subst 12637 10939 12583 12611 12642
subst 12637 12583 12568 12606 12643
= 12564 2419
= 2713 1
+ 3176 0
add0 3176
law 12648
+ 3212 1
= 3213 12650
refl 3177
law 12652
subst 12651 608 0 3743 12653
= 2713 3747
spec 3887 444 3888
refl 1334
law 12657
subst 12655 1333 3176 12656 12658
subst 12646 3177 12647 12654 12659
subst 12646 12647 3176 12649 12660
refl 1347
law 12662
subst 12645 1334 3176 12661 12663
subst 12634 12635 12568 12644 12664
refl 12631
law 12666
subst 12633 1347 12568 12665 12667
+ 1 12564
= 12565 12669
= 12563 1
= 12563 2414
= 2717 1
= 2717 4086
refl 1338
law 12675
subst 12674 1336 0 5589 12676
subst 12673 4078 853 4085 12677
subst 12673 853 0 3722 12678
refl 1346
law 12680
subst 12672 1338 0 12679 12681
subst 12671 621 0 3782 12682
refl 1348
law 12684
subst 12670 1346 0 12683 12685
subst 12628 12631 12629 12668 12686
subst 12628 12629 12568 12630 12687
refl 12625
law 12689
subst 12627 1348 12568 12688 12690
+ 1 12565
= 12566 12692
= 12562 1
+ 0 5618
spec 3 5618 1535
+ 0 1344
+ 0 1489
= 12698 2
refl 12697
law 12700
subst 12699 1344 5618 12618 12701
+ 1 1489
= 12562 12703
refl 1345
law 12705
subst 12704 1343 0 4088 12706
subst 12694 12697 12695 12702 12707
subst 12694 12695 5618 12696 12708
refl 1349
law 12710
subst 12693 1345 5618 12709 12711
subst 12567 12625 12572 12691 12712
subst 12567 12572 12569 12577 12713
subst 12567 12569 10940 12624 12714
+ 12566 127
= 3901 12716
+ 1333 1343
* 2713 244
* 2717 212
+ 12719 12720
+ 12718 12721
= 12722 1
* 212 3176
+ 12724 3132
= 1 11087
= 11087 1
+ 3132 12724
+ 1 3176
= 4204 12729
spec 15 3132 1535
spec 12730 12724 12731
+ 3132 10936
+ 3176 10962
= 12734 4204
= 10962 1
* 444 3138
* 568 3182
= 12738 1
* 5616 1187
spec 5621 1187 5622
* 681 1187
* 1344 1186
= 12743 2589
refl 12742
law 12745
subst 12744 681 5616 5629 12746
= 1 12743
spec 5636 1187 5643
subst 12748 12742 12737 12749 12746
subst 12739 12742 12740 12747 12750
subst 12739 12740 12724 12741 12751
= 10962 4760
refl 10936
law 12754
subst 12753 1502 3138 4181 12755
subst 12736 12737 12724 12752 12756
refl 12733
law 12758
subst 12735 10936 12724 12757 12759
+ 1 10962
= 11087 12761
refl 10937
law 12763
subst 12762 569 3132 4239 12764
subst 12727 12733 12728 12760 12765
subst 12727 12728 12725 12732 12766
subst 12726 10937 12725 12767 12764
+ 3132 1340
+ 3176 12721
= 12770 4204
= 12721 1
+ 12724 0
add0 12724
law 12774
+ 12724 1339
* 244 3212
+ 12777 12720
+ 12777 1
= 12778 12779
= 12720 1
= 12720 2419
refl 1339
law 12783
subst 12782 1338 0 12679 12784
subst 12781 629 0 7270 12785
refl 12776
law 12787
subst 12780 1339 0 12786 12788
+ 1 12720
= 12721 12790
= 12719 1
* 3176 212
* 3212 244
= 12794 1
spec 12640 212 12641
subst 12795 10936 12737 12756 12796
subst 12795 12737 12724 12752 12797
= 12719 2414
refl 1335
law 12800
subst 12799 1334 3176 12661 12801
subst 12792 12793 12724 12798 12802
refl 1340
law 12804
subst 12791 1335 12724 12803 12805
subst 12772 12776 12773 12789 12806
subst 12772 12773 12724 12775 12807
refl 12769
law 12809
subst 12771 1340 12724 12808 12810
+ 1 12721
= 12722 12812
= 12718 1
+ 3132 613
+ 3176 1343
= 12816 4204
refl 12815
law 12818
subst 12817 613 0 7276 12819
= 12718 7280
refl 1332
law 12822
subst 12821 569 3132 4239 12823
subst 12814 12815 4199 12820 12824
subst 12814 4199 3132 4201 12825
refl 1341
law 12827
subst 12813 1332 3132 12826 12828
subst 12723 12769 12728 12811 12829
subst 12723 12728 12725 12732 12830
subst 12723 12725 10937 12768 12831
subst 12717 1341 10937 12832 1535
subst 12561 1349 10940 12715 12833
mp 10942 12560 12834
+ 11092 5
= 12836 42
+ 613 1502
+ 1336 569
+ 12838 12839
= 12840 1
* 127 568
+ 12842 7297
= 1 11094
= 11094 1
+ 12842 445
+ 3138 569
+ 3138 1
= 12847 12848
refl 12846
law 12850
subst 12849 445 7297 7308 12851
= 11094 7312
spec 4029 127 4030
refl 10933
law 12855
subst 12853 1357 12842 12854 12856
subst 12845 12846 12843 12852 12857
subst 12844 10933 12843 12858 12856
+ 12842 1359
+ 3138 12839
= 12861 12848
= 12839 1
= 12839 7312
refl 1359
law 12865
subst 12864 1343 0 4088 12866
subst 12863 7305 7303 7311 12867
subst 12863 7303 7297 7304 12868
refl 12860
law 12870
subst 12862 1359 7297 12869 12871
+ 1 12839
= 12840 12873
= 12838 1
+ 0 12842
spec 3 12842 1535
+ 0 1357
+ 0 1502
= 12879 2
refl 12878
law 12881
subst 12880 1357 12842 12854 12882
+ 1 1502
= 12838 12884
refl 1358
law 12886
subst 12885 621 0 3782 12887
subst 12875 12878 12876 12883 12888
subst 12875 12876 12842 12877 12889
refl 1360
law 12891
subst 12874 1358 12842 12890 12892
subst 12841 12860 12843 12872 12893
subst 12841 12843 10933 12859 12894
+ 12840 17
= 13 12896
+ 1477 621
+ 1190 1343
+ 12898 12899
= 12900 1
+ 4018 5216
= 1 11092
= 11092 1
+ 4018 1353
+ 4020 1190
+ 4020 1
= 12906 12907
refl 12905
law 12909
subst 12908 1353 5216 5877 12910
+ 1 1190
= 11092 12912
refl 10931
law 12914
subst 12913 596 4018 4031 12915
subst 12904 12905 12902 12911 12916
subst 12903 10931 12902 12917 12915
+ 4018 1354
+ 4020 12899
= 12920 12907
= 12899 1
+ 5216 613
+ 5251 1343
= 12924 5830
refl 12923
law 12926
subst 12925 613 0 7276 12927
= 12899 7280
refl 1354
law 12930
subst 12929 1353 5216 5877 12931
subst 12922 12923 5825 12928 12932
subst 12922 5825 5216 5827 12933
refl 12919
law 12935
subst 12921 1354 5216 12934 12936
+ 1 12899
= 12900 12938
= 12898 1
+ 4018 0
add0 4018
law 12942
+ 4018 629
+ 4020 621
= 12945 12907
refl 12944
law 12947
subst 12946 629 0 7270 12948
= 12898 7614
refl 1352
law 12951
subst 12950 596 4018 4031 12952
subst 12940 12944 12941 12949 12953
subst 12940 12941 4018 12943 12954
refl 1355
law 12956
subst 12939 1352 4018 12955 12957
subst 12901 12919 12902 12937 12958
subst 12901 12902 10931 12918 12959
subst 12897 1355 10931 12960 1535
subst 12837 1360 10933 12895 12961
mp 10935 12835 12962
intro 12963
intro 12964
intro 12965
intro 12966
intro 12967
intro 12968
intro 12969
gen 12970
gen 12971
gen 12972
gen 12973
gen 12974
gen 12975
gen 12976
gen 12977
gen 12978
gen 12979
gen 12980
mp 1401 10930 12981
intro 12982
* 437 148
= 12984 1
* 812 59
* 8581 1
= 12987 0
= 1 69
refl 59
law 12990
subst 12989 59 0 1535 12991
mul0 812
law 12993
subst 12988 0 59 12992 12994
* 5 812
* 1 12996
* 8581 69
= 1 12998
= 12998 1
* 812 64
* 8581 225
= 13002 1
* 1 225
* 17 13004
* 5 8048
* 112 13006
= 13007 1
* 17 225
* 1 13009
* 112 8048
* 5 13011
= 13012 59
= 13011 1
* 225 17
spec 8094 17 8100
* 69 17
* 437 112
= 13018 8041
refl 13017
law 13020
subst 13019 69 225 8108 13021
= 1 13018
spec 8115 17 8121
subst 13023 13017 13009 13024 13021
subst 13014 13017 13015 13022 13025
subst 13014 13015 12996 13016 13026
refl 13010
law 13028
subst 13013 13009 12996 13027 13029
* 8205 225
spec 8230 225 8231
* 70 225
* 148 8048
* 1 8048
= 13034 13035
refl 13033
law 13037
subst 13036 70 8205 8237 13038
= 1 13034
spec 8097 225 8242
subst 13040 13033 13005 13041 13038
subst 13008 13033 13031 13039 13042
subst 13008 13031 13010 13032 13043
subst 13008 13010 12997 13030 13044
* 17 64
* 17 13046
* 112 225
* 112 13048
= 13049 7861
= 13048 1
* 1 69
* 5 437
= 13053 59
refl 13052
law 13055
subst 13054 69 225 8108 13056
* 8205 5
spec 8230 5 8231
* 70 5
* 148 17
= 13061 8205
refl 13060
law 13063
subst 13062 70 8205 8237 13064
= 1 13061
spec 8097 5 8242
subst 13066 13060 13046 13067 13064
subst 13051 13060 13058 13065 13068
subst 13051 13058 13052 13059 13069
subst 13051 13052 13004 13057 13070
refl 13047
law 13072
subst 13050 13046 13004 13071 13073
* 112 7861
= 12987 13075
spec 8119 17 8120
spec 13076 64 13077
subst 13003 13047 13005 13074 13078
subst 13003 13005 12997 13045 13079
= 12998 12987
refl 12986
law 13082
subst 13081 59 64 8208 13083
subst 13000 13001 12997 13080 13084
subst 12999 12986 12997 13085 13083
* 225 8205
* 8048 221
= 13088 1
* 1 812
* 5 13090
* 17 9157
= 13092 1
* 64 812
spec 8197 812 8199
* 59 812
* 69 8581
* 1 8581
= 13097 13098
refl 13096
law 13100
subst 13099 59 64 8208 13101
= 1 13097
spec 84 812 8213
subst 13103 13096 13091 13104 13101
subst 13093 13096 13094 13102 13105
subst 13093 13094 12997 13095 13106
* 17 8205
* 5 13108
* 17 9315
= 13110 70
= 9315 1
* 8205 17
spec 8230 17 8231
* 70 17
= 9323 8041
refl 13115
law 13117
subst 13116 70 8205 8237 13118
= 1 9323
spec 8097 17 8242
subst 13120 13115 13108 13121 13118
subst 13112 13115 13113 13119 13122
subst 13112 13113 13090 13114 13123
refl 13109
law 13125
subst 13111 13108 13090 13124 13126
spec 8094 8205 8100
subst 13089 13109 13091 13127 13128
subst 13089 13091 12997 13107 13129
* 225 70
* 8048 148
= 13132 8092
refl 13131
law 13134
subst 13133 70 8205 8237 13135
* 1 148
= 12984 13137
refl 1305
law 13139
subst 13138 69 225 8108 13140
subst 12985 13131 13087 13136 13141
subst 12985 13087 12997 13130 13142
subst 12985 12997 12986 13086 13143
subst 12985 12986 0 12995 13144
intro 13145
gen 13146
gen 13147
gen 13148
mp 1310 12983 13149
intro 13150
= 854 1254
= 1257 860
+ 1251 127
= 1060 13154
+ 1253 1
= 13156 854
imp 13157 1686
imp 13155 13158
imp 1635 13159
imp 1634 13160
imp 1632 13161
imp 1620 13162
+ 853 127
+ 1214 444
+ 13165 212
= 13164 13166
+ 1251 1
= 13168 860
imp 13169 1786
imp 13167 13170
imp 375 13171
imp 1194 13172
imp 1736 13173
imp 1720 13174
all 13175
+ 1202 568
+ 13177 244
= 854 13178
+ 13165 1
= 13180 860
imp 13181 1887
imp 13179 13182
imp 375 13183
imp 1840 13184
imp 1839 13185
imp 1821 13186
all 13187
all 13188
+ 1599 1187
+ 13190 112
= 854 13191
+ 13177 1
= 13193 860
imp 13194 1983
imp 13192 13195
imp 375 13196
imp 438 13197
imp 1935 13198
imp 1923 13199
all 13200
all 13201
all 13202
+ 1699 1186
+ 13204 112
= 854 13205
+ 1599 127
+ 13207 1
= 13208 860
imp 13209 2080
imp 13206 13210
imp 375 13211
imp 438 13212
imp 2032 13213
imp 2020 13214
all 13215
all 13216
all 13217
all 13218
+ 1800 212
+ 13220 112
= 854 13221
+ 1699 127
+ 13223 1
= 13224 860
imp 13225 2179
imp 13222 13226
imp 375 13227
imp 438 13228
imp 2130 13229
imp 2118 13230
all 13231
all 13232
all 13233
all 13234
all 13235
+ 1902 212
+ 13237 112
= 854 13238
imp 861 2276
imp 13239 13240
imp 375 13241
imp 438 13242
imp 2230 13243
imp 2218 13244
all 13245
all 13246
all 13247
all 13248
all 13249
all 13250
imp 861 2357
imp 857 13252
imp 375 13253
imp 438 13254
imp 2322 13255
imp 2310 13256
all 13257
all 13258
all 13259
all 13260
all 13261
all 13262
all 13263
spec 875 1214 1535
spec 13264 1187 13265
spec 13251 568 13266
spec 13236 244 13267
spec 13219 212 13268
spec 13203 112 13269
spec 13189 17 13270
spec 13176 5 13271
spec 13163 1 13272
mp 1564 13273 1535
mp 1570 13274 1535
mp 438 13275 1535
mp 375 13276 1535
mp 13152 13277 1535
mp 13153 13278 1535
intro 13279
+ 1253 5
+ 2 17
= 13281 13282
= 13281 973
+ 1 212
+ 13285 17
= 13281 13286
+ 1256 17
= 13281 13288
subst 13289 1186 0 1535 1535
subst 13287 444 0 1535 13290
subst 13284 448 0 1535 13291
subst 13283 127 0 1535 13292
mp 13153 13280 13293
intro 13294
+ 2 112
= 13296 13154
+ 0 444
+ 13298 112
= 13299 13154
+ 1 444
+ 13301 112
= 13302 13154
subst 13303 1186 0 1535 1535
subst 13300 444 0 1535 13304
subst 13297 448 0 1535 13305
subst 13155 127 0 1535 13306
mp 13152 13295 13307
intro 13308
mp 1570 13309 2531
intro 13310
mp 1564 13311 2557
intro 13312
mp 562 13313 2604
intro 13314
mp 739 13315 2613
mp 1281 1535 13316
intro 13317
+ 0 448
+ 13319 17
+ 1187 0
+ 13321 112
= 13320 13322
+ 568 0
+ 13324 1
= 13325 980
+ 1186 0
+ 13327 127
= 13299 13328
+ 13321 1
= 13330 973
imp 13331 1686
imp 13329 13332
imp 1635 13333
imp 1634 13334
imp 2659 13335
imp 1620 13336
+ 0 568
+ 13338 127
+ 1214 0
+ 13340 212
= 13339 13341
+ 13327 1
+ 7069 5
= 13343 13344
imp 13345 1786
imp 13342 13346
imp 375 13347
imp 1194 13348
imp 2700 13349
imp 1720 13350
all 13351
+ 0 1187
+ 13353 17
+ 1202 0
+ 13355 244
= 13354 13356
+ 13340 1
+ 13319 5
= 13358 13359
imp 13360 1887
imp 13357 13361
imp 375 13362
imp 1840 13363
imp 2747 13364
imp 1821 13365
all 13366
all 13367
+ 0 1186
+ 13369 17
+ 1599 0
+ 13371 112
= 13370 13372
+ 13355 1
+ 13298 5
= 13374 13375
imp 13376 1983
imp 13373 13377
imp 375 13378
imp 438 13379
imp 2795 13380
imp 1923 13381
all 13382
all 13383
all 13384
+ 0 1214
+ 13386 17
+ 1699 0
+ 13388 112
= 13387 13389
+ 13371 1
= 13391 980
imp 13392 2080
imp 13390 13393
imp 375 13394
imp 438 13395
imp 2841 13396
imp 2020 13397
all 13398
all 13399
all 13400
all 13401
+ 1800 0
+ 13403 112
= 973 13404
+ 13388 1
= 13406 980
imp 13407 2179
imp 13405 13408
imp 375 13409
imp 438 13410
imp 2885 13411
imp 2118 13412
all 13413
all 13414
all 13415
all 13416
all 13417
+ 1902 0
+ 13419 112
= 973 13420
imp 981 2276
imp 13421 13422
imp 375 13423
imp 438 13424
imp 2931 13425
imp 2218 13426
all 13427
all 13428
all 13429
all 13430
all 13431
all 13432
imp 981 2357
imp 976 13434
imp 375 13435
imp 438 13436
imp 2976 13437
imp 2310 13438
all 13439
all 13440
all 13441
all 13442
all 13443
all 13444
all 13445
spec 995 1214 1535
spec 13446 1187 13447
spec 13433 568 13448
spec 13418 448 13449
spec 13402 127 13450
spec 13385 112 13451
spec 13368 17 13452
spec 13352 5 13453
spec 13337 1 13454
mp 1564 13455 1535
mp 2628 13456 1535
mp 438 13457 1535
mp 375 13458 1535
mp 13323 13459 1535
mp 13326 13460 1535
intro 13461
+ 1187 1
+ 13463 5
= 13464 973
subst 13284 244 0 1535 13291
subst 13465 212 0 1535 13466
mp 13326 13462 13467
intro 13468
+ 1186 1
+ 13470 127
= 13299 13471
subst 13472 244 0 1535 13305
subst 13329 212 0 1535 13473
mp 13323 13469 13474
intro 13475
mp 2628 13476 3072
intro 13477
mp 1564 13478 3076
intro 13479
mp 590 13480 3102
mp 1281 1535 13481
intro 13482
imp 13329 13158
imp 1635 13484
imp 1634 13485
imp 6724 13486
imp 1620 13487
imp 13342 13170
imp 375 13489
imp 1194 13490
imp 6757 13491
imp 1720 13492
all 13493
imp 13357 13182
imp 375 13495
imp 1840 13496
imp 6791 13497
imp 1821 13498
all 13499
all 13500
imp 13373 13195
imp 375 13502
imp 438 13503
imp 6826 13504
imp 1923 13505
all 13506
all 13507
all 13508
= 717 2022
imp 13510 89
all 13511
imp 13512 89
imp 541 13513
= 2009 1697
imp 13515 89
all 13516
imp 13517 89
imp 541 13518
imp 13519 89
imp 13514 13520
imp 13521 89
imp 13522 89
imp 997 13523
imp 13524 89
imp 13390 13210
imp 375 13526
imp 438 13527
imp 13525 13528
imp 2020 13529
all 13530
all 13531
all 13532
all 13533
= 717 2120
imp 13535 89
all 13536
imp 13537 89
imp 541 13538
= 2107 594
imp 13540 89
all 13541
imp 13542 89
imp 541 13543
imp 13544 89
imp 13539 13545
imp 13546 89
imp 13547 89
imp 997 13548
imp 13549 89
imp 13405 13226
imp 375 13551
imp 438 13552
imp 13550 13553
imp 2118 13554
all 13555
all 13556
all 13557
all 13558
all 13559
= 717 2220
imp 13561 89
all 13562
imp 13563 89
imp 541 13564
= 2207 594
imp 13566 89
all 13567
imp 13568 89
imp 541 13569
imp 13570 89
imp 13565 13571
imp 13572 89
imp 13573 89
imp 997 13574
imp 13575 89
imp 13421 13240
imp 375 13577
imp 438 13578
imp 13576 13579
imp 2218 13580
all 13581
all 13582
all 13583
all 13584
all 13585
all 13586
= 717 2312
imp 13588 89
all 13589
imp 13590 89
imp 541 13591
= 2299 594
imp 13593 89
all 13594
imp 13595 89
imp 541 13596
imp 13597 89
imp 13592 13598
imp 13599 89
imp 13600 89
imp 997 13601
imp 13602 89
imp 976 13252
imp 375 13604
imp 438 13605
imp 13603 13606
imp 2310 13607
all 13608
all 13609
all 13610
all 13611
all 13612
all 13613
all 13614
spec 1026 1214 1535
spec 13615 1187 13616
spec 13587 568 13617
spec 13560 448 13618
spec 13534 212 13619
spec 13509 112 13620
spec 13501 17 13621
spec 13494 5 13622
spec 13488 1 13623
mp 1564 13624 1535
mp 3121 13625 1535
mp 438 13626 1535
mp 375 13627 1535
mp 13323 13628 1535
mp 13153 13629 1535
intro 13630
subst 13283 127 0 1535 13466
mp 13153 13631 13632
intro 13633
subst 13329 127 0 1535 13473
mp 13323 13634 13635
intro 13636
mp 3121 13637 4299
intro 13638
mp 1564 13639 4302
mp 1281 1535 13640
intro 13641
mp 746 13483 13642
intro 13643
dne 13644
mp 1281 1535 13645
intro 13646
mp 1030 13318 13647
intro 13648
dne 13649
intro 13650
mp 1543 13651 4334
intro 13652
mp 1197 13653 4343
mp 1281 1535 13654
intro 13655
+ 13327 17
+ 7069 112
= 13657 13658
+ 972 1
+ 444 0
+ 13661 5
= 13660 13662
+ 13340 112
+ 13319 127
= 13664 13665
+ 7069 1
+ 13324 17
= 13667 13668
imp 13669 1686
imp 13666 13670
imp 1635 13671
imp 1634 13672
imp 1632 13673
imp 4384 13674
+ 13355 127
+ 13298 212
= 13676 13677
+ 13319 1
+ 13321 5
= 13679 13680
imp 13681 1786
imp 13678 13682
imp 375 13683
imp 1194 13684
imp 1736 13685
imp 4426 13686
all 13687
+ 13371 17
+ 13338 244
= 13689 13690
+ 13298 1
+ 13327 5
= 13692 13693
imp 13694 1887
imp 13691 13695
imp 375 13696
imp 1840 13697
imp 1839 13698
imp 4470 13699
all 13700
all 13701
+ 13388 17
+ 13353 112
= 13703 13704
+ 13338 1
+ 13340 5
= 13706 13707
imp 13708 1983
imp 13705 13709
imp 375 13710
imp 438 13711
imp 1935 13712
imp 4515 13713
all 13714
all 13715
all 13716
+ 13403 17
+ 13369 112
= 13718 13719
+ 13355 5
= 1041 13721
imp 13722 2080
imp 13720 13723
imp 375 13724
imp 438 13725
imp 2032 13726
imp 4565 13727
all 13728
all 13729
all 13730
all 13731
+ 13419 17
= 13733 1039
+ 13371 5
= 1041 13735
imp 13736 2179
imp 13734 13737
imp 375 13738
imp 438 13739
imp 2130 13740
imp 4613 13741
all 13742
all 13743
all 13744
all 13745
all 13746
+ 1999 0
+ 13748 17
= 13749 1039
imp 1043 2276
imp 13750 13751
imp 375 13752
imp 438 13753
imp 2230 13754
imp 4658 13755
all 13756
all 13757
all 13758
all 13759
all 13760
all 13761
imp 1043 2357
imp 1040 13763
imp 375 13764
imp 438 13765
imp 2322 13766
imp 4705 13767
all 13768
all 13769
all 13770
all 13771
all 13772
all 13773
all 13774
spec 1057 1214 1535
spec 13775 1186 13776
spec 13762 444 13777
spec 13747 244 13778
spec 13732 212 13779
spec 13717 112 13780
spec 13702 17 13781
spec 13688 5 13782
spec 13675 1 13783
mp 4352 13784 1535
mp 1570 13785 1535
mp 438 13786 1535
mp 375 13787 1535
mp 13659 13788 1535
mp 13663 13789 1535
intro 13790
+ 568 1
+ 13792 17
= 13344 13793
= 13344 13288
+ 1 244
+ 13796 5
= 13797 13288
subst 13289 1187 0 1535 1535
subst 13798 568 0 1535 13799
subst 13795 448 0 1535 13800
subst 13794 127 0 1535 13801
mp 13663 13791 13802
intro 13803
+ 1214 1
+ 13805 112
= 13806 13665
+ 13165 112
= 13808 13665
+ 1 448
+ 13810 127
= 13808 13811
subst 13812 1187 0 1535 1535
subst 13809 568 0 1535 13813
subst 13807 448 0 1535 13814
subst 13666 127 0 1535 13815
mp 13659 13804 13816
intro 13817
mp 1570 13818 4836
intro 13819
mp 4352 13820 4858
intro 13821
mp 562 13822 2604
intro 13823
mp 739 13824 2613
mp 1281 1535 13825
intro 13826
= 1252 1060
= 1062 1259
= 13808 13164
= 1062 13288
imp 13831 1686
imp 13830 13832
imp 1635 13833
imp 1634 13834
imp 2659 13835
imp 4384 13836
+ 13177 127
+ 853 212
= 13838 13839
= 1062 13281
imp 13841 1786
imp 13840 13842
imp 375 13843
imp 1194 13844
imp 2700 13845
imp 4426 13846
all 13847
+ 13190 17
+ 853 244
= 13849 13850
+ 1251 5
= 1062 13852
imp 13853 1887
imp 13851 13854
imp 375 13855
imp 1840 13856
imp 2747 13857
imp 4470 13858
all 13859
all 13860
+ 13204 17
= 13862 1060
+ 13165 5
= 1062 13864
imp 13865 1983
imp 13863 13866
imp 375 13867
imp 438 13868
imp 2795 13869
imp 4515 13870
all 13871
all 13872
all 13873
+ 1800 1214
+ 13875 17
= 13876 1060
+ 1202 127
+ 13878 5
= 1062 13879
imp 13880 2080
imp 13877 13881
imp 375 13882
imp 438 13883
imp 2841 13884
imp 4565 13885
all 13886
all 13887
all 13888
all 13889
+ 13237 17
= 13891 1060
+ 13207 5
= 1062 13893
imp 13894 2179
imp 13892 13895
imp 375 13896
imp 438 13897
imp 2885 13898
imp 4613 13899
all 13900
all 13901
all 13902
all 13903
all 13904
+ 1999 212
+ 13906 17
= 13907 1060
imp 1064 2276
imp 13908 13909
imp 375 13910
imp 438 13911
imp 2931 13912
imp 4658 13913
all 13914
all 13915
all 13916
all 13917
all 13918
all 13919
imp 1064 2357
imp 1061 13921
imp 375 13922
imp 438 13923
imp 2976 13924
imp 4705 13925
all 13926
all 13927
all 13928
all 13929
all 13930
all 13931
all 13932
spec 1078 1214 1535
spec 13933 1186 13934
spec 13920 444 13935
spec 13905 448 13936
spec 13890 127 13937
spec 13874 112 13938
spec 13861 17 13939
spec 13848 5 13940
spec 13837 1 13941
mp 4352 13942 1535
mp 2628 13943 1535
mp 438 13944 1535
mp 375 13945 1535
mp 13828 13946 1535
mp 13829 13947 1535
intro 13948
+ 2 5
= 13950 13288
subst 13795 244 0 1535 13800
subst 13951 212 0 1535 13952
mp 13829 13949 13953
intro 13954
+ 2 127
= 13808 13956
subst 13957 244 0 1535 13814
subst 13830 212 0 1535 13958
mp 13828 13955 13959
intro 13960
mp 2628 13961 5175
intro 13962
mp 4352 13963 5179
intro 13964
mp 590 13965 3102
mp 1281 1535 13966
intro 13967
imp 13830 13670
imp 1635 13969
imp 1634 13970
imp 6724 13971
imp 4384 13972
imp 13840 13682
imp 375 13974
imp 1194 13975
imp 6757 13976
imp 4426 13977
all 13978
imp 13851 13695
imp 375 13980
imp 1840 13981
imp 6791 13982
imp 4470 13983
all 13984
all 13985
imp 13863 13709
imp 375 13987
imp 438 13988
imp 6826 13989
imp 4515 13990
all 13991
all 13992
all 13993
imp 13877 13723
imp 375 13995
imp 438 13996
imp 13525 13997
imp 4565 13998
all 13999
all 14000
all 14001
all 14002
imp 13892 13737
imp 375 14004
imp 438 14005
imp 13550 14006
imp 4613 14007
all 14008
all 14009
all 14010
all 14011
all 14012
imp 13908 13751
imp 375 14014
imp 438 14015
imp 13576 14016
imp 4658 14017
all 14018
all 14019
all 14020
all 14021
all 14022
all 14023
imp 1061 13763
imp 375 14025
imp 438 14026
imp 13603 14027
imp 4705 14028
all 14029
all 14030
all 14031
all 14032
all 14033
all 14034
all 14035
spec 1092 1214 1535
spec 14036 1186 14037
spec 14024 444 14038
spec 14013 448 14039
spec 14003 212 14040
spec 13994 112 14041
spec 13986 17 14042
spec 13979 5 14043
spec 13973 1 14044
mp 4352 14045 1535
mp 3121 14046 1535
mp 438 14047 1535
mp 375 14048 1535
mp 13828 14049 1535
mp 13663 14050 1535
intro 14051
subst 13794 127 0 1535 13952
mp 13663 14052 14053
intro 14054
subst 13830 127 0 1535 13958
mp 13828 14055 14056
intro 14057
mp 3121 14058 5996
intro 14059
mp 4352 14060 5999
mp 1281 1535 14061
intro 14062
mp 746 13968 14063
intro 14064
dne 14065
mp 1281 1535 14066
intro 14067
mp 1030 13827 14068
intro 14069
dne 14070
intro 14071
mp 1822 14072 6029
mp 1281 1535 14073
intro 14074
imp 13666 13158
imp 1635 14076
imp 1634 14077
imp 1632 14078
imp 6407 14079
= 717 1701
imp 14081 89
all 14082
imp 14083 89
imp 541 14084
= 1709 1798
imp 14086 89
all 14087
imp 14088 89
imp 541 14089
imp 14090 89
imp 14085 14091
imp 14092 89
imp 14093 89
imp 997 14094
imp 14095 89
imp 13678 13170
imp 375 14097
imp 1194 14098
imp 1736 14099
imp 14096 14100
all 14101
= 717 1802
imp 14103 89
all 14104
imp 14105 89
imp 541 14106
= 1810 1900
imp 14108 89
all 14109
imp 14110 89
imp 541 14111
imp 14112 89
imp 14107 14113
imp 14114 89
imp 14115 89
imp 997 14116
imp 14117 89
imp 13691 13182
imp 375 14119
imp 1840 14120
imp 1839 14121
imp 14118 14122
all 14123
all 14124
= 717 1904
imp 14126 89
all 14127
imp 14128 89
imp 541 14129
= 1912 1997
imp 14131 89
all 14132
imp 14133 89
imp 541 14134
imp 14135 89
imp 14130 14136
imp 14137 89
imp 14138 89
imp 997 14139
imp 14140 89
imp 13705 13195
imp 375 14142
imp 438 14143
imp 1935 14144
imp 14141 14145
all 14146
all 14147
all 14148
= 717 2001
imp 14150 89
all 14151
imp 14152 89
imp 541 14153
= 2009 2095
imp 14155 89
all 14156
imp 14157 89
imp 541 14158
imp 14159 89
imp 14154 14160
imp 14161 89
imp 14162 89
imp 997 14163
imp 14164 89
imp 13720 13210
imp 375 14166
imp 438 14167
imp 2032 14168
imp 14165 14169
all 14170
all 14171
all 14172
all 14173
= 717 2099
imp 14175 89
all 14176
imp 14177 89
imp 541 14178
= 2107 2195
imp 14180 89
all 14181
imp 14182 89
imp 541 14183
imp 14184 89
imp 14179 14185
imp 14186 89
imp 14187 89
imp 997 14188
imp 14189 89
imp 13734 13226
imp 375 14191
imp 438 14192
imp 2130 14193
imp 14190 14194
all 14195
all 14196
all 14197
all 14198
all 14199
= 717 2199
imp 14201 89
all 14202
imp 14203 89
imp 541 14204
= 2207 4647
imp 14206 89
all 14207
imp 14208 89
imp 541 14209
imp 14210 89
imp 14205 14211
imp 14212 89
imp 14213 89
imp 997 14214
imp 14215 89
imp 13750 13240
imp 375 14217
imp 438 14218
imp 2230 14219
imp 14216 14220
all 14221
all 14222
all 14223
all 14224
all 14225
all 14226
= 717 2291
imp 14228 89
all 14229
imp 14230 89
imp 541 14231
= 2299 566
imp 14233 89
all 14234
imp 14235 89
imp 541 14236
imp 14237 89
imp 14232 14238
imp 14239 89
imp 14240 89
imp 997 14241
imp 14242 89
imp 1040 13252
imp 375 14244
imp 438 14245
imp 2322 14246
imp 14243 14247
all 14248
all 14249
all 14250
all 14251
all 14252
all 14253
all 14254
spec 1122 1214 1535
spec 14255 1186 14256
spec 14227 568 14257
spec 14200 244 14258
spec 14174 212 14259
spec 14149 112 14260
spec 14125 17 14261
spec 14102 5 14262
spec 14080 1 14263
mp 6048 14264 1535
mp 1570 14265 1535
mp 438 14266 1535
mp 375 14267 1535
mp 13659 14268 1535
mp 13153 14269 1535
intro 14270
subst 13287 444 0 1535 13799
subst 13284 448 0 1535 14272
subst 13283 127 0 1535 14273
mp 13153 14271 14274
intro 14275
subst 13809 444 0 1535 13813
subst 13807 448 0 1535 14277
subst 13666 127 0 1535 14278
mp 13659 14276 14279
intro 14280
mp 1570 14281 6389
intro 14282
mp 6048 14283 6421
intro 14284
mp 562 14285 2604
intro 14286
mp 739 14287 2613
mp 1281 1535 14288
intro 14289
imp 13830 13332
imp 1635 14291
imp 1634 14292
imp 2659 14293
imp 6407 14294
imp 13840 13346
imp 375 14296
imp 1194 14297
imp 2700 14298
imp 14096 14299
all 14300
imp 13851 13361
imp 375 14302
imp 1840 14303
imp 2747 14304
imp 14118 14305
all 14306
all 14307
imp 13863 13377
imp 375 14309
imp 438 14310
imp 2795 14311
imp 14141 14312
all 14313
all 14314
all 14315
imp 13877 13393
imp 375 14317
imp 438 14318
imp 2841 14319
imp 14165 14320
all 14321
all 14322
all 14323
all 14324
imp 13892 13408
imp 375 14326
imp 438 14327
imp 2885 14328
imp 14190 14329
all 14330
all 14331
all 14332
all 14333
all 14334
imp 13908 13422
imp 375 14336
imp 438 14337
imp 2931 14338
imp 14216 14339
all 14340
all 14341
all 14342
all 14343
all 14344
all 14345
imp 1061 13434
imp 375 14347
imp 438 14348
imp 2976 14349
imp 14243 14350
all 14351
all 14352
all 14353
all 14354
all 14355
all 14356
all 14357
spec 1136 1214 1535
spec 14358 1186 14359
spec 14346 568 14360
spec 14335 448 14361
spec 14325 127 14362
spec 14316 112 14363
spec 14308 17 14364
spec 14301 5 14365
spec 14295 1 14366
mp 6048 14367 1535
mp 2628 14368 1535
mp 438 14369 1535
mp 375 14370 1535
mp 13828 14371 1535
mp 13326 14372 1535
intro 14373
subst 13284 244 0 1535 14272
subst 13465 212 0 1535 14375
mp 13326 14374 14376
intro 14377
subst 13957 244 0 1535 14277
subst 13830 212 0 1535 14379
mp 13828 14378 14380
intro 14381
mp 2628 14382 6678
intro 14383
mp 6048 14384 6682
intro 14385
mp 590 14386 3102
mp 1281 1535 14387
intro 14388
imp 13830 13158
imp 1635 14390
imp 1634 14391
imp 6724 14392
imp 6407 14393
imp 13840 13170
imp 375 14395
imp 1194 14396
imp 6757 14397
imp 14096 14398
all 14399
imp 13851 13182
imp 375 14401
imp 1840 14402
imp 6791 14403
imp 14118 14404
all 14405
all 14406
imp 13863 13195
imp 375 14408
imp 438 14409
imp 6826 14410
imp 14141 14411
all 14412
all 14413
all 14414
imp 13877 13210
imp 375 14416
imp 438 14417
imp 13525 14418
imp 14165 14419
all 14420
all 14421
all 14422
all 14423
imp 13892 13226
imp 375 14425
imp 438 14426
imp 13550 14427
imp 14190 14428
all 14429
all 14430
all 14431
all 14432
all 14433
imp 13908 13240
imp 375 14435
imp 438 14436
imp 13576 14437
imp 14216 14438
all 14439
all 14440
all 14441
all 14442
all 14443
all 14444
imp 1061 13252
imp 375 14446
imp 438 14447
imp 13603 14448
imp 14243 14449
all 14450
all 14451
all 14452
all 14453
all 14454
all 14455
all 14456
spec 1184 1214 1535
spec 14457 1186 14458
spec 14445 568 14459
spec 14434 448 14460
spec 14424 212 14461
spec 14415 112 14462
spec 14407 17 14463
spec 14400 5 14464
spec 14394 1 14465
mp 6048 14466 1535
mp 3121 14467 1535
mp 438 14468 1535
mp 375 14469 1535
mp 13828 14470 1535
mp 13153 14471 1535
intro 14472
subst 13283 127 0 1535 14375
mp 13153 14473 14474
intro 14475
subst 13830 127 0 1535 14379
mp 13828 14476 14477
intro 14478
mp 3121 14479 6908
intro 14480
mp 6048 14481 6911
mp 1281 1535 14482
intro 14483
mp 746 14389 14484
intro 14485
dne 14486
mp 1281 1535 14487
intro 14488
mp 1030 14290 14489
intro 14490
dne 14491
mp 1281 1535 14492
intro 14493
mp 1210 14075 14494
intro 14495
dne 14496
mp 1281 1535 14497
intro 14498
mp 1196 13656 14499
intro 14500
dne 14501
intro 14502
intro 14503
intro 14504
intro 14505
intro 14506
intro 14507
intro 14508
intro 14509
intro 14510
intro 14511
gen 14512
gen 14513
gen 14514
gen 14515
gen 14516
gen 14517
gen 14518
gen 14519
gen 14520
gen 14521
gen 14522
gen 14523
gen 14524
mp 1304 13151 14525
intro 14526
= 859 401
= 1059 440
+ 444 244
+ 14530 112
= 14531 979
+ 855 1
= 14533 10015
imp 14534 7024
imp 14532 14535
imp 1635 14536
imp 1634 14537
+ 568 448
+ 14539 127
= 14540 972
+ 14530 1
= 14542 401
imp 14543 7061
imp 14541 14544
imp 375 14545
imp 1194 14546
all 14547
+ 1187 444
+ 14549 17
= 14550 7069
+ 14539 1
= 14552 401
imp 14553 7105
imp 14551 14554
imp 375 14555
imp 1840 14556
all 14557
all 14558
+ 1186 568
+ 14560 17
= 14561 440
+ 14549 1
= 14563 401
imp 14564 1281
imp 14562 14565
imp 375 14566
imp 438 14567
all 14568
all 14569
all 14570
+ 1214 1187
+ 14572 17
= 14573 440
imp 680 7170
imp 14574 14575
imp 375 14576
imp 438 14577
all 14578
all 14579
all 14580
all 14581
imp 680 7207
imp 1139 14583
imp 375 14584
imp 438 14585
all 14586
all 14587
all 14588
all 14589
all 14590
spec 1170 444 1535
spec 14591 855 14592
spec 14582 858 14593
spec 14571 112 14594
spec 14559 17 14595
spec 14548 5 14596
spec 14538 1 14597
mp 438 14598 1535
mp 375 14599 1535
= 14531 3707
= 3901 13164
refl 855
law 14603
subst 14602 855 855 14604 1535
subst 14601 853 0 3722 14605
mp 14529 14600 14606
+ 855 5
= 14608 42
= 13 854
refl 858
law 14611
subst 14610 858 858 14612 1535
subst 14609 853 0 3722 14613
mp 14528 14607 14614
intro 14615
intro 14616
intro 14617
intro 14618
intro 14619
intro 14620
gen 14621
gen 14622
gen 14623
gen 14624
gen 14625
gen 14626
gen 14627
gen 14628
gen 14629
mp 1185 14527 14630
intro 14631
= 112 212
imp 14633 89
imp 238 14634
imp 14635 89
= 5 127
imp 14637 89
imp 191 14638
imp 14639 89
intro 1535
mp 240 1535 14641
mp 238 1535 1535
intro 14643
dne 14644
intro 14645
mp 1146 1535 14646
mp 191 1535 1535
intro 14648
dne 14649
intro 14650
mp 1154 14647 14651
intro 14652
mp 1157 14642 14653
intro 14654
intro 14655
mp 14637 1535 1535
intro 14657
intro 14658
mp 14639 1535 14659
intro 14660
dne 14661
mp 14637 14656 14662
intro 14663
intro 14649
mp 14639 1535 14665
intro 14666
dne 14667
mp 191 14664 14668
intro 14669
+ 212 1
= 14671 10015
= 17 212
imp 14673 89
imp 191 14674
imp 14675 89
imp 14672 14676
imp 1635 14677
+ 244 1
= 14679 401
= 5 244
imp 14681 89
imp 191 14682
imp 14683 89
imp 14680 14684
imp 375 14685
all 14686
spec 410 127 1535
spec 14687 5 14688
spec 14678 1 14689
mp 375 14690 1535
mp 680 14691 1535
mp 14640 14670 14692
intro 14693
mp 14633 1535 1535
intro 14695
intro 14696
mp 14635 1535 14697
intro 14698
dne 14699
mp 14633 14694 14700
intro 14701
intro 14644
mp 14635 1535 14703
intro 14704
dne 14705
mp 238 14702 14706
intro 14707
= 14679 979
= 127 244
imp 14710 89
imp 191 14711
imp 14712 89
imp 14709 14713
imp 271 14714
+ 448 1
= 14716 401
= 5 448
imp 14718 89
imp 191 14719
imp 14720 89
imp 14717 14721
imp 375 14722
all 14723
spec 410 212 1535
spec 14724 112 14725
spec 14715 17 14726
mp 438 14727 1535
mp 1139 14728 1535
mp 14636 14708 14729
intro 14730
intro 14731
intro 14732
intro 14733
gen 14734
gen 14735
gen 14736
gen 14737
gen 14738
gen 14739
gen 14740
mp 1171 14632 14741
intro 14742
* 51 14530
* 14744 14530
= 747 14745
imp 14746 89
all 14747
imp 14748 89
+ 127 5
= 14679 14750
= 14716 1138
* 1477 244
+ 14753 1
* 51 14539
* 14755 14539
= 14754 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 7024
imp 14752 14761
imp 14532 14762
imp 1635 14763
imp 1634 14764
+ 444 1
= 14766 910
* 51 14549
* 14768 14549
= 12265 14769
imp 14770 89
all 14771
imp 14772 89
imp 14773 7061
imp 14767 14774
imp 14541 14775
imp 375 14776
imp 1194 14777
all 14778
+ 448 5
= 13792 14780
* 51 14560
* 14782 14560
= 12455 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 7105
imp 14781 14788
imp 14551 14789
imp 375 14790
imp 1840 14791
all 14792
all 14793
+ 444 5
= 13463 14795
* 51 14572
* 14797 14572
= 1213 14798
imp 14799 89
all 14800
imp 14801 89
imp 14802 1281
imp 14796 14803
imp 14562 14804
imp 375 14805
imp 438 14806
all 14807
all 14808
all 14809
+ 568 5
= 128 14811
+ 1202 1186
* 51 14813
* 14814 14813
= 2542 14815
imp 14816 89
all 14817
imp 14818 89
imp 14819 7170
imp 14812 14820
imp 14574 14821
imp 375 14822
imp 438 14823
all 14824
all 14825
all 14826
all 14827
+ 14813 17
= 14829 440
+ 1599 1214
* 51 14831
* 14832 14831
= 7183 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 7207
imp 443 14838
imp 14830 14839
imp 375 14840
imp 438 14841
all 14842
all 14843
all 14844
all 14845
all 14846
spec 7245 855 7246
spec 14847 127 14848
spec 14828 244 14849
spec 14810 112 14850
spec 14794 17 14851
spec 14779 5 14852
spec 14765 1 14853
mp 438 14854 1535
mp 375 14855 1535
mp 14529 14856 14606
= 14780 42
spec 3 127 1535
= 13 973
add0 244
law 14861
subst 14860 977 244 14862 1535
subst 14858 979 127 14859 14863
mp 14751 14857 14864
= 14679 14530
imp 14866 89
all 14867
imp 14868 89
= 14671 212
imp 14870 89
all 14871
imp 14872 89
= 14679 244
imp 14874 89
all 14875
imp 14876 89
= 14716 5
imp 14878 89
all 14879
imp 14880 89
= 14754 450
imp 14882 89
all 14883
imp 14884 89
= 14754 2505
imp 14886 89
all 14887
imp 14888 89
imp 14885 14889
imp 14881 14890
imp 14877 14891
= 25 448
imp 14893 89
all 14894
imp 14895 89
= 14766 5
imp 14897 89
all 14898
imp 14899 89
= 12265 566
imp 14901 89
all 14902
imp 14903 89
+ 1364 1
= 14905 2505
imp 14906 89
all 14907
imp 14908 89
imp 14904 14909
imp 14900 14910
imp 14896 14911
all 14912
= 25 444
imp 14914 89
all 14915
imp 14916 89
= 12455 242
imp 14918 89
all 14919
imp 14920 89
+ 7086 1
= 14922 2505
imp 14923 89
all 14924
imp 14925 89
imp 14921 14926
imp 121 14927
imp 14917 14928
all 14929
all 14930
* 3403 127
+ 14932 1
= 14933 242
imp 14934 89
all 14935
imp 14936 89
+ 1262 1
= 14938 2505
imp 14939 89
all 14940
imp 14941 89
imp 14937 14942
imp 121 14943
imp 415 14944
all 14945
all 14946
all 14947
* 3309 127
+ 14949 1
= 14950 214
imp 14951 89
all 14952
imp 14953 89
+ 7154 1
= 14955 316
imp 14956 89
all 14957
imp 14958 89
imp 14954 14959
imp 121 14960
imp 415 14961
all 14962
all 14963
all 14964
all 14965
spec 435 444 1535
spec 14966 51 14967
spec 14948 127 14968
spec 14931 212 14969
spec 14913 127 14970
spec 14892 855 14971
spec 92 127 1535
mp 14873 14972 14973
= 13667 14530
imp 14975 89
all 14976
imp 14977 89
= 14679 7069
imp 14979 89
all 14980
imp 14981 89
= 14716 13319
imp 14983 89
all 14984
imp 14985 89
= 13679 5
imp 14987 89
all 14988
imp 14989 89
imp 14990 14881
imp 14986 14991
= 14766 17
imp 14993 89
all 14994
imp 14995 89
imp 108 14900
imp 14996 14997
all 14998
spec 125 212 1535
spec 14999 972 15000
spec 14992 855 15001
= 212 972
= 244 1
imp 15004 14881
spec 110 212 1535
spec 15005 972 15006
= 1 7069
spec 3 212 1535
refl 972
law 15010
subst 15008 972 212 15009 15011
mp 15003 15007 15012
mp 14982 15002 15013
= 14542 14530
imp 15015 89
all 15016
imp 15017 89
= 13679 14539
imp 15019 89
all 15020
imp 15021 89
= 14552 5
imp 15023 89
all 15024
imp 15025 89
imp 15026 14990
imp 15022 15027
= 13692 17
imp 15029 89
all 15030
imp 15031 89
= 13692 5
imp 15033 89
all 15034
imp 15035 89
imp 108 15036
imp 15032 15037
all 15038
spec 125 972 1535
spec 15039 855 15040
spec 15028 855 15041
= 2 444
imp 15043 89
all 15044
imp 15045 89
= 2 568
imp 15047 89
all 15048
imp 15049 89
= 13679 14811
imp 15051 89
all 15052
imp 15053 89
imp 14881 15054
imp 15050 15055
= 2 1187
imp 15057 89
all 15058
imp 15059 89
+ 10015 1
+ 1187 5
= 15061 15062
imp 15063 89
all 15064
imp 15065 89
imp 108 15066
imp 15060 15067
all 15068
= 2 112
imp 15070 89
all 15071
imp 15072 89
= 15061 135
imp 15074 89
all 15075
imp 15076 89
imp 108 15077
imp 15073 15078
all 15079
all 15080
spec 144 0 1535
spec 15081 448 15082
spec 15069 212 15083
spec 15056 212 15084
spec 97 448 1535
mp 15046 15085 15086
spec 92 212 1535
mp 14877 15087 15088
mp 14978 15042 15089
= 855 855
= 14530 1
imp 15092 15026
spec 110 855 1535
spec 15093 855 15094
mp 15091 15095 14604
mp 15018 15090 15096
mp 14978 15014 15097
mp 14869 14974 15098
mp 751 15099 7786
mp 14749 14865 15100
intro 15101
intro 15102
intro 15103
intro 15104
intro 15105
intro 15106
gen 15107
gen 15108
gen 15109
gen 15110
gen 15111
gen 15112
gen 15113
gen 15114
gen 15115
mp 1137 14743 15116
intro 15117
* 568 855
* 15119 855
= 595 15120
imp 15121 89
all 15122
imp 15123 89
+ 444 112
= 15125 858
* 1187 14530
* 15127 14530
= 1229 15128
imp 15129 89
all 15130
imp 15131 89
imp 15132 7024
imp 14534 15133
imp 15126 15134
imp 1635 15135
imp 1634 15136
+ 568 127
= 15138 855
* 1186 14539
* 15140 14539
= 567 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 7061
imp 14543 15146
imp 15139 15147
imp 375 15148
imp 1194 15149
all 15150
+ 1187 17
= 15152 14530
* 1214 14549
* 15154 14549
= 1724 15155
imp 15156 89
all 15157
imp 15158 89
imp 15159 7105
imp 14553 15160
imp 15153 15161
imp 375 15162
imp 1840 15163
all 15164
all 15165
+ 1186 17
+ 568 112
= 15167 15168
* 1202 14560
* 15170 14560
= 1827 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 1281
imp 14564 15176
imp 15169 15177
imp 375 15178
imp 438 15179
all 15180
all 15181
all 15182
+ 1214 17
+ 1187 112
= 15184 15185
= 1201 10083
imp 15187 89
all 15188
imp 15189 89
imp 15190 7170
imp 680 15191
imp 15186 15192
imp 375 15193
imp 438 15194
all 15195
all 15196
all 15197
all 15198
+ 1202 17
= 15200 678
imp 15201 10104
imp 375 15202
imp 438 15203
all 15204
all 15205
all 15206
all 15207
all 15208
spec 10128 448 10129
spec 15209 212 15210
spec 15199 858 15211
spec 15183 112 15212
spec 15166 17 15213
spec 15151 5 15214
spec 15137 1 15215
mp 438 15216 1535
mp 375 15217 1535
= 15125 3707
+ 7069 127
= 3901 15220
add0 448
law 15222
subst 15221 974 448 15223 1535
subst 15219 972 212 15009 15224
mp 909 15218 15225
mp 14528 15226 14614
= 14671 855
imp 15228 89
all 15229
imp 15230 89
= 14716 448
imp 15232 89
all 15233
imp 15234 89
= 14679 5
imp 15236 89
all 15237
imp 15238 89
= 1229 14753
imp 15240 89
all 15241
imp 15242 89
imp 15243 10327
imp 15239 15244
imp 15235 15245
= 567 12264
imp 15247 89
all 15248
imp 15249 89
imp 15250 10338
imp 14881 15251
imp 14917 15252
all 15253
= 25 568
imp 15255 89
all 15256
imp 15257 89
= 1724 7680
imp 15259 89
all 15260
imp 15261 89
imp 15262 10350
imp 121 15263
imp 15258 15264
all 15265
all 15266
= 503 7707
imp 15268 89
all 15269
imp 15270 89
imp 15271 10363
imp 121 15272
imp 415 15273
all 15274
all 15275
all 15276
imp 507 514
imp 121 15278
imp 415 15279
all 15280
all 15281
all 15282
all 15283
spec 435 51 1535
spec 15284 444 15285
spec 15277 212 15286
spec 15267 127 15287
spec 15254 212 15288
spec 15246 858 15289
mp 14877 15290 15088
= 13660 855
imp 15292 89
all 15293
imp 15294 89
= 14671 972
imp 15296 89
all 15297
imp 15298 89
= 13667 5
imp 15300 89
all 15301
imp 15302 89
imp 15303 15239
imp 14982 15304
= 14716 17
imp 15306 89
all 15307
imp 15308 89
imp 108 14881
imp 15309 15310
all 15311
spec 125 127 1535
spec 15312 979 15313
spec 15305 858 15314
= 127 979
= 212 1
imp 15317 15239
spec 110 127 1535
spec 15318 979 15319
= 1 972
refl 979
law 15322
subst 15321 979 127 14859 15323
mp 15316 15320 15324
mp 15299 15315 15325
= 14533 855
imp 15327 89
all 15328
imp 15329 89
= 14542 5
imp 15331 89
all 15332
imp 15333 89
imp 15334 15303
imp 14978 15335
= 13679 17
imp 15337 89
all 15338
imp 15339 89
imp 108 14990
imp 15340 15341
all 15342
spec 125 979 1535
spec 15343 858 15344
spec 15336 858 15345
= 2 448
imp 15347 89
all 15348
imp 15349 89
= 13667 14795
imp 15351 89
all 15352
imp 15353 89
imp 15239 15354
imp 15046 15355
= 15061 14811
imp 15357 89
all 15358
imp 15359 89
imp 108 15360
imp 15050 15361
all 15362
spec 15081 244 15082
spec 15363 127 15364
spec 15356 127 15365
spec 97 244 1535
mp 15350 15366 15367
mp 14873 15368 14973
mp 15295 15346 15369
= 858 858
= 855 1
imp 15372 15334
spec 110 858 1535
spec 15373 858 15374
mp 15371 15375 14612
mp 15330 15370 15376
mp 15295 15326 15377
mp 15231 15291 15378
mp 601 15379 10412
mp 15124 15227 15380
intro 15381
intro 15382
intro 15383
intro 15384
intro 15385
intro 15386
gen 15387
gen 15388
gen 15389
gen 15390
gen 15391
gen 15392
gen 15393
gen 15394
gen 15395
mp 1123 15118 15396
intro 15397
= 903 14745
imp 15399 89
all 15400
imp 15401 89
= 14671 908
= 7630 14756
imp 15404 89
all 15405
imp 15406 89
imp 15407 7024
imp 15403 15408
imp 14532 15409
imp 1635 15410
imp 1634 15411
= 14679 14795
= 7654 14769
imp 15414 89
all 15415
imp 15416 89
imp 15417 7061
imp 15413 15418
imp 14541 15419
imp 375 15420
imp 1194 15421
all 15422
= 14716 14811
* 2759 1187
+ 15425 1
= 15426 14783
imp 15427 89
all 15428
imp 15429 89
imp 15430 7105
imp 15424 15431
imp 14551 15432
imp 375 15433
imp 1840 15434
all 15435
all 15436
= 14766 15062
* 2807 1186
+ 15439 1
= 15440 14798
imp 15441 89
all 15442
imp 15443 89
imp 15444 1281
imp 15438 15445
imp 14562 15446
imp 375 15447
imp 438 15448
all 15449
all 15450
all 15451
+ 1186 5
= 128 15453
* 2850 1214
+ 15455 1
= 15456 14815
imp 15457 89
all 15458
imp 15459 89
imp 15460 7170
imp 15454 15461
imp 14574 15462
imp 375 15463
imp 438 15464
all 15465
all 15466
all 15467
all 15468
spec 14847 244 14848
spec 15469 127 15470
spec 15452 112 15471
spec 15437 17 15472
spec 15423 5 15473
spec 15412 1 15474
mp 438 15475 1535
mp 375 15476 1535
mp 14529 15477 14606
= 442 42
= 13 1038
subst 15480 979 127 14859 1535
subst 15479 977 244 14862 15481
mp 911 15478 15482
= 14766 14530
imp 15484 89
all 15485
imp 15486 89
= 14766 444
imp 15488 89
all 15489
imp 15490 89
= 13792 5
imp 15492 89
all 15493
imp 15494 89
= 7630 2505
imp 15496 89
all 15497
imp 15498 89
imp 7634 15499
imp 15495 15500
imp 15491 15501
= 13463 5
imp 15503 89
all 15504
imp 15505 89
imp 7658 14909
imp 15506 15507
imp 15258 15508
all 15509
= 25 1187
imp 15511 89
all 15512
imp 15513 89
= 15426 242
imp 15515 89
all 15516
imp 15517 89
imp 15518 14926
imp 121 15519
imp 15514 15520
all 15521
all 15522
spec 14948 244 14968
spec 15523 448 15524
spec 15510 244 15525
spec 15502 855 15526
spec 92 244 1535
mp 15235 15527 15528
+ 13661 1
= 15530 14530
imp 15531 89
all 15532
imp 15533 89
= 14766 13661
imp 15535 89
all 15536
imp 15537 89
= 13792 13324
imp 15539 89
all 15540
imp 15541 89
= 13325 5
imp 15543 89
all 15544
imp 15545 89
imp 15546 15495
imp 15542 15547
= 13463 17
imp 15549 89
all 15550
imp 15551 89
imp 108 15506
imp 15552 15553
all 15554
spec 125 448 1535
spec 15555 974 15556
spec 15548 855 15557
= 448 974
= 444 1
imp 15560 15495
spec 110 448 1535
spec 15561 974 15562
= 1 13661
refl 974
law 15565
subst 15564 974 448 15223 15566
mp 15559 15563 15567
mp 15538 15558 15568
= 13325 14539
imp 15570 89
all 15571
imp 15572 89
imp 15026 15546
imp 15573 15574
= 13330 17
imp 15576 89
all 15577
imp 15578 89
= 13330 5
imp 15580 89
all 15581
imp 15582 89
imp 108 15583
imp 15579 15584
all 15585
spec 125 974 1535
spec 15586 855 15587
spec 15575 855 15588
= 2 244
imp 15590 89
all 15591
imp 15592 89
= 13792 568
imp 15594 89
all 15595
imp 15596 89
= 13325 14811
imp 15598 89
all 15599
imp 15600 89
imp 97 15601
imp 15597 15602
= 13463 1187
imp 15604 89
all 15605
imp 15606 89
+ 15152 1
= 15608 15062
imp 15609 89
all 15610
imp 15611 89
imp 108 15612
imp 15607 15613
all 15614
= 13470 112
imp 15616 89
all 15617
imp 15618 89
+ 15167 1
= 15620 135
imp 15621 89
all 15622
imp 15623 89
imp 108 15624
imp 15619 15625
all 15626
all 15627
spec 144 448 1535
spec 15628 448 15629
spec 15615 0 15630
spec 15603 212 15631
spec 92 448 1535
mp 15491 15632 15633
spec 97 212 1535
mp 15593 15634 15635
mp 15534 15589 15636
mp 15018 15637 15096
mp 15534 15569 15638
mp 15487 15529 15639
mp 907 15640 7774
mp 15402 15483 15641
intro 15642
intro 15643
intro 15644
intro 15645
intro 15646
intro 15647
gen 15648
gen 15649
gen 15650
gen 15651
gen 15652
gen 15653
gen 15654
gen 15655
gen 15656
mp 1093 15398 15657
intro 15658
+ 15120 1
= 15660 14745
imp 15661 89
all 15662
imp 15663 89
= 2 1063
= 2 1059
+ 15128 1
= 15667 14756
imp 15668 89
all 15669
imp 15670 89
imp 15671 7024
imp 15666 15672
imp 14532 15673
imp 1635 15674
imp 1634 15675
+ 14530 5
= 2 15677
+ 15141 1
= 15679 14769
imp 15680 89
all 15681
imp 15682 89
imp 15683 7061
imp 15678 15684
imp 14541 15685
imp 375 15686
imp 1194 15687
all 15688
+ 14539 5
= 2 15690
+ 15155 1
= 15692 14783
imp 15693 89
all 15694
imp 15695 89
imp 15696 7105
imp 15691 15697
imp 14551 15698
imp 375 15699
imp 1840 15700
all 15701
all 15702
+ 14549 5
= 2 15704
+ 15171 1
= 15706 14798
imp 15707 89
all 15708
imp 15709 89
imp 15710 1281
imp 15705 15711
imp 14562 15712
imp 375 15713
imp 438 15714
all 15715
all 15716
all 15717
+ 14560 5
= 128 15719
* 1599 14572
* 15721 14572
+ 15722 1
= 15723 14815
imp 15724 89
all 15725
imp 15726 89
imp 15727 7170
imp 15720 15728
imp 14574 15729
imp 375 15730
imp 438 15731
all 15732
all 15733
all 15734
all 15735
spec 14847 858 14848
spec 15736 0 15737
spec 15718 112 15738
spec 15703 17 15739
spec 15689 5 15740
spec 15676 1 15741
mp 438 15742 1535
mp 375 15743 1535
mp 14529 15744 14606
= 13 1059
subst 15746 853 0 3722 1535
subst 7506 858 858 14612 15747
mp 15665 15745 15748
* 51 14811
* 15750 14811
= 15667 15751
imp 15752 89
all 15753
imp 15754 89
imp 14889 15755
imp 7634 15756
+ 568 17
* 1186 15758
* 15759 15758
+ 15760 1
* 51 15062
* 15762 15062
= 15761 15763
imp 15764 89
all 15765
imp 15766 89
imp 14909 15767
imp 7658 15768
all 15769
* 1214 15152
* 15771 15152
+ 15772 1
* 51 135
* 15774 135
= 15773 15775
imp 15776 89
all 15777
imp 15778 89
imp 14926 15779
imp 15518 15780
all 15781
all 15782
* 1202 133
* 15784 133
+ 15785 1
= 15786 15775
imp 15787 89
all 15788
imp 15789 89
imp 14942 15790
imp 14937 15791
all 15792
all 15793
all 15794
* 1599 133
* 15796 133
+ 15797 1
= 15798 840
imp 15799 89
all 15800
imp 15801 89
imp 14959 15802
imp 14954 15803
all 15804
all 15805
all 15806
all 15807
spec 851 444 1535
spec 15808 51 15809
spec 15795 244 15810
spec 15783 448 15811
spec 15770 127 15812
spec 15757 212 15813
mp 907 15814 7774
mp 751 15815 7786
mp 15664 15749 15816
intro 15817
intro 15818
intro 15819
intro 15820
intro 15821
intro 15822
gen 15823
gen 15824
gen 15825
gen 15826
gen 15827
gen 15828
gen 15829
gen 15830
gen 15831
mp 1079 15659 15832
intro 15833
imp 15403 7024
imp 15126 15835
imp 1635 15836
imp 1634 15837
imp 15243 15838
imp 7634 15839
imp 15413 7061
imp 15139 15841
imp 375 15842
imp 1194 15843
imp 15250 15844
imp 7658 15845
all 15846
= 15426 1200
imp 15848 89
all 15849
imp 15850 89
= 1724 12454
imp 15852 89
all 15853
imp 15854 89
imp 15424 7105
imp 15153 15856
imp 375 15857
imp 1840 15858
imp 15855 15859
imp 15851 15860
all 15861
all 15862
= 15440 1216
imp 15864 89
all 15865
imp 15866 89
= 1827 1212
imp 15868 89
all 15869
imp 15870 89
imp 15438 1281
imp 15169 15872
imp 375 15873
imp 438 15874
imp 15871 15875
imp 15867 15876
all 15877
all 15878
all 15879
= 15456 1697
imp 15881 89
all 15882
imp 15883 89
imp 15454 7170
imp 15186 15885
imp 375 15886
imp 438 15887
imp 15190 15888
imp 15884 15889
all 15890
all 15891
all 15892
all 15893
* 6573 1202
+ 15895 1
= 15896 1798
imp 15897 89
all 15898
imp 15899 89
+ 1214 5
= 128 15901
imp 15902 7207
imp 15201 15903
imp 375 15904
imp 438 15905
imp 10102 15906
imp 15900 15907
all 15908
all 15909
all 15910
all 15911
all 15912
* 3556 448
+ 15914 1
= 15915 1900
imp 15916 89
all 15917
imp 15918 89
+ 1599 17
= 15920 678
imp 911 7234
imp 15921 15922
imp 375 15923
imp 438 15924
imp 10117 15925
imp 15919 15926
all 15927
all 15928
all 15929
all 15930
all 15931
all 15932
* 6274 448
+ 15934 1
= 15935 566
imp 15936 89
all 15937
imp 15938 89
= 595 11576
imp 15940 89
all 15941
imp 15942 89
imp 911 1983
imp 909 15944
imp 375 15945
imp 438 15946
imp 15943 15947
imp 15939 15948
all 15949
all 15950
all 15951
all 15952
all 15953
all 15954
all 15955
spec 970 444 1535
spec 15956 448 15957
spec 15933 244 15958
spec 15913 212 15959
spec 15894 127 15960
spec 15880 112 15961
spec 15863 17 15962
spec 15847 5 15963
spec 15840 1 15964
mp 907 15965 7774
mp 601 15966 10412
mp 438 15967 1535
mp 375 15968 1535
mp 909 15969 15225
mp 911 15970 15482
intro 15971
intro 15972
intro 15973
intro 15974
intro 15975
intro 15976
gen 15977
gen 15978
gen 15979
gen 15980
gen 15981
gen 15982
gen 15983
gen 15984
gen 15985
mp 1058 15834 15986
intro 15987
= 567 15120
imp 15989 89
all 15990
imp 15991 89
+ 448 112
= 1138 15993
+ 244 112
= 15995 1258
= 1724 15128
imp 15997 89
all 15998
imp 15999 89
imp 16000 7024
imp 14534 16001
imp 15996 16002
imp 1635 16003
imp 1634 16004
+ 448 127
= 16006 1256
= 1827 15141
imp 16008 89
all 16009
imp 16010 89
imp 16011 7061
imp 14543 16012
imp 16007 16013
imp 375 16014
imp 1194 16015
all 16016
+ 444 17
= 16018 1253
= 1201 15155
imp 16020 89
all 16021
imp 16022 89
imp 16023 7105
imp 14553 16024
imp 16019 16025
imp 375 16026
imp 1840 16027
all 16028
all 16029
+ 1186 112
= 15758 16031
= 1598 15171
imp 16033 89
all 16034
imp 16035 89
imp 16036 1281
imp 14564 16037
imp 16032 16038
imp 375 16039
imp 438 16040
all 16041
all 16042
all 16043
+ 1214 112
= 15152 16045
= 1698 10083
imp 16047 89
all 16048
imp 16049 89
imp 16050 7170
imp 680 16051
imp 16046 16052
imp 375 16053
imp 438 16054
all 16055
all 16056
all 16057
all 16058
= 15167 678
imp 16060 10104
imp 375 16061
imp 438 16062
all 16063
all 16064
all 16065
all 16066
all 16067
spec 10128 212 10129
spec 16068 448 16069
spec 16059 858 16070
spec 16044 112 16071
spec 16030 17 16072
spec 16017 5 16073
spec 16005 1 16074
mp 438 16075 1535
mp 375 16076 1535
= 15995 3707
+ 13661 127
= 3901 16079
subst 16080 972 212 15009 1535
subst 16078 974 448 15223 16081
mp 15994 16077 16082
mp 14528 16083 14614
= 14716 855
imp 16085 89
all 16086
imp 16087 89
= 1724 7629
imp 16089 89
all 16090
imp 16091 89
= 1724 7012
imp 16093 89
all 16094
imp 16095 89
imp 16092 16096
imp 14900 16097
imp 15597 16098
= 1827 7653
imp 16100 89
all 16101
imp 16102 89
imp 16103 10338
imp 15495 16104
imp 15514 16105
all 16106
= 25 1186
imp 16108 89
all 16109
imp 16110 89
= 1201 7680
imp 16112 89
all 16113
imp 16114 89
imp 16115 10350
imp 121 16116
imp 16111 16117
all 16118
all 16119
spec 15277 448 15286
spec 16120 244 16121
spec 16107 448 16122
spec 16099 858 16123
mp 15491 16124 15633
+ 974 1
= 16126 855
imp 16127 89
all 16128
imp 16129 89
= 14716 974
imp 16131 89
all 16132
imp 16133 89
= 15530 5
imp 16135 89
all 16136
imp 16137 89
imp 16138 14900
imp 15538 16139
= 13792 17
imp 16141 89
all 16142
imp 16143 89
imp 108 15495
imp 16144 16145
all 16146
spec 125 244 1535
spec 16147 977 16148
spec 16140 858 16149
= 244 977
= 448 1
imp 16152 14900
spec 110 244 1535
spec 16153 977 16154
= 1 974
refl 977
law 16157
subst 16156 977 244 14862 16158
mp 16151 16155 16159
mp 16134 16150 16160
imp 15334 16138
imp 15534 16162
= 13325 17
imp 16164 89
all 16165
imp 16166 89
imp 108 15546
imp 16167 16168
all 16169
spec 125 977 1535
spec 16170 858 16171
spec 16163 858 16172
= 2 212
imp 16174 89
all 16175
imp 16176 89
= 15530 14795
imp 16178 89
all 16179
imp 16180 89
imp 97 16181
imp 15491 16182
+ 15758 1
= 16184 14811
imp 16185 89
all 16186
imp 16187 89
imp 108 16188
imp 15597 16189
all 16190
= 13463 112
imp 16192 89
all 16193
imp 16194 89
= 15608 135
imp 16196 89
all 16197
imp 16198 89
imp 108 16199
imp 16195 16200
all 16201
all 16202
spec 144 244 1535
spec 16203 244 16204
spec 16191 0 16205
spec 16183 127 16206
mp 15235 16207 15528
spec 97 127 1535
mp 16177 16208 16209
mp 16130 16173 16210
mp 15330 16211 15376
mp 16130 16161 16212
mp 16088 16125 16213
imp 1210 16096
imp 16215 10387
imp 16216 89
imp 16217 89
imp 1721 16218
imp 16219 89
imp 16220 16096
spec 10408 448 10409
spec 16221 244 16222
mp 589 16223 1535
mp 574 16214 16224
mp 15992 16084 16225
intro 16226
intro 16227
intro 16228
intro 16229
intro 16230
intro 16231
gen 16232
gen 16233
gen 16234
gen 16235
gen 16236
gen 16237
gen 16238
gen 16239
gen 16240
mp 1027 15988 16241
intro 16242
imp 14752 7024
imp 15996 16244
imp 1635 16245
imp 1634 16246
imp 16092 16247
imp 14885 16248
imp 14767 7061
imp 16007 16250
imp 375 16251
imp 1194 16252
imp 16103 16253
imp 14904 16254
all 16255
= 12455 1723
imp 16257 89
all 16258
imp 16259 89
= 1201 15425
imp 16261 89
all 16262
imp 16263 89
imp 14781 7105
imp 16019 16265
imp 375 16266
imp 1840 16267
imp 16264 16268
imp 16260 16269
all 16270
all 16271
= 1213 1826
imp 16273 89
all 16274
imp 16275 89
= 1598 15439
imp 16277 89
all 16278
imp 16279 89
imp 14796 1281
imp 16032 16281
imp 375 16282
imp 438 16283
imp 16280 16284
imp 16276 16285
all 16286
all 16287
all 16288
= 2542 1200
imp 16290 89
all 16291
imp 16292 89
imp 14812 7170
imp 16046 16294
imp 375 16295
imp 438 16296
imp 16050 16297
imp 16293 16298
all 16299
all 16300
all 16301
all 16302
= 4415 1216
imp 16304 89
all 16305
imp 16306 89
= 128 15062
imp 16308 7207
imp 16060 16309
imp 375 16310
imp 438 16311
imp 10102 16312
imp 16307 16313
all 16314
all 16315
all 16316
all 16317
all 16318
= 15915 1697
imp 16320 89
all 16321
imp 16322 89
= 15184 678
imp 16324 15922
imp 375 16325
imp 438 16326
imp 10117 16327
imp 16323 16328
all 16329
all 16330
all 16331
all 16332
all 16333
all 16334
spec 15956 212 15957
spec 16335 127 16336
spec 16319 448 16337
spec 16303 244 16338
spec 16289 112 16339
spec 16272 17 16340
spec 16256 5 16341
spec 16249 1 16342
mp 751 16343 7786
mp 574 16344 16224
mp 438 16345 1535
mp 375 16346 1535
mp 15994 16347 16082
mp 14751 16348 14864
intro 16349
intro 16350
intro 16351
intro 16352
intro 16353
intro 16354
gen 16355
gen 16356
gen 16357
gen 16358
gen 16359
gen 16360
gen 16361
gen 16362
gen 16363
mp 996 16243 16364
intro 16365
imp 15403 1663
imp 15126 16367
imp 1635 16368
imp 1634 16369
imp 15243 16370
imp 7634 16371
imp 15413 1764
imp 15139 16373
imp 375 16374
imp 1194 16375
imp 15250 16376
imp 7658 16377
all 16378
imp 15424 240
imp 15153 16380
imp 375 16381
imp 1840 16382
imp 15855 16383
imp 15851 16384
all 16385
all 16386
imp 15438 240
imp 15169 16388
imp 375 16389
imp 438 16390
imp 15871 16391
imp 15867 16392
all 16393
all 16394
all 16395
imp 15454 240
imp 15186 16397
imp 375 16398
imp 438 16399
imp 15190 16400
imp 15884 16401
all 16402
all 16403
all 16404
all 16405
imp 15902 240
imp 15201 16407
imp 375 16408
imp 438 16409
imp 10102 16410
imp 15900 16411
all 16412
all 16413
all 16414
all 16415
all 16416
imp 15921 912
imp 375 16418
imp 438 16419
imp 10117 16420
imp 15919 16421
all 16422
all 16423
all 16424
all 16425
all 16426
all 16427
imp 15943 915
imp 15939 16429
all 16430
all 16431
all 16432
all 16433
all 16434
all 16435
all 16436
spec 925 444 1535
spec 16437 448 16438
spec 16428 244 16439
spec 16417 212 16440
spec 16406 127 16441
spec 16396 112 16442
spec 16387 17 16443
spec 16379 5 16444
spec 16372 1 16445
mp 907 16446 1535
mp 601 16447 1535
mp 438 16448 1535
mp 375 16449 1535
mp 909 16450 1535
mp 911 16451 1535
mp 239 16452 1535
intro 16453
mp 240 1535 16454
= 212 908
= 127 910
* 51 15125
* 16458 15125
+ 16459 1
* 568 908
* 16461 908
= 16460 16462
imp 16463 89
all 16464
imp 16465 89
* 51 15138
* 16467 15138
+ 16468 1
* 1187 14795
* 16470 14795
= 16469 16471
imp 16472 89
all 16473
imp 16474 89
= 503 7012
imp 16476 89
all 16477
imp 16478 89
imp 16475 16479
imp 7634 16480
* 51 15152
* 16482 15152
+ 16483 1
* 1186 14811
* 16485 14811
= 16484 16486
imp 16487 89
all 16488
imp 16489 89
imp 16490 10338
imp 7658 16491
all 16492
* 51 15167
* 16494 15167
+ 16495 1
* 1214 135
* 16497 135
= 16496 16498
imp 16499 89
all 16500
imp 16501 89
imp 16502 10350
imp 7685 16503
all 16504
all 16505
* 51 133
* 16507 133
+ 16508 1
* 1202 135
* 16510 135
= 16509 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 10363
imp 7712 16516
all 16517
all 16518
all 16519
= 16509 840
imp 16521 89
all 16522
imp 16523 89
imp 16524 514
imp 1405 16525
all 16526
all 16527
all 16528
all 16529
spec 955 51 1535
spec 16530 444 16531
spec 16520 448 16532
spec 16506 244 16533
spec 16493 17 16534
spec 16481 5 16535
mp 907 16536 1535
= 16469 7012
imp 16538 89
all 16539
imp 16540 89
= 3060 14753
imp 16542 89
all 16543
imp 16544 89
subst 16545 212 908 1535 1535
subst 16541 127 910 1535 16546
mp 16466 16537 16547
intro 16548
imp 191 16456
imp 15403 16550
= 244 14795
imp 191 16552
imp 15413 16553
all 16554
= 14716 18
= 448 18
imp 191 16557
imp 16556 16558
all 16559
all 16560
spec 399 127 1535
spec 16561 244 16562
spec 16555 5 16563
spec 16551 1 16564
mp 911 16565 1535
mp 191 16566 1535
mp 16457 16549 16567
intro 16568
= 14766 858
= 244 14766
imp 739 16571
imp 16570 16572
= 448 13792
imp 376 16574
imp 14781 16575
all 16576
= 13463 18
= 17 13463
imp 376 16579
imp 16578 16580
all 16581
all 16582
spec 392 448 1535
spec 16583 212 16584
spec 16577 112 16585
spec 16573 17 16586
mp 909 16587 1535
mp 1661 16588 1535
mp 16456 16569 16589
intro 16590
mp 191 16591 16453
intro 16592
imp 192 739
imp 271 16594
spec 384 112 1535
spec 16595 17 16596
mp 438 16597 1535
mp 239 16598 1535
mp 1661 16593 16599
intro 16600
mp 648 1535 16601
= 448 678
= 244 128
* 568 442
* 16605 442
+ 16606 1
* 51 858
* 16608 858
= 16607 16609
imp 16610 89
all 16611
imp 16612 89
* 1187 439
* 16614 439
+ 16615 1
* 51 14780
* 16617 14780
= 16616 16618
imp 16619 89
all 16620
imp 16621 89
* 7667 17
+ 16623 1
= 16624 2505
imp 16625 89
all 16626
imp 16627 89
imp 16622 16628
imp 15243 16629
* 1186 908
* 16631 908
+ 16632 1
* 51 14795
* 16634 14795
= 16633 16635
imp 16636 89
all 16637
imp 16638 89
imp 16639 14909
imp 15250 16640
all 16641
= 243 12454
imp 16643 89
all 16644
imp 16645 89
* 1214 16018
* 16647 16018
+ 16648 1
= 16649 15775
imp 16650 89
all 16651
imp 16652 89
imp 16653 14926
imp 16646 16654
all 16655
all 16656
= 243 14932
imp 16658 89
all 16659
imp 16660 89
imp 15790 14942
imp 16661 16662
all 16663
all 16664
all 16665
= 215 14949
imp 16667 89
all 16668
imp 16669 89
imp 15802 14959
imp 16670 16671
all 16672
all 16673
all 16674
all 16675
spec 955 444 1535
spec 16676 51 16677
spec 16666 127 16678
spec 16657 212 16679
spec 16642 1 16680
spec 16630 112 16681
mp 601 16682 1535
= 16616 2505
imp 16684 89
all 16685
imp 16686 89
subst 7747 244 128 1535 1535
subst 16687 448 678 1535 16688
mp 16613 16683 16689
intro 16690
= 448 14671
imp 238 16692
imp 15403 16693
= 444 14679
imp 376 16695
imp 15413 16696
all 16697
= 17 14716
imp 376 16699
imp 16556 16700
all 16701
all 16702
spec 392 127 1535
spec 16703 244 16704
spec 16698 5 16705
spec 16694 1 16706
mp 911 16707 1535
mp 376 16708 1535
mp 16604 16691 16709
intro 16710
= 444 858
imp 191 16712
imp 16570 16713
= 568 14780
imp 191 16715
imp 14781 16716
all 16717
= 1187 18
imp 191 16719
imp 16578 16720
all 16721
all 16722
spec 399 448 1535
spec 16723 212 16724
spec 16718 112 16725
spec 16714 17 16726
mp 909 16727 1535
mp 238 16728 1535
mp 16603 16711 16729
intro 16730
mp 191 1535 16453
intro 16732
dne 16733
mp 238 16731 16734
intro 16735
imp 192 238
imp 1635 16737
spec 384 5 1535
spec 16738 1 16739
mp 375 16740 1535
mp 192 16741 1535
mp 376 16736 16742
intro 16743
mp 656 16602 16744
intro 16745
mp 659 16455 16746
intro 16747
intro 16748
intro 16749
intro 16750
intro 16751
intro 16752
intro 16753
gen 16754
gen 16755
gen 16756
gen 16757
gen 16758
gen 16759
gen 16760
gen 16761
gen 16762
mp 971 16366 16763
intro 16764
s 316
+ 16766 1
= 16767 246
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
s 246
+ 16773 1
= 16774 5
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
= 8 246
imp 16780 89
all 16781
imp 16782 89
imp 16779 16783
spec 801 7836 1535
spec 16784 316 16785
s 840
+ 16787 1
= 16788 840
imp 16789 89
all 16790
imp 16791 89
* 127 25
* 16793 25
spec 181 16794 1535
= 16788 837
imp 16796 89
all 16797
imp 16798 89
s 837
+ 16800 1
* 448 678
* 16802 678
= 16801 16803
imp 16804 89
all 16805
imp 16806 89
+ 16803 1
= 16808 5
imp 16809 89
all 16810
imp 16811 89
= 16801 5
imp 16813 89
all 16814
imp 16815 89
imp 16812 16816
imp 16807 16817
s 16803
+ 16819 1
= 16820 17
imp 16821 89
all 16822
imp 16823 89
= 16820 5
imp 16825 89
all 16826
imp 16827 89
imp 108 16828
imp 16824 16829
all 16830
s 16794
spec 125 16832 1535
spec 16831 840 16833
spec 16818 16794 16834
+ 316 214
s 51
* 16837 823
+ 16836 16838
s 16839
+ 16840 1
= 16841 837
imp 16842 89
all 16843
imp 16844 89
= 16788 16840
imp 16846 89
all 16847
imp 16848 89
+ 246 417
* 16837 821
+ 16850 16851
s 16852
= 16801 16853
imp 16854 89
all 16855
imp 16856 89
+ 16853 1
= 16858 5
imp 16859 89
all 16860
imp 16861 89
imp 16862 16816
imp 16857 16863
+ 7836 216
* 16837 8391
+ 16865 16866
s 16867
spec 16831 16868 16833
spec 16864 840 16869
= 16832 16868
= 16787 1
imp 16872 16816
spec 110 16832 1535
spec 16873 16868 16874
+ 9278 7937
+ 9278 16876
+ 8582 16877
+ 51 16878
= 1 16840
= 16840 1
+ 16878 51
+ 9281 7957
+ 9281 16883
+ 8585 16884
+ 16885 51
= 16886 1
+ 51 16877
+ 8582 16888
+ 8585 358
+ 8585 1
+ 51 16891
= 16890 16892
* 17 244
* 17 16894
+ 16895 8
+ 16895 1
+ 5 16897
= 16896 16898
all 16899
spec 34 8582 1535
spec 16900 51 16901
spec 16893 16877 16902
+ 16877 51
+ 8582 16904
+ 16884 51
+ 8585 16906
= 16907 16891
= 16906 1
+ 51 16876
+ 9278 16910
+ 9281 358
+ 51 9381
= 16912 16913
+ 9569 8
+ 9569 1
+ 5 16916
= 16915 16917
all 16918
spec 34 9278 1535
spec 16919 51 16920
spec 16914 16876 16921
+ 16876 51
+ 9278 16923
+ 16883 51
+ 9281 16925
= 16926 9381
= 16925 1
+ 51 7937
+ 9278 16929
spec 16914 7937 16921
+ 7937 51
+ 9278 16932
+ 7957 51
+ 9281 16934
= 16935 9381
+ 7957 1
+ 1 7957
= 16937 16938
spec 15 7937 1535
spec 16939 51 16940
refl 16933
law 16942
subst 16936 16932 16929 16941 16943
+ 16883 1
+ 9281 16937
= 16945 16946
+ 9587 1
= 16948 16915
all 16949
spec 23 9278 1535
spec 16950 7937 16951
spec 16947 51 16952
subst 16928 16933 16930 16944 16953
subst 16928 16930 16910 16931 16954
refl 16924
law 16956
subst 16927 16923 16910 16955 16957
+ 16884 1
+ 9281 16945
= 16959 16960
spec 16950 16876 16951
spec 16961 51 16962
subst 16909 16924 16911 16958 16963
subst 16909 16911 16888 16922 16964
refl 16905
law 16966
subst 16908 16904 16888 16965 16967
+ 16885 1
+ 8585 16959
= 16969 16970
+ 16895 5
+ 16972 1
= 16973 16896
all 16974
spec 23 8582 1535
spec 16975 16877 16976
spec 16971 51 16977
subst 16887 16905 16889 16968 16978
subst 16887 16889 16879 16903 16979
s 16878
= 1 16886
+ 16878 0
s 16983
+ 16885 0
s 16985
= 16986 193
add0 16878
law 16988
refl 16984
law 16990
subst 16987 16983 16878 16989 16991
addS 16878 0
law 16993
subst 16887 16984 16981 16992 16994
refl 16882
law 16996
subst 16982 16882 16981 16995 16997
= 16840 193
= 16839 1
+ 8582 7937
+ 9278 9278
+ 17001 17002
+ 8585 7957
+ 9281 9281
+ 17004 17005
= 17006 1
+ 7937 17002
+ 8582 17008
+ 7957 17005
+ 8585 17010
= 17011 16891
= 17010 1
+ 7937 9278
+ 9278 17014
+ 7957 9281
+ 9281 17016
= 17017 9381
spec 16939 9278 16940
refl 17015
law 17020
subst 17018 17014 16876 17019 17021
+ 7957 9381
= 17023 16946
+ 7992 8
+ 7992 1
+ 5 17026
= 17025 17027
all 17028
spec 34 7937 1535
spec 17029 9278 17030
spec 17024 9278 17031
subst 17013 17015 16877 17022 17032
refl 17009
law 17034
subst 17012 17008 16877 17033 17035
+ 17004 1
+ 8585 16937
= 17037 17038
spec 16975 7937 16976
spec 17039 17002 17040
subst 17007 17009 16878 17036 17041
+ 17001 16866
+ 17004 16838
= 17044 17037
= 16838 1
+ 51 51
* 17047 9278
* 17047 9281
= 17049 1
+ 9660 9660
+ 9663 9663
= 17052 1
+ 9278 9660
+ 9281 9663
= 17055 9381
refl 17054
law 17057
subst 17056 9660 9278 9676 17058
+ 1 9663
= 17052 17060
refl 17051
law 17062
subst 17061 9660 9278 9676 17063
subst 17053 17054 17002 17059 17064
* 17047 1
+ 55 55
= 17066 17067
+ 51 5
* 17069 1
+ 55 59
= 17070 17071
all 17072
spec 80 51 1535
spec 17073 51 17074
spec 17068 9278 17075
subst 17050 17051 17002 17065 17076
* 17047 8391
* 17047 823
= 17079 17066
= 823 1
* 127 8205
= 222 1
* 1 146
* 5 213
= 17085 59
refl 17084
law 17087
subst 17086 146 7936 8136 17088
* 8260 17
spec 8265 17 8266
* 270 17
* 285 112
= 17093 8041
refl 17092
law 17095
subst 17094 270 8260 8271 17096
= 1 17093
spec 8278 17 8279
subst 17098 17092 17082 17099 17096
subst 17083 17092 17090 17097 17100
subst 17083 17090 17084 17091 17101
subst 17083 17084 9278 17089 17102
= 823 7398
refl 8391
law 17105
subst 17104 70 8205 8237 17106
subst 17081 17082 9278 17103 17107
refl 17078
law 17109
subst 17080 8391 9278 17108 17110
* 1 823
= 16838 17112
= 1 17047
= 17047 1
+ 51 0
s 17116
= 17117 193
add0 51
law 17119
refl 17117
law 17121
subst 17118 17116 51 17120 17122
addS 51 0
law 17124
subst 17115 17117 16837 17123 17125
refl 17047
law 17127
subst 17114 17047 16837 17126 17128
refl 16866
law 17130
subst 17113 16837 17047 17129 17131
subst 17046 17078 17048 17111 17132
subst 17046 17048 17002 17077 17133
refl 17043
law 17135
subst 17045 16866 17002 17134 17136
+ 1 16838
= 16839 17138
= 16836 1
+ 8582 216
+ 8585 214
= 17142 16891
refl 17141
law 17144
subst 17143 216 7937 8855 17145
+ 1 214
= 16836 17147
refl 16865
law 17149
subst 17148 7836 8582 8686 17150
subst 17140 17141 17001 17146 17151
refl 16867
law 17153
subst 17139 16865 17001 17152 17154
subst 17000 17043 17003 17137 17155
subst 17000 17003 16878 17042 17156
refl 16868
law 17158
subst 16999 16867 16878 17157 17159
subst 16881 16981 16882 16998 17160
subst 16881 16882 16879 16980 17161
subst 16880 16868 16879 17162 17159
= 16787 193
= 840 1
+ 8260 7936
* 17166 42
+ 8262 7956
+ 5 112
* 17168 17169
= 17170 1
+ 8582 9278
+ 17172 16876
+ 8585 9281
+ 17174 1
+ 8585 9381
= 17175 17176
spec 16975 9278 16976
spec 17177 16876 17178
* 8260 42
* 7936 42
+ 17180 17181
* 8262 17169
* 7956 17169
+ 17183 17184
= 17185 1
+ 17172 17181
+ 17174 17184
= 17188 17175
= 17184 1
+ 8378 8840
+ 9386 8841
= 17192 1
+ 9278 8840
+ 9281 8841
= 17195 9381
refl 17194
law 17197
subst 17196 8840 7937 8850 17198
+ 1 8841
= 17192 17200
refl 17191
law 17202
subst 17201 8378 9278 9635 17203
subst 17193 17194 16876 17199 17204
* 7374 8
* 7374 5
* 7374 1
+ 17207 17208
= 17206 17209
all 17210
spec 74 7936 1535
spec 17211 1 17212
spec 9388 17 17213
subst 17190 17191 16876 17205 17214
refl 17187
law 17216
subst 17189 17181 16876 17215 17217
+ 1 17184
= 17185 17219
= 17183 1
+ 8671 17090
* 8262 112
+ 8672 17223
= 17224 1
+ 8582 17090
+ 8585 17223
= 17227 16891
= 17223 1
subst 17229 17084 9278 17089 17091
refl 17226
law 17231
subst 17228 17090 9278 17230 17232
+ 1 17223
= 17224 17234
refl 17222
law 17236
subst 17235 8671 8582 8681 17237
subst 17225 17226 17172 17233 17238
* 8262 8
+ 8672 8263
= 17240 17241
* 16894 8
* 16894 5
* 16894 1
+ 17244 17245
= 17243 17246
all 17247
spec 74 8260 1535
spec 17248 1 17249
spec 17242 17 17250
subst 17221 17222 17172 17239 17251
refl 17182
law 17253
subst 17220 17180 17172 17252 17254
subst 17186 17187 17173 17218 17255
* 17168 1
+ 8263 8167
= 17257 17258
+ 16894 5
* 17260 1
+ 17245 59
= 17261 17262
all 17263
spec 80 8260 1535
spec 17264 7936 17265
spec 17259 42 17266
subst 17171 17182 17173 17256 17267
subst 17171 17173 16878 17179 17268
* 17166 25
* 17168 135
= 17271 17257
= 113 3901
spec 15 17 1535
spec 17273 1 17274
refl 17270
law 17276
subst 17272 25 42 17275 17277
* 1 135
= 840 17279
= 839 1
* 127 42
* 212 17169
= 17283 1
+ 270 146
+ 285 213
= 17286 1
+ 8260 146
+ 8262 213
+ 8262 1
= 17289 17290
refl 17288
law 17292
subst 17291 146 7936 8136 17293
+ 1 213
= 17286 17295
refl 17285
law 17297
subst 17296 270 8260 8271 17298
subst 17287 17288 17166 17294 17299
* 212 8
+ 285 7398
= 17301 17302
spec 8551 1 8552
spec 17303 17 17304
subst 17284 17285 17166 17300 17305
= 839 7398
refl 16793
law 17308
subst 17307 25 42 17275 17309
subst 17281 17282 17166 17306 17310
refl 16794
law 17312
subst 17280 16793 17166 17311 17313
subst 17165 17270 17167 17278 17314
subst 17165 17167 16878 17269 17315
refl 16832
law 17317
subst 17164 16794 16878 17316 17318
subst 16872 16981 16882 16998 17319
subst 16872 16882 16879 16980 17320
subst 16872 16879 16868 17163 17321
mp 16871 16875 17322
mp 16849 16870 17323
+ 16852 1
= 17325 837
imp 17326 89
all 17327
imp 17328 89
= 16841 16852
imp 17330 89
all 17331
imp 17332 89
+ 884 877
* 448 213
* 16837 17335
+ 17334 17336
= 16858 17337
imp 17338 89
all 17339
imp 17340 89
+ 17337 1
= 17342 5
imp 17343 89
all 17344
imp 17345 89
imp 17346 16862
imp 17341 17347
s 17337
+ 17349 1
= 17350 17
imp 17351 89
all 17352
imp 17353 89
= 17350 5
imp 17355 89
all 17356
imp 17357 89
imp 108 17358
imp 17354 17359
all 17360
spec 125 16868 1535
spec 17361 16839 17362
spec 17348 840 17363
+ 16838 1
= 17365 16851
imp 17366 89
all 17367
imp 17368 89
s 16836
+ 17370 1
= 17371 16850
imp 17372 89
all 17373
imp 17374 89
s 16850
+ 17376 1
= 17377 17334
imp 17378 89
all 17379
imp 17380 89
+ 16851 1
= 17382 5
imp 17383 89
all 17384
imp 17385 89
+ 17334 5
= 16858 17387
imp 17388 89
all 17389
imp 17390 89
imp 17386 17391
imp 17381 17392
s 17334
+ 17394 1
+ 9066 446
= 17395 17396
imp 17397 89
all 17398
imp 17399 89
+ 17334 17
s 17401
+ 17402 1
+ 17396 5
= 17403 17404
imp 17405 89
all 17406
imp 17407 89
imp 108 17408
imp 17400 17409
all 17410
s 17396
+ 17412 1
= 17413 112
imp 17414 89
all 17415
imp 17416 89
+ 17396 17
s 17418
+ 17419 1
= 17420 135
imp 17421 89
all 17422
imp 17423 89
imp 108 17424
imp 17417 17425
all 17426
all 17427
spec 943 16865 1535
spec 17428 16836 17429
spec 17411 16866 17430
spec 17393 16838 17431
= 16774 884
imp 17433 89
all 17434
imp 17435 89
= 418 5
imp 17437 89
all 17438
imp 17439 89
+ 884 5
= 17377 17441
imp 17442 89
all 17443
imp 17444 89
imp 17440 17445
imp 17436 17446
s 884
+ 17448 1
= 17449 9066
imp 17450 89
all 17451
imp 17452 89
+ 884 17
s 17454
+ 17455 1
+ 9066 5
= 17456 17457
imp 17458 89
all 17459
imp 17460 89
imp 108 17461
imp 17453 17462
all 17463
s 9066
+ 17465 1
= 17466 112
imp 17467 89
all 17468
imp 17469 89
+ 9066 17
s 17471
+ 17472 1
= 17473 135
imp 17474 89
all 17475
imp 17476 89
imp 108 17477
imp 17470 17478
all 17479
all 17480
spec 943 7836 1535
spec 17481 316 17482
spec 17464 216 17483
spec 17447 214 17484
mp 16771 17485 1535
mp 948 17486 1535
mp 17375 17432 17487
+ 823 1
= 17489 821
imp 17490 89
all 17491
imp 17492 89
+ 16837 1
= 17494 16837
imp 17495 89
all 17496
imp 17497 89
= 822 5
imp 17499 89
all 17500
imp 17501 89
* 16837 5
= 17382 17503
imp 17504 89
all 17505
imp 17506 89
imp 17502 17507
imp 17498 17508
* 16837 17
+ 17510 1
= 17511 17503
imp 17512 89
all 17513
imp 17514 89
imp 108 17515
imp 17498 17516
all 17517
= 17494 112
imp 17519 89
all 17520
imp 17521 89
= 17511 148
imp 17523 89
all 17524
imp 17525 89
imp 108 17526
imp 17522 17527
all 17528
all 17529
spec 157 16837 1535
spec 17530 16837 17531
spec 17518 8391 17532
spec 17509 823 17533
spec 92 16837 1535
mp 17498 17534 17535
= 317 246
imp 17537 89
all 17538
imp 17539 89
= 418 877
imp 17541 89
all 17542
imp 17543 89
= 423 1148
imp 17545 89
all 17546
imp 17547 89
* 448 285
= 822 17549
imp 17550 89
all 17551
imp 17552 89
imp 17548 17553
imp 17544 17554
= 878 446
imp 17556 89
all 17557
imp 17558 89
+ 1141 1
= 17560 463
imp 17561 89
all 17562
imp 17563 89
* 448 276
+ 17565 1
* 444 252
= 17566 17567
imp 17568 89
all 17569
imp 17570 89
imp 17564 17571
imp 17559 17572
all 17573
* 568 112
* 17575 112
= 447 17576
imp 17577 89
all 17578
imp 17579 89
+ 456 1
= 17581 650
imp 17582 89
all 17583
imp 17584 89
* 444 245
+ 17586 1
* 568 148
= 17587 17588
imp 17589 89
all 17590
imp 17591 89
imp 17585 17592
imp 17580 17593
all 17594
all 17595
* 1357 127
+ 17597 1
= 17598 7006
imp 17599 89
all 17600
imp 17601 89
+ 643 1
= 17603 7012
imp 17604 89
all 17605
imp 17606 89
* 568 146
+ 17608 1
* 1187 148
= 17609 17610
imp 17611 89
all 17612
imp 17613 89
imp 17607 17614
imp 17602 17615
all 17616
all 17617
all 17618
* 1497 127
+ 17620 1
= 17621 214
imp 17622 89
all 17623
imp 17624 89
= 16624 316
imp 17626 89
all 17627
imp 17628 89
* 1187 146
+ 17630 1
= 17631 823
imp 17632 89
all 17633
imp 17634 89
imp 17629 17635
imp 17625 17636
all 17637
all 17638
all 17639
all 17640
spec 834 127 1535
spec 17641 212 17642
spec 17619 17 17643
spec 17596 112 17644
spec 17574 1 17645
spec 17555 5 17646
mp 948 17647 1535
= 317 16766
imp 17649 89
all 17650
imp 17651 89
= 423 16773
imp 17653 89
all 17654
imp 17655 89
imp 16778 9095
imp 17656 17657
+ 884 1
= 17659 17
imp 17660 89
all 17661
imp 17662 89
= 17659 5
imp 17664 89
all 17665
imp 17666 89
imp 108 17667
imp 17663 17668
all 17669
s 7836
spec 125 7836 1535
spec 17670 17671 17672
spec 17658 316 17673
spec 102 7836 1535
mp 17652 17674 17675
mp 16771 17676 1535
mp 17540 17648 17677
mp 17493 17536 17678
mp 17369 17488 17679
mp 17333 17364 17680
= 16839 840
= 16852 1
imp 17683 17346
spec 110 16839 1535
spec 17684 840 17685
= 1 837
= 837 1
+ 16894 7374
+ 17 127
* 17689 17690
= 17691 1
+ 17174 16883
+ 16895 9569
+ 17694 1
+ 16895 16916
= 17695 17696
* 112 448
* 112 17698
+ 17699 5
+ 17700 1
+ 17699 8
= 17701 17702
all 17703
spec 23 8585 1535
spec 17704 9281 17705
spec 17697 16883 17706
* 16894 17690
* 7374 17690
+ 17708 17709
= 17710 1
+ 17694 17709
= 17712 17695
= 17709 1
* 7374 17
* 7374 127
+ 17715 17716
= 17717 1
+ 9569 17716
= 17719 16916
= 17716 1
* 127 416
= 17722 270
= 2560 2414
spec 66 212 1535
spec 17724 112 17725
refl 8844
law 17727
subst 17723 213 7956 17726 17728
* 127 2560
= 17208 17730
spec 8367 212 8368
spec 17731 112 17732
subst 17721 8844 7957 17729 17733
refl 17195
law 17735
subst 17720 8841 7957 17734 17736
+ 1 17716
= 17717 17738
= 17715 1
* 127 16894
= 17741 1
* 221 212
spec 8380 212 8381
* 146 244
= 17745 2414
refl 9618
law 17747
subst 17746 148 221 8386 17748
= 1 17745
spec 8392 212 8393
subst 17750 9618 9613 17751 17748
subst 17742 9618 17743 17749 17752
subst 17742 17743 9281 17744 17753
* 127 245
= 17755 270
spec 17724 5 17725
refl 9628
law 17758
subst 17756 285 8262 17757 17759
spec 17731 5 17732
subst 17740 9628 9613 17760 17761
subst 17740 9613 9281 17754 17762
refl 17192
law 17764
subst 17739 9386 9281 17763 17765
subst 17718 17195 16883 17737 17766
* 7374 25
+ 17715 17208
= 17768 17769
* 7353 8
* 7353 5
+ 17772 7376
= 17771 17773
all 17774
spec 74 7956 1535
spec 17775 5 17776
spec 17770 112 17777
subst 17714 17192 16883 17767 17778
refl 17188
law 17780
subst 17713 17184 16883 17779 17781
+ 1 17709
= 17710 17783
= 17708 1
* 16894 17
* 16894 127
+ 17786 17787
= 17788 1
+ 16895 17787
= 17790 16897
= 17787 1
* 17 416
= 17793 70
refl 17085
law 17795
subst 17794 213 7956 17726 17796
* 17 2560
= 17245 17798
spec 8098 212 8099
spec 17799 112 17800
subst 17792 17085 9281 17797 17801
refl 17227
law 17803
subst 17791 17223 9281 17802 17804
+ 1 17787
= 17788 17806
= 17786 1
* 17 245
= 17809 70
refl 8675
law 17811
subst 17810 285 8262 17757 17812
spec 17799 5 17800
subst 17808 8675 8585 17813 17814
refl 17224
law 17816
subst 17807 8672 8585 17815 17817
subst 17789 17227 17174 17805 17818
* 16894 25
+ 17786 17245
= 17820 17821
* 17698 8
* 17698 5
* 17698 1
+ 17824 17825
= 17823 17826
all 17827
spec 74 8262 1535
spec 17828 5 17829
spec 17822 112 17830
subst 17785 17224 17174 17819 17831
refl 17185
law 17833
subst 17784 17183 17174 17832 17834
subst 17711 17188 17693 17782 17835
* 17689 1
+ 17245 17208
= 17837 17838
+ 17698 5
* 17840 1
+ 17825 59
= 17841 17842
all 17843
spec 80 8262 1535
spec 17844 7956 17845
spec 17839 17169 17846
subst 17692 17185 17693 17836 17847
subst 17692 17693 16885 17707 17848
* 17689 133
= 17850 17837
= 128 3707
spec 15 112 1535
spec 17852 5 17853
refl 17271
law 17855
subst 17851 135 17169 17854 17856
* 1 133
= 837 17858
= 836 1
* 244 17690
= 17861 1
+ 245 416
= 17863 1
+ 16894 416
+ 16894 1
= 17865 17866
refl 17289
law 17868
subst 17867 213 7956 17726 17869
+ 1 416
= 17863 17871
refl 17286
law 17873
subst 17872 285 8262 17757 17874
subst 17864 17289 17168 17870 17875
* 244 25
+ 245 2560
= 17877 17878
* 448 8
+ 1147 7377
= 17880 17881
all 17882
spec 74 212 1535
spec 17883 5 17884
spec 17879 112 17885
subst 17862 17286 17168 17876 17886
= 836 2560
refl 839
law 17889
subst 17888 135 17169 17854 17890
subst 17860 17283 17168 17887 17891
refl 840
law 17893
subst 17859 839 17168 17892 17894
subst 17688 17271 17170 17857 17895
subst 17688 17170 16885 17849 17896
subst 17687 840 16885 17897 17894
+ 16895 7992
+ 9569 9569
+ 17899 17900
= 17901 1
+ 7992 17900
+ 16895 17903
= 17904 16897
= 17903 1
+ 7992 9569
+ 9569 17907
= 17908 16916
+ 1 7992
= 17026 17910
spec 15 7957 1535
spec 17911 9281 17912
refl 17017
law 17914
subst 17909 17016 16883 17913 17915
+ 7992 16916
+ 9569 17026
= 17917 17918
* 212 7353
+ 17920 8
+ 17920 1
+ 5 17922
= 17921 17923
all 17924
spec 34 7957 1535
spec 17925 9281 17926
spec 17919 9281 17927
subst 17906 17017 16884 17916 17928
refl 17011
law 17930
subst 17905 17010 16884 17929 17931
+ 17899 1
+ 16895 17026
= 17933 17934
spec 17704 7957 17705
spec 17935 17005 17936
subst 17902 17011 16885 17932 17937
+ 17899 16851
= 17939 17933
= 16851 1
* 17047 9569
= 17942 1
* 51 9569
+ 17944 17944
= 17945 1
+ 9569 17944
= 17947 16916
spec 56 9281 1535
refl 17055
law 17950
subst 17948 9663 9281 17949 17951
+ 1 17944
= 17945 17953
refl 17052
law 17955
subst 17954 9663 9281 17949 17956
subst 17946 17055 17005 17952 17957
spec 17068 9281 17075
subst 17943 17052 17005 17958 17959
* 17047 821
= 17961 17066
= 821 1
* 244 7936
= 17964 1
* 245 127
= 17966 8260
refl 17093
law 17968
subst 17967 285 8262 17757 17969
= 1 17966
* 245 1
* 244 70
= 17972 17973
spec 3950 5 3951
spec 17974 112 17975
subst 17971 17093 222 17976 17969
subst 17965 17093 17223 17970 17977
subst 17965 17223 17085 17801 17978
subst 17965 17085 9281 17797 17979
= 821 2560
refl 823
law 17982
subst 17981 148 221 8386 17983
subst 17963 222 9281 17980 17984
refl 17079
law 17986
subst 17962 823 9281 17985 17987
* 1 821
= 16851 17989
refl 16838
law 17991
subst 17990 16837 17047 17129 17992
subst 17941 17079 17049 17988 17993
subst 17941 17049 17005 17960 17994
refl 17044
law 17996
subst 17940 16838 17005 17995 17997
+ 1 16851
= 16852 17999
= 16850 1
+ 16895 417
= 18002 16897
= 417 1
= 417 8260
refl 214
law 18006
subst 18005 213 7956 17726 18007
subst 18004 8841 7957 17734 18008
refl 17142
law 18010
subst 18003 214 7957 18009 18011
+ 1 417
= 16850 18013
= 246 1
= 246 8205
refl 316
law 18017
subst 18016 285 8262 17757 18018
subst 18015 8672 8585 17815 18019
refl 16836
law 18021
subst 18014 316 8585 18020 18022
subst 18001 17142 17004 18012 18023
refl 16839
law 18025
subst 18000 16836 17004 18024 18026
subst 17683 17044 17006 17998 18027
subst 17683 17006 16885 17938 18028
subst 17683 16885 840 17898 18029
mp 17682 17686 18030
mp 17329 17681 18031
mp 16845 17324 18032
mp 16799 16835 18033
mp 844 18034 1535
mp 16792 16795 18035
intro 18036
mp 16772 16786 18037
intro 18038
intro 18039
gen 18040
gen 18041
gen 18042
gen 18043
gen 18044
gen 18045
mp 956 16765 18046
intro 18047
+ 927 17
+ 18049 1
= 18050 135
imp 18051 89
all 18052
imp 18053 89
= 934 18049
imp 18055 89
all 18056
imp 18057 89
s 678
+ 18059 1
s 212
+ 18061 112
= 18060 18062
imp 18063 89
all 18064
imp 18065 89
+ 18062 1
= 18067 5
imp 18068 89
all 18069
imp 18070 89
= 18060 5
imp 18072 89
all 18073
imp 18074 89
imp 18071 18075
imp 18066 18076
s 858
+ 18078 1
= 18079 17
imp 18080 89
all 18081
imp 18082 89
= 18079 5
imp 18084 89
all 18085
imp 18086 89
imp 108 18087
imp 18083 18088
all 18089
s 112
+ 18091 5
s 135
spec 125 18093 1535
spec 18090 18092 18094
spec 18077 25 18095
= 18093 18092
= 933 1
imp 18098 18075
spec 110 18093 1535
spec 18099 18092 18100
= 1 18049
s 128
= 928 18103
spec 11 112 1535
spec 18104 5 18105
refl 18092
law 18107
subst 18102 18092 18093 18106 18108
mp 18097 18101 18109
mp 18058 18096 18110
+ 18061 1
= 18112 127
imp 18113 89
all 18114
imp 18115 89
= 18067 14750
imp 18117 89
all 18118
imp 18119 89
imp 121 18120
imp 18116 18121
s 244
+ 18123 1
= 18124 212
imp 18125 89
all 18126
imp 18127 89
+ 18123 17
+ 18129 1
= 18130 442
imp 18131 89
all 18132
imp 18133 89
imp 108 18134
imp 18128 18135
all 18136
s 448
+ 18138 1
= 18139 112
imp 18140 89
all 18141
imp 18142 89
+ 18138 17
+ 18144 1
= 18145 135
imp 18146 89
all 18147
imp 18148 89
imp 108 18149
imp 18143 18150
all 18151
all 18152
spec 144 18091 1535
spec 18153 17 18154
spec 18137 5 18155
spec 18122 1 18156
mp 932 18157 1535
mp 108 18158 1535
mp 18054 18111 18159
intro 18160
intro 18161
gen 18162
gen 18163
gen 18164
gen 18165
mp 944 18048 18166
intro 18167
= 244 15125
imp 1662 89
imp 16692 18170
imp 18169 18171
imp 15243 18172
imp 7634 18173
= 448 14811
imp 16695 891
imp 18175 18176
imp 15250 18177
imp 7658 18178
all 18179
= 444 15062
= 568 25
imp 18182 891
imp 18181 18183
imp 15262 18184
imp 15851 18185
all 18186
all 18187
= 112 15453
= 1187 25
imp 18190 891
imp 18189 18191
imp 15271 18192
imp 15867 18193
all 18194
all 18195
all 18196
+ 10083 1
= 18198 1697
imp 18199 89
all 18200
imp 18201 89
= 112 15901
imp 18203 892
imp 1669 18204
imp 18202 18205
all 18206
all 18207
all 18208
all 18209
+ 10098 1
= 18211 594
imp 18212 89
all 18213
imp 18214 89
= 503 12532
imp 18216 89
all 18217
imp 18218 89
imp 18219 893
imp 18215 18220
all 18221
all 18222
all 18223
all 18224
all 18225
spec 901 444 1535
spec 18226 448 18227
spec 18210 244 18228
spec 18197 212 18229
spec 18188 127 18230
spec 18180 17 18231
spec 18174 1 18232
mp 907 18233 1535
mp 601 18234 1535
mp 16456 18235 1535
mp 16604 18236 1535
mp 239 18237 1535
intro 18238
mp 16604 18239 16709
intro 18240
mp 16456 18241 16589
intro 18242
mp 376 18243 16742
intro 18244
mp 1661 18245 16599
intro 18246
dne 18247
intro 18248
intro 18249
intro 18250
intro 18251
intro 18252
intro 18253
intro 18254
gen 18255
gen 18256
gen 18257
gen 18258
gen 18259
gen 18260
gen 18261
gen 18262
gen 18263
mp 926 18168 18264
intro 18265
s 9256
+ 18267 1
= 18268 9256
imp 18269 89
all 18270
imp 18271 89
spec 181 9170 1535
+ 8584 1
= 18274 9256
imp 18275 89
all 18276
imp 18277 89
= 18268 8584
imp 18279 89
all 18280
imp 18281 89
* 448 448
s 18283
+ 18284 1
= 18285 9170
imp 18286 89
all 18287
imp 18288 89
+ 9170 1
= 18290 5
imp 18291 89
all 18292
imp 18293 89
= 18285 5
imp 18295 89
all 18296
imp 18297 89
imp 18294 18298
imp 18289 18299
* 444 444
s 18301
+ 18302 1
= 18303 17
imp 18304 89
all 18305
imp 18306 89
= 18303 5
imp 18308 89
all 18309
imp 18310 89
imp 108 18311
imp 18307 18312
all 18313
s 9170
spec 125 18315 1535
spec 18314 8581 18316
spec 18300 9170 18317
* 18123 18123
+ 18319 1
= 18320 8584
imp 18321 89
all 18322
imp 18323 89
= 18268 18319
imp 18325 89
all 18326
imp 18327 89
* 18138 18138
= 18285 18329
imp 18330 89
all 18331
imp 18332 89
+ 18329 1
= 18334 5
imp 18335 89
all 18336
imp 18337 89
imp 18338 18298
imp 18333 18339
* 18061 18061
spec 18314 18341 18316
spec 18340 8581 18342
spec 810 212 1535
mp 18328 18343 18344
= 18124 127
imp 18346 89
all 18347
imp 18348 89
= 18139 212
imp 18350 89
all 18351
imp 18352 89
= 18139 5
imp 18354 89
all 18355
imp 18356 89
= 18334 285
imp 18358 89
all 18359
imp 18360 89
imp 18357 18361
imp 18353 18362
s 444
+ 18364 1
= 18365 244
imp 18366 89
all 18367
imp 18368 89
* 18364 17
+ 18370 1
= 18371 252
imp 18372 89
all 18373
imp 18374 89
imp 108 18375
imp 18369 18376
all 18377
s 568
+ 18379 1
= 18380 112
imp 18381 89
all 18382
imp 18383 89
* 18379 17
+ 18385 1
= 18386 148
imp 18387 89
all 18388
imp 18389 89
imp 108 18390
imp 18384 18391
all 18392
all 18393
spec 157 18061 1535
spec 18394 112 18395
spec 18378 18061 18396
spec 18363 112 18397
+ 244 51
+ 18399 1
= 18400 127
imp 18401 89
all 18402
imp 18403 89
= 18124 18399
imp 18405 89
all 18406
imp 18407 89
+ 448 51
= 18139 18409
imp 18410 89
all 18411
imp 18412 89
+ 18409 1
= 18414 5
imp 18415 89
all 18416
imp 18417 89
imp 18418 18357
imp 18413 18419
= 18365 17
imp 18421 89
all 18422
imp 18423 89
= 18365 5
imp 18425 89
all 18426
imp 18427 89
imp 108 18428
imp 18424 18429
all 18430
+ 212 51
spec 125 18061 1535
spec 18431 18432 18433
spec 18420 112 18434
= 18061 18432
= 18123 1
imp 18437 18357
spec 110 18061 1535
spec 18438 18432 18439
+ 51 212
= 1 18399
= 14679 13796
spec 15 212 1535
spec 18443 51 18444
refl 18432
law 18446
subst 18442 18432 18441 18445 18447
= 18399 1
+ 212 0
s 18450
s 977
= 18452 193
add0 212
law 18454
refl 18451
law 18456
subst 18453 18450 212 18455 18457
addS 212 0
law 18459
subst 18449 18451 18061 18458 18460
subst 18442 18432 18061 18461 18447
subst 18437 18432 18441 18445 18462
subst 18437 18441 18432 18448 18463
mp 18436 18440 18464
mp 18408 18435 18465
+ 439 1
= 18467 127
imp 18468 89
all 18469
imp 18470 89
= 18400 439
imp 18472 89
all 18473
imp 18474 89
= 18414 15993
imp 18476 89
all 18477
imp 18478 89
+ 15993 1
= 18480 5
imp 18481 89
all 18482
imp 18483 89
imp 18484 18418
imp 18479 18485
+ 444 51
+ 18487 1
= 18488 17
imp 18489 89
all 18490
imp 18491 89
= 18488 5
imp 18493 89
all 18494
imp 18495 89
imp 108 18496
imp 18492 18497
all 18498
spec 125 18432 1535
spec 18499 442 18500
spec 18486 112 18501
= 18414 14780
imp 18503 89
all 18504
imp 18505 89
imp 366 18506
imp 15235 18507
+ 16018 1
= 18509 14795
imp 18510 89
all 18511
imp 18512 89
imp 108 18513
imp 15491 18514
all 18515
= 13792 112
imp 18517 89
all 18518
imp 18519 89
= 16184 135
imp 18521 89
all 18522
imp 18523 89
imp 108 18524
imp 18520 18525
all 18526
all 18527
spec 144 212 1535
spec 18528 212 18529
spec 18516 51 18530
spec 18508 5 18531
mp 14877 18532 15088
= 0 5
imp 18534 89
= 2 17
imp 18536 89
all 18537
imp 18538 89
= 0 1
imp 18540 89
imp 18541 366
imp 97 18542
spec 210 0 1535
spec 18543 5 18544
spec 97 5 1535
mp 18539 18545 18546
refl 0
law 18548
subst 191 0 5 1535 18549
mp 376 1535 18550
intro 18551
mp 18535 18547 18552
mp 362 18533 18553
mp 18475 18502 18554
= 442 112
= 439 1
imp 18557 18484
spec 110 442 1535
spec 18558 112 18559
= 1 127
refl 112
law 18562
subst 18561 112 442 1535 18563
mp 18556 18560 18564
mp 18471 18555 18565
mp 18404 18466 18566
mp 18349 18398 18567
mp 18349 18568 18567
mp 18324 18345 18569
mp 18282 18318 18570
= 17659 9256
imp 18572 89
all 18573
imp 18574 89
= 18274 884
imp 18576 89
all 18577
imp 18578 89
= 18290 9066
imp 18580 89
all 18581
imp 18582 89
+ 9066 1
= 18584 5
imp 18585 89
all 18586
imp 18587 89
imp 18588 18294
imp 18583 18589
+ 9256 1
= 18591 17
imp 18592 89
all 18593
imp 18594 89
= 18591 5
imp 18596 89
all 18597
imp 18598 89
imp 108 18599
imp 18595 18600
all 18601
spec 125 8581 1535
spec 18602 246 18603
spec 18590 9170 18604
= 18274 256
imp 18606 89
all 18607
imp 18608 89
= 18290 1675
imp 18610 89
all 18611
imp 18612 89
= 1765 5
imp 18614 89
all 18615
imp 18616 89
imp 18617 18294
imp 18613 18618
spec 18602 242 18603
spec 18619 246 18620
= 8581 242
= 8584 1
imp 18623 18294
spec 110 8581 1535
spec 18624 242 18625
= 1 256
subst 18627 242 8581 8696 8695
mp 18622 18626 18628
mp 18609 18621 18629
= 17659 884
imp 18631 89
all 18632
imp 18633 89
= 1765 9066
imp 18635 89
all 18636
imp 18637 89
imp 18588 18617
imp 18638 18639
= 595 17
imp 18641 89
all 18642
imp 18643 89
= 595 5
imp 18645 89
all 18646
imp 18647 89
imp 108 18648
imp 18644 18649
all 18650
spec 125 242 1535
spec 18651 246 18652
spec 18640 246 18653
mp 888 18654 1535
= 246 246
= 884 1
imp 18657 18588
spec 110 246 1535
spec 18658 246 18659
refl 246
law 18661
mp 18656 18660 18662
mp 18634 18655 18663
mp 888 18630 18664
mp 18579 18605 18665
= 878 9256
imp 18667 89
all 18668
imp 18669 89
= 17659 877
imp 18671 89
all 18672
imp 18673 89
= 18584 446
imp 18675 89
all 18676
imp 18677 89
= 447 5
imp 18679 89
all 18680
imp 18681 89
imp 18682 18588
imp 18678 18683
= 747 17
imp 18685 89
all 18686
imp 18687 89
= 747 5
imp 18689 89
all 18690
imp 18691 89
imp 108 18692
imp 18688 18693
all 18694
spec 125 246 1535
spec 18695 417 18696
spec 18684 9170 18697
= 113 212
imp 18699 89
all 18700
imp 18701 89
+ 883 1
= 18703 609
imp 18704 89
all 18705
imp 18706 89
+ 7411 1
= 18708 445
imp 18709 89
all 18710
imp 18711 89
= 128 5
imp 18713 89
all 18714
imp 18715 89
* 445 5
= 18584 18717
imp 18718 89
all 18719
imp 18720 89
imp 18716 18721
imp 18712 18722
+ 596 1
= 18724 569
imp 18725 89
all 18726
imp 18727 89
* 596 17
+ 18729 1
* 569 5
= 18730 18731
imp 18732 89
all 18733
imp 18734 89
imp 108 18735
imp 18728 18736
all 18737
+ 1477 1
= 18739 112
imp 18740 89
all 18741
imp 18742 89
* 1477 17
+ 18744 1
= 18745 148
imp 18746 89
all 18747
imp 18748 89
imp 108 18749
imp 18743 18750
all 18751
all 18752
spec 157 245 1535
spec 18753 416 18754
spec 18738 17 18755
spec 18723 127 18756
= 18708 462
imp 18758 89
all 18759
imp 18760 89
imp 18716 18761
imp 15491 18762
+ 642 1
= 18764 649
imp 18765 89
all 18766
imp 18767 89
imp 108 18768
imp 15597 18769
all 18770
+ 7667 1
= 18772 148
imp 18773 89
all 18774
imp 18775 89
imp 108 18776
imp 16195 18777
all 18778
all 18779
spec 157 244 1535
spec 18780 244 18781
spec 18771 17 18782
spec 18763 127 18783
mp 15235 18784 15528
+ 112 0
+ 18786 1
= 18787 212
imp 18788 89
all 18789
imp 18790 89
= 113 18786
imp 18792 89
all 18793
imp 18794 89
+ 127 0
= 128 18796
imp 18797 89
all 18798
imp 18799 89
+ 18796 1
= 18801 5
imp 18802 89
all 18803
imp 18804 89
imp 18805 18716
imp 18800 18806
= 14671 17
imp 18808 89
all 18809
imp 18810 89
= 14671 5
imp 18812 89
all 18813
imp 18814 89
imp 108 18815
imp 18811 18816
all 18817
+ 17 0
spec 125 17 1535
spec 18818 18819 18820
spec 18807 127 18821
= 17 18819
= 112 1
imp 18824 18716
spec 110 17 1535
spec 18825 18819 18826
= 1 18786
add0 17
law 18829
refl 18819
law 18831
subst 18828 18819 17 18830 18832
mp 18823 18827 18833
mp 18795 18822 18834
= 159 212
imp 18836 89
all 18837
imp 18838 89
= 18787 135
imp 18840 89
all 18841
imp 18842 89
= 18801 133
imp 18844 89
all 18845
imp 18846 89
= 134 5
imp 18848 89
all 18849
imp 18850 89
imp 18851 18805
imp 18847 18852
+ 18450 1
= 18854 17
imp 18855 89
all 18856
imp 18857 89
= 18854 5
imp 18859 89
all 18860
imp 18861 89
imp 108 18862
imp 18858 18863
all 18864
spec 125 18819 1535
spec 18865 25 18866
spec 18853 127 18867
= 113 112
imp 18869 89
all 18870
imp 18871 89
= 128 127
imp 18873 89
all 18874
imp 18875 89
= 18801 14750
imp 18877 89
all 18878
imp 18879 89
imp 97 18880
imp 18876 18881
+ 1138 1
= 18883 442
imp 18884 89
all 18885
imp 18886 89
imp 108 18887
imp 14873 18888
all 18889
= 14679 112
imp 18891 89
all 18892
imp 18893 89
= 18467 135
imp 18895 89
all 18896
imp 18897 89
imp 108 18898
imp 18894 18899
all 18900
all 18901
spec 144 17 1535
spec 18902 17 18903
spec 18890 0 18904
spec 18882 1 18905
spec 92 17 1535
mp 18872 18906 18907
spec 97 1 1535
mp 97 18908 18909
mp 18843 18868 18910
= 135 1
imp 18912 18851
spec 110 25 1535
spec 18913 127 18914
= 1 212
refl 127
law 18917
subst 18916 127 25 1535 18918
mp 412 18915 18919
mp 18839 18911 18920
mp 18791 18835 18921
mp 18702 18785 18922
mp 18707 18757 18923
mp 18702 18924 18922
mp 18674 18698 18925
= 878 877
imp 18927 89
all 18928
imp 18929 89
= 447 446
imp 18931 89
all 18932
imp 18933 89
imp 18682 18682
imp 18934 18935
= 903 17
imp 18937 89
all 18938
imp 18939 89
= 903 5
imp 18941 89
all 18942
imp 18943 89
imp 108 18944
imp 18940 18945
all 18946
spec 125 417 1535
spec 18947 417 18948
spec 18936 9170 18949
= 417 417
= 877 1
imp 18952 18682
spec 110 417 1535
spec 18953 417 18954
refl 417
law 18956
mp 18951 18955 18957
mp 18930 18950 18958
= 595 9256
imp 18960 89
all 18961
imp 18962 89
= 1229 5
imp 18964 89
all 18965
imp 18966 89
imp 18967 18682
imp 454 18968
spec 18947 1675 18948
spec 18969 9170 18970
mp 882 18971 1535
= 1675 9170
= 594 1
imp 18974 18967
spec 110 1675 1535
spec 18975 9170 18976
= 594 2414
spec 56 212 1535
refl 1675
law 18980
subst 18978 1674 212 18979 18981
mp 18973 18977 18982
mp 18963 18972 18983
mp 18670 18959 18984
mp 18670 18926 18985
mp 18575 18666 18986
mp 18278 18571 18987
mp 18272 18273 18988
intro 18989
intro 18990
intro 18991
intro 18992
intro 18993
gen 18994
gen 18995
gen 18996
gen 18997
gen 18998
gen 18999
gen 19000
mp 902 18266 19001
intro 19002
+ 14745 1
= 19004 15120
imp 19005 89
all 19006
imp 19007 89
= 10015 856
+ 14530 127
= 440 19010
+ 14756 1
= 19012 15128
imp 19013 89
all 19014
imp 19015 89
imp 19016 7024
imp 14534 19017
imp 19011 19018
imp 1635 19019
imp 1634 19020
+ 14539 212
= 979 19022
+ 14769 1
= 19024 15141
imp 19025 89
all 19026
imp 19027 89
imp 19028 7061
imp 14543 19029
imp 19023 19030
imp 375 19031
imp 1194 19032
all 19033
+ 14549 244
= 10015 19035
+ 14783 1
= 19037 15155
imp 19038 89
all 19039
imp 19040 89
imp 19041 7105
imp 14553 19042
imp 19036 19043
imp 375 19044
imp 1840 19045
all 19046
all 19047
+ 14560 112
= 10015 19049
+ 14798 1
= 19051 15171
imp 19052 89
all 19053
imp 19054 89
imp 19055 1281
imp 14564 19056
imp 19050 19057
imp 375 19058
imp 438 19059
all 19060
all 19061
all 19062
+ 14572 112
= 10015 19064
+ 14815 1
= 19066 10083
imp 19067 89
all 19068
imp 19069 89
imp 19070 7170
imp 680 19071
imp 19065 19072
imp 375 19073
imp 438 19074
all 19075
all 19076
all 19077
all 19078
spec 10112 855 10130
spec 19079 858 19080
spec 19063 112 19081
spec 19048 17 19082
spec 19034 5 19083
spec 19021 1 19084
mp 438 19085 1535
mp 375 19086 1535
= 3901 19010
subst 19088 853 0 3722 1535
subst 10139 855 855 14604 19089
mp 19009 19087 19090
mp 14528 19091 14614
= 19012 16471
imp 19093 89
all 19094
imp 19095 89
imp 10327 19096
imp 16092 19097
imp 10338 16490
imp 16103 19099
all 19100
imp 10350 16502
imp 16115 19102
all 19103
all 19104
imp 10363 16515
imp 15271 19106
all 19107
all 19108
all 19109
imp 514 16524
imp 507 19111
all 19112
all 19113
all 19114
all 19115
spec 851 51 1535
spec 19116 444 19117
spec 19110 448 19118
spec 19105 244 19119
spec 19101 212 19120
spec 19098 127 19121
mp 574 19122 16224
mp 601 19123 10412
mp 19008 19092 19124
intro 19125
intro 19126
intro 19127
intro 19128
intro 19129
intro 19130
gen 19131
gen 19132
gen 19133
gen 19134
gen 19135
gen 19136
gen 19137
gen 19138
gen 19139
mp 876 19003 19140
intro 19141
+ 417 246
+ 19143 16851
+ 19144 1
= 19145 840
imp 19146 89
all 19147
imp 19148 89
= 838 19144
imp 19150 89
all 19151
imp 19152 89
+ 877 884
+ 19154 17336
= 16808 19155
imp 19156 89
all 19157
imp 19158 89
+ 19155 1
= 19160 5
imp 19161 89
all 19162
imp 19163 89
imp 19164 16812
imp 19159 19165
* 444 858
* 19167 858
+ 19168 1
= 19169 17
imp 19170 89
all 19171
imp 19172 89
= 19169 5
imp 19174 89
all 19175
imp 19176 89
imp 108 19177
imp 19173 19178
all 19179
+ 214 316
+ 19181 16838
spec 125 840 1535
spec 19180 19182 19183
spec 19166 16794 19184
= 840 19182
imp 17688 16812
spec 110 840 1535
spec 19187 19182 19188
= 1 19144
= 19144 1
= 19144 17999
= 19143 1
+ 7957 8585
spec 17911 8585 17912
+ 7957 316
+ 7992 246
= 19197 17026
refl 19196
law 19199
subst 19198 316 8585 18020 19200
+ 1 246
= 19143 19202
refl 19181
law 19204
subst 19203 214 7957 18009 19205
subst 19193 19196 19194 19201 19206
subst 19193 19194 17004 19195 19207
refl 19182
law 19209
subst 19192 19181 17004 19208 19210
subst 19191 17044 17006 17998 19211
subst 19191 17006 16885 17938 19212
subst 19190 19182 16885 19213 19210
subst 17688 16885 19182 19214 17897
mp 19186 19189 19215
mp 19153 19185 19216
+ 19182 1
= 19218 840
imp 19219 89
all 19220
imp 19221 89
= 19145 19182
imp 19223 89
all 19224
imp 19225 89
= 19160 19144
imp 19227 89
all 19228
imp 19229 89
= 19145 5
imp 19231 89
all 19232
imp 19233 89
imp 19234 19164
imp 19230 19235
+ 446 9066
* 444 416
* 16837 19238
+ 19237 19239
+ 19240 1
= 19241 17
imp 19242 89
all 19243
imp 19244 89
= 19241 5
imp 19246 89
all 19247
imp 19248 89
imp 108 19249
imp 19245 19250
all 19251
+ 216 7836
+ 19253 16866
spec 125 19182 1535
spec 19252 19254 19255
spec 19236 16794 19256
= 17382 16838
imp 19258 89
all 19259
imp 19260 89
+ 19143 1
= 19262 19181
imp 19263 89
all 19264
imp 19265 89
+ 19154 1
= 19267 19143
imp 19268 89
all 19269
imp 19270 89
+ 17336 1
= 19272 5
imp 19273 89
all 19274
imp 19275 89
+ 19143 5
= 19160 19277
imp 19278 89
all 19279
imp 19280 89
imp 19276 19281
imp 19271 19282
+ 19237 1
= 19284 19154
imp 19285 89
all 19286
imp 19287 89
+ 19237 17
+ 19289 1
+ 19154 5
= 19290 19291
imp 19292 89
all 19293
imp 19294 89
imp 108 19295
imp 19288 19296
all 19297
+ 570 597
+ 19299 1
= 19300 112
imp 19301 89
all 19302
imp 19303 89
+ 19299 17
+ 19305 1
= 19306 135
imp 19307 89
all 19308
imp 19309 89
imp 108 19310
imp 19304 19311
all 19312
all 19313
spec 144 19181 1535
spec 19314 19253 19315
spec 19298 16838 19316
spec 19283 16866 19317
= 878 417
imp 19319 89
all 19320
imp 19321 89
+ 417 5
= 19267 19323
imp 19324 89
all 19325
imp 19326 89
imp 17667 19327
imp 19322 19328
= 447 877
imp 19330 89
all 19331
imp 19332 89
+ 446 17
+ 19334 1
+ 877 5
= 19335 19336
imp 19337 89
all 19338
imp 19339 89
imp 108 19340
imp 19333 19341
all 19342
= 903 112
imp 19344 89
all 19345
imp 19346 89
+ 570 17
+ 19348 1
= 19349 135
imp 19350 89
all 19351
imp 19352 89
imp 108 19353
imp 19347 19354
all 19355
all 19356
spec 144 214 1535
spec 19357 216 19358
spec 19343 316 19359
spec 19329 7836 19360
mp 422 19361 1535
mp 427 19362 1535
mp 19266 19318 19363
+ 17335 1
= 19365 5
imp 19366 89
all 19367
imp 19368 89
= 19272 17503
imp 19370 89
all 19371
imp 19372 89
imp 19369 19373
imp 17498 19374
spec 17518 823 17532
spec 19375 8391 19376
mp 17498 19377 17535
= 17659 253
imp 19379 89
all 19380
imp 19381 89
* 244 489
= 19365 19383
imp 19384 89
all 19385
imp 19386 89
imp 19382 19387
imp 19322 19388
= 17581 1148
imp 19390 89
all 19391
imp 19392 89
= 17587 17549
imp 19394 89
all 19395
imp 19396 89
imp 19393 19397
imp 19333 19398
all 19399
* 444 112
* 19401 112
= 903 19402
imp 19403 89
all 19404
imp 19405 89
= 17603 463
imp 19407 89
all 19408
imp 19409 89
* 568 1140
+ 19411 1
* 444 148
= 19412 19413
imp 19414 89
all 19415
imp 19416 89
imp 19410 19417
imp 19406 19418
all 19419
all 19420
= 17621 17576
imp 19422 89
all 19423
imp 19424 89
= 16624 650
imp 19426 89
all 19427
imp 19428 89
= 17631 17588
imp 19430 89
all 19431
imp 19432 89
imp 19429 19433
imp 19425 19434
all 19435
all 19436
all 19437
* 1503 127
+ 19439 1
= 19440 214
imp 19441 89
all 19442
imp 19443 89
= 14905 316
imp 19445 89
all 19446
imp 19447 89
* 1186 146
+ 19449 1
= 19450 823
imp 19451 89
all 19452
imp 19453 89
imp 19448 19454
imp 19444 19455
all 19456
all 19457
all 19458
all 19459
spec 834 212 1535
spec 19460 127 19461
spec 19438 112 19462
spec 19421 17 19463
spec 19400 5 19464
spec 19389 1 19465
mp 422 19466 1535
mp 427 19467 1535
mp 827 19378 19468
mp 19261 19364 19469
mp 19226 19257 19470
= 19254 16794
= 19182 1
imp 19473 19234
spec 110 19254 1535
spec 19474 16794 19475
= 1 840
subst 19477 16794 16878 17316 17313
= 19182 17138
= 19181 1
+ 7937 8582
spec 16939 8582 16940
+ 7937 7836
= 19196 16937
refl 19483
law 19485
subst 19484 7836 8582 8686 19486
+ 1 316
= 19181 19488
refl 19253
law 19490
subst 19489 216 7937 8855 19491
subst 19480 19483 19481 19487 19492
subst 19480 19481 17001 19482 19493
refl 19254
law 19495
subst 19479 19253 17001 19494 19496
subst 19473 17043 17003 17137 19497
subst 19473 17003 16878 17042 19498
subst 19473 16878 16794 19478 19499
mp 19472 19476 19500
mp 19222 19471 19501
mp 19149 19217 19502
intro 19503
intro 19504
gen 19505
gen 19506
gen 19507
gen 19508
gen 19509
gen 19510
mp 852 19142 19511
intro 19512
* 821 821
+ 19514 1
* 823 823
= 19515 19516
imp 19517 89
all 19518
imp 19519 89
* 17335 17335
+ 19521 1
= 19522 803
imp 19523 89
all 19524
imp 19525 89
imp 19526 19369
spec 819 823 1535
spec 19527 8391 19528
+ 8986 1
= 19530 19516
imp 19531 89
all 19532
imp 19533 89
= 19515 8986
imp 19535 89
all 19536
imp 19537 89
= 19522 9048
imp 19539 89
all 19540
imp 19541 89
+ 9048 1
= 19543 5
imp 19544 89
all 19545
imp 19546 89
= 19522 5
imp 19548 89
all 19549
imp 19550 89
imp 19547 19551
imp 19542 19552
* 8391 8391
* 19238 19238
+ 19555 1
= 19556 17
imp 19557 89
all 19558
imp 19559 89
= 19556 5
imp 19561 89
all 19562
imp 19563 89
imp 108 19564
imp 19560 19565
all 19566
spec 125 19516 1535
spec 19567 8973 19568
spec 19553 19554 19569
= 19516 8973
= 19514 1
imp 19572 19551
spec 110 19516 1535
spec 19573 8973 19574
= 1 8986
= 8986 1
* 7992 16895
= 19578 1
* 17 9257
* 17 19580
* 127 19581
= 19582 1
* 127 19580
* 17 19584
= 19585 70
= 19584 1
* 221 9171
spec 8380 9171 8381
* 146 9257
* 1 9257
= 19590 19591
refl 9496
law 19593
subst 19592 148 221 8386 19594
= 1 19590
spec 8392 9171 8393
subst 19596 9496 9491 19597 19594
subst 19587 9496 19588 19595 19598
subst 19587 19588 9173 19589 19599
refl 9848
law 19601
subst 19586 9491 9173 19600 19602
* 221 9490
spec 8380 9490 8381
* 146 19580
* 1 19580
= 19606 19607
refl 9856
law 19609
subst 19608 148 221 8386 19610
= 1 19606
spec 8392 9490 8393
subst 19612 9856 9845 19613 19610
subst 19583 9856 19604 19611 19614
subst 19583 19604 9848 19605 19615
subst 19583 9848 9174 19603 19616
* 7374 16895
* 127 19618
= 19619 270
= 19618 1
* 17 9256
* 17 19622
* 127 19623
= 19624 1
* 127 19622
* 17 19626
= 19627 70
= 19626 1
* 221 9170
spec 8380 9170 8381
* 146 9256
* 1 9256
= 19632 19633
refl 9890
law 19635
subst 19634 148 221 8386 19636
= 1 19632
spec 8392 9170 8393
subst 19638 9890 9883 19639 19636
subst 19629 9890 19630 19637 19640
subst 19629 19630 9490 19631 19641
refl 9884
law 19643
subst 19628 9883 9490 19642 19644
* 221 9877
spec 8380 9877 8381
* 146 19622
* 1 19622
= 19648 19649
refl 9907
law 19651
subst 19650 148 221 8386 19652
= 1 19648
spec 8392 9877 8393
subst 19654 9907 9879 19655 19652
subst 19625 9907 19646 19653 19656
subst 19625 19646 9884 19647 19657
subst 19625 9884 9844 19645 19658
* 244 16895
* 127 19660
= 19661 270
= 19660 1
* 244 16894
* 17 19664
= 19665 70
= 19664 1
* 8262 212
spec 17799 212 17800
* 245 244
= 19670 2414
refl 9934
law 19672
subst 19671 285 8262 17757 19673
= 1 19670
spec 17974 212 17975
subst 19675 9934 9927 19676 19673
subst 19667 9934 19668 19674 19677
subst 19667 19668 9877 19669 19678
refl 9928
law 19680
subst 19666 9927 9877 19679 19681
* 8262 8262
spec 17799 8262 17800
* 245 16894
* 1 16894
= 19685 19686
refl 9950
law 19688
subst 19687 285 8262 17757 19689
= 1 19685
spec 17974 8262 17975
subst 19691 9950 9921 19692 19689
subst 19663 9950 19683 19690 19693
subst 19663 19683 9928 19684 19694
subst 19663 9928 9878 19682 19695
refl 9922
law 19697
subst 19662 9921 9878 19696 19698
spec 17731 8585 17732
subst 19621 9922 9879 19699 19700
subst 19621 9879 9844 19659 19701
refl 9871
law 19703
subst 19620 9870 9844 19702 19704
* 7992 1
* 127 17208
= 19706 19707
spec 8367 7956 8368
spec 19708 8585 19709
subst 19579 9871 9845 19705 19710
subst 19579 9845 9174 19617 19711
* 7992 246
= 19713 19706
refl 9974
law 19715
subst 19714 316 8585 18020 19716
* 1 246
= 8986 19718
refl 8973
law 19720
subst 19719 214 7957 18009 19721
subst 19577 9974 9840 19717 19722
subst 19577 9840 9174 19712 19723
subst 19576 8973 9174 19724 19721
* 9569 9569
= 19726 1
* 7374 9569
* 17 19728
= 19729 70
= 19728 1
* 244 9569
* 127 19732
= 19733 270
= 19732 1
* 244 7374
* 17 19736
= 19737 70
= 19736 1
* 7956 212
spec 17731 212 17732
* 416 244
= 19742 2414
refl 9520
law 19744
subst 19743 213 7956 17726 19745
= 1 19742
* 416 1
* 244 270
= 19748 19749
spec 3950 112 3951
spec 19750 212 19751
subst 19747 9520 9514 19752 19745
subst 19739 9520 19740 19746 19753
subst 19739 19740 9171 19741 19754
refl 9515
law 19756
subst 19738 9514 9171 19755 19757
* 8262 7956
spec 17799 7956 17800
* 245 7374
* 1 7374
= 19761 19762
refl 9540
law 19764
subst 19763 285 8262 17757 19765
= 1 19761
spec 17974 7956 17975
subst 19767 9540 9509 19768 19765
subst 19735 9540 19759 19766 19769
subst 19735 19759 9515 19760 19770
subst 19735 9515 9490 19758 19771
refl 9510
law 19773
subst 19734 9509 9490 19772 19774
spec 17731 9281 17732
subst 19731 9510 9491 19775 19776
subst 19731 9491 9173 19600 19777
refl 9485
law 19779
subst 19730 9484 9173 19778 19780
* 17 17208
= 9572 19782
spec 8098 7956 8099
spec 19783 9281 19784
subst 19727 9485 9174 19781 19785
* 9281 823
* 9569 821
= 19788 9572
refl 19787
law 19790
subst 19789 823 9281 17985 19791
= 19514 17989
refl 19516
law 19794
subst 19793 823 9281 17985 19795
subst 19572 19787 9403 19792 19796
subst 19572 9403 9174 19786 19797
subst 19572 9174 8973 19725 19798
mp 19571 19575 19799
mp 19538 19570 19800
+ 8973 1
= 19802 19516
imp 19803 89
all 19804
imp 19805 89
= 19530 8973
imp 19807 89
all 19808
imp 19809 89
= 19543 8986
imp 19811 89
all 19812
imp 19813 89
= 19530 5
imp 19815 89
all 19816
imp 19817 89
imp 19818 19547
imp 19814 19819
+ 10744 1
= 19821 17
imp 19822 89
all 19823
imp 19824 89
= 19821 5
imp 19826 89
all 19827
imp 19828 89
imp 108 19829
imp 19825 19830
all 19831
spec 125 8973 1535
spec 19832 9015 19833
spec 19820 19554 19834
= 19543 9096
imp 19836 89
all 19837
imp 19838 89
imp 17667 19839
imp 19322 19840
+ 9128 1
= 19842 9107
imp 19843 89
all 19844
imp 19845 89
imp 108 19846
imp 19333 19847
all 19848
* 570 17
+ 19850 1
= 19851 148
imp 19852 89
all 19853
imp 19854 89
imp 108 19855
imp 19347 19856
all 19857
all 19858
spec 157 214 1535
spec 19859 216 19860
spec 19849 316 19861
spec 19841 7836 19862
mp 422 19863 1535
mp 427 19864 1535
mp 19810 19835 19865
= 9015 19554
imp 9838 19818
spec 110 9015 1535
spec 19868 19554 19869
= 1 19516
= 19516 1
* 9278 8391
= 19787 9470
refl 19873
law 19875
subst 19874 8391 9278 17108 19876
= 19516 17112
refl 19554
law 19879
subst 19878 8391 9278 17108 19880
subst 19872 19873 9400 19877 19881
subst 19872 9400 9156 9561 19882
subst 19871 19554 9156 19883 19880
subst 9838 9156 19554 19884 9984
mp 19867 19870 19885
mp 19806 19866 19886
mp 19534 19801 19887
mp 19520 19529 19888
intro 19889
intro 19890
gen 19891
gen 19892
gen 19893
gen 19894
gen 19895
gen 19896
mp 835 19513 19897
intro 19898
imp 795 89
spec 801 1 1535
spec 800 5 19901
= 805 803
imp 19903 89
all 19904
imp 19905 89
* 1 1
spec 181 19907 1535
= 805 812
imp 19909 89
all 19910
imp 19911 89
s 812
+ 19913 1
= 19914 8581
imp 19915 89
all 19916
imp 19917 89
+ 8581 1
= 19919 5
imp 19920 89
all 19921
imp 19922 89
= 19914 5
imp 19924 89
all 19925
imp 19926 89
imp 19923 19927
imp 19918 19928
s 8581
+ 19930 1
= 19931 17
imp 19932 89
all 19933
imp 19934 89
= 19931 5
imp 19936 89
all 19937
imp 19938 89
imp 108 19939
imp 19935 19940
all 19941
s 19907
spec 125 19943 1535
spec 19942 803 19944
spec 19929 19907 19945
+ 806 1
= 19947 812
imp 19948 89
all 19949
imp 19950 89
* 168 168
= 19914 19952
imp 19953 89
all 19954
imp 19955 89
+ 19952 1
= 19957 5
imp 19958 89
all 19959
imp 19960 89
imp 19961 19927
imp 19956 19962
* 193 193
spec 19942 19964 19944
spec 19963 803 19965
spec 810 1 1535
mp 810 19966 19967
= 169 112
imp 19969 89
all 19970
imp 19971 89
= 19957 148
imp 19973 89
all 19974
imp 19975 89
imp 186 19976
imp 19972 19977
+ 18091 1
= 19979 127
imp 19980 89
all 19981
imp 19982 89
* 18091 17
+ 19984 1
= 19985 489
imp 19986 89
all 19987
imp 19988 89
imp 108 19989
imp 19983 19990
all 19991
* 927 17
+ 19993 1
= 19994 148
imp 19995 89
all 19996
imp 19997 89
imp 108 19998
imp 932 19999
all 20000
all 20001
spec 157 193 1535
spec 20002 5 20003
spec 19992 193 20004
spec 19978 5 20005
mp 795 20006 1535
mp 795 20007 1535
mp 19951 19968 20008
mp 19912 19946 20009
mp 817 20010 1535
mp 19906 19908 20011
intro 20012
mp 19900 19902 20013
intro 20014
gen 20015
gen 20016
mp 820 19899 20017
intro 20018
+ 1 1
+ 19943 20020
= 20021 19964
spec 808 20020 1535
+ 5 5
+ 804 20024
= 20025 1
+ 1 19907
+ 1 20027
+ 51 20028
= 1 806
= 806 1
* 358 358
* 17069 17069
= 20033 1
+ 358 20027
+ 17069 1
+ 51 8
= 20036 20037
all 20038
spec 23 51 1535
spec 20039 1 20040
spec 20038 20027 20041
* 51 358
* 1 358
+ 20043 20044
* 51 17069
* 5 17069
+ 20046 20047
= 20048 1
+ 358 20044
+ 17069 20047
= 20051 20036
= 20047 1
+ 52 19907
* 5 51
+ 20055 803
+ 1 803
= 20056 20057
spec 53 1 1535
refl 20054
law 20060
subst 20058 52 1 20059 20061
* 5 358
+ 20055 59
= 20063 20064
spec 74 1 1535
spec 73 51 20066
spec 20065 1 20067
subst 20053 20054 20027 20062 20068
refl 20050
law 20070
subst 20052 20044 20027 20069 20071
+ 1 20047
= 20048 20073
= 20046 1
* 51 51
+ 20076 55
+ 20076 2504
= 20078 1
+ 51 55
+ 51 2504
= 20081 358
spec 56 1 1535
refl 20080
law 20084
subst 20082 55 1 20083 20085
+ 1 2504
= 20078 20087
spec 56 51 1535
refl 20077
law 20090
subst 20088 20076 51 20089 20091
subst 20079 20080 358 20086 20092
= 20043 20077
spec 9687 51 9688
spec 20094 1 20095
subst 20075 20077 358 20093 20096
refl 20045
law 20098
subst 20074 20043 358 20097 20099
subst 20049 20050 20035 20072 20100
spec 17073 1 17074
spec 17072 358 20102
subst 20034 20045 20035 20101 20103
subst 20034 20035 20029 20042 20104
* 358 193
* 17069 6
= 20107 17070
= 6 1
+ 1 51
spec 15 1 1535
spec 14 51 20111
+ 5 51
= 1 20113
= 20113 1
+ 1 0
s 20116
+ 5 0
s 20118
= 20119 193
add0 1
law 20121
refl 20117
law 20123
subst 20120 20116 1 20122 20124
addS 1 0
law 20126
subst 20115 20117 193 20125 20127
refl 20110
law 20129
subst 20114 20110 193 20128 20130
subst 20109 20110 358 20112 20131
refl 20106
law 20133
subst 20108 193 358 20132 20134
* 1 6
= 806 20136
refl 19964
law 20138
subst 20137 193 358 20132 20139
subst 20031 20106 20032 20135 20140
subst 20031 20032 20029 20105 20141
subst 20030 19964 20029 20142 20139
+ 51 19907
+ 20144 20020
+ 51 803
+ 20146 20024
= 20147 1
+ 19907 20020
+ 51 20149
+ 803 20024
+ 51 20151
= 20152 358
= 20151 1
+ 19907 1
+ 1 20155
+ 803 5
+ 5 20157
= 20158 8
+ 803 1
= 20160 20057
spec 15 19907 1535
spec 20161 1 20162
refl 20156
law 20164
subst 20159 20155 20027 20163 20165
+ 803 8
+ 5 20160
= 20167 20168
+ 812 8
+ 5 813
= 20170 20171
all 20172
spec 34 19907 1535
spec 20173 1 20174
spec 20169 1 20175
subst 20154 20156 20028 20166 20176
refl 20150
law 20178
subst 20153 20149 20028 20177 20179
+ 20146 1
+ 51 20160
= 20181 20182
spec 20039 19907 20040
spec 20183 20020 20184
subst 20148 20150 20029 20180 20185
+ 1 20024
= 20025 20187
= 804 1
+ 19907 51
spec 20161 51 20162
+ 803 51
= 1 20192
= 20192 1
+ 19907 0
s 20195
+ 803 0
s 20197
= 20198 193
add0 19907
law 20200
refl 20196
law 20202
subst 20199 20195 19907 20201 20203
addS 19907 0
law 20205
subst 20194 20196 19943 20204 20206
refl 20190
law 20208
subst 20193 20190 19943 20207 20209
subst 20189 20190 20144 20191 20210
refl 20021
law 20212
subst 20188 19943 20144 20211 20213
subst 20026 20145 20029 20186 20214
subst 20026 20029 19964 20143 20215
mp 20022 20023 20216
intro 20217
gen 20218
mp 811 20019 20219
intro 20220
imp 204 89
spec 797 1 1535
spec 796 5 20223
mp 20222 20224 1535
mp 186 1535 20225
intro 20226
dne 20227
intro 20228
gen 20229
gen 20230
mp 802 20221 20231
intro 20232
= 1 5
imp 20234 89
spec 210 1 1535
spec 209 5 20236
imp 121 89
= 8 112
imp 20239 89
all 20240
imp 20241 89
imp 20238 20242
spec 206 5 1535
spec 20243 1 20244
mp 200 20245 1535
mp 204 20237 20246
= 17 1
imp 20248 121
spec 110 5 1535
spec 20249 1 20250
refl 1
law 20252
subst 20234 1 5 1535 20253
mp 104 20251 20254
mp 108 1535 20255
intro 20256
mp 20235 20247 20257
intro 20258
gen 20259
gen 20260
mp 798 20233 20261
intro 20262
* 2645 0
* 2641 212
+ 20264 20265
+ 611 20266
= 20267 1
+ 7353 764
+ 7297 20266
= 20270 7358
= 20266 1
+ 0 612
+ 0 20265
= 20274 2
= 20265 1
= 20265 2419
= 2641 1
+ 7297 0
add0 7297
law 20280
+ 3132 1
= 3133 20282
refl 7486
law 20284
subst 20283 608 0 3743 20285
= 2641 3747
refl 611
law 20288
subst 20287 445 7297 7308 20289
subst 20278 7486 20279 20286 20290
subst 20278 20279 7297 20281 20291
refl 612
law 20293
subst 20277 611 7297 20292 20294
subst 20276 7367 7352 7425 20295
refl 20273
law 20297
subst 20275 612 7352 20296 20298
+ 1 20265
= 20266 20300
= 20264 1
= 20264 3731
= 2645 1
= 2645 5950
refl 615
law 20306
subst 20305 613 0 7276 20307
subst 20304 4128 853 5949 20308
subst 20304 853 0 3722 20309
refl 616
law 20311
subst 20303 615 0 20310 20312
subst 20302 608 0 3743 20313
refl 764
law 20315
subst 20301 616 0 20314 20316
subst 20272 20273 7449 20299 20317
subst 20272 7449 7352 7450 20318
refl 20269
law 20320
subst 20271 764 7352 20319 20321
+ 1 20266
= 20267 20323
refl 765
law 20325
subst 20324 763 7353 7496 20326
subst 20268 20269 7357 20322 20327
subst 20268 7357 7354 7362 20328
subst 20268 7354 6986 7444 20329
+ 20267 127
= 3901 20331
* 2641 0
* 2645 212
+ 20333 20334
+ 615 20335
= 20336 1
+ 0 760
+ 0 20335
= 20339 2
= 20335 1
+ 0 623
+ 0 20334
= 20343 2
= 20334 1
= 20334 2419
refl 623
law 20347
subst 20346 615 0 20310 20348
subst 20345 629 0 7270 20349
refl 20342
law 20351
subst 20344 623 0 20350 20352
+ 1 20334
= 20335 20354
= 20333 1
= 20333 3731
refl 624
law 20358
subst 20357 611 7297 20292 20359
subst 20356 7298 0 7300 20360
refl 760
law 20362
subst 20355 624 0 20361 20363
subst 20341 20342 853 20353 20364
subst 20341 853 0 3722 20365
refl 20338
law 20367
subst 20340 760 0 20366 20368
+ 1 20335
= 20336 20370
refl 761
law 20372
subst 20371 759 0 7339 20373
subst 20337 20338 853 20369 20374
subst 20337 853 0 3722 20375
subst 20332 761 0 20376 1535
subst 10139 765 6986 20330 20377
mp 10017 10138 20378
+ 7583 17
= 13 20380
subst 20381 770 6982 7578 1535
subst 10239 774 0 7625 20382
mp 10014 20379 20383
imp 7638 10332
imp 16092 20385
imp 7662 10343
imp 16103 20387
all 20388
imp 7689 10355
imp 16115 20390
all 20391
all 20392
imp 7716 10368
imp 15271 20394
all 20395
all 20396
all 20397
spec 714 444 1535
spec 20398 448 20399
spec 20393 244 20400
spec 20389 212 20401
spec 20386 127 20402
mp 574 20403 16224
mp 751 20404 7786
mp 10012 20384 20405
intro 20406
intro 20407
intro 20408
intro 20409
intro 20410
intro 20411
gen 20412
gen 20413
gen 20414
gen 20415
gen 20416
gen 20417
gen 20418
gen 20419
gen 20420
mp 791 20263 20421
intro 20422
mp 192 1535 1535
mp 727 1535 20424
intro 20425
+ 8799 1
= 20427 242
imp 20428 89
all 20429
imp 20430 89
subst 20234 1 0 1535 20253
= 8 242
imp 20433 89
all 20434
imp 20435 89
* 17 0
* 20437 0
= 1 543
= 543 1
= 543 3731
mul0 17
law 20442
refl 20438
law 20444
subst 20441 20437 0 20443 20445
subst 20440 608 0 3743 20446
subst 20439 20438 0 20447 20445
spec 97 2505 1535
subst 20436 0 20438 20448 20449
subst 20431 0 1 20432 20450
mp 727 1535 20451
intro 20452
mp 192 20426 20453
intro 20454
dne 20455
intro 20456
mp 728 1535 1535
intro 20458
intro 20459
mp 730 1535 20460
intro 20461
dne 20462
mp 728 20457 20463
intro 20464
mp 722 1535 1535
intro 20466
intro 20467
mp 730 1535 20468
intro 20469
dne 20470
mp 722 20465 20471
intro 20472
mp 731 1535 1535
intro 20474
intro 20475
mp 733 1535 20476
intro 20477
dne 20478
mp 731 20473 20479
intro 20480
mp 716 1535 1535
intro 20482
intro 20483
mp 733 1535 20484
intro 20485
dne 20486
mp 716 20481 20487
intro 20488
mp 734 20489 1535
intro 20490
gen 20491
gen 20492
gen 20493
mp 738 20423 20494
intro 20495
+ 10432 521
+ 20497 1
= 20498 10435
imp 20499 89
all 20500
imp 20501 89
= 10434 20497
imp 20503 89
all 20504
imp 20505 89
+ 10482 7824
= 10484 20507
imp 20508 89
all 20509
imp 20510 89
+ 20507 1
= 20512 5
imp 20513 89
all 20514
imp 20515 89
imp 20516 10498
imp 20511 20517
+ 10451 7860
spec 10515 20519 10518
spec 20518 10501 20520
= 10517 20519
spec 10523 20519 10524
= 1 20497
= 20497 1
= 20497 10578
refl 20519
law 20527
subst 20526 10451 9708 10651 20528
subst 20525 10572 10533 10577 20529
subst 20525 10533 10530 10571 20530
subst 20524 20519 10530 20531 20528
subst 10522 10530 20519 20532 10661
mp 20522 20523 20533
mp 20506 20521 20534
+ 7808 521
+ 20536 1
= 20537 10435
imp 20538 89
all 20539
imp 20540 89
= 20498 20536
imp 20542 89
all 20543
imp 20544 89
+ 7881 7824
= 20512 20546
imp 20547 89
all 20548
imp 20549 89
+ 20546 1
= 20551 5
imp 20552 89
all 20553
imp 20554 89
imp 20555 20516
imp 20550 20556
+ 10502 10455
+ 20558 1
= 20559 17
imp 20560 89
all 20561
imp 20562 89
= 20559 5
imp 20564 89
all 20565
imp 20566 89
imp 108 20567
imp 20563 20568
all 20569
+ 7839 7860
spec 125 20519 1535
spec 20570 20571 20572
spec 20557 10501 20573
+ 10432 1
= 20575 7808
imp 20576 89
all 20577
imp 20578 89
+ 10482 1
= 20580 7881
imp 20581 89
all 20582
imp 20583 89
+ 7881 5
= 20512 20585
imp 20586 89
all 20587
imp 20588 89
imp 10721 20589
imp 20584 20590
+ 10502 1
= 20592 7904
imp 20593 89
all 20594
imp 20595 89
+ 10502 17
+ 20597 1
+ 7904 5
= 20598 20599
imp 20600 89
all 20601
imp 20602 89
imp 108 20603
imp 20596 20604
all 20605
+ 10745 10744
+ 20607 1
= 20608 112
imp 20609 89
all 20610
imp 20611 89
+ 20607 17
+ 20613 1
= 20614 135
imp 20615 89
all 20616
imp 20617 89
imp 108 20618
imp 20612 20619
all 20620
all 20621
spec 144 10451 1535
spec 20622 7839 20623
spec 20606 7860 20624
spec 20591 7860 20625
= 1765 417
imp 20627 89
all 20628
imp 20629 89
+ 9099 8986
+ 20631 1
+ 7879 9096
= 20632 20633
imp 20634 89
all 20635
imp 20636 89
imp 9095 20637
imp 20630 20638
= 595 877
imp 20640 89
all 20641
imp 20642 89
+ 9112 9111
+ 20644 1
+ 9108 9107
= 20645 20646
imp 20647 89
all 20648
imp 20649 89
imp 108 20650
imp 20643 20651
all 20652
= 1229 112
imp 20654 89
all 20655
imp 20656 89
* 450 5
+ 20658 437
+ 20659 1
* 450 17
+ 20661 148
= 20660 20662
imp 20663 89
all 20664
imp 20665 89
imp 108 20666
imp 20657 20667
all 20668
all 20669
spec 501 242 1535
spec 20670 216 20671
spec 20653 7836 20672
spec 20639 2505 20673
mp 507 20674 1535
mp 703 20675 1535
mp 20579 20626 20676
mp 10707 20677 10784
mp 20545 20574 20678
= 20571 10501
= 20536 1
imp 20681 20555
spec 110 20571 1535
spec 20682 10501 20683
= 20536 10578
refl 20571
law 20686
subst 20685 7839 7947 8959 20687
subst 20681 10905 10868 10910 20688
subst 20681 10868 9163 10904 20689
subst 20681 9163 10501 10867 20690
mp 20680 20684 20691
mp 20541 20679 20692
mp 20502 20535 20693
mp 10439 10471 20694
intro 20695
intro 20696
gen 20697
gen 20698
gen 20699
gen 20700
gen 20701
mp 715 20496 20702
intro 20703
= 212 439
= 113 244
imp 20706 89
all 20707
imp 20708 89
= 128 448
imp 20710 89
all 20711
imp 20712 89
* 1344 244
= 1229 20714
imp 20715 89
all 20716
imp 20717 89
= 503 650
imp 20719 89
all 20720
imp 20721 89
imp 20718 20722
imp 15239 20723
imp 20713 20724
* 1489 448
= 567 20726
imp 20727 89
all 20728
imp 20729 89
= 510 7012
imp 20731 89
all 20732
imp 20733 89
imp 20730 20734
imp 14881 20735
imp 14917 20736
all 20737
* 1186 112
* 20739 112
= 1724 20740
imp 20741 89
all 20742
imp 20743 89
imp 20744 10338
imp 121 20745
imp 15258 20746
all 20747
all 20748
imp 11100 10350
imp 121 20750
imp 415 20751
all 20752
all 20753
all 20754
spec 15284 448 15285
spec 20755 212 20756
spec 20749 127 20757
spec 20738 17 20758
spec 20725 5 20759
+ 440 1
= 20761 244
imp 20762 89
all 20763
imp 20764 89
= 113 440
imp 20766 89
all 20767
imp 20768 89
= 128 979
imp 20770 89
all 20771
imp 20772 89
= 1041 5
imp 20774 89
all 20775
imp 20776 89
imp 20777 18716
imp 20773 20778
spec 18818 10015 18820
spec 20779 212 20780
= 17 10015
spec 18825 10015 18826
= 1 440
spec 3 17 1535
refl 10015
law 20786
subst 20784 10015 17 20785 20787
mp 20782 20783 20788
mp 20769 20781 20789
= 18480 244
imp 20791 89
all 20792
imp 20793 89
= 20761 15993
imp 20795 89
all 20796
imp 20797 89
= 1041 1258
imp 20799 89
all 20800
imp 20801 89
+ 1258 1
= 20803 5
imp 20804 89
all 20805
imp 20806 89
imp 20807 20777
imp 20802 20808
= 13660 17
imp 20810 89
all 20811
imp 20812 89
= 13660 5
imp 20814 89
all 20815
imp 20816 89
imp 108 20817
imp 20813 20818
all 20819
spec 125 10015 1535
spec 20820 439 20821
spec 20809 212 20822
= 1041 14795
imp 20824 89
all 20825
imp 20826 89
imp 18716 20827
imp 15046 20828
spec 15363 17 15364
spec 20829 17 20830
mp 15350 20831 15367
mp 18872 20832 18907
mp 20798 20823 20833
= 439 212
= 15993 1
imp 20836 20807
spec 110 439 1535
spec 20837 212 20838
= 1 244
refl 212
law 20841
subst 20840 212 439 1535 20842
mp 20835 20839 20843
mp 20794 20834 20844
mp 20765 20790 20845
mp 20709 20760 20846
= 127 5
spec 15318 5 15319
= 1 17
refl 5
law 20851
subst 20850 5 127 1535 20852
mp 20848 20849 20853
mp 18811 20847 20854
mp 686 20855 1535
intro 20856
= 14716 858
= 244 14716
imp 739 20859
imp 20858 20860
= 14766 14780
= 448 14766
imp 376 20863
imp 20862 20864
all 20865
= 13792 18
= 17 13792
imp 376 20868
imp 20867 20869
all 20870
all 20871
spec 392 244 1535
spec 20872 212 20873
spec 20866 112 20874
spec 20861 17 20875
mp 679 20876 1535
mp 1661 20877 1535
mp 20705 20857 20878
intro 20879
mp 1661 20880 16599
intro 20881
mp 461 1535 20882
mp 469 20883 14651
intro 20884
mp 472 14642 20885
intro 20886
intro 20887
mp 14637 20888 14662
intro 20889
mp 191 20890 14668
intro 20891
mp 14640 20892 14692
intro 20893
intro 20894
intro 20895
intro 20896
intro 20897
gen 20898
gen 20899
gen 20900
gen 20901
gen 20902
gen 20903
gen 20904
gen 20905
mp 699 20704 20906
intro 20907
+ 20334 20333
+ 1413 20909
= 20910 1
+ 0 625
+ 0 20909
= 20913 2
= 20909 1
+ 0 624
+ 0 20333
= 20917 2
refl 20916
law 20919
subst 20918 624 0 20361 20920
+ 1 20333
= 20909 20922
refl 625
law 20924
subst 20923 623 0 20350 20925
subst 20915 20916 853 20921 20926
subst 20915 853 0 3722 20927
refl 20912
law 20929
subst 20914 625 0 20928 20930
+ 1 20909
= 20910 20932
refl 626
law 20934
subst 20933 622 0 10229 20935
subst 20911 20912 853 20931 20936
subst 20911 853 0 3722 20937
+ 20910 127
= 3901 20939
+ 20265 20264
+ 1415 20941
= 20942 1
+ 7353 617
+ 7297 20941
= 20945 7358
= 20941 1
+ 7352 616
+ 10151 20264
= 20949 10153
refl 20948
law 20951
subst 20950 616 0 20314 20952
+ 1 20264
= 20941 20954
refl 617
law 20956
subst 20955 612 7352 20296 20957
subst 20947 20948 10147 20953 20958
subst 20947 10147 7352 10149 20959
refl 20944
law 20961
subst 20946 617 7352 20960 20962
+ 1 20941
= 20942 20964
refl 618
law 20966
subst 20965 610 7353 10184 20967
subst 20943 20944 7357 20963 20968
subst 20943 7357 7354 7362 20969
subst 20943 7354 6986 7444 20970
subst 20940 618 6986 20971 1535
subst 7256 626 0 20938 20972
mp 6988 7255 20973
+ 10275 17
= 13 20975
subst 20976 633 0 10270 1535
subst 7506 639 6982 10320 20977
mp 6984 20974 20978
imp 10327 7650
imp 16092 20980
imp 10338 7675
imp 16103 20982
all 20983
imp 10350 7701
imp 16115 20985
all 20986
all 20987
imp 10363 7727
imp 15271 20989
all 20990
all 20991
all 20992
spec 531 444 1535
spec 20993 448 20994
spec 20988 244 20995
spec 20984 212 20996
spec 20981 127 20997
mp 574 20998 16224
mp 601 20999 10412
mp 6981 20979 21000
intro 21001
intro 21002
intro 21003
intro 21004
intro 21005
intro 21006
gen 21007
gen 21008
gen 21009
gen 21010
gen 21011
gen 21012
gen 21013
gen 21014
gen 21015
mp 677 20908 21016
intro 21017
mp 377 1535 1535
mp 539 1535 21019
intro 21020
= 3060 216
imp 21022 89
all 21023
imp 21024 89
subst 20850 5 0 1535 20852
= 8 216
imp 21027 89
all 21028
imp 21029 89
= 1 546
= 546 1
= 546 3731
mul0 51
law 21034
refl 546
law 21036
subst 21033 545 0 21035 21037
subst 21032 608 0 3743 21038
subst 21031 546 0 21039 21037
* 70 1
spec 97 21041 1535
subst 21030 0 546 21040 21042
subst 21025 0 5 21026 21043
mp 539 1535 21044
intro 21045
mp 377 21021 21046
intro 21047
dne 21048
intro 21049
mp 551 1535 1535
intro 21051
intro 21052
mp 553 1535 21053
intro 21054
dne 21055
mp 551 21050 21056
intro 21057
mp 540 1535 1535
intro 21059
intro 21060
mp 553 1535 21061
intro 21062
dne 21063
mp 540 21058 21064
intro 21065
mp 554 1535 1535
intro 21067
intro 21068
mp 556 1535 21069
intro 21070
dne 21071
mp 554 21066 21072
intro 21073
mp 534 1535 1535
intro 21075
intro 21076
mp 556 1535 21077
intro 21078
dne 21079
mp 534 21074 21080
intro 21081
mp 557 21082 1535
intro 21083
gen 21084
gen 21085
gen 21086
mp 561 21018 21087
intro 21088
+ 7808 516
+ 21090 1
= 21091 7811
imp 21092 89
all 21093
imp 21094 89
= 7810 21090
imp 21096 89
all 21097
imp 21098 89
+ 7881 7818
= 7883 21100
imp 21101 89
all 21102
imp 21103 89
+ 21100 1
= 21105 5
imp 21106 89
all 21107
imp 21108 89
imp 21109 7898
imp 21104 21110
+ 7839 7864
spec 7917 21112 7921
spec 21111 7901 21113
= 7920 21112
spec 7926 21112 7927
= 1 21090
= 21090 1
= 21090 8569
refl 21112
law 21120
subst 21119 7839 7947 8959 21121
subst 21118 8034 7951 8568 21122
subst 21118 7951 7944 8033 21123
subst 21117 21112 7944 21124 21121
subst 7925 7944 21112 21125 8969
mp 21115 21116 21126
mp 21099 21114 21127
+ 10432 516
+ 21129 1
= 21130 7811
imp 21131 89
all 21132
imp 21133 89
= 21091 21129
imp 21135 89
all 21136
imp 21137 89
+ 10482 7818
= 21105 21139
imp 21140 89
all 21141
imp 21142 89
+ 21139 1
= 21144 5
imp 21145 89
all 21146
imp 21147 89
imp 21148 21109
imp 21143 21149
+ 7904 7843
+ 21151 1
= 21152 17
imp 21153 89
all 21154
imp 21155 89
= 21152 5
imp 21157 89
all 21158
imp 21159 89
imp 108 21160
imp 21156 21161
all 21162
+ 10451 7864
spec 125 21112 1535
spec 21163 21164 21165
spec 21150 7901 21166
+ 7808 1
= 21168 10432
imp 21169 89
all 21170
imp 21171 89
+ 7881 1
= 21173 10482
imp 21174 89
all 21175
imp 21176 89
+ 10482 5
= 21105 21178
imp 21179 89
all 21180
imp 21181 89
imp 9039 21182
imp 21177 21183
+ 7904 1
= 21185 10502
imp 21186 89
all 21187
imp 21188 89
+ 7904 17
+ 21190 1
+ 10502 5
= 21191 21192
imp 21193 89
all 21194
imp 21195 89
imp 108 21196
imp 21189 21197
all 21198
+ 9067 9065
+ 21200 1
= 21201 112
imp 21202 89
all 21203
imp 21204 89
+ 21200 17
+ 21206 1
= 21207 135
imp 21208 89
all 21209
imp 21210 89
imp 108 21211
imp 21205 21212
all 21213
all 21214
spec 144 7839 1535
spec 21215 10451 21216
spec 21199 7864 21217
spec 21184 7864 21218
+ 9099 7880
+ 21220 1
+ 8987 9096
= 21221 21222
imp 21223 89
all 21224
imp 21225 89
imp 10769 21226
imp 20630 21227
spec 20653 2505 20672
spec 21228 7836 21229
mp 507 21230 1535
mp 514 21231 1535
mp 21172 21219 21232
mp 9025 21233 9145
mp 21138 21167 21234
= 21164 7901
= 21129 1
imp 21237 21148
spec 110 21164 1535
spec 21238 7901 21239
= 21129 8569
refl 21164
law 21242
subst 21241 10451 9708 10651 21243
subst 21237 9761 9709 9766 21244
subst 21237 9709 9163 9760 21245
subst 21237 9163 7901 9707 21246
mp 21236 21240 21247
mp 21134 21235 21248
mp 21095 21128 21249
mp 7815 7867 21250
intro 21251
intro 21252
gen 21253
gen 21254
gen 21255
gen 21256
gen 21257
mp 532 21089 21258
intro 21259
+ 7816 1
+ 213 146
= 21261 21262
imp 21263 89
all 21264
imp 21265 89
+ 7841 1
+ 416 213
= 21267 21268
imp 21269 89
all 21270
imp 21271 89
+ 7816 59
= 21273 21262
spec 21270 59 1535
+ 7840 8260
+ 21276 69
+ 416 8041
= 21277 21278
= 1 439
refl 442
law 21281
subst 21280 442 127 1535 21282
subst 18916 127 442 21283 18918
* 439 127
+ 2560 21285
+ 21286 69
* 439 1
+ 416 21288
= 21287 21289
= 1 112
= 1 14750
refl 113
law 21293
subst 21292 113 17 1535 21294
refl 17
law 21296
subst 21291 17 113 21295 21297
* 244 14750
+ 21299 21285
+ 21300 69
= 21301 1
+ 7956 7956
+ 221 21303
+ 2419 21304
+ 64 21305
* 442 113
+ 213 21307
* 439 14750
+ 416 21309
= 1 21310
= 21310 1
+ 221 7956
+ 2419 21313
+ 64 21314
+ 7956 21315
* 5 244
+ 7936 7374
+ 21317 21318
+ 225 21319
+ 7374 21320
= 21321 1
+ 7956 21314
+ 64 21323
+ 7374 21319
+ 225 21325
+ 225 1
= 21326 21327
= 21325 1
+ 7956 21313
+ 2419 21330
+ 7374 21318
+ 21317 21332
+ 21317 1
= 21333 21334
+ 7374 9602
+ 7374 1
+ 7936 21337
= 21336 21338
+ 7353 8
+ 7353 1
+ 5 21341
= 21340 21342
all 21343
spec 34 7956 1535
spec 21344 221 21345
spec 21339 7956 21346
refl 21331
law 21348
subst 21335 21330 21304 21347 21349
+ 7374 21334
+ 21317 21337
= 21351 21352
spec 21344 2419 21345
spec 21353 21313 21354
subst 21329 21331 21305 21350 21355
refl 21324
law 21357
subst 21328 21323 21305 21356 21358
+ 7374 21327
+ 225 21337
= 21360 21361
spec 21344 64 21345
spec 21362 21314 21363
subst 21322 21324 21306 21359 21364
+ 7956 21307
+ 7374 21309
= 21367 21337
= 21309 1
+ 5 212
* 21370 3901
+ 17 244
+ 5 127
* 21372 21373
= 21374 1
+ 64 221
+ 2419 7956
+ 21376 21377
+ 225 7936
+ 21317 7374
+ 21379 21380
= 21381 1
+ 221 21377
+ 64 21383
+ 7936 21380
+ 225 21385
= 21386 21327
+ 7936 21334
+ 21317 9602
= 21388 21389
+ 7956 8
+ 7956 1
+ 5 21392
= 21391 21393
all 21394
spec 34 221 1535
spec 21395 2419 21396
spec 21390 7956 21397
refl 21384
law 21399
subst 21387 21383 21314 21398 21400
+ 21379 1
+ 225 9602
= 21402 21403
+ 8048 5
+ 21405 1
+ 8048 8
= 21406 21407
all 21408
spec 23 64 1535
spec 21409 221 21410
spec 21404 21377 21411
subst 21382 21384 21315 21401 21412
* 5 3901
* 212 3901
+ 21414 21415
* 17 21373
* 244 21373
+ 21417 21418
= 21419 1
+ 21376 21415
+ 21379 21418
= 21422 21402
= 21418 1
+ 7398 213
+ 252 416
= 21426 1
+ 2419 213
+ 21317 416
= 21429 21334
refl 21428
law 21431
subst 21430 213 7956 17726 21432
= 21426 17871
spec 17724 1 17725
refl 21425
law 21436
subst 21434 7398 2419 21435 21437
subst 21427 21428 21377 21433 21438
spec 17883 1 17884
spec 8550 112 21440
subst 21424 21425 21377 21439 21441
refl 21421
law 21443
subst 21423 21415 21377 21442 21444
+ 1 21418
= 21419 21446
= 21417 1
+ 59 221
+ 69 7936
= 21450 9603
refl 21449
law 21452
subst 21451 59 64 8208 21453
* 112 8
+ 148 7861
= 21455 21456
all 21457
spec 74 5 1535
spec 21458 1 21459
spec 72 112 21460
subst 21448 21449 21376 21454 21461
refl 21416
law 21463
subst 21447 21414 21376 21462 21464
subst 21420 21421 21378 21445 21465
* 21372 1
+ 70 2560
= 21467 21468
* 135 1
+ 7861 59
= 21470 21471
all 21472
spec 80 5 1535
spec 21473 212 21474
spec 21469 3901 21475
subst 21375 21416 21378 21466 21476
subst 21375 21378 21315 21413 21477
* 21370 113
* 21372 14750
= 21480 21467
spec 17852 1 17853
refl 21479
law 21483
subst 21481 113 3901 21482 21484
* 1 14750
= 21309 21486
spec 18443 5 18444
refl 21307
law 21489
subst 21487 442 21370 21488 21490
subst 21369 21479 21371 21485 21491
subst 21369 21371 21315 21478 21492
refl 21366
law 21494
subst 21368 21307 21315 21493 21495
+ 1 21309
= 21310 21497
refl 21308
law 21499
subst 21498 213 7956 17726 21500
subst 21312 21366 21316 21496 21501
subst 21312 21316 21306 21365 21502
subst 21311 21308 21306 21503 21500
+ 21305 64
+ 7374 7374
+ 7936 21506
+ 21317 21507
+ 21508 225
= 21509 1
+ 64 21304
+ 2419 21511
+ 21317 21327
+ 225 21334
= 21513 21514
* 17 448
+ 21516 8
+ 21516 1
+ 5 21518
= 21517 21519
all 21520
spec 34 2419 1535
spec 21521 64 21522
spec 21515 21304 21523
+ 21304 64
+ 2419 21525
+ 21507 225
+ 21317 21527
= 21528 21334
= 21527 1
+ 64 21303
+ 221 21531
+ 7936 21327
= 21533 21403
spec 21395 64 21396
spec 21534 21303 21535
+ 21303 64
+ 221 21537
+ 21506 225
+ 7936 21539
= 21540 9602
= 21539 1
+ 64 7956
+ 7956 21543
spec 21362 7956 21363
+ 7956 64
+ 7956 21546
+ 7374 225
+ 7374 21548
= 21549 21337
+ 1 7374
= 21337 21551
spec 15 7956 1535
spec 21552 64 21553
refl 21547
law 21555
subst 21550 21546 21543 21554 21556
+ 21506 1
+ 7374 21337
= 21558 21559
+ 7353 5
+ 21561 1
= 21562 21340
all 21563
spec 23 7956 1535
spec 21564 7956 21565
spec 21560 64 21566
subst 21542 21547 21544 21557 21567
subst 21542 21544 21531 21545 21568
refl 21538
law 21570
subst 21541 21537 21531 21569 21571
+ 21507 1
+ 7936 21558
= 21573 21574
+ 7956 5
+ 21576 1
= 21577 21391
all 21578
spec 23 221 1535
spec 21579 21303 21580
spec 21575 64 21581
subst 21530 21538 21532 21572 21582
subst 21530 21532 21511 21536 21583
refl 21526
law 21585
subst 21529 21525 21511 21584 21586
+ 21508 1
+ 21317 21573
= 21588 21589
+ 21516 5
+ 21591 1
= 21592 21517
all 21593
spec 23 2419 1535
spec 21594 21304 21595
spec 21590 64 21596
subst 21510 21526 21512 21587 21597
subst 21510 21512 21306 21524 21598
+ 21305 59
+ 21508 69
= 21601 21588
refl 21600
law 21603
subst 21602 59 64 8208 21604
+ 1 69
= 21301 21606
* 212 113
* 442 112
+ 21608 21609
= 21300 1
+ 21377 21313
+ 21380 21318
= 21613 1
+ 21380 1
= 21615 21352
spec 21594 7956 21595
spec 21616 21313 21617
subst 21614 21331 21305 21350 21618
+ 21377 21609
+ 21380 21285
= 21621 21615
= 21285 1
* 21370 112
* 21372 127
= 21625 1
+ 221 213
+ 7936 416
= 21628 9602
refl 21627
law 21630
subst 21629 213 7956 17726 21631
spec 21469 112 21475
subst 21626 21627 21313 21632 21633
= 21285 8260
refl 21609
law 21636
subst 21635 442 21370 21488 21637
subst 21623 21624 21313 21634 21638
refl 21620
law 21640
subst 21622 21609 21313 21639 21641
+ 1 21285
= 21300 21643
= 21299 1
= 21299 2560
refl 21608
law 21647
subst 21646 113 3901 21482 21648
subst 21645 21415 21377 21442 21649
refl 21610
law 21651
subst 21644 21608 21377 21650 21652
subst 21611 21620 21612 21642 21653
subst 21611 21612 21305 21619 21654
+ 21610 59
refl 21656
law 21657
subst 21607 21610 21305 21655 21658
subst 21302 21600 21505 21605 21659
subst 21302 21505 21306 21599 21660
subst 21302 21306 21308 21504 21661
subst 21290 113 17 21298 21662
subst 21279 442 127 21284 21663
mp 21274 21275 21664
intro 21665
mp 21272 1535 21666
intro 21667
gen 21668
mp 116 1535 21669
intro 21670
dne 21671
mp 21266 1535 21672
intro 21673
gen 21674
mp 131 1535 21675
intro 21676
dne 21677
intro 21678
intro 21679
gen 21680
gen 21681
gen 21682
gen 21683
mp 502 21260 21684
intro 21685
= 112 244
imp 21687 89
imp 238 21688
imp 21689 89
mp 240 1535 14646
mp 461 1535 14646
= 212 128
= 14716 127
imp 21694 89
all 21695
imp 21696 89
= 8 244
imp 21698 89
all 21699
imp 21700 89
= 17603 2505
imp 21702 89
all 21703
imp 21704 89
imp 907 21705
imp 14900 21706
imp 14896 21707
imp 7634 16628
imp 15495 21709
imp 14917 21710
all 21711
= 7654 242
imp 21713 89
all 21714
imp 21715 89
imp 21716 14909
imp 121 21717
imp 15258 21718
all 21719
all 21720
* 3344 127
+ 21722 1
= 21723 242
imp 21724 89
all 21725
imp 21726 89
imp 21727 14926
imp 121 21728
imp 415 21729
all 21730
all 21731
all 21732
= 14933 214
imp 21734 89
all 21735
imp 21736 89
= 14938 316
imp 21738 89
all 21739
imp 21740 89
imp 21737 21741
imp 121 21742
imp 415 21743
all 21744
all 21745
all 21746
all 21747
spec 435 448 1535
spec 21748 51 21749
spec 21733 212 21750
spec 21721 244 21751
spec 21712 1 21752
spec 21708 112 21753
+ 401 1
= 21755 244
imp 21756 89
all 21757
imp 21758 89
= 8 401
imp 21760 89
all 21761
imp 21762 89
= 25 10015
imp 21764 89
all 21765
imp 21766 89
= 15061 5
imp 21768 89
all 21769
imp 21770 89
imp 21771 108
imp 21767 21772
spec 125 1 1535
spec 124 2 21774
spec 21773 212 21775
= 1 2
spec 110 1 1535
spec 109 2 21778
= 1 401
spec 3 1 1535
refl 2
law 21782
subst 21780 2 1 21781 21783
mp 21777 21779 21784
mp 21763 21776 21785
+ 442 1
= 21787 244
imp 21788 89
all 21789
imp 21790 89
= 21755 442
imp 21792 89
all 21793
imp 21794 89
= 15061 439
imp 21796 89
all 21797
imp 21798 89
= 18467 5
imp 21800 89
all 21801
imp 21802 89
imp 21803 21771
imp 21799 21804
= 20761 17
imp 21806 89
all 21807
imp 21808 89
= 20761 5
imp 21810 89
all 21811
imp 21812 89
imp 108 21813
imp 21809 21814
all 21815
spec 125 2 1535
spec 21816 128 21817
spec 21805 212 21818
= 15061 910
imp 21820 89
all 21821
imp 21822 89
imp 108 21823
imp 15593 21824
= 15061 14780
imp 21826 89
all 21827
imp 21828 89
imp 108 21829
imp 15350 21830
all 21831
spec 15081 127 15082
spec 21832 1 21833
spec 21825 1 21834
mp 16177 21835 16209
spec 92 1 1535
mp 92 21836 21837
mp 21795 21819 21838
= 128 212
= 442 1
imp 21841 21803
spec 110 128 1535
spec 21842 212 21843
subst 20840 212 128 1535 20842
mp 21840 21844 21845
mp 21791 21839 21846
mp 21759 21786 21847
mp 21701 21754 21848
= 244 112
spec 16153 112 16154
subst 18561 112 244 1535 18563
mp 21850 21851 21852
mp 21697 21849 21853
mp 454 21854 1535
intro 21855
= 14671 439
= 244 14671
imp 238 21858
imp 21857 21859
= 14679 14780
= 448 14679
imp 376 21862
imp 21861 21863
all 21864
spec 16703 212 16704
spec 21865 5 21866
spec 21860 1 21867
mp 443 21868 1535
mp 376 21869 1535
mp 21693 21856 21870
intro 21871
mp 376 21872 16742
intro 21873
mp 469 21692 21874
intro 21875
mp 472 21691 21876
intro 21877
intro 21878
mp 21687 1535 1535
intro 21880
intro 21881
mp 21689 1535 21882
intro 21883
dne 21884
mp 21687 21879 21885
intro 21886
mp 21689 1535 14703
intro 21888
dne 21889
mp 238 21887 21890
intro 21891
= 14716 979
= 127 448
imp 21894 89
imp 191 21895
imp 21896 89
imp 21893 21897
imp 271 21898
= 14766 401
= 5 444
imp 21901 89
imp 191 21902
imp 21903 89
imp 21900 21904
imp 375 21905
all 21906
spec 410 244 1535
spec 21907 112 21908
spec 21899 17 21909
mp 438 21910 1535
mp 441 21911 1535
mp 21690 21892 21912
intro 21913
intro 21914
intro 21915
intro 21916
intro 21917
gen 21918
gen 21919
gen 21920
gen 21921
gen 21922
gen 21923
gen 21924
gen 21925
mp 488 21686 21926
intro 21927
= 418 316
imp 21929 89
all 21930
imp 21931 89
= 423 417
imp 21933 89
all 21934
imp 21935 89
= 878 5
imp 21937 89
all 21938
imp 21939 89
imp 21940 17667
imp 18674 21941
= 18584 17
imp 21943 89
all 21944
imp 21945 89
imp 108 18588
imp 21946 21947
all 21948
spec 125 316 1535
spec 21949 214 21950
spec 21942 7836 21951
+ 245 1
= 21953 416
imp 21954 89
all 21955
imp 21956 89
* 609 5
= 17659 21958
imp 21959 89
all 21960
imp 21961 89
imp 121 21962
imp 18707 21963
* 7411 17
+ 21965 1
= 21966 18717
imp 21967 89
all 21968
imp 21969 89
imp 108 21970
imp 18712 21971
all 21972
= 18724 112
imp 21974 89
all 21975
imp 21976 89
= 18730 148
imp 21978 89
all 21979
imp 21980 89
imp 108 21981
imp 21977 21982
all 21983
all 21984
spec 157 285 1535
spec 21985 213 21986
spec 21973 5 21987
spec 21964 112 21988
= 18703 1147
imp 21990 89
all 21991
imp 21992 89
imp 121 21993
imp 15235 21994
+ 455 1
= 21996 462
imp 21997 89
all 21998
imp 21999 89
imp 108 22000
imp 15491 22001
all 22002
= 18764 148
imp 22004 89
all 22005
imp 22006 89
imp 108 22007
imp 18520 22008
all 22009
all 22010
spec 157 212 1535
spec 22011 212 22012
spec 22003 5 22013
spec 21995 112 22014
mp 14877 22015 15088
mp 415 22016 1535
mp 21957 21989 22017
mp 415 22018 1535
mp 21936 21952 22019
= 215 316
imp 22021 89
all 22022
imp 22023 89
imp 17440 21940
imp 19322 22025
= 447 17
imp 22027 89
all 22028
imp 22029 89
imp 108 18682
imp 22030 22031
all 22032
spec 125 214 1535
spec 22033 216 22034
spec 22026 7836 22035
mp 422 22036 1535
+ 213 1
= 22038 285
imp 22039 89
all 22040
imp 22041 89
+ 416 1
= 22043 245
imp 22044 89
all 22045
imp 22046 89
* 245 5
= 418 22048
imp 22049 89
all 22050
imp 22051 89
imp 18716 22052
imp 22047 22053
+ 609 1
= 22055 883
imp 22056 89
all 22057
imp 22058 89
* 609 17
+ 22060 1
* 883 5
= 22061 22062
imp 22063 89
all 22064
imp 22065 89
imp 108 22066
imp 22059 22067
all 22068
+ 445 1
= 22070 112
imp 22071 89
all 22072
imp 22073 89
* 445 17
+ 22075 1
= 22076 148
imp 22077 89
all 22078
imp 22079 89
imp 108 22080
imp 22074 22081
all 22082
all 22083
spec 157 146 1535
spec 22084 270 22085
spec 22069 17 22086
spec 22054 1 22087
= 22043 252
imp 22089 89
all 22090
imp 22091 89
imp 18716 22092
imp 14877 22093
+ 1140 1
= 22095 1147
imp 22096 89
all 22097
imp 22098 89
imp 108 22099
imp 15235 22100
all 22101
= 14766 112
imp 22103 89
all 22104
imp 22105 89
= 21996 148
imp 22107 89
all 22108
imp 22109 89
imp 108 22110
imp 22106 22111
all 22112
all 22113
spec 157 127 1535
spec 22114 127 22115
spec 22102 17 22116
spec 22094 1 22117
mp 14873 22118 14973
mp 121 22119 1535
mp 22042 22088 22120
mp 121 22121 1535
mp 22024 22037 22122
mp 21932 22020 22123
intro 22124
intro 22125
intro 22126
gen 22127
gen 22128
gen 22129
gen 22130
gen 22131
gen 22132
mp 436 21928 22133
intro 22134
= 113 10015
= 112 10015
imp 191 22137
imp 22136 22138
= 127 401
imp 191 22140
imp 680 22141
all 22142
= 14671 18
= 212 18
imp 191 22145
imp 22144 22146
all 22147
all 22148
spec 399 17 1535
spec 22149 0 22150
spec 22143 5 22151
spec 22139 1 22152
mp 402 22153 1535
mp 191 22154 1535
subst 21291 17 401 22155 21297
= 1 10015
spec 3 5 1535
refl 401
law 22159
subst 22157 401 5 22158 22160
subst 20248 401 17 22156 22161
mp 403 14648 22162
intro 22163
intro 22164
= 0 25
= 358 0
imp 22167 89
all 22168
imp 22169 89
spec 181 0 1535
= 8 0
imp 22172 89
all 22173
imp 22174 89
imp 108 366
imp 362 22176
all 22177
spec 125 51 1535
spec 22178 1 22179
spec 22177 0 22180
spec 18543 1 18544
mp 97 22182 18909
subst 191 0 1 1535 18549
mp 191 1535 22184
intro 22185
mp 18541 22183 22186
mp 366 22181 22187
= 21755 0
imp 22189 89
all 22190
imp 22191 89
spec 21773 0 21775
mp 21763 22193 21785
= 159 0
imp 22195 89
all 22196
imp 22197 89
= 21755 135
imp 22199 89
all 22200
imp 22201 89
= 15061 133
imp 22203 89
all 22204
imp 22205 89
imp 18851 21771
imp 22206 22207
spec 21816 25 21817
spec 22208 0 22209
= 2 127
imp 22211 89
all 22212
imp 22213 89
= 15061 14750
imp 22215 89
all 22216
imp 22217 89
imp 108 22218
imp 22214 22219
= 15061 442
imp 22221 89
all 22222
imp 22223 89
imp 108 22224
imp 16177 22225
all 22226
spec 15081 17 15082
spec 22227 1 22228
spec 22220 1 22229
spec 97 17 1535
mp 15073 22230 22231
mp 92 22232 21837
mp 22202 22210 22233
= 25 0
spec 18913 0 18914
subst 191 0 25 1535 18549
mp 22235 22236 22237
mp 22198 22234 22238
mp 22192 22194 22239
mp 22175 22188 22240
mp 22170 22171 22241
intro 22242
= 0 113
imp 238 22244
imp 22136 22245
= 0 128
imp 376 22247
imp 680 22248
all 22249
= 17 14671
imp 376 22251
imp 22144 22252
all 22253
all 22254
spec 392 17 1535
spec 22255 0 22256
spec 22250 5 22257
spec 22246 1 22258
mp 402 22259 1535
mp 376 22260 1535
mp 22166 22243 22261
intro 22262
mp 376 22263 16742
intro 22264
dne 22265
mp 191 22165 22266
intro 22267
intro 22268
gen 22269
gen 22270
gen 22271
mp 411 22135 22272
intro 22273
= 127 1
+ 112 17
= 128 22276
subst 22277 1 0 1535 1535
= 1 18796
add0 112
law 22280
refl 18786
law 22282
subst 22279 18786 112 22281 22283
subst 22275 18786 18 22278 22284
intro 22285
intro 22286
gen 22287
gen 22288
gen 22289
gen 22290
mp 400 22274 22291
intro 22292
= 14750 113
subst 22294 5 0 1535 1535
subst 21292 113 18819 22295 21294
subst 18824 18819 113 22296 18833
intro 22297
intro 22298
gen 22299
gen 22300
gen 22301
gen 22302
mp 393 22293 22303
intro 22304
imp 1635 240
spec 380 5 1535
spec 22306 1 22307
mp 375 22308 1535
mp 377 22309 1535
mp 191 1535 22310
intro 22311
dne 22312
intro 22313
intro 22314
gen 22315
gen 22316
mp 385 22305 22317
intro 22318
= 0 59
imp 366 18541
spec 189 0 1535
spec 22321 59 22322
= 358 112
imp 22324 89
all 22325
imp 22326 89
= 358 148
imp 22328 89
all 22329
imp 22330 89
imp 366 22331
imp 22327 22332
spec 373 5 1535
spec 22333 1 22334
mp 362 22335 18553
mp 366 22336 22187
mp 370 22323 22337
mp 22320 22338 12992
intro 22339
dne 22340
mp 191 1535 22341
intro 22342
mp 376 1535 1535
intro 22344
dne 22345
mp 191 1535 22346
intro 22347
mp 377 22343 22348
intro 22349
dne 22350
intro 22351
intro 22352
gen 22353
gen 22354
mp 381 22319 22355
intro 22356
+ 20076 1
= 22358 69
imp 22359 89
all 22360
imp 22361 89
= 358 20076
imp 22363 89
all 22364
imp 22365 89
= 22358 5
imp 22367 89
all 22368
imp 22369 89
imp 22370 366
imp 22366 22371
spec 22178 20076 22179
spec 22372 59 22373
= 51 20076
= 51 1
imp 22376 366
spec 110 51 1535
spec 22377 20076 22378
= 1 20076
refl 20076
law 22381
subst 22380 20076 51 20089 22382
mp 22375 22379 22383
mp 22366 22374 22384
= 22358 148
imp 22386 89
all 22387
imp 22388 89
imp 366 22389
imp 22327 22390
= 358 127
imp 22392 89
all 22393
imp 22394 89
+ 508 1
= 22396 489
imp 22397 89
all 22398
imp 22399 89
imp 108 22400
imp 22395 22401
all 22402
= 22396 148
imp 22404 89
all 22405
imp 22406 89
imp 108 22407
imp 22327 22408
all 22409
all 22410
spec 157 51 1535
spec 22411 5 22412
spec 22403 51 22413
spec 22391 1 22414
mp 362 22415 1535
mp 366 22416 1535
mp 22362 22385 22417
intro 22418
intro 22419
gen 22420
gen 22421
mp 374 22357 22422
intro 22423
mp 239 1535 1535
mp 191 1535 22425
intro 22426
dne 22427
intro 22428
= 7398 0
mul0 127
law 22431
subst 22430 0 1 20432 22432
mp 271 1535 22433
intro 22434
mp 192 22429 22435
intro 22436
mp 329 1535 22437
* 212 316
+ 22439 1
= 22440 333
imp 22441 89
all 22442
imp 22443 89
= 332 22439
imp 22445 89
all 22446
imp 22447 89
* 51 245
* 22449 245
+ 22450 1
* 244 246
= 22451 22452
imp 22453 89
all 22454
imp 22455 89
+ 22452 1
= 22457 5
imp 22458 89
all 22459
imp 22460 89
= 22451 5
imp 22462 89
all 22463
imp 22464 89
imp 22461 22465
imp 22456 22466
* 1633 112
* 51 883
* 22469 883
+ 22470 1
= 22471 17
imp 22472 89
all 22473
imp 22474 89
= 22471 5
imp 22476 89
all 22477
imp 22478 89
imp 108 22479
imp 22475 22480
all 22481
* 127 7836
* 51 270
* 22484 270
spec 125 22485 1535
spec 22482 22483 22486
spec 22467 22468 22487
= 22485 22483
= 331 1
imp 22490 22465
spec 110 22485 1535
spec 22491 22483 22492
= 1 22439
= 22439 1
= 22439 7398
refl 22483
law 22497
subst 22496 7836 8582 8686 22498
subst 22495 9919 9875 9960 22499
subst 22494 22483 9875 22500 22498
= 19683 1
subst 22502 9926 9875 9946 9948
* 8260 270
* 8262 285
= 22505 8263
refl 22504
law 22507
subst 22506 270 8260 8271 22508
* 1 285
= 331 22510
= 330 1
* 51 8260
spec 56 8260 1535
= 330 55
refl 22484
law 22516
subst 22515 270 8260 8271 22517
subst 22512 22513 8260 22514 22518
refl 22485
law 22520
subst 22511 22484 8260 22519 22521
subst 22490 22504 9947 22509 22522
subst 22490 9947 9875 22503 22523
subst 22490 9875 22483 22501 22524
mp 22489 22493 22525
mp 22448 22488 22526
* 212 256
+ 22528 1
= 22529 333
imp 22530 89
all 22531
imp 22532 89
= 22440 22528
imp 22534 89
all 22535
imp 22536 89
* 244 1675
= 22457 22538
imp 22539 89
all 22540
imp 22541 89
+ 22538 1
= 22543 5
imp 22544 89
all 22545
imp 22546 89
imp 22547 22461
imp 22542 22548
* 448 884
+ 22550 1
= 22551 17
imp 22552 89
all 22553
imp 22554 89
= 22551 5
imp 22556 89
all 22557
imp 22558 89
imp 108 22559
imp 22555 22560
all 22561
* 127 242
spec 125 22483 1535
spec 22562 22563 22564
spec 22549 22468 22565
= 22457 252
imp 22567 89
all 22568
imp 22569 89
imp 9095 22570
imp 14877 22571
spec 22102 7836 22116
spec 22572 242 22573
mp 14873 22574 14973
mp 321 22575 20424
mp 22537 22566 22576
= 22563 22468
= 22528 1
imp 22579 22547
spec 110 22563 1535
spec 22580 22468 22581
= 1 333
= 333 1
* 7929 112
* 7952 127
= 22586 1
* 112 1633
* 127 289
= 22589 270
refl 22588
law 22591
subst 22590 1633 7929 8256 22592
spec 8407 112 8408
subst 22587 22588 7930 22593 22594
= 333 8260
refl 22468
law 22597
subst 22596 1633 7929 8256 22598
subst 22584 22585 7930 22595 22599
subst 22583 22468 7930 22600 22598
* 127 8581
* 212 8584
= 22603 1
* 289 1
* 212 270
= 22605 22606
spec 7383 112 7384
spec 22607 112 22608
subst 22583 22468 22602 22609 22598
subst 22604 22468 22585 22599 22610
subst 22604 22585 22588 22594 22611
subst 22604 22588 7930 22593 22612
= 22528 7398
refl 22563
law 22615
subst 22614 242 8581 8696 22616
subst 22579 22602 7930 22613 22617
subst 22579 7930 22468 22601 22618
mp 22578 22582 22619
mp 22533 22577 22620
mp 22444 22527 22621
intro 22622
mp 192 22623 22435
intro 22624
mp 338 1535 22625
* 212 242
+ 22627 1
= 22628 340
imp 22629 89
all 22630
imp 22631 89
= 215 22627
imp 22633 89
all 22634
imp 22635 89
* 244 256
= 418 22637
imp 22638 89
all 22639
imp 22640 89
+ 22637 1
= 22642 5
imp 22643 89
all 22644
imp 22645 89
imp 22646 17440
imp 22641 22647
* 51 489
* 22649 489
= 878 17
imp 22651 89
all 22652
imp 22653 89
imp 108 21940
imp 22654 22655
all 22656
* 127 509
spec 125 216 1535
spec 22657 22658 22659
spec 22648 22650 22660
= 216 22658
imp 8839 17440
spec 110 216 1535
spec 22663 22658 22664
= 1 22627
= 22627 1
* 212 8581
= 22668 1
= 1 214
spec 9528 17 9529
subst 22670 216 9794 22671 8853
subst 22669 216 8840 8854 22672
subst 22669 8840 8843 8849 22673
subst 22669 8843 7937 8848 22674
= 22627 7398
= 242 8041
spec 56 17 1535
refl 509
law 22679
subst 22677 508 17 22678 22680
refl 22658
law 22682
subst 22676 509 812 22681 22683
subst 22667 9794 7937 22675 22684
subst 22666 22658 7937 22685 22683
subst 8839 7937 22658 22686 8855
mp 22662 22665 22687
mp 22636 22661 22688
* 212 310
+ 22690 1
= 22691 340
imp 22692 89
all 22693
imp 22694 89
= 22628 22690
imp 22696 89
all 22697
imp 22698 89
* 7840 112
* 244 22700
= 22642 22701
imp 22702 89
all 22703
imp 22704 89
+ 22701 1
= 22706 5
imp 22707 89
all 22708
imp 22709 89
imp 22710 22646
imp 22705 22711
* 448 1675
+ 22713 1
= 22714 17
imp 22715 89
all 22716
imp 22717 89
= 22714 5
imp 22719 89
all 22720
imp 22721 89
imp 108 22722
imp 22718 22723
all 22724
* 127 8799
spec 125 22658 1535
spec 22725 22726 22727
spec 22712 22650 22728
= 503 5
imp 22730 89
all 22731
imp 22732 89
= 22642 252
imp 22734 89
all 22735
imp 22736 89
imp 22733 22737
imp 14877 22738
spec 22102 509 22116
spec 22739 8799 22740
mp 14873 22741 14973
mp 314 22742 22425
mp 22699 22729 22743
= 22726 22650
= 22690 1
imp 22746 22710
spec 110 22726 1535
spec 22747 22650 22748
* 5 8584
* 5 22750
= 1 340
= 340 1
* 8047 8047
* 8141 8141
= 22755 1
* 127 8047
* 5 22757
* 212 8141
* 17 22759
= 22760 70
= 22759 1
* 8047 127
spec 8144 127 8145
* 489 127
* 276 212
= 22766 2419
refl 22765
law 22768
subst 22767 489 8047 8150 22769
= 1 22766
spec 8157 127 8158
subst 22771 22765 22757 22772 22769
subst 22762 22765 22763 22770 22773
subst 22762 22763 22750 22764 22774
refl 22758
law 22776
subst 22761 22757 22750 22775 22777
spec 8144 8047 8145
subst 22756 22758 22751 22778 22779
* 8047 489
* 8141 276
= 22782 8142
refl 22781
law 22784
subst 22783 489 8047 8150 22785
* 1 276
= 340 22787
= 339 1
* 51 8047
spec 56 8047 1535
= 339 55
refl 22649
law 22793
subst 22792 489 8047 8150 22794
subst 22789 22790 8047 22791 22795
refl 22650
law 22797
subst 22788 22649 8047 22796 22798
subst 22753 22781 22754 22786 22799
subst 22753 22754 22751 22780 22800
subst 22752 22650 22751 22801 22798
* 127 8743
* 212 8745
= 22804 1
* 489 8047
* 276 8141
= 22807 8774
refl 22806
law 22809
subst 22808 489 8047 8150 22810
= 1 22807
spec 8157 8047 8158
subst 22812 22806 22803 22813 22810
subst 22805 22806 22754 22811 22814
subst 22805 22754 22758 22779 22815
subst 22805 22758 22751 22778 22816
= 22690 7398
= 310 1
* 8141 17
= 22820 1
subst 22821 8791 8743 8796 8798
subst 22819 8797 8743 22822 8803
refl 22726
law 22824
subst 22818 8799 8743 22823 22825
subst 22746 22803 22751 22817 22826
subst 22746 22751 22650 22802 22827
mp 22745 22749 22828
mp 22695 22744 22829
mp 22632 22689 22830
intro 22831
mp 345 22626 22832
intro 22833
mp 348 22438 22834
intro 22835
intro 22836
mp 322 1535 1535
intro 22838
intro 22839
mp 324 1535 22840
intro 22841
dne 22842
mp 322 22837 22843
intro 22844
mp 315 1535 1535
intro 22846
intro 22847
mp 324 1535 22848
intro 22849
dne 22850
mp 315 22845 22851
intro 22852
mp 325 1535 1535
intro 22854
intro 22855
mp 327 1535 22856
intro 22857
dne 22858
mp 325 22853 22859
intro 22860
mp 240 1535 1535
intro 22862
intro 22863
mp 327 1535 22864
intro 22865
dne 22866
mp 240 22861 22867
intro 22868
mp 328 22869 1535
intro 22870
gen 22871
gen 22872
gen 22873
gen 22874
gen 22875
mp 357 22424 22876
intro 22877
subst 20234 1 0 22425 20253
subst 22430 0 1 22879 22432
intro 22880
subst 21291 17 0 1535 21297
subst 22430 0 17 22882 22432
mp 268 1535 22883
intro 22884
mp 239 22881 22885
intro 22886
mp 272 1535 22887
* 22790 8047
+ 22889 1
* 448 221
* 22891 221
= 22890 22892
imp 22893 89
all 22894
imp 22895 89
imp 888 22896
= 1765 456
imp 22898 89
all 22899
imp 22900 89
* 51 8262
* 22902 8262
+ 22903 1
* 444 225
* 22905 225
= 22904 22906
imp 22907 89
all 22908
imp 22909 89
imp 22901 22910
all 22911
* 9661 221
+ 22913 1
* 568 225
* 22915 225
= 22914 22916
imp 22917 89
all 22918
imp 22919 89
imp 647 22920
all 22921
all 22922
= 243 216
imp 22924 89
all 22925
imp 22926 89
= 22914 227
imp 22928 89
all 22929
imp 22930 89
imp 22927 22931
all 22932
all 22933
all 22934
spec 236 51 1535
spec 22935 212 22936
spec 22923 17 22937
spec 22912 5 22938
spec 22897 127 22939
mp 250 22940 22425
intro 22941
mp 239 22942 22885
intro 22943
mp 283 1535 22944
= 17560 1675
imp 22946 89
all 22947
imp 22948 89
* 448 225
* 22950 225
+ 22951 1
= 22952 22903
imp 22953 89
all 22954
imp 22955 89
imp 22949 22956
+ 19402 1
= 22958 509
imp 22959 89
all 22960
imp 22961 89
* 444 221
* 22963 221
+ 22964 1
* 51 225
* 22966 225
= 22965 22967
imp 22968 89
all 22969
imp 22970 89
imp 22962 22971
all 22972
+ 17576 1
= 22974 509
imp 22975 89
all 22976
imp 22977 89
* 568 221
* 22979 221
+ 22980 1
= 22981 22967
imp 22982 89
all 22983
imp 22984 89
imp 22978 22985
all 22986
all 22987
+ 7006 1
= 22989 216
imp 22990 89
all 22991
imp 22992 89
* 1187 221
* 22994 221
+ 22995 1
= 22996 227
imp 22997 89
all 22998
imp 22999 89
imp 22993 23000
all 23001
all 23002
all 23003
spec 236 212 1535
spec 23004 51 23005
spec 22988 1 23006
spec 22973 112 23007
spec 22957 127 23008
mp 260 23009 20424
intro 23010
mp 192 23011 22435
intro 23012
mp 296 22945 23013
intro 23014
mp 299 22888 23015
intro 23016
intro 23017
mp 261 1535 1535
intro 23019
intro 23020
mp 263 1535 23021
intro 23022
dne 23023
mp 261 23018 23024
intro 23025
mp 251 1535 1535
intro 23027
intro 23028
mp 263 1535 23029
intro 23030
dne 23031
mp 251 23026 23032
intro 23033
mp 264 1535 1535
intro 23035
intro 23036
mp 266 1535 23037
intro 23038
dne 23039
mp 264 23034 23040
intro 23041
mp 266 1535 22864
intro 23043
dne 23044
mp 240 23042 23045
intro 23046
mp 267 23047 1535
intro 23048
gen 23049
gen 23050
gen 23051
gen 23052
gen 23053
gen 23054
mp 309 22878 23055
intro 23056
* 803 214
+ 23058 1
= 23059 227
imp 23060 89
all 23061
imp 23062 89
= 224 23058
imp 23064 89
all 23065
imp 23066 89
* 17964 7936
+ 23068 1
* 812 417
= 23069 23070
imp 23071 89
all 23072
imp 23073 89
+ 23070 1
= 23075 5
imp 23076 89
all 23077
imp 23078 89
= 23069 5
imp 23080 89
all 23081
imp 23082 89
imp 23079 23083
imp 23074 23084
* 112 64
* 23086 64
* 448 7956
* 23088 7956
+ 23089 1
= 23090 17
imp 23091 89
all 23092
imp 23093 89
= 23090 5
imp 23095 89
all 23096
imp 23097 89
imp 108 23098
imp 23094 23099
all 23100
* 19907 216
* 17082 8205
spec 125 23103 1535
spec 23101 23102 23104
spec 23085 23087 23105
= 23103 23102
= 223 1
imp 23108 23083
spec 110 23103 1535
spec 23109 23102 23110
* 1 7937
* 1 23112
= 1 23058
= 23058 1
* 19907 7937
* 803 1
* 5 59
= 23117 23118
spec 85 1 8198
spec 23119 7937 23120
= 23058 23117
refl 23102
law 23123
subst 23122 216 7937 8855 23124
subst 23115 23116 23113 23121 23125
subst 23114 23102 23113 23126 23124
* 9278 8205
* 9281 221
= 23129 1
* 7936 8205
* 1 23131
* 7956 221
* 5 23133
= 23134 59
= 23133 1
* 17 9278
* 112 9281
= 23138 1
* 8205 7936
spec 8230 7936 8231
* 70 7936
* 148 7956
= 23143 8104
refl 23142
law 23145
subst 23144 70 8205 8237 23146
= 1 23143
spec 8097 7936 8242
subst 23148 23142 23137 23149 23146
subst 23139 23142 23140 23147 23150
subst 23139 23140 23112 23141 23151
* 17 17082
* 112 222
= 23154 7861
refl 23153
law 23156
subst 23155 17082 9278 17103 23157
spec 8169 8205 8170
subst 23136 23153 23137 23158 23159
subst 23136 23137 23112 23152 23160
refl 23132
law 23162
subst 23135 23131 23112 23161 23163
spec 9472 8205 9473
subst 23130 23132 23113 23164 23165
* 1 221
= 223 23167
refl 23103
law 23169
subst 23168 17082 9278 17103 23170
subst 23108 23128 23113 23166 23171
subst 23108 23113 23102 23127 23172
mp 23107 23111 23173
mp 23067 23106 23174
* 803 216
+ 23176 1
= 23177 227
imp 23178 89
all 23179
imp 23180 89
= 23059 23176
imp 23182 89
all 23183
imp 23184 89
* 812 214
= 23075 23186
imp 23187 89
all 23188
imp 23189 89
+ 23186 1
= 23191 5
imp 23192 89
all 23193
imp 23194 89
imp 23195 23079
imp 23190 23196
* 8581 877
+ 23198 1
= 23199 17
imp 23200 89
all 23201
imp 23202 89
= 23199 5
imp 23204 89
all 23205
imp 23206 89
imp 108 23207
imp 23203 23208
all 23209
* 19907 535
spec 125 23102 1535
spec 23210 23211 23212
spec 23197 23087 23213
= 20160 803
imp 23215 89
all 23216
imp 23217 89
= 813 812
imp 23219 89
all 23220
imp 23221 89
* 812 5
= 23075 23223
imp 23224 89
all 23225
imp 23226 89
imp 17440 23227
imp 23222 23228
= 19919 8581
imp 23230 89
all 23231
imp 23232 89
* 8581 17
+ 23234 1
* 8581 5
= 23235 23236
imp 23237 89
all 23238
imp 23239 89
imp 108 23240
imp 23233 23241
all 23242
= 18274 112
imp 23244 89
all 23245
imp 23246 89
* 8584 17
+ 23248 1
= 23249 148
imp 23250 89
all 23251
imp 23252 89
imp 108 23253
imp 23247 23254
all 23255
all 23256
spec 157 19907 1535
spec 23257 19907 23258
spec 23243 216 23259
spec 23229 535 23260
spec 92 19907 1535
mp 23218 23261 23262
mp 220 23263 1535
mp 23185 23214 23264
= 23211 23087
= 23176 1
imp 23267 23195
spec 110 23211 1535
spec 23268 23087 23269
* 1 9776
* 1 23271
= 1 227
= 227 1
* 23167 64
= 8072 1
* 221 64
* 1 23277
= 8083 59
= 8082 1
* 5 23167
= 8088 1
* 64 221
spec 8197 221 8199
* 59 221
= 8102 9278
refl 23285
law 23287
subst 23286 59 64 8208 23288
= 1 8102
spec 84 221 8213
subst 23290 23285 23281 23291 23288
subst 23282 23285 23283 23289 23292
subst 23282 23283 23271 23284 23293
* 5 23086
= 8126 70
= 226 1
= 8131 59
refl 13137
law 23299
subst 23298 148 221 8386 23300
* 8041 5
spec 8439 5 8440
* 7861 5
= 8147 8205
refl 23304
law 23306
subst 23305 7861 8041 8445 23307
= 1 8147
spec 8118 5 8450
subst 23309 23304 23086 23310 23307
subst 23297 23304 23302 23308 23311
subst 23297 23302 13137 23303 23312
subst 23297 13137 23167 23301 23313
refl 23295
law 23315
subst 23296 23086 23167 23314 23316
spec 8380 64 8381
subst 23280 23295 23281 23317 23318
subst 23280 23281 23271 23294 23319
refl 23278
law 23321
subst 23279 23277 23271 23320 23322
* 8039 1
* 5 8378
= 23324 23325
spec 85 221 8198
spec 23326 64 23327
subst 23276 23278 23272 23323 23328
= 227 13004
refl 23087
law 23331
subst 23330 23086 23167 23314 23332
subst 23274 23275 23272 23329 23333
subst 23273 23087 23272 23334 23332
* 19907 9776
spec 23119 9776 23120
= 23176 23117
= 216 1
= 8840 1
subst 23340 9798 9776 9802 9804
subst 23339 9803 9776 23341 9808
refl 23211
law 23343
subst 23338 535 9776 23342 23344
subst 23267 23336 23272 23337 23345
subst 23267 23272 23087 23335 23346
mp 23266 23270 23347
mp 23181 23265 23348
mp 23063 23175 23349
intro 23350
gen 23351
gen 23352
gen 23353
gen 23354
gen 23355
mp 237 23057 23356
intro 23357
= 19979 17
imp 23359 89
all 23360
imp 23361 89
spec 198 1 1535
mp 192 23363 1535
spec 930 1 1535
+ 927 5
= 23366 1
= 1 133
refl 135
law 23369
subst 23368 135 17 1535 23370
subst 21291 17 135 23371 21297
= 23366 128
subst 20850 5 193 1535 20852
+ 51 3901
+ 112 193
+ 127 6
= 1 23377
= 23377 1
+ 112 358
+ 127 17069
= 23381 1
+ 51 113
+ 51 14750
= 23384 358
refl 23383
law 23386
subst 23385 113 3901 21482 23387
+ 127 358
+ 51 128
= 23389 23390
+ 212 8
+ 5 14671
= 23392 23393
all 23394
spec 34 112 1535
spec 23395 51 23396
spec 23391 1 23397
subst 23382 23383 23375 23388 23398
= 23377 128
refl 23376
law 23401
subst 23400 193 358 20132 23402
subst 23379 23380 23375 23399 23403
subst 23378 23376 23375 23404 23402
+ 51 112
+ 23406 1
+ 51 127
+ 23408 5
= 23409 1
+ 23408 1
= 23411 23390
spec 20039 112 20040
spec 23412 1 23413
subst 23410 23383 23375 23388 23414
= 23366 13
= 927 1
+ 112 51
spec 17852 51 17853
+ 127 51
= 1 23420
= 23420 1
s 18786
s 18796
= 23424 193
refl 23423
law 23426
subst 23425 18786 112 22281 23427
addS 112 0
law 23429
subst 23422 23423 18091 23428 23430
refl 23418
law 23432
subst 23421 23418 18091 23431 23433
subst 23417 23418 23406 23419 23434
refl 19979
law 23436
subst 23416 18091 23406 23435 23437
subst 23367 23407 23375 23415 23438
subst 23367 23375 23376 23405 23439
subst 23373 193 5 23374 23440
subst 23367 135 17 23372 23441
mp 23359 23365 23442
intro 23443
mp 932 1535 23444
intro 23445
gen 23446
mp 196 23364 23447
intro 23448
dne 23449
mp 23362 1535 23450
intro 23451
= 112 113
subst 23453 0 1 20432 18833
subst 18824 25 5 1535 23454
mp 37 1535 23455
intro 23456
dne 23457
mp 23362 1535 23458
intro 23459
mp 192 23452 23460
intro 23461
dne 23462
mp 23362 1535 23463
intro 23464
gen 23465
mp 107 1535 23466
intro 23467
dne 23468
intro 23469
intro 23470
gen 23471
gen 23472
mp 211 23358 23473
intro 23474
= 8 168
imp 23476 89
all 23477
imp 23478 89
imp 799 23479
all 23480
imp 206 23481
all 23482
imp 97 89
imp 23484 22175
all 23485
ind 206
mp 97 1535 18909
intro 23488
dne 23489
intro 23490
gen 23491
mp 23486 23487 23492
= 25 18091
imp 23494 89
all 23495
imp 23496 89
= 8 927
imp 23498 89
all 23499
imp 23500 89
spec 175 1 1535
spec 174 17 23502
imp 18716 89
= 8 127
imp 23505 89
all 23506
imp 23507 89
imp 23504 23508
spec 23509 1 1535
= 928 5
imp 23511 89
all 23512
imp 23513 89
= 928 6
imp 23515 89
all 23516
imp 23517 89
imp 18716 23518
spec 175 17 1535
spec 23519 1 23520
mp 121 23521 1535
subst 23514 193 5 23374 23522
mp 23362 1535 23523
intro 23524
mp 20238 23510 23525
mp 20242 23503 23526
subst 23501 193 5 23374 23527
mp 23497 1535 23528
intro 23529
gen 23530
mp 196 23364 23531
intro 23532
dne 23533
mp 23479 1535 23534
intro 23535
= 8 18091
imp 23537 89
all 23538
imp 23539 89
spec 97 6 1535
subst 23540 0 1 20432 23541
mp 23479 1535 23542
intro 23543
mp 192 23536 23544
intro 23545
dne 23546
intro 23547
gen 23548
intro 23549
gen 23550
mp 23483 23493 23551
mp 207 23475 23552
intro 23553
= 193 0
imp 23555 89
= 6 193
imp 23557 89
all 23558
imp 23559 89
imp 23556 23560
imp 198 23561
all 23562
= 0 193
imp 23564 89
all 23565
imp 23566 89
imp 541 23567
ind 198
mp 533 1535 18549
intro 23570
dne 23571
intro 23572
mp 23568 23569 23573
= 193 193
spec 23558 1 1535
refl 193
law 23577
mp 23575 23576 23578
intro 23579
intro 23580
intro 23581
gen 23582
mp 23563 23574 23583
mp 199 23554 23584
intro 23585
= 169 17
imp 23587 89
all 23588
imp 23589 89
spec 181 5 1535
= 19979 5
imp 23592 89
all 23593
imp 23594 89
imp 108 23595
imp 23362 23596
= 928 17
imp 23598 89
all 23599
imp 23600 89
imp 108 23514
imp 23601 23602
all 23603
spec 125 6 1535
spec 23604 1 23605
spec 23597 5 23606
mp 186 23607 1535
spec 109 5 21778
subst 20850 5 1 1535 20852
mp 20234 23609 23610
mp 204 23608 23611
mp 23590 23591 23612
intro 23613
intro 23614
gen 23615
gen 23616
mp 190 23586 23617
intro 23618
nz 1
law 23620
+ 5 193
= 23622 20118
+ 1 6
= 23624 20116
= 6 0
imp 23625 23626
+ 1 168
= 23628 13
= 168 5
imp 23629 23630
all 23631
spec 46 193 1535
spec 23632 0 23633
spec 23627 5 23634
+ 17 6
= 23636 1
+ 168 5
= 23638 1
= 1 18819
add0 5
law 23641
refl 20118
law 23643
subst 23640 20118 5 23642 23644
subst 23639 5 20118 23645 1535
+ 51 13
= 1 23638
+ 51 17
+ 23649 5
= 23650 1
+ 51 18
= 23652 358
= 25 42
spec 15 5 1535
spec 23654 1 23655
refl 20037
law 23657
subst 23653 8 13 23656 23658
+ 23649 1
+ 51 25
= 23660 23661
spec 20039 5 20040
spec 23662 1 23663
subst 23651 20037 23647 23659 23664
= 23638 13
= 168 1
spec 23654 51 23655
+ 17 51
= 1 23669
= 23669 1
s 18819
= 23672 193
refl 20119
law 23674
subst 23673 20118 5 23642 23675
addS 5 0
law 23677
subst 23671 20119 6 23676 23678
refl 20113
law 23680
subst 23670 20113 6 23679 23681
subst 23667 20113 17069 23668 23682
refl 7
law 23684
subst 23666 6 17069 23683 23685
subst 23639 20036 23647 23665 23686
subst 23648 7 23647 23687 23685
+ 5 358
+ 17 17069
= 23690 1
+ 17 358
= 23692 23661
+ 112 8
+ 5 113
= 23694 23695
all 23696
spec 34 5 1535
spec 23697 51 23698
spec 23693 1 23699
subst 23691 20037 23647 23659 23700
= 23636 25
refl 23622
law 23703
subst 23702 193 358 20132 23704
subst 23637 23689 23647 23701 23705
subst 23637 23647 7 23688 23706
subst 23637 7 20118 23646 23707
mp 23623 23635 23708
mp 23555 23621 23709
mp 89 1535 23710
intro 23711
gen 23712
mp 179 1535 23713
intro 23714
dne 23715
intro 23716
gen 23717
mp 182 23619 23718
intro 23719
= 19979 168
imp 23721 89
all 23722
imp 23723 89
spec 23722 1 1535
= 18092 193
= 1 135
refl 25
law 23728
subst 23727 25 5 1535 23729
subst 20850 5 25 23730 20852
= 18092 1
+ 51 42
s 25
= 1 18093
= 18093 1
+ 42 51
+ 17169 51
= 23738 1
+ 1 23649
= 23689 20037
spec 34 1 1535
spec 33 51 23742
spec 23741 17 23743
+ 1 23669
+ 5 23418
= 23746 8
spec 17273 51 17274
refl 23745
law 23749
subst 23747 23669 23649 23748 23750
+ 17169 1
= 23752 23695
spec 23 1 1535
spec 22 17 23754
spec 23753 51 23755
subst 23739 23745 23740 23751 23756
subst 23739 23740 23733 23744 23757
s 42
= 1 23738
+ 42 0
s 23761
+ 17169 0
s 23763
= 23764 193
add0 42
law 23766
refl 23762
law 23768
subst 23765 23761 42 23767 23769
addS 42 0
law 23771
subst 23739 23762 23759 23770 23772
refl 23737
law 23774
subst 23760 23737 23759 23773 23775
= 18093 193
refl 23734
law 23778
subst 23777 25 42 17275 23779
subst 23736 23759 23737 23776 23780
subst 23736 23737 23733 23758 23781
subst 23735 23734 23733 23782 23779
+ 23406 5
= 23784 1
+ 51 135
= 23786 358
refl 23661
law 23788
subst 23787 25 42 17275 23789
= 23407 23383
spec 20039 17 20040
spec 23791 1 23792
subst 23785 23661 23733 23790 23793
= 18092 13
= 18091 1
= 1 23418
= 23418 1
= 23423 193
refl 23672
law 23800
subst 23799 18819 17 18830 23801
addS 17 0
law 23803
subst 23798 23672 168 23802 23804
refl 23669
law 23806
subst 23797 23669 168 23805 23807
subst 23796 23669 23649 23748 23808
refl 169
law 23810
subst 23795 168 23649 23809 23811
subst 23732 23660 23733 23794 23812
subst 23732 23733 23734 23783 23813
subst 23726 25 5 23731 23814
mp 170 23725 23815
intro 23816
mp 23724 1535 23817
intro 23818
gen 23819
mp 107 1535 23820
intro 23821
dne 23822
intro 23823
gen 23824
gen 23825
mp 176 23720 23826
intro 23827
spec 130 1 1535
+ 113 5
= 23830 18
+ 14750 1
= 23832 113
= 14750 112
imp 23833 23834
= 18883 8
= 1138 5
imp 23836 23837
all 23838
spec 40 113 1535
spec 23839 17 23840
spec 23835 5 23841
+ 14750 17
= 23843 1
+ 1 17169
+ 133 5
= 1 23846
= 23846 1
+ 17690 5
= 23849 1
+ 5 3901
spec 23697 1 23698
spec 32 112 23852
+ 17 14750
= 23854 25
refl 23695
law 23856
subst 23855 113 3901 21482 23857
+ 17690 1
+ 17 128
= 23859 23860
= 159 23694
all 23862
spec 23 5 1535
spec 23863 112 23864
spec 23861 1 23865
subst 23850 23695 23851 23858 23866
subst 23850 23851 23845 23853 23867
= 23846 13
refl 159
law 23870
subst 23869 135 17169 17854 23871
subst 23848 23752 23845 23868 23872
subst 23847 159 23845 23873 23871
+ 3901 5
+ 21373 17
= 23876 1
+ 1 135
+ 5 133
= 23879 8
refl 23878
law 23881
subst 23880 135 17169 17854 23882
+ 21373 1
+ 5 128
= 23884 23885
spec 22 112 23754
spec 23886 5 23887
subst 23877 23878 23845 23883 23888
= 23843 42
refl 23830
law 23891
subst 23890 113 3901 21482 23892
subst 23844 23875 23845 23889 23893
subst 23844 23845 159 23874 23894
subst 23844 159 18 1535 23895
mp 23831 23842 23896
mp 114 23829 23897
intro 23898
mp 132 1535 23899
intro 23900
gen 23901
mp 162 1535 23902
intro 23903
dne 23904
intro 23905
gen 23906
gen 23907
gen 23908
mp 167 23828 23909
intro 23910
= 22038 146
imp 23912 89
all 23913
imp 23914 89
= 22043 213
imp 23916 89
all 23917
imp 23918 89
+ 221 270
+ 213 23920
= 23921 146
spec 23917 23920 1535
+ 7936 64
+ 416 23924
= 23925 8041
* 439 5
+ 7936 23927
+ 416 23928
= 23929 21288
= 23929 1
= 1 21309
subst 23932 21307 21315 21493 21490
+ 2419 221
+ 64 23934
+ 7956 23935
+ 21317 7936
+ 225 23937
+ 7374 23938
= 23939 1
+ 7956 23934
+ 64 23941
+ 7374 23937
+ 225 23943
= 23944 21327
= 23943 1
+ 7956 221
+ 2419 23947
+ 7374 7936
+ 21317 23949
= 23950 21334
spec 21552 221 21553
refl 23948
law 23953
subst 23951 23947 21313 23952 23954
spec 21353 221 21354
subst 23946 23948 21314 23955 23956
refl 23942
law 23958
subst 23945 23941 21314 23957 23959
spec 21362 23934 21363
subst 23940 23942 21315 23960 23961
* 442 1
+ 221 23963
+ 7956 23964
+ 7374 23928
= 23966 21337
= 23928 1
+ 64 2419
+ 221 23969
+ 225 21317
+ 7936 23971
= 23972 1
+ 221 2419
+ 64 23974
+ 7936 21317
+ 225 23976
= 23977 21327
spec 9604 2419 9605
refl 23975
law 23980
subst 23978 23974 23934 23979 23981
spec 21534 2419 21535
subst 23973 23975 23935 23982 23983
= 23928 9602
= 23927 1
* 21370 1
* 21372 5
= 23988 1
+ 59 7398
+ 69 252
= 23991 1
+ 64 7398
+ 225 252
= 23994 21327
refl 23993
law 23996
subst 23995 7398 2419 21435 23997
+ 1 252
= 23991 23999
refl 23990
law 24001
subst 24000 59 64 8208 24002
subst 23992 23993 23969 23998 24003
spec 21469 1 21475
subst 23989 23990 23969 24004 24005
= 23927 64
refl 23963
law 24008
subst 24007 442 21370 21488 24009
subst 23986 23987 23969 24006 24010
refl 23964
law 24012
subst 23985 23963 23969 24011 24013
subst 23968 23970 23935 23984 24014
refl 23965
law 24016
subst 23967 23964 23935 24015 24017
+ 1 23928
= 23929 24019
+ 213 23964
refl 24021
law 24022
subst 24020 213 7956 17726 24023
subst 23931 23965 23936 24018 24024
subst 23931 23936 21315 23962 24025
subst 23931 21315 21307 23933 24026
subst 23930 113 17 21298 24027
subst 23926 442 127 21284 24028
mp 23922 23923 24029
intro 24030
mp 23919 1535 24031
intro 24032
gen 24033
mp 116 1535 24034
intro 24035
dne 24036
mp 23915 1535 24037
intro 24038
gen 24039
mp 131 1535 24040
intro 24041
dne 24042
intro 24043
intro 24044
gen 24045
gen 24046
gen 24047
gen 24048
mp 158 23911 24049
intro 24050
+ 678 1
= 24052 133
imp 24053 89
all 24054
imp 24055 89
= 859 678
imp 24057 89
all 24058
imp 24059 89
+ 678 8
= 24061 133
spec 24058 8 1535
+ 858 18
= 24064 3901
= 24064 18467
= 24064 1
+ 112 212
+ 5 24068
+ 1 24069
+ 442 113
+ 439 14750
= 1 24072
= 24072 1
+ 21370 3901
+ 21372 21373
= 24076 1
+ 1 24068
+ 5 24078
spec 32 24068 23852
+ 212 3901
+ 5 24081
+ 244 21373
+ 17 24083
= 24084 25
= 24083 1
+ 1 678
+ 5 858
= 24088 8
spec 18443 112 18444
refl 24087
law 24091
subst 24089 678 24068 24090 24092
+ 244 8
+ 5 14679
= 24094 24095
+ 448 8
+ 5 14716
= 24097 24098
all 24099
spec 34 212 1535
spec 24100 1 24101
spec 24096 112 24102
subst 24086 24087 24078 24093 24103
refl 24082
law 24105
subst 24085 24081 24078 24104 24106
+ 21372 1
+ 17 14679
= 24108 24109
spec 23863 212 23864
spec 24110 3901 24111
subst 24077 24082 24079 24107 24112
subst 24077 24079 24070 24080 24113
+ 21370 113
+ 21372 14750
= 24116 24108
refl 24115
law 24118
subst 24117 113 3901 21482 24119
+ 1 14750
= 24072 24121
refl 24071
law 24123
subst 24122 442 21370 21488 24124
subst 24074 24115 24075 24120 24125
subst 24074 24075 24070 24114 24126
subst 24073 24071 24070 24127 24124
+ 24068 13
+ 127 244
+ 5 17
+ 24130 24131
= 24132 1
+ 1 21370
+ 112 24134
+ 5 21372
+ 127 24136
= 24137 1
+ 112 21370
+ 1 24139
+ 127 21372
+ 5 24141
= 24142 8
+ 127 25
= 24144 23860
spec 23395 5 23396
spec 24145 212 24146
refl 24140
law 24148
subst 24143 24139 24069 24147 24149
+ 127 8
= 24151 23885
spec 23395 1 23396
spec 24152 21370 24153
subst 24138 24140 24070 24150 24154
+ 212 13
+ 112 24156
+ 244 24131
+ 127 24158
= 24159 128
= 24158 1
+ 1 442
+ 5 439
= 24163 8
refl 24162
law 24165
subst 24164 442 21370 21488 24166
spec 24096 5 24102
subst 24161 24162 24134 24167 24168
refl 24157
law 24170
subst 24160 24156 24134 24169 24171
+ 24130 1
+ 127 14679
= 24173 24174
= 21787 23392
all 24176
spec 23 112 1535
spec 24177 212 24178
spec 24175 13 24179
subst 24133 24157 24135 24172 24180
subst 24133 24135 24070 24155 24181
+ 24068 8
+ 24130 18
= 24184 24173
refl 24183
law 24186
subst 24185 8 13 23656 24187
+ 1 18
= 24064 24189
refl 24061
law 24191
subst 24190 678 24068 24090 24192
subst 24067 24183 24129 24188 24193
subst 24067 24129 24070 24182 24194
subst 24067 24070 24071 24128 24195
subst 24066 113 17 21298 24196
subst 24065 442 127 21284 24197
mp 24062 24063 24198
intro 24199
mp 24060 1535 24200
intro 24201
gen 24202
mp 116 1535 24203
intro 24204
dne 24205
mp 24056 1535 24206
intro 24207
gen 24208
mp 131 1535 24209
intro 24210
dne 24211
intro 24212
intro 24213
gen 24214
gen 24215
gen 24216
gen 24217
mp 145 24051 24218
intro 24219
= 128 17
imp 24221 89
all 24222
imp 24223 89
= 14671 112
imp 24225 89
all 24226
imp 24227 89
= 24151 17
spec 24226 8 1535
+ 212 18
= 24231 1
= 24231 13
= 1 1138
refl 14750
law 24235
subst 24234 14750 112 1535 24236
subst 18561 112 14750 24237 18563
+ 1 21373
+ 1138 5
= 1 24240
= 24240 1
+ 17 212
+ 24243 5
= 24244 1
+ 5 3707
spec 32 127 23852
+ 17 442
= 24248 25
= 14671 13285
spec 15 127 1535
spec 24250 1 24251
refl 23885
law 24253
subst 24249 128 3707 24252 24254
+ 24243 1
+ 17 14671
= 24256 24257
spec 23863 127 23864
spec 24258 1 24259
subst 24245 23885 24246 24255 24260
subst 24245 24246 24239 24247 24261
= 24240 13
spec 24250 5 24251
refl 23832
law 24265
subst 24263 14750 21373 24264 24266
subst 24242 23884 24239 24262 24267
subst 24241 23832 24239 24268 24266
+ 127 13
+ 212 24131
= 24271 1
+ 5 1138
= 24273 8
refl 24121
law 24275
subst 24274 14750 21373 24264 24276
all 24096
spec 34 127 1535
spec 24278 1 24279
spec 23394 5 24280
subst 24272 24121 24239 24277 24281
= 24231 14671
refl 24151
law 24284
subst 24283 8 13 23656 24285
subst 24232 24270 24239 24282 24286
subst 24232 24239 23832 24269 24287
subst 24233 14750 112 24238 24288
subst 24232 113 17 21298 24289
mp 24229 24230 24290
intro 24291
mp 24228 1535 24292
intro 24293
gen 24294
mp 116 1535 24295
intro 24296
dne 24297
mp 24224 1535 24298
intro 24299
gen 24300
mp 116 1535 24301
intro 24302
dne 24303
intro 24304
intro 24305
gen 24306
gen 24307
gen 24308
mp 126 24220 24309
intro 24310
= 20118 1
spec 106 0 1535
= 18819 1
subst 24314 5 1 1535 23642
mp 24312 24313 24315
intro 24316
intro 24317
gen 24318
gen 24319
mp 111 24311 24320
intro 24321
= 20110 193
spec 100 51 1535
= 1 6
subst 24325 193 358 20132 23578
subst 20115 358 193 24326 20112
mp 24323 24324 24327
intro 24328
gen 24329
mp 103 24322 24330
intro 24331
spec 95 1 1535
mp 3 24333 21781
intro 24334
gen 24335
mp 98 24332 24336
intro 24337
= 20116 1
spec 90 0 1535
mp 24339 24340 20122
intro 24341
gen 24342
mp 93 24338 24343
intro 24344
* 69 193
* 5 193
* 17 24347
= 24346 24348
imp 84 24349
all 24350
* 59 0
* 5 3731
= 24352 24353
ind 84
* 69 0
= 24356 1
* 5 0
= 20437 70
= 1 24358
mul0 1
law 24361
refl 3731
law 24363
subst 24360 3731 0 24362 24364
refl 24358
law 24366
subst 24359 0 3731 24365 24367
= 1 20437
mul0 5
law 24370
subst 24369 24358 0 24371 24367
subst 18540 24358 24353 24368 24372
mul0 59
law 24374
subst 24357 0 24353 24373 24375
mp 24354 24355 24376
* 437 6
= 24378 1
+ 82 69
* 437 5
+ 24381 437
= 24382 1
+ 83 69
* 112 69
+ 24385 437
= 24386 1
+ 59 5
* 17 24388
+ 69 17
* 112 24390
= 24391 7861
* 17 6
= 1 24393
mulS 5 1
law 24395
refl 24347
law 24397
subst 24394 24347 24388 24396 24398
refl 24389
law 24400
subst 24392 24388 24347 24399 24401
= 1 24391
+ 69 1
* 112 24404
+ 24385 7861
= 24405 24406
* 127 8
+ 489 270
= 24408 24409
all 24410
spec 74 17 1535
spec 24411 59 24412
spec 24407 5 24413
subst 24403 24389 24384 24414 24401
subst 24387 24389 24348 24402 24415
= 24382 8514
refl 24380
law 24418
subst 24417 82 83 1535 24419
subst 24383 24384 24348 24416 24420
mulS 69 1
law 24422
subst 24379 24380 24348 24421 24423
intro 24424
gen 24425
mp 24351 24377 24426
gen 24427
gen 24428
mp 87 24345 24429
intro 24430
* 22276 5
= 24432 1
* 1 18
* 5 22276
= 24435 1
+ 8205 64
+ 221 225
= 24438 1
+ 70 64
+ 148 225
+ 148 1
= 24441 24442
spec 66 1 1535
spec 65 5 24444
refl 24440
law 24446
subst 24443 64 59 24445 24447
+ 1 225
= 24438 24449
spec 65 17 24444
refl 24437
law 24452
subst 24450 8205 70 24451 24453
subst 24439 24440 77 24448 24454
* 5 113
+ 221 59
= 24456 24457
spec 73 17 20066
spec 24458 5 24459
subst 24436 24437 77 24455 24460
* 22276 1
* 1 22276
= 24462 24463
spec 66 18 1535
spec 24464 1 24465
subst 24433 24434 77 24461 24466
gen 24467
gen 24468
gen 24469
mp 81 24431 24470
intro 24471
* 17 23622
* 17 193
+ 69 24474
= 24473 24475
imp 72 24476
all 24477
* 5 20116
+ 59 24358
= 24479 24480
ind 72
* 17 20118
= 24483 1
= 69 1
+ 59 0
+ 69 0
= 24487 24404
refl 24486
law 24489
subst 24488 0 24358 24372 24490
= 1 24487
add0 59
law 24493
subst 24492 24486 59 24494 24490
subst 24485 24486 24480 24491 24495
= 24483 70
refl 24479
law 24498
subst 24497 20116 1 20122 24499
subst 24484 59 24480 24496 24500
mp 24481 24482 24501
* 112 23636
= 24503 1
* 17 9
s 18
* 112 24506
= 24507 1
+ 68 17
* 112 18
+ 24510 112
= 24511 1
+ 71 17
+ 437 148
+ 24514 112
= 24515 1
+ 70 17
+ 69 24517
+ 148 112
+ 437 24519
+ 437 1
= 24520 24521
* 112 6
= 1 24523
mulS 17 1
law 24525
refl 24474
law 24527
subst 24524 24474 24517 24526 24528
refl 24518
law 24530
subst 24522 24517 24474 24529 24531
+ 24514 1
+ 437 24442
= 24533 24534
+ 1633 5
+ 24536 1
+ 1633 8
= 24537 24538
all 24539
spec 23 69 1535
spec 24540 70 24541
spec 24535 17 24542
subst 24516 24518 24475 24532 24543
= 24511 3901
refl 24509
law 24546
subst 24545 68 71 1535 24547
subst 24512 24513 24475 24544 24548
mulS 17 8
law 24550
subst 24508 24509 24475 24549 24551
= 24503 7861
addS 5 1
law 24554
refl 24473
law 24556
subst 24553 23622 9 24555 24557
subst 24504 24505 24475 24552 24558
intro 24559
gen 24560
mp 24478 24502 24561
gen 24562
gen 24563
mp 75 24472 24564
intro 24565
* 193 5
= 24347 24567
imp 65 24568
all 24569
= 3731 48
ind 65
= 24358 1
* 0 5
= 1 24574
spec 49 1 1535
refl 48
law 24577
subst 24575 48 0 24576 24578
subst 24573 0 48 24579 24362
mp 24571 24572 24580
= 24393 1
= 24390 1
+ 64 5
* 6 17
= 1 24585
spec 62 1 1535
spec 61 5 24587
refl 24567
law 24589
subst 24586 24567 24584 24588 24590
= 24390 42
refl 24388
law 24593
subst 24592 59 64 1535 24594
subst 24583 24584 24567 24591 24595
subst 24582 24388 24567 24596 24396
intro 24597
gen 24598
mp 24570 24581 24599
gen 24600
mp 67 24566 24601
intro 24602
* 6 193
+ 24347 193
= 24604 24605
imp 61 24606
all 24607
* 193 0
+ 3731 0
= 24609 24610
ind 61
* 6 0
= 24613 1
+ 24358 0
= 1 24615
add0 3731
law 24617
refl 24610
law 24619
subst 24616 24610 3731 24618 24620
subst 18540 3731 24610 24621 24365
mul0 193
law 24623
subst 24614 0 24610 24622 24624
mp 24611 24612 24625
* 168 6
= 24627 1
+ 58 6
* 168 5
+ 24630 168
= 24631 1
+ 60 6
+ 69 5
+ 24634 168
= 24635 1
+ 60 5
s 24637
+ 24634 17
s 24639
= 24640 1
+ 24388 1
s 24642
+ 24390 5
s 24644
= 24645 1
+ 24388 193
+ 24390 6
= 24648 23624
refl 24647
law 24650
subst 24649 24388 24347 24399 24651
= 1 24648
addS 24388 1
law 24654
subst 24653 24647 24643 24655 24651
subst 24646 24647 24605 24652 24656
= 24640 193
+ 24634 1
+ 24404 5
= 24659 24660
+ 437 5
+ 24662 1
+ 24521 5
= 24663 24664
all 24665
spec 29 59 1535
spec 24666 1 24667
spec 24661 5 24668
refl 24638
law 24670
subst 24658 24637 24642 24669 24671
subst 24641 24643 24605 24657 24672
addS 60 5
law 24674
subst 24636 24638 24605 24673 24675
= 24631 23628
refl 24629
law 24678
subst 24677 58 60 1535 24679
subst 24632 24633 24605 24676 24680
mulS 6 1
law 24682
subst 24628 24629 24605 24681 24683
intro 24684
gen 24685
mp 24608 24626 24686
gen 24687
mp 63 24603 24688
intro 24689
* 51 193
= 24691 193
imp 56 24692
all 24693
= 545 0
ind 56
mp 24695 24696 21035
* 51 6
= 24698 1
+ 55 51
+ 2504 51
= 24701 1
+ 55 0
s 24703
+ 2504 0
s 24705
= 24706 1
s 55
s 2504
= 24709 193
refl 24708
law 24711
subst 24710 55 1 1535 24712
= 24706 193
add0 55
law 24715
refl 24704
law 24717
subst 24714 24703 55 24716 24718
subst 24707 24708 193 24713 24719
addS 55 0
law 24721
subst 24702 24704 193 24720 24722
mulS 51 1
law 24724
subst 24699 24700 193 24723 24725
intro 24726
gen 24727
mp 24694 24697 24728
mp 57 24690 24729
intro 24730
= 20055 1
+ 3731 1
+ 24358 5
= 24734 1
= 24734 13
refl 24733
law 24737
subst 24736 3731 0 24362 24738
subst 24735 2 1 21781 24739
mulS 1 0
law 24741
subst 24732 24733 1 24740 24742
gen 24743
mp 54 24731 24744
intro 24745
* 0 193
= 24747 0
imp 49 24748
all 24749
= 608 0
ind 49
mp 24751 24752 3743
* 0 6
= 24754 1
+ 48 0
+ 24574 0
= 24757 1
add0 48
law 24759
subst 24758 48 0 1535 24760
mulS 0 1
law 24762
subst 24755 24756 0 24761 24763
intro 24764
gen 24765
mp 24750 24753 24766
mp 50 24746 24767
intro 24768
= 113 25
= 112 17
imp 24770 24771
= 128 8
imp 24773 20848
all 24774
spec 40 17 1535
spec 24775 5 24776
spec 24772 1 24777
= 17169 1
spec 14 5 20111
subst 24779 13 8 24780 1535
subst 18912 42 8 24781 17275
mp 36 24778 24782
intro 24783
gen 24784
gen 24785
gen 24786
mp 47 24769 24787
intro 24788
+ 17 193
= 24790 23622
imp 24791 37
imp 38 24792
all 24793
= 20118 20116
imp 24795 104
ind 38
subst 24314 20116 1 20122 1535
subst 20248 20118 1 24798 23645
intro 24799
mp 24796 24797 24800
= 23734 9
inj 25 8
law 24803
+ 112 6
= 24805 1
subst 24806 23622 9 24555 1535
= 1 24805
addS 17 1
law 24809
refl 24790
law 24811
subst 24808 24790 23734 24810 24812
subst 23736 24790 9 24807 24813
mp 24802 24804 24814
mp 36 1535 24815
intro 24816
intro 24817
gen 24818
mp 24794 24801 24819
gen 24820
gen 24821
mp 41 24789 24822
intro 24823
+ 112 18
= 24825 1
+ 22276 5
= 24827 1
+ 24131 1
+ 17 112
+ 24830 1
+ 17 113
= 24831 24832
spec 23863 17 23864
spec 24833 1 24834
= 24827 13
spec 17273 5 17274
refl 19
law 24838
subst 24836 18 24131 24837 24839
subst 24828 24829 31 24835 24840
= 1 24827
+ 22276 1
+ 112 25
= 24843 24844
= 23832 24151
all 24846
spec 23 17 1535
spec 24847 5 24848
spec 24845 1 24849
subst 24842 19 20 24850 24839
subst 24826 19 31 24841 24851
gen 24852
gen 24853
gen 24854
mp 35 24824 24855
intro 24856
+ 17 13
+ 135 17
= 1 24859
spec 24847 1 24848
spec 23862 5 24861
refl 26
law 24863
subst 24860 26 24858 24862 24864
= 24825 113
refl 20
law 24867
subst 24866 8 13 23656 24868
subst 24826 24858 26 24865 24869
subst 24828 20 26 24870 24850
gen 24871
gen 24872
gen 24873
mp 30 24857 24874
intro 24875
+ 18 193
+ 17 23622
= 24877 24878
imp 21 24879
all 24880
+ 8 0
+ 5 20116
= 24882 24883
ind 21
+ 18 0
= 24886 1
= 18 25
= 1 20118
refl 20116
law 24890
subst 24889 20116 1 20122 24891
refl 8
law 24893
subst 24888 1 20116 24892 24894
add0 8
law 24896
subst 24887 8 24883 24895 24897
mp 24884 24885 24898
+ 22276 6
= 24900 1
s 19
s 24827
= 24903 1
s 20
s 24825
= 24906 1
+ 17 9
+ 112 24506
= 24909 113
= 1 23636
subst 24911 23622 9 24555 23704
refl 24908
law 24913
subst 24910 9 23622 24912 24914
= 1 24909
addS 17 8
law 24917
subst 24916 24908 24905 24918 24914
subst 24907 24908 24878 24915 24919
= 24903 193
refl 24902
law 24922
subst 24921 19 20 1535 24923
subst 24904 24905 24878 24920 24924
addS 18 1
law 24926
subst 24901 24902 24878 24925 24927
intro 24928
gen 24929
mp 24881 24899 24930
gen 24931
gen 24932
mp 24 24876 24933
intro 24934
+ 193 5
= 23622 24936
imp 14 24937
all 24938
= 20116 2
ind 14
subst 24312 1 2 21784 20122
mp 24940 24941 24942
= 24506 1
s 13
+ 6 17
= 1 24946
spec 11 1 1535
spec 10 5 24948
refl 24936
law 24950
subst 24947 24936 24945 24949 24951
= 24506 193
refl 9
law 24954
subst 24953 8 13 1535 24955
subst 24944 24945 24936 24952 24956
subst 23637 9 24936 24957 24555
intro 24958
gen 24959
mp 24939 24943 24960
gen 24961
mp 16 24935 24962
intro 24963
+ 6 193
s 23622
= 24965 24966
imp 10 24967
all 24968
+ 193 0
= 24970 20117
ind 10
+ 6 0
= 24973 1
subst 23557 1 20116 24892 23578
add0 193
law 24976
subst 24974 193 20117 24975 24977
mp 24971 24972 24978
+ 168 6
= 24980 1
s 7
s 23638
= 24983 1
s 9
s 24506
= 24986 193
refl 24985
law 24988
subst 24987 9 23622 24912 24989
= 24983 193
refl 24982
law 24992
subst 24991 7 9 1535 24993
subst 24984 24985 24966 24990 24994
addS 6 1
law 24996
subst 24981 24982 24966 24995 24997
intro 24998
gen 24999
mp 24969 24979 25000
gen 25001
mp 12 24964 25002
intro 25003
+ 0 193
= 25005 193
imp 3 25006
all 25007
= 853 0
ind 3
mp 25009 25010 3722
+ 0 6
= 25012 1
s 2
s 401
= 25015 193
refl 25014
law 25017
subst 25016 2 1 1535 25018
addS 0 1
law 25020
subst 25013 25014 193 25019 25021
intro 25022
gen 25023
mp 25008 25011 25024
mp 4 25004 25025"
run_cmd ZsqrtdMulPA.PeanisMeta.Checked.install ``target ``certificate `ZsqrtdMulReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ ZsqrtdMulPA.Peanis.Derives .pa [] target :=
  (ZsqrtdMulPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : ZsqrtdMulPA.Peanis.Env) : ZsqrtdMulPA.Peanis.Holds ρ target :=
  ZsqrtdMulPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ ZsqrtdMulPA.Peanis.Derives .pa [] .bot := ZsqrtdMulPA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n3 = 0) → False) → (n5 = 0)) → ((((((n3 = 0) → False) → ((∀ n6 : Nat, ((((((Nat.succ 0) * n3) * n3) + n6) = ((n0 * n4) * n4)) → False)) → False)) → ((((n5 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n5) * n5) + n6) = (((Nat.succ 0) * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False) → ((((((n1 * n3) = 0) → False) → ((n1 * n5) = 0)) → (((((((n1 * n3) = 0) → False) → ((∀ n6 : Nat, ((((((Nat.succ 0) * (n1 * n3)) * (n1 * n3)) + n6) = ((n0 * (n1 * n4)) * (n1 * n4))) → False)) → False)) → (((((n1 * n5) = 0) → False) → ((∀ n6 : Nat, (((((n0 * (n1 * n5)) * (n1 * n5)) + n6) = (((Nat.succ 0) * (n1 * n2)) * (n1 * n2))) → False)) → False)) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n2 = 0) → False) → (n4 = 0)) → ((((((n2 = 0) → False) → ((∀ n5 : Nat, ((((((Nat.succ 0) * n2) * n2) + n5) = ((n0 * n3) * n3)) → False)) → False)) → ((((n4 = 0) → False) → ((∀ n5 : Nat, (((((n0 * n4) * n4) + n5) = (((Nat.succ 0) * n1) * n1)) → False)) → False)) → False)) → False) → False)) → False) → ((((((n0 * n4) = 0) → False) → (n2 = 0)) → (((((((n0 * n4) = 0) → False) → ((∀ n5 : Nat, ((((((Nat.succ 0) * (n0 * n4)) * (n0 * n4)) + n5) = ((n0 * n1) * n1)) → False)) → False)) → ((((n2 = 0) → False) → ((∀ n5 : Nat, (((((n0 * n2) * n2) + n5) = (((Nat.succ 0) * (n0 * n3)) * (n0 * n3))) → False)) → False)) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → ((((((n2 = 0) → False) → (n4 = 0)) → ((((((n2 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n2) * n2) + n13) = ((n0 * n3) * n3)) → False)) → False)) → ((((n4 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n4) * n4) + n13) = (((Nat.succ 0) * n1) * n1)) → False)) → False)) → False)) → False) → False)) → False) → ((((((n6 = 0) → False) → (n8 = 0)) → ((((((n6 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n6) * n6) + n13) = ((n0 * n7) * n7)) → False)) → False)) → ((((n8 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n8) * n8) + n13) = (((Nat.succ 0) * n5) * n5)) → False)) → False)) → False)) → False) → False)) → False) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → ((((((n1 * n5) + (n2 * n6)) + ((((n0 * n3) + (0 * n4)) * n7) + (((0 * n3) + (n0 * n4)) * n8))) + n10) = ((((n2 * n5) + (n1 * n6)) + ((((0 * n3) + (n0 * n4)) * n7) + (((n0 * n3) + (0 * n4)) * n8))) + n9)) → ((((((n1 * n7) + (n2 * n8)) + ((n3 * n5) + (n4 * n6))) + n12) = ((((n2 * n7) + (n1 * n8)) + ((n4 * n5) + (n3 * n6))) + n11)) → (((((n10 = 0) → False) → (n12 = 0)) → ((((((n10 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n10) * n10) + n13) = ((n0 * n11) * n11)) → False)) → False)) → ((((n12 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n12) * n12) + n13) = (((Nat.succ 0) * n9) * n9)) → False)) → False)) → False)) → False) → False)) → False)))))))))))))))))))))))) → False)) → False) → False)) → False) :=
  ZsqrtdMulPA.Peanis.export_negative verified ZsqrtdMulPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n3 = 0) → False) → (n5 = 0)) ∧ ((((n3 = 0) → False) → (∃ n6 : Nat, (((((Nat.succ 0) * n3) * n3) + n6) = ((n0 * n4) * n4)))) ∧ (((n5 = 0) → False) → (∃ n6 : Nat, ((((n0 * n5) * n5) + n6) = (((Nat.succ 0) * n2) * n2)))))) → (((((n1 * n3) = 0) → False) → ((n1 * n5) = 0)) ∧ (((((n1 * n3) = 0) → False) → (∃ n6 : Nat, (((((Nat.succ 0) * (n1 * n3)) * (n1 * n3)) + n6) = ((n0 * (n1 * n4)) * (n1 * n4))))) ∧ ((((n1 * n5) = 0) → False) → (∃ n6 : Nat, ((((n0 * (n1 * n5)) * (n1 * n5)) + n6) = (((Nat.succ 0) * (n1 * n2)) * (n1 * n2)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n2 = 0) → False) → (n4 = 0)) ∧ ((((n2 = 0) → False) → (∃ n5 : Nat, (((((Nat.succ 0) * n2) * n2) + n5) = ((n0 * n3) * n3)))) ∧ (((n4 = 0) → False) → (∃ n5 : Nat, ((((n0 * n4) * n4) + n5) = (((Nat.succ 0) * n1) * n1)))))) → (((((n0 * n4) = 0) → False) → (n2 = 0)) ∧ (((((n0 * n4) = 0) → False) → (∃ n5 : Nat, (((((Nat.succ 0) * (n0 * n4)) * (n0 * n4)) + n5) = ((n0 * n1) * n1)))) ∧ (((n2 = 0) → False) → (∃ n5 : Nat, ((((n0 * n2) * n2) + n5) = (((Nat.succ 0) * (n0 * n3)) * (n0 * n3))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → (((((n2 = 0) → False) → (n4 = 0)) ∧ ((((n2 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n2) * n2) + n13) = ((n0 * n3) * n3)))) ∧ (((n4 = 0) → False) → (∃ n13 : Nat, ((((n0 * n4) * n4) + n13) = (((Nat.succ 0) * n1) * n1)))))) → (((((n6 = 0) → False) → (n8 = 0)) ∧ ((((n6 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n6) * n6) + n13) = ((n0 * n7) * n7)))) ∧ (((n8 = 0) → False) → (∃ n13 : Nat, ((((n0 * n8) * n8) + n13) = (((Nat.succ 0) * n5) * n5)))))) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → ((((((n1 * n5) + (n2 * n6)) + ((((n0 * n3) + (0 * n4)) * n7) + (((0 * n3) + (n0 * n4)) * n8))) + n10) = ((((n2 * n5) + (n1 * n6)) + ((((0 * n3) + (n0 * n4)) * n7) + (((n0 * n3) + (0 * n4)) * n8))) + n9)) → ((((((n1 * n7) + (n2 * n8)) + ((n3 * n5) + (n4 * n6))) + n12) = ((((n2 * n7) + (n1 * n8)) + ((n4 * n5) + (n3 * n6))) + n11)) → ((((n10 = 0) → False) → (n12 = 0)) ∧ ((((n10 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n10) * n10) + n13) = ((n0 * n11) * n11)))) ∧ (((n12 = 0) → False) → (∃ n13 : Nat, ((((n0 * n12) * n12) + n13) = (((Nat.succ 0) * n9) * n9))))))))))))))))))))))))))))))) :=
  ZsqrtdMulPA.Peanis.export_correct verified ZsqrtdMulPA.Peanis.emptyEnv em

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
end ZsqrtdMulReplay
