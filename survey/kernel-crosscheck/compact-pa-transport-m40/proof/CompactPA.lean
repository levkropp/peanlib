import Peanis
open Peanis
namespace CompactPA
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
abbrev Key := List Bool

/-- Untrusted topological hint rows. Only PA rules, no hole/ACA0 or
embedded Lean proof. Child bit keys index earlier validated results. -/
inductive Hint where
 | hyp
 | law (l : Law)
 | intro (body : Key)
 | app (a : Form) (f x : Key)
 | dne (d : Key)
 | genN (d : Key)
 | specN (p : Form) (t : Term) (d : Key)
 | subst (p : Form) (a b : Term) (e d : Key)
 | ind (p : Form)
 deriving Repr
structure Row where
 key : Key
 ctx : List Form
 goal : Form
 hint : Hint
structure Result where
 ctx : List Form
 goal : Form
 certificate : Proof

/-- A direct, persistent binary trie rather than axiom-dependent library
array invariants. Node keys are entire bit paths, never a hash. -/
inductive Store where
 | empty
 | branch (slot : Option Result) (zero one : Store)

def lookup : Key → Store → Option Result
 | _, .empty => none
 | [], .branch x _ _ => x
 | false::k, .branch _ l _ => lookup k l
 | true::k, .branch _ _ r => lookup k r

def put : Key → Store → Result → Store
 | [], .empty, x => .branch (some x) .empty .empty
 | [], .branch _ l r, x => .branch (some x) l r
 | false::k, .empty, x => .branch none (put k .empty x) .empty
 | true::k, .empty, x => .branch none .empty (put k .empty x)
 | false::k, .branch y l r, x => .branch y (put k l x) r
 | true::k, .branch y l r, x => .branch y l (put k r x)

def Valid (x : Result) : Prop := check .pa x.ctx x.goal x.certificate = true
def ValidSlot : Option Result → Prop
 | none => True
 | some x => Valid x
def Good : Store → Prop
 | .empty => True
 | .branch slot l r => ValidSlot slot ∧ Good l ∧ Good r

theorem lookup_good {xs : Store} (g : Good xs) {k n} (h : lookup k xs = some n) : Valid n := by
 induction k generalizing xs with
 | nil =>
   cases xs with
   | empty => cases h
   | branch slot l r =>
     cases slot with
     | none => cases h
     | some x =>
       change some x = some n at h
       cases h
       exact g.1
 | cons k ks ih =>
   cases xs with
   | empty => cases h
   | branch slot l r =>
     cases k with
     | false => exact ih g.2.1 h
     | true => exact ih g.2.2 h

theorem put_good (xs : Store) (g : Good xs) (k : Key) (x : Result) (hx : Valid x) :
 Good (put k xs x) := by
 induction k generalizing xs with
 | nil =>
   cases xs with
   | empty => exact ⟨hx,True.intro,True.intro⟩
   | branch slot l r => exact ⟨hx,g.2⟩
 | cons b ks ih =>
   cases b with
   | false =>
     cases xs with
     | empty => exact ⟨True.intro,ih .empty True.intro,True.intro⟩
     | branch slot l r => exact ⟨g.1, ih l g.2.1,g.2.2⟩
   | true =>
     cases xs with
     | empty => exact ⟨True.intro,True.intro,ih .empty True.intro⟩
     | branch slot l r => exact ⟨g.1,g.2.1,ih r g.2.2⟩

theorem put_here (xs : Store) (k : Key) (x : Result) : lookup k (put k xs x) = some x := by
 induction k generalizing xs with
 | nil => cases xs <;> rfl
 | cons b ks ih =>
   cases xs <;> cases b <;> exact ih _

theorem lookup_empty (k : Key) : lookup k .empty = none := by
 cases k with
 | nil => rfl
 | cons b k => cases b <;> rfl

theorem put_other (xs : Store) (k q : Key) (x : Result) (h : k ≠ q) :
 lookup q (put k xs x) = lookup q xs := by
 induction k generalizing xs q with
 | nil =>
   cases q with
   | nil => exact False.elim (h rfl)
   | cons c qs =>
     cases xs with
     | empty => cases c <;> exact lookup_empty qs
     | branch slot l r => cases c <;> rfl
 | cons b ks ih =>
   cases q with
   | nil => cases xs <;> cases b <;> rfl
   | cons c qs =>
     cases b <;> cases c
     · have ne : ks ≠ qs := fun e => h (congrArg (List.cons false) e)
       cases xs with
       | empty => exact (ih .empty qs ne).trans (lookup_empty qs)
       | branch slot l r => exact ih l qs ne
     · cases xs with
       | empty => exact lookup_empty qs
       | branch slot l r => rfl
     · cases xs with
       | empty => exact lookup_empty qs
       | branch slot l r => rfl
     · have ne : ks ≠ qs := fun e => h (congrArg (List.cons true) e)
       cases xs with
       | empty => exact (ih .empty qs ne).trans (lookup_empty qs)
       | branch slot l r => exact ih r qs ne

def use (xs : Store) (i : Key) (g : List Form) (p : Form) : Option Proof := do
 let n ← lookup i xs
 if decide (n.ctx = g ∧ n.goal = p) then some n.certificate else none

def gate (b : Bool) (x : Option Proof) : Option Proof :=
 if b then x else none
def one (x : Option Proof) (f : Proof → Proof) : Option Proof := x.map f
def two (x y : Option Proof) (f : Proof → Proof → Proof) : Option Proof := do
 let a ← x
 let b ← y
 return f a b

def derive (xs : Store) (r : Row) : Option Proof :=
 let g := r.ctx
 let p := r.goal
 match r.hint with
 | .hyp => gate (check .pa g p .hyp) (some .hyp)
 | .law l => gate (check .pa g p (.law l)) (some (.law l))
 | .intro d => match p with
   | .imp a b => gate (Theory.pa.permits a) (one (use xs d (a::g) b) Proof.intro)
   | .bot | .eq .. | .mem .. | .allN .. | .allS .. => none
 | .app a f x => gate (Theory.pa.permits a)
     (two (use xs f g (.imp a p)) (use xs x g a) (Proof.app a))
 | .dne d => one (use xs d g p.neg.neg) Proof.dne
 | .genN d => match p with
   | .allN q => one (use xs d (g.map Form.upN) q) Proof.genN
   | .bot | .eq .. | .mem .. | .imp .. | .allS .. => none
 | .specN q t d => gate (Theory.pa.permits q && decide (p = q.atN t))
     (one (use xs d g (.allN q)) (Proof.specN q t))
 | .subst q a b e d => gate (Theory.pa.permits q && decide (p = q.atN b))
     (two (use xs e g (.eq a b)) (use xs d g (q.atN a)) (Proof.subst q a b))
 | .ind q => gate (check .pa g p (.ind q)) (some (.ind q))

theorem use_sound {xs : Store} (good : Good xs) {i g p d}
 (h : use xs i g p = some d) : check .pa g p d = true := by
 unfold use at h
 cases hn : lookup i xs with
 | none => rw [hn] at h; cases h
 | some n =>
   rw [hn] at h
   change (if decide (n.ctx=g ∧ n.goal=p) then some n.certificate else none) = some d at h
   cases hb : decide (n.ctx=g ∧ n.goal=p) with
   | false => rw [hb] at h; cases h
   | true =>
     rw [hb] at h
     change some n.certificate = some d at h
     cases h
     have eqs : n.ctx = g ∧ n.goal = p := of_decide_eq_true hb
     have hv : check .pa n.ctx n.goal n.certificate = true := lookup_good good hn
     rw [eqs.1,eqs.2] at hv
     exact hv

theorem gate_some {b x d} (h : gate b x = some d) : b = true ∧ x = some d := by
 cases b with
 | false => cases h
 | true => exact ⟨rfl,h⟩
theorem one_some {x f d} (h : one x f = some d) : ∃ e, x = some e ∧ d = f e := by
 cases x with
 | none => cases h
 | some e =>
   change some (f e) = some d at h
   cases h
   exact ⟨e,rfl,rfl⟩
theorem two_some {x y f d} (h : two x y f = some d) :
 ∃ a b, x = some a ∧ y = some b ∧ d = f a b := by
 cases x with
 | none => cases h
 | some a => cases y with
   | none => cases h
   | some b =>
     change some (f a b) = some d at h
     cases h
     exact ⟨a,b,rfl,rfl,rfl⟩
theorem splitAnd {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
 cases a <;> cases b
 · cases h
 · cases h
 · cases h
 · exact ⟨rfl,rfl⟩

theorem derive_sound {xs : Store} (good : Good xs) {r d}
 (h : derive xs r = some d) : check .pa r.ctx r.goal d = true := by
 rcases r with ⟨k,g,p,rule⟩
 cases rule with
 | hyp =>
   have hs := gate_some h
   cases hs.2
   exact hs.1
 | law l =>
   have hs := gate_some h
   cases hs.2
   exact hs.1
 | intro i =>
   cases p with
   | bot => cases h
   | eq x y => cases h
   | mem x s => cases h
   | allN p => cases h
   | allS p => cases h
   | imp a b =>
     have hs := gate_some h
     obtain ⟨e,he,rfl⟩ := one_some hs.2
     change (Theory.pa.permits a && check .pa (a::g) b e) = true
     rw [hs.1,use_sound good he];rfl
 | app a f x =>
   have hs := gate_some h
   obtain ⟨u,v,hu,hv,rfl⟩ := two_some hs.2
   change (Theory.pa.permits a && check .pa g (.imp a p) u && check .pa g a v) = true
   rw [hs.1,use_sound good hu,use_sound good hv];rfl
 | dne i =>
   obtain ⟨e,he,rfl⟩ := one_some h
   change check .pa g p.neg.neg e = true
   exact use_sound good he
 | genN i =>
   cases p with
   | bot => cases h
   | eq x y => cases h
   | mem x s => cases h
   | imp a b => cases h
   | allS q => cases h
   | allN q =>
     obtain ⟨e,he,rfl⟩ := one_some h
     change check .pa (g.map Form.upN) q e = true
     exact use_sound good he
 | specN q t i =>
   have hs := gate_some h
   obtain ⟨e,he,rfl⟩ := one_some hs.2
   have hguard := splitAnd hs.1
   change (Theory.pa.permits q && decide (p = q.atN t) && check .pa g (.allN q) e) = true
   rw [hguard.1,hguard.2,use_sound good he];rfl
 | subst q a b i j =>
   have hs := gate_some h
   obtain ⟨u,v,hu,hv,rfl⟩ := two_some hs.2
   have hguard := splitAnd hs.1
   change (Theory.pa.permits q && decide (p = q.atN b) && check .pa g (.eq a b) u && check .pa g (q.atN a) v) = true
   rw [hguard.1,hguard.2,use_sound good hu,use_sound good hv];rfl
 | ind q =>
   have hs := gate_some h
   cases hs.2
   exact hs.1

def build : List Row → Store → Option Store
 | [], xs => some xs
 | r::rs, xs => do
   if (lookup r.key xs).isSome then none else
     let d ← derive xs r
     build rs (put r.key xs ⟨r.ctx,r.goal,d⟩)

theorem build_sound (rows : List Row) (xs : Store) (good : Good xs) {ys}
 (h : build rows xs = some ys) : Good ys := by
 induction rows generalizing xs with
 | nil =>
   change some xs = some ys at h
   cases h
   exact good
 | cons r rs ih =>
   unfold build at h
   cases hk : (lookup r.key xs).isSome with
   | true => rw [hk] at h; cases h
   | false =>
     rw [hk] at h
     change ((derive xs r).bind (fun d => build rs (put r.key xs ⟨r.ctx,r.goal,d⟩))) = some ys at h
     cases hd : derive xs r with
     | none => rw [hd] at h; cases h
     | some d =>
       rw [hd] at h
       change build rs (put r.key xs ⟨r.ctx,r.goal,d⟩) = some ys at h
       exact ih _ (put_good xs good r.key ⟨r.ctx,r.goal,d⟩ (derive_sound good hd)) h

def lastKey : List Row → Option Key
 | [] => none
 | r::rs => match lastKey rs with
   | none => some r.key
   | some k => some k

def verified (p : Form) (rows : List Row) (root : Key) : Option Proof := do
 if decide (lastKey rows = some root) then
   let xs ← build rows .empty
   gate (p.scoped 0 0 && Theory.pa.permits p) (use xs root [] p)
 else none

theorem verify_sound {p rows root d}
 (h : verified p rows root = some d) : accept .pa p d = true := by
 unfold verified at h
 cases hk : decide (lastKey rows=some root) with
 | false => rw [hk] at h; cases h
 | true =>
   rw [hk] at h
   change ((build rows .empty).bind (fun xs => gate (p.scoped 0 0 && Theory.pa.permits p) (use xs root [] p))) = some d at h
   cases hb : build rows .empty with
   | none => rw [hb] at h; cases h
   | some xs =>
     rw [hb] at h
     have hs := gate_some h
     have hd := use_sound (build_sound rows .empty True.intro hb) hs.2
     change (p.scoped 0 0 && Theory.pa.permits p && check .pa [] p d) = true
     rw [hs.1,hd];rfl

theorem verify_derives {p rows root d}
 (h : verified p rows root = some d) : Derives .pa [] p :=
 (accept_iff.mp ⟨d,verify_sound h⟩).2.2

theorem verify_holds {p rows root d}
 (h : verified p rows root = some d) (ρ : Env) : Holds ρ p :=
 accept_sound (verify_sound h) ρ

#print axioms derive
#print axioms gate_some
#print axioms one_some
#print axioms two_some
#print axioms splitAnd
#print axioms use
#print axioms lookup_good
#print axioms put_good
#print axioms put_here
#print axioms put_other
#print axioms use_sound
#print axioms derive_sound
#print axioms build_sound
#print axioms verified
#print axioms verify_sound
#print axioms verify_derives
#print axioms verify_holds
end CompactPA
