import SmoothExistingExact
import SmoothRange
import SubsetView
namespace Peanlib.SmoothCardBound
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothFilterPilot
open Peanlib.SmoothSubsetView Peanlib.SmoothCountExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

abbrev SquareFreeCF (a:Nat) := ∀ x : Nat, x*x∣a → x=1
abbrev DecompLaw := ∀ n:Nat, NLt 0 n → NEx fun a => NEx fun b =>
  NPair (NLt 0 a) (NPair (NLt 0 b) (NPair (b*b*a=n) (∀ k, DvdGraphPA (k*k) a → k=1)))
abbrev SFUniqueLaw := ∀ d e:Nat, NLt 0 d → NLt 0 e →
 (∀ k, DvdGraphPA (k*k) d → k=1) → (∀ k, DvdGraphPA (k*k) e → k=1) →
 (∀ p, PrimePA p → DvdGraphPA p d → DvdGraphPA p e) →
 (∀ p, PrimePA p → DvdGraphPA p e → DvdGraphPA p d) → d=e
abbrev RootLaw := ∀ x d y N t:Nat, NLt 0 d → x*x*d=y → NLe y N →
  NPair (NLe (t*t) N) (NLt N (t.succ*t.succ)) → NLe x t
abbrev RankBoundLaw := ∀ q r M N:Nat, NLt q M → NLt r N → NLt (q*N+r) (M*N)
abbrev RankUniqueLaw := ∀ q r p t N:Nat, NLt r N → NLt t N → q*N+r=p*N+t → NPair (q=p) (r=t)

def boundExists (P:Nat→Prop) (dec:∀ x,Decidable (P x)) : (n:Nat) → Decidable (∃ x:Nat,x≤n ∧ P x)
  | 0 =>
    match dec 0 with
    | .isTrue h=>.isTrue ⟨0,Nat.le_refl 0,h⟩
    | .isFalse h=>.isFalse (fun ⟨x,hx,q⟩=>h (Nat.eq_zero_of_le_zero hx ▸ q))
  | n+1 =>
    match dec (n+1) with
    | .isTrue h=>.isTrue ⟨n+1,Nat.le_refl _,h⟩
    | .isFalse h=>
      match boundExists P dec n with
      | .isTrue h=>.isTrue (by obtain ⟨x,l,q⟩:=h; exact ⟨x,Nat.le.step l,q⟩)
      | .isFalse g=>.isFalse (fun ⟨x,l,q⟩=>by
          by_cases e:x=n+1
          · exact h (e ▸ q)
          · exact g ⟨x,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne l e),q⟩)

def dvdDecisionCF (a b:Nat) : Decidable (a∣b) :=
  @decidable_of_iff' _ _ (dvdMod a b) (Nat.decEq (b%a) 0)

def squareBad (a x:Nat) := x*x∣a ∧ x≠1
def squareBadDecision (a x:Nat) : Decidable (squareBad a x) := by
  unfold squareBad
  let : Decidable (x*x∣a) := dvdDecisionCF _ _
  infer_instance

def squarefreeDecision (a:Nat) : Decidable (SquareFreeCF a) := by
  by_cases ha : a=0
  · subst a
    exact .isFalse (fun h=>Nat.noConfusion (h 0 ⟨0,rfl⟩))
  let d := boundExists (squareBad a) (squareBadDecision a) a
  exact match d with
  | .isTrue h=>.isFalse (by obtain ⟨x,_,hd,ne⟩:=h; exact fun sf=>ne (sf x hd))
  | .isFalse no=>.isTrue (fun x hd=>Decidable.byContradiction
      (fun ne=>no ⟨x,dvdSmaller (dvdComposes ⟨x,rfl⟩ hd) ha,hd,ne⟩))

abbrev DecompBody (n a b:Nat) := 0<a ∧ 0<b ∧ b*b*a=n ∧ SquareFreeCF a
def decompBodyDecision (n a b:Nat) : Decidable (DecompBody n a b) := by
  unfold DecompBody
  let : Decidable (SquareFreeCF a) := squarefreeDecision a
  infer_instance

abbrev BoundedDecomp (n:Nat) := ∃ a:Nat,a≤n ∧ ∃ b:Nat,b≤n ∧ DecompBody n a b
def boundedDecompDecision (n:Nat) : Decidable (BoundedDecomp n) :=
  boundExists (fun a=>∃ b:Nat,b≤n ∧ DecompBody n a b)
    (fun a=>boundExists (DecompBody n a) (decompBodyDecision n a) n) n

theorem boundedDecompPA (law:DecompLaw) (n:Nat) (hn:0<n) : BoundedDecomp n := by
  let : Decidable (BoundedDecomp n) := boundedDecompDecision n
  apply Decidable.byContradiction
  intro bad
  apply law n ((nLtIff 0 n).mpr hn)
  intro a hA; apply hA; intro b hB; apply hB
  intro ha rest; apply rest; intro hb rest2; apply rest2
  intro e sf
  have pa := (nLtIff 0 a).mp ha
  have pb := (nLtIff 0 b).mp hb
  have sf' : SquareFreeCF a := fun x hd=>sf x ((nDvdIff (x*x) a).mpr hd)
  have da : a∣n := ⟨b*b,e.symm.trans (Nat.mul_comm (b*b) a)⟩
  have db : b∣n := ⟨b*a,e.symm.trans (Peanlib.Compare.mulAssoc _ _ _)⟩
  exact bad ⟨a,dvdSmaller da (Nat.ne_of_gt hn),b,dvdSmaller db (Nat.ne_of_gt hn),pa,pb,e,sf'⟩

private theorem chooseEmpty {p:Nat→Prop} (h:∃ a ∈ ([]:List Nat),p a) : False := by
  obtain ⟨a,ha,_⟩ := h; cases ha
private theorem chooseTail {p:Nat→Prop} {a:Nat} {l:List Nat} (h:¬p a) (hEx:∃ b ∈ a::l,p b) : ∃ b∈l,p b := by
  obtain ⟨b,hb,hpb⟩ := hEx
  cases hb with
  | head => exact (h hpb).elim
  | tail _ hbl => exact ⟨b,hbl,hpb⟩
def chooseXCF (p:Nat→Prop) (dp:DecidablePred p) : (l:List Nat) → (∃ a∈l,p a) → {a // a∈l ∧ p a}
  | [],hp => (chooseEmpty hp).elim
  | x::xs,hp =>
    let _ : Decidable (p x) := dp x
    if h:p x then ⟨x,List.Mem.head _,h⟩ else
      match chooseXCF p dp xs (chooseTail h hp) with
      | ⟨a,ha⟩ => ⟨a,List.Mem.tail x ha.1,ha.2⟩

def DecompChoice (law:DecompLaw) (n:Nat) (hn:0<n) : {ab:Nat×Nat // DecompBody n ab.1 ab.2} := by
  let P := fun a=>∃ b:Nat,b≤n ∧ DecompBody n a b
  let dp : DecidablePred P := fun a=>boundExists (DecompBody n a) (decompBodyDecision n a) n
  have h : ∃ a∈List.range (n+1),P a := by
    obtain ⟨a,ha,h⟩:=boundedDecompPA law n hn
    exact ⟨a,(cleanRangeMem _ _).mpr (Nat.lt_succ_of_le ha),h⟩
  let a := chooseXCF P dp (List.range (n+1)) h
  have hb : ∃ b∈List.range (n+1),DecompBody n a.val b := by
    obtain ⟨b,hb,h⟩:=a.property.2
    exact ⟨b,(cleanRangeMem _ _).mpr (Nat.lt_succ_of_le hb),h⟩
  let b := chooseXCF (DecompBody n a.val) (decompBodyDecision n a.val) (List.range (n+1)) hb
  exact ⟨(a.val,b.val),b.property.2⟩

def bit (p d:Nat) : Nat :=
  @ite Nat (p∣d) (dvdDecisionCF p d) 1 0

theorem bitLt (p d:Nat) : bit p d<2 := by
  unfold bit
  let _ : Decidable (p∣d) := dvdDecisionCF p d
  by_cases h:p∣d
  · rw [if_pos h]; exact Nat.lt_succ_self 1
  · rw [if_neg h]; exact Nat.zero_lt_succ 1

theorem bitDvd (p d:Nat) : bit p d=1 ↔ p∣d := by
  unfold bit
  let _ : Decidable (p∣d) := dvdDecisionCF p d
  by_cases h:p∣d
  · rw [if_pos h]; exact ⟨fun _=>h,fun _=>rfl⟩
  · rw [if_neg h]; exact ⟨fun e=>False.elim (Nat.noConfusion e),fun a=>(h a).elim⟩

def bitMask (l:List Nat) (d:Nat) : Nat :=
  match l with
  | []=>0
  | p::l=>bitMask l d*2+bit p d

theorem maskBound (law:RankBoundLaw) (l:List Nat) (d:Nat) : bitMask l d < Nat.pow 2 l.length := by
  induction l with
  | nil=>exact Nat.zero_lt_succ 0
  | cons p l ih=>
    change bitMask l d*2+bit p d < Nat.pow 2 (l.length+1)
    exact (nLtIff _ _).mp (law _ _ _ _ ((nLtIff _ _).mpr ih) ((nLtIff _ _).mpr (bitLt p d)))

theorem maskMember (law:RankUniqueLaw) (l:List Nat) {d e:Nat} (h:bitMask l d=bitMask l e) :
    ∀ p∈l,p∣d ↔ p∣e := by
  induction l with
  | nil=>intro p hp; cases hp
  | cons p l ih=>
    have parts := law (bitMask l d) (bit p d) (bitMask l e) (bit p e) 2
      ((nLtIff _ _).mpr (bitLt p d)) ((nLtIff _ _).mpr (bitLt p e)) h
    have eqMask : bitMask l d=bitMask l e := Decidable.byContradiction (fun z=>parts (fun a _=>z a))
    have eqBit : bit p d=bit p e := Decidable.byContradiction (fun z=>parts (fun _ b=>z b))
    intro q hq
    cases hq with
    | head=>exact ⟨fun h=>(bitDvd p e).mp (eqBit.symm.trans ((bitDvd p d).mpr h)), fun h=>(bitDvd p d).mp (eqBit.trans ((bitDvd p e).mpr h))⟩
    | tail _ hq=>exact ih eqMask q hq

theorem primeListMember (p k:Nat) (hp:PrimePA p) (hk:p<k) : p∈pBelow k := by
  have hPrime : Peanlib.MathlibView.prime p := primePAValue p hp
  apply (filterMember pTest (List.range k) p).mpr
  exact ⟨(cleanRangeMem _ _).mpr hk,@decide_eq_true _ (Peanlib.FactorizationView.primeDecision p) hPrime⟩

theorem memSmooth {N k n:Nat} (h:n∈smoothList N k) : n≤N ∧ CleanSmooth k n := by
  have z := (filterMember (fun m=>@decide _ (smoothDec k m)) (List.range (N+1)) n).mp h
  exact ⟨Nat.le_of_lt_succ ((cleanRangeMem _ _).mp z.1), @of_decide_eq_true _ (smoothDec k n) z.2⟩

theorem maskSFUnique (law:RankUniqueLaw) (sfLaw:SFUniqueLaw) {N k n m:Nat}
    (smoothN:n∈smoothList N k) (smoothM:m∈smoothList N k)
    {a b c d:Nat} (hd:DecompBody n a b) (he:DecompBody m c d)
    (eq:bitMask (pBelow k) a=bitMask (pBelow k) c) : a=c := by
  have hda:a∣n := ⟨b*b,hd.2.2.1.symm.trans (Nat.mul_comm (b*b) a)⟩
  have hdc:c∣m := ⟨d*d,he.2.2.1.symm.trans (Nat.mul_comm (d*d) c)⟩
  have unboundedN := Peanlib.SmoothExact.unbounded.mp (memSmooth smoothN).2
  have unboundedM := Peanlib.SmoothExact.unbounded.mp (memSmooth smoothM).2
  have memN : ∀ p, PrimePA p → DvdGraphPA p a → p∈pBelow k := fun p hp dv =>
    primeListMember p k hp (unboundedN p (primePAValue p hp) (dvdComposes ((nDvdIff _ _).mp dv) hda))
  have memM : ∀ p, PrimePA p → DvdGraphPA p c → p∈pBelow k := fun p hp dv =>
    primeListMember p k hp (unboundedM p (primePAValue p hp) (dvdComposes ((nDvdIff _ _).mp dv) hdc))
  apply sfLaw a c ((nLtIff _ _).mpr hd.1) ((nLtIff _ _).mpr he.1)
  · exact fun x dv=>hd.2.2.2 x ((nDvdIff _ _).mp dv)
  · exact fun x dv=>he.2.2.2 x ((nDvdIff _ _).mp dv)
  · exact fun p hp dv=>(nDvdIff _ _).mpr ((maskMember law _ eq p (memN p hp dv)).mp ((nDvdIff _ _).mp dv))
  · exact fun p hp dv=>(nDvdIff _ _).mpr ((maskMember law _ eq p (memM p hp dv)).mpr ((nDvdIff _ _).mp dv))

theorem rootWitnessBound (law:RootLaw) {N n a b:Nat} (hn:n≤N) (h:DecompBody n a b) : b≤N.sqrt := by
  have root := MinFacRoot.rootCorrect N
  exact (nLeIff _ _).mp (law _ _ _ _ _ ((nLtIff _ _).mpr h.1) h.2.2.1
    ((nLeIff _ _).mpr hn) (fun no=>no ((nLeIff _ _).mpr root.1) ((nLtIff _ _).mpr root.2)))

theorem rangeNodup (a n:Nat) : (List.range' a n).Nodup := by
  induction n generalizing a with
  | zero=>exact .nil
  | succ n ih=>
    change (a::List.range' (a+1) n).Nodup
    exact List.Pairwise.cons (fun b hb=>Nat.ne_of_lt ((divisorRangeMem (a+1) n b).mp hb).1) (ih (a+1))

theorem filterNodup (f:Nat→Bool) (l:List Nat) (hn:l.Nodup) : (l.filter f).Nodup := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    cases hn with
    | cons h ht=>
      by_cases z:f a=true
      · rw [List.filter_cons_of_pos z]
        exact List.Pairwise.cons (fun b hb=>h b ((filterMember f l b).mp hb).1) (ih ht)
      · rw [List.filter_cons_of_neg z]
        exact ih ht

theorem smoothNodup (N k:Nat) : (smoothList N k).Nodup := by
  unfold smoothList
  apply filterNodup
  exact Eq.mpr (congrArg List.Nodup (cleanRangeRange' (N+1))) (rangeNodup 0 (N+1))

theorem readInj (l:List Nat) (hn:l.Nodup) (i j:Nat) (hi:i<l.length) (hj:j<l.length)
    (eq:readNat l i=readNat l j) : i=j := by
  induction l generalizing i j with
  | nil=>exact (Nat.not_lt_zero _ hi).elim
  | cons a l ih=>
    cases hn with
    | cons h ht=>
      cases i with
      | zero=>
        cases j with
        | zero=>rfl
        | succ j=>exact (h _ (readNatMem l j (Nat.lt_of_succ_lt_succ hj)) eq).elim
      | succ i=>
        cases j with
        | zero=>exact (h _ (readNatMem l i (Nat.lt_of_succ_lt_succ hi)) eq.symm).elim
        | succ j=>exact congrArg Nat.succ (ih ht i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) eq)

theorem predLtOfPosLe {b N:Nat} (h:0<b) (hb:b≤N) : b.pred<N := by
  cases b with
  | zero=>exact (Nat.not_lt_zero 0 h).elim
  | succ b=>exact hb

theorem eqOfPred {a b:Nat} (aPos:0<a) (bPos:0<b) (h:a.pred=b.pred) : a=b := by
  cases a with
  | zero=>exact (Nat.not_lt_zero 0 aPos).elim
  | succ a=>
    cases b with
    | zero=>exact (Nat.not_lt_zero 0 bPos).elim
    | succ b=>exact congrArg Nat.succ h

abbrev SmoothIdx (N k:Nat) := Fin (smoothList N k).length
def entry (N k:Nat) (i:SmoothIdx N k) : Nat := readNat (smoothList N k) i.val
theorem entryMem (N k:Nat) (i:SmoothIdx N k) : entry N k i∈smoothList N k :=
  readNatMem _ _ i.isLt

def chosen (law:DecompLaw) (N k:Nat) (i:SmoothIdx N k) :
    {ab:Nat×Nat // DecompBody (entry N k i) ab.1 ab.2} :=
  DecompChoice law (entry N k i) (Nat.zero_lt_of_ne_zero (memSmooth (entryMem N k i)).2.1)

abbrev rankBound (N k:Nat) := Nat.pow 2 (pBelow k).length * N.sqrt

def encode (dec:DecompLaw) (root:RootLaw) (rank:RankBoundLaw) (N k:Nat) (i:SmoothIdx N k) :
    Fin (rankBound N k) := by
  let ab := chosen dec N k i
  let a := ab.val.1
  let b := ab.val.2
  exact ⟨bitMask (pBelow k) a * N.sqrt + b.pred,
    (nLtIff _ _).mp (rank _ _ _ _
      ((nLtIff _ _).mpr (maskBound rank _ _))
      ((nLtIff _ _).mpr (predLtOfPosLe ab.property.2.1 (rootWitnessBound root (memSmooth (entryMem N k i)).1 ab.property))))⟩

theorem encodeInject (dec:DecompLaw) (root:RootLaw) (rank:RankBoundLaw) (uniq:RankUniqueLaw) (sf:SFUniqueLaw)
    (N k:Nat) : Function.Injective (encode dec root rank N k) := by
  intro i j h
  let a := chosen dec N k i
  let b := chosen dec N k j
  have hiBound := predLtOfPosLe a.property.2.1 (rootWitnessBound root (memSmooth (entryMem N k i)).1 a.property)
  have hjBound := predLtOfPosLe b.property.2.1 (rootWitnessBound root (memSmooth (entryMem N k j)).1 b.property)
  have rankEq : bitMask (pBelow k) a.val.1 * N.sqrt + a.val.2.pred =
      bitMask (pBelow k) b.val.1 * N.sqrt + b.val.2.pred := congrArg Fin.val h
  have parts := uniq _ _ _ _ _ ((nLtIff _ _).mpr hiBound) ((nLtIff _ _).mpr hjBound) rankEq
  have maskEq : bitMask (pBelow k) a.val.1 = bitMask (pBelow k) b.val.1 :=
    Decidable.byContradiction (fun no=>parts (fun x _=>no x))
  have predEq : a.val.2.pred=b.val.2.pred := Decidable.byContradiction (fun no=>parts (fun _ x=>no x))
  have aEq := maskSFUnique uniq sf (entryMem N k i) (entryMem N k j) a.property b.property maskEq
  have bEq := eqOfPred a.property.2.1 b.property.2.1 predEq
  have enEq : entry N k i = entry N k j :=
    a.property.2.2.1.symm.trans ((congrArg₂ (fun b a:Nat=>b*b*a) bEq aEq).trans b.property.2.2.1)
  exact Fin.eq_of_val_eq (readInj _ (smoothNodup N k) _ _ i.isLt j.isLt enEq)

abbrev MapsInto (a b n m:Nat) := ∀ i x:Nat, NLt i n → Cell a b i x → NLt x m
abbrev Inj (a b n:Nat) := ∀ i j x:Nat, NLt i n → NLt j n → Cell a b i x → Cell a b j x → i=j
abbrev InjectionLaw := ∀ m n a b : Nat, MapsInto a b n m → Inj a b n → NLe n m

def extend {n m:Nat} (f:Fin n→Fin m) (i:Nat) : Nat := if h:i<n then (f ⟨i,h⟩).val else 0

theorem tableEntry {m n a b:Nat} (f:Fin n→Fin m) (t:Table a b n (extend f)) (i:Nat) (hi:i<n) :
    Cell a b i (f ⟨i,hi⟩).val := by
  have h := t i ((nLtIff i n).mpr hi)
  have e : extend f i=(f ⟨i,hi⟩).val := dif_pos hi
  exact Eq.mp (congrArg (Cell a b i) e) h

theorem mapCode {m n a b:Nat} (f:Fin n→Fin m) (t:Table a b n (extend f)) : MapsInto a b n m := by
  intro i x hi hx
  have h := (nLtIff i n).mp hi
  have e := cellUnique hx (tableEntry f t i h)
  exact (nLtIff x m).mpr (Eq.mpr (congrArg (fun z:Nat=>z<m) e) (f ⟨i,h⟩).isLt)

theorem injCode {m n a b:Nat} (f:Fin n→Fin m) (t:Table a b n (extend f)) (hf:Function.Injective f) : Inj a b n := by
  intro i j x hi hj hx hy
  have hi' := (nLtIff i n).mp hi
  have hj' := (nLtIff j n).mp hj
  have e1 := cellUnique hx (tableEntry f t i hi')
  have e2 := cellUnique hy (tableEntry f t j hj')
  exact congrArg Fin.val (hf (Fin.eq_of_val_eq (e1.symm.trans e2)))

theorem cardinalityPA (app:AppendLaw) (inj:InjectionLaw) {m n:Nat} (f:Fin n→Fin m) (hf:Function.Injective f) : n≤m := by
  apply Decidable.byContradiction
  intro no
  apply tableExists app (extend f) n
  intro a ta; apply ta; intro b t
  exact no ((nLeIff _ _).mp (inj m n a b (mapCode f t) (injCode f t hf)))

end Peanlib.SmoothCardBound
#print axioms Peanlib.SmoothCardBound.maskSFUnique
#print axioms Peanlib.SmoothCardBound.rootWitnessBound
#print axioms Peanlib.SmoothCardBound.DecompChoice



