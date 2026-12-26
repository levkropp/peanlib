import Replay
import AntidiagonalDivisorFoldExact
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.Interval
namespace Peanlib.ArithPrefix
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothCountExact Peanlib.PrimeDivisorFold Peanlib.AntidiagonalDivisorFold
universe u v

abbrev BoundLaw := ∀ n m q k:Nat, NLt 0 m→QGraphPA n m q→NPair (NLe k q→NLe (m*k) n) (NLe (m*k) n→NLe k q)

theorem certBound : BoundLaw := by
  intro n m q k hm hq reject
  exact Replay.exportedNegative (fun _ law=>law n m q k hm hq reject)

theorem boundNative (n m k:Nat) (hm:0<m) : k≤n/m ↔ m*k≤n :=
  (nBiIff (nLeIff _ _) (nLeIff _ _)).mp (certBound n m (n/m) k ((nLtIff _ _).mpr hm) (quotGraphPA n m))

def positiveRange (n:Nat) := List.range' 1 n

theorem rangeMem (n d:Nat) : d∈positiveRange n ↔ 0<d ∧ d≤n := by
  constructor
  · intro h
    have e:=(divisorRangeMem 1 n d).mp h
    exact ⟨e.1,Nat.le_of_lt_succ (Eq.mp (congrArg (d<·) (Nat.add_comm 1 n)) e.2)⟩
  · intro h
    apply (divisorRangeMem 1 n d).mpr
    exact ⟨h.1,Eq.mpr (congrArg (d<·) (Nat.add_comm 1 n)) (Nat.lt_succ_of_le h.2)⟩

theorem orderedND {l:List Nat} (h:List.Pairwise (·<·) l) : l.Nodup := by
  induction h with
  | nil=>exact .nil
  | cons rel tail ih=>
    apply List.Pairwise.cons
    · intro b hb;exact Nat.ne_of_lt (rel b hb)
    · exact ih

theorem rangeND (n:Nat) : (positiveRange n).Nodup := orderedND (rangeOrdered _ _)

theorem appMem {A:Type u} {x:A} {l r:List A} : x∈l++r↔x∈l∨x∈r := by
  induction l with
  | nil=>exact ⟨fun h=>.inr h,fun h=>h.elim (fun z=>nomatch z) id⟩
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact .inl (.head _)
      | tail _ h=>exact (ih.mp h).elim (fun z=>.inl (.tail _ z)) Or.inr
    · intro h
      cases h with
      | inr h=>exact .tail _ (ih.mpr (.inr h))
      | inl h=>cases h with | head=>exact .head _ | tail _ h=>exact .tail _ (ih.mpr (.inl h))

theorem mapMem {A:Type u} {B:Type v} {w:A→B} {l:List A} {x:B} (h:x∈l.map w) : ∃ d,d∈l ∧ w d=x := by
  induction l with
  | nil=>nomatch h
  | cons a l ih=>
    cases h with
    | head=>exact ⟨a,.head _,rfl⟩
    | tail _ h=>obtain ⟨d,hm,e⟩:=ih h;exact ⟨d,.tail _ hm,e⟩

theorem mapMemPut {A:Type u} {B:Type v} (w:A→B) {l:List A} {d:A} (h:d∈l) : w d∈l.map w := by
  induction h with
  | head=>exact .head _
  | tail _ h ih=>exact .tail _ ih

theorem flatMem {A:Type u} {B:Type v} {w:A→List B} {l:List A} {x:B} : x∈l.flatMap w ↔ ∃ a,a∈l ∧ x∈w a := by
  induction l with
  | nil=>
    constructor
    · intro h;cases h
    · intro h;obtain ⟨_,hm,_⟩:=h;cases hm
  | cons a l ih=>
    change x∈w a++l.flatMap w ↔ _
    constructor
    · intro h
      cases appMem.mp h with
      | inl h=>exact ⟨a,.head _,h⟩
      | inr h=>obtain ⟨b,hb,e⟩:=ih.mp h;exact ⟨b,.tail _ hb,e⟩
    · rintro ⟨b,hb,e⟩
      cases hb with
      | head=>exact appMem.mpr (.inl e)
      | tail _ hb=>exact appMem.mpr (.inr (ih.mpr ⟨b,hb,e⟩))

theorem ndPair {A:Type u} {a:A} {l:List A} (h:(a::l).Nodup) : a∉l ∧ l.Nodup := by
  cases h with | cons rel tail=>exact ⟨fun hm=>rel a hm rfl,tail⟩

theorem ndAppend {A:Type u} {l r:List A} (nl:l.Nodup) (nr:r.Nodup) (disj:∀ a∈l,a∉r) : (l++r).Nodup := by
  induction l with
  | nil=>exact nr
  | cons a l ih=>
    apply List.Pairwise.cons
    · intro b hm e
      cases appMem.mp hm with
      | inl h=>exact (ndPair nl).1 (e.symm ▸ h)
      | inr h=>exact disj a (.head _) (e.symm ▸ h)
    · exact ih (ndPair nl).2 (fun p hp=>disj p (.tail _ hp))

theorem ndMap {A:Type u} {B:Type v} {w:A→B} (inj:∀ a b,w a=w b→a=b) {l:List A} (nd:l.Nodup) : (l.map w).Nodup := by
  induction nd with
  | nil=>exact .nil
  | cons rel tail ih=>
    apply List.Pairwise.cons
    · intro b hm eq
      obtain ⟨d,h,e⟩:=mapMem hm
      exact rel d h (inj _ _ (eq.trans e.symm))
    · exact ih

theorem ndFlatKey {A:Type u} {B:Type v} (w:A→List B) (key:B→A) (l:List A) (nd:l.Nodup)
    (rl:∀ a∈l,(w a).Nodup) (rk:∀ a∈l,∀ p∈w a,key p=a) : (l.flatMap w).Nodup := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    change (w a++l.flatMap w).Nodup
    apply ndAppend (rl a (.head _)) (ih (ndPair nd).2 (fun b hb=>rl b (.tail _ hb)) (fun b hb=>rk b (.tail _ hb)))
    intro p hp h
    obtain ⟨b,hb,hp'⟩:=flatMem.mp h
    exact (ndPair nd).1 ((rk a (.head _) p hp).symm.trans (rk b (.tail _ hb) p hp') ▸ hb)

theorem splitND {A:Type u} {a:A} {l:List A} (nd:l.Nodup) (hm:a∈l) :
    ∃ r, l.Perm (a::r) ∧ r.Nodup ∧ a∉r ∧ ∀ p,p∈l↔p=a∨p∈r := by
  induction l with
  | nil=>nomatch hm
  | cons b l ih=>
    cases hm with
    | head=>
      refine ⟨l,List.Perm.refl _,(ndPair nd).2,(ndPair nd).1,?_⟩
      intro p
      exact ⟨fun h=>by cases h with | head=>exact .inl rfl | tail _ h=>exact .inr h,fun h=>h.elim (fun e=>e ▸ List.Mem.head l) (fun h=>.tail _ h)⟩
    | tail _ hm=>
      obtain ⟨r,perm,nr,no,mem⟩:=ih (ndPair nd).2 hm
      have bn : b∉l := (ndPair nd).1
      have ne : b≠a := fun e=>bn (e.symm ▸ hm)
      refine ⟨b::r,(List.Perm.cons b perm).trans (List.Perm.swap a b r),?_,?_,?_⟩
      · apply List.Pairwise.cons
        · intro p hp e;exact bn ((mem b).mpr (.inr (e.symm ▸ hp)))
        · exact nr
      · intro h
        cases h with | head=>exact ne rfl | tail _ h=>exact no h
      · intro p
        constructor
        · intro h
          cases h with
          | head=>exact .inr (.head _)
          | tail _ h=>exact ((mem p).mp h).elim Or.inl (fun h=>.inr (.tail _ h))
        · intro h
          cases h with
          | inl e=>exact .tail _ ((mem p).mpr (.inl e))
          | inr h=>cases h with | head=>exact .head _ | tail _ h=>exact .tail _ ((mem p).mpr (.inr h))

theorem sameNDPerm {A:Type u} (l r:List A) (nl:l.Nodup) (nr:r.Nodup) (mem:∀ p,p∈l↔p∈r) : l.Perm r := by
  induction l generalizing r with
  | nil=>
    cases r with
    | nil=>exact .nil
    | cons b r=>exact False.elim (by have h: b∈([]:List A):=(mem b).mpr (.head _);cases h)
  | cons a l ih=>
    obtain ⟨s,perm,ns,no,hm⟩:=splitND nr ((mem a).mp (.head _))
    have eq : ∀ p,p∈l↔p∈s:=by
      intro p
      constructor
      · intro h
        cases (hm p).mp ((mem p).mp (.tail _ h)) with
        | inl e=>exact False.elim ((ndPair nl).1 (e ▸ h))
        | inr h=>exact h
      · intro h
        have hu: p∈a::l := (mem p).mpr ((hm p).mpr (.inr h))
        cases hu with | head=>exact False.elim (no h) | tail _ hu=>exact hu
    exact (List.Perm.cons a (ih s (ndPair nl).2 ns eq)).trans perm.symm

abbrev Pair := Nat×Nat

theorem antiND (n:Nat) : (antiList n).Nodup := by
  rw [antiListExact certProduct]
  exact ndMap (w:=fun d=>(d,n/d)) (fun a b h=>congrArg Prod.fst h) (orderedND (divOrdered n))

theorem antiMem (n:Nat) (hn:n≠0) (p:Pair) : p∈antiList n↔0<p.1∧0<p.2∧p.1*p.2=n := by
  rw [antiListExact certProduct]
  constructor
  · intro h
    obtain ⟨a,ha,e⟩:=mapMem h
    have m:=(divMem n a).mp ha
    have q:=(quotientProduct certProduct n a).mp m.2.2
    have qpos:0<n/a:=Nat.pos_of_ne_zero (fun hz=>hn (q.symm.trans (hz ▸ Nat.mul_zero a)))
    exact e ▸ ⟨m.1,qpos,q⟩
  · rintro ⟨hp,hq,e⟩
    have hd:p.1∣n:=⟨p.2,e.symm⟩
    have le:p.1≤n:=Eq.mp (congrArg (p.1≤·) e) (Eq.mp (congrArg (·≤p.1*p.2) (Nat.mul_one p.1)) (Nat.mul_le_mul_left p.1 hq))
    have hm : p.1∈divList n := (divMem _ _).mpr ⟨hp,le,hd⟩
    have q:n/p.1=p.2:=Peanlib.Compare.mulCancel hp (((quotientProduct certProduct n p.1).mp hd).trans e.symm)
    change (p.1,p.2)∈(divList n).map (fun d=>(d,n/d))
    exact Eq.mp (congrArg (fun t=>(p.1,t)∈(divList n).map (fun d=>(d,n/d))) q) (mapMemPut (fun d=>(d,n/d)) hm)

def rowsA (N:Nat) := (positiveRange N).flatMap antiList

def rowB (N a:Nat) : List Pair := (positiveRange (N/a)).map (Prod.mk a)
def rowsB (N:Nat) := (positiveRange N).flatMap (rowB N)

theorem pairA (N:Nat) (p:Pair) : p∈rowsA N↔0<p.1∧0<p.2∧p.1*p.2≤N := by
  constructor
  · intro hm
    obtain ⟨n,hn,hp⟩:=flatMem.mp hm
    have h:=(rangeMem _ _).mp hn
    have e:=(antiMem n (Nat.ne_of_gt h.1) p).mp hp
    exact ⟨e.1,e.2.1,Eq.mpr (congrArg (·≤N) e.2.2) h.2⟩
  · rintro ⟨hp,hq,hb⟩
    have h:=Nat.mul_pos hp hq
    exact flatMem.mpr ⟨p.1*p.2,(rangeMem _ _).mpr ⟨h,hb⟩,(antiMem _ (Nat.ne_of_gt h) p).mpr ⟨hp,hq,rfl⟩⟩

theorem rowBMem (N a:Nat) (p:Pair) : p∈rowB N a↔p.1=a∧0<p.2∧p.2≤N/a := by
  constructor
  · intro hm
    obtain ⟨b,h,e⟩:=mapMem hm
    have q:=(rangeMem _ _).mp h
    exact e ▸ ⟨rfl,q⟩
  · rintro ⟨e,hb⟩
    cases p with
    | mk x y=>
      change x=a at e
      subst x
      exact mapMemPut (Prod.mk a) ((rangeMem _ _).mpr hb)

theorem pairB (N:Nat) (p:Pair) : p∈rowsB N↔0<p.1∧0<p.2∧p.1*p.2≤N := by
  constructor
  · intro hm
    obtain ⟨a,ha,hp⟩:=flatMem.mp hm
    have h:=(rangeMem _ _).mp ha
    have e:=(rowBMem N a p).mp hp
    exact ⟨Eq.mpr (congrArg (0<·) e.1) h.1,e.2.1,Eq.mpr (congrArg (fun t=>t*p.2≤N) e.1) ((boundNative N a p.2 h.1).mp e.2.2)⟩
  · rintro ⟨hp,hq,hb⟩
    have le:p.1≤N:=Nat.le_trans (Eq.mp (congrArg (·≤p.1*p.2) (Nat.mul_one p.1)) (Nat.mul_le_mul_left p.1 hq)) hb
    exact flatMem.mpr ⟨p.1,(rangeMem _ _).mpr ⟨hp,le⟩,(rowBMem _ _ _).mpr ⟨rfl,hq,(boundNative _ _ _ hp).mpr hb⟩⟩

theorem allRowsPerm (N:Nat) : (rowsA N).Perm (rowsB N) := by
  apply sameNDPerm
  · exact ndFlatKey antiList (fun p=>p.1*p.2) _ (rangeND N) (fun n _=>antiND n) (fun n hn p hp=>((antiMem n (Nat.ne_of_gt ((rangeMem _ _).mp hn).1) p).mp hp).2.2)
  · exact ndFlatKey (rowB N) Prod.fst _ (rangeND N) (fun a _=>ndMap (w:=Prod.mk a) (fun b c h=>congrArg Prod.snd h) (rangeND _)) (fun a _ p hp=>((rowBMem N a p).mp hp).1)
  · intro p;exact (pairA N p).trans (pairB N p).symm

def lsum {A:Type u} {R:Type v} [AddCommMonoid R] (w:A→R) (l:List A) : R := (l.map w).sum

theorem lsumPerm {A:Type u} {R:Type v} [AddCommMonoid R] (w:A→R) {l r:List A} (h:l.Perm r) : lsum w l=lsum w r := by
  induction h with
  | nil=>rfl
  | cons a h ih=>exact congrArg (w a+·) ih
  | swap a b l=>exact (add_assoc _ _ _).symm.trans ((congrArg (·+lsum w l) (add_comm _ _)).trans (add_assoc _ _ _))
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2

theorem lsumAppend {A:Type u} {R:Type v} [AddCommMonoid R] (w:A→R) (l r:List A) : lsum w (l++r)=lsum w l+lsum w r := by
  induction l with
  | nil=>exact (zero_add _).symm
  | cons a l ih=>
    change w a+lsum w (l++r)=(w a+lsum w l)+lsum w r
    exact (congrArg (w a+·) ih).trans (add_assoc _ _ _).symm

theorem lsumFlat {R:Type u} [AddCommMonoid R] {A B:Type v} (w:B→R) (rows:A→List B) (l:List A) :
    lsum w (l.flatMap rows)=lsum (fun a=>lsum w (rows a)) l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change lsum w (rows a++l.flatMap rows)=lsum w (rows a)+lsum (fun a=>lsum w (rows a)) l
    exact (lsumAppend w _ _).trans (congrArg (lsum w (rows a)+·) ih)

theorem lsumMap {A B:Type u} {R:Type v} [AddCommMonoid R] (w:B→R) (g:A→B) (l:List A) :
    lsum w (l.map g)=lsum (fun a=>w (g a)) l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (w (g a)+·) ih

theorem lsumCongr {A:Type u} {R:Type v} [AddCommMonoid R] (w z:A→R) (l:List A) (h:∀ a∈l,w a=z a) : lsum w l=lsum z l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change w a+lsum w l=z a+lsum z l
    rw [h a (.head _),ih (fun b hb=>h b (.tail _ hb))]

theorem lsumMul {R:Type u} [Semiring R] (k:R) (f:Nat→R) (l:List Nat) :
    lsum (fun a=>k*f a) l=k*lsum f l := by
  induction l with
  | nil=>exact (mul_zero _).symm
  | cons a l ih=>
    change k*f a+lsum (fun a=>k*f a) l=k*(f a+lsum f l)
    rw [ih,mul_add]

theorem prefixNative {R:Type u} [Semiring R] (f g:Nat→R) (N:Nat) :
    foldS (fun n=>antiS (fun a b=>f a*g b) (antiList n)) (positiveRange N)=
    foldS (fun n=>f n*foldS g (positiveRange (N/n))) (positiveRange N) := by
  let w := fun p:Pair=>f p.1*g p.2
  change lsum (fun n=>lsum w (antiList n)) (positiveRange N)=lsum (fun n=>f n*lsum g (positiveRange (N/n))) (positiveRange N)
  refine (lsumFlat w antiList _).symm.trans ((lsumPerm w (allRowsPerm N)).trans ((lsumFlat w (rowB N) _).trans ?_))
  apply lsumCongr
  intro n hn
  exact (lsumMap w (Prod.mk n) (positiveRange (N/n))).trans (lsumMul (f n) g _)

theorem exactPrefixSum {R:Type u} [Semiring R] (f g:@ZeroHom Nat R ⟨0⟩ inferInstance) (N:Nat) :
    foldS (fun n=>antiS (fun a b=>f.toFun a*g.toFun b) (antiList n)) (positiveRange N)=
    foldS (fun n=>f.toFun n*foldS g.toFun (positiveRange (N/n))) (positiveRange N) := prefixNative f.toFun g.toFun N

def zCF {R:Type u} [Semiring R] (n:Nat) : R := Nat.cast (if n=0 then 0 else 1)

theorem zetaRange {R:Type u} [Semiring R] (a k:Nat) (ha:0<a) :
    foldS (zCF (R:=R)) (List.range' a k) = Nat.cast k := by
  induction k generalizing a with
  | zero=>exact Nat.cast_zero.symm
  | succ k ih=>
    change zCF a+foldS (zCF (R:=R)) (List.range' (a+1) k)=Nat.cast (k+1)
    have he : zCF a=(1:R) := by unfold zCF;rw [if_neg (Nat.ne_of_gt ha),Nat.cast_one]
    rw [he,ih (a+1) (Nat.lt_trans ha (Nat.lt_succ_self _)),Nat.cast_succ,add_comm]

theorem exactPrefixZeta {R:Type u} [Semiring R] (f:@ZeroHom Nat R ⟨0⟩ inferInstance) (N:Nat) :
    foldS (fun n=>antiS (fun a b=>f.toFun a*zCF b) (antiList n)) (positiveRange N)=
    foldS (fun n=>f.toFun n*Nat.cast (N/n)) (positiveRange N) := by
  refine (prefixNative f.toFun (zCF (R:=R)) N).trans ?_
  apply lsumCongr
  intro n hn
  exact congrArg (f.toFun n * ·) (zetaRange (R:=R) 1 (N/n) Nat.zero_lt_one)
end Peanlib.ArithPrefix
#print axioms Peanlib.ArithPrefix.allRowsPerm


#print axioms Peanlib.ArithPrefix.exactPrefixSum
#print axioms Peanlib.ArithPrefix.exactPrefixZeta


