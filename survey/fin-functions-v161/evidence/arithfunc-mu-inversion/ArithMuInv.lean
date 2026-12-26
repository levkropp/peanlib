import ArithMuRad
namespace Peanlib.ArithMuInv
open Peanlib.ScopeListSum Peanlib.ArithFactorization Peanlib.ArithLcm Peanlib.ArithPrimeFold Peanlib.ArithExpansion Peanlib.ArithMu Peanlib.ArithMuRad
universe u v
abbrev DvdScaleLaw := ∀ n a b:Nat,a≠0→a∣n→(b∣n/a↔a*b∣n)
abbrev UnitQuotLaw := ∀ n a:Nat,a≠0→a∣n→(n/a=1↔a=n)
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



abbrev Pair := Nat×Nat

theorem antiND (n:Nat) : (antiList n).Nodup := by
  rw [antiListExact certQuot]
  exact ndMap (w:=fun d=>(d,n/d)) (fun a b h=>congrArg Prod.fst h) (divNodup _)

theorem antiMem (n:Nat) (hn:n≠0) (p:Pair) : p∈antiList n↔0<p.1∧0<p.2∧p.1*p.2=n := by
  rw [antiListExact certQuot]
  constructor
  · intro h
    obtain ⟨a,ha,e⟩:=mapMem h
    have m:=(divMem n a).mp ha
    have q:=(certQuot n a).mp m.2.2
    have qpos:0<n/a:=Nat.pos_of_ne_zero (fun hz=>hn (q.symm.trans (hz ▸ Nat.mul_zero a)))
    exact e ▸ ⟨m.1,qpos,q⟩
  · rintro ⟨hp,hq,e⟩
    have hd:p.1∣n:=⟨p.2,e.symm⟩
    have hm : p.1∈divList n := divIntro hn hp hd
    have q:n/p.1=p.2:=Peanlib.Compare.mulCancel hp (((certQuot n p.1).mp hd).trans e.symm)
    change (p.1,p.2)∈(divList n).map (fun d=>(d,n/d))
    exact Eq.mp (congrArg (fun t=>(p.1,t)∈(divList n).map (fun d=>(d,n/d))) q) (mapMemPut (fun d=>(d,n/d)) hm)

def rowA (n a:Nat) : List Pair := (divList (n/a)).map (Prod.mk a)
def rowB (n b:Nat) : List Pair := (divList (n/b)).map (fun a=>(a,b))
def rowsA (n:Nat) := (divList n).flatMap (rowA n)
def rowsB (n:Nat) := (divList n).flatMap (rowB n)
def rowsC (n:Nat) := (divList n).flatMap antiList

theorem rowAMem (n a:Nat) (p:Pair) : p∈rowA n a ↔ p.1=a∧p.2∈divList (n/a) := by
  constructor
  · intro hm;obtain ⟨b,h,e⟩:=mapMem hm;exact e ▸ ⟨rfl,h⟩
  · rintro ⟨e,h⟩;cases p with | mk x y=>change x=a at e;subst x;exact mapMemPut (Prod.mk a) h

theorem rowBMem (n b:Nat) (p:Pair) : p∈rowB n b ↔ p.2=b∧p.1∈divList (n/b) := by
  constructor
  · intro hm;obtain ⟨a,h,e⟩:=mapMem hm;exact e ▸ ⟨rfl,h⟩
  · rintro ⟨e,h⟩;cases p with | mk x y=>change y=b at e;subst y;exact mapMemPut (fun a=>(a,b)) h

theorem divQuotPos {n a:Nat} (hn:n≠0) (hd:a∣n) : 0<n/a := by
  have e:=(certQuot n a).mp hd
  exact Nat.pos_of_ne_zero (fun h=>hn (e.symm.trans (h ▸ Nat.mul_zero a)))

theorem pairA (scale:DvdScaleLaw) (n:Nat) (hn:n≠0) (p:Pair) : p∈rowsA n ↔ 0<p.1∧0<p.2∧p.1*p.2∣n := by
  constructor
  · intro hm;obtain ⟨a,ha,hp⟩:=flatMem.mp hm
    have h:=(divMem _ _).mp ha
    have e:=(rowAMem n a p).mp hp
    have hd:=(divMem _ _).mp e.2
    exact ⟨Eq.mpr (congrArg (0<·) e.1) h.1,hd.1,Eq.mpr (congrArg (fun t=>t*p.2∣n) e.1) ((scale n a p.2 (Nat.ne_of_gt h.1) h.2.2).mp hd.2.2)⟩
  · rintro ⟨hp,hq,hd⟩
    have hda : p.1∣n:=dvdTransCF ⟨p.2,rfl⟩ hd
    have hdb := (scale n p.1 p.2 (Nat.ne_of_gt hp) hda).mpr hd
    exact flatMem.mpr ⟨p.1,divIntro hn hp hda,(rowAMem _ _ _).mpr ⟨rfl,divIntro (Nat.ne_of_gt (divQuotPos hn hda)) hq hdb⟩⟩

theorem pairB (scale:DvdScaleLaw) (n:Nat) (hn:n≠0) (p:Pair) : p∈rowsB n ↔ 0<p.1∧0<p.2∧p.1*p.2∣n := by
  constructor
  · intro hm;obtain ⟨b,hb,hp⟩:=flatMem.mp hm
    have h:=(divMem _ _).mp hb
    have e:=(rowBMem n b p).mp hp
    have hd:=(divMem _ _).mp e.2
    have e0 : p.2*p.1∣n:=Eq.mpr (congrArg (fun t=>t*p.1∣n) e.1) ((scale n b p.1 (Nat.ne_of_gt h.1) h.2.2).mp hd.2.2)
    exact ⟨hd.1,Eq.mpr (congrArg (0<·) e.1) h.1,(Nat.mul_comm p.2 p.1) ▸ e0⟩
  · rintro ⟨hp,hq,hd⟩
    have hdb : p.2∣n:=dvdTransCF ⟨p.1,Nat.mul_comm _ _⟩ hd
    have hda := (scale n p.2 p.1 (Nat.ne_of_gt hq) hdb).mpr ((Nat.mul_comm p.1 p.2) ▸ hd)
    exact flatMem.mpr ⟨p.2,divIntro hn hq hdb,(rowBMem _ _ _).mpr ⟨rfl,divIntro (Nat.ne_of_gt (divQuotPos hn hdb)) hp hda⟩⟩

theorem pairC (n:Nat) (hn:n≠0) (p:Pair) : p∈rowsC n ↔ 0<p.1∧0<p.2∧p.1*p.2∣n := by
  constructor
  · intro hm;obtain ⟨d,hd,hp⟩:=flatMem.mp hm
    have h:=(divMem _ _).mp hd
    have e:=(antiMem d (Nat.ne_of_gt h.1) p).mp hp
    exact ⟨e.1,e.2.1,e.2.2 ▸ h.2.2⟩
  · rintro ⟨hp,hq,hd⟩
    have h:=Nat.mul_pos hp hq
    exact flatMem.mpr ⟨p.1*p.2,divIntro hn h hd,(antiMem _ (Nat.ne_of_gt h) p).mpr ⟨hp,hq,rfl⟩⟩

theorem ndA (n:Nat) : (rowsA n).Nodup :=
  ndFlatKey (rowA n) Prod.fst _ (divNodup n) (fun a _=>ndMap (w:=Prod.mk a) (fun _ _ h=>congrArg Prod.snd h) (divNodup _)) (fun a _ p hp=>((rowAMem n a p).mp hp).1)

theorem ndB (n:Nat) : (rowsB n).Nodup :=
  ndFlatKey (rowB n) Prod.snd _ (divNodup n) (fun b _=>ndMap (w:=fun a=>(a,b)) (fun _ _ h=>congrArg Prod.fst h) (divNodup _)) (fun b _ p hp=>((rowBMem n b p).mp hp).1)

theorem ndC (n:Nat) : (rowsC n).Nodup :=
  ndFlatKey antiList (fun p=>p.1*p.2) _ (divNodup n) (fun d _=>antiND d) (fun d hd p hp=>((antiMem d (Nat.ne_of_gt ((divMem n d).mp hd).1) p).mp hp).2.2)

theorem permAB (scale:DvdScaleLaw) (n:Nat) (hn:n≠0) : (rowsA n).Perm (rowsB n) :=
  sameNDPerm _ _ (ndA n) (ndB n) (fun p=>(pairA scale n hn p).trans (pairB scale n hn p).symm)

theorem permCB (scale:DvdScaleLaw) (n:Nat) (hn:n≠0) : (rowsC n).Perm (rowsB n) :=
  sameNDPerm _ _ (ndC n) (ndB n) (fun p=>(pairC n hn p).trans (pairB scale n hn p).symm)

local instance (priority:=10000) cleanGroupZero (R:Type u) [AddCommGroup R] : Zero R := (subNegCF (R:=R)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanGroupNeg (R:Type u) [AddCommGroup R] : Neg R := (subNegCF (R:=R)).toNeg

theorem actOnZero {R:Type u} [AddCommGroup R] (a:Int) (h:a=Int.ofNat 0∨a=Int.ofNat 1∨a=Int.negSucc 0) : actCF a (0:R)=0 := by
  rcases h with rfl|rfl|rfl
  · change actCF 0 (0:R)=0;exact actZero _
  · change actCF 1 (0:R)=0;exact actOne _
  · rw [actNegOne,gNegZero]

theorem actSum {R:Type u} [AddCommGroup R] (a:Int) (h:a=Int.ofNat 0∨a=Int.ofNat 1∨a=Int.negSucc 0) (f:Nat→R) (l:List Nat) :
    actCF a (foldS f l)=foldS (fun d=>actCF a (f d)) l := by
  induction l with
  | nil=>exact actOnZero a h
  | cons b l ih=>change actCF a (f b+foldS f l)=actCF a (f b)+foldS (fun d=>actCF a (f d)) l;rw [actAddSmall a h,ih]

def S {R:Type u} [AddCommGroup R] (f:Nat→R) (n:Nat) := foldS f (divList n)
def M {R:Type u} [AddCommGroup R] (f:Nat→R) (n:Nat) := antiS (fun a b=>actCF (mu a) (f b)) (antiList n)

theorem deltaSum (unit:UnitQuotLaw) {R:Type u} [AddCommGroup R] (f:Nat→R) (n:Nat) (hn:0<n) :
    foldS (fun d=>if n/d=1 then f d else 0) (divList n)=f n := by
  let w:=fun d=>if n/d=1 then f d else 0
  have dn : n∈divList n:=divIntro (Nat.ne_of_gt hn) hn ⟨1,(Nat.mul_one _).symm⟩
  have nd : ([n]:List Nat).Nodup:=by
    apply List.Pairwise.cons
    · intro _ h;cases h
    · exact .nil
  have h:=sumIncludeZero w [n] (divList n) nd (divNodup n) (fun d hd=>by cases hd with | head=>exact dn | tail _ h=>nomatch h) (fun d hd no=>by
    have e:=(divMem n d).mp hd
    have ne:n/d≠1:=fun he=>no ((unit n d (Nat.ne_of_gt e.1) e.2.2).mp he ▸ List.Mem.head [])
    exact if_neg ne)
  change foldS w (divList n)=f n
  refine h.trans ?_
  change (if n/n=1 then f n else 0)+0=f n
  rw [if_pos ((unit n n (Nat.ne_of_gt hn) ⟨1,(Nat.mul_one _).symm⟩).mpr rfl),add_zero]

theorem rowsBAct (unit:UnitQuotLaw) {R:Type u} [AddCommGroup R] (f:Nat→R) (n:Nat) (hn:0<n) :
    lsum (fun p:Pair=>actCF (mu p.1) (f p.2)) (rowsB n)=f n := by
  let w:=fun p:Pair=>actCF (mu p.1) (f p.2)
  change lsum w ((divList n).flatMap (rowB n))=f n
  refine (lsumFlat w (rowB n) _).trans ?_
  refine Eq.trans ?_ (deltaSum unit f n hn)
  apply lsumCongr
  intro d hd
  have h:=(divMem _ _).mp hd
  have q:=divQuotPos (Nat.ne_of_gt hn) h.2.2
  exact (lsumMap w (fun a=>(a,d)) (divList (n/d))).trans (sumMuAct (f d) (n/d) q)

theorem inverseMS (scale:DvdScaleLaw) (unit:UnitQuotLaw) {R:Type u} [AddCommGroup R] (f:Nat→R) (n:Nat) (hn:0<n) : M (S f) n=f n := by
  unfold M
  rw [antiSum certQuot]
  let w:=fun p:Pair=>actCF (mu p.1) (f p.2)
  have eq : foldS (fun a=>actCF (mu a) (S f (n/a))) (divList n)=lsum w (rowsA n) := by
    refine Eq.trans ?_ (lsumFlat w (rowA n) _).symm
    apply lsumCongr
    intro a ha
    exact (actSum (mu a) (certMuRange a) f (divList (n/a))).trans (lsumMap w (Prod.mk a) _).symm
  exact eq.trans ((lsumPerm w (permAB scale n (Nat.ne_of_gt hn))).trans (rowsBAct unit f n hn))

theorem inverseSM (scale:DvdScaleLaw) (unit:UnitQuotLaw) {R:Type u} [AddCommGroup R] (f:Nat→R) (n:Nat) (hn:0<n) : S (M f) n=f n := by
  let w:=fun p:Pair=>actCF (mu p.1) (f p.2)
  change lsum (fun d=>lsum w (antiList d)) (divList n)=f n
  exact (lsumFlat w antiList _).symm.trans ((lsumPerm w (permCB scale n (Nat.ne_of_gt hn))).trans (rowsBAct unit f n hn))

theorem inversionLaw (scale:DvdScaleLaw) (unit:UnitQuotLaw) {R:Type u} [AddCommGroup R] {f g:Nat→R} :
    (∀ n>0,S f n=g n)↔∀ n>0,M g n=f n := by
  constructor
  · intro h n hn
    refine Eq.trans ?_ (inverseMS scale unit f n hn)
    unfold M
    apply lsumCongr
    intro p hp
    exact congrArg (actCF (mu p.1)) (h p.2 ((antiMem n (Nat.ne_of_gt hn) p).mp hp).2.1).symm
  · intro h n hn
    refine Eq.trans ?_ (inverseSM scale unit g n hn)
    unfold S
    apply lsumCongr
    intro d hd
    exact (h d ((divMem _ _).mp hd).1).symm

theorem inversionOnLaw (scale:DvdScaleLaw) (unit:UnitQuotLaw) {R:Type u} [AddCommGroup R] {f g:Nat→R}
    (s:Nat→Prop) (hs:∀ m n,m∣n→s n→s m) :
    (∀ n>0,s n→S f n=g n)↔∀ n>0,s n→M g n=f n := by
  constructor
  · intro h n hn hsN
    refine Eq.trans ?_ (inverseMS scale unit f n hn)
    unfold M
    apply lsumCongr
    intro p hp
    have e:=(antiMem n (Nat.ne_of_gt hn) p).mp hp
    exact congrArg (actCF (mu p.1)) (h p.2 e.2.1 (hs _ n ⟨p.1,e.2.2.symm.trans (Nat.mul_comm _ _)⟩ hsN)).symm
  · intro h n hn hsN
    refine Eq.trans ?_ (inverseSM scale unit g n hn)
    unfold S
    apply lsumCongr
    intro d hd
    have e:=(divMem _ _).mp hd
    exact (h d e.1 (hs d n e.2.2 hsN)).symm

abbrev RawDvdScale := ∀ n a b q:Nat,a≠0→DC a n→QC n a q→NPair (DC b q→DC (a*b) n) (DC (a*b) n→DC b q)
abbrev RawUnitQuot := ∀ n a q:Nat,a≠0→DC a n→QC n a q→NPair (q=1→a=n) (a=n→q=1)

theorem certDvdScaleRaw : RawDvdScale := by
  intro n a b q ha hd hq reject
  exact Replay.exportedNegative (fun _ laws=>laws (fun law _=>law n a b q ha hd hq reject))

theorem certUnitQuotRaw : RawUnitQuot := by
  intro n a q ha hd hq reject
  exact Replay.exportedNegative (fun _ laws=>laws (fun _ law=>law n a q ha hd hq reject))

theorem certDvdScale : DvdScaleLaw := by
  intro n a b ha hd
  exact (Peanlib.Compare.nBiIff (Peanlib.Compare.nDvdIff _ _) (Peanlib.Compare.nDvdIff _ _)).mp
    (certDvdScaleRaw n a b (n/a) ha ((Peanlib.Compare.nDvdIff _ _).mpr hd) ((Peanlib.Compare.ndivIff _ _ _).mpr rfl))

theorem certUnitQuot : UnitQuotLaw := by
  intro n a ha hd
  exact (Peanlib.Compare.nBiIff Iff.rfl Iff.rfl).mp
    (certUnitQuotRaw n a (n/a) ha ((Peanlib.Compare.nDvdIff _ _).mpr hd) ((Peanlib.Compare.ndivIff _ _ _).mpr rfl))

theorem exactInversion {R:Type u} [AddCommGroup R] {f g:Nat→R} :
    (∀ n>0,S f n=g n)↔∀ n>0,M g n=f n := inversionLaw certDvdScale certUnitQuot

theorem exactInversionOn {R:Type u} [AddCommGroup R] {f g:Nat→R}
    (s:Nat→Prop) (hs:∀ m n,m∣n→s n→s m) :
    (∀ n>0,s n→S f n=g n)↔∀ n>0,s n→M g n=f n := inversionOnLaw certDvdScale certUnitQuot s hs

theorem exactInversionOnNoZero {R:Type u} [AddCommGroup R] {f g:Nat→R}
    (s:Nat→Prop) (hs:∀ m n,m∣n→s n→s m) (hs0:¬s 0) :
    (∀ n,s n→S f n=g n)↔∀ n,s n→M g n=f n := by
  constructor
  · intro h n hn
    have nz:n≠0:=fun e=>hs0 (e ▸ hn)
    exact (exactInversionOn s hs).mp (fun n _ hN=>h n hN) n (Nat.pos_of_ne_zero nz) hn
  · intro h n hn
    have nz:n≠0:=fun e=>hs0 (e ▸ hn)
    exact (exactInversionOn s hs).mpr (fun n _ hN=>h n hN) n (Nat.pos_of_ne_zero nz) hn

theorem castZeroNR {R:Type u} [NonAssocRing R] : ((Int.ofNat 0):R)=0 :=
  (AddGroupWithOne.intCast_ofNat 0).trans Nat.cast_zero

theorem castNegOneNR {R:Type u} [NonAssocRing R] : ((Int.negSucc 0):R)= @Neg.neg R (AddGroupWithOne.toNeg (self:=inferInstance)) (1:R) :=
  (AddGroupWithOne.intCast_negSucc 0).trans (congrArg Neg.neg Nat.cast_one)

theorem muActMul {R:Type u} [NonAssocRing R] (n:Nat) (v:R) : actCF (mu n) v=(mu n:R)*v := by
  rcases certMuRange n with h|h|h
  · rw [h]
    change actCF 0 v=((Int.ofNat 0):R)*v
    rw [actZero,castZeroNR,zero_mul]
  · rw [h,actOne,Int.cast_one,one_mul]
  · rw [h]
    change actCF (Int.negSucc 0) v=((Int.negSucc 0):R)*v
    rw [actNegOne,castNegOneNR,neg_mul,one_mul]
    rfl

def mulM {R:Type u} [NonAssocRing R] (f:Nat→R) (n:Nat) := antiS (fun a b=>(mu a:R)*f b) (antiList n)

theorem mToMul {R:Type u} [NonAssocRing R] (f:Nat→R) (n:Nat) : M f n=mulM f n := by
  unfold M mulM
  apply lsumCongr
  intro p _
  exact muActMul p.1 (f p.2)

theorem exactMulInversion {R:Type u} [NonAssocRing R] {f g:Nat→R} :
    (∀ n>0,S f n=g n)↔∀ n>0,mulM g n=f n := by
  constructor
  · intro h n hn;exact (mToMul g n).symm.trans ((exactInversion (f:=f) (g:=g)).mp h n hn)
  · intro h;exact (exactInversion (f:=f) (g:=g)).mpr (fun n hn=>(mToMul g n).trans (h n hn))

theorem exactMulInversionOn {R:Type u} [NonAssocRing R] {f g:Nat→R}
    (s:Nat→Prop) (hs:∀ m n,m∣n→s n→s m) :
    (∀ n>0,s n→S f n=g n)↔∀ n>0,s n→mulM g n=f n := by
  constructor
  · intro h n hn hN;exact (mToMul g n).symm.trans ((exactInversionOn (f:=f) (g:=g) s hs).mp h n hn hN)
  · intro h;exact (exactInversionOn (f:=f) (g:=g) s hs).mpr (fun n hn hN=>(mToMul g n).trans (h n hn hN))
end Peanlib.ArithMuInv
#print axioms Peanlib.ArithMuInv.inversionLaw
#print axioms Peanlib.ArithMuInv.inversionOnLaw


#print axioms Peanlib.ArithMuInv.exactInversion
#print axioms Peanlib.ArithMuInv.exactInversionOn
#print axioms Peanlib.ArithMuInv.exactInversionOnNoZero
#print axioms Peanlib.ArithMuInv.exactMulInversion
#print axioms Peanlib.ArithMuInv.exactMulInversionOn


