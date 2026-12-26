import ExpansionSupport
namespace Peanlib.ArithExpansion
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ArithFactorization Peanlib.ArithLcm Peanlib.ArithPrimeFold
universe u

abbrev PartitionLaw := ∀ p r d : Nat, factorPrime p → d∣p*r → d∣r ∨ ∃ k, d=p*k ∧ k∣r
abbrev ScaleLaw := ∀ p r d : Nat, factorPrime p → d≠0 → d∣r → (p*r)/d = p*(r/d) ∧ (p*r)/(p*d)=r/d
abbrev CopQuotLaw := ∀ p r d : Nat, factorPrime p → ¬p∣r → d∣r → Nat.Coprime p d ∧ Nat.Coprime p (r/d)

theorem orderedND {l:List Nat} (h:List.Pairwise (·<·) l) : l.Nodup := by
  induction h with
  | nil=>exact .nil
  | cons rel tail ih=>
    apply List.Pairwise.cons
    · intro b hb;exact Nat.ne_of_lt (rel b hb)
    · exact ih

theorem divNodup (n:Nat) : (divList n).Nodup := orderedND (divOrdered n)

theorem dvdBounds {n d : Nat} (hn:n≠0) (_hd:0<d) (dvd : d∣n) : d≤n := by
  obtain ⟨k,e⟩ := dvd
  have hk : k≠0 := fun h=>hn (e.trans (h ▸ Nat.mul_zero d))
  have h : d*1≤d*k := Nat.mul_le_mul_left d (Nat.pos_of_ne_zero hk)
  exact Eq.mp (congrArg (d≤·) e.symm) (Eq.mp (congrArg (·≤d*k) (Nat.mul_one d)) h)

theorem divIntro {n d : Nat} (hn:n≠0) (hd:0<d) (dvd : d∣n) : d∈divList n :=
  (divMem n d).mpr ⟨hd,dvdBounds hn hd dvd,dvd⟩

theorem dvdRightMul {p r d : Nat} (h:d∣r) : d∣p*r := by
  obtain ⟨k,e⟩ := h
  exact ⟨p*k,(congrArg (p*·) e).trans (Peanlib.Compare.mulSwap p d k)⟩


theorem dvdScale {p r d : Nat} (h:d∣r) : p*d∣p*r := by
  obtain ⟨k,e⟩ := h
  exact ⟨k,(congrArg (p*·) e).trans (Peanlib.ScopeListSum.mulAssoc p d k).symm⟩

theorem mapMemNat {w:Nat→Nat} {l:List Nat} {x:Nat} (h:x∈l.map w) : ∃ d,d∈l ∧ w d=x := by
  induction l with
  | nil=>nomatch h
  | cons a l ih=>
    cases h with
    | head=>exact ⟨a,.head _,rfl⟩
    | tail _ h=>obtain ⟨d,hm,e⟩:=ih h;exact ⟨d,.tail _ hm,e⟩

theorem mapMemPut (w:Nat→Nat) {l:List Nat} {d:Nat} (h:d∈l) : w d∈l.map w := by
  induction h with
  | head => exact .head _
  | tail _ h ih=>exact .tail _ ih

theorem mapNodupCF {w:Nat→Nat} (inj:∀ a b,w a=w b→a=b) {l:List Nat} (nd:l.Nodup) : (l.map w).Nodup := by
  induction nd with
  | nil=>exact .nil
  | cons rel tail ih=>
    apply List.Pairwise.cons
    · intro b hm eq
      obtain ⟨d,h,e⟩:=mapMemNat hm
      exact rel d h (inj _ _ (eq.trans e.symm))
    · exact ih

theorem primeDivDisjoint (p r:Nat) (no:¬p∣r) : ∀ d∈divList r,d∉(divList r).map (p*·) := by
  intro d hd hb
  obtain ⟨k,hk,e⟩:=mapMemNat hb
  have hp : p∣d := ⟨k,e.symm⟩
  exact no (dvdTransCF hp ((divMem r d).mp hd).2.2)

theorem partitionMem (part:PartitionLaw) (p r d:Nat) (hp:factorPrime p) (hr:r≠0) :
    d∈divList (p*r) ↔ d∈divList r ++ (divList r).map (p*·) := by
  have pp : 0<p:=Nat.lt_trans Nat.zero_lt_one (factorPrimeLower p hp)
  have pr : p*r≠0:=Nat.ne_of_gt (Nat.mul_pos pp (Nat.pos_of_ne_zero hr))
  constructor
  · intro hm
    have h:=(divMem _ _).mp hm
    cases part p r d hp h.2.2 with
    | inl h1=>exact appendMemCF.mpr (.inl (divIntro hr h.1 h1))
    | inr h2=>
      obtain ⟨k,e,hk⟩:=h2
      have kn : 0<k:=Nat.pos_of_ne_zero (fun z=>Nat.ne_of_gt h.1 (e.trans (z ▸ Nat.mul_zero p)))
      exact appendMemCF.mpr (.inr (e ▸ mapMemPut (p*·) (divIntro hr kn hk)))
  · intro hm
    cases appendMemCF.mp hm with
    | inl h=>
      have e:=(divMem r d).mp h
      exact divIntro pr e.1 (dvdRightMul (p:=p) e.2.2)
    | inr h=>
      obtain ⟨k,hk,e⟩:=mapMemNat h
      have m:=(divMem r k).mp hk
      exact e ▸ divIntro pr (Nat.mul_pos pp m.1) (dvdScale (p:=p) m.2.2)

theorem memNDPerm (l r:List Nat) (ndL:l.Nodup) (ndR:r.Nodup) (iffMem:∀ d,d∈l↔d∈r) : l.Perm r := by
  apply permCountComplete
  intro p
  let _ : Decidable (p∈l) := factorsMemDec p l
  by_cases hm:p∈l
  · have hl:=Nat.le_antisymm (cleanNodupCounts l ndL p) (permCountPos hm)
    have hr:=Nat.le_antisymm (cleanNodupCounts r ndR p) (permCountPos ((iffMem p).mp hm))
    exact hl.trans hr.symm
  · exact (permCountZero _ _ hm).trans (permCountZero _ _ (fun h=>hm ((iffMem p).mpr h))).symm

theorem divPartition (part:PartitionLaw) (p r:Nat) (hp:factorPrime p) (hr:r≠0) (no:¬p∣r) :
    (divList (p*r)).Perm (divList r ++ (divList r).map (p*·)) :=
  memNDPerm _ _ (divNodup _) (ndAppend (divNodup _) (mapNodupCF (w:=fun a=>p*a) (fun _ _ h=>Peanlib.Compare.mulCancel (Nat.lt_trans Nat.zero_lt_one (factorPrimeLower p hp)) h) (divNodup _)) (primeDivDisjoint p r no))
    (fun d=>partitionMem part p r d hp hr)

theorem sumPerm {R:Type u} [AddCommMonoid R] (f:Nat→R) {l r:List Nat} (h:l.Perm r) : foldS f l=foldS f r := by
  induction h with
  | nil=>rfl
  | cons a h ih=>exact congrArg (f a + ·) ih
  | swap a b l=>exact (add_assoc _ _ _).symm.trans ((congrArg (·+foldS f l) (add_comm _ _)).trans (add_assoc _ _ _))
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2

theorem sumAppend {R:Type u} [AddCommMonoid R] (f:Nat→R) (l r:List Nat) : foldS f (l++r)=foldS f l+foldS f r := by
  induction l with
  | nil=>exact (zero_add _).symm
  | cons a l ih=>
    change f a+foldS f (l++r)=(f a+foldS f l)+foldS f r
    exact (congrArg (f a + ·) ih).trans (add_assoc _ _ _).symm

theorem sumMap {R:Type u} [AddCommMonoid R] (f:Nat→R) (w:Nat→Nat) (l:List Nat) : foldS f (l.map w)=foldS (fun d=>f (w d)) l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (f (w a)+·) ih

theorem sumCongr {R:Type u} [AddCommMonoid R] (f g:Nat→R) (l:List Nat) (h:∀ d∈l,f d=g d) : foldS f l=foldS g l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change f a+foldS f l=g a+foldS g l
    rw [h a (.head _),ih (fun d hd=>h d (.tail _ hd))]

theorem sumMul {R:Type u} [Semiring R] (k:R) (f:Nat→R) (l:List Nat) : foldS (fun d=>k*f d) l=k*foldS f l := by
  induction l with
  | nil=>exact (mul_zero _).symm
  | cons a l ih=>
    change k*f a+foldS (fun d=>k*f d) l=k*(f a+foldS f l)
    rw [ih,mul_add]

def convCF {R:Type u} [Semiring R] (f g:Nat→R) (n:Nat) := foldS (fun d=>f d*g (n/d)) (divList n)

theorem convStep (part:PartitionLaw) (scale:ScaleLaw) (cop:CopQuotLaw) {R:Type u} [CommSemiring R]
    {f g:@ZeroHom Nat R ⟨0⟩ inferInstance} (hf:MultCF f) (hg:MultCF g) (p r:Nat) (hp:factorPrime p) (hr:r≠0) (no:¬p∣r) :
    convCF f.toFun g.toFun (p*r)=(f.toFun p+g.toFun p)*convCF f.toFun g.toFun r := by
  let w := fun d=>f.toFun d*g.toFun ((p*r)/d)
  let v := fun d=>f.toFun d*g.toFun (r/d)
  let l := divList r
  have left : foldS w l=g.toFun p*foldS v l := by
    apply Eq.trans _ (sumMul (g.toFun p) v l)
    apply sumCongr
    intro d hd
    have e:=(divMem _ _).mp hd
    have q:=scale p r d hp (Nat.ne_of_gt e.1) e.2.2
    have hc:=cop p r d hp no e.2.2
    change f.toFun d*g.toFun ((p*r)/d)=g.toFun p*(f.toFun d*g.toFun (r/d))
    rw [q.1,hg.2 hc.2]
    exact (mul_assoc _ _ _).symm.trans ((congrArg (·*g.toFun (r/d)) (mul_comm _ _)).trans (mul_assoc _ _ _))
  have right : foldS w (l.map (p*·))=f.toFun p*foldS v l := by
    rw [sumMap]
    apply Eq.trans _ (sumMul (f.toFun p) v l)
    apply sumCongr
    intro d hd
    have e:=(divMem _ _).mp hd
    have q:=scale p r d hp (Nat.ne_of_gt e.1) e.2.2
    have hc:=cop p r d hp no e.2.2
    change f.toFun (p*d)*g.toFun ((p*r)/(p*d))=f.toFun p*(f.toFun d*g.toFun (r/d))
    rw [q.2,hf.2 hc.1,mul_assoc]
  change foldS w (divList (p*r))=(f.toFun p+g.toFun p)*foldS v l
  rw [sumPerm w (divPartition part p r hp hr no),sumAppend,left,right,add_mul,add_comm]

abbrev DC := Peanlib.Compare.nDvd
abbrev QC := Peanlib.Compare.nQuot
abbrev CC (a b:Nat) := ∀ d,DC d a→DC d b→d=1
abbrev RawPart := ∀ p r d:Nat,PrimePA p→DC d (p*r)→(DC d r→False)→NEx (fun k=>NPair (d=p*k) (DC k r))
abbrev RawQuot := ∀ n d q:Nat,QC n d q→NPair (DC d n→d*q=n) (d*q=n→DC d n)
abbrev RawScale := ∀ p r d q u v:Nat,PrimePA p→d≠0→DC d r→QC r d q→QC (p*r) d u→QC (p*r) (p*d) v→NPair (u=p*q) (v=q)
abbrev RawCop := ∀ p r d q:Nat,PrimePA p→(DC p r→False)→DC d r→QC r d q→NPair (CC p d) (CC p q)

theorem certPartRaw : RawPart := by
  intro p r d hp hd no reject
  exact PriorProjection.exportedNegative (fun _ all=>all (fun part _=>part p r d hp hd no reject))

theorem certQuotRaw : RawQuot := by
  intro n d q h reject
  exact PriorProjection.exportedNegative (fun _ all=>all (fun _ rest=>rest (fun law _=>law n d q h reject)))

theorem certScaleRaw : RawScale := by
  intro p r d q u v hp hd dvd qr qu qv reject
  exact PriorProjection.exportedNegative (fun _ all=>all (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law p r d q u v hp hd dvd qr qu qv reject))))

theorem certCopRaw : RawCop := by
  intro p r d q hp no dvd qr reject
  exact PriorProjection.exportedNegative (fun _ all=>all (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>law p r d q hp no dvd qr reject))))

theorem certQuot : QuotLaw := by
  intro n d
  exact (Peanlib.Compare.nBiIff (Peanlib.Compare.nDvdIff _ _) Iff.rfl).mp (certQuotRaw n d (n/d) ((Peanlib.Compare.ndivIff _ _ _).mpr rfl))

theorem certPartition : PartitionLaw := by
  intro p r d hp hd
  let _ : Decidable (d∣r) := dvdDecisionCF d r
  by_cases h:d∣r
  · exact .inl h
  have raw := certPartRaw p r d (primePAFromValue p hp) ((Peanlib.Compare.nDvdIff _ _).mpr hd) (fun e=>h ((Peanlib.Compare.nDvdIff _ _).mp e))
  have pd : p∣d := (Peanlib.Compare.nDvdIff _ _).mp (fun reject=>raw (fun k pair=>pair (fun e _=>reject k e.symm)))
  have eq0 : p*(d/p)=d := (certQuot d p).mp pd
  have kr : d/p∣r := (Peanlib.Compare.nDvdIff _ _).mp (fun reject=>raw (fun k pair=>pair (fun e dvd=>
    (Eq.mpr (congrArg (fun t=>DC t r) (Peanlib.Compare.mulCancel (Nat.lt_trans Nat.zero_lt_one (factorPrimeLower p hp)) (eq0.trans e))) dvd) reject)))
  exact .inr ⟨d/p,eq0.symm,kr⟩

theorem certScale : ScaleLaw := by
  intro p r d hp hd dvd
  have raw := certScaleRaw p r d (r/d) ((p*r)/d) ((p*r)/(p*d)) (primePAFromValue p hp) hd ((Peanlib.Compare.nDvdIff _ _).mpr dvd)
    ((Peanlib.Compare.ndivIff _ _ _).mpr rfl) ((Peanlib.Compare.ndivIff _ _ _).mpr rfl) ((Peanlib.Compare.ndivIff _ _ _).mpr rfl)
  exact (Peanlib.Compare.nAndIff Iff.rfl Iff.rfl).mp raw

theorem certCopQuot : CopQuotLaw := by
  intro p r d hp no dvd
  have raw := certCopRaw p r d (r/d) (primePAFromValue p hp) (fun h=>no ((Peanlib.Compare.nDvdIff _ _).mp h)) ((Peanlib.Compare.nDvdIff _ _).mpr dvd) ((Peanlib.Compare.ndivIff _ _ _).mpr rfl)
  exact (Peanlib.Compare.nAndIff (Peanlib.Compare.nCoprimeIff _ _) (Peanlib.Compare.nCoprimeIff _ _)).mp raw

theorem prodPositiveCF (l:List Nat) (hp:∀ p∈l,factorPrime p) : 0<prodNat l := by
  induction l with
  | nil=>exact Nat.zero_lt_one
  | cons a l ih=>exact Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one (factorPrimeLower a (hp a (.head _)))) (ih (fun p hm=>hp p (.tail _ hm)))

theorem noPrimeDvdProd {p:Nat} {l:List Nat} (hp:factorPrime p) (allp:∀ a∈l,factorPrime a) (no:p∉l) : ¬p∣prodNat l := by
  intro hd
  apply OldProjection.exportedNegative
  intro app rest
  apply rest
  intro product rest
  apply rest
  intro member rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro leastPrime rest
  apply rest
  intro occurs rest
  apply rest
  intro cancel rest
  apply rest
  intro total rest
  apply rest
  intro unique rest
  apply rest
  intro next sorted
  exact no (primeProductOccurrenceValue app occurs l p hp hd allp)

theorem convPrimeBlocks {R:Type u} [CommSemiring R] {f g:@ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf:MultCF f) (hg:MultCF g) (l:List Nat) (allp:∀ p∈l,factorPrime p) (nd:l.Nodup) :
    convCF f.toFun g.toFun (prodNat l)=foldCF (fun p=>f.toFun p+g.toFun p) l := by
  induction l with
  | nil=>
    change f.toFun 1*g.toFun 1+0=1
    rw [hf.1,hg.1,one_mul,add_zero]
  | cons p l ih=>
    have hpp:=allp p (.head _)
    have tail : ∀ a∈l,factorPrime a:=fun a h=>allp a (.tail _ h)
    have no := noPrimeDvdProd hpp tail (ndPair nd).1
    change convCF f.toFun g.toFun (p*prodNat l)=(f.toFun p+g.toFun p)*foldCF (fun p=>f.toFun p+g.toFun p) l
    exact (convStep certPartition certScale certCopQuot hf hg p (prodNat l) hpp (Nat.ne_of_gt (prodPositiveCF l tail)) no).trans (congrArg ((f.toFun p+g.toFun p)*·) (ih tail (ndPair nd).2))

theorem squarefreeProd {n:Nat} (hn:cleanSquarefree n) : prodNat (cleanPrimeFactorsList n).dedup=n := by
  let l := (cleanPrimeFactorsList n).dedup
  have hm : l.map (fun p=>Nat.pow p (SF n p))=l.map id := factorMapNatCongr _ _ _ (fun p hp=>by
    rw [certSquarefreeExponent hn ((factorDedupMem _ _).mp hp)]
    exact Nat.one_mul p)
  exact (factorProdMapId l).symm.trans ((congrArg prodNat hm.symm).trans (digits_exact_finsupp (cleanSquarefreeNonzero hn)))

theorem exactSquarefreeExpansion {R:Type u} [CommSemiring R] {f g:@ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf:MultCF f) (hg:MultCF g) {n:Nat} (hn:cleanSquarefree n) :
    (if n=0 then 0 else foldCF (fun p=>f.toFun p+g.toFun p) (cleanPrimeFactorsList n).dedup)=
    antiS (fun a b=>f.toFun a*g.toFun b) (antiList n) := by
  rw [if_neg (cleanSquarefreeNonzero hn),antiSum certQuot]
  change foldCF (fun p=>f.toFun p+g.toFun p) (cleanPrimeFactorsList n).dedup=convCF f.toFun g.toFun n
  let l := (cleanPrimeFactorsList n).dedup
  have he := convPrimeBlocks hf hg l (fun p hp=>certPrimeMem ((factorDedupMem _ _).mp hp)) (factorDedupNodup _)
  rw [squarefreeProd hn] at he
  exact he.symm

theorem sumStep {R:Type u} [CommSemiring R] {f:@ZeroHom Nat R ⟨0⟩ inferInstance} (hf:MultCF f)
    (p r:Nat) (hp:factorPrime p) (hr:r≠0) (no:¬p∣r) :
    foldS f.toFun (divList (p*r))=(1+f.toFun p)*foldS f.toFun (divList r) := by
  let l := divList r
  have eq : foldS f.toFun (l.map (p*·))=f.toFun p*foldS f.toFun l := by
    rw [sumMap]
    apply Eq.trans _ (sumMul (f.toFun p) f.toFun l)
    apply sumCongr
    intro d hd
    exact hf.2 (certCopQuot p r d hp no ((divMem r d).mp hd).2.2).1
  rw [sumPerm f.toFun (divPartition certPartition p r hp hr no),sumAppend,eq,add_mul,one_mul]

theorem sumPrimeBlocks {R:Type u} [CommSemiring R] {f:@ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf:MultCF f) (l:List Nat) (allp:∀ p∈l,factorPrime p) (nd:l.Nodup) :
    foldS f.toFun (divList (prodNat l))=foldCF (fun p=>1+f.toFun p) l := by
  induction l with
  | nil=>
    change f.toFun 1+0=1
    rw [hf.1,add_zero]
  | cons p l ih=>
    have hpp:=allp p (.head _)
    have tail : ∀ a∈l,factorPrime a:=fun a h=>allp a (.tail _ h)
    have no := noPrimeDvdProd hpp tail (ndPair nd).1
    change foldS f.toFun (divList (p*prodNat l))=(1+f.toFun p)*foldCF (fun p=>1+f.toFun p) l
    exact (sumStep hf p (prodNat l) hpp (Nat.ne_of_gt (prodPositiveCF l tail)) no).trans (congrArg ((1+f.toFun p)*·) (ih tail (ndPair nd).2))

theorem exactSquarefreeOneAdd {R:Type u} [CommSemiring R] {f:@ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf:MultCF f) {n:Nat} (hn:cleanSquarefree n) :
    foldCF (fun p=>1+f.toFun p) (cleanPrimeFactorsList n).dedup=foldS f.toFun (divList n) := by
  let l := (cleanPrimeFactorsList n).dedup
  have he := sumPrimeBlocks hf l (fun p hp=>certPrimeMem ((factorDedupMem _ _).mp hp)) (factorDedupNodup _)
  rw [squarefreeProd hn] at he
  exact he.symm
end Peanlib.ArithExpansion
#print axioms Peanlib.ArithExpansion.convStep



#print axioms Peanlib.ArithExpansion.exactSquarefreeExpansion



#print axioms Peanlib.ArithExpansion.exactSquarefreeOneAdd

