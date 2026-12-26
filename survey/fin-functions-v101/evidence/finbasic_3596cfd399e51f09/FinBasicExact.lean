import FinTupleRepeat
import ModListScalar
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinBasicExact
open Peanlib.FinTableBase
abbrev RG (n m r:Nat):=NPair (m=0  →  r=n) (NLt 0 m  →  NPair (NLt r m) (NEx fun q=>m*q+r=n))
abbrev MG (n a b:Nat):=NEx (fun u=>NEx (fun v=>a+n*u=b+n*v))
abbrev D (n a:Nat):=NEx (fun q=>n*q=a)
abbrev PosLaw:=∀ n k:Nat,NLt k n → NLt 0 n
abbrev NotLtLaw:=∀ a b:Nat,¬NLt a b → NLe b a
abbrev NotLeLaw:=∀ a b:Nat,¬NLe a b → NLt b a
abbrev SmallEqLaw:=∀ n x y:Nat,NLe n 1 → NLt x n → NLt y n → x=y
abbrev TwoPosLaw:=∀ n:Nat,NLe 2 n → NLt 0 n
abbrev TwoOneLaw:=∀ n:Nat,NLe 2 n → NLt 1 n
abbrev UniqueOneLaw:=∀ x:Nat,NLt x 2 → NLe 1 x → x=1
abbrev PredBoundLaw:=∀ n x:Nat,NLt x.succ n.succ → NLt x n
abbrev CastGrowLaw:=∀ n x:Nat,NLt x n → NLt x n.succ
abbrev GapBoundLaw:=∀ a b k:Nat,a+k=b → NLe k b
abbrev StrictGapLaw:=∀ a b k:Nat,a+k.succ=b → NLt k b
abbrev StrictGapSuccLaw:=∀ a b k:Nat,a+k.succ=b → NLe k.succ b
abbrev ModSmallLaw:=∀ n k r:Nat,RG k n r → NLt k n → r=k
abbrev ModSelfLaw:=∀ n r:Nat,RG n n r → NLt 0 n → r=0
abbrev ModZeroLaw:=∀ m r:Nat,RG 0 m r → r=0
abbrev DvdLaw:=∀ m a:Nat,NPair (MG m a 0 → D m a) (D m a → MG m a 0)
abbrev RemLaw:=∀ a m r:Nat,RG a m r → MG m r a
abbrev Cert := NPair PosLaw (NPair NotLtLaw (NPair NotLeLaw (NPair SmallEqLaw (NPair TwoPosLaw (NPair TwoOneLaw (NPair UniqueOneLaw (NPair PredBoundLaw (NPair CastGrowLaw (NPair GapBoundLaw (NPair StrictGapLaw (NPair StrictGapSuccLaw (NPair ModSmallLaw (NPair ModSelfLaw (NPair ModZeroLaw (NPair DvdLaw (RemLaw))))))))))))))))
theorem withLaws (c:Cert) (h:PosLaw  →  NotLtLaw  →  NotLeLaw  →  SmallEqLaw  →  TwoPosLaw  →  TwoOneLaw  →  UniqueOneLaw  →  PredBoundLaw  →  CastGrowLaw  →  GapBoundLaw  →  StrictGapLaw  →  StrictGapSuccLaw  →  ModSmallLaw  →  ModSelfLaw  →  ModZeroLaw  →  DvdLaw  →  RemLaw  →  False) : False := c (fun pos q=>q (fun nlt q=>q (fun nle q=>q (fun small q=>q (fun tp q=>q (fun tOne q=>q (fun one q=>q (fun pred q=>q (fun grow q=>q (fun gap q=>q (fun sg q=>q (fun sgs q=>q (fun ms q=>q (fun mself q=>q (fun mz q=>q (fun dvd rem=>h pos nlt nle small tp tOne one pred grow gap sg sgs ms mself mz dvd rem))))))))))))))))

theorem remGraph (a m:Nat) : RG a m (a%m) := by
  intro h
  apply h
  · intro e;cases e;exact Peanlib.Compare.modZero a
  · intro hp no
    have h:0<m:=(nLtIff _ _).mp hp
    apply no ((nLtIff _ _).mpr (Nat.mod_lt a h))
    intro reject
    exact reject (a/m) (Peanlib.FinTupleRepeat.splitNat h a)
theorem positive (c:Cert) {n k:Nat} (h:k<n) : 0<n :=
  (nLtIff _ _).mp (fun no=>withLaws c (fun pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>pos n k ((nLtIff _ _).mpr h) no))
theorem notLt (c:Cert) (a b:Nat) (h:¬a<b) : b≤a :=
  (nLeIff _ _).mp (fun no=>withLaws c (fun _ nlt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>nlt a b (fun x=>h ((nLtIff _ _).mp x)) no))
theorem notLe (c:Cert) (a b:Nat) (h:¬a≤b) : b<a :=
  (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ nle _ _ _ _ _ _ _ _ _ _ _ _ _ _=>nle a b (fun x=>h ((nLeIff _ _).mp x)) no))
theorem smallEq (c:Cert) {n x y:Nat} (hn:n≤1) (hx:x<n) (hy:y<n) : x=y :=
  Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ small _ _ _ _ _ _ _ _ _ _ _ _ _=>no (small n x y ((nLeIff _ _).mpr hn) ((nLtIff _ _).mpr hx) ((nLtIff _ _).mpr hy))))
theorem twoPos (c:Cert) {n:Nat} (h:2≤n) : 0<n :=
  (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ tp _ _ _ _ _ _ _ _ _ _ _ _=>tp n ((nLeIff _ _).mpr h) no))
theorem twoOne (c:Cert) {n:Nat} (h:2≤n) : 1<n :=
  (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ tOne _ _ _ _ _ _ _ _ _ _ _=>tOne n ((nLeIff _ _).mpr h) no))
theorem uniqueOne (c:Cert) {x:Nat} (hx:x<2) (hn:1≤x) : x=1 :=
  Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ one _ _ _ _ _ _ _ _ _ _=>no (one x ((nLtIff _ _).mpr hx) ((nLeIff _ _).mpr hn))))
theorem predBound (c:Cert) {n x:Nat} (h:x.succ<n.succ) : x<n :=
  (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ pred _ _ _ _ _ _ _ _ _=>pred n x ((nLtIff _ _).mpr h) no))
theorem castGrow (c:Cert) {n x:Nat} (h:x<n) : x<n.succ :=
  (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ grow _ _ _ _ _ _ _ _=>grow n x ((nLtIff _ _).mpr h) no))
theorem gapBound (c:Cert) {a b k:Nat} (h:a+k=b) : k≤b :=
  (nLeIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ gap _ _ _ _ _ _ _=>gap a b k h no))
theorem strictGap (c:Cert) {a b k:Nat} (h:a+k.succ=b) : k<b :=
  (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ sg _ _ _ _ _ _=>sg a b k h no))
theorem strictGapSucc (c:Cert) {a b k:Nat} (h:a+k.succ=b) : k.succ≤b :=
  (nLeIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ sgs _ _ _ _ _=>sgs a b k h no))
theorem modSmall (c:Cert) {n k:Nat} (h:k<n) : k%n=k :=
  Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ ms _ _ _ _=>no (ms n k _ (remGraph k n) ((nLtIff _ _).mpr h))))
theorem modSelf (c:Cert) {n:Nat} (h:0<n) : n%n=0 :=
  Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ mself _ _ _=>no (mself n _ (remGraph n n) ((nLtIff _ _).mpr h))))
theorem modZero (c:Cert) (n:Nat) : 0%n=0 :=
  Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ mz _ _=>no (mz n _ (remGraph 0 n))))
theorem modDvd (c:Cert) {n a:Nat} : MG n a 0  →  D n a := fun h no=>
  withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvd _=>dvd n a (fun fw _=>fw h no))
theorem dvdMod (c:Cert) {n a:Nat} : D n a  →  MG n a 0 := fun h no=>
  withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvd _=>dvd n a (fun _ bw=>bw h no))
theorem remMod (c:Cert) {n a r:Nat} (h:RG a n r) : MG n r a := fun no=>
  withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rem=>rem a n r h no)
abbrev CleanNZ (n:Nat) : Prop := @NeZero Nat ⟨0⟩ n
def zeroCF {n:Nat} [h:CleanNZ n] : Fin n := @Fin.ofNat n h 0
def oneCF {n:Nat} [h:CleanNZ n] : Fin n := @Fin.ofNat n h 1
def natCastCF {n:Nat} [h:CleanNZ n] (a:Nat) : Fin n := @Fin.ofNat n h a
def addCF {n:Nat} (a b:Fin n):Fin n := Fin.add a b
theorem posNZ {n:Nat} [h:CleanNZ n] : 0<n := Nat.pos_of_ne_zero h.out
theorem nzOfFin (c:Cert) {n:Nat} (i:Fin n) : CleanNZ n := ⟨fun e=>Nat.ne_of_gt (positive c i.isLt) e⟩
theorem ltOrGe (c:Cert) {n:Nat} (a b:Fin n) : a<b∨b≤a := by
  by_cases h:a<b
  · exact Or.inl h
  · exact Or.inr (notLt c a.val b.val h)
theorem leOrGt (c:Cert) {n:Nat} (a b:Fin n) : a≤b∨b<a := by
  by_cases h:a≤b
  · exact Or.inl h
  · exact Or.inr (notLe c a.val b.val h)
theorem zeroVal (c:Cert) (n:Nat) [CleanNZ n] : (zeroCF : Fin n).val=0 := modZero c n
theorem oneVal (c:Cert) {n:Nat} [CleanNZ n] (h:1<n) : (oneCF : Fin n).val=1 := modSmall c h
theorem mkZero (c:Cert) (n:Nat) [CleanNZ n] : (⟨0,posNZ⟩:Fin n)=zeroCF := Fin.eq_of_val_eq (zeroVal c n).symm
theorem posIffNeZero (c:Cert) {n:Nat} [CleanNZ n] (a:Fin n) : zeroCF<a↔a≠zeroCF := by
  constructor
  · intro h e;exact Nat.lt_irrefl a.val (e ▸ h)
  · intro h;change (zeroCF : Fin n).val<a.val
    rw [zeroVal c n]
    exact notLe c a.val 0 (fun hz=>h (Fin.eq_of_val_eq ((Nat.eq_zero_of_le_zero hz).trans (zeroVal c n).symm)))
theorem nontrivialIff (c:Cert) (n:Nat) : Nontrivial (Fin n) ↔ 2≤n := by
  constructor
  · intro h;apply Decidable.byContradiction;intro no
    obtain ⟨x,y,hxy⟩:=h.exists_pair_ne
    exact hxy (Fin.eq_of_val_eq (smallEq c (Nat.le_of_lt_succ (notLe c 2 n no)) x.isLt y.isLt))
  · intro h
    exact ⟨⟨⟨0,twoPos c h⟩,⟨1,twoOne c h⟩,fun e=>Nat.noConfusion (congrArg Fin.val e)⟩⟩
theorem nontrivialInst (c:Cert) (n:Nat) [h:n.AtLeastTwo] : Nontrivial (Fin n) := (nontrivialIff c n).mpr h.prop
theorem existsTwoAvoid (c:Cert) {n:Nat} (i j:Fin n) (h:2<n) : ∃ k:Fin n,k≠i∧k≠j := by
  let z:Fin n:=⟨0,twoPos c (Nat.le_of_lt h)⟩
  let o:Fin n:=⟨1,twoOne c (Nat.le_of_lt h)⟩
  let t:Fin n:=⟨2,h⟩
  have zo:z≠o := fun e=>Nat.noConfusion (congrArg Fin.val e)
  have zt:z≠t := fun e=>Nat.noConfusion (congrArg Fin.val e)
  have ot:o≠t := fun e=>Nat.noConfusion (Nat.succ.inj (congrArg Fin.val e))
  by_cases zi:z=i
  · by_cases oj:o=j
    · exact ⟨t,fun e=>zt (zi.trans e.symm),fun e=>ot (oj.trans e.symm)⟩
    · exact ⟨o,fun e=>zo (zi.trans e.symm),oj⟩
  · by_cases zj:z=j
    · by_cases oi:o=i
      · exact ⟨t,fun e=>ot (oi.trans e.symm),fun e=>zt (zj.trans e.symm)⟩
      · exact ⟨o,oi,fun e=>zo (zj.trans e.symm)⟩
    · exact ⟨z,zi,zj⟩
theorem natCastSelf (c:Cert) (n:Nat) [CleanNZ n] : (natCastCF n:Fin n)=zeroCF :=
  Fin.eq_of_val_eq ((modSelf c (posNZ (n:=n))).trans (zeroVal c n).symm)
theorem natCastZero (c:Cert) (n:Nat) [CleanNZ n] : (natCastCF 0:Fin n)=zeroCF :=
  Fin.eq_of_val_eq ((modZero c n).trans (zeroVal c n).symm)
theorem natCastMk (c:Cert) {m n:Nat} (h:m<n) : @natCastCF n ⟨fun e=>Nat.ne_of_gt (positive c h) e⟩ m=⟨m,h⟩ :=
  Fin.eq_of_val_eq (modSmall c h)
theorem natCastDvd (c:Cert) {a n:Nat} [CleanNZ n] : (natCastCF a:Fin n)=zeroCF ↔ ∃ q:Nat,a=n*q := by
  constructor
  · intro h
    have h0 : a%n=0 := (congrArg Fin.val h).trans (zeroVal c n)
    have hM:MG n a 0 := (Peanlib.Compare.nModEqIff n a 0).mpr (h0.trans (modZero c n).symm)
    have hd:=modDvd c hM
    let q:=a/n
    refine ⟨q,?_⟩
    have e := Peanlib.FinTupleRepeat.splitNat (posNZ (n:=n)) a
    rw [h0,Nat.add_zero] at e
    exact e.symm
  · intro h
    obtain ⟨q,e⟩:=h
    have g := dvdMod c (fun no=>no q e.symm)
    exact Fin.eq_of_val_eq ((Peanlib.Compare.nModEqIff n a 0).mp g)
abbrev nzSucc (n:Nat):CleanNZ (n+1) := ⟨fun h=>Nat.noConfusion h⟩
def zeroSucc (n:Nat):Fin (n+1) := @zeroCF (n+1) (nzSucc n)
def oneSucc (n:Nat):Fin (n+1) := @oneCF (n+1) (nzSucc n)
theorem zeroSuccVal (c:Cert) (n:Nat): (zeroSucc n).val=0 := @zeroVal c (n+1) (nzSucc n)
theorem oneSuccVal (c:Cert) (n:Nat) (h:1<n+1): (oneSucc n).val=1 := @oneVal c (n+1) (nzSucc n) h
theorem oneOfNeZero (c:Cert) (i:Fin 2) (h:i≠(zeroSucc 1)) : i=oneSucc 1 := by
  have hi:¬i.val≤0:=fun hz=>h (Fin.eq_of_val_eq ((Nat.eq_zero_of_le_zero hz).trans (zeroSuccVal c 1).symm))
  exact Fin.eq_of_val_eq ((uniqueOne c i.isLt (notLe c i.val 0 hi)).trans (oneSuccVal c 1 (by decide)).symm)
theorem addOfLe (c:Cert) {n:Nat} (a b:Fin n) (h:a≤b) : ∃ k:Fin n,k≤b∧b=addCF a k := by
  obtain ⟨q,e⟩:=Nat.le.dest h
  have hqb:=gapBound c e
  let k:Fin n:=⟨q,Nat.lt_of_le_of_lt hqb b.isLt⟩
  refine ⟨k,hqb,Fin.eq_of_val_eq ?_⟩
  change b.val=(a.val+q)%n
  rw [e,modSmall c b.isLt]
theorem addOfLt (c:Cert) {n:Nat} (a b:Fin (n+1)) (h:a<b) : ∃ k:Fin (n+1),k<b ∧ addCF k (oneSucc n)≤b ∧ b=addCF (addCF a k) (oneSucc n) := by
  obtain ⟨q,e⟩:=Nat.le.dest h
  have he:a.val+q.succ=b.val := (Nat.succ_add a.val q).symm.trans e
  have hq:=strictGap c he
  have hs:=strictGapSucc c he
  let k:Fin (n+1):=⟨q,Nat.lt_trans hq b.isLt⟩
  have h1:1<n+1:=Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le q)) (Nat.lt_of_le_of_lt hs b.isLt)
  have hov:=oneSuccVal c n h1
  have hsum:a.val+q<n+1 := Nat.lt_trans (Nat.lt_of_succ_le (Nat.le_of_eq he)) b.isLt
  refine ⟨k,hq,?_,Fin.eq_of_val_eq ?_⟩
  · change (q+(oneSucc n).val)%(n+1)≤b.val
    rw [hov,modSmall c (Nat.lt_of_le_of_lt hs b.isLt)];exact hs
  · change b.val=(((a.val+q)%(n+1))+(oneSucc n).val)%(n+1)
    rw [modSmall c hsum,hov,show a.val+q+1=b.val from he,modSmall c b.isLt]
theorem existsSuccIff (c:Cert) {n:Nat} (x:Fin (n+1)) : (∃ y:Fin n,y.succ=x) ↔ x≠zeroSucc n := by
  constructor
  · intro h ne;obtain ⟨y,hy⟩:=h
    have e:=congrArg Fin.val (hy.trans ne)
    rw [zeroSuccVal c n] at e
    exact Nat.noConfusion e
  · intro h;cases hv:x.val with
    | zero => exact False.elim (h (Fin.eq_of_val_eq (hv.trans (zeroSuccVal c n).symm)))
    | succ y =>
      have hy:y.succ<n.succ:=by change y+1<n+1;rw [← hv];exact x.isLt
      exact ⟨⟨y,predBound c hy⟩,Fin.eq_of_val_eq hv.symm⟩
theorem existsSuccOfNe (c:Cert) {n:Nat} (x:Fin (n+1)) (h:x≠zeroSucc n) : ∃ y:Fin n,y.succ=x := (existsSuccIff c x).mpr h
theorem castSuccPos (c:Cert) {n:Nat} [CleanNZ n] (i:Fin n) (h:zeroCF<i) : (zeroSucc n)<i.castSucc := by
  change (zeroSucc n).val<i.val
  rw [zeroSuccVal c n]
  change (zeroCF:Fin n).val<i.val at h
  rwa [zeroVal c n] at h

theorem defaultEqZero (c:Cert) (n:Nat) [CleanNZ n] : (zeroCF:Fin n)=zeroCF :=
  Fin.eq_of_val_eq ((zeroVal c n).trans (zeroVal c n).symm)
theorem castEqOfNat (c:Cert) (n:Nat) [CleanNZ n] (a:Nat) : (natCastCF a:Fin n)=natCastCF a := by
  have hm:=remMod c (remGraph a n)
  have he: (a%n)%n=a%n := (Peanlib.Compare.nModEqIff n (a%n) a).mp hm
  exact Fin.eq_of_val_eq (he.symm.trans he)
theorem boundedForall (c:Cert) {n:Nat} (P:(k:Nat)→k<n→Prop) : (∀ k hk,P k hk) ↔ ∀ k:Fin n,P k.val k.isLt := by
  constructor
  · intro h k;exact h k.val (predBound c (Nat.succ_lt_succ k.isLt))
  · intro h k hk;exact h ⟨k,predBound c (Nat.succ_lt_succ hk)⟩
theorem boundedExists (c:Cert) {n:Nat} (P:(k:Nat)→k<n→Prop) : (∃ k hk,P k hk) ↔ ∃ k:Fin n,P k.val k.isLt := by
  constructor
  · intro h;obtain ⟨k,hk,hp⟩:=h;exact ⟨⟨k,predBound c (Nat.succ_lt_succ hk)⟩,hp⟩
  · intro h;obtain ⟨k,hk⟩:=h;exact ⟨k.val,predBound c (Nat.succ_lt_succ k.isLt),hk⟩
theorem canLift (c:Cert) (n:Nat) : CanLift Nat (Fin n) Fin.val (fun x=>x<n) :=
  ⟨fun k hk=>⟨⟨k,predBound c (Nat.succ_lt_succ hk)⟩,rfl⟩⟩
end Peanlib.FinBasicExact
#print axioms Peanlib.FinBasicExact.RG
#print axioms Peanlib.FinBasicExact.MG
#print axioms Peanlib.FinBasicExact.D
#print axioms Peanlib.FinBasicExact.PosLaw
#print axioms Peanlib.FinBasicExact.NotLtLaw
#print axioms Peanlib.FinBasicExact.NotLeLaw
#print axioms Peanlib.FinBasicExact.SmallEqLaw
#print axioms Peanlib.FinBasicExact.TwoPosLaw
#print axioms Peanlib.FinBasicExact.TwoOneLaw
#print axioms Peanlib.FinBasicExact.UniqueOneLaw
#print axioms Peanlib.FinBasicExact.PredBoundLaw
#print axioms Peanlib.FinBasicExact.CastGrowLaw
#print axioms Peanlib.FinBasicExact.GapBoundLaw
#print axioms Peanlib.FinBasicExact.StrictGapLaw
#print axioms Peanlib.FinBasicExact.StrictGapSuccLaw
#print axioms Peanlib.FinBasicExact.ModSmallLaw
#print axioms Peanlib.FinBasicExact.ModSelfLaw
#print axioms Peanlib.FinBasicExact.ModZeroLaw
#print axioms Peanlib.FinBasicExact.DvdLaw
#print axioms Peanlib.FinBasicExact.RemLaw
#print axioms Peanlib.FinBasicExact.Cert
#print axioms Peanlib.FinBasicExact.withLaws
#print axioms Peanlib.FinBasicExact.remGraph
#print axioms Peanlib.FinBasicExact.positive
#print axioms Peanlib.FinBasicExact.notLt
#print axioms Peanlib.FinBasicExact.notLe
#print axioms Peanlib.FinBasicExact.smallEq
#print axioms Peanlib.FinBasicExact.twoPos
#print axioms Peanlib.FinBasicExact.twoOne
#print axioms Peanlib.FinBasicExact.uniqueOne
#print axioms Peanlib.FinBasicExact.predBound
#print axioms Peanlib.FinBasicExact.castGrow
#print axioms Peanlib.FinBasicExact.gapBound
#print axioms Peanlib.FinBasicExact.strictGap
#print axioms Peanlib.FinBasicExact.strictGapSucc
#print axioms Peanlib.FinBasicExact.modSmall
#print axioms Peanlib.FinBasicExact.modSelf
#print axioms Peanlib.FinBasicExact.modZero
#print axioms Peanlib.FinBasicExact.modDvd
#print axioms Peanlib.FinBasicExact.dvdMod
#print axioms Peanlib.FinBasicExact.remMod
#print axioms Peanlib.FinBasicExact.CleanNZ
#print axioms Peanlib.FinBasicExact.zeroCF
#print axioms Peanlib.FinBasicExact.oneCF
#print axioms Peanlib.FinBasicExact.natCastCF
#print axioms Peanlib.FinBasicExact.addCF
#print axioms Peanlib.FinBasicExact.posNZ
#print axioms Peanlib.FinBasicExact.nzOfFin
#print axioms Peanlib.FinBasicExact.ltOrGe
#print axioms Peanlib.FinBasicExact.leOrGt
#print axioms Peanlib.FinBasicExact.zeroVal
#print axioms Peanlib.FinBasicExact.oneVal
#print axioms Peanlib.FinBasicExact.mkZero
#print axioms Peanlib.FinBasicExact.posIffNeZero
#print axioms Peanlib.FinBasicExact.nontrivialIff
#print axioms Peanlib.FinBasicExact.nontrivialInst
#print axioms Peanlib.FinBasicExact.existsTwoAvoid
#print axioms Peanlib.FinBasicExact.natCastSelf
#print axioms Peanlib.FinBasicExact.natCastZero
#print axioms Peanlib.FinBasicExact.natCastMk
#print axioms Peanlib.FinBasicExact.natCastDvd
#print axioms Peanlib.FinBasicExact.nzSucc
#print axioms Peanlib.FinBasicExact.zeroSucc
#print axioms Peanlib.FinBasicExact.oneSucc
#print axioms Peanlib.FinBasicExact.zeroSuccVal
#print axioms Peanlib.FinBasicExact.oneSuccVal
#print axioms Peanlib.FinBasicExact.oneOfNeZero
#print axioms Peanlib.FinBasicExact.addOfLe
#print axioms Peanlib.FinBasicExact.addOfLt
#print axioms Peanlib.FinBasicExact.existsSuccIff
#print axioms Peanlib.FinBasicExact.existsSuccOfNe
#print axioms Peanlib.FinBasicExact.castSuccPos
#print axioms Peanlib.FinBasicExact.defaultEqZero
#print axioms Peanlib.FinBasicExact.castEqOfNat
#print axioms Peanlib.FinBasicExact.boundedForall
#print axioms Peanlib.FinBasicExact.boundedExists
#print axioms Peanlib.FinBasicExact.canLift
