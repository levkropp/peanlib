import FinTupleRepeat
import ModListScalar
import FinDecision
import Mathlib.Data.Fin.Parity
namespace Peanlib.FinParityExact
open Peanlib.FinTableBase
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
abbrev NG (n:Nat):=NEx (fun x=>n=x+x)
abbrev OG (n:Nat):=NEx (fun x=>n=2*x+1)
abbrev MG (n a b:Nat):=NEx (fun u=>NEx (fun v=>a+n*u=b+n*v))
abbrev RG (n m r:Nat):=NPair (m=0  →  r=n) (NLt 0 m  →  NPair (NLt r m) (NEx fun q=>m*q+r=n))
abbrev EG (n k:Nat):=NEx (fun x=>NPair (NLt x n) (MG n (x+x) k))
abbrev FG (n k:Nat):=NEx (fun x=>NPair (NLt x n) (MG n (2*x+1) k))
abbrev NIff (P Q:Prop):=NPair (P → Q) (Q → P)
abbrev RemIs (a m b:Nat):=∀ r:Nat,RG a m r → r=b
abbrev EvenValLaw:=∀ n k:Nat,NLt k n → NG k → EG n k
abbrev OddValLaw:=∀ n k:Nat,NLt k n → OG k → FG n k
abbrev EvenOddLaw:=∀ n k:Nat,NLt k n → OG n → EG n k
abbrev OddOddLaw:=∀ n k:Nat,NLt k n → OG n → FG n k
abbrev EvenEvenLaw:=∀ n k:Nat,NG n → EG n k → NG k
abbrev OddEvenLaw:=∀ n k:Nat,NG n → FG n k → OG k
abbrev NativeOddLaw:=∀ n x t u y z:Nat,RG 2 n t → RG 1 n u → RG (t*x) n y → RG (y+u) n z → MG n z (2*x+1)
abbrev NativeSuccLaw:=∀ n k t z:Nat,RG 1 n t → RG (k+t) n z → MG n z (k+1)
abbrev SuccEvenLaw:=∀ n k z:Nat,NG n → MG n z (k+1) → NIff (NG z) (OG k)
abbrev SuccOddLaw:=∀ n k z:Nat,NG n → MG n z (k+1) → NIff (OG z) (NG k)
abbrev SmallLaw:=∀ n k r:Nat,RG k n r → NLt k n → r=k
abbrev RemLaw:=∀ a b x:Nat,RG a b x → MG b x a
abbrev NotEvenLaw:=∀ a:Nat,NIff (¬NG a) (OG a)
abbrev NotOddLaw:=∀ a:Nat,NIff (¬OG a) (NG a)
abbrev EvenModLaw:=∀ a:Nat,NIff (NG a) (RemIs a 2 0)
abbrev OddModLaw:=∀ a:Nat,NIff (OG a) (RemIs a 2 1)
abbrev Cert:= NPair EvenValLaw (NPair OddValLaw (NPair EvenOddLaw (NPair OddOddLaw (NPair EvenEvenLaw (NPair OddEvenLaw (NPair NativeOddLaw (NPair NativeSuccLaw (NPair SuccEvenLaw (NPair SuccOddLaw (NPair SmallLaw (NPair RemLaw (NPair NotEvenLaw (NPair NotOddLaw (NPair EvenModLaw (OddModLaw)))))))))))))))
theorem withLaws (c:Cert) (h:EvenValLaw → OddValLaw → EvenOddLaw → OddOddLaw → EvenEvenLaw → OddEvenLaw → NativeOddLaw → NativeSuccLaw → SuccEvenLaw → SuccOddLaw → SmallLaw → RemLaw → NotEvenLaw → NotOddLaw → EvenModLaw → OddModLaw → False) : False := c (fun ev q=>q (fun ov q=>q (fun eo q=>q (fun oo q=>q (fun ee q=>q (fun oe q=>q (fun om q=>q (fun sm q=>q (fun se q=>q (fun so q=>q (fun small q=>q (fun rr q=>q (fun ne q=>q (fun noo q=>q (fun em omodd=>h ev ov eo oo ee oe om sm se so small rr ne noo em omodd)))))))))))))))

theorem remGraph (a m:Nat) : RG a m (a%m) := by
  intro h
  apply h
  · intro e;cases e;exact Peanlib.Compare.modZero a
  · intro hp no
    have h:0<m:=(nLtIff _ _).mp hp
    apply no ((nLtIff _ _).mpr (Nat.mod_lt a h))
    intro reject
    exact reject (a/m) (Peanlib.FinTupleRepeat.splitNat h a)
theorem modSmall (c:Cert) (n k:Nat) (h:k<n) : k%n=k := by
  apply Decidable.byContradiction
  intro bad
  exact withLaws c (fun _ _ _ _ _ _ _ _ _ _ small _ _ _ _ _=>bad (small n k _ (remGraph k n) ((nLtIff _ _).mpr h)))
theorem remAsMod (c:Cert) (n m r:Nat) (h:RG n m r) : MG m r n := fun no=>
  withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ rr _ _ _ _=>rr n m r h no)
theorem remBound (n m r:Nat) (h:RG n m r) (hm:0<m) : r<m := by
  apply Decidable.byContradiction
  intro no
  exact h (fun _ g=>g ((nLtIff _ _).mpr hm) (fun hb _=>no ((nLtIff _ _).mp hb)))
theorem modVal (c:Cert) (n m r:Nat) (h:RG n m r) (hm:0<m) : r=n%m :=
  (modSmall c m r (remBound n m r h hm)).symm.trans ((Peanlib.Compare.nModEqIff m r n).mp (remAsMod c n m r h))
theorem modTrans {n a b d:Nat} (h:MG n a b) (g:MG n b d) : MG n a d :=
  (Peanlib.Compare.nModEqIff n a d).mpr (((Peanlib.Compare.nModEqIff n a b).mp h).trans ((Peanlib.Compare.nModEqIff n b d).mp g))
theorem modSymm {n a b:Nat} (h:MG n a b) : MG n b a :=
  (Peanlib.Compare.nModEqIff n b a).mpr ((Peanlib.Compare.nModEqIff n a b).mp h).symm
theorem evenResid (c:Cert) (n:Nat) (h:NG n) : n%2=0 := by
  apply Decidable.byContradiction
  intro no
  exact withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ em _=>em n (fun fw _=>no (fw h _ (remGraph n 2))))
theorem oddResid (c:Cert) (n:Nat) (h:OG n) : n%2=1 := by
  apply Decidable.byContradiction
  intro no
  exact withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ omodd=>omodd n (fun fw _=>no (fw h _ (remGraph n 2))))
theorem evenGraphMod (c:Cert) (n:Nat) (h:n%2=0) : NG n := fun reject=>
  withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ em _=>em n (fun _ bw=>bw (fun r hr=>(modVal c n 2 r hr (Nat.succ_pos 1)).trans h) reject))
theorem oddGraphMod (c:Cert) (n:Nat) (h:n%2=1) : OG n := fun reject=>
  withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ omodd=>omodd n (fun _ bw=>bw (fun r hr=>(modVal c n 2 r hr (Nat.succ_pos 1)).trans h) reject))
abbrev CleanNZ (n:Nat) : Prop := @NeZero Nat ⟨0⟩ n
def oddNat (n:Nat) : Prop := ∃ x:Nat,n=2*x+1
def oddValue {n:Nat} [hn:CleanNZ n] (x:Fin n) : Fin n := @Fin.add n (@Fin.mul n (@Fin.ofNat n hn 2) x) (@Fin.ofNat n hn 1)
def succValue {n:Nat} [hn:CleanNZ n] (x:Fin n) : Fin n := @Fin.add n x (@Fin.ofNat n hn 1)
def oddFin {n:Nat} [hn:CleanNZ n] (k:Fin n) : Prop := ∃ x:Fin n,k=@oddValue n hn x
theorem evenGraph (n:Nat) (h:Even n) : NG n := fun no=>by
  obtain ⟨x,e⟩:=h
  exact no x e
theorem oddGraph (n:Nat) (h:oddNat n) : OG n := fun no=>by
  obtain ⟨x,e⟩:=h
  exact no x e
theorem evenNat (c:Cert) (n:Nat) (h:NG n) : Even n := by
  have e:=Peanlib.FinTupleRepeat.splitNat (Nat.succ_pos 1) n
  rw [evenResid c n h,Nat.add_zero] at e
  exact ⟨n/2,e.symm.trans (Nat.two_mul _)⟩
theorem oddNatReal (c:Cert) (n:Nat) (h:OG n) : oddNat n := by
  have e:=Peanlib.FinTupleRepeat.splitNat (Nat.succ_pos 1) n
  rw [oddResid c n h] at e
  exact ⟨n/2,e.symm⟩
theorem oddOfNotEven (c:Cert) (n:Nat) (h:¬Even n) : oddNat n :=
  oddNatReal c n (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ ne _ _ _=>ne n (fun fw _=>fw (fun g=>h (evenNat c n g)) no)))
theorem evenOfNotOdd (c:Cert) (n:Nat) (h:¬oddNat n) : Even n :=
  evenNat c n (fun reject=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ noo _ _=>noo n (fun fw _=>fw (fun g=>h (oddNatReal c n g)) reject)))
theorem notEvenOfOdd (c:Cert) (n:Nat) (h:oddNat n) : ¬Even n := fun e=>
  withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ ne _ _ _=>ne n (fun _ bw=>bw (oddGraph n h) (evenGraph n e)))
theorem notOddOfEven (c:Cert) (n:Nat) (h:Even n) : ¬oddNat n := fun o=>
  withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ noo _ _=>noo n (fun _ bw=>bw (evenGraph n h) (oddGraph n o)))
theorem parityCases (c:Cert) (n:Nat) : Even n∨oddNat n := by
  by_cases h:n%2=0
  · exact .inl (evenNat c n (evenGraphMod c n h))
  · exact .inr (oddOfNotEven c n (fun e=>h (evenResid c n (evenGraph n e))))
theorem finPos {n:Nat} (k:Fin n) : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
theorem valEvenGraph (c:Cert) {n:Nat} (k:Fin n) (h:Even k) : EG n k.val := by
  obtain ⟨x,e⟩:=h
  have he:k.val=(x.val+x.val)%n:=congrArg Fin.val e
  have hm:MG n (x.val+x.val) k.val := (Peanlib.Compare.nModEqIff n _ _).mpr
    (he.symm.trans (modSmall c n k.val k.isLt).symm)
  exact fun no=>no x.val (fun h=>h ((nLtIff _ _).mpr x.isLt) hm)
theorem finEvenReal (c:Cert) {n:Nat} (k:Fin n) (h:EG n k.val) : Even k := by
  change ∃ x:Fin n,k=x+x
  letI : Decidable (∃ x:Fin n,k=x+x):=Peanlib.FinDecision.existsFin (fun x=>k=x+x)
  apply Decidable.byContradiction
  intro no
  exact h (fun a ha=>ha (fun hn hm=>by
    let x:Fin n:=⟨a,(nLtIff _ _).mp hn⟩
    have e:(a+a)%n=k.val := ((Peanlib.Compare.nModEqIff n _ _).mp hm).trans (modSmall c n k.val k.isLt)
    exact no ⟨x,Fin.eq_of_val_eq e.symm⟩))
theorem nativeOddMod (c:Cert) {n:Nat} [CleanNZ n] (x:Fin n) :
    MG n (oddValue x).val (2*x.val+1) := by
  change MG n ((((2%n)*x.val)%n+(1%n))%n) (2*x.val+1)
  intro no
  exact withLaws c (fun _ _ _ _ _ _ om _ _ _ _ _ _ _ _ _=>om n x.val _ _ _ _ (remGraph 2 n) (remGraph 1 n) (remGraph ((2%n)*x.val) n) (remGraph (((2%n)*x.val)%n+(1%n)) n) no)
theorem valOddGraph (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) (h:oddFin k) : FG n k.val := by
  obtain ⟨x,e⟩:=h
  have g:=nativeOddMod c x
  have he: k.val=(oddValue x).val:=congrArg Fin.val e
  have hm:MG n (2*x.val+1) k.val:=modTrans (modSymm g)
    ((Peanlib.Compare.nModEqIff n _ _).mpr (congrArg (fun x=>x%n) he.symm))
  exact fun no=>no x.val (fun h=>h ((nLtIff _ _).mpr x.isLt) hm)
theorem finOddReal (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) (h:FG n k.val) : oddFin k := by
  change ∃ x:Fin n,k=oddValue x
  letI : Decidable (∃ x:Fin n,k=oddValue x) := Peanlib.FinDecision.existsFin (fun x=>k=oddValue x)
  apply Decidable.byContradiction
  intro no
  exact h (fun a ha=>ha (fun hn hm=>by
    let x:Fin n:=⟨a,(nLtIff _ _).mp hn⟩
    let y:Fin n:=oddValue x
    have g:MG n y.val k.val:=modTrans (nativeOddMod c x) hm
    have e:y.val=k.val:=(modSmall c n y.val y.isLt).symm.trans (((Peanlib.Compare.nModEqIff n _ _).mp g).trans (modSmall c n k.val k.isLt))
    exact no ⟨x,Fin.eq_of_val_eq e.symm⟩))
theorem evenOfVal (c:Cert) {n:Nat} (k:Fin n) (h:Even k.val) : Even k :=
  finEvenReal c k (fun no=>withLaws c (fun ev _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>ev n k.val ((nLtIff _ _).mpr k.isLt) (evenGraph _ h) no))
theorem oddOfVal (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) (h:oddNat k.val) : oddFin k :=
  finOddReal c k (fun no=>withLaws c (fun _ ov _ _ _ _ _ _ _ _ _ _ _ _ _ _=>ov n k.val ((nLtIff _ _).mpr k.isLt) (oddGraph _ h) no))
theorem evenOfOdd (c:Cert) {n:Nat} (h:oddNat n) (k:Fin n) : Even k :=
  finEvenReal c k (fun no=>withLaws c (fun _ _ eo _ _ _ _ _ _ _ _ _ _ _ _ _=>eo n k.val ((nLtIff _ _).mpr k.isLt) (oddGraph _ h) no))
theorem oddOfOdd (c:Cert) {n:Nat} [CleanNZ n] (h:oddNat n) (k:Fin n) : oddFin k :=
  finOddReal c k (fun no=>withLaws c (fun _ _ _ oo _ _ _ _ _ _ _ _ _ _ _ _=>oo n k.val ((nLtIff _ _).mpr k.isLt) (oddGraph _ h) no))
theorem evenIffEven (c:Cert) {n:Nat} (k:Fin n) (h:Even n) : Even k ↔ Even k.val :=
  ⟨fun hv=>evenNat c k.val (fun no=>withLaws c (fun _ _ _ _ ee _ _ _ _ _ _ _ _ _ _ _=>ee n k.val (evenGraph n h) (valEvenGraph c k hv) no)),evenOfVal c k⟩
theorem oddIffEven (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) (h:Even n) : oddFin k ↔ oddNat k.val :=
  ⟨fun hv=>oddNatReal c k.val (fun no=>withLaws c (fun _ _ _ _ _ oe _ _ _ _ _ _ _ _ _ _=>oe n k.val (evenGraph n h) (valOddGraph c k hv) no)),oddOfVal c k⟩
theorem evenIff (c:Cert) {n:Nat} (k:Fin n) : Even k ↔ oddNat n∨Even k.val :=
  ⟨fun h=>(parityCases c n).elim (fun en=>.inr ((evenIffEven c k en).mp h)) Or.inl,
   fun h=>h.elim (fun on=>evenOfOdd c on k) (evenOfVal c k)⟩
theorem oddIff (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) : oddFin k ↔ oddNat n∨oddNat k.val :=
  ⟨fun h=>(parityCases c n).elim (fun en=>.inr ((oddIffEven c k en).mp h)) Or.inl,
   fun h=>h.elim (fun on=>oddOfOdd c on k) (oddOfVal c k)⟩
theorem evenIffImp (c:Cert) {n:Nat} (k:Fin n) : Even k ↔ (Even n → Even k.val) :=
  ⟨fun h en=>(evenIffEven c k en).mp h,fun h=>(parityCases c n).elim (fun e=>evenOfVal c k (h e)) (fun o=>evenOfOdd c o k)⟩
theorem oddIffImp (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) : oddFin k ↔ (Even n → oddNat k.val) :=
  ⟨fun h en=>(oddIffEven c k en).mp h,fun h=>(parityCases c n).elim (fun e=>oddOfVal c k (h e)) (fun o=>oddOfOdd c o k)⟩
theorem evenIffMod (c:Cert) {n:Nat} (k:Fin n) (h:Even n) : Even k ↔ k.val%2=0 :=
  ⟨fun hv=>evenResid c k.val (evenGraph _ ((evenIffEven c k h).mp hv)),
   fun r=>evenOfVal c k (evenNat c _ (evenGraphMod c _ r))⟩
theorem oddIffMod (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) (h:Even n) : oddFin k ↔ k.val%2=1 :=
  ⟨fun hv=>oddResid c k.val (oddGraph _ ((oddIffEven c k h).mp hv)),
   fun r=>oddOfVal c k (oddNatReal c _ (oddGraphMod c _ r))⟩
theorem notOddIffEven (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) (h:Even n) : (¬oddFin k) ↔ Even k :=
  ⟨fun no=>evenOfVal c k (evenOfNotOdd c _ (fun o=>no (oddOfVal c k o))),
   fun e o=>notOddOfEven c _ ((evenIffEven c k h).mp e) ((oddIffEven c k h).mp o)⟩
theorem notEvenIffOdd (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) (h:Even n) : (¬Even k) ↔ oddFin k :=
  ⟨fun no=>oddOfVal c k (oddOfNotEven c _ (fun e=>no (evenOfVal c k e))),
   fun o e=>notEvenOfOdd c _ ((oddIffEven c k h).mp o) ((evenIffEven c k h).mp e)⟩
theorem nativeSuccMod (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) : MG n (succValue k).val (k.val+1) := by
  change MG n ((k.val+(1%n))%n) (k.val+1)
  intro no
  exact withLaws c (fun _ _ _ _ _ _ _ sm _ _ _ _ _ _ _ _=>sm n k.val _ _ (remGraph 1 n) (remGraph (k.val+(1%n)) n) no)
theorem succParEven (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) (h:Even n) :
    Even (succValue k).val ↔ oddNat k.val := by
  constructor
  · intro he
    apply oddNatReal c k.val
    intro no
    exact withLaws c (fun _ _ _ _ _ _ _ _ se _ _ _ _ _ _ _=>se n k.val (succValue k).val (evenGraph n h) (nativeSuccMod c k) (fun fw _=>fw (evenGraph _ he) no))
  · intro ho
    apply evenNat c (succValue k).val
    intro no
    exact withLaws c (fun _ _ _ _ _ _ _ _ se _ _ _ _ _ _ _=>se n k.val (succValue k).val (evenGraph n h) (nativeSuccMod c k) (fun _ bw=>bw (oddGraph _ ho) no))
theorem succParOdd (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) (h:Even n) :
    oddNat (succValue k).val ↔ Even k.val := by
  constructor
  · intro ho
    apply evenNat c k.val
    intro no
    exact withLaws c (fun _ _ _ _ _ _ _ _ _ so _ _ _ _ _ _=>so n k.val (succValue k).val (evenGraph n h) (nativeSuccMod c k) (fun fw _=>fw (oddGraph _ ho) no))
  · intro he
    apply oddNatReal c (succValue k).val
    intro no
    exact withLaws c (fun _ _ _ _ _ _ _ _ _ so _ _ _ _ _ _=>so n k.val (succValue k).val (evenGraph n h) (nativeSuccMod c k) (fun _ bw=>bw (evenGraph _ he) no))
theorem oddSuccIffEven (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) : oddFin (succValue k) ↔ Even k :=
  (parityCases c n).elim
    (fun h=>(oddIffEven c (succValue k) h).trans ((succParOdd c k h).trans (evenIffEven c k h).symm))
    (fun h=>⟨fun _=>evenOfOdd c h k,fun _=>oddOfOdd c h (succValue k)⟩)
theorem evenSuccIffOdd (c:Cert) {n:Nat} [CleanNZ n] (k:Fin n) : Even (succValue k) ↔ oddFin k :=
  (parityCases c n).elim
    (fun h=>(evenIffEven c (succValue k) h).trans ((succParEven c k h).trans (oddIffEven c k h).symm))
    (fun h=>⟨fun _=>oddOfOdd c h k,fun _=>evenOfOdd c h (succValue k)⟩)
theorem natSuccEven (c:Cert) (n:Nat) : Even (n+1)↔oddNat n := by
  have en:NG 2:=fun no=>no 1 rfl
  have eqm:MG 2 (n+1) (n+1):=(Peanlib.Compare.nModEqIff 2 _ _).mpr rfl
  constructor
  · intro h
    apply oddNatReal c n
    intro no
    exact withLaws c (fun _ _ _ _ _ _ _ _ se _ _ _ _ _ _ _=>se 2 n (n+1) en eqm (fun fw _=>fw (evenGraph _ h) no))
  · intro h
    apply evenNat c (n+1)
    intro no
    exact withLaws c (fun _ _ _ _ _ _ _ _ se _ _ _ _ _ _ _=>se 2 n (n+1) en eqm (fun _ bw=>bw (oddGraph _ h) no))
theorem natSuccOdd (c:Cert) (n:Nat) : oddNat (n+1)↔Even n := by
  have en:NG 2:=fun no=>no 1 rfl
  have eqm:MG 2 (n+1) (n+1):=(Peanlib.Compare.nModEqIff 2 _ _).mpr rfl
  constructor
  · intro h
    apply evenNat c n
    intro no
    exact withLaws c (fun _ _ _ _ _ _ _ _ _ so _ _ _ _ _ _=>so 2 n (n+1) en eqm (fun fw _=>fw (oddGraph _ h) no))
  · intro h
    apply oddNatReal c (n+1)
    intro no
    exact withLaws c (fun _ _ _ _ _ _ _ _ _ so _ _ _ _ _ _=>so 2 n (n+1) en eqm (fun _ bw=>bw (evenGraph _ h) no))
theorem predSucc (n:Nat) (h:0<n) : n-1+1=n := by cases n with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ n=>rfl
def succAboveCF {n:Nat} (i:Fin (n+1)) (j:Fin n) : Fin (n+1) :=
  if j.val<i.val then ⟨j.val,Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩ else ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
def predAboveCF {n:Nat} (j:Fin n) (i:Fin (n+1)) : Fin n :=
  if h:j.val<i.val then
    ⟨i.val-1,Nat.lt_of_succ_lt_succ ((predSucc i.val (Nat.lt_of_le_of_lt (Nat.zero_le _) h)).symm ▸ i.isLt)⟩
  else ⟨i.val,Nat.lt_of_le_of_lt (Nat.le_of_not_gt h) j.isLt⟩
theorem deletionParity (c:Cert) {n:Nat} (i:Fin (n+1)) (j:Fin n) :
    Even ((succAboveCF i j).val+(predAboveCF j i).val)↔oddNat (i.val+j.val) := by
  by_cases h:j.val<i.val
  · have ep:=predSucc i.val (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    unfold succAboveCF predAboveCF
    rw [if_pos h,dif_pos h]
    change Even (j.val+(i.val-1))↔oddNat (i.val+j.val)
    have e:j.val+(i.val-1)+1=i.val+j.val:=
      (Nat.add_assoc _ _ _).trans ((congrArg (Nat.add j.val) ep).trans (Nat.add_comm _ _))
    exact (natSuccOdd c (j.val+(i.val-1))).symm.trans (Eq.mp (congrArg (fun v=>oddNat (j.val+(i.val-1)+1)↔oddNat v) e) Iff.rfl)
  · unfold succAboveCF predAboveCF
    rw [if_neg h,dif_neg h]
    change Even (j.val+1+i.val)↔oddNat (i.val+j.val)
    have e:j.val+1+i.val=i.val+j.val+1 :=
      (Nat.add_right_comm _ _ _).trans (congrArg Nat.succ (Nat.add_comm j.val i.val))
    exact (Eq.mp (congrArg (fun v=>Even (j.val+1+i.val)↔Even v) e) Iff.rfl).trans (natSuccEven c (i.val+j.val))

end Peanlib.FinParityExact
#print axioms Peanlib.FinParityExact.remGraph
#print axioms Peanlib.FinParityExact.modSmall
#print axioms Peanlib.FinParityExact.remAsMod
#print axioms Peanlib.FinParityExact.modVal
#print axioms Peanlib.FinParityExact.evenResid
#print axioms Peanlib.FinParityExact.oddResid
#print axioms Peanlib.FinParityExact.evenGraphMod
#print axioms Peanlib.FinParityExact.oddGraphMod
#print axioms Peanlib.FinParityExact.CleanNZ
#print axioms Peanlib.FinParityExact.oddValue
#print axioms Peanlib.FinParityExact.succValue
#print axioms Peanlib.FinParityExact.oddNat
#print axioms Peanlib.FinParityExact.oddFin
#print axioms Peanlib.FinParityExact.evenGraph
#print axioms Peanlib.FinParityExact.oddGraph
#print axioms Peanlib.FinParityExact.evenNat
#print axioms Peanlib.FinParityExact.oddNatReal
#print axioms Peanlib.FinParityExact.parityCases
#print axioms Peanlib.FinParityExact.valEvenGraph
#print axioms Peanlib.FinParityExact.finEvenReal
#print axioms Peanlib.FinParityExact.nativeOddMod
#print axioms Peanlib.FinParityExact.valOddGraph
#print axioms Peanlib.FinParityExact.finOddReal
#print axioms Peanlib.FinParityExact.evenOfVal
#print axioms Peanlib.FinParityExact.oddOfVal
#print axioms Peanlib.FinParityExact.evenOfOdd
#print axioms Peanlib.FinParityExact.oddOfOdd
#print axioms Peanlib.FinParityExact.evenIffEven
#print axioms Peanlib.FinParityExact.oddIffEven
#print axioms Peanlib.FinParityExact.evenIff
#print axioms Peanlib.FinParityExact.oddIff
#print axioms Peanlib.FinParityExact.evenIffImp
#print axioms Peanlib.FinParityExact.oddIffImp
#print axioms Peanlib.FinParityExact.evenIffMod
#print axioms Peanlib.FinParityExact.oddIffMod
#print axioms Peanlib.FinParityExact.notOddIffEven
#print axioms Peanlib.FinParityExact.notEvenIffOdd
#print axioms Peanlib.FinParityExact.nativeSuccMod
#print axioms Peanlib.FinParityExact.succParEven
#print axioms Peanlib.FinParityExact.succParOdd
#print axioms Peanlib.FinParityExact.oddSuccIffEven
#print axioms Peanlib.FinParityExact.evenSuccIffOdd

#print axioms Peanlib.FinParityExact.natSuccEven
#print axioms Peanlib.FinParityExact.natSuccOdd
#print axioms Peanlib.FinParityExact.succAboveCF
#print axioms Peanlib.FinParityExact.predAboveCF
#print axioms Peanlib.FinParityExact.deletionParity
