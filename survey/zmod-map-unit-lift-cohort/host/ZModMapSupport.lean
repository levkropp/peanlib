import ZModFactorSupport
namespace Peanlib.ZModInt
open Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem zcastMapIntCF (S:NatSplitCert) (m n:Nat) (h:n∣m) (a:Int) :
    zcastZ m n (zint m a)=zint n a := by
  have H:Int.ModEq (m:Int) a (zout m (zint m a)):=(signedCastEqCF S m _ _).mp (castRightInverseCF S m (zint m a)).symm
  have D:(n:Int)∣(m:Int):=(Peanlib.SignedMagnitude.dvdMagnitudeCF (n:Int) (m:Int)).mpr h
  have F:=modeq_auto_int_modeq_of_dvd (n:Int) (m:Int) a (zout m (zint m a)) D H
  exact (zcastZIntCF m n _).trans ((signedCastEqCF S n _ _).mpr F).symm

theorem zcastMapNatCF (S:NatSplitCert) (m n:Nat) (h:n∣m) (a:Nat) :
    zcastZ m n (zcast m a)=zcast n a := by
  rw [←signedCastNatCF m a,←signedCastNatCF n a,zcastMapIntCF S m n h]

theorem zcastMapMulCF (S:NatSplitCert) (m n:Nat) (h:n∣m) (a b:ZMod m) :
    zcastZ m n (zmul m a b)=zmul n (zcastZ m n a) (zcastZ m n b) := by
  have E:zmul m a b=zint m (zout m a*zout m b):=
    (congrArg₂ (zmul m) (castRightInverseCF S m a).symm (castRightInverseCF S m b).symm).trans (zintMulCF S m _ _).symm
  rw [E,zcastMapIntCF S m n h,zintMulCF S,zcastZIntCF,zcastZIntCF]

theorem zcastMapOneCF (S:NatSplitCert) (m n:Nat) (h:n∣m) : zcastZ m n (zone m)=zone n :=
  (congrArg (zcastZ m n) (zintOneCF m).symm).trans ((zcastMapIntCF S m n h 1).trans (zintOneCF n))

theorem zcastSurjectiveCF (S:NatSplitCert) (m n:Nat) (h:n∣m) (b:ZMod n) :
    ∃ a:ZMod m,zcastZ m n a=b :=
  ⟨zint m (zout n b),(zcastMapIntCF S m n h _).trans (castRightInverseCF S n b)⟩

def zmodMapHom (S:NatSplitCert) (m n:Nat) (h:n∣m) : @MonoidHom (ZMod m) (ZMod n) (zmonoid m).toMulOneClass.toMulOne (zmonoid n).toMulOneClass.toMulOne where
  toFun:=zcastZ m n
  map_one':=zcastMapOneCF S m n h
  map_mul':=zcastMapMulCF S m n h

def zunitsMap (S:NatSplitCert) (m n:Nat) (h:n∣m) : zunits m→zunits n :=
  fun u=>⟨zcastZ m n u.val,zcastZ m n u.inv,
    (zcastMapMulCF S m n h u.val u.inv).symm.trans ((congrArg (zcastZ m n) u.val_inv).trans (zcastMapOneCF S m n h)),
    (zcastMapMulCF S m n h u.inv u.val).symm.trans ((congrArg (zcastZ m n) u.inv_val).trans (zcastMapOneCF S m n h))⟩

theorem zunitsMapValCF (S:NatSplitCert) (m n:Nat) (h:n∣m) (a:zunits m) :
    (zunitsMap S m n h a).val=zcastZ m n a.val := rfl

theorem zunitCastDvdCF (S:NatSplitCert) (m n:Nat) (h:n∣m) (a:zunits m) :
    zunit n (zcastZ m n a.val) := ⟨zunitsMap S m n h a,rfl⟩

theorem zunitsEqCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a b:zunits n) (h:a.val=b.val) : a=b := by
  have E:a.inv=b.inv:=(zinvUnitCF S C n a).symm.trans ((congrArg (zinv n) h).trans (zinvUnitCF S C n b))
  cases a with
  | mk av ai ap aq =>
    cases b with
    | mk bv bi bp bq =>
      change av=bv at h
      change ai=bi at E
      cases h;cases E;rfl

def dvdDecMap (p n:Nat) : Decidable (p∣n) :=
  match Nat.decEq (n%p) 0 with
  | isTrue e=>isTrue ((dvdMod p n).mpr e)
  | isFalse e=>isFalse (fun h=>e ((dvdMod p n).mp h))

def boundedExDec (P:Nat→Prop) (D:∀ a, Decidable (P a)) : ∀ n:Nat, Decidable (∃ a:Nat,a<n∧P a)
  | 0=>isFalse (fun ⟨a,h,_⟩=>Nat.not_lt_zero _ h)
  | n+1=>match D n with
    | isTrue hn=>isTrue ⟨n,Nat.lt_succ_self _,hn⟩
    | isFalse hn=>match boundedExDec P D n with
      | isTrue h=>isTrue (let ⟨a,ha,pa⟩:=h;⟨a,Nat.lt_trans ha (Nat.lt_succ_self n),pa⟩)
      | isFalse h=>isFalse (fun ⟨a,ha,pa⟩=>
        match Nat.decEq a n with
        | isTrue e=>hn (e ▸ pa)
        | isFalse e=>h ⟨a,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ha) e,pa⟩)

def badPrimeFac (p d:Nat):Prop := 1<d∧d∣p

def badPrimeDec (p d:Nat):Decidable (badPrimeFac p d) :=
  match Nat.decLt 1 d with
  | isFalse h=>isFalse (fun e=>h e.1)
  | isTrue h=>match dvdDecMap d p with
    | isFalse D=>isFalse (fun e=>D e.2)
    | isTrue D=>isTrue ⟨h,D⟩

theorem primeFromNoSmallXCF (p:Nat) (hp:1<p) (h:¬∃ d:Nat,d<p∧badPrimeFac p d) :
    znatPrime p := by
  constructor
  · intro u
    exact Nat.ne_of_gt hp ((znatUnitOneCF p).mp u)
  · intro a b e
    cases Nat.decEq a 1 with
    | isTrue E=>exact Or.inl ((znatUnitOneCF _).mpr E)
    | isFalse E=>
      have pn: p≠0:=Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) hp)
      have ha:1<a:=by
        cases a with
        | zero=>
          have F:p=0*b:=e
          rw [Nat.zero_mul] at F
          exact False.elim (pn F)
        | succ a=>
          cases a with
          | zero=>exact False.elim (E rfl)
          | succ a=>exact Nat.succ_lt_succ (Nat.succ_pos a)
      have D:a∣p:=⟨b,e⟩
      have L:a≤p:=dvdSmaller D pn
      cases Nat.decEq a p with
      | isTrue F=>
        have G:a*b=a*1:=e.symm.trans (F.symm.trans (Nat.mul_one a).symm)
        -- use direct cancellation after rewriting target p to a.
        exact Or.inr ((znatUnitOneCF _).mpr (mulCancel (Nat.lt_trans (Nat.zero_lt_succ _) ha) G))
      | isFalse F=>exact False.elim (h ⟨a,Nat.lt_of_le_of_ne L F,⟨ha,D⟩⟩)

def primeDecMap (p:Nat) : Decidable (znatPrime p) :=
  match Nat.decLt 1 p with
  | isFalse h=>isFalse (fun e=>h (znatPrimeLowerCF p e))
  | isTrue h=>match boundedExDec (badPrimeFac p) (badPrimeDec p) p with
    | isFalse e=>isTrue (primeFromNoSmallXCF p h e)
    | isTrue e=>isFalse (fun hp=>
      let ⟨d,lt,hd⟩:=e
      (primeNatDvdCF p d hp hd.2).elim (fun eq=>Nat.ne_of_gt hd.1 eq) (fun eq=>Nat.ne_of_lt lt eq))

theorem primeDivisorExistsXCF (m:Nat) (hm:1<m) : ∃ p:Nat, znatPrime p∧p∣m := by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    cases boundedExDec (badPrimeFac m) (badPrimeDec m) m with
    | isTrue e =>
      obtain ⟨d,lt,h⟩:=e
      obtain ⟨p,P,D⟩:=ih d lt h.1
      exact ⟨p,P,dvdComposes D h.2⟩
    | isFalse e => exact ⟨m,primeFromNoSmallXCF m hm e,dvdSelf m⟩

def selectedPrime (m a p:Nat) : Prop := znatPrime p∧p∣m∧¬p∣a

def selectedPrimeDec (m a p:Nat) : Decidable (selectedPrime m a p) :=
  match primeDecMap p with
  | isFalse h=>isFalse (fun e=>h e.1)
  | isTrue h=>match dvdDecMap p m with
    | isFalse e=>isFalse (fun f=>e f.2.1)
    | isTrue e=>match dvdDecMap p a with
      | isTrue f=>isFalse (fun g=>g.2.2 f)
      | isFalse f=>isTrue ⟨h,e,f⟩

def selectedProduct (m a:Nat) : Nat→Nat
  | 0=>1
  | n+1=>@ite Nat (selectedPrime m a n) (selectedPrimeDec m a n)
    (n*selectedProduct m a n) (selectedProduct m a n)

theorem selectedDvdProductCF (m a p n:Nat) (hp:selectedPrime m a p) (h:p<n) :
    p∣selectedProduct m a n := by
  induction n with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    cases Nat.decEq p n with
    | isTrue e=>
      subst n
      change p∣@ite Nat (selectedPrime m a p) (selectedPrimeDec m a p) (p*selectedProduct m a p) (selectedProduct m a p)
      rw [if_pos hp]
      exact ⟨_,rfl⟩
    | isFalse e=>
      have D:=ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)
      change p∣@ite Nat (selectedPrime m a n) (selectedPrimeDec m a n) (n*selectedProduct m a n) (selectedProduct m a n)
      cases selectedPrimeDec m a n with
      | isTrue h=>rw [if_pos h];exact dvdComposes D ⟨n,Nat.mul_comm _ _⟩
      | isFalse h=>rw [if_neg h];exact D

theorem unselectedNotDvdProductCF (S:NatSplitCert) (C:XgcdStepCert) (m a p n:Nat) (hp:znatPrime p) (ha:p∣a) :
    ¬p∣selectedProduct m a n := by
  induction n with
  | zero=>intro h;exact Nat.not_lt_of_ge (dvdSmaller h (fun e=>Nat.noConfusion e)) (znatPrimeLowerCF p hp)
  | succ n ih=>
    change ¬p∣@ite Nat (selectedPrime m a n) (selectedPrimeDec m a n) (n*selectedProduct m a n) (selectedProduct m a n)
    cases selectedPrimeDec m a n with
    | isTrue h=>
      rw [if_pos h];intro E
      cases primeDvdMulXCF S C p n (selectedProduct m a n) hp E with
      | inl D=>
        cases primeNatDvdCF n p h.1 D with
        | inl e=>exact hp.not_isUnit ((znatUnitOneCF p).mpr e)
        | inr e=>exact h.2.2 (e ▸ ha)
      | inr D=>exact ih D
    | isFalse h=>rw [if_neg h];exact ih

theorem zcastAddCF (S:NatSplitCert) (n a b:Nat) :
    zcast n (a+b)=zadd n (zcast n a) (zcast n b) := by
  rw [←signedCastNatCF n a,←signedCastNatCF n b,←zintAddCF S]
  exact (signedCastNatCF n (a+b)).symm

theorem dvdAddCancelXCF (S:NatSplitCert) (p a b:Nat) (ha:p∣a) (hab:p∣a+b) :
    p∣b := by
  have A: zcast p a=zzero p:=(zcastEqZeroDvdCF S p a).mpr ha
  have E: zadd p (zcast p a) (zcast p b)=zzero p:=(zcastAddCF S p a b).symm.trans ((zcastEqZeroDvdCF S p _).mpr hab)
  rw [A] at E
  apply (zcastEqZeroDvdCF S p b).mp
  have F:zadd p (zzero p) (zcast p b)=zcast p b:=by
    cases p with
    | zero=>exact zeroAddCF _
    | succ m=>
      apply finEqCF
      change (0%m.succ+b%m.succ)%m.succ=b%m.succ
      rw [smallModPACF S _ 0 (Nat.succ_pos m),Nat.zero_add]
      exact smallModPACF S _ _ (Nat.mod_lt _ (Nat.succ_pos m))
  exact F.symm.trans E

theorem coprimeLiftXCF (S:NatSplitCert) (C:XgcdStepCert) (m n a:Nat) (hm:m≠0) (H:Nat.gcd a n=1) :
    ∃ k:Nat,Nat.gcd (a+k*n) m=1 := by
  let k:=selectedProduct m a m.succ
  refine ⟨k,?_⟩
  let d:=Nat.gcd (a+k*n) m
  have G:=gcdGreatest (a+k*n) m
  cases Nat.decEq d 1 with
  | isTrue e=>exact e
  | isFalse e=>
    have hd:1<d:=by
      cases D:d with
      | zero=>
        obtain ⟨q,E⟩:=G.2.1
        change m=d*q at E
        rw [D,Nat.zero_mul] at E
        exact False.elim (hm E)
      | succ d=>
        cases d with
        | zero=>exact False.elim (e D)
        | succ d=>exact Nat.succ_lt_succ (Nat.succ_pos d)
    obtain ⟨p,hp,D⟩:=primeDivisorExistsXCF d hd
    have pdm:p∣m:=dvdComposes D G.2.1
    have pds:p∣a+k*n:=dvdComposes D G.1
    cases dvdDecMap p a with
    | isTrue pa=>
      have pk:p∣k*n:=dvdAddCancelXCF S p a (k*n) pa pds
      cases primeDvdMulXCF S C p k n hp pk with
      | inl pk=>exact False.elim (unselectedNotDvdProductCF S C m a p m.succ hp pa pk)
      | inr pn=>
        have E:p∣Nat.gcd a n:=(gcdGreatest a n).2.2 p pa pn
        rw [H] at E
        exact False.elim (Nat.not_lt_of_ge (dvdSmaller E (fun e=>Nat.noConfusion e)) (znatPrimeLowerCF p hp))
    | isFalse pa=>
      have sel:selectedPrime m a p:=⟨hp,pdm,pa⟩
      have pk:p∣k:=selectedDvdProductCF m a p m.succ sel (Nat.lt_succ_of_le (dvdSmaller pdm hm))
      have M:p∣k*n:=dvdComposes pk ⟨n,rfl⟩
      have E:p∣k*n+a:= (Nat.add_comm a (k*n)) ▸ pds
      exact False.elim (pa (dvdAddCancelXCF S p (k*n) a M E))

theorem zunitsMapSurjectiveCF (S:NatSplitCert) (C:XgcdStepCert) (m n:Nat) (hm:m≠0) (h:n∣m) (u:zunits n) :
    ∃ v:zunits m,zunitsMap S m n h v=u := by
  have hn:n≠0:=fun e=>by
    obtain ⟨q,E⟩:=h
    rw [e,Nat.zero_mul] at E
    exact hm E
  let a:=u.val.val
  obtain ⟨k,G⟩:=coprimeLiftXCF S C m n a hm (zvalUnitCoprimeCF S C n u)
  refine ⟨zunitOfNatCF S C m (a+k*n) G,zunitsEqCF S C n _ _ ?_⟩
  change zcastZ m n (zcast m (a+k*n))=u.val
  rw [zcastMapNatCF S m n h,zcastAddCF S,zcastMulCF S,zcastSelfCF S,zmulZeroCF S,zaddZeroCF S]
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>exact (signedCastNatCF _ _).symm.trans (castRightInverseCF S n.succ u.val)

theorem gcdScaledCoprimeXCF (d a b:Nat) (hd:0<d) (hb:0<b)
    (G:greatest (d*a) (d*b) d) : Nat.gcd a b=1 := by
  let g:=Nat.gcd a b
  have H:=gcdGreatest a b
  have D1:d*g∣d*a:=by
    obtain ⟨q,e⟩:=H.1
    exact ⟨q,(congrArg (d*·) e).trans (Peanlib.Compare.mulAssoc _ _ _).symm⟩
  have D2:d*g∣d*b:=by
    obtain ⟨q,e⟩:=H.2.1
    exact ⟨q,(congrArg (d*·) e).trans (Peanlib.Compare.mulAssoc _ _ _).symm⟩
  have L:d*g≤d:=dvdSmaller (G.2.2 _ D1 D2) (Nat.ne_of_gt hd)
  cases E:g with
  | zero=>
    obtain ⟨q,e⟩:=H.2.1
    change b=g*q at e
    rw [E,Nat.zero_mul] at e
    exact False.elim (Nat.ne_of_gt hb e)
  | succ g=>
    cases g with
    | zero=>exact E
    | succ g=>
      rw [E] at L
      have H2:d*2≤d*g.succ.succ:=Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
      have T:d<d*2:=by
        rw [Nat.mul_succ,Nat.mul_one]
        exact Nat.lt_add_of_pos_right hd
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans H2 L) T)

theorem scaledModXCF (d n a b:Nat) (h:a%n=b%n) : (d*a)%(d*n)=(d*b)%(d*n) := by
  have W:=writeBalanced h
  have X:=congrArg (d*·) W
  rw [Nat.mul_add,Nat.mul_add,←Peanlib.Compare.mulAssoc,←Peanlib.Compare.mulAssoc] at X
  exact readBalanced X

theorem zmodUnitMulDivisorCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:ZMod n) :
    ∃ d:Nat,d∣n∧∃ u:ZMod n,zunit n u∧a=zmul n u (zcast n d) := by
  cases n with
  | zero =>
    cases a with
    | ofNat a =>
      exact ⟨a,dvdToZero a,zone 0,(zunitIffInvCF 0 _).mpr ⟨zone 0,zmulOneCF S _ _⟩,(zoneMulCF S 0 (zcast 0 a)).symm⟩
    | negSucc a =>
      refine ⟨a.succ,dvdToZero _,zneg 0 (zone 0),?_,?_⟩
      · apply (zunitIffInvCF 0 _).mpr
        exact ⟨zneg 0 (zone 0),rfl⟩
      · change Int.negSucc a=Int.negOfNat (1*a.succ)
        rw [Nat.one_mul];rfl
  | succ n =>
    let d:=Nat.gcd a.val n.succ
    have G:=gcdGreatest a.val n.succ
    have hd:0<d:=by
      apply Nat.pos_of_ne_zero
      intro e
      obtain ⟨q,E⟩:=G.2.1
      change n.succ=d*q at E
      rw [e,Nat.zero_mul] at E
      exact Nat.noConfusion E
    obtain ⟨a0,A⟩:=G.1
    obtain ⟨n0,N⟩:=G.2.1
    change a.val=d*a0 at A
    change n.succ=d*n0 at N
    have hn0:0<n0:=by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,Nat.mul_zero] at N
      exact Nat.noConfusion N
    have G2:greatest (d*a0) (d*n0) d:=A ▸ N ▸ G
    have H:=gcdScaledCoprimeXCF d a0 n0 hd hn0 G2
    let v:=zunitOfNatCF S C n0 a0 H
    have D:n0∣n.succ:=⟨d,N.trans (Nat.mul_comm _ _)⟩
    obtain ⟨u,U⟩:=zunitsMapSurjectiveCF S C n.succ n0 Nat.noConfusion D v
    have V:=congrArg (fun w:zunits n0=>w.val) U
    change zcast n0 u.val.val=zcast n0 a0 at V
    have E:= (natCastEqCF S n0 u.val.val a0).mp V
    have F:(d*u.val.val)%n.succ=(d*a0)%n.succ:=(congrArg (fun t=> (d*u.val.val)%t) N).trans ((scaledModXCF d n0 _ _ E).trans (congrArg (fun t=>(d*a0)%t) N.symm))
    refine ⟨d,G.2.1,u.val,⟨u,rfl⟩,?_⟩
    calc
      _ = zcast n.succ a.val := ((signedCastNatCF _ _).symm.trans (castRightInverseCF S n.succ a)).symm
      _ = zcast n.succ (d*a0) := congrArg (zcast n.succ) A
      _ = zcast n.succ (d*u.val.val) := ((natCastEqCF S n.succ _ _).mpr F).symm
      _ = zmul n.succ (zcast n.succ d) (zcast n.succ u.val.val) := zcastMulCF S _ _ _
      _ = zmul n.succ (zcast n.succ d) u.val := congrArg (zmul n.succ (zcast n.succ d)) ((signedCastNatCF _ _).symm.trans (castRightInverseCF S n.succ u.val))
      _ = _ := zmulCommCF n.succ _ _

end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.gcdScaledCoprimeXCF
#print axioms Peanlib.ZModInt.scaledModXCF
#print axioms Peanlib.ZModInt.zmodUnitMulDivisorCF
#print axioms Peanlib.ZModInt.dvdAddCancelXCF
#print axioms Peanlib.ZModInt.coprimeLiftXCF
#print axioms Peanlib.ZModInt.zunitsMapSurjectiveCF
#print axioms Peanlib.ZModInt.primeFromNoSmallXCF
#print axioms Peanlib.ZModInt.primeDecMap
#print axioms Peanlib.ZModInt.primeDivisorExistsXCF
#print axioms Peanlib.ZModInt.selectedProduct
#print axioms Peanlib.ZModInt.selectedDvdProductCF
#print axioms Peanlib.ZModInt.unselectedNotDvdProductCF
#print axioms Peanlib.ZModInt.zcastMapIntCF
#print axioms Peanlib.ZModInt.zcastMapMulCF
#print axioms Peanlib.ZModInt.zcastSurjectiveCF
#print axioms Peanlib.ZModInt.zmodMapHom
#print axioms Peanlib.ZModInt.zunitsMap
#print axioms Peanlib.ZModInt.zunitCastDvdCF
#print axioms Peanlib.ZModInt.zunitsEqCF
