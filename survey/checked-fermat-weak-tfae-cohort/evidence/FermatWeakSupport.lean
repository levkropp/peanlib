import FermatIntEquivSupport
import IntPrimeSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatWeak
open Peanlib.IntUnit Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntXgcd Peanlib.Compare Peanlib.ENatPow Peanlib.FermatBasic Peanlib.FermatIntEquiv Peanlib.SignedMagnitude Peanlib.SignedEncoding
abbrev Mag (a b c:Nat) : Prop := nPair (a=b) (a=c)
theorem magIff (a b c:Nat) : Mag a b c ↔ a=b∧a=c := nAndIff Iff.rfl Iff.rfl
abbrev WN (n:Nat) : Prop := ∀ a b c x y z:Nat,a≠0→b≠0→c≠0→PowG a n x→PowG b n y→PowG c n z→x+y=z→Mag a b c
abbrev WZ (n:Nat) : Prop := ∀ a b c x y z r ap an bp bn cp cn:Nat,
  a≠0→b≠0→c≠0→PowG a n x→PowG b n y→PowG c n z→nRem n 2 r→GP r x ap an→GP r y bp bn→GP r z cp cn→
  (ap+bp)+cn=(an+bn)+cp→Mag a b c
abbrev WNF (n:Nat) : Prop := ∀ a b c:Nat,a≠0→b≠0→c≠0→Nat.pow a n+Nat.pow b n=Nat.pow c n→
  ∃ d x y z:Nat,(a=x*d∧b=y*d∧c=z*d)∧(znatUnit x∧znatUnit y∧znatUnit z)
abbrev WIF (n:Nat) : Prop := ∀ a b c:Int,a≠0→b≠0→c≠0→Int.add (Int.pow a n) (Int.pow b n)=Int.pow c n→
  ∃ d x y z:Int,(a=x*d∧b=y*d∧c=z*d)∧(iUnit x∧iUnit y∧iUnit z)
theorem natUnitsMagnitude {a b c:Nat} (H:∃ d x y z:Nat,(a=x*d∧b=y*d∧c=z*d)∧(znatUnit x∧znatUnit y∧znatUnit z)) : Mag a b c := by
  obtain ⟨d,x,y,z,⟨ha,hb,hc⟩,ux,uy,uz⟩:=H
  have ax : a=d:=ha.trans ((congrArg (·*d) ((znatUnitOneCF x).mp ux)).trans (Nat.one_mul d))
  have bx : b=d:=hb.trans ((congrArg (·*d) ((znatUnitOneCF y).mp uy)).trans (Nat.one_mul d))
  have cx : c=d:=hc.trans ((congrArg (·*d) ((znatUnitOneCF z).mp uz)).trans (Nat.one_mul d))
  exact (magIff _ _ _).mpr ⟨ax.trans bx.symm,ax.trans cx.symm⟩
theorem nativeWeakNatGraph {n:Nat} (H:WNF n) : WN n := by
  intro a b c x y z ha hb hc hx hy hz e
  have ex:Nat.pow a n=x := ((powGraph a n x).mp hx).symm
  have ey:Nat.pow b n=y := ((powGraph b n y).mp hy).symm
  have ez:Nat.pow c n=z := ((powGraph c n z).mp hz).symm
  exact natUnitsMagnitude (H a b c ha hb hc ((congrArg₂ (·+·) ex ey).trans (e.trans ez.symm)))
theorem graphWeakNatNative {n:Nat} (H:WN n) : WNF n := by
  intro a b c ha hb hc e
  obtain ⟨ab,ac⟩ := (magIff _ _ _).mp (H a b c _ _ _ ha hb hc (powReal _ _) (powReal _ _) (powReal _ _) e)
  exact ⟨a,1,1,1,⟨(Nat.one_mul a).symm,ab.symm.trans (Nat.one_mul a).symm,ac.symm.trans (Nat.one_mul a).symm⟩,⟨(znatUnitOneCF 1).mpr rfl,(znatUnitOneCF 1).mpr rfl,(znatUnitOneCF 1).mpr rfl⟩⟩
abbrev unitMag (a:Int) : iUnit a↔a.natAbs=1 :=
  intUnitMagCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative a
theorem signedUnitsMagnitude {a b c:Int} (H:∃ d x y z:Int,(a=x*d∧b=y*d∧c=z*d)∧(iUnit x∧iUnit y∧iUnit z)) : Mag a.natAbs b.natAbs c.natAbs := by
  obtain ⟨d,x,y,z,⟨ha,hb,hc⟩,ux,uy,uz⟩:=H
  have magD (a x:Int) (h:a=x*d) (u:iUnit x):a.natAbs=d.natAbs :=
    (congrArg Int.natAbs h).trans ((natAbsMulCF x d).trans ((congrArg (·*d.natAbs) ((unitMag x).mp u)).trans (Nat.one_mul _)))
  exact (magIff _ _ _).mpr ⟨(magD a x ha ux).trans (magD b y hb uy).symm,(magD a x ha ux).trans (magD c z hc uz).symm⟩
theorem unitScale (a:Int) : ∃ u:Int,a=Int.mul u (Int.ofNat a.natAbs) ∧ iUnit u := by
  cases a with
  | ofNat k=>exact ⟨1,((intMulCommXCF 1 (Int.ofNat k)).trans (intMulOneCF _)).symm,(unitMag 1).mpr rfl⟩
  | negSucc k=>
    have e:Int.mul (-1) (Int.ofNat k.succ)=Int.negSucc k := by
      change Int.negOfNat (1*k.succ)=Int.negSucc k
      rw [Nat.one_mul];rfl
    exact ⟨-1,e.symm,(unitMag (-1)).mpr rfl⟩
theorem nativeWeakSignedGraph {n:Nat} (H:WIF n) : WZ n := by
  intro a b c x y z r ap an bp bn cp cn ha hb hc hx hy hz hr hap hbp hcp he
  obtain ⟨A,ha0,ma,hA⟩ := signedPowerWitness a n r x ap an ha hr hx hap
  obtain ⟨B,hb0,mb,hB⟩ := signedPowerWitness b n r y bp bn hb hr hy hbp
  obtain ⟨C,hc0,mc,hC⟩ := signedPowerWitness c n r z cp cn hc hr hz hcp
  have eqs : Eqv (rawAdd ⟨ap,an⟩ ⟨bp,bn⟩) ⟨cp,cn⟩ := he
  have E := (eqv_iff _ _).mp eqs
  have E1 : Int.add (Int.pow A n) (Int.pow B n)=decode (rawAdd ⟨ap,an⟩ ⟨bp,bn⟩) :=
    (congrArg (·+Int.pow B n) hA.symm).trans ((congrArg (decode ⟨ap,an⟩+·) hB.symm).trans (rawAdd_correct _ _).symm)
  exact ma ▸ mb ▸ mc ▸ signedUnitsMagnitude (H A B C ha0 hb0 hc0 (E1.trans (E.trans hC)))
theorem absNonzero (a:Int) (h:a≠0) : a.natAbs≠0 := by
  cases a with
  | ofNat k=>exact fun e=>h (congrArg Int.ofNat e)
  | negSucc k=>exact Nat.noConfusion
theorem graphWeakSignedNative {n:Nat} (H:WZ n) : WIF n := by
  intro a b c ha hb hc h
  let r : Nat := n%2
  let p := encode (Int.pow a n)
  let q := encode (Int.pow b n)
  let t := encode (Int.pow c n)
  have e : Eqv (rawAdd p q) t := (eqv_iff _ _).mpr ((rawAdd_correct p q).trans
    ((congrArg (·+decode q) (decode_encode (Int.pow a n))).trans
      ((congrArg (Int.pow a n+·) (decode_encode (Int.pow b n))).trans (h.trans (decode_encode (Int.pow c n)).symm))))
  have hr : nRem n 2 r := (nmodIff _ _ _).mpr rfl
  obtain ⟨ab,ac⟩ := (magIff _ _ _).mp (H a.natAbs b.natAbs c.natAbs _ _ _ r p.pos p.neg q.pos q.neg t.pos t.neg
    (absNonzero a ha) (absNonzero b hb) (absNonzero c hc)
    (powReal a.natAbs n) (powReal b.natAbs n) (powReal c.natAbs n) hr
    (powerView a n r hr) (powerView b n r hr) (powerView c n r hr) e)
  obtain ⟨u,eu,hu⟩ := unitScale a
  obtain ⟨v,ev,hv⟩ := unitScale b
  obtain ⟨w,ew,hw⟩ := unitScale c
  exact ⟨Int.ofNat a.natAbs,u,v,w,⟨eu,ev.trans (congrArg (fun x=>Int.mul v (Int.ofNat x)) ab.symm),ew.trans (congrArg (fun x=>Int.mul w (Int.ofNat x)) ac.symm)⟩,hu,hv,hw⟩
end Peanlib.FermatWeak
#print axioms Peanlib.FermatWeak.nativeWeakNatGraph
#print axioms Peanlib.FermatWeak.graphWeakNatNative
#print axioms Peanlib.FermatWeak.nativeWeakSignedGraph
#print axioms Peanlib.FermatWeak.graphWeakSignedNative
