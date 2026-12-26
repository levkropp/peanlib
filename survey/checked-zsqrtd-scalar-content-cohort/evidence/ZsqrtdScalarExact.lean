import ZsqrtdScalarReplay
import ZsqrtdUnitExact
import ZsqrtdNonsquareSupport
import Fermat42AuxSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdScalarExact
open Peanlib.ZsqrtdUnitSupport Peanlib.ZsqrtdUnitExact Peanlib.SignedEncoding Peanlib.Compare Peanlib.SignedMagnitude Peanlib.GaussianUnitSupport Peanlib.GaussianEuclidCoordinate Peanlib.Fermat42Aux
abbrev mag (a:Code) := a.pos+a.neg
abbrev nx (P:Nat→Prop) := (∀ n:Nat,P n→False)→False
abbrev SD (z a:Code) := nx (fun p=>nx (fun n=>nPair (p*n=0) (Eqv (rawMul z ⟨p,n⟩) a)))
abbrev QD (z a b:Code) := nx (fun p=>nx (fun n=>nx (fun r=>nx (fun s=>nPair (p*n=0) (nPair (r*s=0) (nPair (Eqv (rawMul z ⟨p,n⟩) a) (Eqv (rawMul z ⟨r,s⟩) b)))))))
abbrev G (a b g:Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀ k:Nat,nDvd k a→nDvd k b→nDvd k g))
abbrev C (a b:Nat) := ∀ k:Nat,nDvd k a→nDvd k b→k=1
theorem encMag (a:Int) : mag (encode a)=a.natAbs := by
  exact (natAbs_correct _ (encode_normal a)).symm.trans (congrArg Int.natAbs (decode_encode a))
theorem mulGraph' (a b c:Int) (h:a*b=c) : Eqv (rawMul (encode a) (encode b)) (encode c) := by
  apply (eqv_iff _ _).mpr
  rw [rawMul_correct,decode_encode,decode_encode,decode_encode,h]
theorem mulRead (a c:Int) (b:Code) (h:Eqv (rawMul (encode a) b) (encode c)) : c=a*decode b := by
  have e:decode (rawMul (encode a) b)=decode (encode c):=(eqv_iff _ _).mp h
  rw [rawMul_correct,decode_encode,decode_encode] at e
  exact e.symm
theorem sdOf (a b:Int) (h:a∣b) : SD (encode a) (encode b) := by
  obtain ⟨q,e⟩:=h
  intro k
  exact k (encode q).pos (fun l=>l (encode q).neg (fun m=>m (encode_normal q) (mulGraph' a q b e.symm)))
theorem sdTo (a b:Int) (h:SD (encode a) (encode b)) : a∣b := by
  apply (dvdMagnitudeCF a b).mpr
  apply Stable.take
  intro no
  exact h (fun p k=>k (fun n l=>l (fun _ eq=>no ((dvdMagnitudeCF a b).mp ⟨decode ⟨p,n⟩,mulRead a b ⟨p,n⟩ eq⟩))))
abbrev qCast (d z:Int) : Zsqrtd d := ⟨z,0⟩
abbrev qDvd {d:Int} (a b:Zsqrtd d) := ∃ w:Zsqrtd d,b=a*w
theorem scalarRe {d:Int} (z:Int) (x:Zsqrtd d) : ((qCast d z)*x).re=z*x.re := by
  change z*x.re+d*0*x.im=z*x.re
  change Int.add (z*x.re) (d*0*x.im)=z*x.re
  rw [Int.mul_zero,intZeroMul]
  exact Peanlib.SignedDiv.addZeroCF _
theorem scalarIm {d:Int} (z:Int) (x:Zsqrtd d) : ((qCast d z)*x).im=z*x.im := by
  change z*x.im+0*x.re=z*x.im
  change Int.add (z*x.im) (0*x.re)=z*x.im
  rw [intZeroMul]
  exact Peanlib.SignedDiv.addZeroCF _
theorem qdOf {d:Int} (z:Int) (a:Zsqrtd d) (h:qDvd (qCast d z) a) : QD (encode z) (qRe a) (qIm a) := by
  obtain ⟨w,e⟩:=h
  have r:z*w.re=a.re:=(scalarRe z w).symm.trans (congrArg Zsqrtd.re e.symm)
  have i:z*w.im=a.im:=(scalarIm z w).symm.trans (congrArg Zsqrtd.im e.symm)
  intro k
  exact k (qRe w).pos (fun l=>l (qRe w).neg (fun m=>m (qIm w).pos (fun n=>n (qIm w).neg (fun o=>o (encode_normal _) (fun p=>p (encode_normal _) (fun q=>q (mulGraph' _ _ _ r) (mulGraph' _ _ _ i)))))))
theorem first (z a b:Code) : nPair (QD z a b→nPair (SD z a) (SD z b)) (nPair (SD z a) (SD z b)→QD z a b) := by
  intro no
  exact ZsqrtdScalarReplay.exportedNegative (fun f _=>f z.pos z.neg a.pos a.neg b.pos b.neg no)
theorem qdTo {d:Int} (z:Int) (a:Zsqrtd d) (h:QD (encode z) (qRe a) (qIm a)) : qDvd (qCast d z) a := by
  have pair : nPair (SD (encode z) (qRe a)) (SD (encode z) (qIm a)) := fun no=>first (encode z) (qRe a) (qIm a) (fun f _=>f h no)
  have hr : SD (encode z) (qRe a) := by intro no;exact pair (fun h _=>h no)
  have hi : SD (encode z) (qIm a) := by intro no;exact pair (fun _ h=>h no)
  obtain ⟨r,er⟩:=sdTo z a.re hr
  obtain ⟨i,ei⟩:=sdTo z a.im hi
  exact ⟨⟨r,i⟩,ext (er.trans (scalarRe z ⟨r,i⟩).symm) (ei.trans (scalarIm z ⟨r,i⟩).symm)⟩
theorem exactDvd {d:Int} (z:Int) (a:Zsqrtd d) : qDvd (qCast d z) a↔z∣a.re ∧ z∣a.im := by
  constructor
  · intro h
    have pair : nPair (SD (encode z) (qRe a)) (SD (encode z) (qIm a)) := fun no=>first (encode z) (qRe a) (qIm a) (fun f _=>f (qdOf z a h) no)
    exact ⟨sdTo z a.re (fun no=>pair (fun h _=>h no)),sdTo z a.im (fun no=>pair (fun _ h=>h no))⟩
  · intro h
    apply qdTo z a
    intro no
    exact first (encode z) (qRe a) (qIm a) (fun _ f=>f (fun k=>k (sdOf z a.re h.1) (sdOf z a.im h.2)) no)
theorem second (z a:Code) : nPair (QD z a zeroC→SD z a) (SD z a→QD z a zeroC) := by
  intro no
  exact ZsqrtdScalarReplay.exportedNegative (fun _ h=>h (fun f _=>f z.pos z.neg a.pos a.neg no))
theorem exactCastDvd {d:Int} (a b:Int) : qDvd (qCast d a) (qCast d b)↔a∣b := by
  constructor
  · intro h
    apply sdTo a b
    intro no
    exact second (encode a) (encode b) (fun f _=>f (qdOf a (qCast d b) h) no)
  · intro h
    apply qdTo a (qCast d b)
    intro no
    exact second (encode a) (encode b) (fun _ f=>f (sdOf a b h) no)
theorem cancelGraph (z a b u v:Code) (hz:Normal z) (hne:mag z≠0) (ha:Eqv (rawMul z a) (rawMul z u)) (hb:Eqv (rawMul z b) (rawMul z v)) : nPair (Eqv a u) (Eqv b v) := by
  intro no
  exact ZsqrtdScalarReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun f _=>f z.pos z.neg a.pos a.neg b.pos b.neg u.pos u.neg v.pos v.neg hz hne ha hb no)))
theorem exactCancel {d:Int} {a:Int} {b c:Zsqrtd d} (ha:a≠0) (h:(qCast d a)*b=(qCast d a)*c) : b=c := by
  have hr:a*b.re=a*c.re:=(scalarRe a b).symm.trans ((congrArg Zsqrtd.re h).trans (scalarRe a c))
  have hi:a*b.im=a*c.im:=(scalarIm a b).symm.trans ((congrArg Zsqrtd.im h).trans (scalarIm a c))
  have ur:Eqv (rawMul (encode a) (qRe b)) (rawMul (encode a) (qRe c)) := by
    apply (eqv_iff _ _).mpr
    rw [rawMul_correct,rawMul_correct,decode_encode,decode_encode,decode_encode,hr]
  have ui:Eqv (rawMul (encode a) (qIm b)) (rawMul (encode a) (qIm c)) := by
    apply (eqv_iff _ _).mpr
    rw [rawMul_correct,rawMul_correct,decode_encode,decode_encode,decode_encode,hi]
  have nz:mag (encode a)≠0:=fun e=>ha ((natAbsZeroCF a).mp ((encMag a).symm.trans e))
  have q:=cancelGraph (encode a) (qRe b) (qIm b) (qRe c) (qIm c) (encode_normal _) nz ur ui
  obtain ⟨er,ei⟩:=(nAndIff Iff.rfl Iff.rfl).mp q
  have rr:decode (qRe b)=decode (qRe c):=(eqv_iff _ _).mp er
  have ii:decode (qIm b)=decode (qIm c):=(eqv_iff _ _).mp ei
  rw [decode_encode,decode_encode] at rr ii
  exact ext rr ii
theorem gcdZeroGraph (a b g:Nat) (h:G a b g) : nPair (g=0→nPair (a=0) (b=0)) (nPair (a=0) (b=0)→g=0) := by
  intro no
  exact ZsqrtdScalarReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun f _=>f a b g h no))))
theorem gcdPosGraph (a b g:Nat) (h:G a b g) : nPair (nle 1 g→¬nPair (a=0) (b=0)) ((¬nPair (a=0) (b=0))→nle 1 g) := by
  intro no
  exact ZsqrtdScalarReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun f _=>f a b g h no)))))
theorem gReal (a b:Nat) : G a b (Nat.gcd a b) := (nGcdIff _ _ _).mpr rfl
theorem exactGcdZero {d:Int} (a:Zsqrtd d) : Int.gcd a.re a.im=0↔a=0 := by
  have g:=gcdZeroGraph a.re.natAbs a.im.natAbs (Int.gcd a.re a.im) (gReal _ _)
  constructor
  · intro h
    have p:nPair (a.re.natAbs=0) (a.im.natAbs=0):=fun no=>g (fun f _=>f h no)
    exact (Peanlib.ZsqrtdNonsquare.magZero a).mp ((nAndIff Iff.rfl Iff.rfl).mp p)
  · intro h
    apply Stable.take
    intro no
    exact g (fun _ f=>no (f ((nAndIff Iff.rfl Iff.rfl).mpr ((Peanlib.ZsqrtdNonsquare.magZero a).mpr h))))
theorem exactGcdPos {d:Int} (a:Zsqrtd d) : 0<Int.gcd a.re a.im↔a≠0 := by
  have g:=gcdPosGraph a.re.natAbs a.im.natAbs (Int.gcd a.re a.im) (gReal _ _)
  constructor
  · intro h e
    exact g (fun f _=>f ((nltIff 0 _).mpr h) ((nAndIff Iff.rfl Iff.rfl).mpr ((Peanlib.ZsqrtdNonsquare.magZero a).mpr e)))
  · intro h
    apply Stable.take
    intro no
    exact g (fun _ f=>no ((nltIff 0 _).mp (f (fun p=>h ((Peanlib.ZsqrtdNonsquare.magZero a).mp ((nAndIff Iff.rfl Iff.rfl).mp p))))))
theorem contentGraph (a b g r s:Nat) (hg:G a b g) (hp:0<g) (hr:g*r=a) (hs:g*s=b) : C r s := by
  intro k h1 h2
  apply Stable.take
  intro no
  exact ZsqrtdScalarReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun f _=>no (f a b g r s hg ((nltIff 0 g).mpr hp) hr hs k h1 h2)))))))
theorem scaleSigned (v:Int) (g r:Nat) (h:g*r=v.natAbs) : ∃ q:Int,v=(Int.ofNat g)*q∧q.natAbs=r := by
  cases v with
  | ofNat n =>
    exact ⟨Int.ofNat r,(congrArg Int.ofNat h).symm,rfl⟩
  | negSucc n =>
    refine ⟨-(Int.ofNat r),?_,natAbsNegOfNatCF r⟩
    rw [mulNegRight]
    exact (congrArg (fun t:Nat=>-(Int.ofNat t)) h).symm
theorem exactContent {d:Int} {a:Zsqrtd d} (hp:0<Int.gcd a.re a.im) : ∃ b:Zsqrtd d,a=qCast d (Int.ofNat (Int.gcd a.re a.im))*b∧RC b.re b.im := by
  let g:=Int.gcd a.re a.im
  have h:=gcdGreatest a.re.natAbs a.im.natAbs
  obtain ⟨r,hr⟩:=h.1
  obtain ⟨s,hs⟩:=h.2.1
  obtain ⟨qr,eqr,mr⟩:=scaleSigned a.re g r hr.symm
  obtain ⟨qs,eqs,ms⟩:=scaleSigned a.im g s hs.symm
  have cop:C r s:=contentGraph a.re.natAbs a.im.natAbs g r s (gReal _ _) hp hr.symm hs.symm
  have co:RC qr qs:= (coGraph qr qs).mp (by rw [mr,ms];exact cop)
  exact ⟨⟨qr,qs⟩,ext (eqr.trans (scalarRe (Int.ofNat g) ⟨qr,qs⟩).symm) (eqs.trans (scalarIm (Int.ofNat g) ⟨qr,qs⟩).symm),co⟩
theorem primitiveGraph (d a b u v p q:Code) (ha:Normal a) (hb:Normal b) (hp:Normal p) (hq:Normal q)
    (hr:Eqv (qReRaw d a b u v) p) (hi:Eqv (qImRaw a b u v) q) (hc:C (mag p) (mag q)) : C (mag a) (mag b) := by
  intro k hd he
  apply Stable.take
  intro no
  exact ZsqrtdScalarReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ f=>no (f d.pos d.neg a.pos a.neg b.pos b.neg u.pos u.neg v.pos v.neg p.pos p.neg q.pos q.neg ha hb hp hq hr hi hc k hd he))))))))
theorem exactPrimitive {d:Int} {a b:Zsqrtd d} (hc:RC a.re a.im) (h:qDvd b a) : RC b.re b.im := by
  obtain ⟨w,e⟩:=h
  have hr:=reMulGraph b w
  have hi:=imMulGraph b w
  rw [←e] at hr hi
  have cg:C (mag (qRe a)) (mag (qIm a)):=by rw [encMag,encMag]; exact (coGraph a.re a.im).mpr hc
  have cp:=primitiveGraph (encode d) (qRe b) (qIm b) (qRe w) (qIm w) (qRe a) (qIm a) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) hr hi cg
  apply (coGraph b.re b.im).mp
  rw [encMag,encMag] at cp
  exact cp
end Peanlib.ZsqrtdScalarExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[ (`Zsqrtd.intCast_dvd,`Peanlib.ZsqrtdScalarExact.exactDvd),(`Zsqrtd.intCast_dvd_intCast,`Peanlib.ZsqrtdScalarExact.exactCastDvd),(`Zsqrtd.eq_of_smul_eq_smul_left,`Peanlib.ZsqrtdScalarExact.exactCancel),(`Zsqrtd.gcd_eq_zero_iff,`Peanlib.ZsqrtdScalarExact.exactGcdZero),(`Zsqrtd.gcd_pos_iff,`Peanlib.ZsqrtdScalarExact.exactGcdPos),(`Zsqrtd.exists_coprime_of_gcd_pos,`Peanlib.ZsqrtdScalarExact.exactContent),(`Zsqrtd.isCoprime_of_dvd_isCoprime,`Peanlib.ZsqrtdScalarExact.exactPrimitive)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let mut deps : Array Name := #[]
    for d in o.type.getUsedConstants do
      for ax in ← collectAxioms d do
        unless deps.contains ax do deps:=deps.push ax
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}: {← ppExpr o.type} vs {← ppExpr p.type}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}; raw source deps {deps}"
