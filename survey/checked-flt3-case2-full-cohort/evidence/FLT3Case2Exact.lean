import FLT3Case2Replay
import FLT3Case1Exact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FLT3Case2Exact
open Peanlib.SignedEncoding Peanlib.Compare Peanlib.FLT3Case1Exact
abbrev CN (a b:Nat) := ∀ k:Nat,nDvd k a→nDvd k b→k=1
abbrev NX (P:Nat→Prop) := (∀ x:Nat,P x→False)→False
abbrev BZ (a b:Nat) := NX (fun x=>NX (fun y=>NX (fun u=>NX (fun v=>a*x+b*y=a*u+b*v+1))))
abbrev RC (a b:Int) := ∃ x y:Int, Int.add (Int.mul x a) (Int.mul y b)=1
abbrev RH := ∀ a b c:Int,c≠0→¬(3:Int)∣a→¬(3:Int)∣b→(3:Int)∣c→RC a b→Int.add (Int.pow a 3) (Int.pow b 3)≠Int.pow c 3
abbrev HG := ∀ ap an bp bn cp cn:Nat,
  Normal ⟨ap,an⟩→Normal ⟨bp,bn⟩→Normal ⟨cp,cn⟩→
  cp+cn≠0→¬nDvd 3 (ap+an)→¬nDvd 3 (bp+bn)→nDvd 3 (cp+cn)→CN (ap+an) (bp+bn)→
  ¬ Eqv (rawAdd (cubeC ⟨ap,an⟩) (cubeC ⟨bp,bn⟩)) (cubeC ⟨cp,cn⟩)
abbrev oneC : Code := ⟨1,0⟩
theorem coefficients (a b:Nat) (h:CN a b) : BZ a b := by
  intro no
  exact FLT3Case2Replay.exportedNegative (fun _ t=>t (fun _ t=>t (fun f _=>f a b h no)))
def adj (a:Int) (p n:Nat) : Code :=
  match a with
  | .ofNat _ => ⟨p,n⟩
  | .negSucc _ => ⟨n,p⟩
theorem adjMul (a:Int) (p n:Nat) : rawMul (adj a p n) (encode a)=⟨a.natAbs*p,a.natAbs*n⟩ := by
  cases a with
  | ofNat m =>
    change (⟨p*m+n*0,n*m+p*0⟩:Code)=⟨m*p,m*n⟩
    rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero,Nat.mul_comm p m,Nat.mul_comm n m]
  | negSucc m =>
    change (⟨n*0+p*(m+1),p*0+n*(m+1)⟩:Code)=⟨(m+1)*p,(m+1)*n⟩
    rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.zero_add,Nat.mul_comm p (m+1),Nat.mul_comm n (m+1)]
theorem readCoeff (a b:Int) (x y u v:Nat) (e:a.natAbs*x+b.natAbs*y=a.natAbs*u+b.natAbs*v+1) : RC a b := by
  have p : Eqv (rawAdd (rawMul (adj a x u) (encode a)) (rawMul (adj b y v) (encode b))) oneC := by
    rw [adjMul,adjMul]
    exact e
  have q:decode (rawAdd (rawMul (adj a x u) (encode a)) (rawMul (adj b y v) (encode b)))=decode oneC:=(eqv_iff _ _).mp p
  rw [rawAdd_correct,rawMul_correct,rawMul_correct,decode_encode,decode_encode] at q
  exact ⟨decode (adj a x u),decode (adj b y v),q⟩
theorem coRun (a b:Int) (h:CN a.natAbs b.natAbs) (k:RC a b→False) : False :=
  coefficients a.natAbs b.natAbs h (fun x l=>l (fun y l=>l (fun u l=>l (fun v e=>k (readCoeff a b x y u v e)))))
theorem cubeGeneral (a:Code) (h:Normal a) : decode (cubeC a)=Int.pow (decode a) 3 := by
  have e:=cubeRead (decode a)
  rw [encode_decode a h] at e
  exact e
theorem rawHGraph (h:RH) : HG := by
  intro ap an bp bn cp cn ha hb hc hcn h3a h3b h3c hcop eq
  let A:Code:=⟨ap,an⟩
  let B:Code:=⟨bp,bn⟩
  let C:Code:=⟨cp,cn⟩
  let a:=decode A
  let b:=decode B
  let c:=decode C
  have ma:a.natAbs=ap+an:=natAbs_correct A ha
  have mb:b.natAbs=bp+bn:=natAbs_correct B hb
  have mc:c.natAbs=cp+cn:=natAbs_correct C hc
  have nz:c≠0:=fun e=>hcn (mc.symm.trans (congrArg Int.natAbs e))
  have na:¬(3:Int)∣a:=by
    intro e
    apply h3a
    apply (nDvdIff _ _).mpr
    rw [←ma]
    exact absFromDvd3 a e
  have nb:¬(3:Int)∣b:=by
    intro e
    apply h3b
    apply (nDvdIff _ _).mpr
    rw [←mb]
    exact absFromDvd3 b e
  have dc:(3:Int)∣c:=by
    apply dvd3FromAbs
    rw [mc]
    exact (nDvdIff _ _).mp h3c
  have co:CN a.natAbs b.natAbs:=by rw [ma,mb]; exact hcop
  have F:decode (rawAdd (cubeC A) (cubeC B))=decode (cubeC C):=(eqv_iff _ _).mp eq
  rw [rawAdd_correct,cubeGeneral A ha,cubeGeneral B hb,cubeGeneral C hc] at F
  exact coRun a b co (fun co=>h a b c nz na nb dc co F)
theorem fullReduction (h:HG) (a b c:Nat) (ha:a≠0) (hb:b≠0) (hc:c≠0) : cube a+cube b≠cube c := by
  intro e
  exact FLT3Case2Replay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ f=>f h a b c ha hb hc e)))
theorem exactReduction (h:RH) : ∀ a b c:Nat,a≠0→b≠0→c≠0→Nat.pow a 3+Nat.pow b 3≠Nat.pow c 3 := by
  intro a b c ha hb hc e
  rw [natCubePow a,natCubePow b,natCubePow c] at e
  exact fullReduction (rawHGraph h) a b c ha hb hc e
end Peanlib.FLT3Case2Exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := (Name.str (Name.num `_private.Mathlib.NumberTheory.FLT.Three 0) "fermatLastTheoremThree_of_three_dvd_only_c")
  unless source.toString == "_private.Mathlib.NumberTheory.FLT.Three.0.fermatLastTheoremThree_of_three_dvd_only_c" do throwError "source name mismatch"
  let proof := `Peanlib.FLT3Case2Exact.exactReduction
  let o ← getConstInfo source
  let p ← getConstInfo proof
  let mut deps:Array Name := #[]
  for d in o.type.getUsedConstants do
    for ax in ← collectAxioms d do
      unless deps.contains ax do deps:=deps.push ax
  let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}: {← ppExpr o.type} vs {← ppExpr p.type}"
  let ax ← collectAxioms proof
  unless ax.isEmpty do throwError "axioms {proof}: {ax}"
  logInfo m!"normalized exact zero-axiom {source} <- {proof}; raw source deps {deps}"
