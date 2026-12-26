import ZsqrtdOrderReplay
import ZsqrtdUnitExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdOrderExact
open Peanlib.ZsqrtdUnitSupport Peanlib.ZsqrtdUnitExact Peanlib.SignedEncoding Peanlib.Compare
abbrev S (a c b d:Nat) := c*a*a≤d*b*b
abbrev SG (a c b d:Nat) := nle (c*a*a) (d*b*b)
instance sgStable (a c b d:Nat) : Stable (SG a c b d) := by unfold SG nle; infer_instance
abbrev NG (c d:Nat) (a b:Code) := nPair (a.neg≠0→b.neg=0) (nPair (a.neg≠0→SG a.neg d b.pos c) (b.neg≠0→SG b.neg c a.pos d))
abbrev NP (c d:Nat) (a b:Code) := (a.neg≠0→b.neg=0)∧(a.neg≠0→S a.neg d b.pos c)∧(b.neg≠0→S b.neg c a.pos d)
abbrev pc (a:Nat):Code := ⟨a,0⟩
abbrev nc (a:Nat):Code := ⟨0,a⟩
theorem encNegNat (a:Nat) : encode (-Int.ofNat a)=nc a := by cases a <;> rfl
theorem graphParts (c d:Nat) (a b:Code) : NG c d a b↔NP c d a b :=
  nAndIff Iff.rfl (nAndIff (imp_congr Iff.rfl (nleIff _ _)) (imp_congr Iff.rfl (nleIff _ _)))
theorem rawParts (c d:Nat) (a b:Int) : NP c d (encode a) (encode b) ↔ Zsqrtd.Nonnegg c d a b := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      exact ⟨fun _=>True.intro,fun _=>⟨fun h=>False.elim (h rfl),fun h=>False.elim (h rfl),fun h=>False.elim (h rfl)⟩⟩
    | negSucc b =>
      exact ⟨fun h=>h.2.2 (fun h=>Nat.noConfusion h),fun h=>⟨fun h=>False.elim (h rfl),fun h=>False.elim (h rfl),fun _=>h⟩⟩
  | negSucc a =>
    cases b with
    | ofNat b =>
      exact ⟨fun h=>h.2.1 (fun h=>Nat.noConfusion h),fun h=>⟨fun _=>rfl,fun _=>h,fun h=>False.elim (h rfl)⟩⟩
    | negSucc b =>
      exact ⟨fun h=>Nat.noConfusion (h.1 (fun h=>Nat.noConfusion h)),fun h=>False.elim h⟩
theorem graphIff (c d:Nat) (a b:Int) : NG c d (encode a) (encode b)↔Zsqrtd.Nonnegg c d a b :=
  (graphParts c d _ _).trans (rawParts c d a b)
theorem positive (c d a b:Nat) : NG c d (pc a) (pc b) := by
  intro no
  exact ZsqrtdOrderReplay.exportedNegative (fun _ g=>g (fun f _=>f c d a b no))
theorem negPos (c d a b:Nat) : nPair (NG c d (nc a) (pc b)→SG a d b c) (SG a d b c→NG c d (nc a) (pc b)) := by
  intro no
  exact ZsqrtdOrderReplay.exportedNegative (fun _ g=>g (fun _ g=>g (fun f _=>f c d a b no)))
theorem posNeg (c d a b:Nat) : nPair (NG c d (pc a) (nc b)→SG b c a d) (SG b c a d→NG c d (pc a) (nc b)) := by
  intro no
  exact ZsqrtdOrderReplay.exportedNegative (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun f _=>f c d a b no))))
theorem exactNegPos {c d:Nat} {a b:Nat} : Zsqrtd.Nonnegg c d (-Int.ofNat a) (Int.ofNat b) ↔ Zsqrtd.SqLe a d b c := by
  have E := graphIff c d (-Int.ofNat a) (Int.ofNat b)
  rw [encNegNat] at E
  have h:(NG c d (nc a) (pc b)↔SG a d b c):=(nBiIff Iff.rfl Iff.rfl).mp (negPos c d a b)
  exact E.symm.trans (h.trans (nleIff _ _))
theorem exactPosNeg {c d a b:Nat} : Zsqrtd.Nonnegg c d (Int.ofNat a) (-Int.ofNat b) ↔ Zsqrtd.SqLe b c a d := by
  have E := graphIff c d (Int.ofNat a) (-Int.ofNat b)
  rw [encNegNat] at E
  have h:(NG c d (pc a) (nc b)↔SG b c a d):=(nBiIff Iff.rfl Iff.rfl).mp (posNeg c d a b)
  exact E.symm.trans (h.trans (nleIff _ _))
theorem exactRight {c d:Nat} {a:Nat} : ∀ {b:Int},(∀ x:Nat,b= -Int.ofNat x→Zsqrtd.SqLe x c a d)→Zsqrtd.Nonnegg c d (Int.ofNat a) b := by
  intro b h
  cases b with
  | ofNat b => exact (graphIff c d _ _).mp (positive c d a b)
  | negSucc b => exact exactPosNeg.mpr (h (b+1) rfl)
theorem exactLeft {c d:Nat} {b:Nat} {a:Int} (h:∀ x:Nat,a= -Int.ofNat x→Zsqrtd.SqLe x d b c) : Zsqrtd.Nonnegg c d a (Int.ofNat b) := by
  cases a with
  | ofNat a => exact (graphIff c d _ _).mp (positive c d a b)
  | negSucc a => exact exactNegPos.mpr (h (a+1) rfl)
theorem graphCases (c d:Nat) (a b:Code) (h:NG c d a b) : a.neg≠0→b.neg=0 := by
  intro ha
  apply Stable.take
  intro no
  exact ZsqrtdOrderReplay.exportedNegative (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun f _=>no (f c d a.pos a.neg b.pos b.neg h ha))))))
theorem exactCases {d:Nat} : ∀ {a:Zsqrtd (Int.ofNat d)},Zsqrtd.Nonneg a→∃ x y:Nat,a=⟨Int.ofNat x,Int.ofNat y⟩∨a=⟨Int.ofNat x,-Int.ofNat y⟩∨a=⟨-Int.ofNat x,Int.ofNat y⟩ := by
  intro a h
  rcases a with ⟨r,i⟩
  have G := (graphIff d 1 r i).mpr h
  cases r with
  | ofNat r =>
    cases i with
    | ofNat i => exact ⟨r,i,Or.inl rfl⟩
    | negSucc i => exact ⟨r,i+1,Or.inr (Or.inl rfl)⟩
  | negSucc r =>
    cases i with
    | ofNat i => exact ⟨r+1,i,Or.inr (Or.inr rfl)⟩
    | negSucc i => exact False.elim (Nat.noConfusion (graphCases d 1 _ _ G (fun h=>Nat.noConfusion h)))
theorem graphTotal (c d:Nat) (a b:Code) (ha:Normal a) (hb:Normal b) : (¬NG c d a b)→NG c d (rawNeg a) (rawNeg b) := by
  intro hn no
  exact ZsqrtdOrderReplay.exportedNegative (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun f _=>f c d a.pos a.neg b.pos b.neg ha hb hn no)))))))
theorem exactTotal {d:Nat} (a:Zsqrtd (Int.ofNat d)) : Zsqrtd.Nonneg a∨Zsqrtd.Nonneg (-a) := by
  rcases a with ⟨r,i⟩
  have E:=graphIff d 1 r i
  have F:=graphIff d 1 (-r) (-i)
  rw [encNeg,encNeg] at F
  match Zsqrtd.decidableNonnegg d 1 r i with
  | .isTrue h=>exact Or.inl h
  | .isFalse h=>exact Or.inr (F.mp (graphTotal d 1 _ _ (encode_normal _) (encode_normal _) (fun g=>h (E.mp g))))
theorem exactNotSquare (c d y:Nat) (h:0<c) : ¬ Zsqrtd.SqLe (y+1) c 0 d := by
  intro hsq
  exact ZsqrtdOrderReplay.exportedNegative (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun _ g=>g (fun _ f=> f c d y ((nltIff 0 c).mpr h) ((nleIff _ _).mpr hsq))))))))
#print axioms graphParts
#print axioms rawParts
#print axioms Zsqrtd.Nonnegg
#print axioms Zsqrtd.SqLe
#print axioms Nat.succ_ne_zero
#print axioms Peanlib.SignedEncoding.encode
#print axioms graphIff
#print axioms exactNegPos
#print axioms exactTotal
end Peanlib.ZsqrtdOrderExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[ (`Zsqrtd.nonnegg_neg_pos,`Peanlib.ZsqrtdOrderExact.exactNegPos),(`Zsqrtd.nonnegg_pos_neg,`Peanlib.ZsqrtdOrderExact.exactPosNeg),(`Zsqrtd.nonnegg_cases_right,`Peanlib.ZsqrtdOrderExact.exactRight),(`Zsqrtd.nonnegg_cases_left,`Peanlib.ZsqrtdOrderExact.exactLeft),(`Zsqrtd.nonneg_cases,`Peanlib.ZsqrtdOrderExact.exactCases),(`Zsqrtd.nonneg_total,`Peanlib.ZsqrtdOrderExact.exactTotal),(`Zsqrtd.not_sqLe_succ,`Peanlib.ZsqrtdOrderExact.exactNotSquare)] do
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
