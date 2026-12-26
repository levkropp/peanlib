namespace Peanlib.MatrixDetSmall
open Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
abbrev NP (P Q:Prop) := (P→Q→False)→False
def invBit (a b:Nat) : Nat := if b<a then 1 else 0
def sumInv2 (a b:Nat) := 0+invBit a b
def sumInv3 (a b d:Nat) := (0+invBit a b)+invBit a d+invBit b d
def parityTwo (a b:Nat) := sumInv2 a b % 2
def parityThree (a b d:Nat) := sumInv3 a b d % 2
def pSign (r:Nat) : Int := if r=0 then Int.ofNat 1 else Int.negSucc 0
def signTwo (a b:Nat) : Int := pSign (parityTwo a b)
def signThree (a b d:Nat) : Int := pSign (parityThree a b d)
theorem invBitGraph (a b:Nat) : NP (NLt b a→invBit a b=1) (NLe a b→invBit a b=0) := by
  intro reject
  apply reject
  · intro h
    exact if_pos ((nLtIff _ _).mp h)
  · intro h
    exact if_neg (Nat.not_lt_of_ge ((nLeIff _ _).mp h))
theorem parityGraph (n:Nat) : NP (NLt (n%2) 2) (2*(n/2)+n%2=n) := by
  intro reject
  exact reject ((nLtIff _ _).mpr (Nat.mod_lt _ (by decide))) (Peanlib.Compare.splitNat (by decide) n)
theorem parityEmptyPA (c:Cert) : (0:Nat)%2=0 :=
  Decidable.byContradiction (fun no=>c (fun law _=>no (law (0/2) (0%2) (parityGraph 0))))
theorem onlyIndexPA (c:Cert) (i:Nat) (h:i<1) : i=0 :=
  Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun law _=>no (law i ((nLtIff _ _).mpr h)))))
theorem parityClassTwoPA (c:Cert) (a b:Nat) (ha:a<2) (hb:b<2) (hab:a≠b) :
    (a=0∧b=1∧parityTwo a b=0)∨(a=1∧b=0∧parityTwo a b=1) := by
  apply Decidable.byContradiction
  intro no
  apply c
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro law _
  apply law a b (invBit a b) (sumInv2 a b/2) (sumInv2 a b%2) ((nLtIff _ _).mpr ha) ((nLtIff _ _).mpr hb) hab (invBitGraph a b) (parityGraph (sumInv2 a b))
  intro reject
  apply reject
  · intro row
    exact row (fun e0 q0=>q0 (fun e1 er=>no (Or.inl ⟨e0,e1,er⟩)))
  · intro row
    exact row (fun e0 q0=>q0 (fun e1 er=>no (Or.inr (⟨e0,e1,er⟩))))
theorem parityTwo01PA (c:Cert) : parityTwo 0 1=0 := by
  rcases parityClassTwoPA c 0 1 (by decide) (by decide) (by decide) with h|h
  · exact h.2.2
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
theorem parityTwo10PA (c:Cert) : parityTwo 1 0=1 := by
  rcases parityClassTwoPA c 1 0 (by decide) (by decide) (by decide) with h|h
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact h.2.2
theorem parityClassThreePA (c:Cert) (a b d:Nat) (ha:a<3) (hb:b<3) (hd:d<3) (hab:a≠b) (had:a≠d) (hbd:b≠d) :
    (a=0∧b=1∧d=2∧parityThree a b d=0)∨(a=0∧b=2∧d=1∧parityThree a b d=1)∨(a=1∧b=0∧d=2∧parityThree a b d=1)∨(a=1∧b=2∧d=0∧parityThree a b d=0)∨(a=2∧b=0∧d=1∧parityThree a b d=0)∨(a=2∧b=1∧d=0∧parityThree a b d=1) := by
  apply Decidable.byContradiction
  intro no
  apply c
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ law
  apply law a b d (invBit a b) (invBit a d) (invBit b d) (sumInv3 a b d/2) (sumInv3 a b d%2) ((nLtIff _ _).mpr ha) ((nLtIff _ _).mpr hb) ((nLtIff _ _).mpr hd) hab had hbd (invBitGraph a b) (invBitGraph a d) (invBitGraph b d) (parityGraph (sumInv3 a b d))
  intro reject
  apply reject
  · intro row
    exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inl ⟨e0,e1,e2,er⟩))))
  · intro reject
    apply reject
    · intro row
      exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inl ⟨e0,e1,e2,er⟩)))))
    · intro reject
      apply reject
      · intro row
        exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inr (Or.inl ⟨e0,e1,e2,er⟩))))))
      · intro reject
        apply reject
        · intro row
          exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0,e1,e2,er⟩)))))))
        · intro reject
          apply reject
          · intro row
            exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0,e1,e2,er⟩))))))))
          · intro row
            exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e0,e1,e2,er⟩)))))))))
theorem parityThree012PA (c:Cert) : parityThree 0 1 2=0 := by
  rcases parityClassThreePA c 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact h.2.2.2
  · exact False.elim ((by decide : (1:Nat)≠2) h.2.1)
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
  · exact False.elim ((by decide : (0:Nat)≠2) h.1)
  · exact False.elim ((by decide : (0:Nat)≠2) h.1)
theorem parityThree021PA (c:Cert) : parityThree 0 2 1=1 := by
  rcases parityClassThreePA c 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (2:Nat)≠1) h.2.1)
  · exact h.2.2.2
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
  · exact False.elim ((by decide : (0:Nat)≠2) h.1)
  · exact False.elim ((by decide : (0:Nat)≠2) h.1)
theorem parityThree102PA (c:Cert) : parityThree 1 0 2=1 := by
  rcases parityClassThreePA c 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact h.2.2.2
  · exact False.elim ((by decide : (0:Nat)≠2) h.2.1)
  · exact False.elim ((by decide : (1:Nat)≠2) h.1)
  · exact False.elim ((by decide : (1:Nat)≠2) h.1)
theorem parityThree120PA (c:Cert) : parityThree 1 2 0=0 := by
  rcases parityClassThreePA c 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠0) h.2.1)
  · exact h.2.2.2
  · exact False.elim ((by decide : (1:Nat)≠2) h.1)
  · exact False.elim ((by decide : (1:Nat)≠2) h.1)
theorem parityThree201PA (c:Cert) : parityThree 2 0 1=0 := by
  rcases parityClassThreePA c 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (2:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠1) h.1)
  · exact False.elim ((by decide : (2:Nat)≠1) h.1)
  · exact h.2.2.2
  · exact False.elim ((by decide : (0:Nat)≠1) h.2.1)
theorem parityThree210PA (c:Cert) : parityThree 2 1 0=1 := by
  rcases parityClassThreePA c 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (2:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠1) h.1)
  · exact False.elim ((by decide : (2:Nat)≠1) h.1)
  · exact False.elim ((by decide : (1:Nat)≠0) h.2.1)
  · exact h.2.2.2

def f0 (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos _⟩
def f1 (n:Nat) : Fin (n+2) := (f0 n).succ
def f2 (n:Nat) : Fin (n+3) := (f0 n).succ.succ
def detZeroCF {R:Type u} [CommRing R] (_:Matrix (Fin 0) (Fin 0) R) : R :=
  pSign (0%2) • (1:R)+0
def detOneCF {R:Type u} [CommRing R] (A:Matrix (Fin 1) (Fin 1) R) : R :=
  pSign (0%2) • (A (f0 0) (f0 0)*1)+0
def d2Term {R:Type u} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) (a b:Fin 2) : R :=
  A a (f0 1)*(A b (f1 0)*1)
def detTwoCF {R:Type u} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) : R :=
  signTwo 0 1 • d2Term A (f0 1) (f1 0)+(signTwo 1 0 • d2Term A (f1 0) (f0 1)+0)
def d3Term {R:Type u} [CommRing R] (A:Matrix (Fin 3) (Fin 3) R) (a b d:Fin 3) : R :=
  A a (f0 2)*(A b (f1 1)*(A d (f2 0)*1))
def detThreeCF {R:Type u} [CommRing R] (A:Matrix (Fin 3) (Fin 3) R) : R :=
  signThree 0 1 2 • d3Term A (f0 2) (f1 1) (f2 0)+
  (signThree 0 2 1 • d3Term A (f0 2) (f2 0) (f1 1)+
  (signThree 1 0 2 • d3Term A (f1 1) (f0 2) (f2 0)+
  (signThree 1 2 0 • d3Term A (f1 1) (f2 0) (f0 2)+
  (signThree 2 1 0 • d3Term A (f2 0) (f1 1) (f0 2)+
   (signThree 2 0 1 • d3Term A (f2 0) (f0 2) (f1 1)+0)))))
scoped instance (priority := 2000) cleanNeg {R:Type u} [inst:CommRing R] : Neg R :=
  @SubNegMonoid.toNeg R (@AddGroup.toSubNegMonoid R (@AddGroupWithOne.toAddGroup R (@Ring.toAddGroupWithOne R (@CommRing.toRing R inst))))
scoped instance (priority := 2000) cleanSub {R:Type u} [inst:CommRing R] : Sub R :=
  @SubNegMonoid.toSub R (@AddGroup.toSubNegMonoid R (@AddGroupWithOne.toAddGroup R (@Ring.toAddGroupWithOne R (@CommRing.toRing R inst))))
theorem oneZCF {R:Type u} [CommRing R] (x:R) : Int.ofNat 1 • x=x := one_zsmul _ 
theorem negOneZCF {R:Type u} [CommRing R] (x:R) : Int.negSucc 0 • x= -x := Eq.trans (SubNegMonoid.zsmul_neg' 0 x) (congrArg Neg.neg (oneZCF x))
theorem detZeroPA (c:Cert) {R:Type u} [CommRing R] (A:Matrix (Fin 0) (Fin 0) R) : detZeroCF A=1 := by
  have e:pSign (0%2)=Int.ofNat 1:=congrArg pSign (parityEmptyPA c)
  rw [detZeroCF,e,oneZCF,add_zero]
theorem detOnePA (c:Cert) {R:Type u} [CommRing R] (A:Matrix (Fin 1) (Fin 1) R) :
    detOneCF A=A (f0 0) (f0 0) := by
  have e:pSign (0%2)=Int.ofNat 1:=congrArg pSign (parityEmptyPA c)
  rw [detOneCF,e,oneZCF,mul_one,add_zero]
theorem detTwoPA (c:Cert) {R:Type u} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) :
    detTwoCF A=A (f0 1) (f0 1)*A (f1 0) (f1 0)-A (f0 1) (f1 0)*A (f1 0) (f0 1) := by
  have e1:signTwo 0 1=Int.ofNat 1:=congrArg pSign (parityTwo01PA c)
  have e2:signTwo 1 0=Int.negSucc 0:=congrArg pSign (parityTwo10PA c)
  rw [detTwoCF,e1,e2,oneZCF,negOneZCF,add_zero]
  rw [d2Term,d2Term,mul_one,mul_one,sub_eq_add_neg]
  exact congrArg (fun x:R=>A (f0 1) (f0 1)*A (f1 0) (f1 0)+ -x)
    (mul_comm (A (f1 0) (f0 1)) (A (f0 1) (f1 0)))
theorem detThreePA (c:Cert) {R:Type u} [CommRing R] (A:Matrix (Fin 3) (Fin 3) R) :
    detThreeCF A=A (f0 2) (f0 2)*A (f1 1) (f1 1)*A (f2 0) (f2 0)
      -A (f0 2) (f0 2)*A (f1 1) (f2 0)*A (f2 0) (f1 1)
      -A (f0 2) (f1 1)*A (f1 1) (f0 2)*A (f2 0) (f2 0)
      +A (f0 2) (f1 1)*A (f1 1) (f2 0)*A (f2 0) (f0 2)
      +A (f0 2) (f2 0)*A (f1 1) (f0 2)*A (f2 0) (f1 1)
      -A (f0 2) (f2 0)*A (f1 1) (f1 1)*A (f2 0) (f0 2) := by
  have e1:signThree 0 1 2=Int.ofNat 1:=congrArg pSign (parityThree012PA c)
  have e2:signThree 0 2 1=Int.negSucc 0:=congrArg pSign (parityThree021PA c)
  have e3:signThree 1 0 2=Int.negSucc 0:=congrArg pSign (parityThree102PA c)
  have e4:signThree 1 2 0=Int.ofNat 1:=congrArg pSign (parityThree120PA c)
  have e5:signThree 2 1 0=Int.negSucc 0:=congrArg pSign (parityThree210PA c)
  have e6:signThree 2 0 1=Int.ofNat 1:=congrArg pSign (parityThree201PA c)
  rw [detThreeCF,e1,e2,e3,e4,e5,e6]
  rw [oneZCF,negOneZCF,negOneZCF,oneZCF,negOneZCF,oneZCF,add_zero]
  have t1:d3Term A (f0 2) (f1 1) (f2 0)=A (f0 2) (f0 2)*A (f1 1) (f1 1)*A (f2 0) (f2 0) := by
    rw [d3Term,mul_one,mul_assoc]
  have t2:d3Term A (f0 2) (f2 0) (f1 1)=A (f0 2) (f0 2)*A (f1 1) (f2 0)*A (f2 0) (f1 1) := by
    rw [d3Term,mul_one,mul_assoc,mul_comm (A (f2 0) (f1 1)) (A (f1 1) (f2 0))]
  have t3:d3Term A (f1 1) (f0 2) (f2 0)=A (f0 2) (f1 1)*A (f1 1) (f0 2)*A (f2 0) (f2 0) := by
    rw [d3Term,mul_one,←mul_assoc,mul_comm (A (f1 1) (f0 2)) (A (f0 2) (f1 1))]
  have t4:d3Term A (f1 1) (f2 0) (f0 2)=A (f0 2) (f2 0)*A (f1 1) (f0 2)*A (f2 0) (f1 1) := by
    rw [d3Term,mul_one,←mul_assoc,mul_comm (A (f1 1) (f0 2)*A (f2 0) (f1 1)) (A (f0 2) (f2 0)),mul_assoc]
  have t5:d3Term A (f2 0) (f1 1) (f0 2)=A (f0 2) (f2 0)*A (f1 1) (f1 1)*A (f2 0) (f0 2) := by
    rw [d3Term,mul_one,mul_comm (A (f2 0) (f0 2)) _,mul_comm (A (f1 1) (f1 1)) (A (f0 2) (f2 0))]
  have t6:d3Term A (f2 0) (f0 2) (f1 1)=A (f0 2) (f1 1)*A (f1 1) (f2 0)*A (f2 0) (f0 2) := by
    rw [d3Term,mul_one,mul_comm (A (f2 0) (f0 2)) _]
  rw [t1,t2,t3,t4,t5,t6,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
  generalize A (f0 2) (f0 2)*A (f1 1) (f1 1)*A (f2 0) (f2 0)=x
  generalize -(A (f0 2) (f0 2)*A (f1 1) (f2 0)*A (f2 0) (f1 1))=y
  generalize -(A (f0 2) (f1 1)*A (f1 1) (f0 2)*A (f2 0) (f2 0))=z
  generalize A (f0 2) (f2 0)*A (f1 1) (f0 2)*A (f2 0) (f1 1)=w
  generalize -(A (f0 2) (f2 0)*A (f1 1) (f1 1)*A (f2 0) (f0 2))=v
  generalize A (f0 2) (f1 1)*A (f1 1) (f2 0)*A (f2 0) (f0 2)=u
  rw [←add_assoc,←add_assoc,←add_assoc,←add_assoc]
  let t:=x+y+z
  change ((t+w)+v)+u=((t+u)+w)+v
  calc
    ((t+w)+v)+u = ((t+w)+u)+v := by rw [add_assoc (t+w),add_comm v u,←add_assoc (t+w)]
    _ = ((t+u)+w)+v := by rw [add_assoc t,add_comm w u,←add_assoc t]

def vecConsCF {R:Type u} {n:Nat} (x:R) (v:Fin n→R) : Fin (n+1)→R := Peanlib.FinTupleCons.consCF (α:=fun _=>R) x v
def vecEmptyCF {R:Type u}:Fin 0→R := fun i=>False.elim (Nat.not_lt_zero _ i.isLt)
def matOneCF {R:Type u} (a:R) : Matrix (Fin 1) (Fin 1) R := vecConsCF (vecConsCF a vecEmptyCF) vecEmptyCF
def vecTwoCF {R:Type u} (a b:R) : Fin 2→R := vecConsCF a (vecConsCF b vecEmptyCF)
def matTwoCF {R:Type u} (a b d e:R) : Matrix (Fin 2) (Fin 2) R := vecTwoCF (vecTwoCF a b) (vecTwoCF d e)
theorem detOneLiteralPA (c:Cert) {R:Type u} [CommRing R] (a:R) : detOneCF (matOneCF a)=a := detOnePA c _
theorem detTwoLiteralPA (c:Cert) {R:Type u} [CommRing R] (a b d e:R) : detTwoCF (matTwoCF a b d e)=a*e-b*d := detTwoPA c _
end Peanlib.MatrixDetSmall
