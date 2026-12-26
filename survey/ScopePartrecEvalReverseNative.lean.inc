namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PartrecDecode Nat.Partrec.Code

theorem decodeZero (d:Peanlib.PartrecDecode.Cert) : decodeCF d 0=.zero := decodeEncodePA d .zero
theorem decodeSucc (d:Peanlib.PartrecDecode.Cert) : decodeCF d 1=.succ := decodeEncodePA d .succ
theorem decodeLeft (d:Peanlib.PartrecDecode.Cert) : decodeCF d 2=.left := decodeEncodePA d .left
theorem decodeRight (d:Peanlib.PartrecDecode.Cert) : decodeCF d 3=.right := decodeEncodePA d .right

theorem decodeA (d:Peanlib.PartrecDecode.Cert) (a b:Nat) :
    decodeCF d (tagA (Nat.pair a b))=.pair (decodeCF d a) (decodeCF d b) := by
  have e:encodeCode (.pair (decodeCF d a) (decodeCF d b))=tagA (Nat.pair a b) := by
    change 2*(2*Nat.pair (encodeCode (decodeCF d a)) (encodeCode (decodeCF d b)))+4=_
    rw [encodeDecodePA,encodeDecodePA]
  exact e ▸ decodeEncodePA d (.pair (decodeCF d a) (decodeCF d b))
theorem decodeB (d:Peanlib.PartrecDecode.Cert) (a b:Nat) :
    decodeCF d (tagB (Nat.pair a b))=.comp (decodeCF d a) (decodeCF d b) := by
  have e:encodeCode (.comp (decodeCF d a) (decodeCF d b))=tagB (Nat.pair a b) := by
    change 2*(2*Nat.pair (encodeCode (decodeCF d a)) (encodeCode (decodeCF d b))+1)+4=_
    rw [encodeDecodePA,encodeDecodePA]
  exact e ▸ decodeEncodePA d (.comp (decodeCF d a) (decodeCF d b))
theorem decodeC (d:Peanlib.PartrecDecode.Cert) (a b:Nat) :
    decodeCF d (tagC (Nat.pair a b))=.prec (decodeCF d a) (decodeCF d b) := by
  have e:encodeCode (.prec (decodeCF d a) (decodeCF d b))=tagC (Nat.pair a b) := by
    change 2*(2*Nat.pair (encodeCode (decodeCF d a)) (encodeCode (decodeCF d b)))+1+4=_
    rw [encodeDecodePA,encodeDecodePA]
  exact e ▸ decodeEncodePA d (.prec (decodeCF d a) (decodeCF d b))
theorem decodeD (d:Peanlib.PartrecDecode.Cert) (a:Nat) :
    decodeCF d (tagD a)=.rfind' (decodeCF d a) := by
  have e:encodeCode (.rfind' (decodeCF d a))=tagD a := by
    change 2*(2*encodeCode (decodeCF d a)+1)+1+4=_
    rw [encodeDecodePA]
  exact e ▸ decodeEncodePA d (.rfind' (decodeCF d a))

theorem fuelSplit {K d n:Nat} (h:n+d<K) : ∃ k, K-d=k+1 ∧ K-(d+1)=k ∧ n≤k := by
  have dl:d≤K:=Nat.le_trans (Nat.le_add_left d n) (Nat.le_of_lt h)
  have eq:d+(K-d)=K:=Peanlib.Compare.addSub dl
  have nlt:n<K-d := Nat.lt_of_not_ge (fun bad=>Nat.not_lt_of_ge (by
    have a:=Nat.add_le_add_left bad d
    rw [eq,Nat.add_comm d n] at a
    exact a) h)
  cases e:K-d with
  | zero=>rw [e] at nlt; exact False.elim (Nat.not_lt_zero _ nlt)
  | succ k=>
    rw [e] at nlt
    have e2:d+(k+1)=K:=e ▸ eq
    have e3:(d+1)+k=K:=(Nat.succ_add d k).trans ((Nat.add_succ d k).symm.trans e2)
    exact ⟨k,rfl,(Peanlib.ScopeListSum.readSub e3).symm,Nat.le_of_lt_succ nlt⟩

abbrev SeenEval (dc:Peanlib.PartrecDecode.Cert) (K:Nat) (r:Row) :=
  evalCF (K-r.spent) (decodeCF dc r.code) r.input=some r.out

theorem execChild (dc:Peanlib.PartrecDecode.Cert) {f n x:Nat} {a:Code} (h:evalCF f a n=some x) : Exec f a n x :=
  execComplete (Peanlib.ListEncodeGraph.leUnpairPairPA (pairReceipt dc))
    (Peanlib.ListEncodeGraph.lePairUnpairPA (pairReceipt dc)) ⟨f,a⟩ n x h

theorem ruleTree (dc:Peanlib.PartrecDecode.Cert) (K:Nat) {r:Row} {k:Nat}
    (h:RuleN (SeenEval dc K) r) (fuel:K-r.spent=k+1) (prev:K-(r.spent+1)=k) (guard:r.input≤k) :
    Exec (k+1) (decodeCF dc r.code) r.input r.out := by
  cases h with
  | zero=>rw [decodeZero];exact Exec.zero guard
  | succ=>rw [decodeSucc];exact Exec.succ guard
  | left=>rw [decodeLeft];exact Exec.left guard rfl
  | right=>rw [decodeRight];exact Exec.right guard rfl
  | @pair d a b n y z f g=>
    rw [decodeA]
    change evalCF (K-d) (decodeCF dc a) n=some y at f
    change evalCF (K-d) (decodeCF dc b) n=some z at g
    change K-d=k+1 at fuel
    rw [fuel] at f g
    exact Exec.pair guard (execChild dc f) (execChild dc g)
  | @comp d a b n y x g f=>
    rw [decodeB]
    change evalCF (K-d) (decodeCF dc b) n=some y at g
    change evalCF (K-d) (decodeCF dc a) y=some x at f
    change K-d=k+1 at fuel
    rw [fuel] at f g
    exact Exec.comp guard (execChild dc g) (execChild dc f)
  | @prec0 d a b u x f=>
    rw [decodeC]
    change evalCF (K-d) (decodeCF dc a) u=some x at f
    change K-d=k+1 at fuel
    rw [fuel] at f
    exact Exec.prec0 guard rfl (execChild dc f)
  | @precS d a b u m y x f g=>
    rw [decodeC]
    change evalCF (K-(d+1)) (decodeCF dc (tagC (Nat.pair a b))) (Nat.pair u m)=some y at f
    change evalCF (K-d) (decodeCF dc b) (Nat.pair u (Nat.pair m y))=some x at g
    change K-d=k+1 at fuel
    change K-(d+1)=k at prev
    rw [prev,decodeC] at f
    rw [fuel] at g
    exact Exec.precS guard rfl (execChild dc f) (execChild dc g)
  | @find0 d a u m f=>
    rw [decodeD]
    change evalCF (K-d) (decodeCF dc a) (Nat.pair u m)=some 0 at f
    change K-d=k+1 at fuel
    rw [fuel] at f
    exact Exec.find0 guard rfl (execChild dc f)
  | @findS d a u m y x f hy g=>
    rw [decodeD]
    change evalCF (K-d) (decodeCF dc a) (Nat.pair u m)=some y at f
    change evalCF (K-(d+1)) (decodeCF dc (tagD a)) (Nat.pair u (m+1))=some x at g
    change K-d=k+1 at fuel
    change K-(d+1)=k at prev
    rw [fuel] at f
    rw [prev,decodeD] at g
    exact Exec.findS guard rfl (execChild dc f) hy (execChild dc g)

theorem ruleEval (dc:Peanlib.PartrecDecode.Cert) (K:Nat) {r:Row}
    (bound:r.input+r.spent<K) (h:RuleN (SeenEval dc K) r) : SeenEval dc K r := by
  obtain ⟨k,fuel,prev,guard⟩:=fuelSplit bound
  unfold SeenEval
  rw [fuel]
  exact execSound (Peanlib.ListEncodeGraph.leUnpairPairPA (pairReceipt dc))
    (Peanlib.ListEncodeGraph.lePairUnpairPA (pairReceipt dc)) (ruleTree dc K h fuel prev guard)
end Peanlib.PartrecEval
