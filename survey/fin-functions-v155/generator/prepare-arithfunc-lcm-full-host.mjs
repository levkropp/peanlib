import fs from 'node:fs'
const dir='.work/arithfunc-lcm-val-build/',old='.work/arithfunc-factorization-build/'
let s=fs.readFileSync(old+'ArithLcm.lean','utf8').replaceAll('\r\n','\n').replaceAll('Replay.exportedNegative','OldProjection.exportedNegative')
const i=s.indexOf('end Peanlib.ArithLcm')
const add=`
abbrev GCF (a b g : Nat) := Peanlib.Compare.nPair (Peanlib.Compare.nDvd g a) (Peanlib.Compare.nPair (Peanlib.Compare.nDvd g b) (∀ d, Peanlib.Compare.nDvd d a → Peanlib.Compare.nDvd d b → Peanlib.Compare.nDvd d g))
abbrev LCF (a b l : Nat) := Peanlib.Compare.nPair (Peanlib.Compare.nDvd a l) (Peanlib.Compare.nPair (Peanlib.Compare.nDvd b l) (∀ d, Peanlib.Compare.nDvd a d → Peanlib.Compare.nDvd b d → Peanlib.Compare.nDvd l d))
abbrev VCF := Peanlib.ValuationView.nVal
abbrev ValPairLaw := ∀ p a b g l e f q r : Nat,
  PrimePA p → a≠0 → b≠0 → GCF a b g → LCF a b l → VCF p a e → VCF p b f → VCF p g q → VCF p l r →
  NPair (NLe e f → NPair (q=e) (r=f)) (NLe f e → NPair (q=f) (r=e))

theorem certValPair : ValPairLaw := by
  intro p a b g l e f q r hp ha hb hg hl va vb vg vl reject
  exact Replay.exportedNegative (fun _ law => law p a b g l e f q r hp ha hb hg hl va vb vg vl reject)

theorem certPowerTotal : FactorPowerTotal := by
  intro a n reject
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
  exact total a n reject

theorem scalarVal (p n : Nat) (hp : factorPrime p) : SF n p = Peanlib.ValuationView.padicValNat p n := by
  have hp' : Peanlib.MathlibView.prime p := hp
  unfold SF Peanlib.FactorizationView.scalarFactor
  exact if_pos hp'

theorem certScalarMinMax : MinMaxCF := by
  intro p x y hp hx hy
  let g := Nat.gcd x y
  let l := Nat.lcm x y
  have valAt (n : Nat) : VCF p n (SF n p) := (Peanlib.ValuationView.nValIff certPowerTotal _ _ _).mpr (scalarVal p n hp)
  have vp := certValPair p x y g l (SF x p) (SF y p) (SF g p) (SF l p) (primePAFromValue p hp) hx hy
    ((Peanlib.Compare.nGcdIff _ _ _).mpr rfl) ((Peanlib.Compare.nLcmIff _ _ _).mpr rfl) (valAt x) (valAt y) (valAt g) (valAt l)
  constructor
  · intro h
    constructor
    · exact Decidable.byContradiction (fun no=>vp (fun left _=>left ((nLeIff _ _).mpr h) (fun eq _=>no eq)))
    · exact Decidable.byContradiction (fun no=>vp (fun left _=>left ((nLeIff _ _).mpr h) (fun _ eq=>no eq)))
  · intro h
    constructor
    · exact Decidable.byContradiction (fun no=>vp (fun _ right=>right ((nLeIff _ _).mpr h) (fun eq _=>no eq)))
    · exact Decidable.byContradiction (fun no=>vp (fun _ right=>right ((nLeIff _ _).mpr h) (fun _ eq=>no eq)))

theorem exactLcmGcd {R : Type u} [CommMonoidWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf : MultCF f) {x y : Nat} : f.toFun (Nat.lcm x y)*f.toFun (Nat.gcd x y)=f.toFun x*f.toFun y :=
  lcmGcdLaw certScalarMinMax hf

theorem exactMapGcd {R : Type u} [CommGroupWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf : MultCF f) {x y : Nat} (hf_lcm : f.toFun (Nat.lcm x y)≠0) :
    f.toFun (Nat.gcd x y)=f.toFun x*f.toFun y/f.toFun (Nat.lcm x y) := by
  rw [← exactLcmGcd hf, div_eq_mul_inv, mul_comm (f.toFun (Nat.lcm x y)) (f.toFun (Nat.gcd x y)), mul_assoc, mul_inv_cancel₀ hf_lcm, mul_one]

theorem exactMapLcm {R : Type u} [CommGroupWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf : MultCF f) {x y : Nat} (hf_gcd : f.toFun (Nat.gcd x y)≠0) :
    f.toFun (Nat.lcm x y)=f.toFun x*f.toFun y/f.toFun (Nat.gcd x y) := by
  rw [← exactLcmGcd hf,div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ hf_gcd,mul_one]
`
s=s.slice(0,i)+add+'\n'+s.slice(i)+'\n#print axioms Peanlib.ArithLcm.certValPair\n#print axioms Peanlib.ArithLcm.certScalarMinMax\n#print axioms Peanlib.ArithLcm.exactLcmGcd\n#print axioms Peanlib.ArithLcm.exactMapGcd\n#print axioms Peanlib.ArithLcm.exactMapLcm\n';fs.writeFileSync(dir+'ArithLcm.lean',s);console.log('complete combined host generated')
