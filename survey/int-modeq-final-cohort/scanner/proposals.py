import pathlib,json
w=pathlib.Path('int-modeq-final');root=w/'host';rows=[]
def row(src,id,ty,proof,secondary=[]):
 a=src.replace('.','_'); rows.append(dict(source='Int.'+src,alias=a,id=id,theorem=f'theorem {a} {ty} :=\n  {proof}',secondary=secondary))
row('ModEq.instRefl','modeq_auto_8c41087a147d475c','(n:Int) : Std.Refl (Int.ModEq n)', '''by
    refine ⟨fun x=>?_⟩
    exact (modEqBridge (encode n) (encode x) (encode x) (decode_encode n) (decode_encode x) (decode_encode x)).mp (Replay_modeq_auto_8c41087a147d475c.exportedNegative (encode n).pos (encode n).neg (encode x).pos (encode x).neg)''')
row('ModEq.instIsTrans','modeq_auto_66b9e12ed291658a','(n:Int) : IsTrans Int (Int.ModEq n)', '''by
    refine ⟨fun a b c h k=>?_⟩
    exact ((congrImp (modEqBridge (encode n) (encode a) (encode b) (decode_encode n) (decode_encode a) (decode_encode b)) (congrImp (modEqBridge (encode n) (encode b) (encode c) (decode_encode n) (decode_encode b) (decode_encode c)) (modEqBridge (encode n) (encode a) (encode c) (decode_encode n) (decode_encode a) (decode_encode c)))).mp (Replay_modeq_auto_66b9e12ed291658a.exportedNegative (encode n).pos (encode n).neg (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg)) h k''')
row('natCast_modEq_iff','mod_eq_iff_remainders','{a b n:Nat} : Int.ModEq (Int.ofNat n) (Int.ofNat a) (Int.ofNat b) ↔ Nat.ModEq n a b', '''by
    let P:Prop := ¬∀ u:Nat, (¬∀ v:Nat,a+n*u=b+n*v→False)→False
    have H:=IntModEqFinalReplay_mod_eq_iff_remainders.exportedNegative n a b (a%n) (b%n) ((nmodIff a n (a%n)).mpr rfl) ((nmodIff b n (b%n)).mpr rfl)
    have E:P↔a%n=b%n:=(nBiIff (Iff.rfl : P↔P) (Iff.rfl : (a%n=b%n)↔(a%n=b%n))).mp H
    have F:=modMagnitudeCF (Int.ofNat n) (Int.ofNat a) (Int.ofNat b)
    change (¬∀ u:Nat,(¬∀ v:Nat,(a+0)+n*u=(0+b)+n*v→False)→False) ↔ Int.ModEq (Int.ofNat n) (Int.ofNat a) (Int.ofNat b) at F
    rw [Nat.add_zero,Nat.zero_add] at F
    exact F.symm.trans E''')
row('modEq_and_modEq_iff_modEq_mul','lcm_of_coprime','{a b m n:Int} (hmn:Nat.gcd m.natAbs n.natAbs=1) : (Int.ModEq m a b ∧ Int.ModEq n a b) ↔ Int.ModEq (m*n) a b', '''by
    let A:=(encode a).pos+(encode b).neg
    let B:=(encode a).neg+(encode b).pos
    let l:=Nat.lcm m.natAbs n.natAbs
    have hk := IntModEqFinalReplay_lcm_of_coprime.exportedNegative m.natAbs n.natAbs ((nCoprimeIff _ _).mpr hmn)
    have L:m.natAbs*n.natAbs=l:=(nLcmIff _ _ _).mp hk
    have H := Replay_gcdint_auto_3df982177d5d46d1.exportedNegative m.natAbs n.natAbs A B l ((nLcmIff _ _ _).mpr rfl)
    have K:(Int.ModEq m a b ∧ Int.ModEq n a b)↔Int.ModEq (Int.ofNat l) a b := (stableIffBridge (signedModPairCF m n a b) (modMagnitudeCF (Int.ofNat l) a b) (fun h=> ⟨stableModEq m a b (fun k=>h (fun p=>k p.1)),stableModEq n a b (fun k=>h (fun p=>k p.2))⟩) (stableModEq (Int.ofNat l) a b)).mp H
    have R:=modMagnitudeCF (m*n) a b
    rw [natAbsMulCF,L] at R
    exact K.trans ((modMagnitudeCF (Int.ofNat l) a b).symm.trans R)''',['gcdint_auto_3df982177d5d46d1'])
for r in rows:
 s=r['source'];a=r['alias']
 f=root/f'IntModEqFinalPort_{a}.lean'
 f.write_text('import IntGcdSupport\nimport IntModEqFinalReplay_mod_eq_iff_remainders\nimport IntModEqFinalReplay_lcm_of_coprime\nimport ModeqReplay_66b9e12ed291658a\nimport ModeqReplay_8c41087a147d475c\nimport GcdIntReplay_3df982177d5d46d1\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntModEqFinalPort\nopen Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.SignedMagnitude Peanlib.Compare\n'+r['theorem']+f'''
end Peanlib.IntModEqFinalPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{s}
  let t ← getConstInfo ``Peanlib.IntModEqFinalPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
  let ax ← collectAxioms ``Peanlib.IntModEqFinalPort.{a}
  unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
  logInfo "exact zero-axiom: {s}"
''')
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntGcdSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
