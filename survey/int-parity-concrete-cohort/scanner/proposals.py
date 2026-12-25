import json,pathlib
w=pathlib.Path('int-parity-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntFibReplay_'
def pin(n):return r+n+'.exportedNegative'
H='Replay_parity_auto_b08834f2b77d044a.exportedNegative';S='Replay_divext_auto_8023228f2c6e6f69.exportedNegative';id='parity_auto_b08834f2b77d044a'
def p(src,ty,expr,secondary=[]):
 alias=src.replace("'",'_prime').replace('.','_')
 row(alias,id,ty,expr)
 rows[-1]['source']='Int.'+src;rows[-1]['secondary']=secondary
def z(src,ty,helper,extra='',secondary=[]):p(src,ty,f'{helper} {H}'+(' '+extra if extra else ''),secondary)
A=['modeq_auto_89db5769f79d04b3'];B=A+['modeq_auto_de20b5d64ca96707'];M=['modeq_auto_cf5130c66e05c95b'];P=['divext_auto_8023228f2c6e6f69']+M
z('even_iff','{n:Int} : Even n↔n%2=0','evenIffViaCF','n')
z('not_even_iff','{n:Int} : ¬Even n↔n%2=1','oddNotEvenIffVia','n') # replace below
rows[-1]['theorem']=rows[-1]['theorem'].split(' :=')[0]+' :=\n  (oddNotEvenIffCF '+H+' n).trans (oddIffViaCF '+H+' n)'
z('not_even_one',': ¬Even (1:Int)','notEvenOneCF')
z('even_add','{m n:Int} : Even (m+n)↔(Even m↔Even n)','evenAddCF','m n',A)
z('two_not_dvd_two_mul_add_one','(n:Int) : ¬(2:Int)∣(2*n+1)','notDvdOddFormCF','n')
z('even_sub','{m n:Int} : Even (m-n)↔(Even m↔Even n)','evenSubCF','m n',B)
z('even_add_one','{n:Int} : Even (n+1)↔¬Even n','evenNextCF','n',A)
# disambiguate imported same name IntFibRec.evenNextCF: current namespace qualifies
rows[-1]['theorem']=rows[-1]['theorem'].replace('evenNextCF','Peanlib.IntParity.evenNextCF')
z('even_sub_one','{n:Int} : Even (n-1)↔¬Even n','evenPrevCF','n',B)
z('even_mul','{m n:Int} : Even (m*n)↔Even m∨Even n','evenMulCF','m n',M)
z('even_pow','{m:Int} {n:Nat} : Even (Int.pow m n)↔Even m∧n≠0','evenPowCF',f'{S} m n',P)
z("even_pow'",'{m:Int} {n:Nat} (h:n≠0) : Even (Int.pow m n)↔Even m','evenPowNonzeroCF',f'{S} m h',P)
z('even_coe_nat','(n:Nat) : Even (Int.ofNat n)↔Even n','evenCastCF','n')
z('two_mul_ediv_two_of_even','{n:Int} : Even n→2*(n/2)=n','evenQuotCF','')
z('ediv_two_mul_two_of_even','{n:Int} : Even n→n/2*2=n','evenQuotRevCF','')
row('isSquare_sign_iff','nat_sqrt_eq','{z:Int} : iSquare z.sign↔0≤z','iSquareSignCF IntSqrtReplay_nat_sqrt_eq.exportedNegative z')
z('odd_iff','{n:Int} : iOdd n↔n%2=1','oddIffViaCF','n')
z('not_odd_iff','{n:Int} : ¬iOdd n↔n%2=0','evenNotOddCF','n')
rows[-1]['theorem']=rows[-1]['theorem'].split(' :=')[0]+' :=\n  (evenNotOddCF '+H+' n).trans (evenIffViaCF '+H+' n)'
z('not_odd_zero',': ¬iOdd (0:Int)','notOddZeroCF')
z('not_odd_iff_even','{n:Int} : ¬iOdd n↔Even n','evenNotOddCF','n')
z('not_even_iff_odd','{n:Int} : ¬Even n↔iOdd n','oddNotEvenIffCF','n')
z('even_or_odd','(n:Int) : Even n∨iOdd n','evenOrOddCF','n')
z("even_or_odd'",'(n:Int) : ∃ k:Int,n=2*k∨n=2*k+1','evenOrOddQuotCF','n')
z('even_xor_odd','(n:Int) : parityXor (Even n) (iOdd n)','evenXorOddCF','n')
z("even_xor_odd'",'(n:Int) : ∃ k:Int,parityXor (n=2*k) (n=2*k+1)','evenXorOddQuotCF','n')
z("even_add'",'{m n:Int} : Even (m+n)↔(iOdd m↔iOdd n)','evenAddOddCF','m n',A)
z('not_even_two_mul_add_one','(n:Int) : ¬Even (2*n+1)','notEvenOddFormCF','n')
z("even_sub'",'{m n:Int} : Even (m-n)↔(iOdd m↔iOdd n)','evenSubOddCF','m n',B)
z('odd_mul','{m n:Int} : iOdd (m*n)↔iOdd m∧iOdd n','oddMulCF','m n',M)
p('Odd.of_mul_left','{m n:Int} (h:iOdd (m*n)) : iOdd m',f'((oddMulCF {H} m n).mp h).1',M)
p('Odd.of_mul_right','{m n:Int} (h:iOdd (m*n)) : iOdd n',f'((oddMulCF {H} m n).mp h).2',M)
z('odd_pow','{m:Int} {n:Nat} : iOdd (Int.pow m n)↔iOdd m∨n=0','oddPowCF',f'{S} m n',P)
z("odd_pow'",'{m:Int} {n:Nat} (h:n≠0) : iOdd (Int.pow m n)↔iOdd m','oddPowNonzeroCF',f'{S} m h',P)
z('odd_add','{m n:Int} : iOdd (m+n)↔(iOdd m↔Even n)','oddAddCF','m n',A)
z("odd_add'",'{m n:Int} : iOdd (m+n)↔(iOdd n↔Even m)','oddAddRevCF','m n',A)
z('ne_of_odd_add','{m n:Int} (h:iOdd (m+n)) : m≠n','oddAddNeCF','h',A)
z('odd_sub','{m n:Int} : iOdd (m-n)↔(iOdd m↔Even n)','oddSubCF','m n',B)
z("odd_sub'",'{m n:Int} : iOdd (m-n)↔(iOdd n↔Even m)','oddSubRevCF','m n',B)
z('even_mul_succ_self','(n:Int) : Even (n*(n+1))','evenMulNextCF','n',A+M)
z('even_mul_pred_self','(n:Int) : Even (n*(n-1))','evenMulPrevCF','n',B+M)
z('odd_coe_nat','(n:Nat) : iOdd (Int.ofNat n)↔nOdd n','oddCastCF','n')
z('natAbs_even','{n:Int} : Even n.natAbs↔Even n','evenAbsCF','n',['modeq_auto_de20b5d64ca96707'])
z('natAbs_odd','{n:Int} : nOdd n.natAbs↔iOdd n','oddAbsCF','n',['modeq_auto_de20b5d64ca96707'])
z('two_dvd_mul_add_one','(k:Int) : (2:Int)∣k*(k+1)','evenMulSuccDvdCF','k',A+M)
z('two_mul_ediv_two_add_one_of_odd','{n:Int} : iOdd n→2*(n/2)+1=n','oddQuotCF','')
z('ediv_two_mul_two_add_one_of_odd','{n:Int} : iOdd n→n/2*2+1=n','oddQuotRevCF','')
z('add_one_ediv_two_mul_two_of_odd','{n:Int} : iOdd n→1+n/2*2=n','oddQuotAddCF','')
z('two_mul_ediv_two_of_odd','{n:Int} (h:iOdd n) : 2*(n/2)=n-1','oddQuotSubCF','h')
z('even_sign_iff','{z:Int} : Even z.sign↔z=0','evenSignCF','z')
z('odd_sign_iff','{z:Int} : iOdd z.sign↔z≠0','oddSignCF','z')
row('isSquare_natCast_iff','nat_sqrt_eq','{n:Nat} : iSquare (Int.ofNat n)↔nSquare n','iSquareCastCF IntSqrtReplay_nat_sqrt_eq.exportedNegative n')
row('isSquare_ofNat_iff','nat_sqrt_eq','{n:Nat} : iSquare (Int.ofNat n)↔nSquare n','iSquareCastCF IntSqrtReplay_nat_sqrt_eq.exportedNegative n')
row('natCast_pow_pred','power_pos','(b p:Nat) (h:0<b) : Int.ofNat (Nat.pow b p-1)=Int.pow (Int.ofNat b) p-1','castPowPredCF ENatPowReplay_power_pos.exportedNegative b p h')
row('coe_nat_two_pow_pred','power_pos','(p:Nat) : Int.ofNat (Nat.pow 2 p-1)=Int.pow (2:Int) p-1','castPowPredCF ENatPowReplay_power_pos.exportedNegative 2 p (by decide)')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntParityPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntParityPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntParityPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntParitySupport\nimport '+('ParityReplay_b08834f2b77d044a' if id.startswith('parity_auto') else 'IntSqrtReplay_nat_sqrt_eq' if id=='nat_sqrt_eq' else 'ENatPowReplay_power_pos')+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntParityPort\nopen Peanlib.IntParity Peanlib.IntFib\n'+r['theorem']+'\nend Peanlib.IntParityPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntParitySupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
