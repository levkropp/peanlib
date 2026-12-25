import pathlib,json
p=pathlib.Path('signed-bodd-next/auto/proposals.json');rs=[];P='parity_auto_b08834f2b77d044a'
ops={'add':('89db5769f79d04b3','+'),'mul':('cf5130c66e05c95b','*'),'sub':('296e36505d13716f','-'),'neg':('de20b5d64ca96707','')}
def row(name,op,typ,tail):
 suf,sign=ops[op];id='modeq_auto_'+suf;alias='sbodd_auto_'+name.replace('.','_').lower()
 proof=pathlib.Path(f'peanlib-public/survey/int-modeq-auto-cohort/host/ModeqPort_{suf}.lean').read_text().split('\n  exact ',1)[1].split('\nend Peanlib',1)[0]
 if op=='neg':
  f='∀ m a b:Int, Int.ModEq m a b → Int.ModEq m (-a) (-b)'
  args='x0 x1 x2'
 else:
  f=f'∀ m a b c d:Int, Int.ModEq m a b → Int.ModEq m c d → Int.ModEq m (a{sign}c) (b{sign}d)'
  args='x0 x1 x2 x3 x4'
 b=f'  let F : {f} := fun {args} => '+proof+'\n'+tail.replace('$P','Replay_'+P+'.exportedNegative')
 rs.append(dict(source=name,id=id,alias=alias,normalizedType=typ,theorem='theorem '+alias+' : '+typ+' := by\n'+b))
row('Int.bodd_add','add','∀ (m n:Int), ibodd (m+n)=xor (ibodd m) (ibodd n)','  intro m n\n  exact parityAddCF $P F m n')
row('Int.bodd_mul','mul','∀ (m n:Int), ibodd (m*n)=(ibodd m && ibodd n)','  intro m n\n  exact parityMulCF $P F m n')
row('Int.bodd_subNatNat','sub','∀ (m n:Nat), ibodd (Int.subNatNat m n)=xor (ntest m 0) (ntest n 0)','  intro m n\n  rw [subNatNatCF]\n  exact paritySubCF $P F (Int.ofNat m) (Int.ofNat n)')
row('Int.bodd_neg','neg','∀ (m:Int), ibodd (-m)=ibodd m','  intro m\n  exact parityNegCF $P F m')
row('Int.bodd_negOfNat','neg','∀ (n:Nat), ibodd (Int.negOfNat n)=ntest n 0','  intro n\n  rw [negOfNatCF]\n  exact parityNegCF $P F (Int.ofNat n)')
p.write_text(json.dumps(rs,indent=2)+'\n')
