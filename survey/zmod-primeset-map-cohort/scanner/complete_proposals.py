import pathlib,json
w=pathlib.Path('zmod-primeset-next/auto');id='zxgcd_auto_458331cfd9516096';C='Replay_'+id+'.exportedNegative';sid='divext_auto_8023228f2c6e6f69';S='Replay_'+sid+'.exportedNegative'
rs=[]
def row(n,t,b,deps):
 alias='zps_auto_'+n.replace('.','_').lower();rs.append(dict(source=n,id=id,alias=alias,normalizedType=t,rawDeps=deps,theorem='theorem '+alias+' : '+t+' := by\n'+b))
row('ZMod.not_isUnit_of_mem_primeFactors','∀ (n p:Nat), Peanlib.ZModPrimeFinite.cleanPrimeSetMem n p→¬zunit n (zcast n p)',f'  exact zprimeSetNonUnitCF {S} {C}',['propext','Quot.sound','Classical.choice'])
row('ZMod.unitsMap_def',f'∀ (n m:Nat) (h:n∣m), zunitsMapHom {S} {C} m n h=zunitsMapHom {S} {C} m n h',f'  intro n m h\n  exact zunitsMapDefCF {S} {C} m n h',['propext','Quot.sound'])
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
