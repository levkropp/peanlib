import json,pathlib
id='divext_auto_8023228f2c6e6f69';rep='Replay_'+id+'.exportedNegative';rs=[]
def add(name,t,b,norm):
 alias='bv_auto_'+name.replace('.','_').lower();rs.append(dict(source=name,id=id,alias=alias,normalizedType=t if norm else None,rawDeps=['propext','Quot.sound'] if norm else [],theorem='theorem '+alias+' : '+t+' := by\n'+b))
add('BitVec.toFin_intCast','∀ (w:Nat) (z:Int), (cleanBitVecCast w z).toFin=cleanFinCast w z',f'  exact finBvCastCF {rep}',True)
add('BitVec.ofFin_intCast','∀ (w:Nat) (z:Int), BitVec.ofFin (cleanFinCast w z)=cleanBitVecCast w z',f'''  intro w z
  exact bvEqCF _ _ (finBvCastCF {rep} w z).symm''',True)
add('BitVec.toNat_injective','∀ (w:Nat) (a b:BitVec w), a.toNat=b.toNat→a=b',f'  intro w a b h\n  exact bvToNatInjectiveCF {rep} h',False)
add('BitVec.toFin_injective','∀ (w:Nat) (a b:BitVec w), a.toFin=b.toFin→a=b',f'  intro w a b h\n  exact bvToFinInjectiveCF {rep} h',False)
pathlib.Path('bitvec-next/auto/proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
