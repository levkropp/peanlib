import json,pathlib
id='divext_auto_8023228f2c6e6f69';H='Replay_'+id+'.exportedNegative';P='Replay_parity_auto_b08834f2b77d044a.exportedNegative';rs=[]
def row(name,t,b):
 alias='zmodarith_auto_'+name.replace('.','_').lower()
 rs.append(dict(source=name,id=id,alias=alias,normalizedType=t,rawDeps=['propext','Quot.sound'],theorem='theorem '+alias+' : '+t+' := by\n'+b))
for op,sym in [('add','+'),('mul','*'),('sub','-')]:
 row('ZMod.intCast_cast_'+op,f'∀ (n:Nat) (x y:ZMod n), zout n (z{op} n x y)=(zout n x{sym}zout n y)%(n:Int)',f'  exact cast{op.title()}RealizeCF {H}')
row('ZMod.intCast_cast_neg','∀ (n:Nat) (x:ZMod n), zout n (zneg n x)=(-zout n x)%(n:Int)',f'  exact castNegRealizeCF {H}')
row('ZMod.val_ne_zero','∀ (n:Nat) (a:ZMod n), a.val≠0 ↔ a≠zzero n',f'''  intro n a
  exact ⟨fun h e=>h ((valZeroCF {H} n a).mpr e),fun h e=>h ((valZeroCF {H} n a).mp e)⟩''')
row('ZMod.val_pos','∀ (n:Nat) (a:ZMod n), 0<a.val ↔ a≠zzero n',f'''  intro n a
  exact ⟨fun h e=>Nat.ne_of_gt h ((valZeroCF {H} n a).mpr e),fun h=>Nat.pos_of_ne_zero (fun e=>h ((valZeroCF {H} n a).mp e))⟩''')
row('ZMod.intCast_eq_zero_iff_even','∀ (n:Int), zint 2 n=zzero 2 ↔ ∃ q:Int,n=q+q',f'  exact intEvenCF {H}')
row('ZMod.natCast_eq_zero_iff_even','∀ (n:Nat), zcast 2 n=zzero 2 ↔ ∃ q:Nat,n=q+q',f'  exact natEvenCF {H}')
row('ZMod.intCast_eq_one_iff_odd','∀ (n:Int), zint 2 n=zone 2 ↔ ∃ q:Int,n=2*q+1',f'  exact intOddCF {H}')
row('ZMod.natCast_eq_one_iff_odd','∀ (n:Nat), zcast 2 n=zone 2 ↔ ∃ q:Nat,n=2*q+1',f'  exact natOddCF {H}')
row('ZMod.natCast_ne_zero_iff_odd','∀ (n:Nat), zcast 2 n≠zzero 2 ↔ ∃ q:Nat,n=2*q+1',f'  exact natOddNeZeroCF {H} {P}')
pathlib.Path('zmod-int-arith-next/auto/proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
