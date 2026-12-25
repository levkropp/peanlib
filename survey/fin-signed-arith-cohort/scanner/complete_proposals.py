import pathlib,json
w=pathlib.Path('fin-signed-next/auto');id='divext_auto_8023228f2c6e6f69';S='Replay_'+id+'.exportedNegative'
deps={}
for line in pathlib.Path('fin-signed-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  n,d=line[len('RAW_TYPE '):].rsplit(': ',1);deps[n]=[s.strip() for s in d[1:-1].split(',') if s.strip()]
rs=[]
def row(n,t,b):
 alias='finsigned_auto_'+n.replace('.','_').lower();rs.append(dict(source=n,id=id,alias=alias,normalizedType=t if deps[n] else None,rawDeps=deps[n],theorem='theorem '+alias+' : '+t+' := by\n'+b))
ne='[h : @NeZero Nat ⟨0⟩ n]';hn='(@NeZero.ne Nat ⟨0⟩ n h)'
bs='∀ (n:Nat) (a b:Fin n), '
row('Fin.coe_int_add_eq_mod',bs+'Int.ofNat (a+b).val=(Int.ofNat a.val+Int.ofNat b.val)%(n:Int)',f'  exact finAddModCF {S}')
row('Fin.coe_int_sub_eq_mod',bs+'Int.ofNat (a-b).val=(Int.ofNat a.val-Int.ofNat b.val)%(n:Int)',f'  exact finSubModCF {S}')
row('Fin.coe_int_add_eq_ite',bs+'Int.ofNat (a+b).val=if a.val+b.val<n then Int.ofNat a.val+Int.ofNat b.val else Int.ofNat a.val+Int.ofNat b.val-(n:Int)',f'  exact finAddIteCF {S}')
row('Fin.coe_int_sub_eq_ite',bs+'Int.ofNat (a-b).val=if b≤a then Int.ofNat a.val-Int.ofNat b.val else Int.ofNat a.val-Int.ofNat b.val+(n:Int)',f'  exact finSubIteCF {S}')
row('Fin.val_intCast',f'∀ (n:Nat) {ne} (a:Int), (fint n {hn} a).val=(a%(n:Int)).toNat',f'  intro n h a\n  exact finIntValCF {S} n {hn} a')
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
