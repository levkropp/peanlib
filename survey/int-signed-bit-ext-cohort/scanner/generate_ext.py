import pathlib,json
p=pathlib.Path('signed-bit-ext-next/auto/proposals.json');rs=[];S='divext_auto_8023228f2c6e6f69';P='parity_auto_b08834f2b77d044a';rep='Replay_'+S+'.exportedNegative';par='Replay_'+P+'.exportedNegative'
def row(name,t,b,norm=True,id=S):
 alias='sbitext_auto_'+name.replace('.','_').lower();rs.append(dict(source=name,id=id,alias=alias,normalizedType=t if norm else None,theorem='theorem '+alias+' : '+t+' := by\n'+b))
row('Int.bitwise_bit','∀ (f:Bool→Bool→Bool) (a:Bool) (m:Int) (b:Bool) (n:Int), cleanIBitwise f (Int.bit a m) (Int.bit b n)=Int.bit (f a b) (cleanIBitwise f m n)',f'''  intro f a m b n
  apply itestExtCF {par}
  intro k
  cases k with
  | zero =>
    rw [signedPointwiseCF {rep},signedTestBitZeroCF {rep},signedTestBitZeroCF {rep},signedTestBitZeroCF {rep}]
  | succ k =>
    rw [signedPointwiseCF {rep},signedTestBitSuccCF {rep},signedTestBitSuccCF {rep},signedTestBitSuccCF {rep},signedPointwiseCF {rep}]''')
for name,clean,op in [('lor','Lor','a || b'),('land','Land','a && b'),('ldiff','Ldiff','a && !b'),('lxor','Xor','xor a b')]:
 row('Int.'+name+'_bit',f'∀ (a:Bool) (m:Int) (b:Bool) (n:Int), cleanI{clean} (Int.bit a m) (Int.bit b n)=Int.bit ({op}) (cleanI{clean} m n)',f'''  intro a m b n
  apply itestExtCF {par}
  intro k
  cases k with
  | zero =>
    rw [signed{clean}PointCF {rep},signedTestBitZeroCF {rep},signedTestBitZeroCF {rep},signedTestBitZeroCF {rep}]
  | succ k =>
    rw [signed{clean}PointCF {rep},signedTestBitSuccCF {rep},signedTestBitSuccCF {rep},signedTestBitSuccCF {rep},signed{clean}PointCF {rep}]''')
row('Int.lnot_bit','∀ (b:Bool) (n:Int), Int.lnot (Int.bit b n)=Int.bit (!b) (Int.lnot n)',f'''  intro b n
  apply itestExtCF {par}
  intro k
  cases k with
  | zero =>
    rw [signedTestBitLnotCF,signedTestBitZeroCF {rep},signedTestBitZeroCF {rep}]
  | succ k =>
    rw [signedTestBitLnotCF,signedTestBitSuccCF {rep},signedTestBitSuccCF {rep},signedTestBitLnotCF]''',False)
p.write_text(json.dumps(rs,indent=2)+'\n')
