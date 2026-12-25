import pathlib,json
w=pathlib.Path('enat-concrete-next/auto');pins={r['label']:r['id'] for r in json.load(open(w/'pins.json'))}
deps={}
for line in pathlib.Path('enat-concrete-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  n,d=line[len('RAW_TYPE '):].rsplit(': ',1);deps[n]=[s.strip() for s in d[1:-1].split(',') if s.strip()]
rs=[]
def row(n,t,b,pin):
 id=pins[pin];H='Replay_'+id+'.exportedNegative';alias='enatc_auto_'+n.replace('.','_').replace("'",'_prime').lower();rs.append(dict(source=n,id=id,alias=alias,normalizedType=t if deps[n] else None,rawDeps=deps[n],theorem='theorem '+alias+' : '+t+' := by\n'+b.replace('CERT',H)))
row('ENat.add_lt_add','∀ (a b c d:ENat), a<c→b<d→a+b<c+d','  intro a b c d hac hbd\n  exact eAddStrictBothCF CERT a c b d hac hbd','addstrict')
row('ENat.add_lt_add_of_le_of_lt','∀ (a b c d:ENat), a≠etop→a≤b→c<d→a+c<b+d','  exact eAddStrictMixedCF CERT','addstrict')
row('ENat.add_lt_add_of_lt_of_le','∀ (a b c d:ENat), c≠etop→a<b→c≤d→a+c<b+d','  exact eAddStrictOtherCF CERT','addstrict')
row('ENat.addLECancellable_of_ne_top','∀ (a:ENat), a≠etop→AddLECancellable a','  exact eCancelClassCF CERT','subbound')
row('ENat.addLECancellable_of_lt_top','∀ (a:ENat), a<etop→AddLECancellable a','  exact eCancelClassLtCF CERT','subbound')
row('ENat.addLECancellable_natCast','∀ (a:Nat), AddLECancellable (a:ENat)','  exact eCancelClassNatCF CERT','subbound')
row('ENat.le_sub_of_add_le_left','∀ (a b c:ENat), a≠etop→a+b≤c→b≤c-a','  exact eSubBoundCF CERT','subbound')
row('ENat.le_sub_of_add_le_right','∀ (a b c:ENat), b≠etop→a+b≤c→a≤c-b','  exact eSubBoundRightCF CERT','subbound')
row('ENat.le_sub_one_of_lt','∀ (a b:ENat), a<b→a≤b-eone','  exact eLeSubOneCF CERT','subbound')
row('ENat.lt_add_left','∀ (n k:ENat), n≠etop→ezero<k→n<k+n','  exact eLtAddLeftCF CERT','addstrict')
row('ENat.sub_sub_cancel','∀ (a b:ENat), a≠etop→b≤a→a-(a-b)=b','  exact eSubCancelCF CERT','subcancel')
row('ENat.add_left_injective_of_ne_top','∀ (n:ENat), n≠etop→∀ (a b:ENat), a+n=b+n→a=b','  intro n h a b e\n  exact eAddInjectRightCF CERT n a b h e','addcancel')
row('ENat.add_right_injective_of_ne_top','∀ (n:ENat), n≠etop→∀ (a b:ENat), n+a=n+b→a=b','  intro n h a b e\n  exact eAddInjectCF CERT n a b h e','addcancel')
row('ENat.mul_right_strictMono','∀ (a:ENat), a≠ezero→a≠etop→∀ (x y:ENat), x<y→emul a x<emul a y','  intro a h0 ht x y h\n  exact eMulStrictCF CERT a x y h0 ht h','mulstrict')
row('ENat.mul_left_strictMono','∀ (a:ENat), a≠ezero→a≠etop→∀ (x y:ENat), x<y→emul x a<emul y a','  intro a h0 ht x y h\n  exact eMulStrictRightCF CERT a x y h0 ht h','mulstrict')
row('ENat.mul_le_mul_left_iff','∀ (a x y:ENat), a≠ezero→a≠etop→(emul a x≤emul a y↔x≤y)','  exact eMulLeCF CERT','mulle')
row('ENat.mul_le_mul_right_iff','∀ (a x y:ENat), a≠ezero→a≠etop→(emul x a≤emul y a↔x≤y)','  exact eMulLeRightCF CERT','mulle')
row('ENat.mul_le_mul_of_le_right','∀ (a x y:ENat), x≤y→a≠ezero→a≠etop→emul x a≤emul y a','  exact eMulLeMonoRightCF CERT','mulle')
row('ENat.self_le_mul_right','∀ (c a:ENat), c≠ezero→a≤emul a c','  intro c a hc\n  exact eSelfMulCF CERT a c hc','selfmul')
row('ENat.self_le_mul_left','∀ (c a:ENat), c≠ezero→a≤emul c a','  intro c a hc\n  exact eSelfMulLeftCF CERT a c hc','selfmul')
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
