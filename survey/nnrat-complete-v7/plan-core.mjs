import {json,save,sha,line} from '../../tools/environment.mjs'
const v=i=>['v',i],eq=(a,b)=>['=',a,b],and=(a,b)=>['and',a,b],imp=(a,b)=>['imp',a,b],iff=(a,b)=>['iff',a,b],not=a=>['not',a],mul=(a,b)=>['*',a,b]
const wrap=(n,g)=>{for(let i=0;i<n;i++)g=['all',g];return g},rows=[],N='Peanlib.RatCoreBridge.',Q=N+'NNQ',num=N+'nnnum',den=N+'nnden',ri=N+'rnat',nn=N+'nnNat',rfields=N+'ratFields',nnfields=N+'nnFields',nnInt=N+'nnNumInt',z=N+'nnzero',o=N+'nnone'
function put(name,f,proof,binders,args,host,normalizedType){const task=['pa',f,'?'];rows.push({name:'NNRat.'+name,task,proof,ast:f,id:'nnratex_'+sha(line(task)).slice(0,16),binders,args,host,normalizedType,ratCoreSupport:true})}
const a=v(1),b=v(0),refl=wrap(2,and(eq(a,a),eq(b,b))),rproof=['gen',['gen',['both','ring','ring']]]
const ratRefl=q=>rfields+' (('+nnInt+' '+q+').symm.trans ((congrArg Int.ofNat certificate.1).trans ('+nnInt+' '+q+'))) certificate.2'
put('val_eq_cast',refl,rproof,['q'],[num+' q',den+' q'].map(x=>'('+x+')'),ratRefl('q'),'∀ (q : '+Q+'), q.val=q.val')
put('coe_mk',refl,rproof,['q','h'],['('+num+' (⟨q,h⟩ : '+Q+'))','q.den'],ratRefl('(⟨q,h⟩ : '+Q+')'),'∀ (q : Rat) (h : '+N+'rle '+N+'rzero q), (⟨q,h⟩ : '+Q+').val=q')
const eql=and(eq(v(3),v(1)),eq(v(2),v(0))),coord=wrap(4,imp(eql,eql)),cp=['gen',['gen',['gen',['gen',['intro','hyp']]]]],args=['('+num+' p)','('+den+' p)','('+num+' q)','('+den+' q)']
const extHost='by\n    have h1 := certificate ⟨congrArg (fun r : Rat => r.num.natAbs) h, congrArg Rat.den h⟩\n    exact '+nnfields+' h1.1 h1.2'
for(const name of ['ext','coe_injective'])put(name,coord,cp,['p','q','h'],args,extHost,'∀ {p q : '+Q+'}, p.val=q.val → p=q')
const eiff=wrap(4,iff(eql,eql)),ip=['gen',['gen',['gen',['gen',['both',['intro','hyp'],['intro','hyp']]]]]]
const fwd='fun h => let v := certificate.mp ⟨congrArg (fun r : Rat => r.num.natAbs) h,congrArg Rat.den h⟩; '+nnfields+' v.1 v.2'
const back='fun h => let v := certificate.mpr ⟨congrArg '+num+' h,congrArg '+den+' h⟩; '+rfields+' (('+nnInt+' p).symm.trans ((congrArg Int.ofNat v.1).trans ('+nnInt+' q))) v.2'
put('coe_inj',eiff,ip,['p','q'],args,'Iff.intro ('+fwd+') ('+back+')','∀ {p q : '+Q+'}, p.val=q.val ↔ p=q')
put('ne_iff',eiff,ip,['p','q'],args,'Iff.intro (fun h e => h (('+back+') e)) (fun h e => h (('+fwd+') e))','∀ {p q : '+Q+'}, p.val≠q.val ↔ p≠q')
for(const [name,n,qq]of [['coe_zero',0,z],['coe_one',1,o],['coe_natCast','n','('+nn+' n)']]){
 const vars=n==='n'?['n']:[],argn=n==='n'?['n','1']:[String(n),'1']
 put(name,refl,rproof,vars,argn,ratRefl(qq),(n==='n'?'∀ (n : Nat), ':'')+qq+'.val='+ri+' '+n)
}
for(const [name,n,qq]of [['mk_zero',0,z],['mk_natCast','n','('+nn+' n)']])put(name,refl,rproof,n==='n'?['n']:[],[String(n),'1'],nnfields+' certificate.1 certificate.2',(n==='n'?'∀ (n : Nat), ':'')+qq+'='+qq)
const r1=wrap(1,eq(v(0),v(0))),p1=['gen','ring'],r0=n=>eq(n,n)
for(const [name,n,head,qq,t]of [
 ['num_zero',0,'',z,'num'],['den_zero',1,'',z,'den'],['num_one',1,'',o,'num'],['den_one',1,'',o,'den'],
 ['num_natCast','n','∀ (n : Nat), ','('+nn+' n)','num'],['den_natCast',1,'∀ (n : Nat), ','('+nn+' n)','den'],
 ['num_ofNat','n','∀ (n : Nat) [inst : n.AtLeastTwo], ','('+nn+' n)','num'],['den_ofNat',1,'∀ (n : Nat) [inst : n.AtLeastTwo], ','('+nn+' n)','den']
]){
 const ty=head+(t==='num'?num:den)+' '+qq+'='+n,b=name.endsWith('_ofNat')?['n','inst']:name.endsWith('_natCast')?['n']:[]
 put(name,n==='n'?r1:r0(n),n==='n'?p1:'ring',b,n==='n'?['n']:[],'certificate',ty)
}
put('num_coe',r1,p1,['q'],['('+num+' q)'],'('+nnInt+' q).symm.trans (congrArg Int.ofNat certificate)','∀ (q : '+Q+'), q.val.num = Int.ofNat ('+num+' q)')
put('natAbs_num_coe',r1,p1,['q'],['('+num+' q)'],'certificate','∀ {q : '+Q+'}, q.val.num.natAbs = '+num+' q')
put('den_coe',r1,p1,['q'],['('+den+' q)'],'certificate','∀ {q : '+Q+'}, q.val.den = '+den+' q')
const dvd=(a,b)=>['ex',eq(mul(v(a[1]+1),v(0)),v(b[1]+1))],cpR=['all',imp(dvd(v(0),v(3)),imp(dvd(v(0),v(2)),eq(v(0),1)))],da=dvd(v(0),v(2)),db=dvd(v(0),v(1)),g=eq(v(0),1)
const copf=wrap(3,imp(cpR,imp(da,imp(db,g)))),copP=['gen',['gen',['gen',['intro',['intro',['intro',['mp',db,['mp',da,['spec',cpR[1],v(0),'hyp'],'hyp'],'hyp']]]]]]]
put('coprime_num_den',copf,copP,['q'],['('+num+' q)','('+den+' q)','(Nat.gcd ('+num+' q) ('+den+' q))','('+N+'reducedRealize ('+num+' q) ('+den+' q) q.val.reduced)','(Peanlib.SubgraphSupport.gcdGraph ('+num+' q) ('+den+' q)).1','(Peanlib.SubgraphSupport.gcdGraph ('+num+' q) ('+den+' q)).2.1'],'certificate','∀ (q : '+Q+'), Nat.gcd ('+num+' q) ('+den+' q)=1')
save('.work/nnrat-complete/plans-core.json',JSON.stringify(rows));console.log('planned',rows.length)
