import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const n=V(1),d=V(0),dvd=(a,b)=>['ex',eq(mul(shift(a),V(0)),shift(b))],cp=['all',imp(dvd(V(0),shift(n)),imp(dvd(V(0),shift(d)),eq(V(0),1)))],le0=le(add(mul(n,1),mul(0,d)),add(mul(0,1),mul(0,d))),n0=eq(n,0),d1=eq(d,1),goal=and(n0,d1)
const nP=lin(2,[le0],n0),dn=dvd(d,n),dd=dvd(d,d),dP=['mp',dd,['mp',dn,['spec',cp[1],d,'hyp'],['witness',0,['trans',0,'ring',['symm','hyp']]]],['witness',1,'ring']]
const task=['pa',wrap(2,[cp,le0],goal),'?'],proof=['gen',['gen',['intro',['intro',['have',n0,nP,['both','hyp',dP]]]]]],id='nnratlift_'+sha(line(task)).slice(0,16),R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',L='Peanlib.NNRatLiftSupport.',rows=[]
for(const [name,q,binders,head]of [['toNNRat_coe','q',['q'],'∀ (q : '+R+'NNQ), '],['toNNRat_coe_nat','('+R+'nnNat n)',['n'],'∀ (n : Nat), ']]){
 const args=['('+R+'nnnum '+q+')','('+R+'nnden '+q+')','('+R+'reducedRealize ('+R+'nnnum '+q+') ('+R+'nnden '+q+') '+q+'.val.reduced)']
 rows.push({name:'NNRat.'+name,task,proof,ast:task[1],id,ratCoreSupport:true,ratOrderSupport:true,ratLiftSupport:true,binders,args,normalizedType:head+L+'nnTo '+q+'.val = '+q,host:'by\n    apply Subtype.ext\n    change '+L+'rmax '+q+'.val '+R+'rzero = '+q+'.val\n    unfold '+L+'rmax\n    split\n    · rename_i h; have e := certificate (('+O+'nnNonposRaw '+q+').mp h); exact congrArg Subtype.val ('+R+'nnZeroOfAbsDen e.1 e.2).symm\n    · rfl'})
}
save('.work/nnrat-complete/plans-lift.json',JSON.stringify(rows))
