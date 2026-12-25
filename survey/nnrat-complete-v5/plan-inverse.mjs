import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const R='Peanlib.RatCoreBridge.',I='Peanlib.NNRatInverseSupport.',N=R+'NNQ',num=R+'nnnum',den=R+'nnden',inv=I+'nninv',q='('+inv+' q)',args=['('+num+' q)','('+den+' q)','('+num+' '+q+')','('+den+' '+q+')','('+I+'nnInvGraph q)']
const n=V(3),d=V(2),m=V(1),e=V(0),nz=not(eq(n,0)),z0=eq(n,0),d1=eq(d,1),Z=and(z0,d1),ne=not(Z)
const IG=and(imp(z0,and(eq(m,0),eq(e,d))),imp(nz,and(eq(m,d),eq(e,n))))
const dvd=(a,b)=>['ex',eq(mul(shift(a),V(0)),shift(b))]
const cp=['all',imp(dvd(V(0),shift(n)),imp(dvd(V(0),shift(d)),eq(V(0),1)))]
const dn=dvd(d,n),dd=dvd(d,d),cpD=['mp',dd,['mp',dn,['spec',cp[1],d,'hyp'],['witness',0,['trans',0,'ring',['symm','hyp']]]],['witness',1,'ring']]
const nzP=['intro',['mp',Z,'hyp',['both','hyp',cpD]]]
const goal=and(eq(m,d),eq(e,n)),task=['pa',wrap(4,[IG,cp,ne],goal),'?'],proof=['gen',['gen',['gen',['gen',['intro',['intro',['intro',['mp',nz,['right',IG[1],'hyp'],nzP]]]]]]]],id='nnratinv_'+sha(line(task)).slice(0,16)
const rows=[]
for(const [name,prj,ty]of [['num_inv_of_ne_zero',1,num+' '+q+'='+den+' q'],['den_inv_of_ne_zero',2,den+' '+q+'='+num+' q']])rows.push({name:'NNRat.'+name,task,proof,ast:task[1],id,ratCoreSupport:true,ratInvSupport:true,binders:['q','h'],args:[...args,'('+R+'reducedRealize ('+num+' q) ('+den+' q) q.val.reduced)','(fun e => h ('+R+'nnZeroOfAbsDen e.1 e.2))'],host:'certificate.'+prj,normalizedType:'∀ {q : '+N+'}, q ≠ '+R+'nnzero → '+ty})
const rG=and(eq(m,m),eq(e,e)),t2=['pa',wrap(4,[IG],rG),'?'],p2=['gen',['gen',['gen',['gen',['intro',['both','ring','ring']]]]]]
rows.push({name:'NNRat.coe_inv',task:t2,proof:p2,ast:t2[1],id:'nnratinv_'+sha(line(t2)).slice(0,16),ratCoreSupport:true,ratInvSupport:true,binders:['q'],args,host:R+'ratFields (('+R+'nnNumInt '+q+').symm.trans ((congrArg Int.ofNat certificate.1).trans ('+R+'nnNumInt '+q+'))) certificate.2',normalizedType:'∀ (q : '+N+'), '+q+'.val = '+R+'rinv q.val'})
save('.work/nnrat-complete/plans-inverse.json',JSON.stringify(rows))
