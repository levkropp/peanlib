import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const n=V(2),a=V(1),b=V(0),ab=lt(a,b),bn=lt(b,n),c=V(0),ac=lt(shift(a),c),cb=lt(c,shift(b)),cn=lt(c,shift(n))
const NAT=['all',imp(ac,not(cb))],FIN=['all',imp(cn,imp(ac,not(cb)))],A=and(ab,NAT),B=and(ab,FIN),goal=['iff',A,B]
const natApp=['mp',cb,['mp',ac,['spec',shift(NAT)[1],c,['right',shift(ab),'hyp']],'hyp'],'hyp']
const finApp=['mp',cb,['mp',ac,['mp',cn,['spec',shift(FIN)[1],c,['right',shift(ab),'hyp']],lin(4,[shift(bn),cb],cn)],'hyp'],'hyp']
const p=['both',['intro',['both',['left',NAT,'hyp'],['gen',['intro',['intro',['intro',natApp]]]]]],['intro',['both',['left',FIN,'hyp'],['gen',['intro',['intro',finApp]]]]]]
const task=['pa',wrap(3,[bn],goal),'?'],proof=['gen',['gen',['gen',['intro',p]]]],id='covby_'+sha(line(task)).slice(0,16)
const rows=[{name:'Fin.coe_covBy_iff',task,proof,ast:task[1],id,binders:['n','a','b'],args:['n','a.val','b.val','b.isLt'],host:'Iff.intro (fun h => let e := certificate.mp h; ⟨e.1,fun c => e.2 c.val c.isLt⟩) (fun h => certificate.mpr ⟨h.1,fun c hc => h.2 (c:=⟨c,hc⟩)⟩)'}]
save('.work/fin-gcd6/plans-covby.json',JSON.stringify(rows))
