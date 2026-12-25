import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const n=V(2),x=V(1),y=V(0),p=lt(x,y),q=le(y,x),B=[lt(x,s(n)),lt(y,s(n))],neq=not(eq(x,y))
const G=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
const ex=['ex',and(lt(V(0),V(3)),['all',imp(lt(V(0),s(V(4))),imp(G(V(2),V(1),V(0)),eq(V(0),V(3))))])]
const rev=['all',['all',imp(G(V(2),V(1),V(0)),not(eq(V(0),V(2))))]]
function witnessProof(context,w,hs,known,which){
 const pred=instantiate(shift(ex,context)[1],w)
 const [bound,all]=pred.slice(1)
 const [graph,goal]=all[1][2].slice(1)
 const guard=graph[which][1],consequence=graph[which][2],other=graph[which===1?2:1]
 const h=hs.map(t=>shift(t)),g=lin(4+context,h,guard)
 return ['witness',w,['both',lin(3+context,hs,bound),['gen',['intro',['intro',['have',consequence,['mp',guard,[which===1?'left':'right',other,'hyp'],g],lin(4+context,[...h,consequence],goal)]]]]]]
}
const yes=witnessProof(0,x,[...B,p],p,1)
const xp=lt(0,x),predEq=eq(V(2),s(V(0)))
const xpProof=['mp',xp,['use','rp_pos_pred',x],lin(3,[...B,q,lt(y,x)],xp)]
const backwards=witnessProof(1,V(0),[...B.map(t=>shift(t)),shift(q),shift(lt(y,x)),predEq],shift(q),2)
const strict=lt(y,x)
const strictNo=not(strict)
const xley=le(x,y)
const strictDerivation=['dne',['intro',['have',xley,['mp',strictNo,['use','rp_not_lt',y,x],'hyp'],['mp',eq(x,y),'hyp',lin(3,[q,xley],eq(x,y))]]]]
const no=['have',q,['mp',not(p),['use','rp_not_lt',x,y],'hyp'],['have',strict,strictDerivation,['obtain',predEq,xpProof,backwards]]]
const forward=['intro',['dne',['intro',['mp',not(p),['intro',['mp',ex,'hyp',no]],['intro',['mp',ex,'hyp',yes]]]]]]
const graph=rev[1][1][1],dest=rev[1][1][2],u=graph[1][1],v=graph[2][1]
function anti(which,h){
 const r=graph[which][2],oo=graph[which===1?2:1]
 return ['have',r,['mp',h,[which===1?'left':'right',oo,'hyp'],'hyp'],['intro',lin(5,[h,r,dest[1]],'bot')]]
}
const reverse=['gen',['gen',['intro',['dne',['intro',['mp',not(u),['intro',['mp',dest,'hyp',['have',v,['mp',not(u),['use','rp_not_lt',u[1],u[2]],'hyp'],anti(2,v)]]],['intro',['mp',dest,'hyp',anti(1,u)]]]]]]]]
let goal=and(imp(neq,ex),rev),proof=['both',forward,reverse]
for(let k=0;k<B.length;k++)proof=['intro',proof];for(let k=0;k<3;k++)proof=['gen',proof]
const task=['pa',wrap(3,B,goal),'?'],id='holeexists_'+sha(line(task)).slice(0,16),sg='Peanlib.FinAboveSupport.aboveGraph'
const forwardHost='fun h => by obtain ⟨z,hz,ha⟩ := certificate.1 (fun e => h (Fin.eq_of_val_eq e)); exact ⟨⟨z,hz⟩, Fin.eq_of_val_eq (ha _ (y.succAbove ⟨z,hz⟩).isLt ('+sg+' y ⟨z,hz⟩))⟩'
const rows=[
 {name:'Fin.exists_succAbove_eq',binders:['n','x','y','h'],args:['n','x.val','y.val','x.isLt','y.isLt'],host:'('+forwardHost+') h'},
 {name:'Fin.exists_succAbove_eq_iff',binders:['n','y','x'],args:['n','x.val','y.val','x.isLt','y.isLt'],host:'Iff.intro (fun ⟨z,h⟩ e => certificate.2 z.val (y.succAbove z).val ('+sg+' y z) ((congrArg Fin.val h).trans (congrArg Fin.val e))) ('+forwardHost+')'}
].map(p=>({...p,task,proof,ast:task[1],id,aboveSupport:true}))
save('.work/fin-gcd6/plans-holeexists.json',JSON.stringify(rows));console.log('planned',rows.length)

