import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const i=V(3),j=V(2),a=V(1),b=V(0),x=add(a,b),y=add(i,j),p=lt(j,i),q=le(i,j)
const G=and(imp(p,eq(a,j)),imp(q,eq(a,s(j)))),P=and(imp(p,eq(add(b,1),i)),imp(q,eq(b,i)))
const even=['ex',eq(shift(x),add(V(0),V(0)))],odd=['ex',eq(shift(y),add(mul(2,V(0)),1))],goal=['iff',even,odd]
const branchA=eq(add(x,1),y),branchB=eq(x,add(y,1))
function parity(eqSum,plusOne){
 const h0=shift(eqSum),eb=even[1],ob=odd[1]
 let forward,backward
 if(plusOne){
  forward=['witness',V(0),lin(5,[h0,eb],instantiate(shift(odd)[1],V(0)))]
  backward=['witness',V(0),lin(5,[h0,ob],instantiate(shift(even)[1],V(0)))]
 }else{
  const pos=lt(0,V(0)),predEq=eq(V(1),s(V(0)))
  const getPred=['mp',pos,['use','rp_pos_pred',V(0)],lin(5,[h0,eb],pos)]
  const od=instantiate(shift(odd,2)[1],V(0))
  forward=['obtain',predEq,getPred,['witness',V(0),lin(6,[shift(h0),shift(eb),predEq],od)]]
  backward=['witness',s(V(0)),lin(5,[h0,ob],instantiate(shift(even)[1],s(V(0))))]
 }
 return ['both',['intro',['obtain',eb,'hyp',forward]],['intro',['obtain',ob,'hyp',backward]]]
}
function branch(guard,ga,gb,otherA,otherB,eqSum,truth){
 const left=truth?['left',otherA,'hyp']:['right',otherA,'hyp'],right=truth?['left',otherB,'hyp']:['right',otherB,'hyp']
 return ['have',ga,['mp',guard,left,'hyp'],['have',gb,['mp',guard,right,'hyp'],['have',eqSum,lin(4,[ga,gb],eqSum),parity(eqSum,truth)]]]
}
const yes=branch(p,G[1][2],P[1][2],G[2],P[2],branchA,true)
const no=['have',q,['mp',not(p),['use','rp_not_lt',j,i],'hyp'],branch(q,G[2][2],P[2][2],G[1],P[1],branchB,false)]
let proof=['dne',['intro',['mp',not(p),['intro',['mp',goal,'hyp',no]],['intro',['mp',goal,'hyp',yes]]]]]
for(let k=0;k<2;k++)proof=['intro',proof];for(let k=0;k<4;k++)proof=['gen',proof]
const task=['pa',wrap(4,[G,P],goal),'?']
const name='Fin.even_succAbove_add_predAbove',N='Peanlib.FinAboveSupport.'
const row={name,task,proof,ast:task[1],id:'parity_'+sha(line(task)).slice(0,16),predSupport:true,binders:['n','i','j'],args:['i.val','j.val','(i.succAbove j).val','('+N+'predAboveClean j i).val','('+N+'aboveGraph i j)','('+N+'predAboveGraph j i)'],host:'certificate',normalizedType:'∀ {n : Nat} (i : Fin (n+1)) (j : Fin n), (∃ k : Nat, (i.succAbove j).val + ('+N+'predAboveClean j i).val = k+k) ↔ (∃ k : Nat, i.val+j.val = 2*k+1)'}
save('.work/fin-gcd6/plans-parity.json',JSON.stringify([row]));console.log(name,'planned',JSON.stringify(proof).length)
