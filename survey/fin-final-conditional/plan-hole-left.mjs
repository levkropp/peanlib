import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const n=V(2),p=V(1),q=V(0),h1=lt(p,s(n)),h2=lt(q,s(n)),neq=not(eq(p,q)),les=lt(p,q),rev=lt(q,p)
const G=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
// Under the existential and both bounded universals: b,a,i,q,p,n.
const C=imp(G(V(4),V(2),V(1)),imp(G(V(3),V(2),V(0)),not(eq(V(1),V(0)))))
const Q2=['all',imp(lt(V(0),s(V(5))),C)],Q1=['all',imp(lt(V(0),s(V(4))),Q2)]
const ex=['ex',and(lt(V(0),V(3)),Q1)]
function branch(w,relation,first){
 const body=instantiate(ex[1],w),[bound,all1]=body.slice(1),all2=all1[1][2],imp1=all2[1][2],ga=imp1[1],gb=imp1[2][1],dest=imp1[2][2]
 const g1=ga[first?2:1],g2=gb[first?1:2],o1=ga[first?1:2],o2=gb[first?2:1]
 const h=[shift(relation,2)]
 const gu1=lin(5,h,g1[1]),gu2=lin(5,h,g2[1])
 const proof=['have',g1[2],['mp',g1[1],[first?'right':'left',o1,'hyp'],gu1],['have',g2[2],['mp',g2[1],[first?'left':'right',o2,'hyp'],gu2],['intro',lin(5,[g1[2],g2[2],dest[1]],'bot')]]]
 return ['witness',w,['both',lin(3,[h1,h2,relation],bound),['gen',['intro',['gen',['intro',['intro',['intro',proof]]]]]]]]
}
const yes=branch(p,les,true),qle=le(q,p),ple=le(p,q),strict=['dne',['intro',['have',ple,['mp',not(rev),['use','rp_not_lt',q,p],'hyp'],['mp',eq(p,q),'hyp',lin(3,[qle,ple],eq(p,q))]]]]
const no=['have',qle,['mp',not(les),['use','rp_not_lt',p,q],'hyp'],['have',rev,strict,branch(q,rev,false)]]
let proof=['dne',['intro',['mp',not(les),['intro',['mp',ex,'hyp',no]],['intro',['mp',ex,'hyp',yes]]]]]
for(let i=0;i<3;i++)proof=['intro',proof];for(let i=0;i<3;i++)proof=['gen',proof]
const task=['pa',wrap(3,[h1,h2,neq],ex),'?'],sg='Peanlib.FinAboveSupport.aboveGraph',id='holeleft_'+sha(line(task)).slice(0,16)
const host='fun h => by\n    have hn : p.val ≠ q.val → False := by\n      intro e\n      obtain ⟨i,hi,hd⟩ := certificate e\n      let j : Fin n := ⟨i,hi⟩\n      exact hd _ (p.succAbove j).isLt _ (q.succAbove j).isLt ('+sg+' p j) ('+sg+' q j) (congrArg (fun f => (f j).val) h)\n    exact Fin.eq_of_val_eq (match Nat.decEq p.val q.val with | isTrue e => e | isFalse e => False.elim (hn e))'
const noClass=host
const rows=[
 {name:'Fin.succAbove_left_injective',binders:['n','p','q','h'],args:['n','p.val','q.val','p.isLt','q.isLt'],host:'('+noClass+') h'},
 {name:'Fin.succAbove_left_inj',binders:['n','p','q'],args:['n','p.val','q.val','p.isLt','q.isLt'],host:'Iff.intro ('+noClass+') (fun h => congrArg Fin.succAbove h)'}
].map(p=>({...p,task,proof,ast:task[1],id,aboveSupport:true}))
save('.work/fin-gcd6/plans-hole-left.json',JSON.stringify(rows));console.log('planned',rows.length)



