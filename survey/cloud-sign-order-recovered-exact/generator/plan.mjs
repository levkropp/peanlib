import '../../tools/proofs.mjs'
import {entries,request,vars,v,add,eq,lt,le,neg,imp,and,conj,every,impl,all,gen,gens,intro,intros,pack,both,left,right,via,sym,lemma,apply,use,witness,mp,cases,absurd,have,congr,spec,replace} from '../../tools/calculus.mjs'
import {refl,weaken,unsucc,prev,posSucc,change,strict,eqLE,zero,ne,conflict,plus,plusLt,convert,cancel,cancelLt} from '../../tools/order.mjs'
import {iff} from '../../tools/divisibility.mjs'
import {either} from '../../tools/sequence.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,b,na,nb]=vars('a b negA negB')
const val=t=>typeof t==='number'?t:t[0]==='+'?val(t[1])+val(t[2]):t[0]==='s'?1+val(t[1]):(()=>{throw Error('term '+JSON.stringify(t))})()
const truth=f=>f==='bot'?false:f[0]==='='?val(f[1])===val(f[2]):f[0]==='le'?val(f[1])<=val(f[2]):f[0]==='lt'?val(f[1])<val(f[2]):f[0]==='imp'?(!truth(f[1])||truth(f[2])):f[0]==='not'?!truth(f[1]):f[0]==='and'?(truth(f[1])&&truth(f[2])):f[0]==='iff'?truth(f[1])===truth(f[2]):(()=>{throw Error('formula '+JSON.stringify(f))})()
const proof=f=>{
 if(!truth(f))throw Error('false target '+JSON.stringify(f))
 let [tag,x,y]=f
 switch(tag){
 case '=':return 'ring'
 case 'le':return witness(val(y)-val(x),'ring')
 case 'lt':return witness(val(y)-val(x)-1,'ring')
 case 'not':return refute(x)
 case 'imp':return intro(truth(y)?proof(y):absurd(mp(x,refute(x),'hyp')))
 case 'and':return both(proof(x),proof(y))
 case 'iff':return both(proof(imp(x,y)),proof(imp(y,x)))
 default:throw Error(tag)
 }}
const refute=f=>{
 if(truth(f))throw Error('true refutation '+JSON.stringify(f))
 if(f==='bot')return intro('hyp')
 const [tag,x,y]=f
 switch(tag){
 case '=':return val(x)<val(y)?ne(x,y,proof(lt(x,y))):intro(mp(eq(y,x),ne(y,x,proof(lt(y,x))),sym()))
 case 'le':return intro(conflict(y,x,proof(lt(y,x)),'hyp'))
 case 'lt':return intro(conflict(x,y,'hyp',proof(le(y,x))))
 case 'not':return intro(mp(x,'hyp',proof(x)))
 case 'imp':return intro(mp(y,refute(y),mp(x,'hyp',proof(x))))
 case 'and':return truth(x)?intro(mp(y,refute(y),right(x))):intro(mp(x,refute(x),left(y)))
 case 'iff':return truth(x)?intro(mp(y,refute(y),mp(x,left(imp(y,x)),proof(x)))):intro(mp(x,refute(x),mp(y,right(imp(x,y)),proof(y))))
 default:throw Error(tag)
 }}
const exhaustive=(xs,g)=>{if(xs.length===0)return proof(g);const [x,...rest]=xs
 const branch=n=>change(t=>replace(g,new Map([[x,t]])),n,x,sym(),exhaustive(rest,replace(g,new Map([[x,n]]))))
 const contradiction=mp(eq(x,0),'hyp',eqLE(x,0,unsucc(x,0,strict(x,1,unsucc(x,1,strict(x,2,'hyp','hyp')),'hyp')),zero(x)))
 return cases(g,eq(x,0),branch(0),cases(g,eq(x,1),branch(1),cases(g,eq(x,2),branch(2),absurd(contradiction))))}
const laws=[]
function finite(name,xs,hs,g){const body=impl(...hs,g); const bounds=xs.map(x=>le(x,2));lemma('sign_'+name,xs,bounds,body,exhaustive(xs,body));laws.push('sign_'+name)}
finite('trichotomy',[a],[],either(eq(a,0),either(eq(a,1),eq(a,2))))
finite('nonneg_iff',[a],[],iff(le(1,a),either(eq(a,1),eq(a,2))))
finite('nonneg_iff_ne_neg_one',[a],[],iff(le(1,a),neg(eq(a,0))))
finite('neg_one_lt_iff',[a],[],iff(lt(0,a),le(1,a)))
finite('nonpos_iff',[a],[],iff(le(a,1),either(eq(a,0),eq(a,1))))
finite('nonpos_iff_ne_one',[a],[],iff(le(a,1),neg(eq(a,2))))
finite('lt_one_iff',[a],[],iff(lt(a,2),le(a,1)))
finite('neg_iff',[a],[],iff(lt(a,1),eq(a,0)))
finite('le_neg_one_iff',[a],[],iff(le(a,0),eq(a,0)))
finite('pos_iff',[a],[],iff(lt(1,a),eq(a,2)))
finite('one_le_iff',[a],[],iff(le(2,a),eq(a,2)))
finite('neg_one_le',[a],[],le(0,a))
finite('le_one',[a],[],le(a,2))
finite('not_lt_neg_one',[a],[],neg(lt(a,0)))
finite('not_one_lt',[a],[],neg(lt(2,a)))
finite('self_eq_neg_iff',[a,na],[eq(add(a,na),2)],iff(eq(a,na),eq(a,1)))
finite('neg_eq_self_iff',[a,na],[eq(add(a,na),2)],iff(eq(na,a),eq(a,1)))
finite('neg_eq_zero_iff',[a,na],[eq(add(a,na),2)],iff(eq(na,1),eq(a,1)))
lemma('sign_neg_one_lt_one',[],[],lt(0,2),proof(lt(0,2)));laws.push('sign_neg_one_lt_one')
const hs=[eq(add(a,na),2),eq(add(b,nb),2)]
const relation=(name,ord,plusOrd,cancelOrd,ref)=>{
 const transport=(a,b,c,d,h,e,f)=>change(t=>ord(a,t),d,b,f,change(t=>ord(t,d),c,a,sym(e),h))
 const fwd=cancelOrd(b,a,na,transport(add(b,na),add(a,na),add(na,b),add(nb,b),
   plusOrd(na,nb,b,b,'hyp',refl(b)),'ring',via(add(b,nb),'ring',2,'hyp',sym())))
 const back=cancelOrd(na,nb,b,transport(add(na,b),add(nb,b),add(b,na),add(a,na),
   plusOrd(b,a,na,na,'hyp',refl(na)),'ring',via(2,'hyp',add(b,nb),sym(),'ring')))
 lemma('sign_'+name,[a,b,na,nb],hs,iff(ord(na,nb),ord(b,a)),both(intro(fwd),intro(back)));laws.push('sign_'+name)
}
relation('neg_le_neg_iff',le,plus,cancel); relation('neg_lt_neg_iff',lt,plusLt,cancelLt)
const goals=laws.map(n=>{const r=entries.get(n);return every(r.xs,impl(...r.hs,r.goal))})
lemma('sign_order_bundle',[],[],conj(...goals),pack(...laws.map(n=>use(n))))
let draft=request('sign_order_bundle');const task=['pa',draft[1],'?']
console.log('sign_order_bundle',laws.length,'proof bytes',JSON.stringify(draft).length)
if(process.argv.includes('--dry'))process.exit(0)
const w=prover([]);try{const r=await w.verify(task,draft,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues));process.exitCode=1}else{const p=resolve(process.argv[2]);saveResult(r,p);console.log('RETAIN',installReplayArtifacts(r,p));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}}finally{await w.close()}
