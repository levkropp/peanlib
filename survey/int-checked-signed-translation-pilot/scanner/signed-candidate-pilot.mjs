import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,le,lt,neg,imp,and,conj,every,exists,intro,intros,mp,pack,both,left,right,unpack,obtainAll,witnesses,via,sym,lemma,apply,use,cases,request} from '../tools/calculus.mjs'
import {refl,fromEq,trans,plus,cancel,opposite,convert,plusLt,cancelLt} from '../tools/order.mjs'
import {sub} from '../tools/graphs.mjs'
import {subEq} from '../tools/truncated.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {join,resolve} from 'node:path'
import {mkdirSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'

const [ap,an,bp,bn,cp,cn,mp0,mn,xp,xn,vp,vn,u,w,a,b,d]=vars('ap an bp bn cp cn mp mn xp xn vp vn u w a b d')
const A=[ap,an],B=[bp,bn],V=[vp,vn],X=[xp,xn],M=[mp0,mn],Z=[0,0]
const shift=(x,z)=>[add(x[0],z[1]),add(x[1],z[0])]
const sides=(x,y)=>[add(x[0],y[1]),add(x[1],y[0])]
const phi=(tag,x,y)=>tag==='le'?le(...sides(x,y)):lt(...sides(x,y))
const iff=(x,y)=>and(imp(x,y),imp(y,x))
const C=[cp,cn]
const naturalArgs=[ap,an,bp,bn,cp,cn]
for(const tag of ['le','lt']){
  const [l,r]=sides(A,B),[l2,r2]=sides(shift(A,C),shift(B,C)),c=add(cp,cn)
  const p=phi(tag,A,B),q=phi(tag,shift(A,C),shift(B,C))
  const f=tag==='le'?convert(l2,r2,add(l,c),add(r,c),plus(l,r,c,c,'hyp',refl(c))):
    convert(s(l2),r2,s(add(l,c)),add(r,c),plusLt(l,r,c,c,'hyp',refl(c)))
  const g=tag==='le'?cancel(l,r,c,convert(add(l,c),add(r,c),l2,r2,'hyp')):
    cancelLt(l,r,c,convert(s(add(l,c)),add(r,c),s(l2),r2,'hyp'))
  lemma('signed_shift_'+tag,naturalArgs,[],iff(p,q),both(intro(f),intro(g)))
}
const congEq=(m,a,b,i,j)=>eq(add(a[0],add(b[1],add(mul(m[1],i),mul(m[0],j)))),add(a[1],add(b[0],add(mul(m[0],i),mul(m[1],j)))))
function cong(m,a,b){const [i,j]=vars('i j');return exists([i,j],congEq(m,a,b,i,j))}
const L=congEq(M,X,V,u,w),R=congEq(M,shift(X,V),Z,u,w)
const forward=obtainAll([u,w],L,'hyp',witnesses([u,w],via(L[1],'ring',L[2],'hyp','ring')))
const backward=obtainAll([u,w],R,'hyp',witnesses([u,w],via(R[1],'ring',R[2],'hyp','ring')))
// Direct raw pair congruence translation: subtract v from x and compare to zero.
// The arithmetic equation is independent of quotient representation or sign normality.
lemma('signed_shift_cong',[mp0,mn,xp,xn,vp,vn],[],iff(cong(M,X,V),cong(M,shift(X,V),Z)),both(intro(forward),intro(backward)))

function useIff(name,args,p,q,rev=false){
  return rev?mp(q,right(imp(p,q),use(name,...args)),'hyp'):
    mp(p,left(imp(q,p),use(name,...args)),'hyp')
}
for(const [tag,lo,hi] of [['ico','le','lt'],['ioc','lt','le']]){
  const p=[phi(lo,A,X),phi(hi,X,B),cong(M,X,V)]
  const q=[phi(lo,shift(A,V),shift(X,V)),phi(hi,shift(X,V),shift(B,V)),cong(M,shift(X,V),Z)]
  const ns=['signed_shift_'+lo,'signed_shift_'+hi,'signed_shift_cong']
  const as=[[ap,an,xp,xn,vp,vn],[xp,xn,bp,bn,vp,vn],[mp0,mn,xp,xn,vp,vn]]
  const f=unpack(p,'hyp',pack(...p.map((r,i)=>useIff(ns[i],as[i],r,q[i]))))
  const g=unpack(q,'hyp',pack(...p.map((r,i)=>useIff(ns[i],as[i],r,q[i],true))))
  lemma('signed_shift_'+tag+'_membership',[ap,an,bp,bn,mp0,mn,xp,xn,vp,vn],[],iff(conj(...p),conj(...q)),both(intro(f),intro(g)))
}
// The fresh scalar source Int.le_natCast_sub is exactly this natural
// truncated-difference graph claim under the signed coordinate decoding.
lemma('signed_truncated_cast_le',[a,b,d],[sub(a,b,d)],le(a,add(b,d)),
  cases(le(a,add(b,d)),le(b,a),
    fromEq(a,add(b,d),sym(subEq(a,b,d,'hyp'))),
    trans(a,b,add(b,d),opposite(b,a),['witness',d,'rfl'])))
const claims=['signed_truncated_cast_le','signed_shift_ico_membership','signed_shift_ioc_membership']
const forms=claims.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((q,p)=>imp(p,q),e.goal))})
lemma('scope_signed_interval_translation_bundle',[],[],conj(...forms),pack(...claims.map(k=>use(k))))
const id='scope_signed_interval_translation_bundle'
const proof=request(id),task=['pa',proof[1],'?']
const dest=resolve(process.argv[2]);writeFileSync(dest+'.pending-proof.json',JSON.stringify(proof)+'\n')
console.log('pending proof bytes',JSON.stringify(proof).length)
const worker=prover([])
try{
 const t=Date.now();const result=await worker.verify(task,proof,{receiptMode:'checked'})
 if(!result.ok){console.log('trial failure',JSON.stringify(result.trial.issues));process.exitCode=1}
 else {const rec=saveResult(result,dest);console.log('checked PA bundle',Date.now()-t,'ms',result.evidence.receiptSchema,result.evidence.checkerRevision,rec.arithmetic?.statement??'NEGATIVE-ONLY')}
}finally{await worker.close()}
