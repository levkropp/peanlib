import './pell-natural-prior.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,mp,pack,both,left,right,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,posMul,convert,change,plusLt,posSucc} from '../tools/order.mjs'
import {entry,cells,either} from '../tools/sequence.mjs'
import {pos,addRightCan} from '../tools/divisibility.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
const [a,d,rp,rn,bp,bn,x,y,n,t]=vars('a d rp rn bp bn x y n t')
const sq=x=>mul(x,x),R=[rp,rn],B=[bp,bn]
const normal=([p,n])=>eq(mul(p,n),0)
const S=(c,a,d,b)=>le(mul(mul(c,a),a),mul(mul(d,b),b))
const ngParts=[either(eq(rn,0),eq(bn,0)),imp(neg(eq(rn,0)),S(1,rn,d,bp)),imp(neg(eq(bn,0)),S(d,bn,1,rp))]
const NG=conj(...ngParts)
const Npos=add(add(sq(s(rp)),sq(rn)),mul(d,add(mul(bp,bn),mul(bn,bp))))
const Nneg1=add(add(mul(s(rp),rn),mul(rn,s(rp))),add(mul(d,add(sq(bp),sq(bn))),1))
const norm=eq(Npos,Nneg1)
const zeroPos=(p,n)=>['dne',intro(mp(eq(0,mul(p,n)),ne(0,mul(p,n),posMul(p,n,pos(p),pos(n))),sym()))]
const rn2=sq(rn),Eplus=mul(d,sq(bp)),Eminus=mul(d,sq(bn))
const negEq0=via(Npos,sym(rw(rp,0,'hyp',rw(bn,0,'hyp','ring'))),Nneg1,'hyp',rw(rp,0,'hyp',rw(bn,0,'hyp','ring')))
const negEq=addRightCan(rn2,add(mul(2,rn),Eplus),1,negEq0)
const negBound=convert(rn2,Eplus,mul(mul(1,rn),rn),mul(mul(d,bp),bp),mp(neg(eq(rn,0)),'hyp','hyp'))
const negGrow=convert(s(Eplus),add(mul(2,rn),Eplus),s(add(0,Eplus)),add(mul(2,rn),Eplus),plusLt(0,mul(2,rn),Eplus,Eplus,posMul(2,rn,posSucc(1),pos(rn)),refl(Eplus)))
const negContra=conflict(Eplus,rn2,change(t=>lt(Eplus,t),add(mul(2,rn),Eplus),rn2,sym(negEq),negGrow),negBound)
const negZero=['dne',intro(have(eq(rp,0),zeroPos(rp,rn),have(eq(bn,0),mp(neg(eq(rn,0)),'hyp','hyp'),absurd(negContra))))]
const posEq0=via(Npos,sym(rw(rn,0,'hyp',rw(bp,0,'hyp','ring'))),Nneg1,'hyp',rw(rn,0,'hyp',rw(bp,0,'hyp','ring')))
const posEq=addRightCan(add(sq(rp),mul(2,rp)),Eminus,1,posEq0)
const posBound=convert(Eminus,sq(rp),mul(mul(d,bn),bn),mul(mul(1,rp),rp),mp(neg(eq(bn,0)),'hyp','hyp'))
const posGrow=convert(s(sq(rp)),add(sq(rp),mul(2,rp)),s(add(0,sq(rp))),add(mul(2,rp),sq(rp)),plusLt(0,mul(2,rp),sq(rp),sq(rp),posMul(2,rp,posSucc(1),pos(rp)),refl(sq(rp))))
const rpZero=['dne',intro(absurd(conflict(sq(rp),Eminus,change(t=>lt(sq(rp),t),add(sq(rp),mul(2,rp)),Eminus,posEq,posGrow),posBound)))]
const emZero=via(add(sq(rp),mul(2,rp)),sym(posEq),rw(rp,0,'hyp','ring'))
const posContra=mp(eq(0,Eminus),ne(0,Eminus,posMul(d,sq(bn),'hyp',posMul(bn,bn,pos(bn),pos(bn)))),sym(emZero))
const imagZero=['dne',intro(have(eq(bp,0),zeroPos(bp,bn),have(eq(rp,0),rpZero,absurd(posContra))))]
const normFinal=via(Npos,sym(rw(rn,0,'hyp',rw(bn,0,'hyp','ring'))),Nneg1,'hyp',rw(rn,0,'hyp',rw(bn,0,'hyp','ring')))
lemma('pell_special_signed_nonnegative',[d,...R,...B],[lt(0,d),normal(R),normal(B),NG,norm],conj(eq(rn,0),eq(bn,0),eq(sq(s(rp)),add(mul(d,sq(bp)),1))),
 unpack(ngParts,'hyp',have(eq(rn,0),negZero,have(eq(bn,0),imagZero,pack('hyp','hyp',normFinal)))))
const dOneProof=via(add(d,1),'hyp',rw(d,0,'hyp','ring'))
const dBad=conflict(1,sq(a),trans(2,4,sq(a),witness(2),convert(4,sq(a),mul(2,2),sq(a),times(2,a,2,a,'hyp','hyp'))),fromEq(sq(a),1,'hyp'))
lemma('pell_special_parameter_positive',[a,d],[lt(1,a),eq(sq(a),add(d,1))],lt(0,d),pos(d,intro(have(eq(sq(a),1),dOneProof,absurd(dBad)))))
function G(a,d,n,x,y){const [A,B,C,D,I,X,Y]=vars('codeX strideX codeY strideY index xValue yValue'),Xc=cells(A,B),Yc=cells(C,D),f=(x,y)=>add(mul(x,a),mul(d,y)),g=(x,y)=>add(x,mul(y,a));return exists([A,B,C,D],conj(Xc(0,1),Yc(0,0),every([I,X,Y],impl(lt(I,n),Xc(I,X),Yc(I,Y),and(Xc(s(I),f(X,Y)),Yc(s(I),g(X,Y))))),Xc(n,x),Yc(n,y)))}
const goal=conj(eq(rn,0),eq(bn,0),ex(n,G(a,d,n,s(rp),bp)))
const fields=[eq(rn,0),eq(bn,0),eq(sq(s(rp)),add(mul(d,sq(bp)),1))]
const naturalUse=invoke([y,x],[eq(sq(x),add(mul(d,sq(y)),1))],ex(n,G(a,d,n,x,y)),[bp,s(rp)],['hyp'],apply('pell_solution_complete',[a,d]))
lemma('scope_pell_special_signed_solutions',[a,d,...R,...B],[lt(1,a),eq(sq(a),add(d,1)),normal(R),normal(B),NG,norm],goal,
 unpack(fields,apply('pell_special_signed_nonnegative',[d,...R,...B],[apply('pell_special_parameter_positive',[a,d]),'hyp','hyp','hyp','hyp']),pack('hyp','hyp',naturalUse)))
const anchor=JSON.parse(fs.readFileSync('../peanlib-release-cloud/survey/checked-quadratic-pell-solution-complete-cohort/evidence/task.json','utf8'))[1]
const proof=conditionalRequest('scope_pell_special_signed_solutions',[],[{name:'prior_natural_solution_gateway',members:['pell_solution_complete'],formula:anchor}]),task=['pa',proof[1],'?']
const w=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const r=await w.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('actual checked',r.evidence.sha256)}}finally{await w.close()}
