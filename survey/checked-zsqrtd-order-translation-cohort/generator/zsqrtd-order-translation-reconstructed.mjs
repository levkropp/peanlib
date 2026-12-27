import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,left,right,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,congr,request,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,ne,posMul,convert,change} from '../tools/order.mjs'
import {pos,addRightCan,iff} from '../tools/divisibility.mjs'
import {either} from '../tools/sequence.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [d,ap,an,bp,bn,cp,cn,xp,xn,yp,yn,zp,zn,rp,rn,sp,sn,ip,in_,jp,jn,up,un,vp,vn,wp,wn,t]=vars('d ap an bp bn cp cn xp xn yp yn zp zn rp rn sp sn ip in jp jn up un vp vn wp wn t')
const X=[xp,xn],Y=[yp,yn],Z=[zp,zn],A=[ap,an],B=[bp,bn],C=[cp,cn],R=[rp,rn],T=[sp,sn],I=[ip,in_],J=[jp,jn],U=[up,un],V=[vp,vn],W=[wp,wn]
const rawAdd=([p,n],[q,m])=>[add(p,q),add(n,m)]
const rawNeg=([p,n])=>[n,p]
const diff=(u,v)=>rawAdd(u,rawNeg(v))
const normal=([p,n])=>eq(mul(p,n),0)
const bal=([p,n],[q,m])=>eq(add(p,m),add(n,q))
const square=(w,a)=>mul(mul(w,a),a)
const NG=(a,b,[p,n],[q,m])=>conj(either(eq(n,0),eq(m,0)),imp(neg(eq(n,0)),le(square(b,n),square(a,q))),imp(neg(eq(m,0)),le(square(a,m),square(b,p))))
lemma('quad_shift_balance_sym',[...X,...Y],[bal(X,Y)],bal(Y,X),via(add(xn,yp),'ring',add(xp,yn),sym(),'ring'))
const chain=via(add(add(xp,yn),zn),'ring',add(add(xn,yp),zn),congr(t,add(t,zn),add(xp,yn),add(xn,yp)),add(xn,add(yp,zn)),'ring',add(xn,add(yn,zp)),congr(t,add(xn,t),add(yp,zn),add(yn,zp)),'ring')
lemma('quad_shift_balance_trans',[...X,...Y,...Z],[bal(X,Y),bal(Y,Z)],bal(X,Z),addRightCan(add(xp,zn),add(xn,zp),yn,chain))
const zeroPos=(p,n)=>['dne',intro(mp(eq(0,mul(p,n)),ne(0,mul(p,n),posMul(p,n,pos(p),pos(n))),sym()))]
const bothPos=both(via(add(xp,yn),rw(yn,0,'hyp','ring'),add(xn,yp),'hyp',rw(xn,0,'hyp','ring')),via(0,'hyp',sym()))
const bothNeg=both(via(0,'hyp',sym()),via(add(xn,yp),rw(yp,0,'hyp','ring'),add(xp,yn),sym(),rw(xp,0,'hyp','ring')))
const zeroMixed1=via(add(xn,yp),'hyp',rw(xn,0,'hyp',rw(yp,0,'hyp','ring')))
const positiveMixed1=convert(1,add(xp,yn),add(0,1),add(xp,yn),plus(0,xp,1,yn,zero(xp),pos(yn)))
const mixed1=absurd(conflict(0,add(xp,yn),positiveMixed1,fromEq(add(xp,yn),0,zeroMixed1)))
const zeroMixed2=via(add(xp,yn),sym(),rw(xp,0,'hyp',rw(yn,0,'hyp','ring')))
const positiveMixed2=convert(1,add(xn,yp),add(1,0),add(xn,yp),plus(1,xn,0,yp,pos(xn),zero(yp)))
const mixed2=absurd(conflict(0,add(xn,yp),positiveMixed2,fromEq(add(xn,yp),0,zeroMixed2)))
const same=and(eq(xp,yp),eq(xn,yn))
lemma('quad_shift_normal_unique',[...X,...Y],[normal(X),normal(Y),bal(X,Y)],same,
 cases(same,eq(xn,0),cases(same,eq(yn,0),bothPos,have(eq(yp,0),zeroPos(yp,yn),mixed1)),
 have(eq(xp,0),zeroPos(xp,xn),cases(same,eq(yn,0),mixed2,have(eq(yp,0),zeroPos(yp,yn),bothNeg)))))
const old=diff(B,A),shifted=diff(rawAdd(B,C),rawAdd(A,C))
lemma('quad_shift_raw_balance',[...A,...B,...C],[],bal(old,shifted),'ring')
const RtoOld=apply('quad_shift_balance_sym',[...old,...R]),oldToShift=use('quad_shift_raw_balance',...A,...B,...C)
const RtoShift=apply('quad_shift_balance_trans',[...R,...old,...shifted],[RtoOld,oldToShift])
const RTbal=apply('quad_shift_balance_trans',[...R,...shifted,...T],[RtoShift,'hyp'])
const shiftHyp=(A,B,C,R,T)=>[normal(R),normal(T),bal(diff(B,A),R),bal(diff(rawAdd(B,C),rawAdd(A,C)),T)]
lemma('quad_shift_equal_normal',[...A,...B,...C,...R,...T],shiftHyp(A,B,C,R,T),and(eq(rp,sp),eq(rn,sn)),apply('quad_shift_normal_unique',[...R,...T],['hyp','hyp',RTbal]))
const Z0=[0,0]
lemma('quad_zero_diff_equal_normal',[...A,...R],[normal(A),normal(R),bal(diff(A,Z0),R)],and(eq(ap,rp),eq(an,rn)),apply('quad_shift_normal_unique',[...A,...R],['hyp','hyp',via(add(diff(A,Z0)[0],rn),'ring',add(diff(A,Z0)[1],rp),'hyp','ring')]))
const equiv=([p,n],[q,m],[u,v],[w,z])=>[eq(p,u),eq(n,v),eq(q,w),eq(m,z)]
const transport=(d,[p,n],[q,m],[u,v],[w,z],reverse=false)=>{
 const eqp=reverse?sym():'hyp',eqn=reverse?sym():'hyp',eqq=reverse?sym():'hyp',eqm=reverse?sym():'hyp'
 return change(t=>NG(d,1,[t,v],[w,z]),p,u,eqp,
  change(t=>NG(d,1,[p,t],[w,z]),n,v,eqn,
   change(t=>NG(d,1,[p,n],[t,z]),q,w,eqq,
    change(t=>NG(d,1,[p,n],[q,t]),m,z,eqm,'hyp'))))
}
const fullShift=(d,A,B,C,U,V,W,R,I,T,J)=>[...shiftHyp(A,B,C,R,T),...shiftHyp(U,V,W,I,J)]
const reEq=apply('quad_shift_equal_normal',[...A,...B,...C,...R,...T])
const imEq=apply('quad_shift_equal_normal',[...U,...V,...W,...I,...J])
lemma('quad_shift_order_iff',[d,...A,...B,...C,...U,...V,...W,...R,...I,...T,...J],fullShift(d,A,B,C,U,V,W,R,I,T,J),iff(NG(d,1,R,I),NG(d,1,T,J)),
 unpack(equiv(R,I,T,J).slice(0,2),reEq,unpack(equiv(R,I,T,J).slice(2),imEq,both(intro(transport(d,R,I,T,J)),intro(transport(d,T,J,R,I,true))))))
const reZero=apply('quad_zero_diff_equal_normal',[...A,...R])
const imZero=apply('quad_zero_diff_equal_normal',[...U,...I])
lemma('quad_zero_order_iff',[d,...A,...U,...R,...I],[normal(A),normal(U),normal(R),normal(I),bal(diff(A,Z0),R),bal(diff(U,Z0),I)],iff(NG(d,1,A,U),NG(d,1,R,I)),
 unpack(equiv(A,U,R,I).slice(0,2),reZero,unpack(equiv(A,U,R,I).slice(2),imZero,both(intro(transport(d,A,U,R,I)),intro(transport(d,R,I,A,U,true))))))
const ids=['quad_shift_order_iff','quad_zero_order_iff']
const full=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
lemma('scope_zsqrtd_order_translation_reconstructed',[],[],conj(...ids.map(full)),pack(...ids.map(k=>use(k))))
const proof=request('scope_zsqrtd_order_translation_reconstructed'),task=['pa',proof[1],'?']
const w=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const r=await w.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('actual checked',r.evidence.sha256)}}finally{await w.close()}
