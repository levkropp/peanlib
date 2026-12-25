import '../tools/proofs.mjs'
import {entries,vars,add,mul,eq,imp,conj,every,lemma,pack,use,request,via,sym} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [dp,dn,xp,xn,yp,yn,m]=vars('dp dn xp xn yp yn m');const d=[dp,dn],x=[xp,xn],y=[yp,yn],zero=[0,0],one=[1,0],neg=([a,b])=>[b,a],plus=([a,b],[c,d])=>[add(a,c),add(b,d)],times=([a,b],[c,d])=>[add(mul(a,c),mul(b,d)),add(mul(b,c),mul(a,d))];const product=(a,b,c,d)=>[plus(times(a,c),times(times([dp,dn],b),d)),plus(times(a,d),times(b,c))];const [p,q]=product( x,y,x,neg(y)),[r,s]=product(x,neg(y),x,y);const X=times(x,x),Y=times(times(d,y),y),Y2=times(d,times(y,y)),N=plus(X,neg(Y2));const eqv=(a,b)=>eq(add(a[0],b[1]),add(a[1],b[0]));const vs=[dp,dn,xp,xn,yp,yn], names=[];
for(const [i,a,b] of [[0,p,N],[1,q,zero],[2,r,N],[3,s,zero]]){const name='quad_pell_prop_'+i;lemma(name,i%2===1?[xp,xn,yp,yn]:vs,[],eqv(a,b),'ring');names.push(name)}
const H=eqv(N,one),left=eqv(X,plus(one,Y2)),right=eqv(Y2,plus(X,neg(one)));
lemma('quad_pell_prop_x',vs,[H],left,via(H[1],'ring',H[2],'hyp','ring'));names.push('quad_pell_prop_x');
lemma('quad_pell_prop_y',vs,[H],right,via(H[2],'ring',H[1],sym(),'ring'));names.push('quad_pell_prop_y');
lemma('quad_pell_pow2',[m],[],eq(mul(mul(1,m),m),mul(m,m)),'ring');names.push('quad_pell_pow2');
lemma('scope_quad_pell_property_bundle',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))));const proof=request('scope_quad_pell_property_bundle'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t)}}finally{await worker.close()}
