import '../../tools/proofs.mjs'
import {vars,add,mul,eq,impl,conj,every,gens,intros,pack,lemma,apply,request} from '../../tools/calculus.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {writeFileSync,readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
// Signed coordinates are p−n. Polynomial equalities are cross-coordinate PA equalities, never Lean ring tactics.
const X=Object.fromEntries('d a b c e f g'.split(' ').map(x=>[x,vars(x+'p '+x+'n')]))
const leaf=x=>({op:'v',x,coords:X[x]}),num=n=>({op:'num',n,coords:[n,0]})
const plus=(x,y)=>({op:'add',x,y,coords:[add(x.coords[0],y.coords[0]),add(x.coords[1],y.coords[1])]})
const times=(x,y)=>({op:'mul',x,y,coords:[add(mul(x.coords[0],y.coords[0]),mul(x.coords[1],y.coords[1])),add(mul(x.coords[1],y.coords[0]),mul(x.coords[0],y.coords[1]))]})
const neg=x=>({op:'neg',x,coords:[x.coords[1],x.coords[0]]})
const [d,a,b,c,e,f,g]='d a b c e f g'.split(' ').map(leaf), U=[a,b], V=[c,e], W=[f,g];
const qAdd=(u,v)=>u.map((x,i)=>plus(x,v[i])), qMul=(u,v)=>[plus(times(u[0],v[0]),times(times(d,u[1]),v[1])),plus(times(u[0],v[1]),times(u[1],v[0]))];
const qNeg=u=>u.map(neg),Z=[num(0),num(0)],O=[num(1),num(0)];
const rows=[];
const law=(id,vs,l,r)=>rows.push({id,vs,l,r,xs:vs.flatMap(x=>X[x]),formula:eq(add(l.coords[0],r.coords[1]),add(l.coords[1],r.coords[0]))});
const pair=(id,vs,l,r)=>l.forEach((x,i)=>law(id+'_'+i,vs,x,r[i]));
law('q_int_mul_assoc',['a','b','c'],times(times(a,b),c),times(a,times(b,c)));
law('q_int_mul_comm',['a','b'],times(a,b),times(b,a));
law('q_int_mul_add',['a','b','c'],times(a,plus(b,c)),plus(times(a,b),times(a,c)));
law('q_int_add_mul',['a','b','c'],times(plus(a,b),c),plus(times(a,c),times(b,c)));
law('q_int_zero_mul',['a'],times(num(0),a),num(0));
law('q_int_mul_zero',['a'],times(a,num(0)),num(0));
law('q_int_one_mul',['a'],times(num(1),a),a);
law('q_int_mul_one',['a'],times(a,num(1)),a);
law('q_int_mul_neg',['a','b'],times(a,neg(b)),neg(times(a,b)));
law('q_int_neg_mul',['a','b'],times(neg(a),b),neg(times(a,b)));
law('q_int_neg_add',['a','b'],neg(plus(a,b)),plus(neg(a),neg(b)));
for(const {id,xs,formula} of rows)lemma(id,xs,[],formula,'ring');
const goal='scope_quad_signed_mul_core';
lemma(goal,[],[],conj(...rows.map(({xs,formula})=>every(xs,formula))),pack(...rows.map(({id,xs})=>gens(xs,apply(id,xs)))));
const proof=request(goal),task=['pa',proof[1],'?'];
const code=x=>x.op==='v'?`(encode ${x.x})`:x.op==='num'?`(⟨${x.n}, 0⟩ : Code)`:x.op==='neg'?`(rawNeg ${code(x.x)})`:`(${x.op==='add'?'rawAdd':'rawMul'} ${code(x.x)} ${code(x.y)})`;
const val=x=>x.op==='v'?x.x:x.op==='num'?`(Int.ofNat ${x.n})`:x.op==='neg'?`(Int.neg ${val(x.x)})`:`(${x.op==='add'?'Int.add':'Int.mul'} ${val(x.x)} ${val(x.y)})`;
const decodeProof=x=>x.op==='v'?`(decode_encode ${x.x})`:x.op==='num'?`(show decode (${code(x)}) = Int.ofNat ${x.n} from rfl)`:x.op==='neg'?`((rawNeg_correct ${code(x.x)}).trans (congrArg Int.neg ${decodeProof(x.x)}))`:`((${x.op==='add'?'rawAdd_correct':'rawMul_correct'} ${code(x.x)} ${code(x.y)}).trans (congrArg₂ ${x.op==='add'?'Int.add':'Int.mul'} ${decodeProof(x.x)} ${decodeProof(x.y)}))`;
const host=`import MulArithmetic\nimport SignedEncoding\nimport Mathlib.NumberTheory.Zsqrtd.Basic\nnamespace Peanlib.QuadClassRing\nopen Peanlib.SignedEncoding\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384\n`+rows.map(({id,vs,l,r},i)=>`theorem ${id} (${vs.join(' ')} : Int) : ${val(l)} = ${val(r)} := by\n  exact ${decodeProof(l)}.symm.trans (((eqv_iff ${code(l)} ${code(r)}).mp (MulReplay.arithmetic${'.2'.repeat(i)}${i===rows.length-1?'':'.1'} ${vs.flatMap(x=>[`(encode ${x}).pos`,`(encode ${x}).neg`]).join(' ')})).trans ${decodeProof(r)})\n#print axioms ${id}`).join('\n')+'\nend Peanlib.QuadClassRing\n';
if(process.env.DRAFT){writeFileSync('.work/quad-classes/'+'QuadIntMulPA.lean',host);writeFileSync('.work/quad-classes/mul-task-candidate.json',JSON.stringify(task)+'\n');writeFileSync('.work/quad-classes/mul-proof-draft.json',JSON.stringify(proof)+'\n');console.log('noncredit draft',rows.length,JSON.stringify(proof).length)}
else if(process.env.VERIFY||process.env.CHECK_ONLY){assert.equal(JSON.stringify(task)+'\n',readFileSync('.work/quad-classes/mul-task-candidate.json','utf8'),'Frozen PA request changed');assert.equal(JSON.stringify(proof)+'\n',readFileSync('.work/quad-classes/mul-proof-draft.json','utf8'),'Frozen PA draft changed');if(process.env.CHECK_ONLY){console.log('frozen task/proof exact bytes match');process.exit(0)};const worker=prover([]);try {const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,10));process.exitCode=1}else{const out='.work/quad-classes/'+'mul-core-receipt';saveResult(r,out);installReplayArtifacts(r,out);writeFileSync('.work/quad-classes/'+'QuadIntMulPA.lean',host);console.log('stock',r.evidence.sha256)}}finally{await worker.close()}}
else throw Error('set DRAFT or VERIFY');
