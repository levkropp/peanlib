import '../../tools/proofs.mjs'
import {vars,add,mul,eq,impl,conj,every,gens,intros,pack,lemma,apply,request} from '../../tools/calculus.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {writeFileSync} from 'node:fs'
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
law('q_int_add_assoc',['a','b','c'],plus(plus(a,b),c),plus(a,plus(b,c)));
law('q_int_add_comm',['a','b'],plus(a,b),plus(b,a));
law('q_int_zero_add',['a'],plus(num(0),a),a);
law('q_int_add_neg',['a'],plus(neg(a),a),num(0));
law('q_int_sub_self',['a'],plus(a,neg(a)),num(0));
law('q_int_sub_zero',['a'],plus(a,neg(num(0))),a);
law('q_int_sub_add_sub',['a','b','c'],plus(plus(a,neg(b)),plus(b,neg(c))),plus(a,neg(c)));
law('q_int_neg_sub_swap',['a','b'],neg(plus(a,neg(b))),plus(b,neg(a)));
law('q_int_sub_add_cancel',['a','b'],plus(plus(a,neg(b)),b),a);
pair('q_mul_assoc',['d','a','b','c','e','f','g'],qMul(qMul(U,V),W),qMul(U,qMul(V,W)));
pair('q_mul_comm',['d','a','b','c','e'],qMul(U,V),qMul(V,U));
pair('q_mul_distrib',['d','a','b','c','e','f','g'],qMul(U,qAdd(V,W)),qAdd(qMul(U,V),qMul(U,W)));
pair('q_mul_sub',['d','a','b','c','e','f','g'],qMul(U,qAdd(V,qNeg(W))),qAdd(qMul(U,V),qNeg(qMul(U,W))));
pair('q_zero_mul',['d','a','b'],qMul(Z,U),Z);
pair('q_one_mul',['d','a','b'],qMul(O,U),U);
const addOnly=process.env.ADD_ONLY==='1'; if(addOnly)rows.splice(rows.findIndex(r=>r.id==='q_mul_assoc_0'));
for(const {id,xs,formula} of rows)lemma(id,xs,[],formula,'ring');
const goal=addOnly?'scope_quad_signed_add':'scope_quad_signed_ring';
lemma(goal,[],[],conj(...rows.map(({xs,formula})=>every(xs,formula))),pack(...rows.map(({id,xs})=>gens(xs,apply(id,xs)))));
const proof=request(goal),task=['pa',proof[1],'?'];
const code=x=>x.op==='v'?`(encode ${x.x})`:x.op==='num'?`(⟨${x.n}, 0⟩ : Code)`:x.op==='neg'?`(rawNeg ${code(x.x)})`:`(${x.op==='add'?'rawAdd':'rawMul'} ${code(x.x)} ${code(x.y)})`;
const val=x=>x.op==='v'?x.x:x.op==='num'?`(Int.ofNat ${x.n})`:x.op==='neg'?`(Int.neg ${val(x.x)})`:`(${x.op==='add'?'Int.add':'Int.mul'} ${val(x.x)} ${val(x.y)})`;
const decodeProof=x=>x.op==='v'?`(decode_encode ${x.x})`:x.op==='num'?`(show decode (${code(x)}) = Int.ofNat ${x.n} from rfl)`:x.op==='neg'?`((rawNeg_correct ${code(x.x)}).trans (congrArg Int.neg ${decodeProof(x.x)}))`:`((${x.op==='add'?'rawAdd_correct':'rawMul_correct'} ${code(x.x)} ${code(x.y)}).trans (congrArg₂ ${x.op==='add'?'Int.add':'Int.mul'} ${decodeProof(x.x)} ${decodeProof(x.y)}))`;
const host=`import Arithmetic\nimport SignedEncoding\nimport Mathlib.NumberTheory.Zsqrtd.Basic\nnamespace Peanlib.QuadClassRing\nopen Peanlib.SignedEncoding\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384\n`+rows.map(({id,vs,l,r},i)=>`theorem ${id} (${vs.join(' ')} : Int) : ${val(l)} = ${val(r)} := by\n  exact ${decodeProof(l)}.symm.trans (((eqv_iff ${code(l)} ${code(r)}).mp (Replay.arithmetic${'.2'.repeat(i)}${i===rows.length-1?'':'.1'} ${vs.flatMap(x=>[`(encode ${x}).pos`,`(encode ${x}).neg`]).join(' ')})).trans ${decodeProof(r)})\n#print axioms ${id}`).join('\n')+'\nend Peanlib.QuadClassRing\n';
if(process.env.DRAFT){writeFileSync('.work/quad-classes/'+(addOnly?'QuadAddPA.lean':'QuadRingPA.lean'),host);writeFileSync('.work/quad-classes/task-candidate.json',JSON.stringify(task)+'\n');writeFileSync('.work/quad-classes/proof-draft.json',JSON.stringify(proof)+'\n');console.log('noncredit draft',rows.length,JSON.stringify(proof).length)}
else if(process.env.VERIFY){const worker=prover([]);try {const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,10));process.exitCode=1}else{const out='.work/quad-classes/'+(addOnly?'add-receipt':'receipt');saveResult(r,out);installReplayArtifacts(r,out);writeFileSync('.work/quad-classes/'+(addOnly?'QuadAddPA.lean':'QuadRingPA.lean'),host);console.log('stock',r.evidence.sha256)}}finally{await worker.close()}}
else throw Error('set DRAFT or VERIFY');
