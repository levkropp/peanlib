// Pure native proof-source generator. Compose only the checked signed-coordinate PA
// law theorems via Eq.trans/congrArg/congrArg₂; no simp/rw/ring/axiomatic algebra.
import {writeFileSync} from 'node:fs';
const V=x=>({k:'v',x}), N=x=>({k:'n',x}), A=(x,y)=>({k:'a',x,y}), M=(x,y)=>({k:'m',x,y}), G=x=>({k:'g',x});
const zero=N(0),one=N(1), [d,a,b,c,e,f,g]='d a b c e f g'.split(' ').map(V);
const Q=x=>x.k==='v'?x.x:x.k==='n'?`(Int.ofNat ${x.x})`:x.k==='g'?`(Int.neg ${Q(x.x)})`:`(Int.${x.k==='a'?'add':'mul'} ${Q(x.x)} ${Q(x.y)})`;
const same=(x,y)=>Q(x)===Q(y),rf=x=>`(rfl : ${Q(x)} = ${Q(x)})`,law=(s,...xs)=>`(q_int_${s} ${xs.map(Q).join(' ')})`;
const trans=(p,q)=>`(${p}).trans (${q})`,sym=p=>`(${p}).symm`,cong1=(op,p)=>`congrArg Int.${op} (${p})`,cong2=(op,p,q)=>`congrArg₂ Int.${op} (${p}) (${q})`;
const eq=(x,y,p)=>({x,y,p}),ref=x=>eq(x,x,rf(x));
function then(p,q){if(!same(p.y,q.x))throw Error('composition mismatch '+Q(p.y)+' vs '+Q(q.x));if(same(p.x,p.y))return q;if(same(q.x,q.y))return p;return eq(p.x,q.y,trans(p.p,q.p))}
function symE(p){return eq(p.y,p.x,sym(p.p))}
function bin(k,p,q){const F=k==='a'?A:M,op=k==='a'?'add':'mul';const l=F(p.x,q.x),r=F(p.y,q.y);return same(l,r)?ref(l):eq(l,r,cong2(op,p.p,q.p))}
function negE(p){return same(p.x,p.y)?ref(G(p.x)):eq(G(p.x),G(p.y),cong1('neg',p.p))}
const opdef=k=>k==='a'?{f:A,e:zero,s:'add'}:{f:M,e:one,s:'mul'};
const fold=(k,xs)=>xs.length?xs.reduceRight((y,x)=>opdef(k).f(x,y)):opdef(k).e;
const cmp=(x,y)=>Q(x)<Q(y)?-1:Q(x)>Q(y)?1:0;
function merge(k,X,Y){const {f,s}=opdef(k),x=fold(k,X),y=fold(k,Y),l=f(x,y);
 if(!X.length)return {ts:Y,pr:eq(l,y,law(k==='a'?'zero_add':'one_mul',y))};
 if(!Y.length)return {ts:X,pr:eq(l,x,law(k==='a'?'add_zero':'mul_one',x))};
 if(cmp(X[0],Y[0])<=0){
  if(X.length===1)return {ts:[...X,...Y],pr:ref(l)};
  const h=X[0],tail=fold(k,X.slice(1)),m=merge(k,X.slice(1),Y),p=eq(l,f(h,f(tail,y)),law(s+'_assoc',h,tail,y));
  return {ts:[h,...m.ts],pr:then(p,bin(k,ref(h),m.pr))};
 }
 const m=merge(k,Y,X);return {ts:m.ts,pr:then(eq(l,f(y,x),law(s+'_comm',x,y)),m.pr)};
}
function factors(t){if(t.k==='m')return [...factors(t.x),...factors(t.y)];if(t.k==='n'&&t.x===1)return [];if(t.k==='n'&&t.x===0)throw Error('unexpected zero monomial');return [t]}
function mono(x,y){const l=M(x,y);
 if(x.k==='g'){
  const n=mono(x.x,y),p=eq(l,G(M(x.x,y)),law('neg_mul',x.x,y));return then(p,negE(n));
 }
 if(y.k==='g'){
  const n=mono(x,y.x),p=eq(l,G(M(x,y.x)),law('mul_neg',x,y.x));return then(p,negE(n));
 }
 const X=factors(x),Y=factors(y),m=merge('m',X,Y);if(!same(m.pr.x,l))throw Error('noncanonical monomial');return m.pr;
}
function mult(X,Y){const x=fold('a',X),y=fold('a',Y),l=M(x,y);
 if(!X.length)return {ts:[],pr:eq(l,zero,law('zero_mul',y))};
 if(!Y.length)return {ts:[],pr:eq(l,zero,law('mul_zero',x))};
 if(X.length>1){const h=X[0],t=fold('a',X.slice(1)),m=mult(X.slice(0,1),Y),n=mult(X.slice(1),Y),z=merge('a',m.ts,n.ts);return {ts:z.ts,pr:then(then(eq(l,A(M(h,y),M(t,y)),law('add_mul',h,t,y)),bin('a',m.pr,n.pr)),z.pr)};}
 if(Y.length>1){const h=Y[0],t=fold('a',Y.slice(1)),m=mult(X,Y.slice(0,1)),n=mult(X,Y.slice(1)),z=merge('a',m.ts,n.ts);return {ts:z.ts,pr:then(then(eq(l,A(M(x,h),M(x,t)),law('mul_add',x,h,t)),bin('a',m.pr,n.pr)),z.pr)};}
 const m=mono(x,y);return {ts:[m.y],pr:m};
}
function negate(X){const x=fold('a',X),l=G(x);
 if(!X.length)return {ts:[],pr:eq(l,zero,`(rfl : ${Q(l)} = ${Q(zero)})`)};
 if(X.length===1)return {ts:[G(x)],pr:ref(l)};
 const h=X[0],t=fold('a',X.slice(1)),n=negate(X.slice(1)),m=merge('a',[G(h)],n.ts);
 return {ts:m.ts,pr:then(then(eq(l,A(G(h),G(t)),law('neg_add',h,t)),bin('a',ref(G(h)),n.pr)),m.pr)};
}
function norm(x){if(x.k==='v'||x.k==='n')return {ts:x.k==='n'&&x.x===0?[]:[x],pr:ref(x)};
 if(x.k==='g'){const p=norm(x.x),n=negate(p.ts);return {ts:n.ts,pr:then(negE(p.pr),n.pr)};}
 const p=norm(x.x),q=norm(x.y),n=x.k==='a'?merge('a',p.ts,q.ts):mult(p.ts,q.ts);return {ts:n.ts,pr:then(bin(x.k,p.pr,q.pr),n.pr)};
}
const qAdd=(u,v)=>[A(u[0],v[0]),A(u[1],v[1])],qNeg=u=>u.map(G),qMul=(u,v)=>[A(M(u[0],v[0]),M(M(d,u[1]),v[1])),A(M(u[0],v[1]),M(u[1],v[0]))],U=[a,b],W=[f,g],T=[c,e],O=[one,zero],Z=[zero,zero];
const rows=[];function family(id,vs,X,Y){for(let i=0;i<2;i++){const l=norm(X[i]),r=norm(Y[i]);if(!same(l.pr.y,r.pr.y))throw Error('normal form mismatch '+id+': '+Q(l.pr.y)+' != '+Q(r.pr.y));rows.push({id:id+'_'+i,vs,x:X[i],y:Y[i],pr:then(l.pr,symE(r.pr))});}}
family('q_mul_assoc','d a b c e f g',qMul(qMul(U,T),W),qMul(U,qMul(T,W)));
family('q_mul_comm','d a b c e',qMul(U,T),qMul(T,U));
family('q_mul_distrib','d a b c e f g',qMul(U,qAdd(T,W)),qAdd(qMul(U,T),qMul(U,W)));
family('q_mul_sub','d a b c e f g',qMul(U,qAdd(T,qNeg(W))),qAdd(qMul(U,T),qNeg(qMul(U,W))));
family('q_zero_mul','d a b',qMul(Z,U),Z);
family('q_one_mul','d a b',qMul(O,U),U);
const out=`import QuadCharZeroBase\nimport QuadIntMulPA\nnamespace Peanlib.QuadClassRing\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384\nset_option linter.unusedVariables false\ntheorem q_int_add_zero (a:Int):Int.add a 0=a := (q_int_add_comm a 0).trans (q_int_zero_add a)\n`+rows.map(r=>`theorem ${r.id} (${r.vs} : Int) : ${Q(r.x)} = ${Q(r.y)} :=\n  ${r.pr.p}\n#print axioms ${r.id}`).join('\n')+'\nend Peanlib.QuadClassRing\n';writeFileSync('QuadRingFromCore.lean',out);console.log(rows.length,'explicit native quadratic equations',Buffer.byteLength(out),'bytes');
