// Untrusted proof search over natural linear constraints. The only output
// with mathematical force is an ordinary PA proof, after pinning and replay.
import {add,mul,s,intro,intros,sym,lower,witness,use,apply,via} from './calculus.mjs'
import {refl,fromEq,conflict,plus,times,notLt,notLe,eqLE} from './order.mjs'
import './linear-laws.mjs'

class Miss extends Error {
  constructor(status,reason){super(reason);this.status=status}
}
function allowed(ok,reason){if(!ok)throw new Miss('unsupported',reason)}
function budget(ok,reason){if(!ok)throw new Miss('limit',reason)}
const abs=x=>x<0n?-x:x
function gcd(a,b){
  a=abs(a);b=abs(b)
  while(b)[a,b]=[b,a%b]
  return a
}
const combine=(p,k,q,l)=>p.map((v,i)=>k*v+l*q[i])
const unit=(n,i=-1)=>Array.from({length:n},(_,j)=>j===i?1n:0n)
const scalar=p=>p.slice(1).every(x=>x===0n)
function parse(goal){
  let arity=0,nodes=0
  while(Array.isArray(goal)&&goal[0]==='all'&&goal.length===2){
    budget(++arity<=16,'At most 16 outer number binders')
    goal=goal[1]
  }
  const zero=unit(arity+1)
  function term(t,depth=0){
    budget(++nodes<=512&&depth<=32,'Linear expression exceeds the search budget')
    if(Number.isSafeInteger(t)&&t>=0&&t<=255)return [BigInt(t),...zero.slice(1)]
    allowed(Array.isArray(t),'Expected a number term')
    if(t[0]==='v'&&t.length===2){
      allowed(Number.isSafeInteger(t[1])&&t[1]>=0&&t[1]<arity,'Unbound number variable')
      return unit(arity+1,t[1]+1)
    }
    if(t[0]==='s'&&t.length===2){
      const p=term(t[1],depth+1)
      p[0]++
      return p
    }
    allowed((t[0]==='+'||t[0]==='*')&&t.length===3,'Expected a linear term using s, + or *')
    let x=term(t[1],depth+1),y=term(t[2],depth+1)
    if(t[0]==='+')return combine(x,1n,y,1n)
    if(!scalar(x))[x,y]=[y,x]
    allowed(scalar(x),'Products of two variable expressions are outside linear search')
    const p=y.map(v=>v*x[0])
    budget(p.every(v=>v<=65535n),'Coefficient exceeds the search budget')
    return p
  }
  function relation(r){
    allowed(Array.isArray(r)&&r.length===3&&['=','le','lt'].includes(r[0]),'Expected =, le or lt')
    const [op,a,b]=r
    return {op,a,b,x:term(a),y:term(b)}
  }
  const premises=[]
  while(Array.isArray(goal)&&goal[0]==='imp'&&goal.length===3){
    budget(premises.length<24,'At most 24 premises')
    premises.push(relation(goal[1]))
    goal=goal[2]
  }
  return {arity,premises,goal:goal==='bot'?null:relation(goal)}
}

// Each row states p[0] + sum p[i+1]*xᵢ ≤ 0. Record exactly how elimination
// obtained it. Nonnegativity of variables contributes no hypothesis weight.
// A positive constant and nonnegative slopes suffice for contradiction.
function find(rows,n){
  let current=new Map(),left=Array.from({length:n},(_,i)=>i+1),attempts=0
  const m=rows.length
  function keep(map,p,w){
    budget(++attempts<=12000&&map.size<=2048,'Fourier–Motzkin elimination budget reached')
    if(p.every(v=>v===0n))return
    const g=p.reduce(gcd,0n)
    const common=w.reduce(gcd,g)
    const id=p.map(a=>a/g).join(',')
    if(common>1n){p=p.map(a=>a/common);w=w.map(a=>a/common)}
    budget([...p,...w].every(a=>abs(a)<(1n<<96n)),'Coefficient growth exceeded the elimination budget')
    const cost=w.reduce((a,b)=>a+b,0n)
    if(map.has(id)&&map.get(id).cost<=cost)return
    map.set(id,{p,w,cost})
  }
  rows.forEach(({p},i)=>keep(current,p,unit(m,i)))
  for(const i of left)keep(current,unit(n+1,i).map(x=>-x),unit(m))
  for(;;){
    const all=[...current.values()]
    const done=all.filter(r=>r.p[0]>0n&&r.p.every(x=>x>=0n))
    if(done.length)return done.reduce((r,t)=>t.cost<r.cost?t:r).w
    if(!left.length||!all.length)throw new Miss('not_found','No contradiction found by linear elimination')
    const splits=left.map(i=>{
      const pos=[],neg=[],off=[]
      for(const r of all)(r.p[i]>0n?pos:r.p[i]<0n?neg:off).push(r)
      return {i,pos,neg,off,score:pos.length*neg.length}
    })
    const {i,pos,neg,off}=splits.reduce((a,b)=>b.score<a.score?b:a)
    left=left.filter(j=>j!==i)
    current=new Map(off.map(r=>{const g=r.p.reduce(gcd,0n);return [r.p.map(v=>v/g).join(','),r]}))
    for(const r of pos)for(const t of neg){
      const g=gcd(r.p[i],t.p[i]),a=-t.p[i]/g,b=r.p[i]/g
      keep(current,combine(r.p,a,t.p,b),combine(r.w,a,t.w,b))
    }
  }
}

function row({op,a,b,x,y},proof='hyp'){
  const p=combine(x,1n,y,-1n)
  if(op==='lt'){p[0]++;a=s(a)}
  return {a,b,p,d:op==='='?fromEq(a,b,proof):proof}
}
const flip=({op,a,b,x,y})=>({op,a:b,b:a,x:y,y:x})
function number(z){
  budget(z>=0n&&z<=4095n,'Coefficient exceeds the proof budget')
  return z<=255n?Number(z):add(mul(16,Number(z/16n)),Number(z%16n))
}
function excess(p){
  const parts=[]
  if(p[0]>1n)parts.push(number(p[0]-1n))
  for(let i=1;i<p.length;i++){
    const v=['v',i-1]
    if(p[i]>0n)parts.push(p[i]===1n?v:mul(number(p[i]),v))
  }
  return parts.length?parts.reduce(add):0
}
// Avoid expanding coefficients into hundreds of monomials in the ring
// tactic. Normalize into a*x₀ + (b*x₁ + ... + constant) by proved column
// identities. Each numeric equality has a derivation by PA recursion.
const variable=i=>['v',i]
function numeralSum(a,b){
  if(!b)return use('add_zero',a)
  if(!a)return use('zero_add',b)
  if(a<b)return via(add(b,a),use('add_comm',a,b),numeralSum(b,a))
  return via(s(add(a,b-1)),['addS',a,b-1],['congrS',numeralSum(a,b-1)])
}
function numeralProduct(a,b){
  if(!b)return use('mul_zero',a)
  if(!a)return use('zero_mul',b)
  if(b===1)return use('mul_one',a)
  if(a===1)return use('one_mul',b)
  if(a<b)return via(mul(b,a),use('mul_comm',a,b),numeralProduct(b,a))
  const q=a*(b-1),p=mul(a,b-1)
  return via(add(p,a),['mulS',a,b-1],add(q,a),
    apply('linear_add_congr',[p,a,q,a],[numeralProduct(a,b-1),'rfl']),numeralSum(q,a))
}
function normal(p,i=0){
  return i===p.length-1?p[0]:add(mul(p[i+1],variable(i)),normal(p,i+1))
}
function columnSum(p,q,r,i=0){
  if(i===p.length-1)return numeralSum(p[0],q[0])
  return apply('linear_add_column',[p[i+1],q[i+1],normal(p,i+1),normal(q,i+1),r[i+1],normal(r,i+1),variable(i)],
    [numeralSum(p[i+1],q[i+1]),columnSum(p,q,r,i+1)])
}
function columnScale(k,q,r,i=0){
  if(i===q.length-1)return numeralProduct(k,q[0])
  return apply('linear_scale_column',[k,q[i+1],normal(q,i+1),r[i+1],normal(r,i+1),variable(i)],
    [numeralProduct(k,q[i+1]),columnScale(k,q,r,i+1)])
}
function normalize(t,n){
  const unit=Array(n+1).fill(0)
  if(typeof t==='number'){
    unit[0]=t
    let d='rfl'
    for(let i=n-1;i>=0;i--)d=apply('linear_zero_column',[variable(i),t,normal(unit,i+1)],[d])
    return {p:unit,d}
  }
  const [op,a,b]=t
  if(op==='v'){unit[a+1]=1;return {p:unit,d:'ring'}}
  if(op==='s'){
    const {p,d}=normalize(add(1,a),n)
    return {p,d:via(add(1,a),use('succ_eq_one_add',a),d)}
  }
  const x=normalize(a,n),y=normalize(b,n),u=normal(x.p),v=normal(y.p)
  const valid=p=>budget(p.every(z=>z<=255),'A normalized coefficient exceeds 255')
  if(op==='+'){
    const p=x.p.map((z,i)=>z+y.p[i])
    valid(p)
    return {p,d:via(add(u,v),apply('linear_add_congr',[a,b,u,v],[x.d,y.d]),columnSum(x.p,y.p,p))}
  }
  if(x.p.slice(1).some(z=>z!==0)){
    if(y.p.slice(1).some(z=>z!==0))throw Error('Nonlinear term reached certificate generation')
    return scaled(b,a,y,x,n,true)
  }
  return scaled(a,b,x,y,n,false)
}
function scaled(a,b,x,y,n,flipped){
  const k=x.p[0],p=y.p.map(z=>k*z)
  budget(p.every(z=>z<=255),'A normalized coefficient exceeds 255')
  const u=normal(x.p),v=normal(y.p)
  const e=typeof a==='number'?'rfl':via(u,x.d,sym(normalize(k,n).d))
  const d=via(mul(k,v),apply('linear_mul_congr',[a,b,k,v],[e,y.d]),columnScale(k,y.p,p))
  return {p,d:flipped?via(mul(a,b),use('mul_comm',b,a),d):d}
}
function linearEquality(a,b,n){
  const x=normalize(a,n),y=normalize(b,n)
  if(x.p.some((z,i)=>z!==y.p[i]))throw Error('Unequal linear forms')
  return via(normal(x.p),x.d,sym(y.d))
}

function refute(rows,n){
  const weights=find(rows,n)
  let p=unit(n+1)
  const pieces=[]
  for(const [i,w] of weights.entries()){
    if(!w)continue
    const r=rows[i],{a,b,d}=r,k=number(w)
    p=combine(p,1n,r.p,w)
    pieces.push(w===1n?r:{a:mul(a,k),b:mul(b,k),d:times(a,b,k,k,d,refl(k))})
  }
  if(!pieces.length||p[0]<1n||p.some(x=>x<0n))throw Error('Invalid elimination witness')
  const {a,b,d}=pieces.reduce((u,v)=>({a:add(u.a,v.a),b:add(u.b,v.b),d:plus(u.a,u.b,v.a,v.b,u.d,v.d)}))
  const t=excess(p)
  return conflict(b,a,witness(t,linearEquality(add(s(b),t),a,n)),d)
}

export function linearScript(formula){
  try{
    const {arity,premises,goal}=parse(formula)
    const rows=premises.flatMap(h=>h.op==='='?[row(h),row(flip(h),sym())]:[row(h)])
    function prove(g){
      const reversed=flip(g)
      reversed.op=g.op==='lt'?'le':'lt'
      const d=refute([...rows,row(reversed)],arity)
      return (g.op==='lt'?notLe:notLt)(g.b,g.a,intro(d))
    }
    let d=!goal?refute(rows,arity):goal.op==='='?
      eqLE(goal.a,goal.b,prove(goal),prove(flip(goal))):prove(goal)
    d=intros(premises.length,d)
    for(let i=0;i<arity;i++)d=['gen',d]
    return {status:'candidate',proof:lower(d)}
  }catch(e){
    if(e instanceof Miss)return {status:e.status,reason:e.message}
    throw e
  }
}
