// Notation only. All output passes through the released Peanis checker.
// Variable identity survives reuse of a display name in independent formulas.
export const v = name => Object.freeze({name})
export const vars = names => names.split(/\s+/).map(v)
export const s = t => ['s',t], add = (a,b) => ['+',a,b], mul = (a,b) => ['*',a,b]
export const eq = (a,b) => ['=',a,b], le = (a,b) => ['le',a,b], lt = (a,b) => ['lt',a,b]
export const neg = a => ['not',a], imp = (a,b) => ['imp',a,b], and = (a,b) => ['and',a,b]
export const conj = (...xs) => xs.reduceRight((b,a)=>and(a,b))
export const impl = (...xs) => xs.reduceRight((b,a)=>imp(a,b))
const binder = (op,x,positions,...args) => ({op,x,positions,args})
export const all = (x,f) => binder('all',x,[0],f)
export const ex = (x,f) => binder('ex',x,[0],f)
export const every = (xs,p) => xs.reduceRight((f,x)=>all(x,f),p)
export const exists = (xs,p) => xs.reduceRight((f,x)=>ex(x,f),p)
export const intro = d => ['intro',d]
export const intros = (n,d) => n ? intro(intros(n-1,d)) : d
export const gen = (x,d) => binder('gen',x,[0],d)
export const gens = (xs,d) => xs.reduceRight((e,x)=>gen(x,e),d)
export const induct = (x,base,step) => binder('induct',x,[1],base,step)
export const obtain = (x,p,d,f) => binder('obtain',x,[0,2],p,d,f)
export const gap = (x,a,b,f,d='hyp') => obtain(x,eq(add(a,x),b),d,f)
export const spec = (x,p,t,d='hyp') => binder('spec',x,[0],p,t,d)
export const subst = (x,p,a,b,e,d) => binder('subst',x,[0],p,a,b,e,d)
export const congr = (x,t,a,b,d='hyp') => binder('congr',x,[0],t,a,b,d)
export const witness = (t,d='ring') => ['witness',t,d]
export const witnesses = (ts,d) => ts.reduceRight((e,t)=>witness(t,e),d)
export const both = (a,b) => ['both',a,b], pack = (...xs) => xs.reduceRight((b,a)=>both(a,b))
export const left = (b,d='hyp') => ['left',b,d], right = (a,d='hyp') => ['right',a,d]
export const have = (p,d,f) => ['have',p,d,f]
export const use = (k,...ts) => ['use',k,...ts]
export const mp = (p,f,d='hyp') => ['mp',p,f,d]
export const ap = (f,...pairs) => pairs.reduce((e,[p,d])=>mp(p,e,d),f)
export const sym = (d='hyp') => ['symm',d], rw = (a,b,d,f='ring') => ['rw',a,b,d,f]
export const via = (t,d,...rest) => ['trans',t,d,rest.length===1?rest[0]:via(...rest)]
export const absurd = d => ['absurd',d]
export const cases = (goal,p,yes,no) => ['dne',intro(mp(neg(p),intro(mp(goal,'hyp',no)),intro(mp(goal,'hyp',yes))))]

// Project one member of a right-associated conjunction, or make each
// member available in the local context without repeating whole subtrees.
export function unpack(fs,d,body){
  if(fs.length===1)return have(fs[0],d,body)
  const [head,...tail]=fs
  return have(conj(...fs),d,have(head,left(conj(...tail)),unpack(tail,right(head),body)))
}
export function obtainAll(xs,p,d,body){
  const [x,...tail]=xs
  return obtain(x,exists(tail,p),d,tail.length?obtainAll(tail,p,'hyp',body):body)
}
export function instantiate(xs,p,ts,d='hyp'){
  if(xs.length!==ts.length)throw Error('specialization arity')
  for(let i=0;i<xs.length;i++){
    d=spec(xs[i],every(xs.slice(i+1),p),ts[i],d)
    p=replace(p,new Map([[xs[i],ts[i]]]))
  }
  return d
}
export function replace(t,env){
  if(env.has(t))return env.get(t)
  if(Array.isArray(t))return t.map(a=>replace(a,env))
  if(t?.op) return {...t,args:t.args.map((a,i)=>{
    if(!t.positions.includes(i)||!env.has(t.x))return replace(a,env)
    const e=new Map(env); e.delete(t.x);return replace(a,e)
  })}
  return t
}
export function lower(t,ctx=[]){
  if(Array.isArray(t))return t.map(a=>lower(a,ctx))
  if(t?.op){
    if(ctx.includes(t.x))throw Error('reused binder '+t.x.name)
    return [t.op,...t.args.map((a,i)=>lower(a,t.positions.includes(i)?[t.x,...ctx]:ctx))]
  }
  if(t?.name){
    const i=ctx.indexOf(t)
    if(i<0)throw Error('free variable '+t.name)
    return ['v',i]
  }
  if(typeof t==='string'||Number.isSafeInteger(t)&&t>=0)return t
  throw Error('missing proof or malformed term '+String(t))
}

export const entries = new Map()
export function lemma(name,xs,hs,goal,proof){
  if(entries.has(name)||!/^[a-z0-9_]+$/.test(name))throw Error('duplicate or invalid name '+name)
  const formula=lower(every(xs,impl(...hs,goal)))
  const script=lower(gens(xs,intros(hs.length,proof)))
  entries.set(name,{xs,hs,goal,formula,script})
  return name
}
export function apply(name,ts,ds=[]){
  const row=entries.get(name)
  if(!row||ts.length!==row.xs.length||ds.length>row.hs.length)throw Error('bad application '+name)
  const map=new Map(row.xs.map((x,i)=>[x,ts[i]]))
  return ap(use(name,...ts),...row.hs.map((h,i)=>[replace(h,map),ds[i]]))
}
export function refs(d,out=new Set()){
  if(!Array.isArray(d))return out
  if(d[0]==='use')out.add(d[1])
  else for(const a of d)refs(a,out)
  return out
}
export function request(name){
  const deps=new Map(),pending=new Set()
  function visit(k){
    if(deps.has(k))return
    if(pending.has(k))throw Error('cycle '+k)
    const r=entries.get(k)
    if(!r)throw Error('missing local lemma '+k)
    pending.add(k)
    for(const n of refs(r.script)) if(entries.has(n))visit(n)
    pending.delete(k)
    deps.set(k,[k,r.formula,r.script])
  }
  visit(name)
  const {formula,script}=entries.get(name)
  deps.delete(name)
  return ['pa',formula,deps.size?['library',[...deps.values()],script]:script]
}
export function invoke(xs,hs,goal,ts,ds=[],proof='hyp'){
  const d=instantiate(xs,impl(...hs,goal),ts,proof)
  const sub=new Map(xs.map((x,i)=>[x,ts[i]]))
  return ap(d,...hs.map((h,i)=>[replace(h,sub),ds[i]]))
}
