
import {json} from '../../tools/environment.mjs'
import {helpers} from './divisor-valuation-helpers.mjs'
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b)
const binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
function lift(t,d,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return ['v',t[1]>=depth?t[1]+d:t[1]];if(binder(t))return [t[0],lift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>lift(x,d,depth))]}
function lowerTerm(t,d){
 if(typeof t==='number')return t
 if(!Array.isArray(t)||!['v','s','+','*','pair'].includes(t[0]))throw Error('not data')
 if(t[0]==='v'){if(t[1]<d)throw Error('bound term');return ['v',t[1]-d]}
 return [t[0],...t.slice(1).map(x=>lowerTerm(x,d))]
}
function unify(p,t,m,depth=0){
 if(Array.isArray(p)&&p[0]==='v'&&p[1]>=depth){
  let x;try{x=lowerTerm(t,depth)}catch{return false}
  const k=p[1]-depth
  if(m.has(k))return same(m.get(k),x)
  m.set(k,x);return true
 }
 if(!Array.isArray(p)||!Array.isArray(t))return same(p,t)
 if(p[0]!==t[0]||p.length!==t.length)return false
 if(binder(p))return unify(p[1],t[1],m,depth+1)
 for(let i=1;i<p.length;i++)if(!unify(p[i],t[i],m,depth))return false
 return true
}
function instantiate(p,m,depth=0){
 if(!Array.isArray(p))return p
 if(p[0]==='v'&&p[1]>=depth){if(!m.has(p[1]-depth))throw Error('unbound rule variable');return lift(m.get(p[1]-depth),depth)}
 if(binder(p))return [p[0],instantiate(p[1],m,depth+1)]
 return [p[0],...p.slice(1).map(x=>instantiate(x,m,depth))]
}
function metas(p,depth=0,out=new Set()){
 if(!Array.isArray(p))return out
 if(p[0]==='v'){if(p[1]>=depth)out.add(p[1]-depth);return out}
 if(binder(p))return metas(p[1],depth+1,out)
 for(const x of p.slice(1))metas(x,depth,out)
 return out
}
const rules=[...json('pa.json'),...helpers].filter(([id])=>/(?:dvd|divides|gcd|lcm|coprime|quotient|remainder|min_|max_|sub_|power|pow|sqrt|choose|factorial|central_binom|fib|clog|log_)/.test(id)).flatMap(([id,f])=>{
 let n=0,premises=[]
 while(f?.[0]==='all'){n++;f=f[1]}
 if(n>8)return []
 while(f?.[0]==='imp'){premises.push(f[1]);f=f[2]}
 if(premises.length>8)return []
 return [{id,n,premises,f}]
})
const index=Map.groupBy(rules,x=>Array.isArray(x.f)?x.f[0]:x.f)
let attempts=0
export function specializeLibrary(hs,goal,prove){
 const candidates=index.get(Array.isArray(goal)?goal[0]:goal)??[]
 for(const r of candidates){
  let m=new Map();if(!unify(r.f,goal,m))continue
  attempts=0
  function fill(env){
   if(++attempts>60)return null
   if(env.size===r.n){
    let premises
    try{premises=r.premises.map(h=>instantiate(h,env))}catch{return null}
    let d=['use',r.id,...Array.from({length:r.n},(_,i)=>env.get(r.n-1-i))]
    for(const h of premises){const p=hs.some(x=>same(x,h))?'hyp':prove(h);if(!p)return null;d=['mp',h,d,p]}
    return d
   }
   for(const h of r.premises){
    if(![...metas(h)].some(k=>!env.has(k)))continue
    for(const q of hs){const e=new Map(env);if(unify(h,q,e)&&e.size>env.size){const d=fill(e);if(d)return d}}
   }
   return null
  }
  const d=fill(m);if(d)return d
 }
 return null
}




