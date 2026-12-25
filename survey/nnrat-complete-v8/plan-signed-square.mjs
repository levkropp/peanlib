import {json,read,sha,line,save,pretty} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=(s)=>({v:s}), plus=(a,b)=>['+',a,b], s=a=>['s',a], eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],imp=(a,b)=>['imp',a,b],and=(a,b)=>['and',a,b],iff=(a,b)=>['iff',a,b],not=a=>['not',a],GUnused=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),atom=a=>Array.isArray(a)&&['=','lt','le'].includes(a[0]),wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
const binder=x=>Array.isArray(x)&&["all","ex"].includes(x[0]); const linearRel=atom;
function shift(t,d=1,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v')return ['v',t[1]>=depth?t[1]+d:t[1]]
 if(binder(t))return [t[0],shift(t[1],d,depth+1)]
 return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]
}
function instantiate(t,w,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v')return t[1]===depth?shift(w,depth):['v',t[1]>depth?t[1]-1:t[1]]
 if(binder(t))return [t[0],instantiate(t[1],w,depth+1)]
 return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]
}
const mul=(a,b)=>['*',a,b],v=i=>['v',i]
function lin(hs,g){
 const used=new Map()
 function atomize(t){if(!Array.isArray(t))return t;if(t[0]==='v'||t[0]==='*'){let k=JSON.stringify(t);if(!used.has(k))used.set(k,{term:t,i:used.size});return v(used.get(k).i)}return [t[0],...t.slice(1).map(atomize)]}
 const h=hs.map(atomize),goal=atomize(g),ts=[...used.values()];let f=wrap(ts.length,h,goal),d=linearScript(f).proof
 if(!d)throw Error('linear failure '+JSON.stringify([hs,g]))
 for(const x of ts.reverse()){let b=f[1];d=['spec',b,x.term,d];f=instantiate(b,x.term)}
 for(const h of hs){if(!same(f[1],h))throw Error('wrong premise');d=['mp',h,d,'hyp'];f=f[2]}
 if(!same(f,g))throw Error('wrong goal')
 return d
}
const a=v(1),b=v(0),dvd=(x,y)=>['ex',eq(mul(shift(x),v(0)),shift(y))],cp=(x,y)=>['all',imp(dvd(v(0),shift(x)),imp(dvd(v(0),shift(y)),eq(v(0),1)))],cp2=cp(mul(a,a),mul(b,b)),da=dvd(a,mul(a,a)),db=dvd(b,mul(b,b)),f=wrap(2,[cp2],cp(a,b)),p=['gen',['gen',['intro',['mp',cp2,['mp',db,['mp',da,['use','nat_coprime_of_dvd',a,mul(a,a),b,mul(b,b)],['witness',a,'ring']],['witness',b,'ring']],'hyp']]]]
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_mul'),full=old.proof,task=['pa',and(old.task[1],f),'?'],proof=['library',full[1],['both',full[2],p]],R='Peanlib.RatCoreBridge.',P='Peanlib.RatProductBridge.',S='Peanlib.RatSquareSupport.',rows=[]
function addrow(name,b,ty,host){rows.push({...old,name:'Rat.'+name,task,proof,ast:task[1],id:'ratsquare_'+sha(line(task)).slice(0,16),ratSquareSupport:true,binders:b,args:[],normalizedType:ty,host})}
const sqRat=q=>'(\u2203 r : Rat, '+q+'='+P+'rmul Replay.arithmetic.1 r r)',sqInt=q=>'(\u2203 n : Int, '+q+'=Int.mul n n)',sqNat=q=>'(\u2203 k : Nat, '+q+'=k*k)'
addrow('isSquare_iff',['q'],'\u2200 {q : Rat}, '+sqRat('q')+' \u2194 '+sqInt('q.num')+' \u2227 '+sqNat('q.den'),S+'squareIff certificate.1 certificate.2 q')
addrow('isSquare_intCast_iff',['z'],'\u2200 {z : Int}, '+sqRat(R+'rint z')+' \u2194 '+sqInt('z'),S+'squareIntCast certificate.1 certificate.2 z')
addrow('isSquare_natCast_iff',['n'],'\u2200 {n : Nat}, '+sqRat(R+'rnat n')+' \u2194 '+sqNat('n'),S+'squareNatCast certificate.1 certificate.2 n')
addrow('isSquare_ofNat_iff',['n'],'\u2200 {n : Nat}, '+sqRat(R+'rnat n')+' \u2194 '+sqNat('n'),S+'squareNatCast certificate.1 certificate.2 n')
const A='(\u27e8n1,d1,hd1,hnd1\u27e9 : Rat)',B='(\u27e8n2,d2,hd2,hnd2\u27e9 : Rat)',cpR='((('+P+'productGcd Replay.arithmetic.1 '+A+' '+B+').symm.trans (congrArg₂ Nat.mul h12 h21)))'
const prod='(\u27e8Int.mul n1 n2,d1*d2,'+P+'productDenNe '+A+' '+B+','+cpR+'\u27e9 : Rat)'
addrow("mk'_mul_mk'",['n1','n2','d1','d2','hd1','hd2','hnd1','hnd2','h12','h21'],'\u2200 (n1 n2 : Int) (d1 d2 : Nat) (hd1 : d1\u22600) (hd2 : d2\u22600) (hnd1 : Nat.Coprime n1.natAbs d1) (hnd2 : Nat.Coprime n2.natAbs d2) (h12 : Nat.Coprime n1.natAbs d2) (h21 : Nat.Coprime n2.natAbs d1), '+P+'rmul Replay.arithmetic.1 '+A+' '+B+'='+prod,'by\n    have e := '+S+'productFields certificate.1 '+A+' '+B+' h12 h21\n    exact '+R+'ratFields e.1 e.2')
save('.work/nnrat-complete/plans-signed-square.json',JSON.stringify(rows))