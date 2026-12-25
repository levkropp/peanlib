import {json,read,sha,line,save,pretty} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=(s)=>({v:s}), plus=(a,b)=>['+',a,b], s=a=>['s',a], eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],imp=(a,b)=>['imp',a,b],and=(a,b)=>['and',a,b],iff=(a,b)=>['iff',a,b],not=a=>['not',a],G=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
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
const rows=[],N='PNat.XgcdType.',H='Subtype.eq certificate',G0='Peanlib.SubgraphSupport.'
function put(name,arity,hs,goal,proof,binders,args,host,normalizedType=null){for(const _ of hs)proof=['intro',proof];for(let i=0;i<arity;i++)proof=['gen',proof];const task=['pa',wrap(arity,hs,goal),'?'];rows.push({name:N+name,task,proof,ast:task[1],id:'xgcd_'+sha(line(task)).slice(0,16),binders,args,host,normalizedType})}
const w=v(5),x=v(4),y=v(3),z=v(2),a=v(1),b=v(0),w1=s(w),z1=s(z),a1=s(a),b1=s(b)
const v1=plus(mul(w1,a1),mul(x,b1)),v2=plus(mul(y,a1),mul(z1,b1)),vp1=plus(plus(plus(plus(w,x),a),mul(w,a)),mul(x,b)),vp2=plus(plus(plus(plus(y,z),b),mul(y,a)),mul(z,b))
const all=['u.wp','u.x','u.y','u.zp','u.ap','u.bp'],pairHost='Prod.ext certificate.1 certificate.2'
put('v_eq_succ_vp',6,[],and(eq(v1,s(vp1)),eq(v2,s(vp2))),['both','ring','ring'],['u'],all,pairHost)
const f1=plus(mul(z1,b1),mul(y,a1)),f2=plus(mul(x,b1),mul(w1,a1))
put('flip_v',6,[],and(eq(f1,v2),eq(f2,v1)),['both','ring','ring'],['u'],all,pairHost)
const p=v(0),refl=eq(p,p),sr=eq(s(p),s(p))
for(const [name,field,nat]of [['flip_w','zp',false],['flip_x','y',true],['flip_y','x',true],['flip_z','wp',false],['flip_a','bp',false],['flip_b','ap',false]])put(name,1,[],nat?refl:sr,'ring',['u'],['u.'+field],nat?'certificate':H)
const a0=v(1),b0=v(0),A=eq(b0,a0),B=eq(a0,b0)
put('flip_isReduced',2,[],iff(A,B),['both',['intro',['symm','hyp']],['intro',['symm','hyp']]],['u'],['u.ap','u.bp'],'certificate','∀ (u : PNat.XgcdType), u.bp=u.ap ↔ u.ap=u.bp')
const eq0=eq(a0,b0),eq1=eq(s(a0),s(b0))
put('isReduced_iff',2,[],iff(eq0,eq1),['both',['intro',lin([eq0],eq1)],['intro',lin([eq1],eq0)]],['u'],['u.ap','u.bp'],'Iff.intro (fun h => Subtype.eq (certificate.mp h)) (fun h => certificate.mpr (congrArg Subtype.val h))','∀ (u : PNat.XgcdType), u.ap=u.bp ↔ Nat.succPNat u.ap=Nat.succPNat u.bp')
const w0=v(3),x0=v(2),y0=v(1),z0=v(0),L=plus(plus(w0,z0),mul(w0,z0)),R=mul(x0,y0),Lflip=plus(plus(z0,w0),mul(z0,w0)),Rflip=mul(y0,x0)
const E=eq(L,R),Ef=eq(Lflip,Rflip),specArgs=['u.wp','u.x','u.y','u.zp']
put('flip_isSpecial',4,[],iff(Ef,E),['both',['intro',['trans',Lflip,'ring',['trans',Rflip,'hyp','ring']]],['intro',['trans',L,'ring',['trans',R,'hyp','ring']]]],['u'],specArgs,'certificate','∀ (u : PNat.XgcdType), u.zp+u.wp+u.zp*u.wp=u.y*u.x ↔ u.wp+u.zp+u.wp*u.zp=u.x*u.y')
const LE=mul(s(w0),s(z0)),RE=s(R),eqSucc=eq(s(L),s(R)),Es=eq(LE,RE)
const forward=['intro',['trans',s(L),'ring',['congr',s(v(0)),L,R,'hyp']]]
const backward=['intro',['have',eqSucc,['trans',LE,'ring',['trans',RE,'hyp','ring']],lin([eqSucc],E)]]
const np='(⟨(u.wp+1)*(u.zp+1),Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩ : PNat)'
put('isSpecial_iff',4,[],iff(E,Es),['both',forward,backward],['u'],specArgs,'Iff.intro (fun h => Subtype.eq (certificate.mp h)) (fun h => certificate.mpr (congrArg Subtype.val h))','∀ (u : PNat.XgcdType), u.wp+u.zp+u.wp*u.zp=u.x*u.y ↔ '+np+'=Nat.succPNat (u.x*u.y)')
put('start_isSpecial',0,[],eq(plus(plus(0,0),mul(0,0)),mul(0,0)),'ring',['a','b'],[],'certificate')
put('finish_isReduced',1,[],refl,'ring',['u'],['u.bp'],'certificate','∀ (u : PNat.XgcdType), u.bp=u.bp')
const aa=v(3),bb=v(2),s0=v(1),t0=v(0),ha=eq(plus(1,s0),aa),hb=eq(plus(1,t0),bb)
put('start_v',4,[ha,hb],and(eq(plus(mul(1,s(s0)),mul(0,s(t0))),aa),eq(plus(mul(0,s(s0)),mul(1,s(t0))),bb)),['both',['trans',s(s0),'ring',lin([ha],eq(s(s0),aa))],['trans',s(t0),'ring',lin([hb],eq(s(t0),bb))]],['a','b'],['a.val','b.val','(a.val-1)','(b.val-1)','(('+G0+'subGraph a.val 1).1 a.2)','(('+G0+'subGraph b.val 1).1 b.2)'],pairHost)
const w2=v(4),x2=v(3),y2=v(2),z2=v(1),q2=v(0),L2=plus(plus(w2,z2),mul(w2,z2)),R2=mul(x2,y2),old=eq(L2,R2),extra=mul(mul(s(w2),y2),q2),lhsNew=plus(L2,extra),rhsNew=plus(R2,extra),cong=['congr',plus(v(0),shift(extra)),L2,R2,'hyp']
const wf=plus(w2,mul(y2,q2)),xf=plus(mul(s(w2),q2),x2),zf=plus(mul(y2,q2),z2)
const fL=plus(plus(w2,zf),mul(w2,zf)),fR=mul(xf,y2),sL=plus(plus(zf,w2),mul(zf,w2)),sR=mul(y2,xf)
for(const [name,l,r,field]of [['finish_isSpecial',fL,fR,'qp'],['step_isSpecial',sL,sR,'q']])put(name,5,[old],eq(l,r),['trans',lhsNew,'ring',['trans',rhsNew,cong,'ring']],['u','h'],[...specArgs,'u.'+field,'h'],'certificate')
const ap=v(3),bp=v(2),qq=v(1),rr=v(0),Q=and(imp(eq(s(bp),0),eq(qq,0)),imp(lt(0,s(bp)),['ex',and(lt(v(0),shift(s(bp))),eq(plus(mul(shift(s(bp)),shift(qq)),v(0)),shift(s(ap))))])),RM=and(imp(eq(s(bp),0),eq(rr,s(ap))),imp(lt(0,s(bp)),and(lt(rr,s(bp)),['ex',eq(plus(mul(shift(s(bp)),v(0)),shift(rr)),shift(s(ap)))])))
const QR=eq(plus(mul(s(bp),qq),rr),s(ap)),Qgoal=eq(plus(rr,mul(s(bp),qq)),s(ap))
put('rq_eq',4,[Q,RM],Qgoal,['trans',plus(mul(s(bp),qq),rr),'ring',['mp',RM,['mp',Q,['use','quot_rem_identity',s(ap),s(bp),qq,rr],'hyp'],'hyp']],['u'],['u.ap','u.bp','u.q','u.r','('+G0+'divGraph (u.ap+1) (u.bp+1))','('+G0+'modGraph (u.ap+1) (u.bp+1))'],'certificate')
const b3=v(2),r3=v(1),z3=v(0),S=and(imp(le(1,r3),eq(plus(1,z3),r3)),imp(le(r3,1),eq(z3,0))),hr=not(eq(r3,0)),hbd=lt(r3,s(b3)),hPos=le(1,r3),lte=le(r3,0),hp=['mp',not(lte),['use','rp_not_le',r3,0],['intro',['mp',eq(r3,0),'hyp',lin([lte],eq(r3,0))]]]
put('step_wf',3,[S,hr,hbd],lt(z3,b3),['have',lt(0,r3),hp,['have',hPos,lin([lt(0,r3)],hPos),['have',eq(plus(1,z3),r3),['mp',hPos,['left',S[2],'hyp'],'hyp'],lin([hbd,eq(plus(1,z3),r3)],lt(z3,b3))]]],['u','h'],['u.bp','u.r','(u.r-1)','('+G0+'subGraph u.r 1)','h','(Nat.mod_lt (u.ap+1) (Nat.succ_pos u.bp))'],'certificate','∀ (u : PNat.XgcdType), u.r≠0 → u.r-1<u.bp')
save('.work/pnat-complete/plans-xgcd.json',JSON.stringify(rows));console.log('planned',rows.length)

