import '../../tools/proofs.mjs';
import {entries,vars,s,eq,lt,le,neg,imp,impl,and,conj,every,pack,both,intro,left,right,mp,apply,use,lemma,request,witness,sym,via,cases} from '../../tools/calculus.mjs';
import {remainder as R} from '../../tools/graphs.mjs';
import {refl,zero,succLe} from '../../tools/order.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [n,p,r,y,z,o]=vars('decompN decompP decompR decompY decompZ decompO');
const Z=(p,r,y)=>imp(eq(r,0),eq(y,p)),H=(p,r,y)=>impl(neg(eq(r,0)),eq(r,p),eq(y,0)),M=(p,r,y)=>impl(neg(eq(r,0)),neg(eq(r,p)),eq(y,r));
const S=(p,r,y)=>conj(Z(p,r,y),H(p,r,y),M(p,r,y));
const zCase=y=>mp(eq(r,0),left(and(H(p,r,y),M(p,r,y))));
const hCase=y=>mp(eq(r,p),mp(neg(eq(r,0)),left(M(p,r,y),right(Z(p,r,y)))));
const mCase=y=>mp(neg(eq(r,p)),mp(neg(eq(r,0)),right(H(p,r,y),right(Z(p,r,y)))));
lemma('fin_perm_decomp_zero',[p,y],[S(p,0,y)],eq(y,p),mp(eq(0,0),left(and(H(p,0,y),M(p,0,y))),'rfl'));
lemma('fin_perm_decomp_swap_unique',[p,r,y,z],[S(p,r,y),S(p,r,z)],eq(y,z),
  cases(eq(y,z),eq(r,0),via(p,zCase(y),sym(zCase(z))),cases(eq(y,z),eq(r,p),via(0,hCase(y),sym(hCase(z))),via(r,mCase(y),sym(mCase(z))))));
const remBelow=(a,m,h)=>both(intro('rfl'),intro(both(h,witness(0,'ring'))));
lemma('fin_perm_decomp_one',[n,o],[R(1,s(s(n)),o)],eq(o,1),apply('remainder_unique',[1,s(s(n)),o,1],['hyp',remBelow(1,s(s(n)),succLe(1,s(n),succLe(0,n,zero(n))))]));
const names=['fin_perm_decomp_zero','fin_perm_decomp_swap_unique','fin_perm_decomp_one'];const form=k=>{const e=entries.get(k);return every(e.xs,impl(...e.hs,e.goal))};const root='fin_perm_decomp_bundle';lemma(root,[],[],conj(...names.map(form)),pack(...names.map(k=>use(k))));
const req=request(root),known=new Set(json('pa.json').map(r=>r[0]));if(req[2][0]==='library')req[2][1]=req[2][1].filter(r=>!known.has(r[0]));const task=['pa',req[1],'?'],id='findecomp_'+sha(line(task)).slice(0,16),P='Peanlib.FinPermDecomposeExact.',C='Peanlib.FinPermDecomposeCF.',F='Peanlib.CycleRangeExact.',S0='Peanlib.CycleRangeInverse.',rows=[];
function add(name,binders,host,normalizedType){rows.push({name,task,ast:req[1],proof:req[2],id,binders,host:P+host,normalizedType,normalizedOnly:true,tupleIndexSupport:true,tupleInsertSupport:true,tupleConsSupport:true,finCycleInverseSupport:true,finPermDecomposeSupport:true})}
add('Equiv.Perm.decomposeFin_symm_apply_zero',['n','p','e'],'atZero certificate p e',`∀ {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)), ${C}decompFwdCF p e (${C}zeroAtCF n)=p`);
add('Equiv.Perm.decomposeFin_symm_apply_succ',['n','e','p','x'],'atSucc certificate e p x',`∀ {n:Nat} (e:Equiv.Perm (Fin n)) (p:Fin (n+1)) (x:Fin n), ${C}decompFwdCF p e x.succ=${S0}swapCF (${C}zeroAtCF n) p (e.toFun x).succ`);
add('Equiv.Perm.decomposeFin_symm_apply_one',['n','e','p'],'atOne certificate e p',`∀ {n:Nat} (e:Equiv.Perm (Fin (n+1))) (p:Fin (n+2)), ${C}decompFwdCF p e (${F}oneCF p)=${S0}swapCF (${C}zeroAtCF (n+1)) p (e.toFun (${C}zeroAtCF n)).succ`);
const compact=saveCompactPlan('.work/fin-functions/plans-fin-perm-decompose.json',rows);console.log(id,compact.expandedSHA256,rows.length,JSON.stringify(req).length);