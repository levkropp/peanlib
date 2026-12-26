import '../../tools/proofs.mjs';
import {vars,v,add,mul,eq,lt,le,neg,and,imp,all,every,ex,gen,intro,intros,lemma,apply,use,request,both,witness,witnesses,obtain,unpack,have,via,rw,sym,cases,mp,congr} from '../../tools/calculus.mjs';
import {even as E,odd as O,modEq as M,remainder as R} from '../../tools/graphs.mjs';
import {iff,forward,reverse} from '../../tools/divisibility.mjs';
import {leLt,plusLt,change,cancelMulLt,refl} from '../../tools/order.mjs';
import {evenDvd,toParity} from '../../tools/even.mjs';
import {odd,noEven,noOdd,fromNoOdd} from '../../tools/odd.mjs';
import {mtrans,msym} from '../../tools/modular.mjs';
import {remIs} from '../../tools/parity.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [n,k,x,y,q,p,t,u,z,r]=vars('modulus value witness residue half modulusHalf castTwo castOne result rem');
const dbl=x=>add(x,x),bit=x=>add(mul(2,x),1);
const FE=(n,k)=>{const x=v('boundedHalf');return ex(x,and(lt(x,n),M(n,dbl(x),k)))};
const FO=(n,k)=>{const x=v('boundedHalf');return ex(x,and(lt(x,n),M(n,bit(x),k)))};
const equalMod=(a,b)=>witnesses([0,0],via(a,'ring',b,sym(),'ring'));
const boundedEven=q=>leLt(q,k,n,witness(q,sym()),'hyp');
const boundedOdd=q=>leLt(q,k,n,witness(add(q,1),via(bit(q),'ring',sym())),'hyp');
lemma('fin_parity_even_val',[n,k],[lt(k,n),E(k)],FE(n,k),
 obtain(q,eq(k,dbl(q)),'hyp',witness(q,both(boundedEven(q),equalMod(dbl(q),k)))));
lemma('fin_parity_odd_val',[n,k],[lt(k,n),O(k)],FO(n,k),
 obtain(q,eq(k,bit(q)),'hyp',witness(q,both(boundedOdd(q),equalMod(bit(q),k)))));
const twiceBound=(w,h)=>cancelMulLt(w,n,2,
  change(t=>lt(t,mul(n,2)),dbl(w),mul(w,2),'ring',change(t=>lt(dbl(w),t),add(n,n),mul(n,2),'ring',h)));
const sumLt=plusLt(k,n,n,n,'hyp',refl(n));
const boundSum=(w)=>twiceBound(w,change(t=>lt(t,add(n,n)),add(k,n),dbl(w),sym(),sumLt));
const boundOddSum=(w)=>twiceBound(w,leLt(dbl(w),bit(w),add(n,n),witness(1,'ring'),change(t=>lt(t,add(n,n)),add(k,n),bit(w),sym(),sumLt)));
const balancePlus=(a)=>witnesses([0,1],via(a,'ring',add(k,n),'hyp','ring'));
const evenBothOdd=obtain(p,eq(n,bit(p)),'hyp',obtain(q,eq(k,bit(q)),odd(k),
 have(eq(dbl(add(add(q,p),1)),add(k,n)),rw(k,bit(q),'hyp',rw(n,bit(p),'hyp','ring')),
 witness(add(add(q,p),1),both(boundSum(add(add(q,p),1)),balancePlus(dbl(add(add(q,p),1))))))));
lemma('fin_parity_even_odd_modulus',[n,k],[lt(k,n),O(n)],FE(n,k),
 cases(FE(n,k),E(k),apply('fin_parity_even_val',[n,k]),evenBothOdd));
const oddEven=obtain(p,eq(n,bit(p)),'hyp',obtain(q,eq(k,dbl(q)),fromNoOdd(k),
 have(eq(bit(add(q,p)),add(k,n)),rw(k,dbl(q),'hyp',rw(n,bit(p),'hyp','ring')),
 witness(add(q,p),both(boundOddSum(add(q,p)),balancePlus(bit(add(q,p))))))));
lemma('fin_parity_odd_odd_modulus',[n,k],[lt(k,n),O(n)],FO(n,k),
 cases(FO(n,k),O(k),apply('fin_parity_odd_val',[n,k]),oddEven));
const reduce=(a)=>toParity(a,k,apply('nat_mod_eq_of_dvd',[2,n,a,k],[evenDvd(n),'hyp']));
lemma('fin_parity_even_even_modulus',[n,k],[E(n),FE(n,k)],E(k),
 obtain(x,and(lt(x,n),M(n,dbl(x),k)),'hyp',unpack([lt(x,n),M(n,dbl(x),k)],'hyp',
 forward(E(dbl(x)),E(k),reduce(dbl(x)),witness(x,'rfl')))));
lemma('fin_parity_odd_even_modulus',[n,k],[E(n),FO(n,k)],O(k),
 obtain(x,and(lt(x,n),M(n,bit(x),k)),'hyp',unpack([lt(x,n),M(n,bit(x),k)],'hyp',
 odd(k,intro(mp(E(bit(x)),noEven(bit(x),witness(x,'rfl')),reverse(E(bit(x)),E(k),reduce(bit(x)))))))));
// Interpret all native modular operations in the odd witness and successor expression.
const mResid=(a,b)=>apply('nat_mod_mod_eq',[a,n,b]);
const ym=mtrans(n,y,mul(t,x),mul(2,x),mResid(mul(t,x),y),apply('nat_mod_eq_mul_right',[n,t,2,x],[mResid(2,t)]));
const sumM=apply('nat_mod_eq_add',[n,y,mul(2,x),u,1],[ym,mResid(1,u)]);
lemma('fin_parity_native_odd_mod',[n,x,t,u,y,z],[R(2,n,t),R(1,n,u),R(mul(t,x),n,y),R(add(y,u),n,z)],M(n,z,bit(x)),
 mtrans(n,z,add(y,u),bit(x),mResid(add(y,u),z),sumM));
lemma('fin_parity_native_succ_mod',[n,k,t,z],[R(1,n,t),R(add(k,t),n,z)],M(n,z,add(k,1)),
 mtrans(n,z,add(k,t),add(k,1),mResid(add(k,t),z),apply('nat_mod_eq_add_left',[n,t,1,k],[mResid(1,t)])));
const par=toParity(z,add(k,1),apply('nat_mod_eq_of_dvd',[2,n,z,add(k,1)],[evenDvd(n),'hyp']));
const es=use('nat_even_add_one',k),flip=use('nat_not_even_iff_odd',k);
const toOdd=intro(forward(neg(E(k)),O(k),flip,forward(E(add(k,1)),neg(E(k)),es,forward(E(z),E(add(k,1)),par))));
const toEvenZ=intro(reverse(E(z),E(add(k,1)),par,reverse(E(add(k,1)),neg(E(k)),es,reverse(neg(E(k)),O(k),flip))));
lemma('fin_parity_succ_even_iff',[n,k,z],[E(n),M(n,z,add(k,1))],iff(E(z),O(k)),both(toOdd,toEvenZ));
const eo=apply('fin_parity_succ_even_iff',[n,k,z]);
lemma('fin_parity_succ_odd_iff',[n,k,z],[E(n),M(n,z,add(k,1))],iff(O(z),E(k)),
 both(intro(fromNoOdd(k,intro(mp(E(z),noEven(z),reverse(E(z),O(k),eo))))),
 intro(odd(z,intro(mp(O(k),noOdd(k),forward(E(z),O(k),eo)))))));
lemma('fin_parity_mod_small',[n,k,r],[R(k,n,r),lt(k,n)],eq(r,k),
 apply('remainder_unique',[k,n,r,k],['hyp',both(intro('rfl'),intro(both('hyp',witness(0,'ring'))))]));
const ids=['fin_parity_even_val','fin_parity_odd_val','fin_parity_even_odd_modulus','fin_parity_odd_odd_modulus','fin_parity_even_even_modulus','fin_parity_odd_even_modulus','fin_parity_native_odd_mod','fin_parity_native_succ_mod','fin_parity_succ_even_iff','fin_parity_succ_odd_iff','fin_parity_mod_small','nat_mod_mod_eq','nat_not_even_iff_odd','nat_not_odd_iff_even','nat_even_iff','nat_odd_iff'];
const req=ids.map(request),known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
function script(req){if(req[2][0]!=='library')return req[2];for(const e of req[2][1].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}return req[2][2]}
const f=req.map(r=>r[1]),ps=req.map(script),ast=f.reduceRight((r,l)=>['and',l,r]),task=['pa',ast,'?'],proof=['library',[...lib.values()],ps.reduceRight((r,l)=>['both',l,r])],id='finparity_'+sha(line(task)).slice(0,16);
const rows=[], HostNS='Peanlib.FinParityExact.', EvenBind='∀ {n:Nat} {k:Fin n}, ', OddBind='∀ {n:Nat} {k:Fin n} [h:'+HostNS+'CleanNZ n], ';
function addRow(name,binders,host,normalizedType=null){rows.push({name:'Fin.'+name,task,ast,proof,id,binders,host:HostNS+host,normalizedType,normalizedOnly:false,rawFirst:true,polymorphic:false,tupleRepeatSupport:true,finParitySupport:true,listModSupport:true,natCountExtra:true,natCountSupport:true,countSupport:true,findSupport:true})}
addRow('even_of_val',['n','k','h'],'evenOfVal certificate k h');
addRow('odd_of_val',['n','k','inst','h'],'oddOfVal certificate k h',OddBind+HostNS+'oddNat k.val → '+HostNS+'oddFin k');
addRow('even_of_odd',['n','h','k'],'evenOfOdd certificate h k','∀ {n:Nat}, '+HostNS+'oddNat n → ∀ k:Fin n, Even k');
addRow('odd_of_odd',['n','inst','h','k'],'oddOfOdd certificate h k','∀ {n:Nat} [h:'+HostNS+'CleanNZ n], '+HostNS+'oddNat n → ∀ k:Fin n, '+HostNS+'oddFin k');
addRow('even_iff_of_even',['n','k','h'],'evenIffEven certificate k h');
addRow('odd_iff_of_even',['n','k','inst','h'],'oddIffEven certificate k h',OddBind+'Even n → ('+HostNS+'oddFin k ↔ '+HostNS+'oddNat k.val)');
addRow('even_iff',['n','k'],'evenIff certificate k',EvenBind+'Even k ↔ '+HostNS+'oddNat n ∨ Even k.val');
addRow('even_iff_imp',['n','k'],'evenIffImp certificate k');
addRow('odd_iff',['n','k','inst'],'oddIff certificate k',OddBind+HostNS+'oddFin k ↔ '+HostNS+'oddNat n ∨ '+HostNS+'oddNat k.val');
addRow('odd_iff_imp',['n','k','inst'],'oddIffImp certificate k',OddBind+HostNS+'oddFin k ↔ (Even n → '+HostNS+'oddNat k.val)');
addRow('even_iff_mod_of_even',['n','k','h'],'evenIffMod certificate k h');
addRow('odd_iff_mod_of_even',['n','k','inst','h'],'oddIffMod certificate k h',OddBind+'Even n → ('+HostNS+'oddFin k ↔ k.val%2=1)');
addRow('not_odd_iff_even_of_even',['n','k','inst','h'],'notOddIffEven certificate k h',OddBind+'Even n → ((¬'+HostNS+'oddFin k) ↔ Even k)');
addRow('not_even_iff_odd_of_even',['n','k','inst','h'],'notEvenIffOdd certificate k h',OddBind+'Even n → ((¬Even k) ↔ '+HostNS+'oddFin k)');
addRow('odd_add_one_iff_even',['n','k','inst'],'oddSuccIffEven certificate k',OddBind+HostNS+'oddFin ('+HostNS+'succValue k) ↔ Even k');
addRow('even_add_one_iff_odd',['n','k','inst'],'evenSuccIffOdd certificate k',OddBind+'Even ('+HostNS+'succValue k) ↔ '+HostNS+'oddFin k');
addRow('even_succAbove_add_predAbove',['n','i','j'],'deletionParity certificate i j','∀ {n:Nat} (i:Fin (n+1)) (j:Fin n), Even (('+HostNS+'succAboveCF i j).val+('+HostNS+'predAboveCF j i).val) ↔ '+HostNS+'oddNat (i.val+j.val)');
const c=saveCompactPlan('.work/fin-functions/plans-fin-parity-exact.json',rows);console.log('new Fin parity PA task',id,'expanded SHA',c.expandedSHA256);