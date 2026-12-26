import '../../tools/proofs.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],LT=(x,y)=>['lt',x,y],E=(x,y)=>['=',x,y],m=v(1),n=v(0);
const wrap=(x,y)=>['all',['all',['imp',x,y]]],forms=[['all',LT(0,add(n,1))],wrap(LT(n,m),LT(add(n,1),add(m,1))),wrap(LT(add(n,1),add(m,1)),LT(n,m)),['all',['imp',LT(n,1),E(n,0)]]];const ast=forms.reduceRight((r,l)=>['and',l,r]),pfs=forms.map(x=>linearScript(x));if(pfs.some(x=>!x.proof))throw Error('Matrix finite index PA proof missing');const proof=pfs.map(x=>x.proof).reduceRight((r,l)=>['both',l,r]),task=['pa',ast,'?'],id='matrixvec_'+sha(line(task)).slice(0,16);
const rows=[],P='Peanlib.MatrixVecExact.',Q='Peanlib.FinTupleCons.',A=['α','n'],T='∀ {α:Type u} {n:Nat} ',base=T+'(x:α) (u:Fin n→α), ',cf=(n,x='x',u='u')=>`@${Q}consCF ${n} (fun _=>α) ${x} ${u}`,zero=`${Q}zeroAt n`;
function addRow(name,binders,host,normalizedType){rows.push({name:'Matrix.'+name,task,ast,proof,id,binders,host:P+host,normalizedType,normalizedOnly:true,rawFirst:false,polymorphic:true,tupleIndexSupport:true,tupleConsSupport:true,matrixVecSupport:true})}
addRow('cons_val_zero',[...A,'x','u'],'atZero certificate x u',base+`${cf('n')} (${zero})=x`);
addRow("cons_val_zero'",[...A,'h','x','u'],'atZeroExplicit certificate h x u',T+'(h:0<n+1) (x:α) (u:Fin n→α), '+`${cf('n')} ⟨0,h⟩=x`);
addRow('cons_val_succ',[...A,'x','u','i'],'atSucc certificate x u i',T+'(x:α) (u:Fin n→α) (i:Fin n), '+`${cf('n')} i.succ=u i`);
addRow("cons_val_succ'",[...A,'i','h','x','u'],'atSuccExplicit certificate h x u',T+'{i:Nat} (h:i+1<n+1) (x:α) (u:Fin n→α), '+`${cf('n')} ⟨i+1,h⟩=u ⟨i,Nat.lt_of_succ_lt_succ h⟩`);
for(const [k,label] of [[1,'One'],[2,'Two'],[3,'Three'],[4,'Four']]) {let tail='u';for(let j=1;j<k;j++)tail=`(${P}tailCF ${tail})`;const rhs=k===1?`u (${zero})`:`${P}headCF ${tail}`;addRow('cons_val_'+label.toLowerCase(),[...A,'x','u'],`at${label} certificate x u`,T+`(x:α) (u:Fin (n+${k})→α), ${cf(`(n+${k})`)} ((${zero})${'.succ'.repeat(k)})=${rhs}`);}
addRow('head_cons',[...A,'x','u'],'headCons certificate x u',base+`${P}headCF (${cf('n')})=x`);
addRow('cons_val_fin_one',['α','x','u','i'],'atFinOne certificate x u i','∀ {α:Type u} (x:α) (u:Fin 0→α) (i:Fin 1), '+`${cf('0')} i=x`);
addRow('vecCons_inj',[...A,'x','y','u','v'],'consInj certificate x y u v',T+'{x y:α} {u v:Fin n→α}, '+`${cf('n')}=${cf('n','y','v')} ↔ x=y∧u=v`);
const compact=saveCompactPlan('.work/fin-functions/plans-matrix-vec-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);