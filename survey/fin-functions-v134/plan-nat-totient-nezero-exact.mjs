import '../../tools/proofs.mjs';
import {request} from '../../tools/calculus.mjs';
import {json,sha,line}from'../../tools/environment.mjs';
import {saveCompactPlan}from'./plan-compact.mjs';
const forms=[],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
for(const name of ['totient_total','totient_positive']){const r=request(name);forms.push(r[1]);if(r[2][0]==='library'){for(const e of r[2][1].filter(e=>!known.has(e[0])))lib.set(e[0],e);proofs.push(r[2][2])}else proofs.push(r[2]);}
const ast=['and',...forms],proof=['library',[...lib.values()],['both',...proofs]],task=['pa',ast,'?'],id='nattotientnezero_'+sha(line(task)).slice(0,16),rows=[{name:'Nat.neZero_totient',task,ast,proof,id,binders:['n','inst'],host:'Peanlib.NatTotientNeZeroExact.nezero certificate inst',normalizedType:'∀ {n:Nat} [inst:Peanlib.NatTotientNeZeroExact.NZ n], Peanlib.NatTotientNeZeroExact.NZ (Peanlib.Compare.phiNat n)',normalizedOnly:true,natTotientNeZeroSupport:true}];const compact=saveCompactPlan('.work/fin-functions/plans-nat-totient-nezero-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);

