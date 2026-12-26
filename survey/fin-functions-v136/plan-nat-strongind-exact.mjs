import '../../tools/proofs.mjs';
import {vars,s,lt,le,eq,neg,lemma,request} from '../../tools/calculus.mjs';
import {strict,unsucc,succLe}from'../../tools/order.mjs';
import {json,sha,line}from'../../tools/environment.mjs';
import {saveCompactPlan}from'./plan-compact.mjs';
const[m,n]=vars('strongM strongN');lemma('strong_ind_split',[m,n],[lt(m,s(n)),neg(eq(m,n))],lt(m,n),strict(m,n,unsucc(m,n,'hyp'),'hyp'));lemma('strong_ind_advance',[m,n],[le(m,n)],lt(m,s(n)),succLe(m,n,'hyp'));
const forms=[],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();for(const name of ['strong_ind_split','strong_ind_advance']){const r=request(name);forms.push(r[1]);if(r[2][0]==='library'){for(const e of r[2][1].filter(e=>!known.has(e[0])))lib.set(e[0],e);proofs.push(r[2][2])}else proofs.push(r[2]);}
const ast=['and',...forms],proof=['library',[...lib.values()],['both',...proofs]],task=['pa',ast,'?'],id='natstrongind_'+sha(line(task)).slice(0,16),P='Peanlib.NatStrongIndExact.',rows=[{name:'Nat.strong_induction_on',task,ast,proof,id,binders:['p','n','h'],host:P+'strong certificate n h',natStrongIndSupport:true},{name:'Nat.case_strong_induction_on',task,ast,proof,id,binders:['p','a','hz','hi'],host:P+'caseStrong certificate a hz hi',natStrongIndSupport:true}];const compact=saveCompactPlan('.work/fin-functions/plans-nat-strongind-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);
