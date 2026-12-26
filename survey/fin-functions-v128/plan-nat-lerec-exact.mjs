import '../../tools/proofs.mjs';
import {vars,s,le,neg,lemma,request,apply,use,both} from '../../tools/calculus.mjs';
import {trans} from '../../tools/order.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [n,a,b,c]=vars('recN recA recB recC');
lemma('le_rec_forbid_predecessor',[n],[],neg(le(s(n),n)),use('lt_irrefl',n));
lemma('le_rec_compose_bounds',[a,b,c],[le(a,b),le(b,c)],le(a,c),trans(a,b,c,'hyp','hyp'));
const forms=[],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
for(const name of ['le_rec_forbid_predecessor','le_rec_compose_bounds']){const r=request(name);forms.push(r[1]);if(r[2][0]==='library'){for(const e of r[2][1].filter(e=>!known.has(e[0])))lib.set(e[0],e);proofs.push(r[2][2])}else proofs.push(r[2]);}
const ast=['and',...forms],proof=['library',[...lib.values()],['both',...proofs]],task=['pa',ast,'?'],id='natlerec_'+sha(line(task)).slice(0,16),rows=[],P='Peanlib.NatLeRecExact.';
function add(name,binders,host){rows.push({name:'Nat.'+name,task,proof,ast,id,binders:binders.split(' '),host:P+host,polymorphic:true,natLeRecSupport:true})}
add('leRec_self','n motive refl step','recSelf certificate refl step');
add('leRec_succ','m n motive refl step h1 h2','recSucc certificate refl step h1');
add("leRec_succ'",'n motive refl step','recSuccOne certificate refl step');
add('leRec_trans','n m k motive refl step hnm hmk','recTrans certificate refl step hnm hmk');
add('leRec_succ_left','n motive refl step m h1 h2','recSuccLeft certificate refl step h1 h2');
add('leRecOn_self','C n next x','recOnSelf certificate (next:=@next) x');
add('leRecOn_succ','C n m h1 h2 next x','recOnSucc certificate h1 (next:=@next) x');
add("leRecOn_succ'",'C n h next x','recOnSuccOne certificate (h:=h) (next:=@next) x');
add('leRecOn_trans','C n m k hnm hmk next x','recOnTrans certificate hnm hmk (next:=@next) x');
add('leRecOn_succ_left','C n m next x h1 h2','recOnSuccLeft certificate (next:=@next) x h1 h2');
add('decreasingInduction_self','n motive of_succ self','decSelf certificate of_succ self');
add('decreasingInduction_succ','m n motive of_succ self mn msn','decSucc certificate of_succ self mn msn');
add("decreasingInduction_succ'",'n motive of_succ self','decSuccOne certificate of_succ self');
add('decreasingInduction_trans','m n k motive hmn hnk of_succ self','decTrans certificate hmn hnk of_succ self');
add('decreasingInduction_succ_left','m n motive of_succ self smn mn','decSuccLeft certificate of_succ self smn mn');
const compact=saveCompactPlan('.work/fin-functions/plans-nat-lerec-exact.json',rows);console.log(id,rows.length,compact.expandedSHA256);

