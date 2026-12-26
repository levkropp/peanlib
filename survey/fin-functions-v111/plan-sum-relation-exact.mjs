import '../../tools/proofs.mjs';
import {vars,eq,lt,le,neg,lemma,request,both,mp,intro,apply,use,sym} from '../../tools/calculus.mjs';
import {unsucc,eqLE,ne,posSucc,conflict} from '../../tools/order.mjs';
import {pos} from '../../tools/divisibility.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [a]=vars('a');
lemma('sumtag_bit_one',[a],[lt(a,2),neg(eq(a,0))],eq(a,1),eqLE(a,1,unsucc(a,1,'hyp'),pos(a,'hyp')));
lemma('sumtag_distinct',[],[],neg(eq(0,1)),ne(0,1,posSucc(0)));
lemma('sumtag_order',[],[],lt(0,1),posSucc(0));
lemma('sumtag_no_reverse_le',[],[],neg(le(1,0)),intro(conflict(0,1,posSucc(0),'hyp')));
lemma('sumtag_no_reverse_lt',[],[],neg(lt(1,0)),intro(conflict(1,0,'hyp',use('zero_le',1))));
const forms=[],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
function req(name){const r=request(name);forms.push(r[1]);if(r[2][0]==='library'){for(const e of r[2][1].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}proofs.push(r[2][2]);}else proofs.push(r[2]);}
for(const n of ['sumtag_bit_one','sumtag_distinct','sumtag_order','sumtag_no_reverse_le','sumtag_no_reverse_lt'])req(n);
const v=i=>['v',i],add=(x,y)=>['+',x,y],E=(x,y)=>['=',x,y];
const swap=['all',['all',['all',['imp',E(add(v(2),v(1)),1),['imp',E(add(v(1),v(0)),1),E(v(0),v(2))]]]]];
const pf=linearScript(swap);if(!pf.proof)throw Error('swap complement cancellation failed');forms.push(swap);proofs.push(pf.proof);
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',[...lib.values()],proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='sumtag_'+sha(line(task)).slice(0,16);
const rows=[],P='Peanlib.SumRelationExact.',A=['α','β'];
function addRow(name,binders,host,normalizedType=null){rows.push({name,task,ast,proof,id,binders,host:P+host,normalizedType,normalizedOnly:false,rawFirst:true,polymorphic:true,sumBasicSupport:true,sumRelationSupport:true})}
addRow('Sum.LiftRel.refl',[...A,'r','s','inst1','inst2','x'],'liftRefl certificate r s x');
addRow('Sum.LiftRel.trans',[...A,'r','s','inst1','inst2','x','y','z','h','g'],'liftTrans certificate r s h g');
const T='∀ {α:Type u} {β:Type v} ';
for(const [rel,cls,op] of [['le','LE','≤'],['lt','LT','<']])for(const [tag,car,dir] of [['inl','α','Left'],['inr','β','Right']]){
 addRow(`Sum.${tag}_${rel}_${tag}_iff`,[...A,'inst1','inst2','a','b'],`lift${dir}Iff certificate a b`);
 addRow(`Sum.Lex.${tag}_${rel}_${tag}_iff`,[...A,'inst1','inst2','a','b'],`lex${dir}Iff certificate a b`,T+`[${cls} α] [${cls} β] {a b:${car}}, Sum.Lex (·${op}·) (·${op}·) (.${tag} a:α⊕β) (.${tag} b) ↔ a ${op} b`);
}
const compact=saveCompactPlan('.work/fin-functions/plans-sum-relation-exact.json',rows);console.log('Sum relation',id,compact.expandedSHA256,rows.length);