import '../../tools/proofs.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],LE=(x,y)=>['le',x,y],LT=(x,y)=>['lt',x,y],E=(x,y)=>['=',x,y];
const wrap=(x,y)=>['all',['all',['imp',x,y]]],m=v(1),n=v(0),d=v(0);
const forms=[wrap(LE(add(m,1),n),LT(m,n)),wrap(LT(add(m,1),add(n,1)),LT(m,n)),['all',['all',['all',['imp',LE(add(v(2),1),v(1)),['imp',E(add(v(2),d),v(1)),LT(0,d)]]]]]];const ast=['and',['and',forms[0],forms[1]],forms[2]],pfs=forms.map(x=>linearScript(x));if(pfs.some(x=>!x.proof))throw Error('finite antidiagonal small skip proof missing');const proof=['both',['both',pfs[0].proof,pfs[1].proof],pfs[2].proof],task=['pa',ast,'?'],id='fintupleanti_small_'+sha(line(task)).slice(0,16);
const rows=[],P='Peanlib.FinTupleAntiSmall.',Q='Peanlib.FinTupleAntiExact.';
function addRow(name,host,normalizedType){rows.push({name,task,ast,proof,id,binders:['n'],host:P+host,normalizedType,normalizedOnly:true,rawFirst:false,polymorphic:true,tupleIndexSupport:true,tupleConsSupport:true,tupleAntiExactSupport:true,tupleAntiSmallSupport:true})}
addRow('List.Nat.antidiagonalTuple_one','antiOne certificate n',`∀ n:Nat, ${Q}antiCF 1 n=[${P}oneTuple n]`);
addRow('List.Nat.antidiagonalTuple_two','antiTwo certificate n',`∀ n:Nat, ${Q}antiCF 2 n=(List.Nat.antidiagonal n).map ${P}twoTuple`);
addRow('Multiset.Nat.antidiagonalTuple_one','antiOneMulti certificate n',`∀ n:Nat, ((${Q}antiCF 1 n):Multiset (Fin 1→Nat))=([${P}oneTuple n]:List (Fin 1→Nat))`);
addRow('Multiset.Nat.antidiagonalTuple_two','antiTwoMulti certificate n',`∀ n:Nat, ((${Q}antiCF 2 n):Multiset (Fin 2→Nat))=((List.Nat.antidiagonal n).map ${P}twoTuple:List (Fin 2→Nat))`);
const compact=saveCompactPlan('.work/fin-functions/plans-tuple-anti-small.json',rows);console.log(id,compact.expandedSHA256,rows.length);