import '../../tools/proofs.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],LE=(x,y)=>['le',x,y],LT=(x,y)=>['lt',x,y];
const wrap=(x,y)=>['all',['all',['imp',x,y]]],m=v(1),n=v(0);
const forms=[wrap(LE(add(m,1),n),LT(m,n)),wrap(LT(add(m,1),add(n,1)),LT(m,n))];const ast=['and',...forms],pfs=forms.map(x=>linearScript(x));if(pfs.some(x=>!x.proof))throw Error('finite antidiagonal index proof missing');const proof=['both',...pfs.map(x=>x.proof)],task=['pa',ast,'?'],id='fintupleanti_'+sha(line(task)).slice(0,16);
const rows=[],P='Peanlib.FinTupleAntiExact.',norm='∀ (k n:Nat), ('+P+'antiCF k n).Nodup';
function addRow(name,host,normalizedType){rows.push({name,task,ast,proof,id,binders:['k','n'],host:P+host,normalizedType,normalizedOnly:true,rawFirst:false,polymorphic:true,tupleIndexSupport:true,tupleConsSupport:true,tupleAntiExactSupport:true})}
addRow('List.Nat.nodup_antidiagonalTuple','antiNodup certificate k n',norm);
addRow('Multiset.Nat.nodup_antidiagonalTuple','antiNodup certificate k n',norm);
addRow('List.Nat.antidiagonalTuple_pairwise_pi_lex','antiLex certificate k n','∀ (k n:Nat), ('+P+'antiCF k n).Pairwise (Pi.Lex (·<·) (fun {_} => (·<·)))');
const compact=saveCompactPlan('.work/fin-functions/plans-tuple-anti-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);