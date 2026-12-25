import {json,save,sha,line} from '../../tools/environment.mjs'
const rows=[],lib=new Map(json('pa.json').map(([n,f])=>[n,f])),N='Peanlib.PNatCompletePrime.'
function add(name,task,proof,binders,args,host,normalizedType){rows.push({name:'PNat.'+name,task,proof,ast:task[1],id:'pnatfact_'+sha(line(task)).slice(0,16),primeSupport:true,binders,args,host,normalizedType})}
for(const [name,n]of [['two',2],['three',3],['five',5]]){
 const l='nat_prime_'+name,task=['pa',lib.get(l),'?'],proof=['use',l]
 add('fact_prime_'+name,task,proof,[],[],'⟨'+N+'boundedPrimeRealize '+n+' ⟨certificate.1,fun d _ => certificate.2 d⟩⟩','Fact ('+N+'MathlibView.prime '+n+')')
}
const v=i=>['v',i],pr=['and',['lt',1,v(0)],['all',['imp',['ex',['=', ['*',v(1),v(0)],v(2)]],['imp',['not',['=',v(0),1]],['=',v(0),v(1)]]]]],task=['pa',['all',['imp',pr,pr]],'?'],proof=['gen',['intro','hyp']]
add('instFactPrimeValOfPrime',task,proof,['p','h'],['p.val'],'by\n    have a := ('+N+'MathlibView.primeIff p.val).mpr h.out\n    have g := certificate ⟨a.1,fun d hd h1 => (a.2 d ((Peanlib.Compare.dvdIff _ _).mp hd)).elim (fun e => False.elim (h1 e)) id⟩\n    exact ⟨'+N+'boundedPrimeRealize p.val ⟨g.1,fun d _ => g.2 d⟩⟩','∀ {p : PNat} [h : Fact ('+N+'MathlibView.prime p.val)], Fact ('+N+'MathlibView.prime p.val)')
save('.work/pnat-complete/plans-prime-fact.json',JSON.stringify(rows));console.log('planned',rows.length)
