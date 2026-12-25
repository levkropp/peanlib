import {json,save,sha,line} from '../../tools/environment.mjs'
const R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',D='Peanis.Analysis.Difference.', rows=[],v=i=>['v',i],eq=(a,b)=>['=',a,b],and=(a,b)=>['and',a,b],imp=(a,b)=>['imp',a,b],iff=(a,b)=>['iff',a,b],wrap=(n,g)=>{for(let i=0;i<n;i++)g=['all',g];return g}
const a=v(1),b=v(0),refl=wrap(2,and(eq(a,a),eq(b,b))),rp=['gen',['gen',['both','ring','ring']]]
const i1=wrap(1,eq(v(0),v(0))),p1=['gen','ring']
function put(name,f,proof,binders,args,host,normalizedType,order=false){const task=['pa',f,'?'];rows.push({name:'Rat.'+name,task,proof,ast:f,id:'ratcoreextra_'+sha(line(task)).slice(0,16),binders,args,host,normalizedType,ratCoreSupport:true,ratOrderSupport:order})}
put('ofInt_eq_cast',refl,rp,['n'],['n.natAbs','1'],R+'ratFields (congrArg (fun _ : Nat => n) certificate.1) certificate.2','\u2200 n : Int, '+R+'rint n = '+R+'rint n')
put('den_neg_eq_den',i1,p1,['q'],['q.den'],'certificate','\u2200 q : Rat, ('+R+'rneg q).den=q.den')
put('num_neg_eq_neg_num',i1,p1,['q'],['q.num.natAbs'],'congrArg (fun _ : Nat => Int.neg q.num) certificate','\u2200 q : Rat, ('+R+'rneg q).num=Int.neg q.num')
for(const n of [0,1]){
  const key=n?'one':'zero',q=R+'r'+key
  put('num_'+key,eq(n,n),'ring',[],[],'congrArg Int.ofNat certificate',q+'.num=Int.ofNat '+n)
  put('den_'+key,eq(1,1),'ring',[],[],'certificate',q+'.den=1')
}
const eql=and(eq(v(3),v(1)),eq(v(2),v(0))),coord=wrap(4,imp(eql,eql)),cp=['gen',['gen',['gen',['gen',['intro','hyp']]]]]
const one=wrap(2,iff(eql,eql)) // replace below
const args=['('+O+'ipos a)','('+O+'ineg a)','('+O+'ipos b)','('+O+'ineg b)']
const dec=(a,b,e)=>'('+O+'decode '+a+').symm.trans ((congrArg (fun x : Nat => '+D+'value x ('+O+'ineg '+a+')) '+e+'.1).trans ((congrArg ('+D+'value ('+O+'ipos '+b+')) '+e+'.2).trans ('+O+'decode '+b+')))'
put('intCast_injective',coord,cp,['a','b','e'],args,'by\n    have h := congrArg Rat.num e\n    have c := certificate \u27e8congrArg '+O+'ipos h,congrArg '+O+'ineg h\u27e9\n    exact '+dec('a','b','c'),'\u2200 {a b : Int}, '+R+'rint a='+R+'rint b \u2192 a=b',true)
const oneGraph=and(eq(v(1),1),eq(v(0),0)),oneF=wrap(2,iff(oneGraph,oneGraph)),oneP=['gen',['gen',['both',['intro','hyp'],['intro','hyp']]]]
put('intCast_eq_one_iff',oneF,oneP,['a'],['('+O+'ipos a)','('+O+'ineg a)'],'Iff.intro (fun e => by\n    have h := congrArg Rat.num e\n    have c := certificate.mp \u27e8congrArg '+O+'ipos h,congrArg '+O+'ineg h\u27e9\n    exact '+dec('a','(1 : Int)','c')+') (fun e => by\n    have c := certificate.mpr \u27e8congrArg '+O+'ipos e,congrArg '+O+'ineg e\u27e9\n    exact '+R+'ratFields ('+dec('a','(1 : Int)','c')+') rfl)','\u2200 {a : Int}, '+R+'rint a='+R+'rone \u2194 a=1',true)
save('.work/nnrat-complete/plans-signed-extra.json',JSON.stringify(rows));console.log('planned',rows.length)
