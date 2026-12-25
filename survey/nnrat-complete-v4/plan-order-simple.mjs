import {save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const v=i=>['v',i],eq=(a,b)=>['=',a,b],and=(a,b)=>['and',a,b],imp=(a,b)=>['imp',a,b],iff=(a,b)=>['iff',a,b],lt=(a,b)=>['lt',a,b],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],not=a=>['not',a]
const wrap=(n,g)=>{for(let i=0;i<n;i++)g=['all',g];return g},rows=[],N='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',Q=N+'NNQ',num=N+'nnnum',den=N+'nnden',Z=N+'nnzero',One=N+'nnone',ri=N+'rzero',rf=N+'ratFields',nf=N+'nnFields',nI=N+'nnNumInt'
function put(name,f,proof,binders,args,host,normalizedType,order=false){const task=['pa',f,'?'];rows.push({name:'NNRat.'+name,task,proof,ast:f,id:'nnratorder_'+sha(line(task)).slice(0,16),binders,args,host,normalizedType,ratCoreSupport:true,ratOrderSupport:order})}
const re=and(eq(v(1),v(1)),eq(v(0),v(0))),r=wrap(2,re),p=['gen',['gen',['both','ring','ring']]]
const ratRefl=(q,c='certificate')=>rf+' (('+nI+' '+q+').symm.trans ((congrArg Int.ofNat '+c+'.1).trans ('+nI+' '+q+'))) '+c+'.2'
put('canLift',r,p,[],[],'⟨fun q h => let y : '+Q+' := ⟨q,h⟩; let cert := certificate ('+num+' y) ('+den+' y); ⟨y,'+ratRefl('y','cert')+'⟩⟩','CanLift Rat '+Q+' (fun q : '+Q+' => q.val) (fun q : Rat => '+N+'rle '+ri+' q)')
put('instTrivialStar',r,p,[],[],'@TrivialStar.mk '+Q+' ⟨id⟩ (fun q => let cert := certificate ('+num+' q) ('+den+' q); '+nf+' cert.1 cert.2)','@TrivialStar '+Q+' ⟨id⟩')
const no=not(eq(0,1)),pr=['intro',linearScript(imp(eq(0,1),'bot')).proof[1]]
put('instNontrivial',no,pr,[],[],'⟨⟨'+Z+','+One+',fun e => certificate (congrArg '+num+' e)⟩⟩','Nontrivial '+Q)
const a=v(1),d=v(0),P=lt(add(mul(0,d),mul(0,1)),add(mul(0,d),mul(a,1))),pEq=wrap(2,iff(P,P)),pPr=['gen',['gen',['both',['intro','hyp'],['intro','hyp']]]]
put('coe_pos',pEq,pPr,['q'],['('+num+' q)','('+den+' q)'],'Iff.intro (fun h => ('+O+'nnPosRaw q).mpr (certificate.mp (('+O+'nnPosRaw q).mp h))) (fun h => ('+O+'nnPosRaw q).mpr (certificate.mpr (('+O+'nnPosRaw q).mp h)))','∀ {q : '+Q+'}, '+N+'rlt '+ri+' q.val ↔ '+O+'nnlt '+Z+' q',true)
const x=v(3),xd=v(2),y=v(1),yd=v(0),fact=wrap(4,and(and(eq(x,x),eq(xd,xd)),and(eq(y,y),eq(yd,yd)))),prf=['gen',['gen',['gen',['gen',['both',['both','ring','ring'],['both','ring','ring']]]]]]
for(const [name,isMax]of [['coe_min',false],['coe_max',true]]){
 const yes=isMax?'b':'a',no=isMax?'a':'b',ctype='∀ (a b : '+Q+'), (if '+N+'rle a.val b.val then '+yes+'.val else '+no+'.val) = if '+N+'rle a.val b.val then '+yes+'.val else '+no+'.val'
 put(name,fact,prf,['a','b'],['('+num+' a)','('+den+' a)','('+num+' b)','('+den+' b)'],'by\n    split\n    · rename_i h; exact ('+ratRefl(yes,isMax?'certificate.2':'certificate.1')+')\n    · rename_i h; exact ('+ratRefl(no,isMax?'certificate.1':'certificate.2')+')',ctype,true)
}
save('.work/nnrat-complete/plans-order-simple.json',JSON.stringify(rows))




