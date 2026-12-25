import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const v=i=>['v',i],eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],s=a=>['s',a],imp=(a,b)=>['imp',a,b],and=(a,b)=>['and',a,b],iff=(a,b)=>['iff',a,b]
const wrap=(n,g)=>{for(let i=0;i<n;i++)g=['all',g];return g},rows=[]
function put(name,task,proof,b,args,host,normalizedType=null){rows.push({name:'PNat.'+name,task,proof,ast:task[1],id:'pnatex_'+sha(line(task)).slice(0,16),binders:b,args,host,normalizedType})}
const a=v(1),b=v(0),x=v(0),r1=wrap(1,eq(x,x)),r0=eq(1,1),proof1=['gen','ring'],proof0='ring'
const p=(n,h)=>'(⟨'+n+','+h+'⟩ : PNat)',p1=p('1','Nat.succ_pos 0')
put('val_ofNat',['pa',r1,'?'],proof1,['n','inst'],['n'],'certificate','∀ (n : Nat) [inst : @NeZero Nat ⟨0⟩ n], n=n')
put('mk_ofNat',['pa',r1,'?'],proof1,['n','h'],['n'],'Subtype.eq certificate','∀ (n : Nat) (h : 0<n), '+p('n','h')+' = '+p('n','h'))
put('bot_eq_one',['pa',r0,'?'],proof0,[],[],'Subtype.eq certificate',p1+' = '+p1)
for(const [name,t]of [['add_coe',add(a,b)],['mul_coe',mul(a,b)]])put(name,['pa',wrap(2,eq(t,t)),'?'],['gen',['gen','ring']],['m','n'],['m.val','n.val'],'certificate','∀ (m n : PNat), '+(name==='add_coe'?'m.val+n.val=m.val+n.val':'m.val*n.val=m.val*n.val'))
const reflSucc=wrap(1,eq(s(x),s(x)))
for(const name of ['add_one','succ_eq_add_one'])put(name,['pa',reflSucc,'?'],['gen','ring'],['a'],['a.val'],'Subtype.eq certificate','∀ (a : PNat), '+p('a.val+1','Nat.succ_pos _')+' = '+p('a.val+1','Nat.succ_pos _'))
put('mk_one',['pa',r0,'?'],proof0,['h'],[],'Subtype.eq certificate','∀ {h : 0<1}, '+p('1','h')+' = '+p1)
put('one_coe',['pa',r0,'?'],proof0,[],[],'certificate','1=1')
const reflIff=['gen',['gen',['both',['intro','hyp'],['intro','hyp']]]]
for(const [tag,R]of [['le',le],['lt',lt]]){
 const task=['pa',wrap(2,iff(R(a,b),R(a,b))),'?'],sym=tag==='le'?'≤':'<'
 put('ofNat_'+tag+'_ofNat',task,reflIff,['m','n','im','in_'],['m','n'],'certificate','∀ {m n : Nat} [im : @NeZero Nat ⟨0⟩ m] [in_ : @NeZero Nat ⟨0⟩ n], m'+sym+'n ↔ m'+sym+'n')
 put('mk_'+tag+'_mk',task,reflIff,['m','n','hm','hn'],['m','n'],'certificate','∀ (m n : Nat) (hm : 0<m) (hn : 0<n), m'+sym+'n ↔ m'+sym+'n')
 put('coe_'+tag+'_coe',task,reflIff,['m','n'],['m.val','n.val'],'certificate','∀ (m n : PNat), m.val'+sym+'n.val ↔ m.val'+sym+'n.val')
}
put('ofNat_inj',['pa',wrap(2,iff(eq(a,b),eq(a,b))),'?'],reflIff,['m','n','im','in_'],['m','n'],'Iff.intro (fun h => certificate.mp (congrArg Subtype.val h)) (fun h => Subtype.eq (certificate.mpr h))','∀ {m n : Nat} [im : @NeZero Nat ⟨0⟩ m] [in_ : @NeZero Nat ⟨0⟩ n], '+p('m','Nat.pos_of_ne_zero im.out')+' = '+p('n','Nat.pos_of_ne_zero in_.out')+' ↔ m=n')
const bot=wrap(1,imp(lt(0,x),le(1,x))),bc=linearScript(bot).proof
put('instIsBotOneClass',['pa',bot,'?'],bc,[],[],'⟨fun a => certificate a.val a.property⟩','@IsBotOneClass PNat ⟨fun a b : PNat => a.val ≤ b.val⟩ ⟨'+p1+'⟩')
const exist=wrap(1,['ex',and(lt(v(0),s(s(v(1)))),lt(v(1),v(0)))]),exP=['gen',['witness',s(x),['both',linearScript(wrap(1,lt(s(x),s(s(x))))).proof[1],linearScript(wrap(1,lt(x,s(x)))).proof[1]]]]
put('instNoMaxOrder',['pa',exist,'?'],exP,[],[],'⟨fun a => by obtain ⟨b,hb,hab⟩ := certificate a.val; exact ⟨⟨b,Nat.lt_of_le_of_lt (Nat.zero_le a.val) hab⟩,hab⟩⟩','@NoMaxOrder PNat ⟨fun a b : PNat => a.val < b.val⟩')
save('.work/pnat-complete/plans-simple.json',JSON.stringify(rows));console.log('planned',rows.length)


