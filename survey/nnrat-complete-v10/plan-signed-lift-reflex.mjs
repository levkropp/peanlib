import {json,save} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-lift.json')[0],R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',L='Peanlib.NNRatLiftSupport.',N=R+'NNQ',rows=[]
const args=q=>old.args.map(s=>s.replace(/\bq\b/g,q)),proofBody=q=>old.host.replace('rename_i h;','rename_i hh;').replace('.mp h);','.mp hh);').replace(/\bq\b/g,q)
const qx='(\u27e8q,h\u27e9 : '+N+')',px='(\u27e8p,h\u27e9 : '+N+')'
function add(name,binders,q,type,host){rows.push({...old,name:'Rat.'+name,binders,args:args(q),normalizedType:type,host})}
for(const [name,q] of [['toNNRat_zero',R+'nnzero'],['toNNRat_one',R+'nnone']]){
 const k='('+q+')'
 add(name,[],k,L+'nnTo '+k+'.val='+k,proofBody(k))
}
add('coe_toNNRat',['q','h'],qx,'\u2200 (q : Rat), '+R+'rle '+R+'rzero q \u2192 ('+L+'nnTo q).val=q','by\n    have e : '+L+'nnTo q='+qx+' := '+proofBody(qx).replace(/\n/g,'\n    ')+'\n    exact congrArg Subtype.val e')
add('le_toNNRat_iff_coe_le',['p','q','h'],px,'\u2200 {p : Rat} {q : '+N+'}, '+R+'rle '+R+'rzero p \u2192 ('+O+'nnle q ('+L+'nnTo p) \u2194 '+R+'rle q.val p)','by\n    have e : '+L+'nnTo p='+px+' := '+proofBody(px).replace(/\n/g,'\n    ')+'\n    change '+R+'rle q.val ('+L+'nnTo p).val \u2194 '+R+'rle q.val p\n    rw [congrArg Subtype.val e]')
add('toNNRat_lt_iff_lt_coe',['q','p','h'],qx,'\u2200 {q : Rat} {p : '+N+'}, '+R+'rle '+R+'rzero q \u2192 ('+O+'nnlt ('+L+'nnTo q) p \u2194 '+R+'rlt q p.val)','by\n    have e : '+L+'nnTo q='+qx+' := '+proofBody(qx).replace(/\n/g,'\n    ')+'\n    change '+R+'rlt ('+L+'nnTo q).val p.val \u2194 '+R+'rlt q p.val\n    rw [congrArg Subtype.val e]')
save('.work/nnrat-complete/plans-signed-lift-reflex.json',JSON.stringify(rows));console.log(rows.length)
