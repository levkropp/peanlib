import './pell-minimum.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
const [d,k,x,y,a]=vars('d k x y a')
const h=eq(sq(x),add(mul(d,sq(y)),1))
const ky=mul(k,y)
const kPos=strict(0,k,zero(k),intro(mp(eq(0,d),ne(0,d,'hyp'),sym(via(sq(k),'hyp',rw(k,0,sym(),'ring'))))))
const kyPos=posMul(k,y,kPos,'hyp')
const sx=eq(sq(x),add(sq(ky),1))
const sxEq=via(add(mul(d,sq(y)),1),'hyp',rw(d,sq(k),'hyp','ring'))
const sqLt=convert(s(sq(ky)),sq(x),add(sq(ky),1),sq(x),fromEq(add(sq(ky),1),sq(x),sym()),'ring','rfl')
const xGt=notLe(x,ky,intro(conflict(sq(ky),sq(x),sqLt,sqLE(x,ky,'hyp'))))
const sgap=convert(s(add(sq(ky),1)),sq(s(ky)),add(add(sq(ky),1),1),add(add(sq(ky),1),mul(2,ky)),
 plus(add(sq(ky),1),add(sq(ky),1),1,mul(2,ky),refl(add(sq(ky),1)),trans(1,ky,mul(2,ky),kyPos,convert(ky,mul(2,ky),mul(1,ky),mul(2,ky),times(1,2,ky,ky,witness(1,'ring'),refl(ky))))))
const xGap=ltLe(add(sq(ky),1),sq(s(ky)),sq(x),sgap,sqLE(s(ky),x,'hyp'))
lemma('pell_square_parameter_obstruction',[d,k,x,y],[lt(0,d),eq(d,sq(k)),lt(0,y),h],'bot',
 have(sx,sxEq,have(lt(ky,x),xGt,absurd(conflict(add(sq(ky),1),sq(x),xGap,fromEq(sq(x),add(sq(ky),1),'hyp'))))))
const prior=entries.get('scope_pell_nonsquare_existence').formula,reverse=entries.get('pell_square_parameter_obstruction').formula
lemma('scope_pell_nonsquare_iff_full',[],[],and(prior,reverse),both(use('scope_pell_nonsquare_existence'),use('pell_square_parameter_obstruction')))
