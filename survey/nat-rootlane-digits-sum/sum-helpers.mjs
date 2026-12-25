import '../../tools/proofs.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs';
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs';
import {modEq as M,remainder as R,quotient as Q} from '../../tools/graphs.mjs';
import {readQ} from '../../tools/log-division.mjs';
import {entry as E,divides as DVD} from '../../tools/sequence.mjs';
import {readEntry,sameEntry} from '../../tools/entry.mjs';
import {changeM,sameMod,msym,mtrans} from '../../tools/modular.mjs';
const [b,c,m,a,h,d,e,l,x,y,i,j,u,w,ud,wd,z,g,t,p,q,r]=vars('hmBase hmBase2 hmMod hmCode hmStride hmCode2 hmStride2 hmLen hmOut hmOut2 hmI hmJ hmU hmW hmUD hmWD hmDigit hmG hmT hmP hmQ hmR')
const F=(b,x,z)=>add(z,mul(b,x))
const parts=(i,u,w,z)=>[E(a,h,s(i),F(b,u,z)),E(d,e,s(i),F(c,w,z))]
const Step=every([j,ud,wd],impl(lt(j,l),E(a,h,j,ud),E(d,e,j,wd),ex(g,conj(...parts(j,ud,wd,g)))))
const At=i=>imp(le(i,l),every([ud,wd],impl(E(a,h,i,ud),E(d,e,i,wd),M(m,ud,wd))))
const base=intro(gens([u,w],intros(2,changeM(m,u,w,0,0,use('nat_mod_eq_refl',m,0),sym(sameEntry(a,h,0,u,0,'hyp','hyp')),sym(sameEntry(d,e,0,w,0,'hyp','hyp'))))))
const ih=invoke([ud,wd],[E(a,h,i,ud),E(d,e,i,wd)],M(m,ud,wd),[p,q],['hyp','hyp'],mp(le(i,l),'hyp',weaken(i,l,'hyp')))
const step=invoke([j,ud,wd],[lt(j,l),E(a,h,j,ud),E(d,e,j,wd)],ex(g,conj(...parts(j,ud,wd,g))),[i,p,q],['hyp','hyp','hyp'])
const congrMul=apply('nat_mod_eq_mul',[m,b,c,p,q],['hyp',ih])
const congrAdd=apply('nat_mod_eq_add',[m,z,z,mul(b,p),mul(c,q)],[use('nat_mod_eq_refl',m,z),congrMul])
const next=changeM(m,u,w,F(b,p,z),F(c,q,z),congrAdd,sym(sameEntry(a,h,s(i),u,F(b,p,z),'hyp','hyp')),sym(sameEntry(d,e,s(i),w,F(c,q,z),'hyp','hyp')))
const advance=intro(gens([u,w],intros(2,obtain(p,E(a,h,i,p),readEntry(a,h,i),obtain(q,E(d,e,i,q),readEntry(d,e,i),obtain(z,conj(...parts(i,p,q,z)),step,unpack(parts(i,p,q,z),'hyp',next)))))))
const result=have(all(i,At(i)),induct(i,base,advance),invoke([ud,wd],[E(a,h,l,ud),E(d,e,l,wd)],M(m,ud,wd),[x,y],['hyp','hyp'],mp(le(l,l),spec(j,At(j),l),refl(l))))
lemma('scope_horner_mod_bases',[b,c,m,a,h,d,e,l,x,y],[M(m,b,c),E(a,h,0,0),E(d,e,0,0),E(a,h,l,x),E(d,e,l,y),Step],M(m,x,y),result)
lemma('scope_horner_mod_residue',[b,m,r],[R(b,m,r)],M(m,b,r),readQ(b,m,q,witnesses([0,q],via(b,'ring',add(mul(m,q),r),sym(apply('quot_rem_identity',[b,m,q,r],['hyp','hyp'])),'ring'))))
const f=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))}
lemma('scope_horner_mod',[],[],conj(f('beta_append'),f('scope_horner_mod_bases'),f('scope_horner_mod_residue')),both(use('beta_append'),both(use('scope_horner_mod_bases'),use('scope_horner_mod_residue'))))
lemma('scope_digits_sum_dvd',[m,x,y],[M(m,x,y)],['iff',DVD(m,x),DVD(m,y)],both(
 intro(apply('mod_eq_zero_dvd',[m,y],[mtrans(m,y,x,0,msym(m,x,y,'hyp'),apply('dvd_mod_eq_zero_nat',[m,x],['hyp']))])),
 intro(apply('mod_eq_zero_dvd',[m,x],[mtrans(m,x,y,0,'hyp',apply('dvd_mod_eq_zero_nat',[m,y],['hyp']))]))))
lemma('scope_digits_sum',[],[],conj(f('beta_append'),f('scope_horner_mod_bases'),f('scope_horner_mod_residue'),f('scope_digits_sum_dvd')),both(use('beta_append'),both(use('scope_horner_mod_bases'),both(use('scope_horner_mod_residue'),use('scope_digits_sum_dvd')))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_horner_mod')||id.startsWith('scope_digits_sum')).map(([id,r])=>[id,r.formula,r.script])
