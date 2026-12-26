import '../../../tools/proofs.mjs'
import {vars,v,s,mul,eq,neg,imp,impl,all,gen,intros,intro,mp,apply,lemma,absurd,cases,invoke,induct} from '../../../tools/calculus.mjs'
import {divides as D,prime as Pr,either} from '../../../tools/sequence.mjs'
import {power as Pow} from '../../../tools/graphs.mjs'
import {forward} from '../../../tools/divisibility.mjs'
import {primeNu} from '../../../tools/prime.mjs'
import {zeroPower,peelPower} from '../../../tools/power.mjs'
import {change} from '../../../tools/order.mjs'
const [p,q,e,y,u,vv,j]=vars('dpP dpQ dpE dpY dpU dpV dpJ'); const powAt=e=>all(y,impl(Pow(p,e,y),D(q,y),D(q,p)));const powBase=gen(y,intros(2,absurd(mp(eq(q,1),primeNu(q),apply('dvd_one',[q],[change(z=>D(q,z),y,1,zeroPower(p,y),'hyp')])))));const powChoice=forward(D(q,mul(u,p)),either(D(q,u),D(q,p)),apply('nat_prime_dvd_mul',[q,u,p]),change(z=>D(q,z),y,mul(u,p),'hyp','hyp'));const powStep=gen(y,intros(2,peelPower(p,e,y,u,cases(D(q,p),D(q,u),invoke([vv],[Pow(p,e,vv),D(q,vv)],D(q,p),[u],['hyp','hyp']),mp(neg(D(q,u)),powChoice,'hyp')))));lemma('scope_smooth_prime_dvd_pow',[p,q],[Pr(q)],all(e,powAt(e)),induct(e,powBase,powStep));

lemma('scope_minfac_prime_dvd_pow',[q,p],[Pr(q)],all(e,powAt(e)),apply('scope_smooth_prime_dvd_pow',[p,q]))


