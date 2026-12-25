import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
a,b,c,d,x,y,k,z,i,j,t,u,v=(V(n) for n in 'a b c d x y k z i j t u v'.split())
su=lambda x:['s',x]
lt=lambda x,y:['lt',x,y]
rows=[]
def save(label,vs,F,P):
 f=lower(alls(vs,F));p=lower(gens(vs,P));w=Path('enat-concrete-next/auto');id='enatc_'+label+'_'+hashlib.sha256(json.dumps(f,separators=(',',':')).encode()).hexdigest()[:12];(w/'tasks'/(id+'.json')).write_text(json.dumps(['pa',f,'?'],separators=(',',':'))+'\n');(w/'proofs'/(id+'.json')).write_text(json.dumps(['pa',f,p],separators=(',',':'))+'\n');rows.append(dict(id=id,label=label))
# Mixed strict addition: finite witnesses i and j supply strict sum offset i+j.
A=eq(add(a,i),b);B=eq(add(su(c),j),d)
P=trans(add(add(a,i),add(su(c),j)),'ring',trans(add(b,add(su(c),j)),congr(z,add(z,add(su(c),j)),add(a,i),b,'hyp'),congr(z,add(b,z),add(su(c),j),d,'hyp')))
save('addstrict',[a,b,c,d],imp(le(a,b),imp(lt(c,d),lt(add(a,c),add(b,d)))),intro(intro(obtain(i,A,'hyp',obtain(j,B,'hyp',witness(add(i,j),P))))))
# All arithmetic inequalities in the ENat additive cancellation/subtraction cluster.
# a+b<=c and a+t=c imply b<=t (difference graph).
A=eq(add(add(a,b),k),c);B=eq(add(a,t),c);K=eq(add(a,add(b,k)),add(a,t))
P=trans(add(add(a,b),k),'ring',trans(c,'hyp',symm('hyp')))
save('subbound',[a,b,c,t],imp(le(add(a,b),c),imp(B,le(b,t))),intro(intro(obtain(k,A,'hyp',have(K,P,witness(k,mp(K,use('add_left_cancel',add(b,k),t,a),'hyp')))))))
# b+u=a and u+v=a imply v=b.
A=eq(add(b,u),a);B=eq(add(u,v),a);K=eq(add(u,b),add(u,v))
P=trans(add(b,u),'ring',trans(a,'hyp',symm('hyp')))
save('subcancel',[a,b,u,v],imp(A,imp(B,eq(v,b))),intro(intro(have(K,P,symm(mp(K,use('add_left_cancel',b,v,u),'hyp'))))))
# Positive scaling strict monotonicity; gap a+(a+1)*k when x+1+k=y.
A=eq(add(su(x),k),y);W=add(a,mul(su(a),k))
P=trans(mul(su(a),add(su(x),k)),'ring',congr(z,mul(su(a),z),add(su(x),k),y,'hyp'))
save('mulstrict',[a,x,y],imp(lt(x,y),lt(mul(su(a),x),mul(su(a),y))),intro(obtain(k,A,'hyp',witness(W,P))))
# Positive multiplication equality/inequality reflection. Use existing verified primitive cancellation law for right scaling and commutation.
L=le(mul(su(a),x),mul(su(a),y));R=le(x,y);LL=le(mul(x,su(a)),mul(y,su(a)))
# use eq transport via rw on both sides 
P=rw(mul(su(a),x),mul(x,su(a)),'ring',rw(mul(su(a),y),mul(y,su(a)),'ring','hyp'))
# rw acts on goal, so derive LL with trans of rewrite by rewriting target back.
P=rw(mul(x,su(a)),mul(su(a),x),'ring',rw(mul(y,su(a)),mul(su(a),y),'ring','hyp'))
Fw=have(LL,P,mp(LL,use('mul_le_cancel_pos',x,y,a),'hyp'))
Bw=mp(le(su(a),su(a)),mp(R,use('mul_le_mul',su(a),su(a),x,y),use('le_refl',su(a))),'hyp') # order of premises adjust
Bw=mp(R,mp(le(su(a),su(a)),use('mul_le_mul',su(a),su(a),x,y),use('le_refl',su(a))),'hyp')
save('mulle',[a,x,y],['iff',L,R],both(intro(Fw),intro(Bw)))
# self ≤ multiplication by positive finite scalar; explicit additive difference.
save('selfmul',[a,x],le(x,mul(x,su(a))),witness(mul(x,a),'ring'))
# additive cancellation, <= and eq combined in one exact Nat theorem.
# direct primitive matched a+x=a+y via ring reordering on right factor
save('addcancel',[a,x,y],['iff',eq(add(a,x),add(a,y)),eq(x,y)],both(intro(mp(eq(add(a,x),add(a,y)),use('add_left_cancel',x,y,a),'hyp')),intro(congr(z,add(a,z),x,y,'hyp'))))
Path('enat-concrete-next/auto/proposals.json').write_text(json.dumps(rows,indent=2)+'\n');print(rows)
