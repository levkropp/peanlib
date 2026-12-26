import Peanis.Sharing
namespace FirstOriginalData
set_option maxRecDepth 65536
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
bot
imp 4 5
= 1 3
imp 7 5
imp 6 8
all 9
all 10"
def certificate : Peanis.Proof :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
hyp
v n2
* 6 1
= 7 3
= 1 0
refl 1
law 10
subst 9 1 3 5 11
mul0 0
law 13
subst 8 3 1 12 14
mp 4 5 15
intro 16
intro 17
gen 18
gen 19"
end FirstOriginalData
