import pathlib,json
w=pathlib.Path('zmod-unit-next/auto');id='divext_auto_8023228f2c6e6f69';S='Replay_'+id+'.exportedNegative';source='ZMod.prime_ne_zero';alias='zunit_auto_zmod_prime_ne_zero'
t='∀ (p q:Nat) [hp:Fact (znatPrime p)] [hq:Fact (znatPrime q)], p≠q→zcast p q≠zzero p'
rs=[dict(source=source,id=id,alias=alias,normalizedType=t,rawDeps=['propext','Quot.sound'],theorem=f'theorem {alias} : {t} := by\n  intro p q hp hq h\n  exact zmodPrimeNeZeroCF {S} p q hp.out hq.out h')]
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
