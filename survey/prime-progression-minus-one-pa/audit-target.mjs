import fs from 'node:fs'
import {read as artifactRead} from '../../tools/environment.mjs'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {v,vars,lower,all,every,ex,imp,impl,conj,mul,lt,and} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {modEq as M} from '../../tools/graphs.mjs'
const [a,b,n,p]=vars('a b n p')
const fs9=[3,4,6].flatMap(m=>{
 const R=m-1, r=x=>M(m,x,R)
 return [every([a,b],imp(r(mul(a,b)),either(r(a),r(b)))),all(n,imp(r(n),ex(p,conj(Pr(p),dvd(p,n),r(p))))),all(n,ex(p,conj(lt(n,p),Pr(p),r(p))))]
})
const expected=lower(conj(...fs9))
const dir='survey/prime-progression-minus-one-pa/checked/'
const task=JSON.parse(fs.readFileSync(dir+'task.json','utf8')),proof=JSON.parse(artifactRead(dir+'proof.json')),receipt=JSON.parse(fs.readFileSync(dir+'evidence.json','utf8'))
assert.deepEqual(task,['pa',expected,'?']);assert.equal(proof[0],'pa');assert.deepEqual(proof[1],expected)
assert.equal(receipt.theory,'pa');assert.equal(receipt.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a')
assert.deepEqual(receipt.zeroAxiomDeclarations,['Replay.exportedNegative','Replay.exported','Replay.verified','Replay.paProof','Replay.paSound','Replay.paConsistent'])
for(const [role,file] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(createHash('sha256').update(Buffer.from(artifactRead(dir+file))).digest('hex'),receipt.sha256[role])
console.log('PASS nine exact first-order PA formulas and six zero-axiom replay declarations; task/proof/replay hash match')

