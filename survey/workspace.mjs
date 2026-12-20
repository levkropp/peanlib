import assert from 'node:assert/strict'
import {resolve,join,delimiter} from 'node:path'
import {existsSync,realpathSync} from 'node:fs'
import {git,run} from '../tools/environment.mjs'
import {revision} from './catalog.mjs'

export function checkout(){
  assert.ok(process.env.MATHLIB_ROOT,'Set MATHLIB_ROOT to the pinned Mathlib checkout')
  const root=realpathSync(resolve(process.env.MATHLIB_ROOT))
  assert.equal(git(root,'rev-parse','HEAD'),revision)
  assert.equal(git(root,'status','--porcelain','--untracked-files=no'),'','Modified Mathlib sources')
  return root
}

export function environment(root,inherit){
  const cwd=process.env.MATHLIB_WORKSPACE?resolve(process.env.MATHLIB_WORKSPACE):root
  const fromLake=inherit?process.env.LEAN_PATH:
    run('lake',['env','node','-p','process.env.LEAN_PATH'],{cwd}).trim().split('\n').at(-1)
  assert.ok(fromLake&&fromLake!=='undefined','Use --lean-path inside a working Lake environment')
  const paths=fromLake.split(delimiter).filter(Boolean).map(p=>resolve(inherit?process.cwd():cwd,p))
  const lib=realpathSync(join(root,'.lake','build','lib','lean'))
  const first=paths.find(p=>existsSync(join(p,'Mathlib.olean')))
  assert.ok(first,'Build Mathlib including import Mathlib and the .ilean data')
  assert.equal(realpathSync(first),lib,'A different Mathlib precedes the pinned checkout')
  return {...process.env,LEAN_PATH:[lib,...paths.filter(p=>p!==first)].join(delimiter),LEAN_SRC_PATH:''}
}
