// Independent read-only appended receipt audit, including packed-only checkout.
import assert from 'node:assert/strict'
import {fileURLToPath} from 'node:url'
import {readBounded,MAX_RAW} from './compressed-proof-codec.mjs'
import {auditAppend} from './stage-new-artifact-storage.mjs'
assert.equal(process.argv.length,7,'usage: node tools/audit-new-artifact-storage.mjs PLAN PLAN_SHA256 BEFORE_MANIFEST BEFORE_SHA256 STAGE_REPORT')
const [plan,planSHA,before,beforeSHA,report]=process.argv.slice(2)
console.log(JSON.stringify(auditAppend(fileURLToPath(new URL('../',import.meta.url)),readBounded(plan,MAX_RAW),planSHA,readBounded(before,MAX_RAW),beforeSHA,JSON.parse(readBounded(report,MAX_RAW))),null,2))
