// Exact object-language PA Law (not just native projection).
import '../../peanlib-release-cloud/tools/proofs.mjs'
import '../../peanlib-release-cloud/survey/nat-coprime-list-product-exact/helpers.mjs'
import {request} from '../../peanlib-release-cloud/tools/calculus.mjs'
import {writeFileSync} from 'node:fs'
writeFileSync('coprime-law-plan.json',JSON.stringify(request('scope_cop_list_final'))+'\n')
