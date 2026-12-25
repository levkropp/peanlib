import fs from 'node:fs'
import {reportReplay,serialize} from '../peanlib-public/tools/records.mjs'
const [id,t,p,r,s,v,a,o]=process.argv.slice(2)
const txt=path=>fs.readFileSync(path,'utf8')
fs.writeFileSync(o,serialize(reportReplay(id,txt(t),txt(p),txt(r),txt(s),JSON.parse(txt(v)),txt(a))))
