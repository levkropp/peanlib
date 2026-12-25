"""Exact source/task pins; candidate proof hashes are provenance, not authorization."""
import hashlib,subprocess,sys
from pathlib import Path
packet=Path(sys.argv[1]); peanis=Path(sys.argv[2])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pin(path,h):
 assert sha(packet/path)==h,(path,sha(packet/path),h)
 print('pinned',path,h)
for f,h in [
 ('TargetExtract.lean','4833c12f35fe9aea65fde690018ff14e14535dd8f68128722d9a9639c50f80db'),
 ('task.json','f3092fd8da7e2fd72f22c50e50510bf027d5e7c1add85612f1c9882ac3e37027'),
 ('authorized-form.json','85174cfa30fd5884740b2d519b2f2608ae91203f9da5766b301c2de8cc56f2aa'),
 ('authorized-target.txt','5c31def836af2ae1a191155388a98c2d0d14b46534563cda70bf3c08d83bb8f7'),
 ('AuthorizedCarryTarget.lean','c55be795563a4577495fc7bda7692569cdc80fa19beb9e22f8c94679eee52413'),
 ('TaskModel.lean','03a4434c8e36098e382478fd31d01fb145ec8413ff797b196e70cad0cdb7b003'),
 ('target_gate.rs','61cf008bda32aae3573c4633d1de888575d10e3f7283523c6c0b43ecf3267d5d'),
 ]:pin(f,h)
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=peanis).decode().strip()=='eeb77c79c5cb80abfa709301af9cc02f0c346081'
for f,h in [
 ('Peanis/Notation.lean','f73607b6907fd0de3797d8b75e033a1cfec1af24'),
 ('Peanis/Analysis.lean','cebad73ed6ef9d8a386bc17e77a75e93e7bda1bd'),
 ('Peanis/Syntax.lean','0d9dd5338b799867b56c3e4ce9b78d58898db565'),
 ('Peanis/Kernel.lean','80fca05fc2549f36a16b7767a2b9c17e237352b0'),
 ('Peanis/Protocol.lean','bb35e4f51fd5a1b7ae73b48ea49aeccc78057d70'),
 ('Peanis/Export.lean','9706acbb08a8bc6df1afb15531a0c2d95c8bf33b'),
 ('Peanis/Sharing.lean','1a66bb18b08285cbf2cecbb3a0a50964024b7ce0'),
 ('Main.lean','16a93d4e90f0c328383ea74bd150447767c45cf4')
]:
 actual=subprocess.check_output(['git','hash-object',f],cwd=peanis).decode().strip()
 assert actual==h,(f,actual,h);print('pinned Peanis',f,h)
s=(packet/'target_gate.rs').read_text('utf-8-sig')
compact=''.join(s.split())
for w in [
 'constTARGET:&[u8]=include_bytes!("authorized-target.txt");',
 'constTASK:&[u8]=include_bytes!("task.json");',
 'let target=parse_part(TARGET,"M13-TARGET-1","T")?;',
 'let cert=parse_part(untrusted,"M13-CERT-1","P")?;',
 'let offset=target.rows.len();',
 'if fi>=i||ai>=i',
 'let f=f.checked_add(offset)',
 'let a=a.checked_add(offset)',
 'writeln!(&mutout,"T{}",target.root)',
 'writeln!(&mutout,"P{p}")',
 'io::stdout().lock().write_all(out.as_bytes())'
]:
 assert ''.join(w.split()) in compact,w
print('exact fixed target/source, proof-only grammar, canonical offset and stdout binding recognized')
print('Candidate proof SHA is provenance only; never consulted by gate:')
for f in ['draft.json','proof.json','untrusted-certificate.txt','UncompiledReplay.lean.txt']:
 print(f,sha(packet/f))

