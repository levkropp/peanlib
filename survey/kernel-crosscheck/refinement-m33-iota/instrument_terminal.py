from pathlib import Path
import sys
f=Path(sys.argv[1])/"engines/slean-kernel/src/nbe/conv.rs"
s=f.read_text(encoding="utf-8")
for mark in ["quick-reduced","lazy","app"]:
    old=f'super::trace23::mark("{mark}",t_n,s_n);'
    assert s.count(old)==1
    s=s.replace(old,f'self.m30_val(t_n);self.m30_val(s_n);\n            {old}')
f.write_text(s,encoding="utf-8")