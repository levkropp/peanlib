from pathlib import Path
import sys
f=Path(sys.argv[1]);s=f.read_text(encoding="utf-8")
start=s.index('for i in post:\n    parent,mode,l,r,ctx=B[i]')
end=s.index('if HF is None',start)
s=s[:start]+'''memo_refs={};marks={}
for i in post:
    parent,mode,l,r,ctx=B[i];l,r=int(l),int(r);cs=children[i]
    assert all(post.index(j)<post.index(i) for j in cs)
    assert D[i][0]==mode
    result=int(D[i][1])
    cv(l)
    if mode=="T":
        cv(result)
        found=[m for m in K[i] if m[0] in ("type-node","type-cache") and list(map(int,m[1:]))==[l,result]]
        assert found,(i,K[i])
        marks[i]=found[-1][0]
    else:
        assert result==1
        cv(r)
    if mode=="A":
        arg,actual,domain=P[i];assert (arg,domain)==(l,r)
        cv(actual)
        assert len(cs)==(1 if actual==domain else 2)
        assert B[cs[0]][1:3]==["T",str(l)] and D[cs[0]]==["T",str(actual)]
        if actual!=domain:assert B[cs[1]][1:4]==["E",str(actual),str(domain)]
        marks[i]="argument"
    elif mode=="E":
        if l==r:
            assert not cs and K[i][-1]==["id",str(l),str(r)]
            marks[i]="identity"
        elif i in H:
            assert not cs and tuple(sorted([l,r]))==tuple(sorted(H[i]))
            old=[j for j in post[:post.index(i)] if M.get(j) and tuple(sorted(M[j]))==tuple(sorted([l,r]))]
            assert old,(i,H[i])
            memo_refs[i]=old[-1];marks[i]="memo"
        else:
            assert len(cs)==1 and B[cs[0]][1:4]==["C",str(l),str(r)]
            marks[i]="core"
    elif mode=="C":
        assert K[i] and K[i][-1][0] in ("app","lazy","reduce","quick")
        marks[i]=K[i][-1][0]
'''+s[end:]
s=s.replace('return f"⟨{i},{parent},.{mode},{l},{r},{z},{actual},{nats(children[i])}⟩"','ref="none" if i not in memo_refs else f"some {memo_refs[i]}"\n    return f"⟨{i},{parent},.{mode},{l},{r},{z},{actual},{nats(children[i])},{json.dumps(marks[i])},{ref}⟩"')
f.write_text(s,encoding="utf-8")
