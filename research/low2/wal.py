import re
def conv(t):
    t=re.sub(r"\bcells (o'?|u|v|w|p|o1|o2|d\.v|o\.v)\b(?!')",r"cw wl \1",t); t=re.sub(r"\bcells (o')",r"cw wl \1",t)
    t=re.sub(r"\bmen (\w+'?|\([^()]*\)) \(cw wl ([\w.']+)\) ≤ c\b",r"men \1 (cw wl \2) ≤ cap wl c \2",t)
    t=re.sub(r"\bsd (o'?) (o'?|p)\b",r"sdw wl \1 \2",t); t=re.sub(r"\bov (o'?) (o'?|p)\b",r"ovw wl \1 \2",t)
    t=t.replace("sdw wl o o''","sdw wl o o'")
    t=re.sub(r"\borg (o'?)(?=[\s),])",r"Og wl \1",t)
    t=t.replace("nodup_cells","nodup_cw").replace("adjOK","adjW").replace("mem_sd","mem_sdw").replace("mem_ov","mem_ovw").replace("cg_sd","cg_sdw").replace("men_next","men_nextW").replace("Re.swap","Re.swapW")
    t=re.sub(r"\badjW (o'?|p) (o'?|p)\b",r"adjW wl \1 \2",t); t=t.replace("adjW wl o o''","adjW wl o o'")
    t=re.sub(r"\bEnv P T A c m\b","Env wl P T A c m",t)
    return t
def seg(s,a,b): i=s.index(a); return s[i:(s.index(b,i) if b else len(s))]
def rep(t,L):
    for x in L:
        a,b=x[0],x[1]; n=x[2] if len(x)>2 else 1
        assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
    return t
