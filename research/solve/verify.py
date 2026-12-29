# Independent check of the certificates with python-chess (no shared code with mate.cpp)
import chess,sys
sys.setrecursionlimit(10000)
def toks(s): return s.replace('(',' ( ').replace(')',' ) ').split()
def parse(t,i):
    if t[i]=='#': return '#',i+1
    assert t[i]=='('
    if t[i+1]=='m': x,j=parse(t,i+3); assert t[j]==')'; return ('m',t[i+2],x),j+1
    d={}; j=i+2
    while t[j]!=')': x,k=parse(t,j+1); d[t[j]]=x; j=k
    return ('r',d),j+1
cnt=0
def check(b,c):
    global cnt; cnt+=1
    if c=='#': return b.is_checkmate()
    if c[0]=='m':
        m=chess.Move.from_uci(c[1])
        if m not in b.legal_moves: return False
        b.push(m); r=check(b,c[2]); b.pop(); return r
    ms=list(b.legal_moves)
    if not ms or {m.uci() for m in ms}!=set(c[1]): return False
    for m in ms:
        b.push(m); r=check(b,c[1][m.uci()]); b.pop()
        if not r: return False
    return True
ok=bad=0
for l in open(sys.argv[1]):
    f,res,k,c=l.rstrip('\n').split('\t'); b=chess.Board(f+' 0 1')
    t,_=parse(toks(c),0)
    if check(b,t) and (t=='#' or (t[0]=='m')==(res=='W')): ok+=1
    else: bad+=1; print('BAD',f,res,k)
print('ok',ok,'bad',bad,'nodes checked',cnt)
