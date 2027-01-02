import subprocess,sys
class E:
    def __init__(s,th=1,h=512,mpv=1):
        s.p=subprocess.Popen(['/home/claude/ref/ffish/src/stockfish'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
        for c in ('setoption name UCI_Variant value gardner','setoption name Use NNUE value false',f'setoption name Threads value {th}',f'setoption name Hash value {h}',f'setoption name MultiPV value {mpv}','isready'):s.w(c)
        s.r('readyok')
    def w(s,c):s.p.stdin.write(c+'\n')
    def r(s,k):
        o=[]
        while True:
            l=s.p.stdout.readline()
            if not l:raise SystemExit('engine died '+''.join(o[-5:]))
            o.append(l)
            if l.startswith(k):return o
    def go(s,fen,ms):
        s.w(f'position fen {fen} - - 0 1');s.w(f'go movetime {ms}');o=s.r('bestmove');d={}
        for l in o:
            t=l.split()
            if 'multipv' in t and 'pv' in t:d[int(t[t.index('multipv')+1])]=(t[t.index('score')+1],int(t[t.index('score')+2]),int(t[t.index('depth')+1]),t[t.index('pv')+1:][:8])
        return d
if __name__=='__main__':
    e=E(mpv=int(sys.argv[2]))
    for l in sys.stdin:
        l=l.strip();print(l)
        for k,v in e.go(l,int(sys.argv[1])).items():print('  ',k,v[0],v[1],'d',v[2],' '.join(v[3]))
