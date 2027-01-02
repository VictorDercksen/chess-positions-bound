import subprocess,sys
p=subprocess.Popen(['/home/claude/sf/sfbin'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def w(c):p.stdin.write(c+'\n')
w('setoption name Hash value 256');w('isready')
while 'readyok' not in p.stdout.readline():pass
N=int(sys.argv[1])
for l in sys.stdin:
    l=l.strip();w('ucinewgame');w(f'position fen {l} 0 1');w(f'go nodes {N}');s=None
    while True:
        o=p.stdout.readline().split()
        if not o: 
            if p.poll() is not None: print(l,'CRASH');sys.exit()
            continue
        if o[0]=='bestmove':break
        if 'score' in o and 'upperbound' not in o and 'lowerbound' not in o:i=o.index('score');s=(o[i+1],int(o[i+2]),o[2])
    print(l,'|',*(s or ('none',)),flush=True)
