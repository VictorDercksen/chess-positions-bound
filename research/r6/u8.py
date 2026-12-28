import sys; sys.set_int_max_str_digits(0)
sig=[int(x) for x in open(sys.argv[1]).read().split('\n')[1].split()]
B=(1<<176)-1
with open('u8.txt','w') as f:
    for x in open('/home/claude/r3/tracks/lean5/vals/top.txt').read().split():
        x=int(x); f.write(' '.join(str(-((-((x>>(1408*n))&B))>>sig[n])) for n in range(31))+'\n')
