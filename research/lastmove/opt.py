import subprocess,sys
def f(a,n):
    import re
    s=subprocess.run(['./est']+['%.4f'%x for x in a],input=D[n],capture_output=True,text=True).stdout
    return float(re.search(r'size ([\d.]+)',s).group(1))
L=open('surv_L1.txt').read().splitlines();D={0:'\n'.join(L[::8])+'\n'}
a=[.6,.6,.85,.6,.6,.85];b=f(a,0);st=.05
while st>.006:
    imp=False
    for i in range(6):
        for s in(st,-st):
            x=a[:];x[i]+=s
            if not .3<x[i]<=1:continue
            y=f(x,0)
            if y<b-1e-5:a,b=x,y;imp=True;break
    if not imp:st/=2
print(a,b)
