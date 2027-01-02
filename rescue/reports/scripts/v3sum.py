import re
s=0;n=0
for l in open('/home/claude/r3/tracks/v3/count3.txt'):
    m=re.search(r'value (\S+)',l)
    if m: s+=float(m.group(1)); n+=1
print(n,'nodes, sum x 8 = %.4e'%(8*s))
