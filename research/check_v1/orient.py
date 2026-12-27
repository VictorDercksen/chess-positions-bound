from collections import Counter
C=Counter()
n=lambda s:'abcdefgh'[s%8]+str(s//8+1)
for l in open('finals.txt'):
    b=l[:64];C[(n(b.index('K')),n(b.index('k')))]+=1
print(len(C),'ordered king pairs');print([x for x in C if x[0][1]=='8' or x[1][1]=='1'][:20])
