# variants with fewer symbols on the four squares at a knight's distance
import sys
src=open('research/low2/count2.py').read()
src=src[:src.index("z=sorted")]
for nm,c2,c7 in (('full',None,None),('no bishops',"[None]+X(0)+O(1)","[None]+X(1)+O(0)"),('own X, own B',"[None]+X(0)+B(0)","[None]+X(1)+B(1)"),('own X',"[None]+X(0)","[None]+X(1)"),('own X, hostile B',"[None]+X(0)+B(1)","[None]+X(1)+B(0)")):
    s=src
    if c2: s=s.replace("return [None]+X(0)+B(0)+O(1)+B(1)","return "+c2).replace("return [None]+X(1)+B(1)+O(0)+B(0)","return "+c7)
    print('==',nm); exec(s,{}); print()
