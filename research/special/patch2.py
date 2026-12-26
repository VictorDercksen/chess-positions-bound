s=open('v.cpp').read()
# after column at distance i: close diagonals if i>=LD, horizontal if i>=LH ; merging states
s=s.replace("t=t2;}","""t=S(); for(int q=0;q<8;q++){int q2=q; if(i>=LD)q2&=~5; if(i>=LH)q2&=~2; for(int x=0;x<2;x++)if(!t2[q][x].empty())add(t[q2][x],t2[q][x],1,0,0,0,0);} }""")
s=s.replace("typedef array<array<array<bool,6>,8>,8> Mask;","int LD=9,LH=9;\ntypedef array<array<array<bool,6>,8>,8> Mask;")
s=s.replace("string md=argv[1];","string md=argv[1]; if(getenv(\"LD\"))LD=atoi(getenv(\"LD\")); if(getenv(\"LH\"))LH=atoi(getenv(\"LH\"));")
s=s.replace("int st=2|(r+1<=7?4:0)|(r>=1?1:0);","int st=(LH>0?2:0)|(LD>0&&r+1<=7?4:0)|(LD>0&&r>=1?1:0);")
open('v2.cpp','w').write(s)
