s=open('mc.cpp').read()
i=s.index(" double s1=0"); j=s.index("  int cd[64]={0}")
s=s[:i]+''' string b_,t_,c_,e_;while(cin>>b_>>t_>>c_>>e_){if(c_!="-"||e_!="-")continue;bool wt=t_=="w";char B[64];memset(B,'.',64);int y=7,x=0,km=0,kd=0,a=0,b=0,m=0,d=0;for(char ch:b_){if(ch=='/'){y--;x=0;continue;}if(isdigit(ch)){x+=ch-'0';continue;}int yy=wt?7-y:y;bool M=(isupper(ch)!=0)!=wt;char l=tolower(ch);int s=x*8+yy;if(l=='k'){B[s]=M?'K':'k';(M?km:kd)=s;}else if(l=='p'){B[s]=M?'P':'p';(M?a:b)++;}else{B[s]=M?'M':'D';(M?m:d)++;}x++;}
  int fm=km>>3,rm=km&7,fd=kd>>3,rd=kd&7;auto at=[&](int x,int y)->char{return x<0||y<0||x>7||y>7?0:B[x*8+y];};int fc=0;for(int x=0;x<8;x++){int u=0;for(int y=0;y<8;y++){char h=B[x*8+y];if(h=='P')u++;else if(h=='p'){if(u)u--,fc++;}}}
  int cap=40+fc-(2+a+b+m+d)-a-b;
'''+s[j:]
i=s.index("  double z=2*exp(lw)"); s=s[:i]+'  printf("%.17g %.17g %.6g %d %d %d\\n",tb,te,X,vm[0]+vm[1],vd[0]+vd[1],pc);}}\n'
open('mcf.cpp','w').write(s)
