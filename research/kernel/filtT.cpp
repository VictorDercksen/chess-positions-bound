#include "board.hpp"
int main(int argc,char**argv){int M=argc>1?atoi(argv[1]):6; Local L(M); Flow F(L); map<array<int,12>,bool> memo; long unk=0,calls=0; auto t0=clock();
 string b,t,c,e;Pos q;while(cin>>b>>t>>c>>e){parse(b,t,q); if(!invOK(q)){puts("0");continue;}
  array<int,12> k;for(int i=0;i<8;i++)k[i]=q.word[i];k[8]=q.m[0];k[9]=q.d[0];k[10]=q.m[1];k[11]=q.d[1]; auto it=memo.find(k); bool r;
  if(it!=memo.end())r=it->second; else{ calls++; int cb=q.d[0]+q.m[0],cw=q.d[1]+q.m[1]; Cost R{(int8_t)q.m[0],(int8_t)min(cb,M),(int8_t)q.m[1],(int8_t)min(cw,M)};
   r=F.feasible(q.word,R,1)||F.feasible(q.word,R,2); if(!r&&max(cw,cb)>2)r=F.feasible(q.word,R,3); if(!r&&max(cw,cb)>3)r=F.feasible(q.word,R,M); if(!r&&max(cw,cb)>M){r=true;unk++;}
   memo[k]=r;}
  puts(r?"1":"0");}
 fprintf(stderr,"classes %ld unknown %ld time %.1f\n",calls,unk,(clock()-t0)/1e6);}
