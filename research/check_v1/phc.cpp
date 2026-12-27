// Phase C, own check: for every used configuration, both sides, every table row
#include "mv.hpp"
struct Ctx{u64 C0,box[2],nb[2],kn;int k[2];int A0;vector<u64> W;};
static map<int,int> stat_;
static bool rowOK(const Conf&c,const Ctx&x,int i,const string&key,const Row&r,string&why){int k=x.k[i];string st=key.substr(0,key.size()-2);int g=key.back()-'0';u64 X=r.X;
 u64 blocked=0,known=0,open=0;vector<int> tg;vector<pair<int,int>> fm; // targets; (target, square of the frozen first man)
 blocked|=1ull<<x.k[0]|1ull<<x.k[1];if(i==0)blocked|=x.box[1];else{blocked|=x.nb[0];for(int q=0;q<nr[x.k[0]];q++){const Ray&y=RAY[x.k[0]][RI[x.k[0]][q]];if(c.L[0][q]>=2)blocked|=1ull<<y.s[1];}}
 map<int,u64> seg;for(int q=0;q<nr[k];q++){const Ray&y=RAY[k][RI[k][q]];char s=st[q];if(s=='0'){blocked|=1ull<<y.s[0];if(q==g)blocked|=1ull<<y.s[1];continue;}bool cc=(y.s[0]==0||y.s[0]==7||y.s[0]==56||y.s[0]==63);if(s=='8'&&cc){blocked|=1ull<<y.s[0];continue;}int j=s=='8'?y.n+1:s-'0';u64 sg=0;for(int t=0;t<j-1;t++)sg|=1ull<<y.s[t];seg[y.s[0]]=sg;known|=sg;tg.push_back(y.s[0]);if(s!='8')fm.push_back({y.s[0],y.s[j-1]});}
 if((int)tg.size()!=r.u){why="u="+to_string(r.u)+" but "+to_string(tg.size())+" empty squares";return false;}
 if(X&(blocked|x.C0|known)){why="X overlaps blocked, C0 or known empty squares "+nms(X&(blocked|x.C0|known));return false;}
 if(blocked&known){why="blocked and known";return false;}
 int m=x.A0-1;string last;int acc=r.u1?r.acc:11;
 function<bool(int,u64,int)> go=[&](int filled,u64 clr,int restr)->bool{ // filled mask over tg
  u64 bl=blocked,op=0,kn=0;for(size_t t=0;t<tg.size();t++)if(filled>>t&1){bl|=1ull<<tg[t];kn|=seg[tg[t]]&~(1ull<<tg[t]);}else{op|=seg[tg[t]];kn|=seg[tg[t]];}
  bool ch=true;while(ch){ch=false;for(int s=0;s<64;s++)if((X&~clr)>>s&1){bool fr=false;for(auto&f:fm)if(f.second==s)for(size_t t=0;t<tg.size();t++)if(tg[t]==f.first&&!(filled>>t&1))fr=true;if(fr)continue;bool all=true;for(int kd=1;kd<=4&&all;kd++){Tree T;u64 free=(x.C0|kn|clr)&~bl;tree(s,kd,free,op|(kd==4?x.kn:0),x.C0,T);bool ok=false;for(int e=0;e<64&&!ok;e++)if((x.C0>>e&1)&&T.d[e]<999&&room(x.C0,T.p[e],e,x.W,m))ok=true;if(!ok)all=false;}if(all){clr|=1ull<<s;ch=true;}}}
  if(filled==(1<<tg.size())-1){if(clr!=X){last="not cleared "+nms(X&~clr);return false;}return true;}
  for(size_t t=0;t<tg.size();t++)if(!(filled>>t&1)){int K=0;for(int kd:{1,2,4}){Tree T;u64 free=(x.C0|kn|clr)&~bl;
      // reverse walk from the target to C0; the first stop squares: knights must not stop on knight squares of the other king (target itself is never such a square, checked)
      tree(tg[t],kd,free|1ull<<tg[t],kd==4?KN[x.k[1-i]]:0,x.C0,T);bool ok=false;for(int e=0;e<64&&!ok;e++)if((x.C0>>e&1)&&T.d[e]<999&&room(x.C0,T.p[e],e,x.W,m))ok=true;if(ok)K|=1<<(kd-1);}
     int need=0;if((K&11)!=11){if(r.u1==0||(K&acc)!=acc)continue;need=1;}if(restr+need>r.u1)continue;if(go(filled|1<<t,clr,restr+need))return true;}
  last="fill blocked, filled mask "+to_string(filled);return false;};
 if(go(0,0,0))return true;why=last;return false;}
int main(int ac,char**av){initg();L3::init();load("../lower/classV1.txt");long tot=0,bad=0;for(auto&c:CF)if(isStart(c.a,c.b)){L3::Sys S;vector<int> o;string how;if(!L3::build(c.C0,{4,4,c.A0},S)){L3::TIE=12;if(!L3::build(c.C0,{4,4,c.A0},S)){puts("region");return 1;}L3::TIE=0;}
   Ctx x;x.C0=c.C0;x.A0=c.A0;x.k[0]=c.a;x.k[1]=c.b;x.W=starts(S);x.kn=KN[c.a]|KN[c.b];for(int i=0;i<2;i++){x.box[i]=0;x.nb[i]=NB[x.k[i]];for(int q=0;q<nr[x.k[i]];q++){const Ray&y=RAY[x.k[i]][RI[x.k[i]][q]];for(int t=0;t<c.L[i][q];t++)x.box[i]|=1ull<<y.s[t];}}
   bool geo=!(x.box[0]&x.box[1])&&!(x.box[0]&x.nb[1])&&!(x.box[1]&x.nb[0])&&!(c.C0&(x.box[0]|x.box[1]|x.nb[0]|x.nb[1]|x.kn|1ull<<c.a|1ull<<c.b))&&!(x.nb[0]&KN[c.b])&&!(x.nb[1]&KN[c.a]);
   long t=0,b=0;for(int i=0;i<2;i++)for(auto&r:c.T[i]){t++;string why;if(!rowOK(c,x,i,r.first,r.second,why)){b++;if(b<=4)printf("  conf %d side %d row %s u %d u1 %d acc %d X %s: %s\n",c.id,i,r.first.c_str(),r.second.u,r.second.u1,r.second.acc,nms(r.second.X).c_str(),why.c_str());}}
   tot+=t;bad+=b;printf("conf %d geometry %d start windows %zu rows %ld bad %ld\n",c.id,geo,x.W.size(),t,b);fflush(stdout);}
 printf("rows %ld bad %ld\n",tot,bad);}
