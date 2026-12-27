// independent count of V0 by direct summation over special squares. States: per side truncated needs.
#include <cstdio>
#include <map>
#include <unordered_map>
#include <vector>
#include <string>
#include <algorithm>
using namespace std; typedef unsigned __int128 U; typedef unsigned long long u64;
string str(U x){ if(!x) return "0"; string s; while(x){s+=char('0'+(int)(x%10));x/=10;} reverse(s.begin(),s.end()); return s;}
// state: per colour c: q<=1,r<=2,n<=2, d<=3,l<=3, t = number of Q,R,N
struct S{int q[2],r[2],n[2],d[2],l[2],t[2];};
u64 key(const S&s){u64 k=0; for(int c=0;c<2;c++) k=k*2+s.q[c],k=k*3+s.r[c],k=k*3+s.n[c],k=k*8+s.d[c],k=k*8+s.l[c],k=k*32+s.t[c]; return k;}
S unkey(u64 k){S s; for(int c=1;c>=0;c--){s.t[c]=k%32;k/=32;s.l[c]=k%8;k/=8;s.d[c]=k%8;k/=8;s.n[c]=k%3;k/=3;s.r[c]=k%3;k/=3;s.q[c]=k%2;k/=2;} return s;}
typedef unordered_map<u64,U> M;
bool okb(const S&s){return s.d[0]+s.d[1]<=4&&s.l[0]+s.l[1]<=4&&s.d[0]<=3&&s.d[1]<=3&&s.l[0]<=3&&s.l[1]<=3;} // each side needs >=1 of each
S add(S a,const S&b){for(int c=0;c<2;c++){a.q[c]=min(1,a.q[c]+b.q[c]);a.r[c]=min(2,a.r[c]+b.r[c]);a.n[c]=min(2,a.n[c]+b.n[c]);a.d[c]+=b.d[c];a.l[c]+=b.l[c];a.t[c]+=b.t[c];}return a;}
enum{Q,R,N,B};
S one(int c,int k,bool dark){S s={}; if(k==B){ (dark?s.d:s.l)[c]=1;} else {s.t[c]=1; if(k==Q)s.q[c]=1; if(k==R)s.r[c]=1; if(k==N)s.n[c]=1;} return s;}
bool dk(int sq){return ((sq&7)+(sq>>3))%2==0;}
int sq(const char*p){return (p[0]-'a')+8*(p[1]-'1');}
M mul(const M&a,const M&b){ if(a.size()<b.size()) return mul(b,a); M o; vector<pair<S,U>> bv; for(auto&x:b)bv.push_back({unkey(x.first),x.second});
 for(auto&x:a){S s=unkey(x.first); for(auto&y:bv){S t=add(s,y.first); if(okb(t)) o[key(t)]+=x.second*y.second;}} return o;}
U C[70][70]; U W[20][2][3][3];
int main(){
 for(int i=0;i<70;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<=i-1?C[i-1][j]:0);}
 U f[20];f[0]=1;for(int i=1;i<20;i++)f[i]=f[i-1]*i;
 for(int t=0;t<20;t++)for(int a=0;a<2;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){U s=0;for(int i=a;i<=t;i++)for(int j=b;i+j<=t;j++){int k=t-i-j; if(k>=c) s+=f[t]/f[i]/f[j]/f[k];}W[t][a][b][c]=s;}
 // specials, per king: pairs (neighbour, behind)
 vector<vector<bool>> used; bool us[64]={}; us[0]=us[56]=true;
 M spec; spec[key(S{})]=1;
 for(int side=0;side<2;side++){
  const char* nb[2][3]={{"b1","a2","b2"},{"b8","a7","b7"}}; const char* bh[2][3]={{"c1","a3","c3"},{"c8","a6","c6"}}; const char*kn[2][2]={{"b3","c2"},{"b6","c7"}};
  M st[2]; st[0][key(S{})]=1;
  for(int i=0;i<3;i++){ int n=sq(nb[side][i]),b=sq(bh[side][i]); us[n]=us[b]=true; M nw[2];
    for(int fl=0;fl<2;fl++)for(auto&x:st[fl]){S s=unkey(x.first);
     for(int c=0;c<2;c++)for(int k=0;k<4;k++){ bool diag=(i==2);
       if(c!=side){ bool atk = (k==Q)||(k==R&&!diag)||(k==B&&diag); if(atk)continue; }
       S s1=add(s,one(c,k,dk(n))); 
       for(int bc=0;bc<2;bc++)for(int bk=0;bk<4;bk++){S s2=add(s1,one(bc,bk,dk(b))); if(okb(s2)) nw[fl][key(s2)]+=x.second;}
       bool line=(c==side)&&(k==Q||(k==R&&!diag)||(k==B&&diag));
       if(okb(s1)) nw[fl|line][key(s1)]+=x.second;
     }}
    st[0]=nw[0];st[1]=nw[1]; }
  M cur=st[1];
  for(int i=0;i<2;i++){int n=sq(kn[side][i]);us[n]=true;M o; for(auto&x:cur){S s=unkey(x.first);o[x.first]+=x.second;for(int c=0;c<2;c++)for(int k=0;k<4;k++){if(k==N&&c!=side)continue;S t=add(s,one(c,k,dk(n)));if(okb(t))o[key(t)]+=x.second;}}cur=o;}
  spec=mul(spec,cur); fprintf(stderr,"spec %zu\n",spec.size());
 }
 M win; win[key(S{})]=1; { // window 6 dark 6 light
  for(int j=0;j<12;j++){M o=win;for(auto&x:win){S s=unkey(x.first);int m=0;for(int c=0;c<2;c++)m+=s.d[c]+s.l[c]+s.t[c];if(m>=5)continue;for(int c=0;c<2;c++)for(int k=0;k<4;k++){S t=add(s,one(c,k,j&1));if(t.d[0]+t.d[1]<=3&&t.l[0]+t.l[1]<=3)o[key(t)]+=x.second;}}win=o;}
 }
 fprintf(stderr,"win %zu\n",win.size());
 int D=0,L=0; for(int i=0;i<64;i++)if(!us[i])(dk(i)?D:L)++;
 for(const char*o:{"f","g","h"})for(int r=1;r<=8;r++){string t=string(o)+char('0'+r);if(us[sq(t.c_str())])puts("overlap!");}
 printf("free D %d L %d\n",D,L);
 auto fin=[&](const M&m,int D,int L){U tot=0; static U perw[17]; for(int i=0;i<17;i++)perw[i]=0;
  for(auto&x:m){S s=unkey(x.first); 
   for(int dw=0;s.d[0]+dw<=3;dw++)for(int db=0;s.d[0]+s.d[1]+dw+db<=4;db++){ if(s.d[0]+dw<1||s.d[1]+db<1)continue;
   for(int lw=0;s.l[0]+lw<=3;lw++)for(int lb=0;s.l[0]+s.l[1]+lw+lb<=4;lb++){ if(s.l[0]+lw<1||s.l[1]+lb<1)continue;
    U bw=C[D][dw+db]*C[dw+db][dw]*C[L][lw+lb]*C[lw+lb][lw]; if(!bw)continue; int fr=D+L-dw-db-lw-lb;
    for(int nw=12;nw<=16;nw++){ int a=nw-1-(s.d[0]+dw+s.l[0]+lw+s.t[0]), b=(28-nw)-1-(s.d[1]+db+s.l[1]+lb+s.t[1]); if(a<0||b<0||a+b>fr)continue;
      U v=x.second*bw*C[fr][a+b]*C[a+b][a]*W[a][1-s.q[0]][2-s.r[0]][2-s.n[0]]*W[b][1-s.q[1]][2-s.r[1]][2-s.n[1]]; tot+=v; perw[nw]+=v; }
   }}}
  for(int i=12;i<17;i++)printf(" nw %d: %s\n",i,str(perw[i]).c_str()); return tot;};
 U all=fin(spec,D,L); printf("no window condition: %s\n",str(all*2).c_str());
 M A=mul(spec,win); fprintf(stderr,"A %zu\n",A.size()); U a=fin(A,D-6,L-6);
 M AB=mul(A,win); fprintf(stderr,"AB %zu\n",AB.size()); U ab=fin(AB,D-12,L-12);
 printf("A %s\nAB %s\n",str(a).c_str(),str(ab).c_str());
 U V=2*(2*a-ab); printf("V0 = %s\n",str(V).c_str());
}
