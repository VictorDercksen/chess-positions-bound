// own check of L3 (window system, parking), step 1 (squares S), L4 (exchange) and step 2/3 for the 9 + 1 reserved sets
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <set>
#include <array>
#include <cassert>
using namespace std; typedef unsigned long long B;
#define P(x) __builtin_popcountll(x)
static unsigned char fam[4096][5][5][7]; bool fullfree[5][5][7]; // d,l,o
int ref(int m,bool v,bool h){int o=0;for(int i=0;i<12;i++)if(m>>i&1){int r=i/4,c=i%4;if(v)r=2-r;if(h)c=3-c;o|=1<<(4*r+c);}return o;}
void load(){ memset(fam,0,sizeof fam); static unsigned char bad[4096][5][5][7],seen[4096][5][5][7]; memset(fullfree,1,sizeof fullfree);
 FILE*f=fopen("mywin.txt","r"); char ln[200]; int nl=0; while(fgets(ln,200,f)){int m,q,r,n,d,l,P2,fl;long long T,G;char p01[8],p3[8]; int c=sscanf(ln,"%d %d %d %d %d %d %lld %lld %s %d %s",&m,&q,&r,&n,&d,&l,&T,&G,p01,&P2,p3);nl++; if(d>4||l>4)continue; int o=q+r+n;
  seen[m][d][l][o]=1; if(c<9||T==0){bad[m][d][l][o]=1;continue;} if(p01[0]!='1'||p01[1]!='1'||P2!=15)bad[m][d][l][o]=1; if(m==0&&p3[1]!='1')fullfree[d][l][o]=0; (void)fl;}
 int npass=0; for(int m=0;m<4096;m++)for(int d=0;d<5;d++)for(int l=0;l<5;l++)for(int o=0;d+l+o<=6;o++){ if(d+l+o==0){fam[m][d][l][o]=1;continue;} if(!seen[m][d][l][o]||bad[m][d][l][o])continue; npass++; fam[m][d][l][o]=1;fam[ref(m,1,0)][d][l][o]=1;fam[ref(m,0,1)][l][d][o]=1;fam[ref(m,1,1)][l][d][o]=1;}
 fprintf(stderr,"table lines %d, passing triples of representatives %d\n",nl,npass);
}
B DARK; string nm(int s){return string(1,'a'+s%8)+char('1'+s/8);} int sq(const char*p){return p[0]-'a'+8*(p[1]-'1');}
struct Win{B m;int sqs[12];};// sqs in canonical coords (parity 0)
vector<Win> W;
void mkwins(){ for(int o=0;o<2;o++){int h=o?4:3,w=o?3:4; for(int r0=0;r0+h<=8;r0++)for(int c0=0;c0+w<=8;c0++){Win x;x.m=0;int par=(r0+c0)&1; for(int i=0;i<12;i++){int r=i/4,c=i%4; if(par)c=3-c; int R=o?r0+c:r0+r,C=o?c0+r:c0+c; x.sqs[i]=8*R+C;x.m|=1ULL<<x.sqs[i]; assert((((r+ (i%4))&1)==0)==(((R+C)&1)==0));} W.push_back(x);} } }
int maskof(const Win&w,B R){int m=0;for(int i=0;i<12;i++)if(!(R>>w.sqs[i]&1))m|=1<<i;return m;}
typedef unsigned char Fm[5][5][7];
struct Sys;
// chosen man (already removed from d,l,o) stays on s in T=w\\w2; the rest is split over T\\s and the overlap; for every content of Y=w2\\w. TD,TL without s.
extern int CD,CL,CN;
struct Sys{ vector<int> id; vector<vector<char>> e; vector<char> in; vector<array<array<array<unsigned char,7>,5>,5>> F; B cover; vector<int> pos;};
extern int CD,CL,CN;
// edge test for one X. returns true if for all Y and all chosen classes a split exists
bool okX(const array<array<array<unsigned char,7>,5>,5>&F2,int d,int l,int o,int TD,int TL,int YD,int YL,int OD,int OL){
 for(int yd=0;yd<=YD&&d+yd<=CD;yd++)for(int yl=0;yl<=YL&&l+yl<=CL;yl++)for(int yo=0;yd+yl+yo<=YD+YL&&d+l+o+yd+yl+yo<=CN;yo++){
  for(int ch=0;ch<3;ch++){ int cnt=ch==0?d:ch==1?l:o; if(!cnt)continue; bool f=false;
   for(int ad=0;ad<=min(d,TD)&&!f;ad++)for(int al=0;al<=min(l,TL)&&!f;al++)for(int ao=0;ao<=o&&ad+al+ao<=TD+TL&&!f;ao++){ int rd=d-ad,rl=l-al,ro=o-ao; if((ch==0?rd:ch==1?rl:ro)<1)continue; if(rd>OD||rl>OL||rd+rl+ro>OD+OL)continue; int t=rd+rl+ro+yd+yl+yo; if(t>6)continue; if(F2[rd+yd][rl+yl][ro+yo])f=true;}
   if(!f)return false; }
  if(d+l+o==0){ if(yd+yl+yo>6||!F2[yd][yl][yo])return false; } }
 return true;}
int MODE=0; int CD=4,CL=4,CN=99; // current bounds: dark bishops, light bishops, men still in the region
bool build1(B R,int q,Sys&S){ vector<int> cand; for(size_t i=0;i<W.size();i++)if(P(W[i].m&~R)<=q)cand.push_back(i);
 while(true){ if(cand.empty())return false; int n=cand.size(); S.id=cand; S.pos.assign(W.size(),-1); for(int i=0;i<n;i++)S.pos[cand[i]]=i; S.F.assign(n,{}); 
  for(int i=0;i<n;i++){int m=maskof(W[cand[i]],R); int fd=P(W[cand[i]].m&R&DARK),fl=P(W[cand[i]].m&R&~DARK); for(int d=0;d<=min(CD,fd);d++)for(int l=0;l<=min(CL,fl);l++)for(int o=0;d+l+o<=min(min(6,CN),fd+fl);o++)S.F[i][d][l][o]=fam[m][d][l][o];}
  S.e.assign(n,vector<char>(n,0)); for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&P(W[cand[i]].m&W[cand[j]].m)>=8)S.e[i][j]=1;
  int rm=-1; auto obs=[&](int i){return P(W[cand[i]].m&~R);};
  bool ch=true; while(ch&&rm<0){ch=false; for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(S.e[i][j]){B a=W[cand[i]].m&R,b=W[cand[j]].m&R; B T=a&~b,Y=b&~a,O=a&b; int TD=P(T&DARK),TL=P(T&~DARK),YD=P(Y&DARK),YL=P(Y&~DARK),OD=P(O&DARK),OL=P(O&~DARK);
    for(int d=0;d<5;d++)for(int l=0;l<5;l++)for(int o=0;d+l+o<=6;o++)if(d+l+o>0&&S.F[i][d][l][o]&&!okX(S.F[j],d,l,o,TD,TL,YD,YL,OD,OL)){ch=true;S.F[i][d][l][o]=0;}}
   for(int i=0;i<n;i++){B a=W[cand[i]].m&R; bool lost=(CD&&(a&DARK)&&!S.F[i][1][0][0])||(CL&&(a&~DARK)&&!S.F[i][0][1][0])||!S.F[i][0][0][1]; if(!lost)continue; int w=i; for(int j=0;j<n;j++)if(S.e[i][j]&&obs(j)>obs(w))w=j; if(rm<0||obs(w)>obs(rm))rm=w;}}
  if(rm<0)break; cand.erase(cand.begin()+rm);
 }
 // final certificate: every retained content passes every retained edge (re-verified), nothing else is used
 int n=S.id.size(); for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(S.e[i][j]){B a=W[S.id[i]].m&R,b=W[S.id[j]].m&R; B T=a&~b,Y=b&~a,O=a&b; for(int d=0;d<5;d++)for(int l=0;l<5;l++)for(int o=0;d+l+o<=6;o++)if(S.F[i][d][l][o])assert(okX(S.F[j],d,l,o,P(T&DARK),P(T&~DARK),P(Y&DARK),P(Y&~DARK),P(O&DARK),P(O&~DARK)));}
 return true;}
bool comp(Sys&S,int w0); 
Sys build(B R){ Sys best; best.cover=0; bool have=false; int bc=-1; for(int q=0;q<=4;q++){Sys S; if(!build1(R,q,S))continue; int c=0; for(int w:S.id){comp(S,w);c=max(c,P(S.cover&R));} if(c>bc){bc=c;best=S;have=true;} if(bc==P(R))break;} if(!have){best.id.clear();best.pos.assign(W.size(),-1);} return best;}
// component containing window index w0 (index in W); symmetric edges
bool comp(Sys&S,int w0){ int n=S.id.size(); S.in.assign(n,0);S.cover=0; if(S.pos[w0]<0)return false; vector<int> q={S.pos[w0]};S.in[q[0]]=1; for(size_t k=0;k<q.size();k++){S.cover|=W[S.id[q[k]]].m;for(int j=0;j<n;j++)if(S.e[q[k]][j]&&S.e[j][q[k]]&&!S.in[j]){S.in[j]=1;q.push_back(j);}} return true;}
bool okPark(const array<array<array<unsigned char,7>,5>,5>&F2,int d,int l,int o,int cd,int cl,int TD,int TL,int YD,int YL,int OD,int OL){ // d,l,o without the chosen man; cd,cl = its bishop type
 for(int yd=0;yd<=YD&&d+cd+yd<=CD;yd++)for(int yl=0;yl<=YL&&l+cl+yl<=CL;yl++)for(int yo=0;yd+yl+yo<=YD+YL&&d+l+o+1+yd+yl+yo<=CN;yo++){ bool f=false;
  for(int ad=0;ad<=min(d,TD)&&!f;ad++)for(int al=0;al<=min(l,TL)&&!f;al++)for(int ao=0;ao<=o&&ad+al+ao<=TD+TL&&!f;ao++){int rd=d-ad,rl=l-al,ro=o-ao; if(rd>OD||rl>OL||rd+rl+ro>OD+OL)continue; if(rd+rl+ro+yd+yl+yo>6)continue; if(F2[rd+yd][rl+yl][ro+yo])f=true;}
  if(!f)return false;} return true;}
int widx(const char*a,const char*b){B m=0;int x=sq(a),y=sq(b);for(int r=x/8;r<=y/8;r++)for(int c=x%8;c<=y%8;c++)m|=1ULL<<(8*r+c);for(size_t i=0;i<W.size();i++)if(W[i].m==m)return i;return -1;}
string names(B b){string s;for(int i=0;i<64;i++)if(b>>i&1)s+=nm(i)+" ";return s;}
bool startok(Sys&S,int w,B R){ int p=S.pos[w]; if(p<0||!S.in[p]||(W[w].m&~R))return false; for(int d=0;d<4;d++)for(int l=0;l<4;l++)for(int o=0;d+l+o<=5;o++){ if(!S.F[p][d][l][o])return false; if(d+l+o>0&&!fullfree[d][l][o])return false;} return true;}
bool allparked(const vector<int>&ord,int n){ for(int N=0;N<=n;N++)for(int d=0;d<5;d++)for(int l=0;l<5;l++){int o=N-d-l;if(o<0)continue;int a=d,b=l,c=o;for(int s:ord){if(DARK>>s&1){if(a)a--;else if(c)c--;}else{if(b)b--;else if(c)c--;}}if(a+b+c)return false;}return true;}
// can go from (R,S) to (R\s,S2)?
B CURR;
bool stepok(Sys&S,Sys&S2,int s,const vector<int>&ord,int n){ bool dk=DARK>>s&1; 
 // possible remaining triples after ord
 set<array<int,3>> rem; for(int N=0;N<=n;N++)for(int d=0;d<5;d++)for(int l=0;l<5;l++){int o=N-d-l;if(o<0)continue;int a=d,b=l,c=o;for(int t:ord){if(DARK>>t&1){if(a)a--;else if(c)c--;}else{if(b)b--;else if(c)c--;}}rem.insert({a,b,c});}
 int need[3]={0,0,0};// 0 own-colour bishop,1 other,2 empty
 for(auto&t:rem){int bs=dk?t[0]:t[1]; if(bs)need[0]=1;else if(t[2])need[1]=1;else if(t[0]+t[1])need[2]=1;}
 for(int k=0;k<3;k++)if(need[k]){bool f=false; for(size_t i=0;i<S.id.size()&&!f;i++)if(S.in[i]&&(W[S.id[i]].m>>s&1)){int j=S2.pos[S.id[i]];if(j>=0&&!S2.in[j])j=-1; bool ok=true;
   for(int d=0;d<5&&ok;d++)for(int l=0;l<5&&ok;l++)for(int o=0;d+l+o<=6&&ok;o++)if(S.F[i][d][l][o]){int a=d,b=l,c=o; bool poss=false; for(auto&t:rem){int bs=dk?t[0]:t[1]; int kk=bs?0:t[2]?1:2; if(kk==k&&d<=t[0]&&l<=t[1]&&o<=t[2]){poss=true;break;}} if(!poss)continue;
     if(k==0){if(dk){if(!a)continue;a--;}else{if(!b)continue;b--;}} else if(k==1){if(!c)continue;c--;} 
     if(j>=0&&S2.F[j][a][b][c])continue; if(k==2){ok=false;continue;}
     bool g=false; for(size_t i2=0;i2<S.id.size()&&!g;i2++)if(S.e[i][i2]&&S.in[i2]&&!(W[S.id[i2]].m>>s&1)){int j2=S2.pos[S.id[i2]]; if(j2<0||!S2.in[j2])continue; B A=W[S.id[i]].m&CURR,Bb=W[S.id[i2]].m&CURR; B T=A&~Bb&~(1ULL<<s),Y=Bb&~A,O=A&Bb;
       if(okPark(S2.F[j2],a,b,c,k==0&&dk,k==0&&!dk,P(T&DARK),P(T&~DARK),P(Y&DARK),P(Y&~DARK),P(O&DARK),P(O&~DARK)))g=true;} if(!g)ok=false;} if(ok)f=true;} if(!f)return false;} return true;}
void setcaps(const vector<int>&ord,int s,int n){ vector<int> o=ord; if(s>=0)o.push_back(s); int a0=0,b0=0,t0=0; for(int N=0;N<=n;N++)for(int d=0;d<5;d++)for(int l=0;l<5;l++){int c=N-d-l;if(c<0)continue;int a=d,b=l;for(int t:o){if(DARK>>t&1){if(a)a--;else if(c)c--;}else{if(b)b--;else if(c)c--;}} a0=max(a0,a);b0=max(b0,b);t0=max(t0,a+b+c);} CD=a0;CL=b0;CN=max(1,t0); }
bool park(B R,Sys S,vector<int>&ord,int n,int w0){ if(allparked(ord,n))return true; vector<int> cand; int cx=W[w0].sqs[0]; (void)cx;
 // far squares first (distance from the centre of w0)
 double fr=0,fc=0;for(int i=0;i<12;i++)fr+=W[w0].sqs[i]/8/12.,fc+=W[w0].sqs[i]%8/12.; for(int s=0;s<64;s++)if(R>>s&1)cand.push_back(s);
 int nd=0,nl=0;for(int s:ord)(DARK>>s&1)?nd++:nl++;
 auto key=[&](int s)->double{int x=s%8,y=s/8; int cov=0; for(size_t i=0;i<S.id.size();i++)if(S.in[i]&&(W[S.id[i]].m>>s&1))cov++; switch(MODE){case 0:return y*8+x;case 1:return (7-y)*8+x;case 2:return x*8+y;case 3:return (7-x)*8+y;case 4:return y*8+7-x;case 5:return (7-y)*8+7-x;case 6:return x*8+7-y;case 7:return (7-x)*8+7-y;case 8:return cov;case 9:return (x+y)*8+cov;case 10:return (14-x-y)*8+cov;case 11:return (7+x-y)*8+cov;case 12:return (7-x+y)*8+cov;} return rand()%100;};
 (void)nd;(void)nl;(void)fr;(void)fc; vector<pair<double,int>> kv; for(int c:cand)kv.push_back({key(c),c}); sort(kv.begin(),kv.end()); if(kv.size()>20)kv.resize(20); cand.clear(); for(auto&k:kv)cand.push_back(k.second);
 for(int s:cand){B R2=R&~(1ULL<<s);setcaps(ord,s,n);Sys S2=build(R2);bool ok=false; for(size_t w=0;w<W.size()&&!ok;w++)if(!(W[w].m&~R2)||true){ if(!comp(S2,w))continue; if((S2.cover&R2)==R2&&(CURR=R,setcaps(ord,-1,n),stepok(S,S2,s,ord,n)))ok=true;} if(!ok)continue; ord.push_back(s); if(park(R2,S2,ord,n,w0))return true; return false; /* greedy, no backtracking */ }
 return false;}
struct Cfg{const char*name;B R0;/*free squares*/B res;int i,j;};
const int KNSQ[4]={17,10,41,50}; B KS;
int main(int ac,char**av){ for(int i=0;i<64;i++)if((i%8+i/8)%2==0)DARK|=1ULL<<i; for(int s:KNSQ)KS|=1ULL<<s; load();mkwins();
 int bad=0; for(int d=0;d<4;d++)for(int l=0;l<4;l++)for(int o=0;d+l+o<=5;o++)if(d+l+o&&!fullfree[d][l][o])bad++; printf("free window, <=5 men, <=3+3 bishops: contents not connected: %d\n",bad);
 const char*nb[2][3]={{"b1","a2","b2"},{"b8","a7","b7"}},*bh[2][3]={{"c1","a3","c3"},{"c8","a6","c6"}};
 B fix=1ULL|1ULL<<56;for(auto&x:nb)for(auto&y:x)fix|=1ULL<<sq(y);
 FILE*out=fopen("regions.txt","w");
 for(int cf=0;cf<10;cf++){ B res;int n; string name; if(cf<9){res=1ULL<<sq(bh[0][cf/3])|1ULL<<sq(bh[1][cf%3]);n=20;name=string("tempo ")+nb[0][cf/3]+" "+nb[1][cf%3];}else{res=1ULL<<6|1ULL<<7|1ULL<<62|1ULL<<63;n=18;name="tempo h1 h8";}
  B R0=~fix&~res; B R=R0&~KS; 
  int st1=-1,st2=-1; if(cf<9)st1=widx("f1","h4"),st2=widx("f5","h8"); else { }
  // find region: shrink to the cover
  CD=CL=4;CN=99; Sys S; int w0=st1; while(true){ S=build(R); if(cf==9){B best=0;for(size_t w=0;w<W.size();w++)if(!(W[w].m&~R)&&comp(S,w)&&P(S.cover&R)>P(best)){best=S.cover&R;w0=w;}} if(!comp(S,w0)){printf("no start\n");break;} if((S.cover&R)==R)break; R&=S.cover; }
  vector<int> sts; for(size_t w=0;w<W.size();w++)if(startok(S,w,R))sts.push_back(w);
  printf("== %s: C1 %d squares, S = %s\n   windows %d, free start windows %zu",name.c_str(),P(R),names(R0&~R).c_str(),(int)count(S.in.begin(),S.in.end(),1),sts.size()); CD=CL=4;CN=99; if(cf<9)printf(", f1-h4 %d f5-h8 %d",startok(S,st1,R),startok(S,st2,R)); puts("");
  vector<int> ord; bool pk=false;  for(MODE=0;MODE<13&&!pk;MODE++){ord.clear(); if(park(R,S,ord,n,w0))pk=true; else fprintf(stderr,"mode %d reached %zu\n",MODE,ord.size());} printf("   parking of %d men: %s, order (%zu):",n,pk?"OK":"FAIL",ord.size());for(int s:ord)printf(" %s",nm(s).c_str());puts("");
  CD=CL=4;CN=99; fprintf(out,"%d %llu %llu",cf,R,R0);for(int w:sts)fprintf(out," %llu",W[w].m);fprintf(out,"\n");fflush(stdout);
 }
}
