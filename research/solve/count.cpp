// Exact count of a subset of V0 (white to move) in which a knight mates the enclosed king a8 on c7 or b6.
// Only positions whose window f1-h4 satisfies the V0 window condition. Men: Q R N B of both colours, no pawns.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; typedef uint64_t u64;
static string str(U x){if(!x)return "0";string s;while(x){s+=char('0'+(int)(x%10));x/=10;}reverse(s.begin(),s.end());return s;}
struct S{int q[2],r[2],n[2],d[2],l[2],t[2];};
static u64 key(const S&s){u64 k=0;for(int c=0;c<2;c++)k=k*2+s.q[c],k=k*3+s.r[c],k=k*3+s.n[c],k=k*4+s.d[c],k=k*4+s.l[c],k=k*16+s.t[c];return k;}
static S unkey(u64 k){S s;for(int c=1;c>=0;c--){s.t[c]=k%16;k/=16;s.l[c]=k%4;k/=4;s.d[c]=k%4;k/=4;s.n[c]=k%3;k/=3;s.r[c]=k%3;k/=3;s.q[c]=k%2;k/=2;}return s;}
struct Map{vector<u64>k;vector<U>v;size_t n=0,m;Map(size_t c=1<<12){m=c;k.assign(m,~0ull);v.assign(m,0);}
 void add(u64 x,U y){size_t i=(x*0x9E3779B97F4A7C15ull)>>20&(m-1);while(k[i]!=~0ull&&k[i]!=x)i=(i+1)&(m-1);if(k[i]==~0ull){k[i]=x;n++;v[i]=y;if(n*2>m){Map z(m*2);for(size_t j=0;j<m;j++)if(k[j]!=~0ull)z.add(k[j],v[j]);*this=move(z);}}else v[i]+=y;}};
enum{Q,R,N,B};
static bool addMan(S&s,int c,int k,bool dark){if(k==B){int*x=dark?s.d:s.l;if(x[c]>=3||x[0]+x[1]>=4)return false;x[c]++;}else{if(s.t[c]>=15)return false;s.t[c]++;if(k==Q)s.q[c]=1;if(k==R)s.r[c]=min(2,s.r[c]+1);if(k==N)s.n[c]=min(2,s.n[c]+1);}return true;}
static int sq(const char*p){return p[0]-'a'+8*(p[1]-'1');} static bool dk(int s){return (s%8+s/8)%2==0;}
static U C[70][70],W[24][2][3][3];
static U fin(const S&s,int D,int L){U tot=0;for(int dw=0;s.d[0]+dw<=3;dw++)for(int db=0;s.d[0]+s.d[1]+dw+db<=4;db++){if(s.d[0]+dw<1||s.d[1]+db<1||s.d[1]+db>3)continue;for(int lw=0;s.l[0]+lw<=3;lw++)for(int lb=0;s.l[0]+s.l[1]+lw+lb<=4;lb++){if(s.l[0]+lw<1||s.l[1]+lb<1||s.l[1]+lb>3||dw+db>D||lw+lb>L)continue;
  U bw=C[D][dw+db]*C[dw+db][dw]*C[L][lw+lb]*C[lw+lb][lw];int fr=D+L-dw-db-lw-lb;for(int nw=12;nw<=16;nw++){int a=nw-1-(s.d[0]+dw+s.l[0]+lw+s.t[0]),b=27-nw-(s.d[1]+db+s.l[1]+lb+s.t[1]);if(a<0||b<0||a+b>fr)continue;tot+=bw*C[fr][a+b]*C[a+b][a]*W[a][1-s.q[0]][2-s.r[0]][2-s.n[0]]*W[b][1-s.q[1]][2-s.r[1]][2-s.n[1]];}}}return tot;}
// a square: name, and a function (content, flags) -> new flags or -1. content -1 empty, else c*4+k. colour 0 white, 1 black
typedef function<int(int,int)> Fn; struct Sp{int s;Fn f;};
enum{WT=1,BT=2,LN=4,O1=8,O2=16,O3=32,SRC=64,RN=128}; // tempo white, tempo black, line man waiting, open rays, source seen, b8 is r or n
static bool blk(int x,int k){return x==4+k;}
int main(int argc,char**v){bool A=string(v[1])=="A",mc=argc>2;(void)mc;
 for(int i=0;i<70;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<=i-1?C[i-1][j]:0);}U f[24];f[0]=1;for(int i=1;i<24;i++)f[i]=f[i-1]*i;
 for(int t=0;t<24;t++)for(int a=0;a<2;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){U s=0;for(int i=a;i<=t;i++)for(int j=b;i+j<=t;j++){int k=t-i-j;if(k>=c)s+=f[t]/f[i]/f[j]/f[k];}W[t][a][b][c]=s;}
 auto isq=[](int x,int a,int b){return x==4+a||x==4+b;}; // black slider of two kinds
 vector<Sp> L;auto add=[&](const char*n,Fn g){L.push_back({sq(n),g});};
 // white side: b2/c3, b1/c1, a2/a3 with the tempo condition; op = open ray through the square (file c for A, file b for B)
 auto behind=[&](int x,int fl,int T){if(x<0&&(fl&LN))fl|=T;return fl&~LN;};
 auto own=[&](int x,int fl,bool diag,int side){if(x<0)return -1;int c=x>>2,k=x&3;if(c!=side){if(k==Q||(k==R&&!diag)||(k==B&&diag))return -1;return fl;}if(k==Q||(k==R&&!diag)||(k==B&&diag))fl|=LN;return fl;};
 auto ray=[&](int x,int fl,int O,int a){ // square on a ray towards the knight; a = R (line) or B (diagonal)
   if(!(fl&O))return fl;if(isq(x,Q,a))return -1;if(x>=0)fl&=~O;return fl;};
 auto notn=[&](int x){return x!=4+N;}; auto src=[&](int x,int fl){if(x==N)fl|=SRC;return fl;};
 if(A){
  add("c7",[&](int x,int fl){return x<0||x>=4?fl|O1:-1;}); // O1: file c open
  add("b8",[&](int x,int fl){return x==4+R||x==4+N?own(x,fl,false,1):-1;});
  add("c8",[&](int x,int fl){return isq(x,Q,R)?-1:behind(x,fl,BT);});
  add("a7",[&](int x,int fl){return x>=4?own(x,fl,false,1):-1;});
  add("a6",[&](int x,int fl){return notn(x)?src(x,behind(x,fl,BT)):-1;});
  add("b7",[&](int x,int fl){return x==4+B||x==4+N?own(x,fl,true,1):-1;});
  add("c6",[&](int x,int fl){fl=ray(x,fl,O1,R);return fl<0||!0?(fl<0?-1:behind(x,fl,BT)):-1;});
  add("c5",[&](int x,int fl){return (fl&BT)?ray(x,fl,O1,R):-1;}); add("c4",[&](int x,int fl){return ray(x,fl,O1,R);});
  add("b2",[&](int x,int fl){return own(x,fl,true,0);});
  add("c3",[&](int x,int fl){fl=ray(x,fl,O1,R);return fl<0?-1:behind(x,fl,WT);});
  add("c2",[&](int x,int fl){return notn(x)?ray(x,fl,O1,R):-1;});
  add("b1",[&](int x,int fl){return own(x,fl,false,0);});
  add("c1",[&](int x,int fl){fl=ray(x,fl,O1,R);return fl<0?-1:behind(x,fl,WT)&~O1;});
  add("a2",[&](int x,int fl){return own(x,fl,false,0);}); add("a3",[&](int x,int fl){fl=behind(x,fl,WT);return fl&WT?fl:-1;});
  add("b3",[&](int x,int fl){return notn(x)?fl:-1;});
  add("d8",[&](int x,int fl){return isq(x,Q,B)?-1:fl|O1;});
  add("d7",[&](int x,int fl){return ray(x,fl,O1,R);}); add("e7",[&](int x,int fl){fl=ray(x,fl,O1,R);return fl<0||(fl&O1)?-1:fl|O1;});
  add("d6",[&](int x,int fl){return ray(x,fl,O1,B);}); add("e5",[&](int x,int fl){fl=ray(x,fl,O1,B);return fl<0||(fl&O1)?-1:fl|O1;});
  add("b6",[&](int x,int fl){return x==N?-1:ray(x,fl,O1,B);}); add("a5",[&](int x,int fl){fl=ray(x,fl,O1,B);return fl<0?-1:fl&~O1;});
  for(const char*n:{"e8","e6","d5"})add(n,[&](int x,int fl){return notn(x)?src(x,fl):-1;});
  add("b5",[&](int x,int fl){if(!notn(x))return -1;fl=src(x,fl);return fl&SRC?0:-1;});
 }else{
  add("c7",[&](int x,int fl){if(x==N)return -1;return ray(x,fl|O3,O3,B);});
  add("d8",[&](int x,int fl){fl=ray(x,fl,O3,B);return fl<0?-1:fl&~O3;});
  add("b6",[&](int x,int fl){return x<0||x>=4?fl:-1;}); // the target: empty or a black man
  add("b8",[&](int x,int fl){if(x<4)return -1;if(x==4+R||x==4+N)fl|=RN;return own(x,fl,false,1);});
  add("c8",[&](int x,int fl){return notn(x)?src(x,behind(x,fl,BT)):-1;});
  auto as=[&](int x,int fl){return x==N&&(fl&RN)?-1:fl;}; // keeps the two cases apart
  add("a7",[&](int x,int fl){return x==4+R||x==4+N?own(x,fl,false,1):-1;});
  add("a6",[&](int x,int fl){return isq(x,Q,R)?-1:as(x,behind(x,fl,BT));});
  add("b7",[&](int x,int fl){return x==4+B||x==4+N?own(x,fl|O1,true,1):-1;});
  add("c6",[&](int x,int fl){fl=ray(x,fl,O1,R);if(fl<0)return -1;fl=behind(x,fl,BT);return fl&BT?fl&~BT:-1;});
  add("d6",[&](int x,int fl){return ray(x,fl,O1,R);});
  add("e6",[&](int x,int fl){fl=ray(x,fl,O1,R);return fl<0||(fl&O1)?-1:as(x,fl);});
  add("c5",[&](int x,int fl){return ray(x,fl|O1,O1,B);}); add("d4",[&](int x,int fl){return ray(x,fl,O1,B);});
  add("e3",[&](int x,int fl){fl=ray(x,fl,O1,B);return fl<0||(fl&O1)?-1:fl;});
  add("e8",as); add("d5",[&](int x,int fl){return notn(x)?as(x,fl)<0?-1:src(x,fl):-1;});
  for(const char*n:{"a4","c4","d7"})add(n,[&](int x,int fl){return notn(x)?src(x,fl):-1;});
  add("a5",[&](int x,int fl){return isq(x,Q,B)||!(fl&SRC)?-1:(fl&~SRC)|O1;});
  add("b5",[&](int x,int fl){fl=ray(x,fl,O1,R);return fl<0?-1:as(x,fl)<0?-1:fl&~RN;});
  add("b4",[&](int x,int fl){return ray(x,fl,O1,R);}); add("b3",[&](int x,int fl){return notn(x)?ray(x,fl,O1,R):-1;});
  add("b2",[&](int x,int fl){if((fl&O1)&&x==4+R)return -1;return own(x,fl&~O1,true,0);});
  add("c3",[&](int x,int fl){return behind(x,fl,WT);}); add("c2",[&](int x,int fl){return notn(x)?fl:-1;});
  add("b1",[&](int x,int fl){return own(x,fl,false,0);}); add("c1",[&](int x,int fl){return behind(x,fl,WT);});
  add("a2",[&](int x,int fl){return own(x,fl,false,0);}); add("a3",[&](int x,int fl){fl=behind(x,fl,WT);return fl&WT?0:-1;});
 }
 bool us[64]={};us[0]=us[56]=true;for(auto&p:L){if(us[p.s]||(p.s%8>=5)){puts("bad square");return 1;}us[p.s]=true;}
 if(argc>2){ // test mode: read FENs, print 1 if the board satisfies the special conditions
  string s;long n=0,h=0;while(getline(cin,s)){int bd[64];fill(bd,bd+64,-1);int r=7,x=0;for(char ch:s){if(ch==' ')break;if(ch=='/'){r--;x=0;}else if(isdigit(ch))x+=ch-'0';else{size_t k=string("QRNB").find(toupper(ch));if(k!=string::npos)bd[8*r+x]=(islower(ch)?4:0)+k;x++;}}
   int fl=0;for(auto&p:L){fl=p.f(bd[p.s],fl);if(fl<0)break;}n++;h+=fl>=0;if(fl>=0)cout<<s<<"\n";}cerr<<n<<" read "<<h<<" accepted\n";return 0;}
 Map cur;cur.add(key(S{})<<8,1);
 for(auto&p:L){Map o(1<<16);bool d=dk(p.s);for(size_t i=0;i<cur.m;i++)if(cur.k[i]!=~0ull){S s=unkey(cur.k[i]>>8);int fl=cur.k[i]&255;for(int x=-1;x<8;x++){int g=p.f(x,fl);if(g<0)continue;S t=s;if(x>=0&&!addMan(t,x>>2,x&3,d))continue;o.add(key(t)<<8|g,cur.v[i]);}}cur=move(o);}
 fprintf(stderr,"special states %zu\n",cur.n);
 Map win;win.add(key(S{}),1);for(int j=0;j<12;j++){Map o;for(size_t i=0;i<win.m;i++)if(win.k[i]!=~0ull){S s=unkey(win.k[i]);o.add(win.k[i],win.v[i]);int m=0;for(int c=0;c<2;c++)m+=s.d[c]+s.l[c]+s.t[c];if(m>=5)continue;for(int x=0;x<8;x++){S t=s;if(!addMan(t,x>>2,x&3,j&1)||t.d[0]+t.d[1]>3||t.l[0]+t.l[1]>3)continue;o.add(key(t),win.v[i]);}}win=move(o);}
 fprintf(stderr,"window states %zu\n",win.n);
 int D=0,Lt=0;for(int i=0;i<64;i++)if(!us[i]&&!(i%8>=5&&i/8<4))(dk(i)?D:Lt)++;printf("free dark %d light %d\n",D,Lt);
 // total = sum over special states s of H(s), H(s) = sum over windows w of fin(s+w); values of fin are cached
 vector<pair<S,U>>w;for(size_t i=0;i<win.m;i++)if(win.k[i]!=~0ull)w.push_back({unkey(win.k[i]),win.v[i]});
 vector<pair<u64,U>>sp;for(size_t i=0;i<cur.m;i++)if(cur.k[i]!=~0ull){if(cur.k[i]&255){puts("flag left");return 1;}sp.push_back({cur.k[i]>>8,cur.v[i]});}
 size_t KS=1;for(int c=0;c<2;c++)KS*=2*3*3*4*4*16;vector<U> dense(KS,0); // 21 million entries
 for(auto&a:sp){S s=unkey(a.first);for(auto&b:w){S t=s;bool ok=true;for(int c=0;c<2&&ok;c++){t.q[c]=min(1,t.q[c]+b.first.q[c]);t.r[c]=min(2,t.r[c]+b.first.r[c]);t.n[c]=min(2,t.n[c]+b.first.n[c]);t.d[c]+=b.first.d[c];t.l[c]+=b.first.l[c];t.t[c]+=b.first.t[c];ok=t.d[c]<=3&&t.l[c]<=3&&t.t[c]<=15;}if(!ok||t.d[0]+t.d[1]>4||t.l[0]+t.l[1]>4)continue;dense[key(t)]+=a.second*b.second;}}
 U tot=0;for(size_t i=0;i<KS;i++)if(dense[i])tot+=dense[i]*fin(unkey(i),D,Lt);
 printf("%s: %s\n",v[1],str(tot).c_str());}
