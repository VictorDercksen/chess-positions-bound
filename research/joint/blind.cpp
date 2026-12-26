// Colour-blind officers: exact number N(u) of colourings and letterings of an uncoloured shape u (at most one checker near D's king),
// for bench positions in K+L1. Output per position: tuple n a b cap, pc, flags, N. Then structured class vectors for the same tuples.
#include <bits/stdc++.h>
using namespace std;
static const int DX[8]={1,-1,0,0,1,1,-1,-1},DY[8]={0,0,1,-1,1,-1,1,-1},NX[8]={1,2,-1,-2,1,2,-1,-2},NY[8]={2,1,2,1,-2,-1,-2,-1};
struct V{int n,a,b,cap,pc;array<unsigned char,32> c;}; // class = colour*16 + kmflag*4 + kdflag ; flag 0 none 1 orth 2 diag 3 knight
// letter states of one side: q r n d l -> 72, excess separately
static int nx[72][5];static bool ex_[72][5]; // letter 0 N 1 R 2 Q 3 Bdark 4 Blight
static void init(){for(int s=0;s<72;s++){int l=s%2,d=s/2%2,n=s/4%3,r=s/12%3,q=s/36;auto id=[](int q,int r,int n,int d,int l){return (((q*3+r)*3+n)*2+d)*2+l;};
  nx[s][0]=n<2?id(q,r,n+1,d,l):s;ex_[s][0]=n>=2;nx[s][1]=r<2?id(q,r+1,n,d,l):s;ex_[s][1]=r>=2;nx[s][2]=q<1?id(1,r,n,d,l):s;ex_[s][2]=q>=1;nx[s][3]=!d?id(q,r,n,1,l):s;ex_[s][3]=d;nx[s][4]=!l?id(q,r,n,d,1):s;ex_[s][4]=l;}}
static double count(const V&v){int A=9-v.a,B=9-v.b;if(v.pc>1)return 0;static vector<double> X,Y;size_t Z=2*72*A*72*B;X.assign(Z,0);auto ix=[&](int ch,int s,int e,int t,int g){return (size_t)((((ch*72+s)*A+e)*72+t)*B+g);};X[ix(v.pc,0,0,0,0)]=1;
 for(int k=0;k<32;k++)for(int z=0;z<v.c[k];z++){int col=k/16,fm=k/4%4,fd=k%4;auto att=[&](int L,int f){return f==1?(L==1||L==2):f==2?(L>=2):f==3?L==0:false;};Y.assign(Z,0);
  for(int ch=0;ch<2;ch++)for(int s=0;s<72;s++)for(int e=0;e<A;e++)for(int t=0;t<72;t++){double*x=&X[ix(ch,s,e,t,0)];bool any=false;for(int g=0;g<B&&!any;g++)any=x[g]!=0;if(!any)continue;
   for(int L=0;L<5;L++){if((L==3&&col)||(L==4&&!col))continue;
    if(!att(L,fm)){int t2=nx[t][L],de=ex_[t][L];double*y=&Y[ix(ch,s,e,t2,0)];for(int g=0;g+de<B;g++)if(e+g+de<=v.cap)y[g+de]+=x[g];}
    bool c=att(L,fd);if(c&&ch)continue;int e2=e+ex_[s][L];if(e2<A){double*y=&Y[ix(c?1:ch,nx[s][L],e2,t,0)];for(int g=0;g<B;g++)if(e2+g<=v.cap)y[g]+=x[g];}}}
  X.swap(Y);}
 double r=0;for(double x:X)r+=x;return r;}
int main(int c,char**v){init();int NT=atoi(v[1]),PER=atoi(v[2]);ifstream f("s1.fen");string b,t,cr,ep;map<array<int,4>,vector<V>> M;
 while(f>>b>>t>>cr>>ep){if(cr!="-"||ep!="-")continue;bool wt=t=="w";char B[64];memset(B,'.',64);int y=7,x=0,km=0,kd=0;V q{};for(char ch:b){if(ch=='/'){y--;x=0;continue;}if(isdigit(ch)){x+=ch-'0';continue;}int yy=wt?7-y:y;bool Mm=(isupper(ch)!=0)!=wt;char l=tolower(ch);int s=x*8+yy;if(l=='k'){B[s]='k';(Mm?km:kd)=s;}else if(l=='p'){B[s]=Mm?'P':'p';(Mm?q.a:q.b)++;}else{B[s]='o';q.n++;}x++;}
  int fc=0;for(int X=0;X<8;X++){int u=0;for(int Y=0;Y<8;Y++){char h=B[X*8+Y];if(h=='P')u++;else if(h=='p'&&u)u--,fc++;}}q.cap=min(40+fc-(2+q.a+q.b+q.n)-q.a-q.b,16-q.a-q.b);
  int fm[64]={0},fd[64]={0};auto at=[&](int x,int y)->char{return x<0||y<0||x>7||y>7?0:B[x*8+y];};int mf=km>>3,mr=km&7,df=kd>>3,dr=kd&7;
  for(int k=0;k<8;k++){for(int j=1;;j++){char h=at(mf+j*DX[k],mr+j*DY[k]);if(!h)break;if(h!='.'){if(h=='o')fm[(mf+j*DX[k])*8+mr+j*DY[k]]=k<4?1:2;break;}}if(at(mf+NX[k],mr+NY[k])=='o')fm[(mf+NX[k])*8+mr+NY[k]]=3;
   if(at(df+DX[k],dr+DY[k])=='o')fd[(df+DX[k])*8+dr+DY[k]]=k<4?1:2;if(at(df+NX[k],dr+NY[k])=='o')fd[(df+NX[k])*8+dr+NY[k]]=3;}
  q.pc=(at(df-1,dr-1)=='P')+(at(df+1,dr-1)=='P');for(int s=0;s<64;s++)if(B[s]=='o')q.c[((s/8+s%8)&1)*16+fm[s]*4+fd[s]]++;M[{q.n,q.a,q.b,q.cap}].push_back(q);}
 vector<pair<int,array<int,4>>> o;for(auto&e:M)o.push_back({-(int)e.second.size(),e.first});sort(o.begin(),o.end());mt19937 g(1);
 auto out=[&](char T,const V&q){printf("%c %d %d %d %d %d",T,q.n,q.a,q.b,q.cap,q.pc);int s[6]={0};for(int k=0;k<32;k++){int m=k/4%4,d=k%4;if(m)s[m-1]+=q.c[k];if(d)s[3+d-1]+=q.c[k];}for(int z:s)printf(" %d",z);printf(" %.17g\n",count(q));fflush(stdout);};
 for(int i=0;i<NT;i++){auto k=o[i].second;auto L=M[k];shuffle(L.begin(),L.end(),g);fprintf(stderr,"tuple n %d a %d b %d cap %d: %zu samples\n",k[0],k[1],k[2],k[3],L.size());for(int j=0;j<min<int>(PER,L.size());j++)out('S',L[j]);
  for(int pc=0;pc<2;pc++)for(int r:{0,3,6,8})for(int kn:{0,3,8})for(int e:{0,2,4,8})for(int dk:{0,3,8}){if(pc&&e>6)continue;V q{};q.n=k[0];q.a=k[1];q.b=k[2];q.cap=k[3];q.pc=pc;int left=q.n-r-kn-e-dk;if(left<0)continue;
    auto put=[&](int fl,int cnt,int s){for(int z=0;z<cnt;z++)q.c[((z+s)&1)*16+fl]++;};put(4,(r+1)/2,0);put(8,r/2,0);for(int z=0;z<kn;z++)q.c[16+12]++;put(1,(e+1)/2,1);put(2,e/2,1);for(int z=0;z<dk;z++)q.c[3]++;int dkc=0;for(int z=0;z<16;z++)dkc+=q.c[z];int lt=0;for(int z=16;z<32;z++)lt+=q.c[z];for(int z=0;z<left;z++){if(dkc<=lt)q.c[0]++,dkc++;else q.c[16]++,lt++;}out('X',q);}}}
