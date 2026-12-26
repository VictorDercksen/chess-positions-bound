// Monte Carlo sizes of candidate sets inside class F1p with <=PM pawns, both kings on the board edge.
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;typedef double D;
static int DX[8]={1,1,0,-1,-1,-1,0,1},DY[8]={0,1,1,1,0,-1,-1,-1},KX[8]={1,2,-1,-2,1,2,-1,-2},KY[8]={2,1,2,1,-2,-1,-2,-1};
static mt19937_64 rng(12345);
int main(int argc,char**argv){int PM=atoi(argv[1]);long long N=atoll(argv[2]);
 // pawn structures: per file pair: list of (squares,colour) for each words & orientation set
 struct S{vector<pair<int,int>> p;int wd;/*bit0: possible with white capturing, bit1: black capturing*/};vector<S> pr;
 // file 0/1 of the pair; WD on f: white pawns (<=2) on f, black (<=1) on g. BD mirrored
 map<vector<pair<int,int>>,int> m;
 for(int f=0;f<2;f++)for(int col=0;col<2;col++)for(int a=0;a<=6;a++)for(int b=a;b<=6;b++){if(a==b&&a)continue;if(a==0&&b==0){}else if(a==0){} for(int c=0;c<=6;c++){vector<pair<int,int>> v;if(a)v.push_back({f*8+a,col});if(b)v.push_back({f*8+b,col});if(c)v.push_back({(1-f)*8+c,1-col});sort(v.begin(),v.end());m[v]|=1<<col;}}
 for(auto&k:m)pr.push_back({k.first,k.second});
 vector<vector<int>> by(4);for(size_t i=0;i<pr.size();i++)by[pr[i].p.size()].push_back(i);
 printf("pair structures %zu by size %zu %zu %zu %zu\n",pr.size(),by[0].size(),by[1].size(),by[2].size(),by[3].size());
 // counts of 4-tuples by sizes
 vector<array<int,4>> sz;vector<D> w;D tw=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)for(int d=0;d<4;d++)if(a+b+c+d<=PM){int n=a+b+c+d;D x=(D)by[a].size()*by[b].size()*by[c].size()*by[d].size();
   // weight proportional to C(62-n,26-n)*4^(26-n)
   D lw=lgamma(63-n)-lgamma(27-n)-lgamma(37)+(26-n)*log(4.0);x*=exp(lw-60);sz.push_back({a,b,c,d});w.push_back(x);tw+=x;}
 discrete_distribution<int> ds(w.begin(),w.end());
 vector<int> edge;for(int s=0;s<64;s++)if(s%8==0||s%8==7||s/8==0||s/8==7)edge.push_back(s);
 map<string,pair<D,long long>> C;auto add=[&](const string&k,D x){auto&z=C[k];z.first+=x;z.second++;};
 for(long long it=0;it<N;it++){auto z=sz[ds(rng)];vector<pair<int,int>> P;int wd=0,both=0,bd=0;for(int i=0;i<4;i++){auto&s=pr[by[z[i]][rng()%by[z[i]].size()]];for(auto&q:s.p){int f=q.first/8+2*i,r=q.first%8;P.push_back({r*8+f,q.second});}if(s.wd==1)wd++;else if(s.wd==2)bd++;else both++;}
  int np=P.size();int kw=edge[rng()%28],kb=edge[rng()%28];int g[64];for(int s=0;s<64;s++)g[s]=-1;u64 pm=0;for(auto&q:P){g[q.first]=q.second*8+5;pm|=1ull<<q.first;}
  if(kw==kb||g[kw]>=0||g[kb]>=0)continue;if(max(abs(kw%8-kb%8),abs(kw/8-kb/8))<3)continue;g[kw]=4;g[kb]=12;
  D W=tw*784; // times number of (nw) choices below
  // white captures count = number of pairs where white captured: black loses that many. choose nb of white captures among [wd, wd+both]
  int x=wd+rng()%(both+1);W*=both+1;int nw=16-(4-x),nb=16-x;int pw=0;for(auto&q:P)pw+=q.second==0;int ow=nw-1-pw,ob=nb-1-(np-pw);if(ow<0||ob<0)continue;
  // choose squares: free = 62-np squares, 26-np men
  vector<int> fr;for(int s=0;s<64;s++)if(g[s]<0)fr.push_back(s);int n=26-np;if((int)fr.size()!=62-np||ow+ob!=n){puts("err");return 1;}
  for(int i=0;i<n;i++){int j=i+rng()%(fr.size()-i);swap(fr[i],fr[j]);}
  W*=exp(lgamma(n+1)-lgamma(ow+1)-lgamma(ob+1));
  int cn[2][5]={};for(int i=0;i<n;i++){int c=i<ow?0:1;int k=rng()&3;g[fr[i]]=c*8+k;/*0Q 1R 2B 3N*/cn[c][k<2?k:k==3?2:3+((fr[i]%8+fr[i]/8)&1)]++;}
  bool ok=true;for(int c=0;c<2;c++)if(cn[c][0]<1||cn[c][1]<2||cn[c][2]<2||cn[c][3]<1||cn[c][4]<1)ok=false;if(!ok)continue;
  W*=2*exp(60.0);// both sides to move
  int K[2]={kw,kb};bool chk=false;int st[2][4]={};int maxopen=0;bool gad[2]={0,0};u64 zone[2]={0,0};bool pcap=false;
  for(int k=0;k<2&&!chk;k++){int kx=K[k]%8,ky=K[k]/8;for(int d=0;d<8;d++){int X=kx+KX[d],Y=ky+KY[d];if((X|Y)&~7)continue;int m2=g[Y*8+X];if(m2==(1-k)*8+3)chk=true;}
    for(int d=0;d<8&&!chk;d++){int X=kx,Y=ky,j=0,m2=-1;u64 em=0;while(1){X+=DX[d];Y+=DY[d];if((X|Y)&~7)break;j++;m2=g[Y*8+X];if(m2>=0)break;em|=1ull<<(Y*8+X);}
      if(j==0)continue;int n1=(ky+DY[d])*8+kx+DX[d];if(pm>>n1&1)pcap=true;zone[k]|=em;if(m2<0){st[k][3]++;maxopen=max(maxopen,j);continue;}zone[k]|=1ull<<(Y*8+X);int c=m2>>3,kd=m2&7;bool orth=d%2==0;bool sl=kd==0||kd==(orth?1:2);
      if(c!=k&&(sl||(j==1&&kd==5&&!orth&&DY[d]==(k==0?1:-1)))){chk=true;break;}
      if(j==1){st[k][0]++;if(c==k&&sl){int X2=X+DX[d],Y2=Y+DY[d];if(!((X2|Y2)&~7)&&g[Y2*8+X2]<0)gad[k]=true;}}else if(c==k&&sl){st[k][1]++;gad[k]=true;}else st[k][2]++;}}
  if(chk)continue;string pf="";add("0 no check, both edge, dist>=3",W);if(pcap)continue;add("1 no pawn in capsule",W);bool bis=cn[0][3]+cn[1][3]<=3&&cn[0][4]+cn[1][4]<=3;
  int bad=st[0][2]+st[1][2],op=st[0][3]+st[1][3];if(bis)add("1b bishops<=3",W);bool gg=gad[0]&&gad[1];
  if(bad)continue;add("2 no bad",W);if(op==0)add("3 no bad no open",W);if(maxopen<=1)add("3a no bad open<=1",W);if(maxopen<=2)add("3b no bad open<=2",W);if(!bis)continue;
  for(int L=0;L<=7;L++)if(maxopen<=L){if(!(zone[0]&zone[1])){add("4 bis,zones disjoint, open<="+to_string(L),W);if(gg)add("5 +gadgets, open<="+to_string(L),W);}}
  bool cor=(kw%8==0||kw%8==7)&&(kw/8==0||kw/8==7)&&(kb%8==0||kb%8==7)&&(kb/8==0||kb/8==7);if(cor&&gg)add("6 corners, gadgets",W);
 }
 for(auto&k:C)printf("%-50s %.3e  hits %lld\n",k.first.c_str(),k.second.first/N,k.second.second);}
