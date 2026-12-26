// for every plain survivor: line "S pM pD f mM mD  Dcls(6)  A[9] B[9]" then lines "T kind mult cls(6)" ; arg DK
#include "dp2.h"
#include "dbl.h"
#include "side.h"
int main(int c,char**v){int DK=atoi(v[1]);Side S;DP dp(8,8,DK,true,8,15,40);string b,t,cr,e;
 while(cin>>b>>t>>cr>>e){if(cr!="-"||e!="-")continue;Pos p=parse(b,t,cr,e);if(!p.wtm==false){// white to move: M black; flip colours and ranks so that M is white
    Pos q=p;for(int s=0;s<64;s++){char h=p.b[s^56];q.b[s]=h=='.'?h:isW(h)?h+32:h-32;}q.wtm=false;p=q;}
  bool M=true,D=false;int kd=findk(p.b,D),km=findk(p.b,M);Mat mt=mat(p.b);int mM=0,mD=0;Cls cd{},cm{};vector<int> kl(64,0),kk(64,0);vector<pair<int,int>> I;
  for(int i=0;i<8;i++){for(int w=0;w<2;w++){int k0=w?kd:km;int x=(k0&7)+LD[i][0],y=(k0>>3)+LD[i][1],d=1;while(on(x,y)&&(!w||d<=DK)){char h=p.b[8*y+x];if(h!='.'){if(own(h,w?M:D)&&low(h)!='p'&&low(h)!='k'){if(w){kk[8*y+x]=i<4?1:2;I.push_back({i+(d>1?8:0),8*y+x});}else kl[8*y+x]=i<4?1:2;}break;}x+=LD[i][0];y+=LD[i][1];d++;}}
   int x=(kd&7)+NDx[i][0],y=(kd>>3)+NDx[i][1];if(on(x,y)){char h=p.b[8*y+x];if(own(h,M)&&low(h)!='p'&&low(h)!='k'){kk[8*y+x]=3;I.push_back({16+i,8*y+x});}}
   x=(km&7)+NDx[i][0],y=(km>>3)+NDx[i][1];if(on(x,y)){char h=p.b[8*y+x];if(own(h,D)&&low(h)!='p'&&low(h)!='k')kl[8*y+x]=3;}}
  auto par=[&](int s,int k){return ((s&7)+(s>>3)+(k&7)+(k>>3))&1;}; // 0 same colour as king
  vector<int> pc;int kf=kd&7,kr=kd>>3;for(int s:{-1,1})if(on(kf+s,kr-1)&&p.b[8*(kr-1)+kf+s]=='P')pc.push_back(s<0?24:25);
  for(int s=0;s<64;s++){char h=p.b[s];if(h=='.'||low(h)=='k'||low(h)=='p')continue;if(own(h,D)){mD++;cd[2*kl[s]+par(s,km)]++;}else{mM++;cm[2*kk[s]+par(s,kd)]++;}}
  dp.setcomp(kf,kr);Cum A{};auto B=S.get(cd);
  auto out=[&](int k,const Cls&x){printf("T %d 1 %d %d %d %d %d %d\n",k,x[0],x[1],x[2],x[3],x[4]+x[5],x[6]+x[7]);};
  auto acc=[&](const Cls&x){const Cum&q=S.get(x);for(int i=0;i<9;i++)A[i]+=q[i];};
  auto rem=[&](Cls x,int s){x[2*kk[s]+par(s,kd)]--;return x;};auto let=[&](int s){return kk[s]==1?string("RQ"):kk[s]==2?string("BQ"):string("N");};
  auto frc=[&](Cls x,char L,int s){int P=par(s,kd);if(L=='N')x[11]++;if(L=='B')x[12+P]++;if(L=='R')x[14]++;if(L=='Q')x[15]++;return x;};
  auto kind1=[&](int it){return it>=16?3:(it&7)<4?1:2;};static const int fk[NFIN]={0,0,1,2,3,4,5,6,7,8,9};
  if(pc.size()<=1){out(0,cm);acc(cm);}
  if(pc.empty()){for(auto&i:I){Cls x=rem(cm,i.second);out(kind1(i.first),x);for(char L:let(i.second))acc(frc(x,L,i.second));}
   for(size_t i=0;i<I.size();i++)for(size_t j=i+1;j<I.size();j++){int st=dp.comp[I[i].first][I[j].first];if(st<0)continue;Cls x=rem(rem(cm,I[i].second),I[j].second);out(fk[st],x);
     for(char L:let(I[i].second))for(char G:let(I[j].second))if(okDouble(kf,kr,DP::item(I[i].first,L),DP::item(I[j].first,G)))acc(frc(frc(x,L,I[i].second),G,I[j].second));}}
  if(pc.size()==1)for(auto&i:I){int st=dp.comp[i.first][pc[0]];if(st<0)continue;Cls x=rem(cm,i.second);out(fk[st],x);for(char L:let(i.second))if(okDouble(kf,kr,DP::item(i.first,L),DP::item(pc[0],'P')))acc(frc(x,L,i.second));}
  printf("S %d %d %d %d %d %d %d %d %d %d %d",mt.p[1],mt.p[0],mt.f,mM,mD,cd[0],cd[1],cd[2],cd[3],cd[4]+cd[5],cd[6]+cd[7]);for(double q:A)printf(" %.17g",q);for(double q:B)printf(" %.17g",q);puts("");}}
