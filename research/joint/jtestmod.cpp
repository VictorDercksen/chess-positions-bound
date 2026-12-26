// brute force on small boards from the definitions. args: F R DK step dbl mode(0 plain,1 ep,2 forced rooks) base(5, or 3 = pawns only) KS SL
// K uses words of 8 files (files beyond F are empty columns). KS, SL: constants of K and Inv, lowered so that both conditions cut.
#include "jmod.h"
int main(int c,char**v){MPL=atoll(getenv("PRIME"));MP=MPL;MPI=1/MP;int F=atoi(v[1]),R=atoi(v[2]),DK=atoi(v[3]),step=atoi(v[4]);bool dbl=atoi(v[5]);int mode=atoi(v[6]),base=atoi(v[7]),KS=atoi(v[8]),SL=atoi(v[9]);bool ep=mode==1,fr=mode==2;int n=F*R;
 PS ps(5,true,KS,SL);KAuto KA(1,5,true);JDP dp(F,R,DK,dbl,ps);dp.rshift=8-R;dp.epmode=ep;bool od=atoi(v[5])==2;dp.onlyDbl=od;if(fr){dp.force[0]=1;dp.force[n-1]=2;}mt19937 g(5);auto U=[](mt19937&g){return (1+g()%6)/4.;};
 double worst=0,sb=0,cutK=0,cutI=0,tot0=0;int cnt=0,cells=0;
 // group: for each king of M a random set of kings of D
 for(int a=0;a<n;a++){if((cnt++)%step)continue;int af=a/R,ar=a%R;if(fr&&(a==0||a==n-1))continue;Wt D{U(g),U(g),U(g)},M{U(g),U(g),U(g)};dp.wD=D;dp.wM=M;vector<pair<int,int>> kds;map<array<int,6>,double> B;
  for(int b=0;b<n;b++){int bf=b/R,br=b%R;if(max(abs(af-bf),abs(ar-br))<=1)continue;if(fr&&(b==0||b==n-1))continue;if(g()%3)continue;kds.push_back({bf,br});
  dp.setcomp(bf,br+dp.rshift);vector<int> sq;for(int i=0;i<n;i++)if(i!=a&&i!=b)sq.push_back(i);vector<char> bd(n,0);bd[a]='K';bd[b]='k';long tot=1;for(size_t i=0;i<sq.size();i++)tot*=base;
  for(long t=0;t<tot;t++){long q=t;bool ok=true;for(int s:sq){int x=q%base;q/=base;bd[s]=".PpMD"[x];if((x==1||x==2)&&(s%R==0||s%R==R-1)){ok=false;break;}}if(!ok)continue;
   if(fr&&(bd[0]!='M'||bd[n-1]!='D'))continue;double w=1;if(ep){w=0;for(int x=0;x<F;x++)if(R>4&&bd[x*R+1]=='.'&&bd[x*R+2]=='.'&&bd[x*R+3]=='P')w+=(x&&bd[(x-1)*R+3]=='p')+(x<F-1&&bd[(x+1)*R+3]=='p');if(w==0)continue;}
   int pM=0,pD=0,mM=0,mD=0,f=0;for(int s=0;s<n;s++){char h=bd[s];pM+=h=='P';pD+=h=='p';mM+=h=='M';mD+=h=='D';}
   int word[8];for(int x=0;x<8;x++)word[x]=1;for(int x=0;x<F;x++){int u=0;for(int y=0;y<R;y++){char h=bd[x*R+y];if(h=='P')u++,word[x]=2*word[x]+1;else if(h=='p'){word[x]*=2;if(u){u--;f++;}}}}
   auto at=[&](int x,int y)->char{if(x<0||y<0||x>=F||y>=R)return 0;int q=x*R+y;if(fr&&(q==0||q==n-1))return 'X';return bd[q];};
   if(at(af-1,ar+1)=='p'||at(af+1,ar+1)=='p')continue;
   int K=KA.eval(word);bool okK=2+pM+pD+mM+mD+K<=KS+2;
   vector<int> I;auto wt=[&](int i){return i>=24?0.:i>=16?M.h:(i&7)<4?M.o:M.g;};
   for(int i=0;i<8;i++){for(int k=1;;k++){char h=at(af+k*LD[i][0],ar+k*LD[i][1]);if(!h)break;if(h!='.'){if(h=='D')w*=i<4?D.o:D.g;break;}}
     for(int k=1;k<=DK;k++){char h=at(bf+k*LD[i][0],br+k*LD[i][1]);if(!h)break;if(h!='.'){if(h=='M')I.push_back(i+(k>1?8:0));break;}}
     if(at(af+NDx[i][0],ar+NDx[i][1])=='D')w*=D.h;if(at(bf+NDx[i][0],br+NDx[i][1])=='M')I.push_back(16+i);}
   if(at(bf-1,br-1)=='P')I.push_back(24);if(at(bf+1,br-1)=='P')I.push_back(25);
   int ea=max(mM-7,0),eb=max(mD-7,0);bool okI=mM<=15&&mD<=15&&pM+ea<=8&&pD+eb<=8&&2+2*pM+2*pD+mM+mD+ea+eb<=SL+f;
   auto rest=[&](int x,int y){double p=1;for(int i:I)if(i!=x&&i!=y)p*=wt(i);return p;};
   array<int,6> k{0,pM,pD,f,mM,mD};auto add=[&](int st,double z){if(z!=0){z*=w;tot0+=z;if(!okI){cutI+=z;return;}if(!okK){cutK+=z;return;}k[0]=st;B[k]+=z;}};
   if(!od)add(S0,rest(-1,-1));if(!od)for(int i:I)add(i>=24?SP:i>=16?SN:(i&7)<4?SO:SG,rest(i,-1));
   if(dbl)for(size_t i=0;i<I.size();i++)for(size_t j=i+1;j<I.size();j++){int s=dp.comp[I[i]][I[j]];if(s>=0)add(s,rest(I[i],I[j]));}}}
  if(kds.empty())continue;JDP::Res res;dp.runKm(af,ar,kds,res);map<array<int,6>,double> A;
  for(int st=0;st<NFIN;st++)for(size_t p=0;p<ps.st[8].size();p++){auto&s=ps.st[8][p];for(int m=0;m<=s.mm;m++)for(int d=0;d<16;d++)if(ps.val(s.a,s.b,s.f,m,d,s.tm)){double x=res[st][(size_t)(dp.off[8][p]+m)*16+d];if(x&&(base==5||m+d==(fr?2:0)))A[{st,s.a,s.b,s.f,m,d}]+=x;}}
  for(auto&e:A)if(!B.count(e.first)){printf("extra cell\n");worst=9;}for(auto&e:B){cells++;double x=A.count(e.first)?A[e.first]:0;{double y=toMod(e.second);if(x!=y&&fabs(x-y)!=MP)worst++;};sb+=e.second;}}
 printf("board %dx%d DK=%d dbl=%d mode=%d base=%d KS=%d SL=%d: cells %d worst relative difference %.2e, kept %.4g of %.4g (cut by Inv %.3g, by K only %.3g)\n",F,R,DK,dbl,mode,base,KS,SL,cells,worst,sb,tot0,cutI,cutK);}
