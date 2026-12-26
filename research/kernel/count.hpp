#pragma once
#include "kauto.hpp"
#include "letters.hpp"
struct U256{ uint64_t a[4]; U256(uint64_t x=0){a[0]=x;a[1]=a[2]=a[3]=0;} static U256 from(u128 x){U256 r;r.a[0]=x;r.a[1]=x>>64;return r;}
 bool zero()const{return !(a[0]|a[1]|a[2]|a[3]);}
 U256&operator+=(const U256&o){unsigned char c=0;for(int i=0;i<4;i++){u128 t=(u128)a[i]+o.a[i]+c;a[i]=t;c=t>>64;}if(c){fprintf(stderr,"overflow\n");abort();}return *this;}
 U256 operator*(uint64_t m)const{U256 r;u128 c=0;for(int i=0;i<4;i++){c+=(u128)a[i]*m;r.a[i]=c;c>>=64;}if(c){fprintf(stderr,"overflow\n");abort();}return r;}
 bool operator<(const U256&o)const{for(int i=3;i>=0;i--)if(a[i]!=o.a[i])return a[i]<o.a[i];return false;}
 U256 divc(uint64_t d)const{U256 r;u128 rem=0;for(int i=3;i>=0;i--){u128 t=(rem<<64)|a[i];r.a[i]=t/d;rem=t%d;}if(rem)r+=U256(1);return r;} // ceiling
 double d()const{return a[0]+1.8446744073709552e19*(a[1]+1.8446744073709552e19*(a[2]+1.8446744073709552e19*a[3]));}
 string str()const{U256 t=*this;string s;while(!t.zero()){u128 rem=0;for(int i=3;i>=0;i--){u128 v=(rem<<64)|t.a[i];t.a[i]=v/10;rem=v%10;}s+=char('0'+(int)rem);}reverse(s.begin(),s.end());return s.empty()?"0":s;}
};
struct Dbl{ double v; Dbl(double x=0):v(x){} static Dbl from(u128 x){return Dbl((double)x);} bool zero()const{return v==0;} Dbl&operator+=(const Dbl&o){v+=o.v;return*this;} Dbl operator*(uint64_t m)const{return Dbl(v*m);} bool operator<(const Dbl&o)const{return v<o.v;} Dbl divc(uint64_t d)const{return Dbl(v/d);} double d()const{return v;} string str()const{char b[64];snprintf(b,64,"%.12e",v);return b;} };
// weights: flagged ray man AN/AD, flagged knight man GN/GD
struct W{ uint64_t AN=3,AD=4,GN=7,GD=8; };
inline uint64_t ipow(uint64_t b,int e){uint64_t r=1;while(e--)r*=b;return r;}
template<class T> struct Counter{ W w; KAuto K; Letters L; int CAP; vector<T> C; // C[n][Ew][Eb][j]
 struct WG{int cls,p,b,f;}; vector<WG> wg; int wgOf[128];
 vector<vector<array<int,4>>> ps; vector<vector<vector<int>>> tr; // pawn states and transitions
 static int ci(int n,int a,int b,int j){return ((n*9+a)*9+b)*9+j;}
 bool triv=false; int force[8][8]; int nforced=0;
 Counter(W w_,int F,int CAP_,bool triv_=false,bool tab=true):w(w_),K(F,CAP_,true),CAP(CAP_),triv(triv_){ memset(force,-1,sizeof force); if(tab)table();
  map<array<int,4>,int>g;for(int x=1;x<128;x++){string s=Local::toS(x);int p=0,b=0,f=0,u=0;for(char c:s)if(c=='W')p++,u++;else{b++;if(u)u--,f++;}array<int,4>k{triv?0:K.cls[x],p,b,f};if(!g.count(k)){g[k]=wg.size();wg.push_back({k[0],p,b,f});}wgOf[x]=g[k];}
  ps.resize(9);tr.resize(8);ps[0]={{triv?0:K.mid[0][0],0,0,0}};
  for(int d=0;d<8;d++){vector<int>rp(K.msize[d],-1);for(size_t s=0;s<K.S[d].size();s++)rp[K.mid[d][s]]=s;map<array<int,4>,int>id;tr[d].assign(ps[d].size(),vector<int>(wg.size(),-1));
   for(size_t i=0;i<ps[d].size();i++)for(size_t k=0;k<wg.size();k++){auto s=ps[d][i];array<int,4>u{triv?0:K.mid[d+1][K.D[d][rp[s[0]]][wg[k].cls]],s[1]+wg[k].p,s[2]+wg[k].b,s[3]+wg[k].f};if(u[1]>8||u[2]>8)continue;auto it=id.find(u);if(it==id.end()){it=id.emplace(u,(int)ps[d+1].size()).first;ps[d+1].push_back(u);}tr[d][i][k]=it->second;}}
 }
 void table(){ C.assign(31*729,T(0)); vector<Letters::Tab> t; u128 bc[32][9];for(int a=0;a<32;a++){u128 s=0;for(int e=0;e<9;e++)bc[a][e]=s+=L.beta[a][e];}
  for(int o=0;o<=4;o++)for(int g=0;g<=4;g++)for(int h=0;h<=8;h++){ uint64_t mul=ipow(w.AN,8-o-g)*ipow(w.AD,o+g),mul2=ipow(w.GN,8-h)*ipow(w.GD,h); for(int n=o+g+h;n<=30;n++){L.enemy(n-o-g-h,o,g,h,t); vector<u128>best(729,0); 
    for(auto&x:t){u128 G[9][9];for(int e=0;e<9;e++)for(int q=0;q<9;q++){G[e][q]=0;for(int k=0;k<=min(15,n);k++)G[e][q]+=x[k][e]*bc[n-k][q];}
     for(int a=0;a<9;a++)for(int b=0;b<9;b++){if(n>14+a+b)continue;for(int j=0;j<9;j++){u128 s=0;for(int e=0;e<=a;e++){int lim=min(b,a+b-j-e);if(lim<0)break;s+=G[e][lim];}auto&z=best[(a*9+b)*9+j];if(s>z)z=s;}}}
    for(int i=0;i<729;i++)if(best[i]){T v=T::from(best[i])*mul*mul2;auto&z=C[n*729+i];if(z<v)z=v;}}}
 }
 // column tables: poly[in][out][dek] -> list (wg, coefficients by n)
 struct Ent{int wg;vector<uint64_t> c;}; typedef array<array<array<vector<Ent>,2>,8>,8> Col;
 void column(int kx,int ky,int x,Col&col,int initBits){ for(auto&a:col)for(auto&b:a)for(auto&c:b)c.clear(); int dx=abs(x-kx); bool left=x<kx;
  auto on=[](int a,int b){return a>=0&&a<8&&b>=0&&b<8;};
  for(int in=0;in<8;in++){ typedef array<int,4> Key; // word,n,ek,bits(ray state) ; for king file bits: 1=up ray decided, 2=down ray decided
   map<Key,uint64_t> cur,nx; vector<pair<int,uint64_t>> starts;
   if(x==kx){ if(in!=7)continue; // descending ray must be tracked bottom-up like a left ray
     int s0=ky>0?0:2; cur[{1,0,0,s0}]=1; if(ky>0)cur[{1,0,0,2}]=w.AD; // bit1(value2): down ray in state "empty until king"
     for(int y=0;y<8;y++){nx.clear();if(y==ky){for(auto&[k,v]:cur)if(k[3]&2)nx[{k[0],k[1],k[2],0}]+=v; swap(cur,nx);continue;}
      for(auto&[k,v]:cur)for(int c=0;c<7;c++){ if(force[x][y]<0?c>4:c!=force[x][y])continue; if((c==3||c==4)&&(y==0||y==7))continue; if(c==2&&(k[2]||abs(y-ky)<=1))continue; Key q=k; if(c==1)q[1]++; if(c==2)q[2]=1; if(c==3)q[0]=2*q[0]+1; if(c==4)q[0]*=2; uint64_t fl=c==1?w.AN:w.AD;
        if(y<ky){ if(k[3]&2){if(c==0)nx[q]+=v;} else {nx[q]+=v; if(c&&c!=6){q[3]=2;nx[q]+=v*fl;}} }
        else { if(k[3]&1)nx[q]+=v; else if(c==0)nx[q]+=v; else if(c!=6){q[3]=1;nx[q]+=v*fl;} } }
      swap(cur,nx);}
     map<int,map<int,array<vector<uint64_t>,2>>> dummy; map<pair<int,int>,vector<uint64_t>> acc; for(auto&[k,v]:cur){uint64_t z=v;if(ky<7&&!(k[3]&1))z*=w.AD;auto&c=acc[{k[2],wgOf[k[0]]}];if((int)c.size()<=k[1])c.resize(k[1]+1,0);c[k[1]]+=z;}
     for(auto&[k,c]:acc)col[7][initBits][k.first].push_back({k.second,c}); continue;}
   int ry[3]={ky+dx,ky,ky-dx}; cur[{1,0,0,in}]=1;
   if(left){ // rays that start here: canonical 1 -> both U and O
     bool ok=true; for(int i=0;i<3;i++)if(on(x,ry[i])){int oy=i==0?ky+dx+1:i==1?ky:ky-dx-1; bool start=!on(x-1,oy); if(start){if(!(in>>i&1)){ok=false;break;} nx.clear();for(auto&[k,v]:cur){nx[k]+=v*w.AD;Key q=k;q[3]&=~(1<<i);nx[q]+=v;}swap(cur,nx);}} else if(!(in>>i&1))ok=false; if(!ok)continue; }
   for(int y=0;y<8;y++){nx.clear();int ri=-1;for(int i=0;i<3;i++)if(ry[i]==y)ri=i; bool kn=(dx==1&&abs(y-ky)==2)||(dx==2&&abs(y-ky)==1);
     for(auto&[k,v]:cur)for(int c=0;c<7;c++){ if(force[x][y]<0?c>4:c!=force[x][y])continue; if((c==3||c==4)&&(y==0||y==7))continue; if(c==2&&(k[2]||(dx<=1&&abs(y-ky)<=1)))continue; if(c==3&&dx==1&&y==ky-1)continue;
       Key q=k; if(c==1)q[1]++; if(c==2)q[2]=1; if(c==3)q[0]=2*q[0]+1; if(c==4)q[0]*=2; uint64_t u=v; if(kn)u*=c==1?w.GN:w.GD;
       if(ri<0){nx[q]+=u;continue;} uint64_t fl=c==1?w.AN:w.AD; bool b=k[3]>>ri&1;
       if(left){ if(b){if(c==0)nx[q]+=u;} else {nx[q]+=u; if(c&&!(c==6&&ri==1)){q[3]|=1<<ri;nx[q]+=u*fl;}} }
       else { if(!b)nx[q]+=u; else if(c==0)nx[q]+=u; else if(!(c==6&&ri==1)){q[3]&=~(1<<ri);nx[q]+=u*fl;} } }
     swap(cur,nx);}
   if(!left){ for(int i=0;i<3;i++){int oy=i==0?ky+dx+1:i==1?ky:ky-dx-1; if(on(x,ry[i])&&!on(x+1,oy)){nx.clear();for(auto&[k,v]:cur){Key q=k;uint64_t z=v;if(q[3]>>i&1){z*=w.AD;q[3]&=~(1<<i);}nx[q]+=z;}swap(cur,nx);}} }
   map<array<int,3>,vector<uint64_t>> acc;for(auto&[k,v]:cur){auto&c=acc[{k[3],k[2],wgOf[k[0]]}];if((int)c.size()<=k[1])c.resize(k[1]+1,0);c[k[1]]+=v;}
   for(auto&[k,c]:acc)col[in][k[0]][k[1]].push_back({k[2],c});
  }}
 // sum over positions with the safe king on (kx,ky); returned value must be divided by AD^R GD^H AN^8 GN^8
 bool useK=true,useB=true;
 vector<T> bins; // if nonempty size, run() adds the (n,Ew,Eb,j) masses here (still scaled by AD^R GD^H)
 T run(int kx,int ky,int&R,int&H){ auto on=[](int a,int b){return a>=0&&a<8&&b>=0&&b<8;}; R=H=0;int init=0;for(int dx=-1;dx<2;dx++)for(int dy=-1;dy<2;dy++)if(dx||dy)if(on(kx+dx,ky+dy)){R++;if(dx==1)init|=dy==1?1:dy==0?2:4;}
  for(int a:{1,2})for(int s:{-1,1})for(int t:{-1,1})if(on(kx+s*a,ky+t*(3-a)))H++;
  const int N=31; vector<T> cur(ps[0].size()*16*N,T(0)),nx; cur[(0*16+7*2+0)*N]=T(1); Col col; // left canonical bits = 7
  for(int x=0;x<8;x++){column(kx,ky,x,col,init);nx.assign(ps[x+1].size()*16*N,T(0));
   for(size_t s=0;s<ps[x].size();s++)for(int in=0;in<8;in++)for(int ek=0;ek<2;ek++){T*src=&cur[(s*16+in*2+ek)*N];int lo=N,hi=-1;for(int n=0;n<N;n++)if(!src[n].zero()){lo=min(lo,n);hi=n;}if(hi<0)continue;
     for(int out=0;out<8;out++)for(int de=0;de+ek<2;de++)for(auto&en:col[in][out][de]){int t=tr[x][s][en.wg];if(t<0)continue;T*dst=&nx[(t*16+out*2+ek+de)*N];int tot=30-ps[x+1][t][1]-ps[x+1][t][2];
       for(size_t i=0;i<en.c.size();i++)if(en.c[i])for(int n=lo;n<=hi&&n+(int)i<=tot;n++)dst[n+i]+=src[n]*en.c[i];}}
   swap(cur,nx);}
  T sum(0); for(size_t s=0;s<ps[8].size();s++){auto&q=ps[8][s];int k=triv?0:K.outv[q[0]];for(int out=0;out<8;out++){T*src=&cur[(s*16+out*2+1)*N];for(int n=0;n<N;n++)if(!src[n].zero()){int c=30-q[1]-q[2]-n-nforced;if(c<0)continue;if(useK&&k>c)continue;int j=max(8-c-q[3],0);if(!useB)j=0;if(!bins.empty()){if(n<=14-nforced+16-q[1]-q[2]&&j<9)bins[ci(n,8-q[1],8-q[2],j)]+=src[n];continue;}const T&cc=C[ci(n,8-q[1],8-q[2],j)];if(!cc.zero())sum+=mul(src[n],cc);}}}
  return sum;}
 static Dbl mul(const Dbl&a,const Dbl&b){return Dbl(a.v*b.v);}
 static U256 mul(const U256&a,const U256&b){U256 r;U256 t=a;for(int i=0;i<4;i++){if(b.a[i]){U256 p=t*b.a[i];r+=p;}if(i<3){bool rest=false;for(int k=i+1;k<4;k++)if(b.a[k])rest=true;if(!rest)break;if(t.a[3]){fprintf(stderr,"overflow\n");abort();}t.a[3]=t.a[2];t.a[2]=t.a[1];t.a[1]=t.a[0];t.a[0]=0;}}return r;}
};
