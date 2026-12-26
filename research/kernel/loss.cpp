#include "board.hpp"
#include "count.hpp"
#include "exactlet.hpp"
int main(int argc,char**argv){int want=atoi(argv[1]);W w;Counter<Dbl> C(w,1,5);ExactLet X(C.L);ifstream in("survInv.txt");double wt;string l,b,t,c,e;double s0=0,s1=0,s2=0,sw=0;int cnt=0,line=0;double rmin=9;map<int,array<double,2>> byslack;
 while(in>>wt>>l>>b>>t>>c>>e){ if(++line%97)continue; Pos q;parse(b,t,q);if(c!="-"||e!="-")continue;if(C.K.eval(q.word)>32-q.men)continue;
  // orient: safe king = side not to move; if black to move flip vertically and swap colours
  char B[8][8];for(int y=0;y<8;y++)for(int x=0;x<8;x++){char ch=q.wtm?q.B[y][x]:q.B[7-y][x];if(!q.wtm&&ch!='.')ch=isupper(ch)?tolower(ch):toupper(ch);B[y][x]=ch;}int kx=q.kx,ky=q.wtm?q.ky:7-q.ky;int s=q.wtm?0:1;int Ew=8-q.p[s],Eb=8-q.p[1-s];int j=max(8-(32-q.men)-q.f,0);
  set<int> O,G,H;for(int dx=-1;dx<2;dx++)for(int dy=-1;dy<2;dy++)if(dx||dy){int x=kx+dx,y=ky+dy;while(on(x,y)&&B[y][x]=='.')x+=dx,y+=dy;if(on(x,y)&&!strchr("PpKk",B[y][x]))(dx&&dy?G:O).insert(y*8+x);}
  for(int a:{1,2})for(int u:{-1,1})for(int v:{-1,1}){int x=kx+u*a,y=ky+v*(3-a);if(on(x,y)&&!strchr("PpKk.",B[y][x]))H.insert(y*8+x);}
  int fs=0,fo=0,os=0,oo=0,g=G.size(),h=H.size(),n=0;for(int y=0;y<8;y++)for(int x=0;x<8;x++)if(!strchr("PpKk.",B[y][x])){n++;int id=y*8+x;bool same=(x+y+kx+ky)%2==0;if(O.count(id))(same?os:oo)++;else if(!G.count(id)&&!H.count(id))(same?fs:fo)++;}
  double ex=X.count(fs,os,g,fo,oo,h,Ew,Eb,j); vector<Letters::Tab> T;C.L.enemy(fs+fo,os+oo,g,h,T);double mx=0,own=0;for(size_t i=0;i<T.size();i++){double A=0;for(int k=0;k<16&&k<=n;k++)for(int z=0;z<=Ew;z++){int lim=min(Eb,Ew+Eb-j-z);for(int y=0;y<=lim;y++)A+=(double)T[i][k][z]*(double)C.L.beta[n-k][y];}mx=max(mx,A);if((int)i==fs*(os+oo+1)+os)own=A;}
  double cw=C.C[C.ci(n,Ew,Eb,j)].v/pow(3,8)/pow(7,8)*pow(.75,os+oo+g)*pow(.875,h);
  if(!(ex>0)){printf("zero? %s\n",b.c_str());continue;}
  if(own/ex<rmin)rmin=own/ex;sw+=wt;s0+=wt*own/ex;s1+=wt*mx/ex;s2+=wt*cw/ex;auto&z=byslack[j];z[0]+=wt;z[1]+=wt*cw/ex;if(++cnt>=want)break;}
 printf("n=%d own-split bound/true %.4f  max-split/true %.4f  weighted/true %.4f\n",cnt,s0/sw,s1/sw,s2/sw);printf("min own/true %.6f\n",rmin);for(auto&[j,z]:byslack)printf(" j=%d share %.3f ratio %.4f\n",j,z[0]/sw,z[1]/z[0]);}
