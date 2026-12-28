// own checks of W3 and W4 on exact placements
#include "win.hpp"
vector<Con> L;map<Con,int> id;vector<size_t> off;vector<u8> gd[2];
int main(){L=allCon();size_t s=0;vector<u64>P,Q;for(size_t i=0;i<L.size();i++){id[L[i]]=i;}
 {ifstream f("tab0.txt");string l;size_t n;string c;size_t g;off.resize(L.size());for(size_t i=0;i<L.size();i++){f>>c>>n>>g;off[i]=s;s+=n;}}
 for(int g=0;g<2;g++){string f=string("good")+char('0'+g)+".bin";gd[g].resize(s);FILE*h=fopen(f.c_str(),"rb");if(fread(&gd[g][0],1,s,h)!=s){puts("short");return 1;}fclose(h);}
 auto bad=[](int a,int b){a&=3;b&=3;return a==b&&a;};
 // W3
 long n3=0,f3=0;
 for(size_t i=0;i<L.size();i++){const Con&c=L[i];if(tot(c)>4||tot(c)<2)continue;
  vector<pair<int,int>> prs;for(int w=0;w<4;w++)for(int b=4;b<8;b++)if(c[w]&&c[b]&&!bad(w,b)){Con o=c;o[w]--;o[b]--;if(o[1]+o[5]<=2&&o[2]+o[6]<=2)prs.push_back({w,b});}
  if(prs.empty())continue;enumP(c,P);
  for(int x=0;x<8;x++){Con cx=c;cx[x]++;if(cx[1]+cx[5]>3||cx[2]+cx[6]>3)continue;
   bool mem=false;for(int w=0;w<4;w++)for(int b=4;b<8;b++)if(cx[w]&&cx[b]&&!bad(w,b)){Con o=cx;o[w]--;o[b]--;if(o[1]+o[5]<=2&&o[2]+o[6]<=2)mem=true;}
   int j=id[cx];enumP(cx,Q);
   for(auto&pr:prs){int z=(x>>2)?pr.first:pr.second;for(int l=0;l<12;l++){if(!fits(x,l))continue;n3++;bool ok=false;
     for(size_t a=0;a<P.size()&&!ok;a++){if(!gd[0][off[i]+a]||nib(P[a],l))continue;long r=rankK(Q,P[a]|setn(l,x+1));if(r<0||!gd[0][off[j]+r])continue;
       moves(P[a],z>>2,[&](u64 k,int u,int v){if(ok||v==l||nib(P[a],u)!=z+1)return;long r2=rankK(Q,k|setn(l,x+1));if(r2>=0&&gd[0][off[j]+r2]){ok=true;}});}
     if(!ok||!mem){f3++;if(f3<10){printf("W3 fail ");for(int q:c)printf("%d",q);printf(" pair %d %d x %d l %d mem %d\n",pr.first,pr.second,x,l,mem);}}}}}}
 printf("W3 cases %ld fails %ld\n",n3,f3);fflush(stdout);
 // W4, x white (black by symmetry)
 long n4=0,f4=0,fn=0;map<int,vector<u64>> cache;
 for(size_t i=0;i<L.size();i++){const Con&c=L[i];if(tot(c)>6||tot(c)<2)continue;vector<array<int,2>> need;
  for(int x=0;x<4;x++)if(c[x]){bool v=false;for(int y=4;y<8;y++)if(c[y]){if((x==1&&y==5)||(x==2&&y==6))continue;Con o=c;o[x]--;o[y]--;if(o[1]+o[5]>2||o[2]+o[6]>2)continue;if(x==3&&y==7&&tot(o)==o[3]+o[7])continue;v=true;}
    if(!v)continue;for(int e=0;e<12;e++)if(fits(x,e))need.push_back({x,e});}
  if(need.empty())continue;enumP(c,P);n4+=need.size();vector<char> done(48,0);
  for(int x=0;x<4;x++){bool any=false;for(auto&a:need)any|=a[0]==x;if(!any)continue;Con d=c;d[x]--;int j=id[d];enumP(d,Q);int left=0;for(auto&a:need)left+=a[0]==x;
    for(size_t a=0;a<P.size()&&left;a++){if(!gd[0][off[i]+a])continue;for(int e=0;e<12;e++)if(nib(P[a],e)==x+1&&!done[x*12+e]){long r=rankK(Q,P[a]&~setn(e,15));if(gd[1][off[j]+r]){done[x*12+e]=1;left--;}}}}
  for(auto&a:need)if(!done[a[0]*12+a[1]]){f4++;if(f4<30){printf("W4 fail ");for(int q:c)printf("%d",q);printf(" x %d e %d\n",a[0],a[1]);}}}
 printf("W4 cases %ld fails %ld\n",n4,f4);}
