// own Monte Carlo of |V2q| (with "good placement"), all 18 classes; restartable: appends lines to mc.txt.  args seed0 blocks draws(1e6) per class and block
#include "memb.hpp"
int main(int c,char**v){init();loadBad();int s0=atoi(v[1]),bl=atoi(v[2]);double M=atof(v[3])*1e6;vector<array<int,2>> P;{ifstream f("../v2/pairs18.txt");int a,b;while(f>>a>>b)P.push_back({a,b});}long double U=1;for(int i=0;i<26;i++)U=U*(62-i)/(i+1)*8;
 set<string> done;{ifstream f("mc.txt");string l;while(getline(f,l)){istringstream is(l);string x,y;is>>x>>y;done.insert(x+" "+y);}}
 for(int k=s0;k<s0+bl;k++)for(size_t p=0;p<P.size();p++){string id=to_string(k)+" "+to_string(p);if(done.count(id))continue;mt19937_64 g(1000003ull*k+p);int a=P[p][0],b=P[p][1];set<int> o;for(int h=0;h<8;h++)for(int w=0;w<2;w++){int x=symq(a,h),y=symq(b,h);if(w)swap(x,y);o.insert(x*64+y);}long hit=0,cont=0;
  for(double i=0;i<M;i++){u64 r1=g(),r2=g();int cn[8]={},ty[26];for(int j=0;j<26;j++){int t=(j<21?r1>>(3*j):r2>>(3*(j-21)))&7;ty[j]=t;cn[t]++;}int w=cn[0]+cn[1]+cn[2]+cn[3];if(w<11||w>15||cn[2]<2||cn[6]<2||cn[2]+cn[6]>8||!cn[0]||!cn[4]||cn[1]<2||cn[5]<2||cn[3]<2||cn[7]<2||cn[3]>6||cn[7]>6||w-cn[2]<7||26-w-cn[6]<7)continue;
   int B[64];fill(B,B+64,-1);u64 occ=B1(a)|B1(b);for(int t:ty){int s;do{if(r2>>60==0)r2=g();s=g()>>58;}while(occ>>s&1);occ|=B1(s);B[s]=t;}int r=memb(B,a,b);if(r==0)hit++;if(r==7)cont++;}
  FILE*f=fopen("mc.txt","a");fprintf(f,"%d %zu %s%s draws %.0f orbit %zu members %ld content_only %ld U %.10Le\n",k,p,sq(a).c_str(),sq(b).c_str(),M,o.size(),hit,cont,U);fclose(f);}}
