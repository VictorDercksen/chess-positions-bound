// exact test of the region lemma conclusion on small boards: w x h, m distinguishable men, random kinds (<=4 bishops per colour).
// counts components, and components containing a placement with a "start window" (free 3x4/4x3 window, <=5 men, <=3 bishops per colour)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
using namespace std; int w,h,m,n; 
int main(int c,char**v){w=atoi(v[1]);h=atoi(v[2]);m=atoi(v[3]);int T=atoi(v[4]);n=w*h;mt19937 g(atoi(v[5])); size_t N=1;for(int i=0;i<m;i++)N*=n; vector<bool> seen; vector<unsigned> st;
 vector<unsigned> win; for(int o=0;o<2;o++){int H=o?4:3,WW=o?3:4;for(int r=0;r+H<=h;r++)for(int f=0;f+WW<=w;f++){unsigned x=0;for(int i=0;i<H;i++)for(int j=0;j<WW;j++)x|=1u<<((r+i)*w+f+j);win.push_back(x);}}
 for(int t=0;t<T;t++){ string k;int d,l;do{k="";d=l=0;for(int i=0;i<m;i++){k+="QRNDLDLN"[g()%8];d+=k.back()=='D';l+=k.back()=='L';}}while(d>4||l>4);
  seen.assign(N,false); vector<size_t> pw(m,1);for(int i=1;i<m;i++)pw[i]=pw[i-1]*n; long long comps=0,sc=0,tot=0,totst=0,big=0; vector<int> p(m);
  auto okk=[&](char q,int s){int dk=(s%w+s/w)%2==0;return q=='D'?dk:q=='L'?!dk:true;};
  for(size_t x=0;x<N;x++){ if(seen[x])continue; size_t y=x;unsigned occ=0;bool ok=true;for(int i=0;i<m&&ok;i++){int s=y%n;y/=n;if(occ>>s&1||!okk(k[i],s))ok=false;occ|=1u<<s;} if(!ok)continue;
   comps++;long long sz=0,ss=0;st.clear();st.push_back(x);seen[x]=true;
   while(!st.empty()){size_t z=st.back();st.pop_back();sz++;y=z;occ=0;unsigned D=0,L=0;for(int i=0;i<m;i++){p[i]=y%n;y/=n;occ|=1u<<p[i];if(k[i]=='D')D|=1u<<p[i];if(k[i]=='L')L|=1u<<p[i];}
    for(unsigned W:win)if(__builtin_popcount(W&occ)<=5&&__builtin_popcount(W&D)<=3&&__builtin_popcount(W&L)<=3){ss++;break;}
    for(int i=0;i<m;i++){int r=p[i]/w,f=p[i]%w;auto go=[&](int s){size_t q=z+(size_t)((long long)(s-p[i])*(long long)pw[i]);if(!seen[q]){seen[q]=true;st.push_back(q);}};
     if(k[i]=='N'){for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if(a*a+b*b==5){int R=r+a,F=f+b;if(R>=0&&F>=0&&R<h&&F<w&&!(occ>>(R*w+F)&1))go(R*w+F);}}
     else for(int a=-1;a<2;a++)for(int b=-1;b<2;b++){if(!a&&!b)continue;bool ro=!a||!b;if(k[i]=='R'&&!ro)continue;if((k[i]=='D'||k[i]=='L')&&ro)continue;int R=r+a,F=f+b;while(R>=0&&F>=0&&R<h&&F<w&&!(occ>>(R*w+F)&1)){go(R*w+F);R+=a;F+=b;}}}}
   tot+=sz;totst+=ss;if(ss)sc++;if(sz>big)big=sz;}
  printf("%dx%d %s placements %lld components %lld, with start window: placements %lld components %lld\n",w,h,k.c_str(),tot,comps,totst,sc);fflush(stdout);}
}
