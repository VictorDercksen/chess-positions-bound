// learn boxes from one sample. args: file k reps seed part parts maxlines. output: turn mode kw kb log10prob 64 masks
#include "box.hpp"
static double pr_[64][13];
int main(int a,char**v){tab();ifstream f(v[1]);int k=atoi(v[2]),reps=atoi(v[3]);mt19937 g(atoi(v[4])+atoi(v[5]));int part=atoi(v[5]),parts=atoi(v[6]),mx=atoi(v[7]);
 vector<string>S;string s;while(getline(f,s))S.push_back(s);
 for(auto&q:pr_)for(double&x:q)x=1;for(auto&s:S){Bx b;int t;fenBox(s,b,t);for(int q=0;q<64;q++)pr_[q][__builtin_ctz(b.m[q])]++;}
 for(auto&q:pr_){double z=0;for(double x:q)z+=x;for(double&x:q)x/=z;}
 // average over the symmetries used: mirror files, colour swap with rank flip
 double p2[64][13];for(int q=0;q<64;q++)for(int c=0;c<13;c++){int c2=c==0?0:c<7?c+6:c-6;p2[q][c]=(pr_[q][c]+pr_[q^7][c]+pr_[q^56][c2]+pr_[q^63][c2])/4;}
 for(int i=part;i<(int)S.size()&&i<mx;i+=parts){Bx b;int t;fenBox(S[i],b,t);
  int mode=-1;auto pr=[&](const Bx&x,int m){cnt=0;capn=20000;return m?lost(x,t,k,0):(bool)win(x,t,k);};
  if(pr(b,0))mode=0;else if(pr(b,1))mode=1;if(mode<0)continue;int wc=mode?t^1:t,kq=b.k[wc],KC=wc?12:6;b.k[wc]=-1;if(!pr(b,mode)){b.k[wc]=kq;continue;}int lq=b.k[wc^1];double bl=-1e9;Bx bb;
  for(int r=0;r<reps;r++){Bx x=b;vector<pair<double,pair<int,int>>>o;for(int q=0;q<64;q++)if(q!=lq)for(int c=0;c<13;c++)if((c==KC||(c!=6&&c!=12))&&!((c==1||c==7)&&(q<8||q>55))){double u=(g()%1000000+1)/1000001.;o.push_back({-p2[q][c]*pow(u,r?1.0:0.0),{q,c}});}
   sort(o.begin(),o.end());for(auto&e:o){int q=e.second.first;M z=x.m[q]|1<<e.second.second;if(z==x.m[q])continue;Bx y=x;y.m[q]=z;if(pr(y,mode))x=y;}
   double l=0;for(int q=0;q<64;q++)if(q!=lq){double z=0,w=0;for(int c=0;c<13;c++)if(c==KC||(c!=6&&c!=12)){w+=p2[q][c];if(x.m[q]>>c&1)z+=p2[q][c];}l+=log10(z/w);}
   if(l>bl)bl=l,bb=x;}
  printf("%d %d %d %d %.3f",t,mode,b.k[0],b.k[1],bl);for(int q=0;q<64;q++)printf(" %x",bb.m[q]);puts("");}
}
