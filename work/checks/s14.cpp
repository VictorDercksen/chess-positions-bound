// S14, the four corners behind work/S14.md. Grade G5. Solves king and one man against king completely, for a white and
// for a black pawn, promotions included. Each colour has its own pass. No symmetry is used.
//   g++ -O3 -std=c++17 work/checks/s14.cpp -o /tmp/s14 && /tmp/s14      half a minute
#include <bits/stdc++.h>
using namespace std;enum{P,N,B,R,Q};
int C;// colour of the pawn side: 0 white
static inline bool adj(int a,int b){return a!=b&&max(abs(a%8-b%8),abs(a/8-b/8))<=1;}
bool att(int k,int s,int t,int ob){ // piece k on s attacks t, blocker ob
  int dx=t%8-s%8,dy=t/8-s/8;if(s==t)return false;
  if(k==P)return abs(dx)==1&&dy==(C?-1:1);if(k==N)return abs(dx*dy)==2;
  bool st=!dx||!dy,dg=abs(dx)==abs(dy);if(!((st&&k!=B)||(dg&&k!=R)))return false;
  int a=(dx>0)-(dx<0),b=(dy>0)-(dy<0);for(int x=s+a+8*b;x!=t;x+=a+8*b)if(x==ob)return false;return true;}
// state: strong king w, man kind k on m, weak king b, turn t (0 = pawn side moves)
int id(int w,int k,int m,int b,int t){return (((w*5+k)*64+m)*64+b)*2+t;}
bool val(int w,int k,int m,int b,int t){if(w==m||w==b||m==b||adj(w,b))return false;if(k==P&&(m/8==0||m/8==7))return false;return t==1||!att(k,m,b,w);}
int main(){const int S=64*5*64*64*2;
 for(C=0;C<2;C++){vector<signed char> win(S,0);vector<int> dummy;int states=0;
  auto succ=[&](int w,int k,int m,int b,int t,vector<int>&o){o.clear();int esc=0;
    if(t==0){for(int d=0;d<64;d++)if(adj(w,d)&&d!=m&&!adj(d,b)&&d!=b)o.push_back(id(d,k,m,b,1));
      if(k==P){int f=C?-8:8,x=m+f;if(x!=w&&x!=b){if(x/8==(C?0:7)){for(int q=N;q<=Q;q++)o.push_back(id(w,q,x,b,1));}else{o.push_back(id(w,P,x,b,1));int y=x+f;if(m/8==(C?6:1)&&y!=w&&y!=b)o.push_back(id(w,P,y,b,1));}}}
      else for(int d=0;d<64;d++)if(d!=w&&d!=b&&att(k,m,d,w)&&att(k,m,d,b))o.push_back(id(w,k,d,b,1));}
    else for(int d=0;d<64;d++)if(adj(b,d)&&d!=w&&!adj(d,w)){if(d==m){esc=1;continue;}if(!att(k,m,d,w))o.push_back(id(w,k,m,d,0));}
    return esc;};
  for(int w=0;w<64;w++)for(int k=0;k<5;k++)for(int m=0;m<64;m++)for(int b=0;b<64;b++)for(int t=0;t<2;t++)states+=val(w,k,m,b,t);
  bool ch=true;int it=0,mates=0,stale=0;vector<int>o;
  while(ch){ch=false;it++;for(int w=0;w<64;w++)for(int k=0;k<5;k++)for(int m=0;m<64;m++)for(int b=0;b<64;b++)for(int t=0;t<2;t++){if(!val(w,k,m,b,t))continue;int i=id(w,k,m,b,t);if(win[i])continue;
     int e=succ(w,k,m,b,t,o);bool v;if(t==0){v=false;for(int j:o)v|=win[j];}else{if(o.empty()&&!e){v=att(k,m,b,w);if(it==1){mates+=v;stale+=!v;}}else{v=!e;for(int j:o)v&=win[j];}}
     if(v){win[i]=1;ch=true;}}}
  printf("pawn side %s: states %d mates %d stalemates %d passes %d\n",C?"black":"white",states,mates,stale,it);
  for(int cf:{0,7}){int c=cf+(C?0:56),n=0,x=0;for(int w=0;w<64;w++)for(int r=1;r<7;r++)for(int t=0;t<2;t++){int m=8*r+cf;if(val(w,P,m,c,t)){n++;x+=win[id(w,P,m,c,t)];}}printf("  defender on %c%d, pawn on the same file: %d placements, %d lost\n",'a'+c%8,c/8+1,n,x);}
  int n=0,x=0;for(int w=0;w<64;w++)for(int r=1;r<7;r++)for(int t=0;t<2;t++){int m=8*r+1,c=1+(C?0:56);if(val(w,P,m,c,t)){n++;x+=win[id(w,P,m,c,t)];}}printf("  control, b-file: %d placements, %d lost\n",n,x);
  // wrong corner control
  n=x=0;for(int w=0;w<64;w++)for(int r=1;r<7;r++)for(int t=0;t<2;t++){int m=8*r,c=7+(C?0:56);if(val(w,P,m,c,t)){n++;x+=win[id(w,P,m,c,t)];}}printf("  control, a-pawn and the other corner: %d placements, %d lost\n",n,x);}
}
