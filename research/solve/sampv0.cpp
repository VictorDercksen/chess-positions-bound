// uniform random members of V0 (kings a1, a8; white to move), from the text definition; independent of count.cpp.
// prints FEN and whether the window f1-h4 alone satisfies the window condition
#include <bits/stdc++.h>
using namespace std;static int sq(const char*p){return p[0]-'a'+8*(p[1]-'1');}
int main(int a,char**v){long want=atol(v[1]);mt19937_64 g(atoi(v[2]));int nb[6]={sq("b1"),sq("a2"),sq("b2"),sq("b8"),sq("a7"),sq("b7")},bh[6]={sq("c1"),sq("a3"),sq("c3"),sq("c8"),sq("a6"),sq("c6")};vector<int>o;for(int s=0;s<64;s++)if(s!=0&&s!=56&&!count(nb,nb+6,s))o.push_back(s);
 const char*K="QRNB";long got=0,tr=0;while(got<want){tr++;int b[64];fill(b,b+64,-1);bool ok=true,T[2]={0,0};for(int i=0;i<6&&ok;i++){int x=g()&7;b[nb[i]]=x;int side=i/3,c=x>>2,k=x&3;bool dg=i%3==2,ln=k==0||(k==1&&!dg)||(k==3&&dg);if(c!=side&&ln)ok=false;}if(!ok)continue;
  for(int i=0;i<20;i++){int j=i+g()%(o.size()-i);swap(o[i],o[j]);b[o[i]]=g()&7;}
  for(int i=0;i<6;i++){int x=b[nb[i]],side=i/3,k=x&3;bool dg=i%3==2,ln=k==0||(k==1&&!dg)||(k==3&&dg);if((x>>2)==side&&ln&&b[bh[i]]<0)T[side]=true;}if(!T[0]||!T[1])continue;
  if(b[sq("b3")]==6||b[sq("c2")]==6||b[sq("b6")]==2||b[sq("c7")]==2)continue;int n[2][5]={},w=0;for(int s=0;s<64;s++)if(b[s]>=0){int c=b[s]>>2,k=b[s]&3;w+=c==0;n[c][k==3?3+(s%8+s/8)%2:k]++;}w++;if(w<12||w>16)continue;
  for(int c=0;c<2;c++)if(n[c][0]<1||n[c][1]<2||n[c][2]<2||n[c][3]<1||n[c][4]<1)ok=false;if(!ok||n[0][3]+n[1][3]>4||n[0][4]+n[1][4]>4)continue;
  auto W=[&](int r0){int m=0,d=0,l=0;for(int r=r0;r<r0+4;r++)for(int f=5;f<8;f++){int x=b[8*r+f];if(x<0)continue;m++;if((x&3)==3)((f+r)%2?l:d)++;}return m<=5&&d<=3&&l<=3;};bool w1=W(0),w2=W(4);if(!w1&&!w2)continue;got++;
  string s;for(int r=7;r>=0;r--){int e=0;for(int f=0;f<8;f++){int q=8*r+f;char c=0;if(q==0)c='K';else if(q==56)c='k';else if(b[q]>=0)c=(b[q]>>2)?tolower(K[b[q]&3]):K[b[q]&3];if(!c)e++;else{if(e)s+=char('0'+e);e=0;s+=c;}}if(e)s+=char('0'+e);if(r)s+='/';}
  printf("%s w - - 0 1 %d\n",s.c_str(),w1);}cerr<<"tries "<<tr<<"\n";}
