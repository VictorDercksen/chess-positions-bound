// 8x8: Inv with the home cage lemma T6 only (exact experiment X1 T6): bishops outside a closed home cage count fully as promoted
#include <bits/stdc++.h>
using namespace std;
int main(){string line;while(getline(cin,line)){string b;stringstream ss(line);ss>>b;char B[64];memset(B,'.',64);int y=7,x=0;for(char ch:b){if(ch=='/'){y--;x=0;}else if(isdigit(ch))x+=ch-'0';else B[y*8+x++]=ch;}
 int n[128]={0},d[128]={0},men=0;for(int s=0;s<64;s++)if(B[s]!='.'){men++;n[(int)B[s]]++;if(((s&7)+(s>>3))%2==0)d[(int)B[s]]++;}
 auto m=[](int a,int b){return max(a-b,0);};int u[2];
 for(int c=0;c<2;c++){auto C=[&](char k){return (int)(c?k:(char)toupper(k));};int r0=c?56:0,r1=c?48:8;char p=C('p'),bi=C('b');int D=d[(int)bi],L=n[(int)bi]-D;
  auto ex=[&](int home,int cnt){bool cage=B[r1+home-1]==p&&B[r1+home+1]==p;if(cage)return cnt-(B[r0+home]==bi);return m(cnt,1);};
  // c1 dark, f1 light; c8 light, f8 dark
  int e=c?ex(5,D)+ex(2,L):ex(2,D)+ex(5,L);u[c]=n[C('p')]+m(n[C('q')],1)+m(n[C('r')],2)+m(n[C('n')],2)+e;}
 int f=0;for(x=0;x<8;x++){int w=0;for(y=0;y<8;y++){if(B[y*8+x]=='P')w++;else if(B[y*8+x]=='p'&&w){w--;f++;}}}
 puts(u[0]<=8&&u[1]<=8&&men+u[0]+u[1]<=40+f?"1":"0");}}
