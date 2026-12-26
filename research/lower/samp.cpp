#include "frc2.hpp"
// reads FENs; classify
int dx8[8]={1,1,0,-1,-1,-1,0,1},dy8[8]={0,1,1,1,0,-1,-1,-1};
int main(int argc,char**argv){int maxbad=atoi(argv[1]);int useZ=atoi(argv[2]);loadCT("comp5.txt","comp6.txt");initWin();initAdj();string l;map<string,int> C;int shown=0;
 while(getline(cin,l)){istringstream is(l);string w,lab,b,t,c,e;is>>w>>lab>>b>>t>>c>>e;if(lab!="L")continue;C["0 all"]++;if(c!="-"||e!="-")continue;char g[64];memset(g,0,64);int x=0,y=7,nm=0;for(char ch:b){if(ch=='/'){y--;x=0;}else if(isdigit(ch))x+=ch-'0';else{g[y*8+x]=ch;x++;nm++;}}
  if(nm!=28)continue; // def0
  int cnt[2][5]={};u64 P=0;int np=0;for(int s=0;s<64;s++)if(g[s]){int col=islower(g[s])?1:0;char k=tolower(g[s]);if(k=='p'){P|=1ull<<s;np++;}else if(k=='q')cnt[col][0]++;else if(k=='r')cnt[col][1]++;else if(k=='n')cnt[col][2]++;else if(k=='b')cnt[col][3+((s%8+s/8)&1)]++;}
  bool ok=true;for(int i=0;i<2;i++)if(cnt[i][0]<1||cnt[i][1]<2||cnt[i][2]<2||cnt[i][3]<1||cnt[i][4]<1)ok=false;if(!ok)continue;C["1 F1"]++;
  int bd=cnt[0][3]+cnt[1][3],bl=cnt[0][4]+cnt[1][4];
  u64 F=P,E=0,Z=0,slid=0;int bad=0,open=0,sl[2]={0,0};bool chk=false;int K[2];for(int s=0;s<64;s++)if(g[s]=='K')K[0]=s;else if(g[s]=='k')K[1]=s;
  u64 occ=0;for(int s=0;s<64;s++)if(g[s])occ|=1ull<<s; u64 add=0,rem=0; u64 gad=0;int frozenmen=0;u64 zone[2]={0,0};
  for(int k=0;k<2&&!chk;k++){int kx=K[k]%8,ky=K[k]/8;F|=1ull<<K[k];
    static int KNx[8]={1,2,-1,-2,1,2,-1,-2},KNy[8]={2,1,2,1,-2,-1,-2,-1};
    for(int i=0;i<8;i++){int X=kx+KNx[i],Y=ky+KNy[i];if(X<0||Y<0||X>7||Y>7)continue;Z|=1ull<<(Y*8+X);char m=g[Y*8+X];if(tolower(m)=='n'&&(islower(m)?1:0)!=k)chk=true;}
    for(int d=0;d<8;d++){u64 em=0;int j=1;char m=0;int s=-1;while(1){int X=kx+j*dx8[d],Y=ky+j*dy8[d];if(X<0||Y<0||X>7||Y>7)break;s=Y*8+X;m=g[s];if(m)break;em|=1ull<<s;j++;}
      if(!m){if(em){E|=em;open++;zone[k]|=em;}continue;} zone[k]|=em|1ull<<s;
      int col=islower(m)?1:0;char kd=tolower(m);bool orth=d%2==0;bool att=kd=='q'||kd==(orth?'r':'b');
      if(col!=k){if(att||(j==1&&kd=='k')||(j==1&&kd=='p'&&!orth&&dy8[d]==(k==0?1:-1)))chk=true;}
      if(j==1)F|=1ull<<s;else if(col==k&&att){add|=1ull<<((ky+dy8[d])*8+kx+dx8[d]);rem|=1ull<<s;if(!sl[k])gad|=1ull<<((ky+2*dy8[d])*8+kx+2*dx8[d]);sl[k]++;}else{F|=1ull<<s;E|=em;bad++;}}}
  if(chk)continue;C["2 nocheck"]++;if(bd>3||bl>3)C["x too many bishops"]++;
  if(bad>maxbad)continue;C["3 bad<=max"]++;if(np<=3)C["3a np<=3"]++; if(zone[0]&zone[1])C["3b zones meet"]++;
  if(sl[0]&&sl[1])C["3c gadgets both"]++;
  u64 O=F|add|E|(useZ?Z:0)|gad;int n=nm-__builtin_popcountll((F)&(occ))-__builtin_popcountll(add);
  Res r=frc(O,n);C["4 code "+to_string(r.code)]++; if(r.code==0&&bd<=3&&bl<=3)C["5 ok and bishops"]++;
  if(shown<6&&r.code){shown++;printf("%s n=%d code %d parked %d\n",b.c_str(),n,r.code,r.parked);for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int s=y*8+x;putchar(F>>s&1?'F':add>>s&1?'A':gad>>s&1?'g':E>>s&1?'e':O>>s&1?'z':r.core>>s&1?'.':r.pocketLeft>>s&1?'X':'o');}puts("");}}
 }
 for(auto&k:C)printf("%s %d %.5f\n",k.first.c_str(),k.second,k.second/(double)C["0 all"]);}
