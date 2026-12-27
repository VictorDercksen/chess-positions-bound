// complete search over quiet moves (officers and kings), single pawn steps back included, from hard members; limit on the component. strict alternation
#define FOR0
#include "e.hpp"
struct P{signed char b[64];int stm;};
static bool att(const signed char*b,int c,int t){int o=c*8;FOR(s,NA[t])if(b[s]==o+3)return true;FOR(s,KG[t])if(b[s]==o+4)return true;int x=t&7,y=(t>>3)+(c?1:-1);if(y>=0&&y<8)for(int d=-1;d<2;d+=2)if(x+d>=0&&x+d<8&&b[y*8+x+d]==o+5)return true;for(int d=0;d<8;d++)for(int j=0;j<RN[t][d];j++){int v=b[RY[t][d][j]];if(v<0)continue;if((v>>3)==c&&(v&7)<3&&la(d,v&7))return true;break;}return false;}
int main(int c,char**v){init();size_t lim=atoi(v[1]);string l;int n=0,closed=0;size_t mn=1e9;while(getline(cin,l)){string p(64,(char)-1);int y=7,x=0;size_t i=0;for(;l[i]!=' ';i++){char ch=l[i];if(ch=='/')y--,x=0;else if(isdigit(ch))x+=ch-'0';else{int k=string("QRBNKP").find(toupper(ch));p[y*8+x++]=k+(islower(ch)?8:0);}}p+=(char)(l[i+1]=='b');
  // backward play: the side that moved last (other side to move) takes back
  unordered_set<string> se={p};deque<string> q={p};while(!q.empty()&&se.size()<lim){string u=q.front();q.pop_front();int sd=1-u[64];signed char b[64];for(int s=0;s<64;s++)b[s]=u[s];auto go=[&](int s,int t){int k=b[s];b[s]=-1;b[t]=k;int wk=-1,bk=-1;for(int z=0;z<64;z++){if(b[z]==4)wk=z;if(b[z]==12)bk=z;}if(!att(b,1,wk)&&!att(b,0,bk)){string w=u;w[s]=(char)-1;w[t]=(char)k;w[64]=(char)sd;if(se.insert(w).second)q.push_back(w);}b[s]=k;b[t]=-1;};
   for(int s=0;s<64;s++)if(b[s]>=0&&(b[s]>>3)==sd){int k=b[s]&7;if(k==5){int t=s+(sd?8:-8);if(t>7&&t<56&&b[t]<0)go(s,t);}else if(k==3||k==4){FOR(t,k==3?NA[s]:KG[s])if(b[t]<0)go(s,t);}else for(int d=0;d<8;d++)if(la(d,k))for(int j=0;j<RN[s][d];j++){int t=RY[s][d][j];if(b[t]>=0)break;go(s,t);}}}
  n++;mn=min(mn,se.size());if(se.size()<lim){closed++;cout<<"CLOSED "<<se.size()<<" "<<l<<"\n";}}
 printf("positions %d, smallest component seen %zu, closed pockets below %zu: %d\n",n,mn,lim,closed);}
