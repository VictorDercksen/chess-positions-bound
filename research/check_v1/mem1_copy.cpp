// (part of) count8.cpp for one class of king pairs: membership of V1 evaluated directly from the definition.
#define main main_
#include "count8.cpp"
#undef main

static const char*CF;
// Membership test for V1.  usage: mem1 classV1.txt fenfile [column of the board field, default 0] [s = sample mode: count seed]
static const char*START="a1g1 a1h1 a1h2 a1h4 a1h5 a1h7 a1h8 b1h2 b1h4 b1h5 b1h7 b1b8 b1d8 b1e8 b1g8 d1h5 ";
static vector<Cls> cl;static map<pair<int,int>,vector<int>> by;
// h[s]: -1 empty, 0..3 white Q R B N, 4..7 black, 100, 101 kings.  Returns the number of the configuration or -1, -2 class of men, -3 kings, -4 number of men of a b-class, -5 knights/attack
static int member(const int*o){int kw=-1,kb=-1;for(int s=0;s<64;s++){if(o[s]==100)kw=s;if(o[s]==101)kb=s;}if(kw<0||kb<0)return -2;int cn[2][5]={},nw=0,n=0;for(int s=0;s<64;s++)if(o[s]>=0&&o[s]<100){n++;int x=o[s],c=x>>2,k=x&3;nw+=c==0;cn[c][k==2?3+((s%8+s/8)&1):k==3?2:k]++;}
  if(n!=26||nw<11||nw>15)return -2;for(int c=0;c<2;c++)if(cn[c][0]<1||cn[c][1]<2||cn[c][2]<2||cn[c][3]<1||cn[c][4]<1)return -2;if(cn[0][3]+cn[1][3]>4||cn[0][4]+cn[1][4]>4)return -2;
  if(!edge(kw)||!edge(kb))return -3;int G=-1,sw=0;const vector<int>*I=0;for(int g=0;g<8&&!I;g++)for(int s=0;s<2&&!I;s++){auto it=by.find(s?make_pair(symm(kb,g),symm(kw,g)):make_pair(symm(kw,g),symm(kb,g)));if(it!=by.end()){I=&it->second;G=g;sw=s;}}if(!I)return -3;
  auto&c0=cl[(*I)[0]];bool bt=c0.a==1;if(bt&&(nw<12||nw>14))return -4;int h[64];for(int s=0;s<64;s++){int m=o[s];if(sw&&m>=0)m=m>=100?201-m:m^4;h[symm(s,G)]=m;}
  for(int s=0;s<64;s++)if((c0.K[0].z>>s&1&&h[s]==7)||(c0.K[1].z>>s&1&&h[s]==3))return -5;
   for(size_t q=0;q<I->size();q++){auto&c=cl[(*I)[q]];const RowC*R[2]={0,0};for(int i=0;i<2;i++){auto&K=c.K[i];string st;int g=-1;bool good=true;for(size_t r=0;r<K.r.size()&&good;r++){auto&Y=K.r[r];int j=0,m=-1,len=Y.sq.size();while(j<len){m=h[Y.sq[j]];if(m>=0)break;j++;}if(j==len){if(Y.L<len)good=false;st+='8';continue;}if(j+1>Y.L){good=false;break;}int k=m&3;bool own=m<100&&(m>>2)==i,sl=own&&(k==0||k==(Y.d%2?2:1));bool at=m<100&&!own&&(k==0||k==(Y.d%2?2:1));if(at||m>=100){good=false;break;}
             if(j==0){if(sl&&Y.L>=2&&h[Y.sq[1]]<0&&g<0)g=r;st+='0';}else if(sl){if(g<0)g=r;st+='0';}else st+=char('1'+j);}
           if(!good||g<0)break;auto t=c.T[i].find(st+(char)('A'+g));if(t==c.T[i].end())break;R[i]=&t->second;}
      if(!R[0]||!R[1])continue;int nC=0,cnt[2][4]={};for(int s=0;s<64;s++)if(c.C0>>s&1&&h[s]>=0){nC++;cnt[h[s]>>2][h[s]&3]++;}if(nC+pc(R[0]->X)+pc(R[1]->X)>c.A0)break;
      if(!pred(cnt[0][0],cnt[0][1],cnt[0][3],R[0]->u,R[0]->u1,R[0]->u1?R[0]->acc:11)||!pred(cnt[1][0],cnt[1][1],cnt[1][3],R[1]->u,R[1]->u1,R[1]->u1?R[1]->acc:11))break;
      bool sp=false;for(u64 w:c.W){int m=0,d=0,l=0;for(int s=0;s<64;s++)if(w>>s&1&&h[s]>=0){m++;if((h[s]&3)==2){if((s%8+s/8)%2)l++;else d++;}}if(m<=5&&d<=3&&l<=3)sp=true;}if(!sp)break;return (*I)[q];}
  return -1;}

static void rd2(){cl=readD(CF);for(size_t i=0;i<cl.size();i++){char t[8];sprintf(t,"%c%d%c%d",'a'+cl[i].a%8,cl[i].a/8+1,'a'+cl[i].b%8,cl[i].b/8+1);if(strstr(START,t)&&cl[i].T[0].size()&&cl[i].T[1].size())by[{cl[i].a,cl[i].b}].push_back(i);}}
static void fen(const int*h,char*out){for(int y=7;y>=0;y--){int e=0;for(int x=0;x<8;x++){int m=h[y*8+x];if(m<0){e++;continue;}if(e)*out++='0'+e;e=0;char ch=m>=100?'K':"QRBN"[m&3];if(m==101||(m<100&&m>3))ch=tolower(ch);*out++=ch;}if(e)*out++='0'+e;if(y)*out++='/';}*out=0;}
int main_m(int argc,char**argv){::CF=argv[1];rd2();string A=argv[2];
 if(A=="s"){int want=atoi(argv[3]);mt19937_64 rng(atoi(argv[4]));bool uni=argc>5;vector<int> E;for(int s=0;s<64;s++)if(edge(s))E.push_back(s);long long tried=0;int got=0;map<int,int> H;while(got<want){int h[64];for(int&x:h)x=-1;int a=E[rng()%28],b=E[rng()%28];if(cheb(a,b)<4)continue;h[a]=100;h[b]=101;int fr[62],n=0;for(int s=0;s<64;s++)if(h[s]<0)fr[n++]=s;for(int i=0;i<26;i++){int j=i+rng()%(62-i);swap(fr[i],fr[j]);h[fr[i]]=rng()&7;}tried++;int r=member(h);if(r<0)continue;char f[100];fen(h,f);printf("%s w - - ; config %d\n",f,r);got++;}
   fprintf(stderr,"tried %lld members %d\n",tried,got);return 0;}
 int col=argc>3?atoi(argv[3]):0;ifstream f(A);string l;map<int,int> H;long long n=0;while(getline(f,l)){istringstream is(l);string t;for(int i=0;i<=col;i++)is>>t;int h[64];for(int&x:h)x=-1;int y=7,x=0;bool pawn=false;for(char ch:t){if(ch=='/'){y--;x=0;}else if(isdigit(ch))x+=ch-'0';else{int k=string("QRBN").find(toupper(ch));bool bl=islower(ch);int s=y*8+x;if(toupper(ch)=='K')h[s]=bl?101:100;else if(toupper(ch)=='P')pawn=true;else h[s]=k+(bl?4:0);x++;}}n++;int r=pawn?-2:member(h);H[r]++;if(r>=0&&n<=2000)printf("line %lld config %d\n",n,r);else if(r>=0)printf("MEMBER %s\n",l.c_str());}
 printf("lines %lld:",n);for(auto&t:H)printf(" [%d] %d",t.first,t.second);puts("");}
