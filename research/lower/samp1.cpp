// Monte Carlo check of count1.cpp for one class of king pairs: membership of V1 evaluated directly from the definition.
#define main main_
#include "count1.cpp"
#undef main

// random members of V1 as FEN lines: samp1 classfile count seed
int main(int argc,char**argv){auto cl=readD(argv[1]);int want=atoi(argv[2]);mt19937_64 rng(atoi(argv[3]));map<pair<int,int>,vector<int>> by;for(size_t i=0;i<cl.size();i++)by[{cl[i].a,cl[i].b}].push_back(i);vector<int> E;for(int s=0;s<64;s++)if(edge(s))E.push_back(s);int got=0;long long tried=0;
 while(got<want){int kw=E[rng()%28],kb=E[rng()%28];if(cheb(kw,kb)<3)continue;int G=-1,sw=0;const vector<int>*I=0;for(int g=0;g<8&&!I;g++)for(int s=0;s<2&&!I;s++){auto it=by.find(s?make_pair(symm(kb,g),symm(kw,g)):make_pair(symm(kw,g),symm(kb,g)));if(it!=by.end()){I=&it->second;G=g;sw=s;}}if(!I)continue;tried++;
   int inv[64];for(int s=0;s<64;s++)inv[symm(s,G)]=s;auto&c0=cl[(*I)[0]];int a=c0.a,b=c0.b;signed char h[64];memset(h,-1,64);h[a]=100;h[b]=101;int fr[62],n=0;for(int s=0;s<64;s++)if(h[s]<0)fr[n++]=s;int cn[2][5]={},nw=0;for(int i=0;i<26;i++){int j=i+rng()%(62-i);swap(fr[i],fr[j]);int x=rng()&7;h[fr[i]]=x;int c=x>>2,k=x&3;nw+=c==0;cn[c][k==2?3+((fr[i]%8+fr[i]/8)&1):k==3?2:k]++;}
   if(nw<11||nw>15)continue;bool ok=true;for(int c=0;c<2;c++)if(cn[c][0]<1||cn[c][1]<2||cn[c][2]<2||cn[c][3]<1||cn[c][4]<1)ok=false;if(!ok||cn[0][3]+cn[1][3]>4||cn[0][4]+cn[1][4]>4)continue;
   for(int s=0;s<64&&ok;s++)if((c0.K[0].z>>s&1&&h[s]==7)||(c0.K[1].z>>s&1&&h[s]==3))ok=false;if(!ok)continue;
   for(size_t q=0;q<I->size();q++){auto&c=cl[(*I)[q]];const RowC*R[2]={0,0};for(int i=0;i<2;i++){auto&K=c.K[i];string st;int g=-1;bool good=true;for(size_t r=0;r<K.r.size()&&good;r++){auto&Y=K.r[r];int j=0,m=-1,len=Y.sq.size();while(j<len){m=h[Y.sq[j]];if(m>=0)break;j++;}if(j==len){if(Y.L<len)good=false;st+='8';continue;}if(j+1>Y.L){good=false;break;}int k=m&3;bool own=m<100&&(m>>2)==i,sl=own&&(k==0||k==(Y.d%2?2:1));bool at=m<100&&!own&&(k==0||k==(Y.d%2?2:1));if(at||m>=100){good=false;break;}
             if(j==0){if(sl&&Y.L>=2&&h[Y.sq[1]]<0&&g<0)g=r;st+='0';}else if(sl){if(g<0)g=r;st+='0';}else st+=char('1'+j);}
           if(!good||g<0)break;auto t=c.T[i].find(st+(char)('A'+g));if(t==c.T[i].end())break;R[i]=&t->second;}
      if(!R[0]||!R[1])continue;int nC=0,cnt[2][4]={};for(int s=0;s<64;s++)if(c.C0>>s&1&&h[s]>=0){nC++;cnt[h[s]>>2][h[s]&3]++;}if(nC+pc(R[0]->X)+pc(R[1]->X)>c.A0)break;
      if(!pred(cnt[0][0],cnt[0][1],cnt[0][3],R[0]->u,R[0]->u1,R[0]->u1?R[0]->acc:11)||!pred(cnt[1][0],cnt[1][1],cnt[1][3],R[1]->u,R[1]->u1,R[1]->u1?R[1]->acc:11))break;
      bool sp=false;for(u64 w:c.W){int m=0,d=0,l=0;for(int s=0;s<64;s++)if(w>>s&1&&h[s]>=0){m++;if((h[s]&3)==2){if((s%8+s/8)%2)l++;else d++;}}if(m<=5&&d<=3&&l<=3)sp=true;}if(!sp)break;
      char o[64];memset(o,0,64);for(int s=0;s<64;s++)if(h[s]>=0){int m=h[s];int col=m>=100?m-100:m>>2;char ch=m>=100?'K':"QRBN"[m&3];if(sw)col^=1;o[inv[s]]=col?tolower(ch):ch;}
      for(int y=7;y>=0;y--){int e=0;for(int x=0;x<8;x++){char ch=o[y*8+x];if(!ch)e++;else{if(e)printf("%d",e);e=0;putchar(ch);}}if(e)printf("%d",e);if(y)putchar('/');}printf(" w - -\n");got++;break;}}
 fprintf(stderr,"tried %lld\n",tried);}
