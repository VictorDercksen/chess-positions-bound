// Monte Carlo check of count1.cpp for one class of king pairs: membership of V1 evaluated directly from the definition.
#define main main_
#include "count1.cpp"
#undef main
int main(int argc,char**argv){auto cl=readD(argv[1]);int f=atoi(argv[2]);long long N=atoll(argv[3]);mt19937_64 rng(99);vector<int> I;for(size_t i=0;i<cl.size();i++)if(cl[i].a==cl[f].a&&cl[i].b==cl[f].b)I.push_back(i);int a=cl[f].a,b=cl[f].b;vector<double> hit(I.size(),0);
 for(long long it=0;it<N;it++){signed char h[64];memset(h,-1,64);h[a]=100;h[b]=101;int fr[62],n=0;for(int s=0;s<64;s++)if(h[s]<0)fr[n++]=s;int cn[2][5]={},nw=0;for(int i=0;i<26;i++){int j=i+rng()%(62-i);swap(fr[i],fr[j]);int x=rng()&7;h[fr[i]]=x;int c=x>>2,k=x&3;nw+=c==0;cn[c][k==2?3+((fr[i]%8+fr[i]/8)&1):k==3?2:k]++;}
   if(nw<11||nw>15)continue;bool ok=true;for(int c=0;c<2;c++)if(cn[c][0]<1||cn[c][1]<2||cn[c][2]<2||cn[c][3]<1||cn[c][4]<1)ok=false;if(!ok||cn[0][3]+cn[1][3]>4||cn[0][4]+cn[1][4]>4)continue;
   for(int s=0;s<64&&ok;s++)if((cl[f].K[0].z>>s&1&&h[s]==7)||(cl[f].K[1].z>>s&1&&h[s]==3))ok=false;if(!ok)continue;
   for(size_t q=0;q<I.size();q++){auto&c=cl[I[q]];const RowC*R[2]={0,0};for(int i=0;i<2;i++){auto&K=c.K[i];string st;int g=-1;bool good=true;for(size_t r=0;r<K.r.size()&&good;r++){auto&Y=K.r[r];int j=0,m=-1,len=Y.sq.size();while(j<len){m=h[Y.sq[j]];if(m>=0)break;j++;}if(j==len){if(Y.L<len)good=false;st+='8';continue;}if(j+1>Y.L){good=false;break;}int k=m&3;bool own=m<100&&(m>>2)==i,sl=own&&(k==0||k==(Y.d%2?2:1));bool at=m<100&&!own&&(k==0||k==(Y.d%2?2:1));if(at||m>=100){good=false;break;}
             if(j==0){if(sl&&Y.L>=2&&h[Y.sq[1]]<0&&g<0)g=r;st+='0';}else if(sl){if(g<0)g=r;st+='0';}else st+=char('1'+j);}
           if(!good||g<0)break;auto t=c.T[i].find(st+(char)('A'+g));if(t==c.T[i].end())break;R[i]=&t->second;}
      if(!R[0]||!R[1])continue;int nC=0,cnt[2][4]={};for(int s=0;s<64;s++)if(c.C0>>s&1&&h[s]>=0){nC++;cnt[h[s]>>2][h[s]&3]++;}if(nC+pc(R[0]->X)+pc(R[1]->X)>c.A0)break;
      if(!pred(cnt[0][0],cnt[0][1],cnt[0][3],R[0]->u,R[0]->u1,R[0]->u1?R[0]->acc:11)||!pred(cnt[1][0],cnt[1][1],cnt[1][3],R[1]->u,R[1]->u1,R[1]->u1?R[1]->acc:11))break;
      bool sp=false;for(u64 w:c.W){int m=0,d=0,l=0;for(int s=0;s<64;s++)if(w>>s&1&&h[s]>=0){m++;if((h[s]&3)==2){if((s%8+s/8)%2)l++;else d++;}}if(m<=5&&d<=3&&l<=3)sp=true;}if(sp)hit[q]++;break;}}
 double unit=2.0*cl[f].orb*exp(lgamma(63)-lgamma(27)-lgamma(37))*pow(8,26)/N;double t=0;for(size_t q=0;q<I.size();q++){t+=hit[q];printf("config %d: %.4e +- %.1e\n",I[q],hit[q]*unit,sqrt(hit[q])*unit);}printf("total %.4e\n",t*unit);}
