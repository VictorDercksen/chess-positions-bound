// four local prohibitions: own bishop in a home corner behind its own home pawn (a1/b2, h1/g2, a8/b7, h8/g7)
#include <bits/stdc++.h>
using namespace std;int main(){string l;while(getline(cin,l)){char B[64];memset(B,'.',64);int y=7,x=0;for(char c:l.substr(0,l.find(' '))){if(c=='/'){y--;x=0;}else if(isdigit(c))x+=c-'0';else B[y*8+x++]=c;}
 bool bad=(B[0]=='B'&&B[9]=='P')||(B[7]=='B'&&B[14]=='P')||(B[56]=='b'&&B[49]=='p')||(B[63]=='b'&&B[54]=='p');puts(bad?"0":"1");}}
