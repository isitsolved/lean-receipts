#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
using namespace std;
using B=uint64_t;
struct Count{
 int n,m,t;B universe;array<array<B,40>,40> left{},right{},forbidRight{},forbidLeft{};uint64_t visited=0;set<string> answers;
 Count(int n,int t):n(n),m(n/2),t(t),universe((B(1)<<m)-1){
  for(int a=0;a<n;a++)for(int b=a+3;b<n;b+=3){
   int d=(b-a)/3;int row[4]={a,a+d,b-d,b};
   for(int omit=0;omit<4;omit++){
    array<int,3> ls{},rs{};int nl=0,nr=0;
    for(int q=0;q<4;q++)if(q!=omit){int p=row[q];if(p<m)ls[nl++]=p;else rs[nr++]=p-m;}
    if(nl==3){for(int i:ls)for(int j:ls)if(i!=j)for(int k:ls)if(k!=i&&k!=j)left[i][j]|=B(1)<<k;}
    if(nr==3){for(int i:rs)for(int j:rs)if(i!=j)for(int k:rs)if(k!=i&&k!=j)right[i][j]|=B(1)<<k;}
    if(nl==2){forbidRight[ls[0]][ls[1]]|=B(1)<<rs[0];forbidRight[ls[1]][ls[0]]|=B(1)<<rs[0];}
    if(nr==2){forbidLeft[rs[0]][rs[1]]|=B(1)<<ls[0];forbidLeft[rs[1]][rs[0]]|=B(1)<<ls[0];}
   }
  }
 }
 static int top(B b){return 63-__builtin_clzll(b);}
 static int sz(B b){return __builtin_popcountll(b);}
 void store(B l,B r){string s(n,'0');for(int i=0;i<m;i++){if(l&(B(1)<<i))s[i]='1';if(r&(B(1)<<i))s[i+m]='1';}
  answers.insert(s);reverse(s.begin(),s.end());answers.insert(s);}
 void second(B l,B r,B avail,int missing){
  visited++;if(missing==0){store(l,r);return;}
  while(sz(avail)>=missing){int v=top(avail);B bit=B(1)<<v;avail^=bit;B keep=avail;
   for(B u=r;u;u&=u-1){int q=__builtin_ctzll(u);keep&=~right[q][v];}
   for(B u=keep;u;u&=u-1){int q=__builtin_ctzll(u);if(forbidLeft[v][q]&l)keep&=~(B(1)<<q);}
   second(l,r|bit,keep,missing-1);
  }
 }
 void first(B taken,B avail,B rightAllowed){
  int size=sz(taken),missing=t-size;
  if(missing>=0&&size>=missing&&sz(rightAllowed)>=missing)second(taken,0,rightAllowed,missing);
  if(!missing)return;
  while(avail&&2*(size+sz(avail))>=t){int v=top(avail);B bit=B(1)<<v;avail^=bit;B leftNext=avail,rightNext=rightAllowed;
   for(B u=taken;u;u&=u-1){int q=__builtin_ctzll(u);leftNext&=~left[q][v];rightNext&=~forbidRight[q][v];}
   first(taken|bit,leftNext,rightNext);
  }
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;Count c(stoi(argv[1]),stoi(argv[2]));c.first(0,c.universe,c.universe);ofstream out(argv[3]);for(auto&s:c.answers)out<<s<<'\n';
 cout<<c.n<<" "<<c.t<<" exact classes "<<c.answers.size()<<" suffix nodes "<<c.visited<<endl;
}
