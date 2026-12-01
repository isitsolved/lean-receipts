#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct Search{
 array<int,77> source;array<int,78> word{};uint64_t nodes=0;int bound;
 bool scan(int depth,const array<int,78>& last){
  nodes++;if(depth==78)return last[77]<=bound;
  int allowed=127;for(int d=1;3*d<=depth;d++){int mask=(1<<word[depth-d])|(1<<word[depth-2*d])|(1<<word[depth-3*d]);int n=__builtin_popcount(mask);if(n==1)return false;if(n==2)allowed&=~mask;}
  int next=depth+1,start=max(0,next-bound),end=min(77,next+bound);
  for(int colours=allowed;colours;colours&=colours-1){int c=__builtin_ctz(unsigned(colours));array<int,78> cur;cur.fill(bound+1);
   bool viable=false;
   for(int i=start;i<=end;i++){
    cur[i]=i?min({last[i]+1,cur[i-1]+1,last[i-1]+(c!=source[i-1])}):next;
    if(cur[i]+abs((77-i)-(78-next))<=bound)viable=true;
   }
   if(!viable)continue;word[depth]=c;if(scan(next,cur))return true;
  }
  return false;
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;Search s;ifstream input(argv[1]);for(int &x:s.source)if(!(input>>x))return 2;
 bool rev=stoi(argv[3]);if(rev)reverse(s.source.begin(),s.source.end());
 for(int dist=1;dist<=stoi(argv[2]);dist++){s.bound=dist;s.nodes=0;array<int,78>d;for(int i=0;i<78;i++)d[i]=i;
  bool found=s.scan(0,d);cout<<dist<<" "<<(found?"SAT":"UNSAT")<<" "<<s.nodes<<endl;
  if(found){if(rev)reverse(s.word.begin(),s.word.end());for(int step=1;3*step<78;step++)for(int x=0;x+3*step<78;x++){
    int mask=0;for(int j=0;j<4;j++)mask|=1<<s.word[x+j*step];if(__builtin_popcount(mask)<3)abort();}
   ofstream out("../witness78.json");out<<"[";for(int i=0;i<78;i++)out<<(i?",":"")<<s.word[i];out<<"]\n";return 0;}
 }
}
