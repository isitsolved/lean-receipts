#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Mask=uint64_t;
struct Extremal{
 int n,half,target;Mask all;Mask local[40][40]{},banOdd[40][40]{},witnessEven[40][40]{};
 uint64_t evenCalls=0,largeEvens=0,oddCalls=0,count=0;
 ofstream out;
 Extremal(int size,int t,string path):n(size),half(size/2),target(t),all((1ULL<<half)-1),out(path){
  if(n%2||half>40)abort();
  for(int d=1;3*d<n;d++)for(int x=0;x+3*d<n;x++){
   array<int,4> row{x,x+d,x+2*d,x+3*d};
   if(d%2){vector<int> ev,od;for(int p:row)(p%2?od:ev).push_back(p/2);
    Mask e=(1ULL<<ev[0])|(1ULL<<ev[1]),o=(1ULL<<od[0])|(1ULL<<od[1]);
    banOdd[ev[0]][ev[1]]|=o;banOdd[ev[1]][ev[0]]|=o;
    witnessEven[od[0]][od[1]]|=e;witnessEven[od[1]][od[0]]|=e;
   }else if(x%2==0){
    for(int u:row)for(int v:row)if(v!=u)for(int w:row)if(w!=u&&w!=v)local[u/2][v/2]|=1ULL<<(w/2);
   }
  }
 }
 static int pop(Mask m){return __builtin_popcountll(m);}
 static int first(Mask m){return __builtin_ctzll(m);}
 void save(Mask even,Mask odd){
  count++;string s(n,'0');for(int i=0;i<half;i++){if(even&(1ULL<<i))s[2*i]='1';if(odd&(1ULL<<i))s[2*i+1]='1';}
  out<<s<<'\n';
 }
 void odd(Mask even,Mask picked,Mask options,int need,const array<Mask,40>&incompatible){
  oddCalls++;if(!need){save(even,picked);return;}
  while(pop(options)>=need){
   int p=first(options);Mask one=1ULL<<p;options^=one;Mask next=options&~incompatible[p];
   for(Mask u=picked;u;u&=u-1)next&=~local[p][first(u)];
   odd(even,picked|one,next,need-1,incompatible);
  }
 }
 void evens(Mask chosen,Mask options,Mask blocked){
  evenCalls++;int used=pop(chosen);
  if(used*2>=target&&used<=target&&pop(all&~blocked)>=target-used){
   largeEvens++;array<Mask,40> constraints{};Mask possible=all&~blocked;
   for(Mask u=possible;u;u&=u-1){int p=first(u);for(Mask v=u&(u-1);v;v&=v-1){int q=first(v);
    if(witnessEven[p][q]&chosen){constraints[p]|=1ULL<<q;constraints[q]|=1ULL<<p;}
   }}
   odd(chosen,0,possible,target-used,constraints);
  }
  // With the larger parity chosen first there must be at least ceil(target/2) evens.
  if(used==target)return;
  while(options&&2*(used+pop(options))>=target){
   int p=first(options);Mask one=1ULL<<p;options^=one;Mask next=options,banned=blocked;
   for(Mask u=chosen;u;u&=u-1){int q=first(u);next&=~local[p][q];banned|=banOdd[p][q];}
   evens(chosen|one,next,banned);
  }
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;Extremal run(stoi(argv[1]),stoi(argv[2]),argv[3]);run.evens(0,run.all,0);
 cout<<run.n<<" "<<run.target<<" candidates "<<run.count<<" even nodes "<<run.evenCalls<<" attempted completions "<<run.largeEvens<<" odd nodes "<<run.oddCalls<<endl;
}
