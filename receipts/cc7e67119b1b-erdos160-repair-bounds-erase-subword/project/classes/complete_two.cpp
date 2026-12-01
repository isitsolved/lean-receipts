#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=78;
using Quad=array<int,4>;using Grid=array<int,N>;using Domains=array<unsigned char,N>;
string renumber(string s){
 string used;for(char &c:s)if(c!='.'){auto j=used.find(c);if(j==string::npos){j=used.size();used+=c;}c=char('0'+j);}return s;
}
string standard(string s){string t(s.rbegin(),s.rend());return min(renumber(s),renumber(t));}
struct Clause{Quad geometry,vars{};int count=0;bool rainbow=false;};
struct Checker{
 int k,hole=-1;unsigned full;vector<Quad> aps;array<vector<int>,N> attached;
 vector<Clause> constraints;vector<Quad> impossible;vector<int> vars;
 Grid word;string pattern;unordered_set<string> database,keys,produced;
 uint64_t nodes=0,cases=0;
 Checker(int colours):k(colours),full((1u<<colours)-1){
  for(int x=0;x<N;x++)for(int y=x+1;3*y-2*x<N;y++)aps.push_back({x,y,2*y-x,3*y-2*x});
 }
 bool propagate(Domains& dom,int first)const{
  array<bool,N> pending{};array<int,N> stack;int size=0;
  auto push=[&](int p){if(!pending[p]){pending[p]=true;stack[size++]=p;}};push(first);
  while(size){
   int v=stack[--size];pending[v]=false;
   for(int id:attached[v]){
    const auto &r=constraints[id];if(find(r.geometry.begin(),r.geometry.end(),hole)!=r.geometry.end())continue;
    for(int s=0;s<r.count;s++){
     unsigned united=0,singles=0,repeated=0;
     for(int t=0;t<r.count;t++)if(s!=t){
      unsigned bits=dom[r.vars[t]];united|=bits;
      if(!(bits&(bits-1))){repeated|=singles&bits;singles|=bits;}
     }
     unsigned banned=0;
     if(r.rainbow){
      int distinct=__builtin_popcount(united);
      if(distinct<2)return false;
      banned=repeated|(distinct==2?united:0);
     }else if(!(united&(united-1)))banned=united;
     int p=r.vars[s];unsigned after=dom[p]&~banned;if(!after)return false;
     if(after!=dom[p]){dom[p]=after;push(p);}
    }
   }
  }
  return true;
 }
 void visit(Domains dom){
  nodes++;int select=-1,small=k+1;unsigned used=0;
  for(auto it=vars.rbegin();it!=vars.rend();it++){int i=*it;
   if(i==hole)continue;unsigned m=dom[i];int size=__builtin_popcount(m);
   if(size==1)used|=m;else if(size<small){small=size;select=i;}
  }
  if(select==-1){
   string result=pattern;
   for(int i:vars)if(i!=hole)result[i]=char('0'+(7-k)+__builtin_ctz(unsigned(dom[i])));
   if(hole<0){ofstream witness("../witness78.json");witness<<"[";for(int i=0;i<N;i++)witness<<(i?",":"")<<result[i];witness<<"]\n";witness.close();cout<<"SEVEN-COLOUR WITNESS "<<result<<endl;exit(0);}
   result[hole]='.';string z=standard(result);if(!database.count(z)){cerr<<"Missing partition "<<z<<endl;exit(3);}produced.insert(z);return;
  }
  unsigned allowed=dom[select],unused=allowed&~used;
  for(unsigned b=(allowed&used)|(unused&-unused);b;b&=b-1){auto next=dom;next[select]=b&-b;
   if(propagate(next,select))visit(next);}
 }
 void check(const string&p){
  pattern=p;vars.clear();constraints.clear();impossible.clear();for(auto&v:attached)v.clear();
  for(int i=0;i<N;i++)if(p[i]=='.'){vars.push_back(i);word[i]=-1;}
  for(Quad q:aps){
   Clause r;r.geometry=q;unsigned fixed=0;for(int i:q)if(p[i]=='.')r.vars[r.count++]=i;else fixed|=1u<<(p[i]-'0');
   int f=__builtin_popcount(fixed);
   if(f+min(k,r.count)<3){impossible.push_back(q);continue;}
   if(f>=3||(f==2&&r.count))continue;
   r.rainbow=f==0;int id=constraints.size();constraints.push_back(r);for(int j=0;j<r.count;j++)attached[r.vars[j]].push_back(id);
  }
  // Within a tied domain, assign a position in the greatest number of constraints first.
  stable_sort(vars.begin(),vars.end(),[&](int i,int j){return attached[i].size()<attached[j].size();});
  for(hole=-1;hole<0;hole++){
   bool ok=true;for(auto q:impossible)if(find(q.begin(),q.end(),hole)==q.end()){ok=false;break;}
   if(!ok)continue;Domains dom{};for(int i:vars)dom[i]=full;cases++;visit(dom);
  }
 }
 void run(const string&file){
  ifstream f(file);string w;set<string> sorted;while(f>>w)sorted.insert(w);
  database.insert(sorted.begin(),sorted.end());int n=0;for(const auto&z:sorted){
   for(int s=0;s<128;s++)if(__builtin_popcount(unsigned(s))==k){
    string p=z;for(char&c:p)if(c!='.'&&(s&(1<<(c-'0'))))c='.';p=standard(p);if(keys.insert(p).second)check(p);
   }
   if((++n)%200==0)cout<<n<<" states checked "<<keys.size()<<" templates "<<nodes<<" nodes"<<endl;
  }
  if(produced!=database)abort();cout<<"Complete independently verified closure "<<n<<" states "<<keys.size()<<" templates "<<cases<<" cases "<<nodes<<" nodes"<<endl;
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;ifstream input(argv[1]);string a,b;Checker checker(5);int count=0;
 while(input>>a>>b){if(a.size()!=78||b.size()!=78)abort();string w(78,'.');for(int i=0;i<78;i++){
  if(a[i]=='1'&&b[i]=='1')abort();if(a[i]=='1')w[i]='0';if(b[i]=='1')w[i]='1';}
  checker.check(w);count++;}
 cout<<"Rejected "<<count<<" full seven-colour completions, "<<checker.nodes<<" recursive calls"<<endl;
}
