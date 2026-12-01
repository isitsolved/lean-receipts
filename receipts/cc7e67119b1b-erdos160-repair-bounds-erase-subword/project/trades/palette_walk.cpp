#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=78;
using Domain=array<uint8_t,N>;
using Quad=array<int,4>;
string canonical(string w){
 int colour[7]={-1,-1,-1,-1,-1,-1,-1},next=0;
 for(char &x:w)if(x!='.'){int c=x-'0';if(colour[c]<0)colour[c]=next++;x=char('0'+colour[c]);}
 return w;
}
string standard(const string &w){return min(canonical(w),canonical(string(w.rbegin(),w.rend())));}
struct Rule{Quad row;Quad vars{};int arity=0,fixed=0;};
struct Search{
 int k,full;vector<unsigned> rainbow;vector<Quad> aps;
 unordered_set<string> seen,frozen;deque<string> todo;ofstream fresh;
 long long queries=0,nodes=0,visited=0;
 Search(int k,string log):k(k),full((1<<k)-1),fresh(log,ios::app){
  for(int d=1;3*d<N;d++)for(int x=0;x+3*d<N;x++)aps.push_back({x,x+d,x+2*d,x+3*d});
  rainbow.resize(1ULL<<(4*k));
  // Each partial domain has an answer obtained by splitting any nonsingleton mask.
  for(size_t code=0;code<rainbow.size();code++){
   int many=-1,all=0;bool empty=false;
   for(int j=0;j<4;j++){int m=(code>>(k*j))&full;if(!m){empty=true;break;}if(m&(m-1))many=j;all|=m;}
   if(empty)continue;
   if(many<0){if(__builtin_popcount(unsigned(all))>=3)rainbow[code]=code;continue;}
   unsigned m=(code>>(k*many))&full,first=m&-m,remain=m^first;
   rainbow[code]=rainbow[code-(first<<(k*many))]|rainbow[code-(remain<<(k*many))];
  }
 }
 bool valid(const string&w){
  for(auto q:aps){int mask=0;bool hole=false;for(int x:q){if(w[x]=='.'){hole=true;break;}mask|=1<<(w[x]-'0');}if(!hole&&__builtin_popcount(mask)<3)return false;}return true;
 }
 void add(const string&w){
  if(w.find('.')==string::npos){
   if(!valid(w))abort();
   ofstream out("../witness78.json");out<<"[";for(int i=0;i<N;i++)out<<(i?",":"")<<w[i];out<<"]\n";out.close();cout<<"SEVEN-COLOUR WITNESS "<<w<<endl;exit(0);
  }
  string z=standard(w);if(seen.insert(z).second){if(!valid(z))abort();todo.push_back(z);fresh<<z<<'\n';}
 }
 bool propagate(Domain &dom,const vector<const Rule*>&rules){
  bool change;
  do{
   change=false;
   for(const auto ptr:rules){
    auto&r=*ptr;
    if(r.fixed==0){
     unsigned code=0;for(int j=0;j<4;j++)code|=unsigned(dom[r.vars[j]])<<(k*j);
     unsigned allow=rainbow[code];if(!allow)return false;if(allow==code)continue;
     for(int j=0;j<4;j++)dom[r.vars[j]]=(allow>>(k*j))&full;change=true;
    }else{
     for(int j=0;j<r.arity;j++){
      int other=0;for(int t=0;t<r.arity;t++)if(j!=t)other|=dom[r.vars[t]];
      if(other&(other-1))continue;
      int p=r.vars[j],after=dom[p]&~other;if(!after)return false;
      if(after!=dom[p]){dom[p]=after;change=true;}
     }
    }
   }
  }while(change);
  return true;
 }
 void solve(const string&base,const vector<int>&flex,const vector<int>&palette,int hole,const vector<Rule>&all){
  vector<const Rule*> rules;array<int,N> degree{};
  for(auto&r:all){if(find(r.row.begin(),r.row.end(),hole)!=r.row.end())continue;
   if(r.fixed>=0&&r.fixed+r.arity<3)return;
   rules.push_back(&r);for(int j=0;j<r.arity;j++)degree[r.vars[j]]++;
  }
  queries++;Domain dom{};for(int p:flex)if(p!=hole)dom[p]=full;
  auto visit=[&](auto &self,Domain d)->void{
   nodes++;if(!propagate(d,rules))return;
   int sel=-1,small=k+1,used=0;
   for(int i:flex)if(i!=hole){
    int sz=__builtin_popcount(unsigned(d[i]));if(sz==1)used|=d[i];
    else if(sz<small||(sz==small&&degree[i]>degree[sel])){sel=i;small=sz;}
   }
   if(sel<0){string w=base;for(int i:flex)if(i!=hole)w[i]=char('0'+palette[__builtin_ctz(unsigned(d[i]))]);if(hole>=0)w[hole]='.';add(w);return;}
   int m=d[sel],unused=m&~used;
   for(int opts=(m&used)|(unused&-unused);opts;opts&=opts-1){d[sel]=opts&-opts;self(self,d);}
  };
  visit(visit,dom);
 }
 void step(const string&w,bool allowOutside,bool fillOnly){
  for(unsigned subset=0;subset<128;subset++){
   if(__builtin_popcount(subset)!=k)continue;
   string key=w;vector<int> palette,flex;
   for(int c=0;c<7;c++)if(subset&(1u<<c))palette.push_back(c);
   for(int i=0;i<N;i++)if(w[i]=='.'||(subset&(1u<<(w[i]-'0')))){key[i]='.';flex.push_back(i);}
   if(!frozen.insert(standard(key)).second)continue;
   vector<Rule> all;vector<Quad> blocks;
   for(const auto&q:aps){
    Rule r;r.row=q;int mask=0;
    for(int p:q)if(key[p]=='.')r.vars[r.arity++]=p;else mask|=1<<(key[p]-'0');
    r.fixed=__builtin_popcount(unsigned(mask));
    if(r.fixed>=3||(r.fixed==2&&r.arity>0))continue;
    if(r.fixed+r.arity<3)blocks.push_back(q);
    all.push_back(r);
   }
   auto run=[&](int h){
    for(auto&q:blocks)if(find(q.begin(),q.end(),h)==q.end())return;
    solve(w,flex,palette,h,all);
   };
   run(-1);
   if(!fillOnly){if(allowOutside){for(int i=0;i<N;i++)run(i);}else for(int i:flex)run(i);}
  }
 }
};
int main(int argc,char**argv){
 if(argc!=7)return 2;Search s(stoi(argv[1]),argv[3]);ifstream in(argv[2]);string w;
 while(in>>w)if(w.size()==78&&w.find('.')!=string::npos)s.add(w);
 bool outside=stoi(argv[4]),fillOnly=stoi(argv[5]);int limit=stoi(argv[6]);
 while(!s.todo.empty()&&s.visited<limit){auto w=s.todo.front();s.todo.pop_front();s.step(w,outside,fillOnly);s.visited++;
  if(s.visited%100==0){s.fresh.flush();cout<<s.visited<<" explored, "<<s.seen.size()<<" states, "<<s.queries<<" cases, "<<s.nodes<<" nodes"<<endl;}
 }
 cout<<"ended explored "<<s.visited<<" discovered "<<s.seen.size()<<" templates "<<s.frozen.size()<<" cases "<<s.queries<<" nodes "<<s.nodes<<endl;
}
