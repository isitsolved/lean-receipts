#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct Bits{
 uint64_t lo=0,hi=0;
 void put(int p){if(p<64)lo|=1ULL<<p;else hi|=1ULL<<(p-64);}
 void drop(int p){if(p<64)lo&=~(1ULL<<p);else hi&=~(1ULL<<(p-64));}
 bool has(int p)const{return p<64?lo&(1ULL<<p):hi&(1ULL<<(p-64));}
 int count()const{return __builtin_popcountll(lo)+__builtin_popcountll(hi);}
 bool meets(Bits o)const{return (lo&o.lo)||(hi&o.hi);}
 Bits operator|(Bits o)const{return {lo|o.lo,hi|o.hi};}
 Bits minus(Bits o)const{return {lo&~o.lo,hi&~o.hi};}
};
struct Row{array<int,4> pts;Bits mask;};
struct Search{
 array<int,78> w;array<vector<int>,78> inc;vector<Row> rows;
 array<uint64_t,16> broken{};uint64_t nodes=0;
 Search(){for(int a=0;a<78;a++)for(int b=a+3;b<78;b+=3){int d=(b-a)/3;Row r{{a,a+d,b-d,b},{}};for(int p:r.pts){r.mask.put(p);inc[p].push_back(rows.size());}rows.push_back(r);}}
 bool bad(int j)const{auto q=rows[j].pts;int a=w[q[0]],b=w[q[1]],c=w[q[2]],d=w[q[3]];return __builtin_popcount((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d))<=2;}
 void setbad(int j,bool v){uint64_t u=1ULL<<(j&63);if(v)broken[j>>6]|=u;else broken[j>>6]&=~u;}
 void refresh(){broken.fill(0);for(int i=0;i<int(rows.size());i++)setbad(i,bad(i));}
 void paint(int p,int c){w[p]=c;for(int j:inc[p])setbad(j,bad(j));}
 bool visit(Bits frozen,int budget){
  nodes++;int count=0;for(auto b:broken)count+=__builtin_popcountll(b);
  if(!count)return true;
  if(!budget)return false;
  array<int,78> hits{};Bits packing;int packed=0,minSize=5;vector<int> choices;
  for(int j=0;j<16;j++)for(uint64_t u=broken[j];u;u&=u-1){
   int id=64*j+__builtin_ctzll(u);Bits edits=rows[id].mask.minus(frozen);int n=edits.count();
   if(!n)return false;
   if(!edits.meets(packing)){packing=packing|edits;if(++packed>budget)return false;}
   if(n<minSize){minSize=n;choices.clear();}
   if(n==minSize)choices.push_back(id);
   for(int p:rows[id].pts)if(!frozen.has(p))hits[p]++;
  }
  int best=-1,score=-1;
  for(int j:choices){
   int total=0;for(int p:rows[j].pts)total+=hits[p];
   if(total>score){best=j;score=total;}
  }
  auto pts=rows[best].pts;sort(pts.begin(),pts.end(),[&](int a,int b){return hits[a]>hits[b];});
  // Branch by the first unfrozen position of this failed row which differs in the final word.
  for(int p:pts)if(!frozen.has(p)){
   frozen.put(p);int base=w[p];
   for(int c=0;c<7;c++)if(c!=base){paint(p,c);if(visit(frozen,budget-1))return true;}
   paint(p,base);
  }
  return false;
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;ifstream in(argv[1]);array<int,77> original;for(int &x:original)if(!(in>>x))return 2;
 int budget=stoi(argv[2]),offset=stoi(argv[3]);Search s;
 for(int k=0;k<78;k++){int h=(k+offset)%78;uint64_t start=s.nodes;
  for(int p=0;p<78;p++)if(p!=h)s.w[p]=original[p-(p>h)];
  for(int c=0;c<7;c++){s.w[h]=c;s.refresh();Bits fixed;fixed.put(h);
   if(s.visit(fixed,budget)){
    for(int q=0;q<int(s.rows.size());q++)if(s.bad(q))abort();
    ofstream out("../witness78.json");out<<"[";for(int i=0;i<78;i++)out<<(i?",":"")<<s.w[i];out<<"]\n";cout<<h<<" SAT "<<s.nodes-start<<endl;return 0;
   }
  }
  cout<<h<<" UNSAT "<<s.nodes-start<<endl;
 }
}
