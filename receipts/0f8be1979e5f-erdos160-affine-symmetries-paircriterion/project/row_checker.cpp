// Independent constraint-table search. Each progression owns its own table of valid rows.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
constexpr int N=78, maxOrbits=78;
struct Filter {array<uint16_t,4> allowed{};int changed=0;};
struct Table {vector<Filter> entry;};
struct Row {array<int,4> vars{};int arity=0,key=0,table=0;};
struct Hit {int row,slot;};
struct Checker {
 int k,base,groups=0,full,powBase[4];vector<int> pi,leader,clen;
 array<int,N> owner{},power{},chosen{};array<vector<Hit>,N> incident;
 vector<Table> tables;vector<Row> rows;uint64_t nodes=0;
 int turn(int c,int t)const{while(t--)c=pi[c];return c;}
 int makeTable(array<int,4> slots,array<int,4> offsets,int arity){
  int count=1;for(int j=0;j<arity;j++)count*=base;
  vector<uint8_t> feasible(count);
  for(int code=0;code<count;code++){
   bool omitted=false;int slot=-1;
   for(int j=0;j<arity;j++)if(code/powBase[j]%base==k){omitted=true;slot=j;break;}
   if(omitted){for(int c=0;c<k;c++)if(feasible[code-(k-c)*powBase[slot]]){feasible[code]=1;break;}}
   else{unsigned colours=0;for(int j=0;j<4;j++)colours|=1u<<turn(code/powBase[slots[j]]%base,offsets[j]);feasible[code]=__builtin_popcount(colours)>=3;}
  }
  Table t;t.entry.resize(count);
  for(int code=0;code<count;code++)for(int j=0;j<arity;j++)if(code/powBase[j]%base==k){
   unsigned mask=0;for(int c=0;c<k;c++)if(feasible[code-(k-c)*powBase[j]])mask|=1u<<c;
   t.entry[code].allowed[j]=mask;if(int(mask)!=full)t.entry[code].changed|=1<<j;
  }
  tables.push_back(move(t));return int(tables.size())-1;
 }
 Checker(int mod,int a,int b,string pattern){
  for(char ch:pattern){int s=pi.size(),n=ch-'0';for(int j=0;j<n;j++){pi.push_back(s+(j+1)%n);leader.push_back(s);clen.push_back(n);}}
  k=pi.size();base=k+1;full=(1<<k)-1;powBase[0]=1;for(int j=1;j<4;j++)powBase[j]=base*powBase[j-1];
  owner.fill(-1);chosen.fill(-1);
  for(int i=0;i<N;i++)if(owner[i]<0){int t=0,j=i;do{owner[j]=groups;power[j]=t++;j=(a*(j+(mod==79))+b)%mod-(mod==79);}while(j!=i);groups++;}
  map<array<int,8>,int> cache;
  for(int d=1;3*d<N;d++)for(int start=0;start+3*d<N;start++){
   Row row;array<int,4> slots,offsets;array<int,8> signature;
   for(int j=0;j<4;j++){int pos=start+j*d,g=owner[pos],s=0;while(s<row.arity&&row.vars[s]!=g)s++;
    if(s==row.arity){row.vars[row.arity++]=g;row.key+=k*powBase[s];incident[g].push_back({int(rows.size()),s});}
    slots[j]=s;offsets[j]=power[pos];signature[j]=s;signature[4+j]=offsets[j];}
   if(!cache.count(signature))cache[signature]=makeTable(slots,offsets,row.arity);
   row.table=cache[signature];rows.push_back(row);
  }
 }
 bool visit(array<uint16_t,N> const& domains,unsigned used){
  nodes++;int select=-1,small=k+1;
  // Reversed tie breaking makes this a different search tree from the pair-mask checker.
  for(int g=groups-1;g>=0;g--)if(chosen[g]<0){int sz=__builtin_popcount(domains[g]);if(!sz)return false;if(sz<small){small=sz;select=g;}}
  if(select<0)return true;
  int untouched=0;
  for(int c=0;c<k;c++)if(domains[select]&(1<<c)){
   int l=leader[c],s=clen[c];if(!(used&(1u<<l))){if(l!=c||(untouched&(1<<s)))continue;untouched|=1<<s;}
   auto next=domains;chosen[select]=c;int applied=0;bool ok=true;
   for(auto hit:incident[select]){
    Row&r=rows[hit.row];r.key-=(k-c)*powBase[hit.slot];applied++;
    auto const& filter=tables[r.table].entry[r.key];
    for(int bits=filter.changed;bits;bits&=bits-1){int slot=__builtin_ctz(unsigned(bits)),v=r.vars[slot];next[v]&=filter.allowed[slot];if(!next[v]){ok=false;break;}}
    if(!ok)break;
   }
   if(ok&&visit(next,used|(1u<<l)))return true;
   for(int j=0;j<applied;j++){auto h=incident[select][j];rows[h.row].key+=(k-c)*powBase[h.slot];}
   chosen[select]=-1;
  }
  return false;
 }
 bool run(){array<uint16_t,N> domains{};vector<int> lengths(groups);
  for(int g:owner)lengths[g]++;
  for(int g=0;g<groups;g++)for(int c=0;c<k;c++)if(turn(c,lengths[g])==c)domains[g]|=1<<c;
  for(auto const&r:rows){auto const&f=tables[r.table].entry[r.key];for(int j=0;j<r.arity;j++)domains[r.vars[j]]&=f.allowed[j];}
  return visit(domains,0);
 }
};
int main(int argc,char**argv){if(argc!=5)return 2;Checker c(stoi(argv[1]),stoi(argv[2]),stoi(argv[3]),argv[4]);bool yes=c.run();cout<<(yes?"SAT":"UNSAT")<<' '<<c.nodes;if(yes)for(int i=0;i<N;i++)cout<<' '<<c.turn(c.chosen[c.owner[i]],c.power[i]);cout<<endl;}
