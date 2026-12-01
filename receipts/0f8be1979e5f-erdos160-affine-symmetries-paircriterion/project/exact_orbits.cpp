// Exhaustive colouring by orbits. A four-term progression admits at most one equal pair.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int N=78, maxColours=12, apCount=975;
using Mask=bitset<apCount>;
struct Matches {Mask aps; bool twice=false;};
struct Assignment {int orbit,colour; vector<pair<int,int>> terms;};
struct Solver {
    vector<vector<int>> orbits;
    vector<int> perm,block,blockSize,solution;
    vector<Assignment> labels;
    vector<vector<Matches>> cross;
    vector<Mask> pending;
    array<array<vector<int>,N>,N> contains;
    uint64_t nodes=0;
    int numColours,numOrbits;
    Solver(vector<int> f, vector<int> lengths):numColours(accumulate(lengths.begin(),lengths.end(),0)) {
        vector<bool> seen(N);
        for(int p=0;p<N;p++)if(!seen[p]){
            vector<int> o;
            for(int j=p;!seen[j];j=f[j]){seen[j]=true;o.push_back(j);}
            orbits.push_back(o);
        }
        numOrbits=orbits.size();
        for(int k:lengths){int s=perm.size(); for(int j=0;j<k;j++){perm.push_back(s+(j+1)%k);block.push_back(s);blockSize.push_back(k);}}
        for(int i=0;i<numOrbits;i++)for(int c=0;c<numColours;c++){
            Assignment a{i,c,{}};int d=c;
            for(int p:orbits[i]){a.terms.push_back({p,d});d=perm[d];}
            if(d!=c)a.terms.clear();
            labels.push_back(a);
        }
        int id=0;
        for(int a=0;a<N;a++)for(int b=a+3;b<N;b+=3){
            int step=(b-a)/3;
            for(int i=0;i<4;i++)for(int j=0;j<i;j++){
                int p=a+i*step,q=a+j*step;contains[p][q].push_back(id);contains[q][p].push_back(id);
            }
            id++;
        }
        if(id!=apCount)abort();
        int sz=labels.size();cross.assign(sz,vector<Matches>(sz));pending.resize(sz);
        for(int u=0;u<sz;u++)for(int v=0;v<=u;v++){
            Matches m;
            for(auto [p,c]:labels[u].terms)for(auto [q,d]:labels[v].terms){
                if(c!=d || (u==v && p<=q))continue;
                for(int ap:contains[p][q]){if(m.aps[ap])m.twice=true;m.aps.set(ap);}
            }
            cross[u][v]=cross[v][u]=m;
            if(u==v)pending[u]=m.aps;
        }
        solution.assign(numOrbits,-1);
    }
    bool visit(vector<int> const& domains,Mask const& occupied,int used){
        nodes++;
        int best=-1,small=numColours+1;
        for(int i=0;i<numOrbits;i++)if(solution[i]<0){
            int k=__builtin_popcount(unsigned(domains[i]));if(!k)return false;
            if(k<small){small=k;best=i;}
        }
        if(best<0)return true;
        int unusedSizes=0;
        for(int c=0;c<numColours;c++)if(domains[best]&(1<<c)){
            int s=block[c],len=blockSize[c];
            if(!(used&(1<<s))){
                if(c!=s || (unusedSizes&(1<<len)))continue;
                unusedSizes|=1<<len;
            }
            int u=best*numColours+c;Mask after=occupied|pending[u];
            vector<int> next=domains;vector<int> updated;bool possible=true;
            solution[best]=c;
            for(int i=0;i<numOrbits && possible;i++)if(solution[i]<0){
                for(int bits=domains[i];bits;bits&=bits-1){
                    int d=__builtin_ctz(unsigned(bits)),v=i*numColours+d;auto const& m=cross[u][v];
                    if(m.twice || (pending[u]&pending[v]).any() || (m.aps&(after|pending[v])).any())next[i]&=~(1<<d);
                    else {pending[v]|=m.aps;updated.push_back(v);}
                }
                if(!next[i])possible=false;
            }
            if(possible && visit(next,after,used|(1<<s)))return true;
            for(int v:updated)pending[v]^=cross[u][v].aps;
            solution[best]=-1;
        }
        return false;
    }
    bool run(){vector<int> domain(numOrbits);
        for(int u=0;u<int(labels.size());u++)if(!labels[u].terms.empty()&&!cross[u][u].twice)domain[labels[u].orbit]|=1<<labels[u].colour;
        return visit(domain,{},0);
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int modulus=stoi(argv[1]),a=stoi(argv[2]),b=stoi(argv[3]);vector<int> f(N),lens;
    for(int i=0;i<N;i++)f[i]=(a*(i+(modulus==79))+b)%modulus-(modulus==79);
    auto ordered=f;sort(ordered.begin(),ordered.end());for(int i=0;i<N;i++)if(ordered[i]!=i)return 3;
    for(char c:string(argv[4])){if(c<'1'||c>'9')return 4;lens.push_back(c-'0');}
    if(accumulate(lens.begin(),lens.end(),0)>maxColours)return 5;
    Solver solver(f,lens);bool sat=solver.run();cout<<(sat?"SAT":"UNSAT")<<' '<<solver.nodes;
    if(sat){array<int,N> word{};
        for(int i=0;i<solver.numOrbits;i++)for(auto [p,c]:solver.labels[i*solver.numColours+solver.solution[i]].terms)word[p]=c;
        for(int c:word)cout<<' '<<c;
    }
    cout<<endl;
}
