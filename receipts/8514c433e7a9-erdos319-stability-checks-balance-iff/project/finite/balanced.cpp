#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

// Input is one component of the prime-power partition, in increasing denominator order.
// Every zero signing is counted at its support. Three represents three or more.
using Mask = std::uint32_t;
using List = std::vector<std::vector<Mask>>;
void fill(const std::vector<int>& weights, int i, int stop, int sum, Mask selected, List& bucket, int shift) {
    if (i==stop) {
        bucket.at(sum+shift).push_back(selected);
        return;
    }
    fill(weights,i+1,stop,sum,selected,bucket,shift);
    selected |= Mask(1)<<i;
    fill(weights,i+1,stop,sum+weights[i],selected,bucket,shift);
    fill(weights,i+1,stop,sum-weights[i],selected,bucket,shift);
}
std::vector<int> witness(const std::vector<int>& w,Mask support) {
    int total=0;
    for (unsigned i=0;i<w.size();++i) if((support>>i)&1)total+=w[i];
    if(total%2)throw std::runtime_error("odd balanced support");
    int half=total/2;
    std::vector<int> last(half+1,-1);last[0]=-2;
    for(unsigned i=0;i<w.size();++i) if((support>>i)&1)
        for(int s=half;s>=w[i];--s)if(last[s]==-1 && last[s-w[i]]!=-1) last[s]=i;
    if(last[half]==-1)throw std::runtime_error("missing sign witness");
    std::vector<int> positive;
    while(half){int i=last[half];positive.push_back(i);half-=w[i];}
    return positive;
}
int main() {
    std::vector<int> d;int t;
    while(std::cin>>t) d.push_back(t);
    if(d.empty() || d.size()>30 || !std::is_sorted(d.begin(),d.end()) ||
       std::adjacent_find(d.begin(),d.end())!=d.end() || d[0]<1)throw std::runtime_error("invalid input");
    std::int64_t scale=1;
    for(int k:d){
        auto cofactor=k/std::gcd<std::int64_t>(k,scale);
        if(scale>std::numeric_limits<std::int64_t>::max()/cofactor)throw std::runtime_error("overflow");
        scale*=cofactor;
    }
    std::int64_t common=0;
    for(int k:d)common=std::gcd(common,scale/k);
    std::vector<int> w;std::int64_t total64=0;
    for(int k:d){auto v=scale/k/common;total64+=v;if(total64>3000000)throw std::runtime_error("bucket limit");w.push_back(int(v));}
    int n=d.size(), mid=n/2, L=std::accumulate(w.begin(),w.begin()+mid,0),R=total64-L;
    List left(2*L+1),right(2*R+1);
    fill(w,0,mid,0,0,left,L);fill(w,mid,n,0,0,right,R);
    std::vector<std::uint8_t> counts(size_t(1)<<n,0);
    // Opposite nonzero half-sums pair by negating both signs: add two for that orbit.
    // Zero half-sums are paired explicitly.
    for(int s=0;s<=std::min(L,R);++s){
        auto& a=left[L+s];auto& b=right[R-s];
        if(a.empty()||b.empty())continue;
        int step=s==0?1:2;
        for(auto y:b)for(auto x:a){auto& v=counts[y|x];if(v<3)v=std::min(3,int(v)+step);}
    }
    int best=0;
    for(int i=0;i<n;++i){
        Mask start=Mask(1)<<i,stop=start<<1,champ=0;
        for(Mask u=start;u<stop;++u) if(counts[u]==2){
            int size=__builtin_popcount(u);
            if(size>best){best=size;champ=u;}
        }
        if(champ){
            auto pos=witness(w,champ);
            std::cout<<d[i]<<" "<<best;
            for(int j=0;j<=i;++j) if(champ&(Mask(1)<<j))
                std::cout<<" "<<(std::find(pos.begin(),pos.end(),j)!=pos.end()?d[j]:-d[j]);
            std::cout<<"\n";
        }
    }
}
