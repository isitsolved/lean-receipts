#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

// The reciprocal numerators have already been divided by the product of the
// disjoint prime-power moduli. A state records the saturated signed histogram.
using U=std::uint64_t;
struct Choice {U mask; std::vector<int> sums;};
using Group=std::vector<Choice>;
struct Row {U mask;int zero;int size;size_t offset;};
struct Side {
    int bound=0,words=0;
    std::vector<Group> groups;
    std::vector<Row> rows;
    std::vector<U> bits; // reachable positive values, followed by values with multiple witnesses
    void emit(int i,U mask,const std::vector<int>& sums) {
        if(i<int(groups.size())) {
            for(const auto& choice:groups[i]) {
                std::vector<int> more;
                more.reserve(sums.size()*choice.sums.size());
                for(int u:sums)for(int v:choice.sums)more.push_back(u+v);
                emit(i+1,mask|choice.mask,more);
            }
            return;
        }
        size_t start=bits.size();bits.resize(start+2*words,0);
        int zeros=0;
        for(int s:sums) {
            if(s==0){zeros=std::min(3,zeros+1);continue;}
            if(s<0)continue;
            if(s>bound)throw std::runtime_error("range");
            size_t j=(s-1)/64;
            U bit=U(1)<<((s-1)%64);
            if(bits[start+j]&bit)bits[start+words+j]|=bit;
            bits[start+j]|=bit;
        }
        rows.push_back({mask,zeros,__builtin_popcountll(mask),start});
    }
    void read() {
        int count;std::cin>>count;
        size_t expected=1;
        for(int i=0;i<count;++i) {
            int n;std::cin>>n;Group g;
            int width=0;
            for(int j=0;j<n;++j) {
                Choice c;int m;std::cin>>c.mask>>m;
                for(int k=0;k<m;++k){int v;std::cin>>v;c.sums.push_back(v);width=std::max(width,std::abs(v));}
                g.push_back(std::move(c));
            }
            groups.push_back(std::move(g));expected*=n;bound+=width;
        }
        words=(bound+63)/64;bits.reserve(2*expected*words);
        rows.reserve(expected);emit(0,0,{0});
        std::sort(rows.begin(),rows.end(),[](const Row& x,const Row& y){return x.size>y.size;});
    }
};
bool primitive(const Side& a,const Row& x,const Side& b,const Row& y) {
    int zero=x.zero*y.zero;
    if(zero==1||zero>2)return false;
    bool found=zero==2;
    const U* xbits=a.bits.data()+x.offset;const U* ybits=b.bits.data()+y.offset;
    for(int j=0;j<std::min(a.words,b.words);++j) {
        U meet=xbits[j]&ybits[j];
        if(!meet)continue;
        if(found || (meet&(meet-1)) || (meet&(xbits[a.words+j]|ybits[b.words+j])))return false;
        found=true;
    }
    return found;
}
int main(){
    int incumbent;std::cin>>incumbent;
    Side a,b;a.read();b.read();
    int best=incumbent;U support=0,tests=0;
    for(const Row& x:a.rows) {
        if(x.size+b.rows.front().size<=best)break;
        for(const Row& y:b.rows) {
            if(x.size+y.size<=best)break;
            ++tests;
            if(primitive(a,x,b,y)){best=x.size+y.size;support=x.mask|y.mask;}
        }
    }
    std::cout<<best<<" "<<support<<" "<<tests<<"\n";
}
