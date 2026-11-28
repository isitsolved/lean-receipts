// g++ -std=c++17 -O3 fibonacci_square_sieve.cpp -o fibsieve
// ./fibsieve 1000000000
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
using Pair = std::pair<U,U>;

U mul(U a, U b, U m) {
    if (m <= UINT32_MAX) return a*b % m;
    return Wide(a)*b % m;
}

Pair fibonacci(U k, U m) {
    U a=0, b=1;
    for (U bit=U(1) << (63-__builtin_clzll(k)); bit; bit >>= 1) {
        U c=mul(a,(2*b+m-a)%m,m);
        U d=(mul(a,a,m)+mul(b,b,m))%m;
        if (k & bit) {a=d; b=(c+d)%m;}
        else {a=c; b=d;}
    }
    return {a,b};
}

int matches(U f,U g,U m) {
    bool first=(2*f+g)%m==9%m;
    bool second=(3*f+m-g+9)%m==0;
    return first+2*second;
}

int main(int argc,char** argv) {
    U bound=argc>1 ? std::strtoull(argv[1],nullptr,10) : 1000000000;
    if (bound<9 || bound>1000000000000ULL) return 2;
    U root=1;
    while ((root+1)*(root+1)<=bound) ++root;
    std::vector<bool> composite(root+1);
    U tested=0, hits=0, local=0;
    for (U p=2;p<=root;++p) {
        if (composite[p]) continue;
        for (U j=p*p;j<=root;j+=p) composite[j]=true;
        if (p==2 || p==5) continue;
        U period=(p%5==1 || p%5==4) ? p-1 : p+1;
        auto [f,g]=fibonacci(6*p,p);
        auto [s,t]=fibonacci(12*p,p);
        U u=(t+p-s)%p;
        for (U r=1;r<period;r+=2) {
            int mask=matches(f,g,p);
            if (mask) {
                ++local;
                U start=r;
                if (start<p) start+=((p-start+period-1)/period)*period;
                for (U k=start;k<=bound/p;k+=period) {
                    if (k%3==0 || k%5==0 || k%7==0) continue;
                    U n=k*p;
                    auto [x,y]=fibonacci(6*n,n);
                    ++tested;
                    int result=matches(x,y,n);
                    if (result) {
                        std::cout<<"hit "<<n<<" mask "<<result<<" divisor "<<p<<'\n';
                        ++hits;
                    }
                }
            }
            auto next_f=(u*f+s*g)%p;
            g=(s*f+t*g)%p;
            f=next_f;
        }
    }
    std::cout<<"bound "<<bound<<", admissible prime/residue pairs "<<local
             <<", exact tests (multiplicity) "<<tested<<", hits "<<hits<<'\n';
}
