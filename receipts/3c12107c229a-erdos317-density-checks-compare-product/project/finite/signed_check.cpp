#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

// The argument is capped so a pair of residues can always be multiplied in uint64_t.
using u64 = std::uint64_t;
struct Event { unsigned at, prime; };
int main(int argc, char **argv) {
  const u64 requested = argc == 2 ? std::stoull(argv[1]) : 100000000;
  if (requested < 2 || requested > 1000000000) throw std::invalid_argument("bound 2..10^9");
  const unsigned N = requested;
  std::vector<bool> prime(N+1,true);
  prime[0] = prime[1] = false;
  for (unsigned p=2; u64(p)*p<=N; ++p) if (prime[p])
    for (u64 k=u64(p)*p; k<=N; k+=p) prime[k]=false;
  std::vector<Event> ev;
  for (unsigned p=2; p<=N; ++p) if (prime[p])
    for (u64 k=p; k<=N; k*=p) ev.push_back({unsigned(k),p});
  std::sort(ev.begin(),ev.end(),[](Event a,Event b){return a.at<b.at;});
  u64 covered=0, unresolved=0, intervals=0;
  for (unsigned lo=1; lo<=N;) {
    unsigned hi=std::min(N,std::max(lo,lo+lo/2));
    std::vector<unsigned> pivots;
    for (unsigned p=lo; p>hi/2 && pivots.size()<6; --p)
      if (prime[p]) pivots.push_back(p);
    std::vector<u64> residues(pivots.size(),1);
    auto step=[&](Event e) {
      for (size_t j=0;j<pivots.size();++j)
        if(e.at!=pivots[j]) residues[j]=(residues[j]*e.prime)%pivots[j];
    };
    size_t i=0;
    while (i<ev.size() && ev[i].at<=lo) step(ev[i++]);
    unsigned start=lo;
    while (start<=hi) {
      unsigned stop=(i<ev.size() ? std::min(hi,ev[i].at-1) : hi);
      bool excludes=false;
      for(size_t j=0;j<pivots.size();++j)
        if (residues[j]!=1 && residues[j]!=pivots[j]-1) excludes=true;
      if(excludes) covered+=stop-start+1;
      else {
        unresolved+=stop-start+1;
        std::cout<<"unresolved "<<start<<" "<<stop<<"\n";
      }
      ++intervals;
      if(stop==hi) break;
      step(ev[i++]); start=stop+1;
    }
    lo=hi+1;
  }
  if(covered+unresolved!=N) throw std::runtime_error("incomplete coverage");
  std::cout<<"N "<<N<<" covered "<<covered<<" unresolved "<<unresolved
           <<" tested_intervals "<<intervals<<" prime_power_events "<<ev.size()<<"\n";
}
