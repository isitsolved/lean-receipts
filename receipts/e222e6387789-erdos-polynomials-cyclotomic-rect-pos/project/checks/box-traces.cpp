#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using ll=long long;using I=__int128_t;
struct Div{ll q,phi;std::vector<std::pair<ll,int>> sf;};
struct Row{ll m,phi,rnum=1,rden=1;std::vector<Div> data;long long calls=0;ll leastScaled=1000000000;I Lnum=1,Lden=1;
 Row(ll M):m(M){std::vector<std::pair<ll,int>> fs;ll x=m;for(ll p=2;p<=x/p;p++)if(x%p==0){int a=0;while(x%p==0){++a;x/=p;}fs.emplace_back(p,a);}if(x>1)fs.emplace_back(x,1);
 std::vector<ll> ds{1};phi=m;for(auto[p,a]:fs){phi-=phi/p;rnum*=p+1;rden*=p-1;Lnum*=I(2*a+1)*(p-1)+4*a;Lden*=p-1;ll v=1;int sz=ds.size();for(int k=1;k<=a;k++){v*=p;for(int j=0;j<sz;j++)ds.push_back(ds[j]*v);}}
 for(ll d:ds){ll ph=d;std::vector<std::pair<ll,int>> sf{{1,1}};for(auto [p,a]:fs)if(d%p==0){ph-=ph/p;int s=sf.size();for(int j=0;j<s;j++)sf.emplace_back(sf[j].first*p,-sf[j].second);}data.push_back({d,ph,std::move(sf)});}}
 I trace(ll a,ll b)const{I t=0;for(auto &d:data){ll count=d.q==1,lim=a/(m/d.q);ll partial=0;for(auto[s,mu]:d.sf){count+=mu*(lim/s);ll k=d.q/s;partial+=mu*k*(1+b/k);}t+=I(count)*(phi/d.phi)*partial;}return t;}
 void cover(ll al,ll ar,ll bl,ll br){if(al>ar || bl>br || al>br || al+bl>m-1)return;
   // Whenever b(1-a/m) > (L+1)/4 the divisor bound proves the strict inequality.
   if(4*I(bl)*(m-ar)*Lden>I(m)*(Lnum+Lden))return;
   ll a=(al+ar)/2,b=(bl+br)/2;I excess=trace(a,b)-I(std::min(a,b)+1)*phi;++calls;
   ll dist=std::max(a-al,ar-a)+std::max(b-bl,br-b);
   // Walk within coordinates < m. An increment changes the normalized trace by <=(R+1)/2 and the minimum by <=1.
   if(excess*2*rden>I(dist)*phi*(rnum+3*rden))return;
   if(al==ar && bl==br){std::cerr<<"Failure m="<<m<<" a="<<a<<" b="<<b<<'\n';exit(2);}if(ar-al>=br-bl){cover(al,a,bl,br);cover(a+1,ar,bl,br);}else{cover(al,ar,bl,b);cover(al,ar,b+1,br);}
 }
};
int main(){std::ifstream input("strong-candidates.tsv");std::ofstream cert("rectangle-coverage.tsv");ll m,lo,hi,total=0,totalMods=0;while(input>>m>>lo>>hi){Row row(m);I top=I(m)*(row.Lnum+row.Lden)/(4*row.Lden*(m-hi));ll bh=std::min(m-1-lo,(ll)top);row.cover(lo,hi,lo,bh);cert<<m<<' '<<lo<<' '<<hi<<' '<<bh<<' '<<row.calls<<'\n';total+=row.calls;if(++totalMods%4000==0)std::cout<<totalMods<<' '<<total<<'\n'<<std::flush;}
 std::cout<<"All unequal-side residual rectangles verified across "<<totalMods<<" moduli using "<<total<<" exact center traces and dyadic boxes.\n";}
