// Tower arithmetic for noncommutative dyadic rows. C++17.
#ifdef SMALL
#include "Small.hpp"
#else
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <cstdio>
#include <cassert>
#include <tuple>
#endif
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U=uint64_t;
const int Q=8;
int vv(U n){return n?__builtin_ctzll(n)-Q:64-Q;}
struct K {
    U a[14]={};
    int p=64-Q;
    explicit K(int i=0){a[0]=U(i)<<Q;}
    int val()const{U t=0;for(U x:a)t|=x;return min(vv(t),p);}
    K &operator+=(const K& y){
        for(int i=0;i<14;i++)a[i]+=y.a[i];
        p=min(p,y.p);
        return *this;
    }
    K operator+(const K& y)const{K z=*this;return z+=y;}
    K operator-()const{K z=*this;for(U &x:z.a)x=-x;return z;}
    K operator-(const K& y)const{return *this+(-y);}
    K shift(int b)const{
        K z=*this;
        assert(-64<b&&b<64);
        if(b<0){assert(val()>=-Q-b);for(U &x:z.a)x>>=-b;}
        else for(U &x:z.a)x<<=b;
        z.p=min(64-Q,p+b);return z;
    }
    K lift()const{
        assert(val()>=0&&p>=1);
        K z;for(int i=0;i<14;i++)z.a[i]=a[i]&(1<<Q);return z;
    }
    K operator*(const K& y)const{
        K z;
        z.p=min({64-2*Q,p+y.val(),y.p+val()});
        U t[3][13]={};
        for(int i=0;i<7;i++)for(int j=0;j<7;j++){
            t[0][i+j]+=a[i]*y.a[j];
            t[1][i+j]+=a[i]*y.a[j+7]+a[i+7]*y.a[j];
            t[2][i+j]+=a[i+7]*y.a[j+7];
        }
        // T^7=T+1, phi^2=1+phi.
        for(int k=0;k<3;k++)for(int j=7;j<13;j++){
            t[k][j-7]+=t[k][j];t[k][j-6]+=t[k][j];
        }
        U mask=0;
        for(int i=0;i<7;i++)for(int j=0;j<2;j++){
            U v=t[j][i]+t[2][i];mask|=v;z.a[i+7*j]=v>>Q;
        }
        assert(!(mask&((1<<Q)-1)));
        return z;
    }
    K pow(int n)const{
        K r(1),z=*this;
        while(n){if(n&1)r=r*z;n>>=1;if(n)z=z*z;}
        return r;
    }
    K inv()const{
        assert(val()==0&&p>=1);
        K r=pow(16382).lift();
        for(int i=0;i<6;i++)r=r*(K(2)-*this*r);
        return r;
    }
};
using V=vector<K>;
using Mat=vector<V>;
struct A{
    vector<pair<int,K>> v;int loss=56;
    A(){}
    explicit A(int idx,K t=K(1)){v.emplace_back(idx,t);}
    K at(int i=0)const{for(auto &u:v)if(u.first==i){K r=u.second;r.p=min(loss,r.p);return r;}
        K q;q.p=loss;return q;}
    A operator+(const A& y)const{
        A z;z.loss=min(loss,y.loss);
        size_t i=0,j=0;
        while(i<v.size()||j<y.v.size()){
            if(j==y.v.size()||(i<v.size()&&v[i].first<y.v[j].first))z.v.push_back(v[i++]);
            else if(i==v.size()||v[i].first>y.v[j].first)z.v.push_back(y.v[j++]);
            else{z.v.emplace_back(v[i].first,v[i].second+y.v[j].second);i++;j++;}
        }
        return z;
    }
    A operator-(const A& y)const{A a=y;for(auto &u:a.v)u.second=-u.second;return *this+a;}
    A shift(int i)const{A a=*this;for(auto &u:a.v)u.second=u.second.shift(i);a.loss=min(56,a.loss+i);return a;}
    A times(const K& k)const{A a=*this;for(auto &u:a.v)u.second=u.second*k;a.loss=min(56,a.loss+k.val());return a;}
    int val()const{int s=loss;for(auto &u:v)s=min(s,u.second.val());return s;}
    int prec()const{int s=loss;for(auto &u:v)s=min(s,u.second.p);return s;}
};
using B=vector<A>;
int e,sg;
A factors[64];
int sqprec=56;
const A one(0),T(1);
A mono(int i){return A(e*i);}
K times_s(const K& v){K w=sg<0?-v:v;return abs(sg)>1?w.shift(1):w;}
A pack(K* t,int p,int n){
    A z;z.loss=p;
    for(int i=0;i<n;i++){
        t[i].p=min(p,t[i].p);
        if(t[i].val()>=t[i].p)z.loss=min(z.loss,t[i].p);
        else z.v.emplace_back(i,t[i]);
    }
    return z;
}
A operator*(const A& x,const A& y){
    K a[256];int n=0;
    for(auto &u:x.v)for(auto &w:y.v){
        int i=u.first,j=w.first,h=i%e+j%e,k=(i/e^j/e)*e,l=(i/e&j/e);
        K v=u.second*w.second;
        if(h>=e){h-=e;v=times_s(v);}
        if(l){
            for(auto &r:factors[l].v){
                int f=h+r.first;K d=v*r.second;
                if(f>=e){f-=e;d=times_s(d);}
                a[k+f]+=d;
            }
        }else a[k+h]+=v;
        n=max(n,k+e);
    }
    return pack(a,min({48,x.loss+y.val(),y.loss+x.val(),sqprec+x.val()+y.val()}),n);
}
A conjF(const A& x,int i){
    K a[4];
    for(auto &u:x.v){
        assert(u.first<e);
        int j=u.first*(e==2?3:i==0?7:5);
        a[j%e]=(j/e)%2?-u.second:u.second;
    }
    return pack(a,x.loss,e);
}
K fm(const A& x){
    A z=x*conjF(x,0);
    if(e==4)z=z*conjF(z,1);
    assert(z.v.size()==1&&z.v[0].first==0);
    return z.at();
}
A dual(const A& x){
    K a[256];int n=0;
    for(auto &u:x.v){
        int j=u.first/e,t=u.first%e;n=max(n,(j+1)*e);
        for(auto &w:factors[j].v){
            int h=(2*e-w.first-t)%e;
            K v=u.second*w.second;
            if((t+h+w.first)/e%2)v=times_s(v);
            a[j*e+h]+=v;
        }
    }
    return pack(a,min(x.loss,sqprec+x.val()),n);
}
K dot(const A& x,const A& y){
    K z;size_t i=0,j=0;
    while(i<x.v.size()&&j<y.v.size()){
        if(x.v[i].first<y.v[j].first)i++;
        else if(y.v[j].first<x.v[i].first)j++;
        else z+=x.v[i++].second*y.v[j++].second;
    }
    z.p=min({z.p,x.loss+y.val(),y.loss+x.val()});return z;
}
B dual(const B& b){B d;for(auto &a:b)d.push_back(dual(a));return d;}
V pairing(const B& b,const A& a,int n){
    V z;int t=__builtin_ctz(n);
    for(auto& u:b)z.push_back(dot(u,a).shift(t));return z;
}
Mat pairing(const B& b,const B& a,int n){
    Mat z;for(auto &u:b)z.push_back(pairing(a,u,n));return z;
}
Mat eye(int n){Mat z(n,V(n));for(int i=0;i<n;i++)z[i][i]=K(1);return z;}
int solve(Mat g,Mat& b){
    int n=g.size(),d=0;
    for(int i=0;i<n;i++){
        int r=i;
        for(int j=i+1;j<n;j++)if(g[j][i].val()<g[r][i].val())r=j;
        swap(g[r],g[i]);swap(b[r],b[i]);
        int t=g[i][i].val();assert(t>=0&&t<=7);d+=t;
        K u=g[i][i].shift(-t).inv();
        for(int j=i;j<n;j++)g[i][j]=u*g[i][j].shift(-t);
        for(auto &x:b[i])x=u*x.shift(-t);
        for(int j=0;j<n;j++)if(i!=j){
            K a=g[j][i];
            for(int k=i+1;k<n;k++)g[j][k]=g[j][k]-a*g[i][k];
            for(size_t k=0;k<b[j].size();k++)b[j][k]=b[j][k]-a*b[i][k];
        }
    }
    return d;
}
B extend(const B& base,const A& r){
    int n=base.size();
    B db=dual(base);Mat inv=eye(n);
    solve(pairing(db,base,n),inv);
    auto coord=[&](const A& a){
        V t=pairing(db,a,n),v(n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)v[i]+=inv[i][j]*t[j];
        return v;
    };
    A c,rr=r*r;
    int prev=-1,q;
    for(;;){
        V t=coord(rr-c*c);
        int v=n*10;
        for(int i=0;i<n;i++)v=min(v,n*t[i].val()+i);
        if(!(prev<v&&v<10*n))fprintf(stderr,"n=%d prev=%d v=%d\n",n,prev,v);
        assert(prev<v&&v<10*n);
        for(int i=0;i<n;i++)assert(t[i].p*n+i>v);
        prev=v;q=v/2;
        if(v%2)break;
        A f=base[q%n].shift(q/n);
        K lead=coord(f*f)[v%n].shift(-v/n);
        K a=(t[v%n].shift(-v/n)*lead.inv()).pow(8192).lift();
        c=c+f.times(a);
    }
    A z=(r-c)*base[(n-q%n)%n].shift(-(q+n-1)/n);
    B out(n*2);
    for(int i=0;i<n;i++){
        out[2*i]=base[i];
        out[2*i+1]=base[i]*z;
    }
    return out;
}

int pm(int a,int b,int poly){
    int z=0;
    while(b){
        if(b&1)z^=a;
        a<<=1;
        if(a&8)a^=poly;
        b>>=1;
    }return z;
}
int rank(Mat a){
    int n=a.size(),r=0;
    for(auto &row:a)for(auto &u:row)u=u.lift();
    for(int i=0;i<n;i++){
        int j=r;
        while(j<n&&a[j][i].val()>0)j++;
        if(j>=n)continue;
        swap(a[r],a[j]);
        K inv=a[r][i].inv();
        for(int k=i;k<n;k++)a[r][k]=(a[r][k]*inv).lift();
        for(j=r+1;j<n;j++){
            K t=a[j][i];
            if(t.val()==0)for(int k=i;k<n;k++)a[j][k]=(a[j][k]-t*a[r][k]).lift();
        }
        r++;
    }
    return r;
}
using BB=vector<B>;
void verify(const Mat& x,const Mat& y,int e){
    int n=x.size();
    for(int i=0;i<n;i++)if(i!=0&&i!=72&&!(i>=64&&(i-64)%e==0)){
        for(int j=0;j<n;j++){
            K t;
            for(int k=0;k<n;k++)t+=x[i][k]*y[k][j];
            assert((t-K(i==j?8:0)).val()>=4);
        }
    }
}
int component(int x,int y,int l){
    if(!x&&y<l)return 64*e;
    if(!x&&y==l)return 64;
    if(1<=x&&x<=l&&y==x-1)return 8*e;
    if(1<=x&&x<=l&&y==l+1)return e;
    if(x==l+1&&y==l)return 8;
    if(x==l+1&&y==l+1)return 1;
    return 0;
}
Mat matrix(const BB& L,const BB& P,bool transpose,int h){
    int l=L.size()-2;
    Mat rows;
    for(int i=0;i<l+2;i++){
        B dualb=dual(L[i]);
        Mat c(dualb.size());
        for(int j=0;j<l+2;j++){
            int n=transpose?component(j,i,l):component(i,j,l);
            Mat d=n?pairing(dualb,P[j],n):Mat(dualb.size(),V(P[j].size()));
            for(int r=0;r<int(c.size());r++)c[r].insert(c[r].end(),d[r].begin(),d[r].end());
        }
        int disc=solve(pairing(dualb,L[i],dualb.size()),c);
        int target=transpose?(i==l+1?0:i==l?14:e==4?106:h?52:44):(i==l+1?0:i==0?h?210:182:e==4?8:h?3:2);
        assert(disc==target);
        rows.insert(rows.end(),c.begin(),c.end());
    }
    assert(rows.size()==73&&rows[0].size()==73);return rows;
}
void run(int id,int poly,int c,int twist){
    e=id==4?4:2;
    sg=id==1||id==4?-1:id==2?2:-2;
    printf("%d %d %d %d ",id,poly,c,twist);fflush(stdout);
    factors[0]=one;sqprec=56;
    B F{one};A p=sg==-1?T-one:T;
    for(int i=1;i<e;i++)F.push_back(p*F.back());
    vector<int> g;
    for(int w=129;w;){
        int i=28-__builtin_clz(w);
        assert(i>=0);w^=poly<<i;g.push_back(i);
    }
    // Kummer projection.
    K t;t.a[1]=1<<Q;
    K z=t.pow(384);
    A Qs[7],As[7],Xs[7],Bs[7],Ts[7],Y[7];
    K y[7],d[7],ds[7];
    for(int i=0;i<7;i++){
        Qs[i]=one+p.times(z.pow(1<<i));
        K q=fm(Qs[i]);
        // Norm(1+phi*v)=1+v-v^2 over K7.
        K v;
        for(int k=0;k<6;k++)v=v+(q-K(1)-v+v*v)*(K(1)-v.shift(1)).inv();
        assert((K(1)+v-v*v-q).val()>=24);
        K phi;phi.a[7]=1<<Q;ds[i]=K(1)+v*phi;
    }
    for(int i=0;i<7;i++){
        As[i]=one;d[i]=K(1);
        for(int j:g){As[i]=As[i]*Qs[(i+j)%7];d[i]=d[i]*ds[(i+j)%7];}
        Xs[i]=e==4?As[i]*conjF(As[i],1):As[i];
        if(e==4)Ts[i]=As[i]*conjF(As[i],0);
        y[i]=fm(As[i]);
        assert((y[i]-K(1)).val()==1);
    }
    for(int i=0;i<6;i++){
        A v=i<3?A(0,y[i]):Xs[i-3];
        if(i>=3&&e==4)v=v*Ts[(i-3+c)%7];
        if(i>=3&&twist>=0)v=v.times(d[(i-3+twist)%7]);
        for(int j=0;j<(1<<i);j++)factors[j+(1<<i)]=factors[j]*v;
    }
    for(auto &v:factors){sqprec=min(sqprec,v.prec());assert(v.val()>=0);}
    assert(sqprec>=30);
    for(int i=0,b=1;i<7;i++,b=pm(b,2,poly)){
        int h[7]={};
        for(int j:g){
            h[(i+j)%7]++;
            for(int k=0;k<3;k++)if((b>>k)&1)h[(k+j)%7]--;
        }
        K f(1);
        for(int j=0;j<7;j++){
            assert(h[j]%2==0);
            K r=fm(Qs[j]);
            f=f*(h[j]>=0?r:r.inv()).pow(abs(h[j])/2);
        }
        Y[i]=mono(b).times(f);
        assert((Y[i]*Y[i]-A(0,y[i])).val()>=24);
    }
    B E{one};
    for(int i=0;i<3;i++)E=extend(E,Y[i]);
    B N=E;
    for(int i=0;i<3;i++){
        A v=one+(Y[i]*conjF(Xs[i],0)).times(y[i].inv());
        if(e==4){
            int j=(i+c)%7;
            v=v*(one+(Y[j]*conjF(Ts[j],1)).times(y[j].inv()));
        }
        N=extend(N,v*mono(8<<i));
    }
    int b=1;
    for(int i=0;i<c;i++)b=pm(b,2,poly);
    BB L{N},P;
    for(int r=0;r<8;r+=2)if(e==2||((r^b)>r&&(r^b^1)>r)){
        B U=F;
        for(int i=0;i<3;i++)U=extend(U,mono((8<<i)^pm(r,1<<i,poly)));
        P.push_back(U);L.push_back(F);
    }
    P.push_back(E);P.push_back({one});L.push_back({one});
    Mat a=matrix(L,P,false,id!=1),bmat=matrix(P,L,true,id!=1);
    verify(a,bmat,e);
    printf("%d %d ",rank(a),rank(bmat));
    for(auto *m:{&a,&bmat}){
        vector<int> t(73,0),u(73,0);
        int j=0;
        for(auto &z:m==&a?L:P){t[j]=1;j+=z.size();}
        j=0;for(auto &z:m==&a?P:L){u[j]=1;j+=z.size();}
        for(int i=0;i<73;i++)for(j=0;j<73;j++)(*m)[i][j]=(*m)[i][j].shift(u[j]-t[i]);
        printf("%d ",rank(*m));
    }
    puts("");fflush(stdout);
}
int main(int argc,char **argv){
    if(argc==5)run(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]));
    else for(int id=1;id<=4;id++)for(int poly:{11,13})for(int c=1;c<=(id==4?6:1);c++)for(int twist=-1;twist<7;twist++)run(id,poly,c,twist);
}
