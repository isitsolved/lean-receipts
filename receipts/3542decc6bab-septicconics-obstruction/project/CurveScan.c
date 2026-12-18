/* Power-basis evaluator for cyclic septics. C99, no platform headers. */
extern int printf(const char *,...);
extern int scanf(const char *,...);
extern void abort(void);
#define require(q) do { if(!(q)) {printf("failed line %d\n",__LINE__);abort();} } while(0)
typedef unsigned long long W;
typedef unsigned int I;
typedef struct {I c[6];} V;
static I p,d;
static V root[11], branch[6], quad[6];
static W exp7, recip;
static I rep[6],m[6],nr, inv[512];
static signed char cache[512*512+514];
static int readnum(void){int n;require(scanf("%d",&n)==1);return n;}
static inline I red(I v){
    I k=(I)(((W)v*recip)>>32);
    I r=v-k*p;
    return r>=p?r-p:r;
}
#define DEF(N) \
static inline V mul##N(V a,V b){ \
 I t[2*N];for(int i=0;i<2*N;i++)t[i]=0; \
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)t[i+j]+=a.c[i]*b.c[j]; \
 V z={{0}};for(int i=0;i<N;i++){I s=t[i];for(int j=N;j<2*N-1;j++)s+=t[j]*root[j].c[i];z.c[i]=red(s);} \
 return z; \
} \
static inline V pow##N(V x){V y=root[0]; W n=exp7;while(n){if(n&1)y=mul##N(y,x);n>>=1;if(n)x=mul##N(x,x);}return y;}
DEF(1)
DEF(2)
DEF(3)
DEF(6)
static V mul(V a,V b){return d==6?mul6(a,b):d==3?mul3(a,b):d==2?mul2(a,b):mul1(a,b);}
static I eq(V a,V b){for(I i=0;i<d;i++)if(a.c[i]!=b.c[i])return 0;return 1;}
static int sym(V x){
    I ix=0;
    if(d==6){
        V z=pow6(x);
        for(I i=0;i<7;i++)if(eq(z,root[i]))return i;
        require(0);
    }
    if(d==1){ix=x.c[0];if(!ix)return -1;}
    else {
        I h=0;
        while(h<d && !x.c[h])h++;
        if(h==d)return -1;
        I a=inv[x.c[h]];
        if(h==0){ix=red(a*x.c[1]);if(d==3)ix=ix*p+red(a*x.c[2]);}
        else ix=p*p+(d==2?0:h==1?red(a*x.c[2]):p);
    }
    if(cache[ix]>=0)return cache[ix];
    V z=d==3?pow3(x):d==2?pow2(x):pow1(x);
    for(I i=0;i<7;i++)if(eq(z,root[i]))return (cache[ix]=(signed char)i);
    require(0);return -1;
}
static I power8[7]={1,2,4,3,6,7,5};
static void scan(I t){
    for(I i=0;i<6;i++)for(I j=0;j<d;j++)branch[i].c[j]=readnum();
    for(I i=0;i<6;i++)for(I j=0;j<i;j++)if(eq(branch[i],branch[j])){printf("%u -1\n",t);return;}
    I det=0;
    for(I r=0;r<nr;r++){
        I i=rep[r]; V z=root[0];
        for(I j=0;j<6;j++)if(i!=j){
            V a={{0}};for(I l=0;l<d;l++)a.c[l]=red(branch[i].c[l]+p-branch[j].c[l]);
            z=mul(z,a);
        }
        int e=sym(z);require(e>=0);det+=e*m[r];
        quad[i]=mul(branch[i],branch[i]);
    }
    I s=1,u=1,a=0,b=0;
    for(int k=-1;k<(int)p;k++){
        V y[6];
        for(I r=0;r<nr;r++){
            I i=rep[r];y[r]=branch[i];
            if(k>=0)for(I j=0;j<d;j++)y[r].c[j]=red(quad[i].c[j]+k*branch[i].c[j]);
        }
        for(I l=0;l<p;l++){
            I log=0,r;
            for(r=0;r<nr;r++){
                V z=y[r]; z.c[0]=red(z.c[0]+l); int e=sym(z);
                if(e<0)break;
                log+=e*m[r];
            }
            if(r==nr){s^=power8[log%7];u^=power8[(7-log%7)%7];}
        }
        if(k==-1){a=s;b=u;}
    }
    printf("%u %u %u %u %u %u\n",t,a,s,b,u,power8[det%7]);
}
int main(void){
    int q;
    while(scanf("%d",&q)==1 && q>0){
        p=q;d=readnum();require(p<512 && (d==1||d==2||d==3||d==6));
        recip=((W)1<<32)/p;
        for(I i=0;i<512*512+514;i++)cache[i]=-1;
        for(I i=1;i<p;i++)for(I j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
        W card=1;for(I i=0;i<d;i++)card*=p;
        exp7=(card-1)/7;
        nr=6/d;
        for(I i=0;i<nr;i++){rep[i]=readnum();m[i]=readnum();}
        for(I i=0;i<11;i++){root[i]=(V){{0}};for(I j=0;j<d;j++)root[i].c[j]=readnum();}
        printf("p%u\n",p);
        int n=readnum();for(int i=0;i<n;i++)scan(readnum());
    }
    return 0;
}
