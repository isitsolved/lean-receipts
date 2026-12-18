/* Cycle and overlap tests in an inner Nielsen class, C99. */
typedef unsigned char bb;
typedef unsigned short ss;
typedef unsigned int ui;
extern int printf(const char *,...);
extern int fflush(void *);
extern void abort(void);
#include "Nielsen.h"
#define CHECK(c) do { if(!(c)){printf("failed at line %d\n",__LINE__);fflush(0);abort();}}while(0)
static inline ui normalize(bb *a){
    ui x=ab[a[0]][0],y=ab[a[0]][1];
    for(ui j=1;j<6;j++)for(ui k=0;k<2;k++){
        ui z=ab[a[j]][k];
        if(z==x||z==y) continue;
        const bb *p=act[nm[a[0]][z]];
        CHECK(p[a[0]]==0 && p[a[1]]<12);
        return (((p[a[1]]*72u+p[a[2]])*72u+p[a[3]])*72u+p[a[4]])*72u+p[a[5]];
    }
    abort();
}

static bb seen[12*72*72*72*72/8];
static inline ui visit(ui v){
    CHECK(v<12*72*72*72*72);
    bb t=1u<<(v&7);
    ui k=v>>3;
    if(seen[k]&t)return 1;
    seen[k]|=t;
    return 0;
}
static inline int eligible(bb *a){
    ui g=0,z=9;
    int x=1,y=1;
    for(ui j=0;j<6;j++){
        g=mul[g][gen[j][a[j]]];
        bb l=ab[a[j]][0],r=ab[a[j]][1];
        if(z==9 && l!=0 && l!=8)z=l;
        if(z==9 && r!=0 && r!=8)z=r;
        x&=(l==0||r==0);
        y&=(l==8||r==8);
    }
    return z==1 && !x && !y && g && mul[g][g]==0;
}
static inline void step(bb *a,ui j){
    if(j==5){
        ui v=0;
        for(ui i=0;i<5;i++)v=mul[v][gen[i][a[i]]];
        a[5]=act[rev[v]][a[5]];
    }else{
        ui t=tw[j][a[j]][a[j+1]];
        a[j]=t/72;
        a[j+1]=t%72;
    }
}

static inline ui move(ui v, const char *w){
    bb a[6]={0};
    for(int i=5;i>0;i--){a[i]=v%72;v/=72;}
    for(;*w;w++){CHECK(*w>='1'&&*w<='6');step(a,*w-'1');}
    return normalize(a);
}
#include "cycles.h"
static ui queries[66*6],answers[66*6];
static ui overlaps[363];
static bb marked[sizeof(seen)];
static ui find(ui v,ui cycle_index){
    if(marked[v>>3]&(1u<<(v&7))){
        ui j=0;
        for(ui i=0;i<66*6;i++)if(queries[i]==v)answers[i]=cycle_index+1;
        for(ui i=0;i<363;i++)if(overlaps[i]==v)j++;
        return j;
    }
    return 0;
}
static void mark(ui v){CHECK(v<sizeof(seen)*8);marked[v>>3]|=1u<<(v&7);}
int main(void){
   const char *w="13524614325623";
   ui tot=0;
   for(ui j=0;j<66;j++){
       for(ui i=0;i<6;i++){
           char s[2]={'1'+i,0};
           mark(queries[6*j+i]=move(keys[j],s));
       }
   }
   ui k=460922;
   for(ui i=0;i<363;i++){
       mark(overlaps[i]=move(k,"555"));
       k=move(k,w);
   }
   CHECK(k==460922);
   ui cross=0;
   for(ui j=0;j<66;j++){
       ui v=keys[j],count=0;
       bb a[6]={0};ui z=v;
       for(int i=5;i>0;i--){a[i]=z%72;z/=72;}
       CHECK(!z && eligible(a) && normalize(a)==v);
       do{
           CHECK(!visit(v));
           ui j0=find(v,j);
           if(keys[j]==16757 && j0){
               printf("overlap %u %u\n",v,j0);
               cross+=j0;
           }
           count++;v=move(v,w);
       }while(v!=keys[j]);
       CHECK(count==lengths[j]);
       tot+=count;
       printf("cycle %u %u %u\n",keys[j],count,tot);
       fflush(0);
   }
   CHECK(tot==34512896 && cross==1);
   bb hit[66]={1};
   for(ui p=0;p<66;p++)for(ui i=0;i<66*6;i++){
       CHECK(answers[i] && answers[i]<=66);
       ui j=answers[i]-1;
       if(hit[i/6]||hit[j])hit[i/6]=hit[j]=1;
   }
   for(ui i=0;i<66;i++)CHECK(hit[i]);
   printf("PASS %u on 66 cycles, connected, overlap %u\n",tot,cross);
   return 0;
}
