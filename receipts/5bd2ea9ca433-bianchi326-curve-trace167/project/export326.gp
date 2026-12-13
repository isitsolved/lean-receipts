sel(K,S)={
 my(B=List(),C=K.cyc,G=K.gen,m=#C,J,v,D,T);
 for(mask=0,2^#S-1,
 J=matid(2);for(i=1,#S,if(bittest(mask,i-1),J=idealmul(K,J,S[i])));
 v=bnfisprincipal(K,J,0);
 for(k=0,2^m-1,D=J;
 for(i=1,m,if((v[i]+bittest(k,i-1)*C[i])%2,next(2));D=idealmul(K,D,idealpow(K,idealred(K,idealpow(K,G[i],-(v[i]+bittest(k,i-1)*C[i])/2)),2)));
 T=bnfisprincipal(K,D,3);if(norml2(T[1]),error("class",C,v,k,T));T=nfbasistoalg(K,T[2]);T*=denominator(T)^2;
 listput(B,T);listput(B,-T)));
 Vec(B)
}
pick(K,z)={my(p=z[1],c=z[2],A=idealprimedec(K,p));if(#A==1,return(A[1]));for(i=1,2,if(nfeltval(K,Mod(y,K.pol)+c,A[i])>0,return(A[i])));error("order")}
sq(K,d,P)={my(u);if(nfeltval(K,d,P,&u)%2,error("odd valuation"));issquare(nfmodpr(K,u,P))}
run(l,F,g,h,T,delta)={
 my(K=bnfinit(F),N=idealhnf(K,subst(g,a,Mod(y,F)),subst(h,a,Mod(y,F))),Q=vector(#T,i,pick(K,T[i])),d=subst(delta,a,Mod(y,F)),L=K,r=Mod(y,F),W,J,P,R,D,m,U,H,ok=0,V=List(),Z=List(),chars=List(),odd);
 if(d!=1,W=rnfequation(K,x^2-d,1);L=bnfinit(W[1]);r=W[2]);
 if(!bnfcertify(L),error("bnf"));
 J=matid(poldegree(L.pol));
 for(i=1,3,T0=[2,3,163][i];
 for(j=1,#(P=idealprimedec(L,T0)),
 J=idealmul(L,J,idealpow(L,P[j],if(T0==3,1+floor(3*P[j].e/2),1)))));
 R=bnrinit(L,J,1,3);m=#R.cyc;
 for(i=1,#T,if(978%T[i][1]==0,next);
 P=idealprimedec(L,T[i][1]);odd=T[i][3]%2;
 for(j=1,#P,if(T[i][2]>=0&&!nfeltval(L,r+T[i][2],P[j]),next);
 if(P[j].f>Q[i].f && odd,error("inert"));
 listput(V,bnrisprincipal(R,P[j],0));listput(Z,odd)));
 print("ROWS ",delta," ",Vec(V)," ",Vec(Z));forvec(c=vector(m,i,[0,2]),if(!norml2(c),next);
 for(i=1,#V,if((c*V[i]%3!=0)!=Z[i],next(2)));ok++;listput(chars,c));
 print(l," ",delta," ",R.cyc," ",ok/2);
 if(#chars,forprime(p=5,997,if(978%p==0,next);for(j=1,#(P=idealprimedec(L,p)),if(P[j].f!=1,next);
 U=bnrisprincipal(R,P[j],0);V=apply(c->(c*U)%3!=0,Vec(chars));if(#Set(V)==1,next);
 print("SEP ",U);print("separator p=",p," offset=",lift(-nfmodpr(L,r,P[j]))," character orders nontrivial=",V," curve odd=",poldegree(gcd(Mod(1,p)*(x^3-2174420*x+4936546769/4),lift(Mod(x,Mod(1,p)*(x^3-2174420*x+4936546769/4))^p)-x))==0);return())))
}
K=bnfinit(y^2+326);if(!bnfcertify(K),error("bnf"));T=[[2, 0, 0], [3, 1, 0], [3, 2, 0], [5, 2, 0], [5, 3, 0], [11, 2, 0], [11, 9, 0], [13, 5, 0], [13, 8, 0], [19, 4, 0], [19, 15, 0], [29, 14, 0], [29, 15, 0], [37, 9, 0], [37, 28, 0], [41, 17, 1], [41, 24, -1], [47, 12, -5], [47, 35, 5], [7, -1, 14], [59, 21, 0], [59, 38, 0], [67, 3, 0], [67, 64, 0], [71, 10, -11], [71, 61, 11]];B=sel(K,idealfactor(K,978)[,1]~);print("initial ",#B);for(i=1,#T,if(T[i][3]%2,B=select(d->sq(K,d,pick(K,T[i])),B)));print("remaining ",apply(lift,B));
for(i=1,#B,run("9.1",y^2+326,9,4+a,T,lift(B[i])));
quit

