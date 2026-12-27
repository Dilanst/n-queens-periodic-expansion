#include "tri.h"
Mat tr(const Mat&a){Mat b(m);for(int i=0;i<m;i++)for(int j=0;j<m;j++)for(int s:{0,1})b(i,j,s)=a(j,i,1-s).swapxy();return b;}
Mat flip(const Mat&a){Mat b(m);for(int i=0;i<m;i++)for(int j=0;j<m;j++)for(int s:{0,1})b(i,j,s)=a(i,m-1-j,s);return b;}
P cut(int w,int a,int b,int o,int l){
 if(!w&&((a>0)==(!o))){a=-a;b=-b;}
 return fld(l,w,a,b,2);
}
P density(int i,int j,int o){
 int a=x(i),b=x(j),h=sg(i),k=sg(j);
 return fld(0,a,h,0)*fld(0,b,0,k)*cut(a-b,h,-k,o,1)*cut(a+b-2*m,h,k,o,1);
}
Mat distort;
P strip(int i,int j,int o){
 if(i>j||(i==j&&sg(i)==(o?1:-1)))return 0.;
 int a=x(i),b=x(j),h=sg(i),k=sg(j);
 int t=2*b-a-2*m,dx=-h,dy=2*k;
 if(t<0){t=-t;dx=-dx;dy=-dy;}
 P U;
 if(t>=3)U=fld(1,t,dx,dy,3);
 else{
  // u(|v|) with v in [-2,4] / (2m). Separate the first derivative in |v| from the even coefficients.
  P y=pol[1][1][2],r;
  assert(K==7 && y.mass()<7.);
  for(int k=0;k<=K;k++)for(int s=0;s<=k;s++)r.a[id(s,0)]+=y.get(k,0)*binom(k,s)*(((k-s)&1)?-1:1)/ldexp(1.,s);
  r.e=safe(y.e+2e-13*y.mass());
  P v(1);v.a[id(1,0)]=dx;v.a[id(0,1)]=dy;
  // Polynomial projection of |v|. Its signed remainder is kept separately.
  P A,B;
  A.a[id(1,0)]=dx; B.a[id(0,1)]=dy/2;
  P u=P(101./112)+A*(7./8)+B*(29./16)+B*B*(117./112)+B*B*B*(-35./48)
      +A*B*(81./80)+A*B*B*(-9./8)+A*B*B*B*(3./16)+A*A*(33./112)
      +A*A*B*(-3./8)+A*A*B*B*(-15./112)+A*A*A*B*(-1./8);
  P V=v*v;P even(0),odd(0);
  for(int d=K/2;d>=0;d--){
    even=even*V+P(r.get(2*d,0));
    odd=odd*V+P(2*d+1<=K?r.get(2*d+1,0):0.);
  }
  U=even+odd*u;U.e+=1e-11+r.e;
  odd.e+=1e-11;
  distort(i,j,o)=fld(0,b,0,k)*cut(b-a,-h,k,o,0)*fld(1,a,h,0)*odd;
 }
 return fld(0,b,0,k)*cut(b-a,-h,k,o,0)*fld(1,a,h,0)*U;
}
void save(ofstream&f,const Mat&a,const char*tag){
 a.check(tag); f.write((const char*)a.a.data(),a.a.size()*sizeof(P));
}
#include "joint.h"
#ifndef MAIN_CUB
int main(int argc,char**argv){
 assert(atoi(argv[1])==32 && K==7);
 init(atoi(argv[1]));Mat H(m),Z(m),p(m),one(m);distort=Mat(m);
 for(int i=0;i<m;i++)for(int j=0;j<m;j++)for(int o:{0,1}){
  H(i,j,o)=ko(i,j,o); Z(i,j,o)=strip(i,j,o); p(i,j,o)=density(i,j,o);one(i,j,o)=1.;
 }
 ofstream f("matrix"+to_string(m)+"_"+to_string(K)+".bin",ios::binary);
 save(f,p,"p");Mat Zwide=Z;
 for(int i=0;i<Zwide.a.size();i++)Zwide.a[i].e=safe(Zwide.a[i].e+distort.a[i].norm()*13);
 save(f,Zwide,"Z");
 auto a=solve(H,6),b=solve(H*(-1),7);
 auto D=(a+b)*.25,O=(a+b*(-1))*.25;
 save(f,D,"D");save(f,O,"O");
 Mat Y=Z+flip(Z),X=Z+flip(Z)*(-1);
 Mat RY=Y+mul(a,Y)*(-1);
 Mat Bp=p+mul(tr(Y),RY)*(-2.);
 Mat Bm=one+p*(-1);
 Mat Bo=mul(tr(X),X)*(-1);
 Bp.check("B+");Bm.check("B-");Bo.check("Bi");
 Mat up=solve(Bp,8),um=solve(Bm,6),uo=solve(Bo,6);
 Mat Zp=RY+mul(RY,up)*(-1),Zo=X+mul(X,uo)*(-1);
 Mat ir=mul(a,Y)*(-1)+mul(RY,up)*(-1);Mat io=mul(X,uo)*(-1);
 Mat oo=mul(Zp,tr(RY)),oi=mul(Zo,tr(X));
 proof(up,ir,oo,Y,a,H,p,false);
 proof(uo,io,oi,X,a,H,p,true);
 save(f,up,"up");save(f,um,"um");save(f,uo,"uo");
 save(f,ir,"ir");save(f,io,"io");save(f,oo,"oo+");save(f,oi,"oo odd");
}
#endif
