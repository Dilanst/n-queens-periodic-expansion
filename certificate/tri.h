#include <string>
// Taylor models on [-1,1]^2, with restriction to one of two ordered triangles.
#include <cmath>
#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <fstream>
#include <iomanip>
#include <limits>
#include <cfenv>
#ifdef NDEBUG
#error Keep the certificate assertions enabled.
#endif
using namespace std;
#ifndef DGR
#define DGR 7
#endif
constexpr int K=DGR, N=(K+1)*(K+2)/2;
int id(int i,int j){return (i+j)*(i+j+1)/2+j;}
constexpr double guard=1+4e-12; // <= 2^14 operations on any path
double safe(double a){return (a+1e-290)*guard;}
struct P{
  double a[N]={},e=0;
  P(double c=0){a[0]=c;}
  double get(int i,int j)const{return a[id(i,j)];}
  double mass()const{double s=0;for(auto v:a)s+=abs(v);return s;}
  double norm()const{return safe(mass()+e);}
  P operator+(const P&b)const{
    P y;double z=0; for(int i=0;i<N;++i){y.a[i]=a[i]+b.a[i];z+=abs(y.a[i]);}
    y.e=safe(e+b.e+z*3e-16);return y;
  }
  P operator-(const P&b)const{return *this+b*(-1);}
  P operator*(double b)const{P y;for(int i=0;i<N;++i)y.a[i]=a[i]*b;
    y.e=safe((e+3e-16*mass())*abs(b));return y;}
  P operator*(const P& b)const{
    P y;double t=0;
    for(int i=0;i<=K;i++)for(int j=0;j<=i;j++){
      int a0=id(i-j,j); double v=a[a0]; if(v==0)continue;
      for(int k=0;k<=K;k++){
        int w=k*(k+1)/2;int o=(i+k)*(i+k+1)/2+j;
        if(k+i<=K)for(int l=0;l<=k;l++)y.a[o+l]+=v*b.a[w+l];
        else for(int l=0;l<=k;l++)t+=abs(v*b.a[w+l]);}}
    y.e=safe(t+e*b.norm()+b.e*mass()+2e-14*mass()*b.mass());return y;
  }
  P swapxy()const{P y=*this;for(int i=0;i<=K;i++)for(int j=0;j<=i;j++)y.a[id(i-j,j)]=get(j,i-j);return y;}
  P trace(int sign=1)const{
    P y;for(int i=0;i<=K;i++)for(int j=0;j<=i;j++)y.a[id(i,0)]+=get(i-j,j)*((j&1)?sign:1);
    y.e=safe(e+3e-15*mass());return y;
  }
  P eval(int which,int s)const{
    if(which==0)return swapxy().eval(1,s);
    P y;for(int i=0;i<=K;i++)for(int j=0;j<=i;j++)y.a[id(i-j,0)]+=get(i-j,j)*((j&1)?s:1);
    y.e=safe(e+3e-15*mass());return y;
  }
  P area()const{P y;for(int i=0;i<=K;i+=2){y.a[0]+=get(i,0)/(i+1);}
    y.e=safe(e+3e-15*mass());return y;}
  void print()const{cout<<setprecision(13)<<a[0]<<" +/- "<<e<<endl;}
};
int m;
vector<P> pol[2][3];
void init(int b){
 static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST && b==32 && K==7);
 m=b; ifstream f("tab"+to_string(m)+"_"+to_string(K)+".txt");assert(f);
 for(int g:{0,1})for(int i=0;i<=2*m;i++)for(int j:{0,1,2}){
   P q; long long h; for(int l=0;l<=K;l++){f>>h; q.a[id(l,0)]=ldexp((double)h,-45);}
   f>>h; assert(f && h>=0);q.e=safe(ldexp((double)h,-54));pol[g][j].push_back(q);
 }
}
int binom(int a,int b){int c=1;for(int i=0;i<b;i++)c=c*(a-i)/(i+1);return c;}
double ipow(double x,int n){double y=1;for(int j=0;j<n;j++)y*=x;return y;}
P fld(int g,int index,int dx,int dy,int width=1,int div=1){
 if(index<0){assert(g==1); index=-index;dx=-dx;dy=-dy;}
 assert(index<=2*m&&abs(dx)+abs(dy)<=width);
 const P &u=pol[g][width-1][index];
 P p;p.e=u.e;
 for(int i=0;i<=K;i++)for(int j=0;j<=i;j++){
    if((!dx&&i>j)||(!dy&&j))continue;
    int v=binom(i,j)*(((dx<0 && (i-j)%2)^(dy<0 && j%2))?-1:1);
    p.a[id(i-j,j)]=u.get(i,0)*v*ipow(double(abs(dx))/(width*div),i-j)*ipow(double(abs(dy))/(width*div),j);
 }
 p.e=safe(p.e+2e-14*p.mass());return p;
}
// x_i(s)=(x(i)+sg(i)*s)/(2m) . Fold the right half to keep anti-diagonal cuts ordered.
int x(int i){return 2*i+1;}
int sg(int i){return i<m/2?1:-1;}
P ko(int i,int j,int o){ // o=0 if s<=t, i.e. t>=s. 
 if(i+j>=m|| (i+j==m-1&&((sg(i)>0)==(o==1))))return P();
 int b=x(i),d=x(j),sx=sg(i),sy=sg(j);
 return fld(1,b,sx,0)*fld(1,d,0,sy)*fld(0,m-(b+d)/2,-sx,-sy,2,2)*fld(0,m+(b-d)/2,sx,-sy,2,2);
}
struct Mat{
 int n;vector<P> a;
 Mat(int l=0):n(l),a(2*l*l){}
 P &operator()(int i,int j,int o){return a[2*(i*n+j)+o];}
 const P &operator()(int i,int j,int o)const{return a[2*(i*n+j)+o];}
 Mat operator+(const Mat&b)const{Mat y(n);for(int i=0;i<a.size();i++)y.a[i]=a[i]+b.a[i];return y;}
 Mat operator*(double b)const{Mat y(n);for(int i=0;i<a.size();i++)y.a[i]=a[i]*b;return y;}
 void centre(){for(P& f:a)f.e=0;}
 double norm(double *col=nullptr)const{
   double u=0,w=0;for(int i=0;i<n;i++){double v=0;
   for(int j=0;j<n;j++){double q=max((*this)(i,j,0).norm(),(*this)(i,j,1).norm());u=max(u,q);v+=q;}
   w=max(w,v/m);}
   if(col)*col=safe(w);return safe(u);
 }
 void check(const char*tag)const{
   double v,e=0,r=norm(&v);for(const auto&f:a)e=max(e,f.e);
   cout<<tag<<" max "<<r<<" row "<<v<<" err "<<e<<endl;
 }
};
// integrate A(s,u)B(u,t) du/2 from l to r. l,r encode -1, s, t, +1.
// norm lost terms + input enclosures * max length, roundoff bound by sum of moduli
P segment(const P &a,const P &b,int l,int r,bool rad=true){
 double am=a.mass(),bm=b.mass();P y;
 if((am+a.e)==0||(bm+b.e)==0)return y;
 double loss=0;
 for(int i=0;i<=K;i++)for(int v=0;v<=K-i;v++){
   double a0=a.get(i,v);if(a0==0)continue;
   for(int j=0;j<=K;j++)for(int w=0;w<=K-j;w++){
      double b0=b.get(w,j); if(b0==0)continue;
      int d=v+w+1;double c=.5*a0*b0/d;
      auto endpoint=[&](int h,double k){
        int p=i+(h==1?d:0),q=j+(h==2?d:0);
        if(p+q>K)loss+=abs(k);
        else y.a[id(p,q)]+=h==0&&(d&1)?-k:k;
      };
      if(!l&&r==3&&!(d&1))continue;
      endpoint(l,-c);endpoint(r,c);
   }
 }
 y.e=safe(loss+(rad?a.e*(bm+b.e)+am*b.e:0)+1e-12*am*bm);
 return y;
}
Mat mul(const Mat&A,const Mat&B){
 int n=A.n;Mat c(n);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  P y[2];
  for(int k=0;k<n;k++){
    const auto &a=A(i,k,0),&b=A(i,k,1),&u=B(k,j,0),&v=B(k,j,1);
    if(&a==&b)abort();
    auto same=[](const P&x,const P&y){for(int t=0;t<N;t++)if(x.a[t]!=y.a[t])return false;return true;};
    auto rad=[](const P&a,const P&b){return safe(a.e*b.norm()+a.mass()*b.e);};
    if(same(a,b)&&same(u,v)){P q=segment(a,u,0,3,false);q.e=safe(q.e+max(a.e,b.e)*max(u.norm(),v.norm())+a.mass()*max(u.e,v.e));y[0]=y[0]+q;y[1]=y[1]+q;}
    else{
      bool l=same(a,b),h=same(u,v);
      
      P tmp[2];
      tmp[0]=segment(b,u,0,1,false)+segment(a,u,1,2,false)+segment(a,v,2,3,false);
      tmp[1]=segment(b,u,0,2,false)+segment(b,v,2,1,false)+segment(a,v,1,3,false);
      for(int o:{0,1}){tmp[o].e=safe(tmp[o].e+max({rad(b,u),rad(a,v),o?rad(b,v):rad(a,u)}));y[o]=y[o]+tmp[o];}
    }
  }
  for(int o:{0,1})c(i,j,o)=y[o]*(1./m);
 }
 return c;
}
Mat solve(const Mat&H,int k){
 // W = H(I+H)^-1. compute a candidate by Newton's method then validate independently.
 Mat w(H.n);
 for(int i=0;i<k;i++){
   Mat r=H+w*(-1)+mul(H,w)*(-1);
   w=w+r+mul(w,r)*(-1);w.centre();
 }
 Mat err=H+w*(-1)+mul(H,w)*(-1);double a,b;
 double R=err.norm(&a);w.norm(&b);err.check("defect");
 assert(a<1);
 double radius=safe((1+b)*R/(1-a));
 cout<<"validated radius "<<radius<<endl;
 for(auto &p:w.a)p.e=radius;
 return w;
}




