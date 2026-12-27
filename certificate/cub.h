#include "poly.h"
#include <csetjmp>
#include <memory>
#include <map>
#include <cstring>
#include <chrono>
struct X{
 double x,l[4]={};
 X(double d=0):x(d){}
};
X operator+(X a,X b){a.x+=b.x;for(int i=0;i<4;i++)a.l[i]+=b.l[i];return a;}
X operator-(X a,X b){a.x-=b.x;for(int i=0;i<4;i++)a.l[i]-=b.l[i];return a;}
X operator*(X x,double b){x.x*=b;for(double&z:x.l)z*=b;return x;}
X operator*(double a,X x){return x*a;}
X operator-(X a){return a*(-1);}
struct Sect{
 Poly p;
 map<array<int,5>,pair<Sect*,Sect*>> kids;
 explicit Sect(int d):p(d){}
 Sect() {}
 ~Sect(){for(auto&v:kids){delete v.second.first;delete v.second.second;}}
};
Sect* here;
int dim,base;
double dot4(const double *a,const double*b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3];}
double n1(const double *a){return abs(a[0])+abs(a[1])+abs(a[2])+abs(a[3]);}
double mid(X x){return x.x+dot4(x.l,here->p.cent);}
jmp_buf jmp;
array<int,5> plane;
bool pos(X a){
 double l=n1(a.l);
 if(a.x>=l)return true;
 if(a.x<=-l)return false;
 auto &p=here->p;bool lt=0,gt=0;
 // All inputs are dyadic. If |x| and the slopes are at most 8 and
 // have denominator <= 16384 then nonzero vertex values are >= 2^-34.
 assert(l<=8);
 for(int i=0;i<5;i++){double v=16384*(i==4?a.x:a.l[i]);assert(v==int(v));}
 for(int i=0;i<p.n;i++){
   double y=a.x+dot4(p.vertex[i],a.l);
   lt|=y < -1e-11;gt|=y > 1e-11;
   if(lt&&gt){
    double t=1;
    for(;;t*=2){
     assert(t<=1e7);
     bool good=true;
     for(int i=0;i<5;i++){
       double b=t*(i<4?a.l[i]:a.x);
       if(int(b)!=b){good=false;break;}
       plane[i]=int(b);
     }
     if(good)break;
    }
    while(1){bool v=0;for(auto z:plane)v|=(z%2)!=0;if(v)break;for(int&i:plane)i/=2;}
    for(int i:plane)assert(abs(i)<=16);
    longjmp(jmp,1);
   }
 }
 assert(lt||gt);return gt;
}
X abs(X a){return pos(a)?a:-a;}
// affine jet around centroid, certified sup/mean radii on normalized cell
double sigma(const double *a){
 double v=0;auto &p=here->p;
 for(int i=0;i<dim;i++)v+=a[i]*dot4(a,p.cov[i]);
 return sqrt(max(0.,v)+1e-9*n1(a)*n1(a));
}
double supL(const double *a){
 double s=n1(a)+abs(dot4(a,here->p.cent));return s+1e-10*n1(a);
}
struct F{
 double c=0,l[4]={},r=0,h=0;
 F(double x=0):c(x){}
};
F operator-(F a){a.c=-a.c;for(auto&v:a.l)v=-v;return a;}
F operator+(F a,const F&b){
 a.c+=b.c;for(int i=0;i<4;i++)a.l[i]+=b.l[i];
 double t=1e-14*(1+abs(a.c)+n1(a.l));
 a.r=safe(a.r+b.r+t);a.h=safe(a.h+b.h+t);
 return a;
}
F operator-(F a,F b){return a+(-b);}
F operator*(const F&a,const F&b){
 F y(a.c*b.c);for(int i=0;i<4;i++)y.l[i]=a.c*b.l[i]+b.c*a.l[i];
 double s=supL(a.l),t=supL(b.l);
 double q=2e-14*(1+(abs(a.c)+s)*(abs(b.c)+t));
 y.r=safe(q+abs(a.c)*b.r+abs(b.c)*a.r+(s+a.r)*(t+b.r));
 y.h=safe(q+(abs(a.c)+s)*b.h+(abs(b.c)+t)*a.h+sigma(a.l)*sigma(b.l)+min(a.r*b.h,b.r*a.h));
 return y;
}
struct Piece{
 double a[15],r,rr,rs,ss;
 bool split;
 Piece(const P&f){
  r=f.e;rr=0;ss=0;rs=0;
  for(int k=0;k<=K;k++)for(int j=0;j<=k;j++){
    int i=k-j;double v=f.get(i,j);
    if(k>4){r+=abs(v);continue;}
    a[id(i,j)]=v;
    rr+=abs(v)*i*(i-1)*.5;rs+=abs(v)*i*j;ss+=abs(v)*j*(j-1)*.5;
  }split=false;
 }
 F at(X x,X y)const{
    double s=mid(x),t=mid(y);
    assert(abs(s)<1.00000001&&abs(t)<1.00000001);
    double u=0,ux=0,uy=0;
    for(int k=4;k>=0;k--){
      double q=0,r=0;
      for(int j=4-k;j>=0;j--){r=r*t+q;q=q*t+a[id(k,j)];}
      ux=ux*s+u;uy=uy*s+r;u=u*s+q;
    }
    F out(u);
    double X1=supL(x.l),Y1=supL(y.l),X2=sigma(x.l),Y2=sigma(y.l);
    for(int i=0;i<4;i++)out.l[i]=ux*x.l[i]+uy*y.l[i];
    double g=r+1e-10*(1+abs(u)+abs(ux)+abs(uy)+rr+ss+rs);
    out.r=safe(g+rr*X1*X1+rs*X1*Y1+ss*Y1*Y1);
    out.h=safe(g+rr*X2*X2+rs*X2*Y2+ss*Y2*Y2);
    return out;
 }
};
struct Cell{int i;X t;};
Cell cell(X x,int n){
 X y=(1.*n)*x;
 int i=min(n-1,max(0,(int)floor(mid(y))));
 if(!pos(y-X(i))||!pos(X(i+1)-y))abort();
 return {i,(y*2.-X(2*i+1))*(i<n/2?1.:-1.)};
}
struct Tab{
 vector<Piece>a;
 void init(const Mat &M,bool jump=false){
   a.clear();for(auto&q:M.a)a.emplace_back(q);
   for(int i=0;i<m;i++)for(int j=0;j<m;j++){
     int o=2*(i*m+j);auto &b=a[o];auto&c=a[o+1];double d=0;
     for(int k=0;k<15;k++)d+=abs(b.a[k]-c.a[k]);
     if(!jump&&d<1.e-5){b.r=safe(max(b.r,c.r+d));continue;}
     b.split=d>0;
     if(!b.split)b.r=max(b.r,c.r);
   }
 }
 F at(X x,X y,bool inside=false)const{
   auto b=cell(x,m),c=cell(y,m);int t=2*(b.i*m+c.i);
   if(a[t].split){
     bool up=inside&&b.i+c.i==m-1 ? pos((c.t-b.t)*sg(b.i))==(sg(b.i)>0):pos(c.t-b.t);
     if(!up)t++;
   }
   return a[t].at(b.t,c.t);
 }
};
F univar(const vector<P>&v,X x){
 auto b=cell(x,int(v.size()));
 return Piece(v[b.i]).at(b.t,X(0));
}
struct Acc{
 double val=0,err=0,total=0;long long num=0;
 void add(F a,const Poly&p){
   val+=p.vol*a.c;err+=p.vol*(a.h+3e-9*(1+abs(a.c)+n1(a.l)+a.r));
   total+=p.vol*(1+abs(a.c));num++;
 }
};
int low=1,high=4,nb[5]={0,1,1,1,1};
const char *want="";
using Fun=F(*)(X,X,X,X);
X args[4];
void recurse(Sect*t,Acc &ret,Fun fun){
 here=t;
 if(!setjmp(jmp)){
   F v=fun(args[0],args[1],args[2],args[3]);
   ret.add(v,t->p);return;
 }
 auto& z=t->kids[plane];
 if(!z.first){
   z={new Sect,new Sect};t->p.split(plane.data(),plane[4],z.first->p,z.second->p);
 }
 recurse(z.first,ret,fun);recurse(z.second,ret,fun);
}
double full=0,rfull=0;
void integral(const char*name,int d,Fun fun){
 if(d<low||d>high||!strstr(name,want))return;
 dim=d;base=nb[d];assert((base&(base-1))==0);
 Sect root(d);Acc ret;
 auto t=chrono::steady_clock::now();
 long long num=1;
 for(int i=0;i<d;i++)num*=base;
 for(long long k=0;k<num;k++){
   long long b=k;
   for(int i=0;i<4;i++){args[i]=X((b%base+.5)/base);b/=base;if(i<d)args[i].l[i]=.5/base;}
   recurse(&root,ret,fun);
 }
 assert(ret.num<1000000000LL);
 double v=ret.val/num,err=safe((ret.err+(ret.total+ret.err)*(ret.num*3e-16+3e-13))/num);
 full+=v;rfull+=err;
 cout<<name<<" "<<dim<<" "<<setprecision(13)<<v<<" "<<err<<" "<<ret.num<<" "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}

