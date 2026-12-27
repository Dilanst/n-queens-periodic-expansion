#define MAIN_CUB
#include "mean.cpp"
#include "obli.h"
#include "cub.h"
constexpr int R=0,C=1,D=2,A=3;
struct Site{X r,c;X operator[](int i)const{return i==0?r:(i==1?c:(i==2?r-c:r+c-X(1)));}};
Tab den,dd,od,ar,ac,io1,io2,oz,oi1,Ltab[2][2][2],avgL[2],plusB;
F p(X r,X c){return den.at(r,c);}
F w(X c){return p(0,c);}
F V(int i,X x,int j,X y){
 return i==j?dd.at(abs(x),abs(y)):od.at(abs(x),abs(y),true);
}
F U(int i,X x,int j,X y){
 if(i<j){swap(i,j);swap(x,y);}
 if(i<2)return (i==j?ar:ac).at(x,y);
 if(j<2){
   if(i==D&&j==C)x=-x;
   bool plus=pos(x);X a=plus?x:-x;
   X c=y-x;
   F direct(0);if(pos(c)&&pos(X(1)-c))direct=p(y,c);
   return direct+(plus?io1:io2).at(a,y);
 }
 F t=V(i,x,j,y);
 bool s=pos(x),q=pos(y);
 return t-F(.5)*(oz.at(abs(x),abs(y))+(i!=j?F(0):F(s==q?1:-1)*oi1.at(abs(x),abs(y))));
}
F G(int i,X x,int e,X c){X b=e==0?c:X(1)-c;return V(i,x,D,b)+V(i,x,A,X(1)-b);}
F L(int j,X x,X y){
 bool nx=!pos(x),ny=!pos(y);
 return Ltab[j==A][nx][ny].at(nx?-x:x,ny?-y:y);
}
F Y(int i,X x){return 0;}
F Z(int i,X x){return 0;}
F mean4(int j,X x,X u,X y,X v){
 if(!pos(X(1)-x-u)||!pos(X(1)-y-v))return F(0);
 X r=.5*(X(1)+x+u),c=.5*(X(1)-x+u),s=.5*(X(1)+y+v),d=.5*(X(1)-y+v);
 F a=plusB.at(r,s)+plusB.at(r,d)+plusB.at(c,s)+plusB.at(c,d);
 return F(2)*p(r,c)*p(s,d)*a*V(A,u,j==D?A:D,v)*avgL[j==A].at(x,y);
}
#include "t1.h"
#include "resto.h"
#include "sources.h"
int main(int argc,char**argv){
 init(atoi(argv[1]));
 low=atoi(argv[2]);high=atoi(argv[3]);
 for(int i=1;i<=4;i++)nb[i]=atoi(argv[3+i]);
 if(argc>8)want=argv[8];
 Mat p(m),Z(m),D(m),O(m),up(m),um(m),uo(m),ir(m),io(m),oo(m),oi(m),unit(m);
 for(auto&z:unit.a)z=P(1.);
 ifstream f("matrix"+to_string(m)+"_"+to_string(K)+".bin",ios::binary);
 for(Mat *a:{&p,&Z,&D,&O,&up,&um,&uo,&ir,&io,&oo,&oi}){
  f.read((char*)a->a.data(),a->a.size()*sizeof(P));assert(f);
 }
 obli::setup(p,D,O);
 src::sources(p,Z,D,O,up,um,uo,ir,io,oo,oi);
 den.init(p);dd.init(D);od.init(O,true);
 ar.init((up+um+unit)*.5+uo);ac.init((up+um*(-1)+unit*(-1))*.5);
 io1.init((ir+io)*.5);io2.init((ir+io*(-1))*.5);
 oz.init(oo);oi1.init(oi);
 plusB.init(up);
 for(int j:{0,1})avgL[j].init((obli::l[j][0][0]+obli::l[j][1][1])*.5,true);
 for(int j:{0,1})for(int a:{0,1})for(int b:{0,1})Ltab[j][a][b].init(obli::l[j][a][b],true);
 t1::run();resto::run();src::run();
 cout<<"TOTAL "<<full<<" "<<rfull<<endl;
}
