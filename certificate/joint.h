// Right defect for the coupled equations, using exact direct strips
#include "corr.h"
void proof(Mat&up,Mat&ir,Mat&oo,Mat Y,Mat a,Mat H,Mat p,bool odd){
 up.centre();ir.centre();oo.centre();
 up=(up+tr(up))*.5;oo=(oo+tr(oo))*.5;up.centre();oo.centre();
 int h=odd?1:2;
 auto j=Y+ir;
 Mat f=odd?oo*(-1):a+oo*(-2);
 Mat r00=up*(-1)+mul(tr(Y),j)*(-h);
 Mat r01=tr(ir)*(-1)+mul(tr(Y),f)*(-1);
 Mat r10=ir*(-1)+mul(Y,up)*(-1);
 Mat r11=oo+mul(Y,tr(j))*(-1);
 if(!odd){r00=r00+p+mul(p,up)*(-1);r01=r01+mul(p,tr(j))*(-1);r10=r10+mul(H,j)*(-1);r11=r11+mul(H,oo);}
 r00=r00+(corr(j,true,true)+tr(corr(Y,true,false)))*h;
 r01=r01+corr(f,true,false);
 r10=r10+corr(up,false,false);
 if(!odd){r01=r01+tr(corr(tr(p),false,false));r10=r10+tr(corr(tr(H),true,false));}
 r11=r11+corr(tr(j),false,true)+tr(corr(tr(Y),false,false));
 r11=r11*h;r01=r01*h;
 for(int i=0;i<m;i++)for(int v=0;v<m;v++)for(int o:{0,1})
   j(i,v,o).e=safe(j(i,v,o).e+13*(distort(i,v,o).norm()+distort(i,m-1-v,o).norm()));
 int n=m*2;
 vector<double> w(n*n),r(n*n),e(n*n),t(n*n);
 auto add=[&](vector<double>&R,const Mat&A,int i,int j,double s){
 for(int u=0;u<m;u++)for(int v=0;v<m;v++)R[(m*i+u)*n+m*j+v]=safe(s*max(A(u,v,0).norm(),A(u,v,1).norm()));};
 add(w,up,0,0,1);add(w,tr(j),0,1,h);add(w,j,1,0,1);add(w,f,1,1,1);
 add(r,r00,0,0,1);add(r,r01,0,1,1);add(r,r10,1,0,1);add(r,r11,1,1,1);
 double amax=0,bmax=0,cmax=0;
 for(int i=0;i<n;i++){
  double s=0,q=0;for(int l=0;l<n;l++){s+=r[i*n+l];q+=w[i*n+l];cmax=max(cmax,r[i*n+l]);}
  amax=max(amax,s/m);bmax=max(bmax,q/m);
 }
 amax=safe(amax);bmax=safe(bmax);assert(amax<.3);
 fill(e.begin(),e.end(),safe(cmax*(1+bmax)/(1-amax)));
 for(int it=0;it<6;it++){
  for(int i=0;i<n;i++)for(int v=0;v<n;v++){
    double s=0;for(int u=0;u<n;u++)s+=(w[i*n+u]+e[i*n+u])*r[u*n+v];
    t[i*n+v]=safe(r[i*n+v]+s/m);
  } e.swap(t);
 }
 for(int i=0;i<m;i++)for(int v=0;v<m;v++)for(int o:{0,1}){
  up(i,v,o).e=min(e[i*n+v],e[v*n+i]);ir(i,v,o).e=min(e[(m+i)*n+v],e[v*n+m+i]/h);
  oo(i,v,o).e=min(e[(m+i)*n+m+v],e[(m+v)*n+m+i])/h;
 }
 cout<<"joint defect "<<amax<<" "<<cmax<<" "<<bmax<<endl;
}
