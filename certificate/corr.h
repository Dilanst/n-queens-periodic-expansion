// If B is a bivariate multiplier acting on the second variable of the
// hinge, bound the signed integral by its mean and its conditional RMS.
double peak(const Mat&b,int i,int j){return max(b(i,j,0).norm(),b(i,j,1).norm());}
double mismatch(const Mat&e,int i,int k,const Mat&b,int j,bool trans){
 assert(peak(b,k,j)<1.e4);
 if(peak(e,i,k)<1.e-25)return 1.e-20;
 double a=e(i,k,0).a[0],d=b(k,j,0).a[0];
 double v=0,w=0;
 for(int t:{0,1}){
  const P&u=e(i,k,t);const P&q=b(k,j,t);
  v=max(v,u.norm()-abs(u.a[0])+abs(a-u.a[0]));
  w=max(w,q.norm()-abs(q.a[0])+abs(d-q.a[0]));
 }
 return safe((trans?.05*abs(a*d):0.)+.28*(v*peak(b,k,j)+abs(a)*w));
}
Mat corr(const Mat&b,bool trans,bool cross){
 Mat y(m);Mat e=trans?tr(distort):distort;
 for(int i=0;i<m;i++)for(int j=0;j<m;j++){
  double err=0;
  for(int k=0;k<m;k++){
    int u=trans?m-1-i:i,v=trans?k:m-1-k;
    err+=mismatch(e,i,k,b,j,trans);
    if(peak(e,u,v)>1.e-25){
     double a=e(u,v,0).a[0],d=b(k,j,0).a[0],r=0,w=0;
     for(int t:{0,1}){
       const P&p=e(u,v,t);const P&q=b(k,j,t);
       r=max(r,p.norm()-abs(p.a[0])+abs(a-p.a[0]));
       w=max(w,q.norm()-abs(q.a[0])+abs(d-q.a[0]));
     }
     err+=(trans?.05*abs(a*d):0.)+.28*(r*peak(b,k,j)+abs(a)*w);
    }else err+=1.e-20;
    if(cross){
      int l=trans?m-1-j:j;
      err+=.28*.28*(peak(e,i,k)+peak(e,u,v))*(peak(e,j,k)+peak(e,l,v));
    }
  }
  y(i,j,0).e=y(i,j,1).e=safe(err/m);
 }
 return y;
}
