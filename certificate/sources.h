#pragma once

// Incluir después de obli.h y de la API de integración. Se presupone
// obli::setup(p,D,O) y que resto.h deja a cero sus llamadas a Y y Z.
//
// RESTO (15)-(16), z=1. Sea s la suma de los seis u de una casilla.
// Por Gd=M+E, a_i=R_i(p s)-f_i+k_i-q_i (PROYECCION, apartado 2).
// Entonces Y=R_1 R[p(s-6p)]. Su contribución, junto con la de Z, es
//       -D_1(p T Y) - K_1(k/2+3q).
// Si <b,v>=D_1(p T v) para campos simétricos, la primera parte es
//       -int p(s-6p) T(R_1 b).
// El adjunto integra directamente las fibras de p. No se aproxima
// el corte de p(r,r-d) por el modelo de una franja de ancho fijo.
namespace src {

using Vec = std::vector<P>;
inline Vec axial, oblique, endpoints, middle, kPart;

// Un punto del panel fino i tiene coordenada local (offset(i)+s)/2
// en el panel grueso i/2. En la mitad derecha ambas bases se invierten.
inline int offset(int i) { return (i%2 ? 1 : -1)*sg(i/2); }

inline P affine(double a, double b, double c) {
    P p(a);
    p.a[id(1,0)]=b;
    p.a[id(0,1)]=c;
    return p;
}

// Sustitución afín. Los coeficientes de u,v aquí son diádicos exactos.
// Sólo hacen falta valores del modelo original en su triángulo. El
// error uniforme original se añade una vez al final de Horner.
inline P compose(const P &p, const P &u, const P &v) {
    P sum;
    for (int i=K;i>=0;--i) {
        P row;
        for (int j=K-i;j>=0;--j) row=row*v+P(p.get(i,j));
        sum=sum*u+row;
    }
    sum.e=safe(sum.e+p.e);
    return sum;
}

inline P restrict1(const P &p,int a) {
    P result;
    const P u=affine(0.5*a,0.5,0);
    for(int i=K;i>=0;--i) result=result*u+P(p.get(i,0));
    result.e=safe(result.e+p.e);
    return result;
}

inline Vec fine(const Vec &v) {
    assert(v.size()==m);
    Vec out(2*m);
    for(int i=0;i<2*m;++i) out[i]=restrict1(v[i/2],offset(i));
    return out;
}

inline P average(const Vec &v) {
    P sum;
    for(const P &z:v) sum=sum+z.area();
    return sum*(1./v.size());
}

// Integra M(x,t)^2 dt con el corte local s=t.
inline P rowSquare(const Mat &M,int i) {
    P sum;
    for(int j=0;j<m;++j) {
        const P &a=M(i,j,0),&b=M(i,j,1);
        sum=sum+segment(b*b,P(1),0,1)+segment(a*a,P(1),1,3);
    }
    return sum*(1./m);
}

// A(x,y) v(y) en paneles finos, con medidas positivas en las dos
// mitades plegadas. A viene en paneles gruesos, v en paneles finos.
inline Vec applyFine(const Mat &A,const Vec &v) {
    assert(v.size()==2*m);
    Vec out(2*m);
    for(int i=0;i<2*m;++i) {
        const int a=offset(i);
        const P u=affine(0.5*a,0.5,0);
        P sum;
        for(int j=0;j<2*m;++j) {
            const int b=offset(j);
            const P t=affine(0.5*b,0,0.5);
            auto part=[&](int o,int l,int r) {
                return segment(compose(A(i/2,j/2,o),u,t),v[j],l,r);
            };
            if(a==b) sum=sum+part(1,0,1)+part(0,1,3);
            else sum=sum+part(a>b,0,3);
        }
        out[i]=sum*(0.5/m);
    }
    return out;
}

// Medida puntual d0 en 0 y 1, dH en 1/2. El segundo argumento de
// cada núcleo tiene coordenada local -1, -1, +1 respectivamente.
inline P points(const Mat &A,int i,const P &d0,const P &dH) {
    int j=i/2;
    P edge=A(j,0,1).eval(1,-1)+A(j,m-1,1).eval(1,-1);
    P mid=A(j,m/2-1,0).eval(1,1);
    return restrict1(edge*d0+mid*dH,offset(i));
}

// (A+B*s+C*t)/(4m). En los interiores de los triángulos usados
// abajo su panel grueso y el orden local son constantes. Un punto
// interior diádico decide los dos mediante aritmética entera.
struct Coord {
    int A,B,C;
    int twice(int s,int t) const { return 2*A+B*s+C*t; }
    Coord operator-(const Coord &q) const { return {A-q.A,B-q.B,C-q.C}; }
    Coord operator-() const { return {-A,-B,-C}; }
};

// width=2 indica coordenadas divididas por 8m en vez de 4m.
inline P pull(const Mat &M,Coord x,Coord y,int s,int t,int width=1) {
    int i=x.twice(s,t)/(8*width), j=y.twice(s,t)/(8*width);
    assert(i>=0 && i<m && j>=0 && j<m);
    int a=x.A-(4*i+2)*width, b=y.A-(4*j+2)*width;
    int dx=sg(i),dy=sg(j);
    int sx=dx*(2*a+x.B*s+x.C*t),sy=dy*(2*b+y.B*s+y.C*t);
    assert(sx!=sy);
    double ux=0.5*dx/width,uy=0.5*dy/width;
    return compose(M(i,j,sx>sy),
        affine(ux*a,ux*x.B,ux*x.C),affine(uy*b,uy*y.B,uy*y.C));
}

inline P pull1(const Vec &v,Coord x,int s,int t) {
    int i=x.twice(s,t)/8;
    assert(v.size()==m && i>=0 && i<m);
    double h=0.5*sg(i);
    return compose(v[i],affine(h*(x.A-4*i-2),h*x.B,h*x.C),P());
}

// Por simetría de p y el promedio sobre los cuatro signos, basta
// r,c <= 1/2. Poner x=|r-c|, y=1-r-c. En un cuadrado de lado 1/(2m)
// con i+j par sólo r-c puede cambiar de panel. Con i+j impar sólo
// r+c puede hacerlo. El signo de t lleva ambos cortes a s=t.
// El orden local de x,y sólo cambia en el borde, ya que x+y y x-y
// valen ±2r o ±2c más una constante entera.
// En el mismo corte se resta 2 (Z+flip Z)^t bo. La traspuesta sin
// el 2 es int p(r,c) bo(|r-c|) dc. Al reflejar c se intercambian
// |D| y |A|. La media de L_DA sobre los cuatro signos es simétrica
// en sus dos argumentos por L_DA(d,a)=L_DA(-a,-d).
inline Vec fiber(const Mat &p,const Mat &l,const Vec &bo,Vec &directA) {
    Vec out(2*m);
    directA.resize(2*m);
    for(int i=0;i<m;++i) {
        P sum, cross;
        for(int j=0;j<m;++j) {
            Coord r{2*i+1,1,0},c{2*j+1,0,((i+j)&1)?-1:1};
            for(int o:{0,1}) {
                int s=o?1:-1,t=-s;
                Coord d=r-c,a=Coord{4*m,0,0}-r-c;
                if(d.twice(s,t)<0) d=-d;
                P den=pull(p,r,c,s,t);
                P h=den*pull(l,d,a,s,t);
                P z=den*(pull1(bo,d,s,t)+pull1(bo,a,s,t));
                sum=sum+segment(h,P(1),o?0:1,o?1:3);
                cross=cross+segment(z,P(1),o?0:1,o?1:3);
            }
        }
        // El reflejo c -> 1-c duplica el peso 1/(2m) del panel.
        out[i]=out[2*m-1-i]=sum*(1./m);
        directA[i]=directA[2*m-1-i]=cross*(0.5/m);
    }
    return out;
}

// Para d>=0, (Z+flip Z) ba(d)=2 int_d^1 p(r,r-d) ba(r) dr,
// pues ba es par respecto de 1/2. La misma fibra da q_o=int p^2 dr.
// Usar s,t crecientes en los paneles finos de d y r. Los cortes
// r-d=k/m y 2r-d=k/m sólo pueden dar t=s o t=(s±1)/2.
// En cada mitad u<s, u>s, sustituir t=(u+s)/2 y t=(u±1)/2.
// Los cuatro trozos cubren [-1,1] y tienen jacobiano 1/2.
inline void diagonalFiber(const Mat &p,const Vec &ba,Vec &directO,Vec &qo) {
    directO.resize(2*m);
    qo.resize(2*m);
    for(int i=0;i<2*m;++i) {
        Coord d{4*i+2,2,0};
        P cross, sq;
        for(int j=i;j<2*m;++j) {
            int h=sg(j/2);
            for(int o:{0,1}) {
                if(i==j && o) continue; // r<d
                int s=o?1:-1,u=-s;
                for(int inner:{0,1}) {
                    int a=inner?0:u, b=inner;
                    Coord r{4*j+2+a,b,1};
                    P den=pull(p,r,r-d,s,u,2);
                    P v=compose(ba[j],affine(0.5*h*a,0.5*h*b,0.5*h),P());
                    cross=cross+segment(den*v,P(1),o?0:1,o?1:3);
                    sq=sq+segment(den*den,P(1),o?0:1,o?1:3);
                }
            }
        }
        // Pasar de s creciente a la coordenada plegada de d.
        if(sg(i/2)<0) {
            cross=cross.swapxy().trace(-1);
            sq=sq.swapxy().trace(-1);
        }
        directO[i]=cross*(0.5/m);
        qo[i]=sq*(0.25/m);
    }
}

inline void sources(const Mat &p,const Mat &Z,const Mat &D,const Mat &O,
                    const Mat &up,const Mat &um,const Mat &uo,
                    const Mat &ir,const Mat &io,const Mat &oo,const Mat &oi) {
    assert(m>0 && m%2==0 && obli::l[1][0][0].n==m);
    (void)io; // Los campos son pares en cada eje.
    (void)Z;  // Las franjas directas se integran en coordenadas físicas.
    const Mat &l00=obli::l[1][0][0], &l01=obli::l[1][0][1];
    const Mat &l10=obli::l[1][1][0], &l11=obli::l[1][1][1];
    Mat lmean=(l00+l01+l10+l11)*0.25;
    Vec bo(m),w2(m),edge(m),center(m),ldd(m),ks(m);
    kPart.resize(2*m);
    for(int i=0;i<m;++i) {
        P w=p(0,i,0).eval(0,-1);
        w2[i]=w*w;
    }
    for(int i=0;i<m;++i) {
        int j=m-1-i;
        P gD=D(i,j,0).trace()+O(i,i,0).trace();
        P gA=D(j,i,0).trace()+O(j,j,0).trace();
        P ld=(obli::l[0][0][0](i,i,0).trace()+
              obli::l[0][1][1](i,i,0).trace())*0.5;
        edge[i]=w2[i]*(gD+gA);
        int h=i<m/2 ? m/2-1-i : i-m/2;
        center[i]=p(i,m/2-1,0).eval(1,1)*w2[h].swapxy().trace(-1);
        // D_1(p Tv)=A_1(v)-K_1(v) con v sólo oblicuo.
        // Cuatro copias de [0,1] al plegar D y A. La parte de A_1
        // vale 2 int w^2 g_A v_D y la de K_1 vale 4 int ld v_D.
        bo[i]=w2[i]*gA*0.5-ld;
        P ka=(up(i,i,0).trace()+um(i,i,0).trace())*0.5+
             uo(i,i,0).trace()+P(0.5);
        P ko=D(i,i,0).trace()*2.-(oo(i,i,0).trace()+oi(i,i,0).trace())*0.5;
        ldd[i]=ld;
        ks[i]=(ka*0.5+rowSquare(p,i)*3.)*edge[i]-ko*ld*2.;
    }
    // L_DA tiene además la doble delta r=1/2, c>=1/2, masa
    // w(c-1/2)^2/2. Se reparte por simetría entre los dos ejes.
    // Por eje queda center/8 y su integral como masa en 1/2.
    P d0=average(edge)*0.25, dH=average(center)*0.125;
    Vec directA,directO,qo;
    Vec ba=fiber(p,lmean,bo,directA);
    for(int i=0;i<2*m;++i) {
        int j=i/2;
        ba[i]=ba[i]+restrict1(edge[j]*0.5+center[j]*0.125,offset(i));
    }
    diagonalFiber(p,ba,directO,qo);
    bo=fine(bo);
    // Bloque de Schur en la suma axial par. Zp actúa de eje a
    // oblicua positiva. El adjunto lleva un 2 por las dos mitades.
    Vec ua=applyFine(up,ba), crossA=applyFine(tr(ir),bo);
    Vec crossO=applyFine(ir,ba), uoB=applyFine((D+O+oo*(-1.))*2.,bo);
    axial.resize(2*m); oblique.resize(2*m);
    for(int i=0;i<2*m;++i) {
        int j=i/2;
        // Para d>0 las dos masas de extremo sólo ven p(1,1-d).
        // La central exige r=1/2>=d. El reflejo suma otra copia.
        P dp=p(0,j,0).eval(0,-1)*d0*2.;
        if(j<m/2) {
            P half=p(m/2-1,m/2-1-j,1).eval(0,1).swapxy().trace(-1);
            dp=dp+half*dH*2.;
        }
        kPart[i]=restrict1(ks[j],offset(i))-
                 qo[i]*restrict1(ldd[j],offset(i))*12.;
        axial[i]=ba[i]-ua[i]-points(up,i,d0,dH)-(crossA[i]+directA[i])*2.;
        oblique[i]=bo[i]-uoB[i]-crossO[i]-directO[i]-
                   points(ir,i,d0,dH)-restrict1(dp,offset(i));
    }
    // Parte identidad del bloque axial, tratada como medida en run.
    endpoints.assign(m,d0);
    middle.assign(m,dH);
}

inline F local(const Site &s) {
    F den=p(s.r,s.c);
    return den*(U(R,s.r,C,s.c)+U(R,s.r,D,s[D])+U(R,s.r,A,s[A])+
                U(C,s.c,D,s[D])+U(C,s.c,A,s[A])+U(D,s[D],A,s[A])+
                V(D,s[D],A,s[A])-F(6)*den);
}

inline void run() {
    integral("src_K",1,[](X t,X,X,X)->F {
        return univar(kPart,t);
    });
    integral("src_regular",2,[](X r,X c,X,X)->F {
        Site s{r,c};
        return F(-2)*local(s)*(univar(axial,r)+univar(oblique,abs(s[D])));
    });
    integral("src_bordes",1,[](X c,X,X,X)->F {
        return F(-4)*univar(endpoints,c)*local(Site{X(0),c});
    });
    integral("src_centro",1,[](X c,X,X,X)->F {
        return F(-2)*univar(middle,c)*local(Site{X(0.5),c});
    });
}

} // namespace src
