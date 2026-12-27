#pragma once

// RESTO.md (16), z=1. Cada fila ya lleva su signo y la medida del cubo.
// L(j,x,y) incluye las dos deltas simples de (7), sin su doble delta.
namespace resto {

inline X oblique(X s) { return 2.0*s-X(1); }
inline F w2(X t) { F a=w(t); return a*a; }

inline F localU(const Site& s, int i, int j) {
    F a=U(i,s[i],j,s[j]);
    if (i>=D && j>=D) a=a+V(i,s[i],j,s[j]);
    return a;
}

// Los indices l,m son las dos familias complementarias a i,j.
inline F pairWeight(const Site& s, int i, int j, int l, int m) {
    F a=localU(s,i,l)+localU(s,j,l)+localU(s,i,m)+localU(s,j,m);
    return localU(s,l,m)+F(2)*a-F(12)*p(s.r,s.c)-Y(l,s[l])-Y(m,s[m]);
}

inline F edgeT(X c) {
    Site s{X(0),c};
    return G(D,s[D],1,c)+G(A,s[A],1,c);
}

inline F jFactor(int e, const Site& s) {
    return p(s.r,s.c)*w(s.c)*(G(D,s[D],e,s.c)+G(A,s[A],e,s.c));
}

inline F axialSum(int i, X x, const Site& s) {
    return U(i,x,R,s.r)+U(i,x,C,s.c);
}

inline F edgeN(X x, const Site& s) {
    F vd=V(D,x,D,s[D]), va=V(D,x,A,s[A]);
    return (vd+va)*U(D,x,R,s.r)+vd*U(D,x,A,s[A])+va*U(D,x,D,s[D]);
}

inline F uvPair(int j, X x, X y) {
    return U(D,x,j,y)*V(D,x,j,y);
}

inline void run() {
    // (8) con B_ij=pW_ij. En la cara P, p(P)=w(c).
    integral("resto_P_C",1,[](X c,X,X,X)->F {
        Site s{X(0),c};
        return w2(c)*(G(D,s[D],1,c)*pairWeight(s,C,D,R,A)
                     +G(A,s[A],1,c)*pairWeight(s,C,A,R,D));
    });
    integral("resto_P_DA",2,[](X r,X c,X,X)->F {
        Site s{r,c};
        return p(r,c)*pairWeight(s,D,A,R,C)*L(A,s[D],s[A]);
    });
    integral("resto_P_DA_dd",1,[](X v,X,X,X)->F {
        // Delta(2r-1) y c=(1+v)/2 aportan 1/2 cada una.
        X t=0.5*v;
        Site s{X(0.5),X(0.5)+t};
        return F(0.25)*p(s.r,s.c)*pairWeight(s,D,A,R,C)*w2(t);
    });
    integral("resto_K_C",1,[](X c,X,X,X)->F {
        return -Z(C,c)*w2(c)*edgeT(c);
    });
    integral("resto_K_D",1,[](X v,X,X,X)->F {
        X x=oblique(v);
        return F(4)*Z(D,x)*L(D,x,x);
    });
    integral("resto_J0J1",3,[](X r,X c,X d,X)->F {
        // Fila comun, dos columnas independientes.
        return F(0.5)*jFactor(0,Site{r,c})*jFactor(1,Site{r,d});
    });
    integral("resto_T2_id",2,[](X r,X c,X,X)->F {
        Site s{r,c};
        return -p(r,c)*w2(c)*(G(D,s[D],0,c)*G(A,s[A],1,c)
                            +G(A,s[A],0,c)*G(D,s[D],1,c));
    });

    // (12), primera linea. H_C depende de la columna t de las marcas,
    // asi que se abre L_DA[H_C] con las cuatro partes de (7).
    integral("resto_T2_C",3,[](X r,X c,X t,X)->F {
        Site s{r,c};
        return F(2)*p(r,c)*w2(t)*axialSum(C,t,s)*G(D,s[D],0,t)*G(A,s[A],1,t);
    });
    integral("resto_T2_C_d0",2,[](X r,X c,X,X)->F {
        Site s{r,c};
        X t=-s[D];
        if (!pos(t)) return F(0);
        return F(-2)*p(r,c)*w2(t)*axialSum(C,t,s)*G(A,s[A],1,t);
    });
    integral("resto_T2_C_d1",2,[](X r,X c,X,X)->F {
        Site s{r,c};
        X t=s[A];
        if (!pos(t)) return F(0);
        return F(-2)*p(r,c)*w2(t)*axialSum(C,t,s)*G(D,s[D],0,t);
    });
    integral("resto_T2_C_dd",1,[](X v,X,X,X)->F {
        X t=0.5*v;
        Site s{X(0.5),X(0.5)+t};
        return F(0.5)*p(s.r,s.c)*w2(t)*axialSum(C,t,s);
    });

    // (12), segunda linea. F_D^1=delta(x-(1-c))-G_D^1.
    integral("resto_T2_D1_d",1,[](X c,X,X,X)->F {
        return F(4)*w2(c)*edgeN(X(1)-c,Site{X(0),c});
    });
    integral("resto_T2_D1",2,[](X c,X v,X,X)->F {
        X x=oblique(v);
        return F(-8)*w2(c)*G(D,x,1,c)*edgeN(x,Site{X(0),c});
    });

    // (12), tercera linea. En ambas deltas dobles se elimina x con
    // jacobiano uno. DD fija x=y-1 y DA fija x=-y.
    integral("resto_T2_D2",3,[](X r,X c,X v,X)->F {
        Site s{r,c};
        X x=oblique(v);
        return F(-8)*p(r,c)*axialSum(D,x,s)*
            (L(D,x,s[D])*V(D,x,A,s[A])+L(A,x,s[A])*V(D,x,D,s[D]));
    });
    integral("resto_T2_D2_DD_dd",2,[](X r,X c,X,X)->F {
        Site s{r,c};
        if (!pos(s[D])) return F(0);
        X x=s[D]-X(1);
        return F(-4)*p(r,c)*w2(-x)*V(D,x,A,s[A])*axialSum(D,x,s);
    });
    integral("resto_T2_D2_DA_dd",2,[](X r,X c,X,X)->F {
        Site s{r,c};
        if (!pos(s[A])) return F(0);
        X x=-s[A];
        return F(-4)*p(r,c)*w2(-x)*V(D,x,D,s[D])*axialSum(D,x,s);
    });

    // (13). La reflexion de columnas intercambia D y A. Se fija
    // i=D y se duplica la suma, tambien en los terminos de borde.
    integral("resto_T3_O",2,[](X u,X v,X,X)->F {
        X x=oblique(u), y=oblique(v);
        return F(16)*(uvPair(D,x,y)*L(D,x,y)+uvPair(A,x,y)*L(A,x,y));
    });
    integral("resto_T3_O_dd",1,[](X t,X,X,X)->F {
        return F(4)*w2(t)*(uvPair(D,-t,X(1)-t)+uvPair(A,-t,t));
    });
    integral("resto_T3_C",2,[](X c,X v,X,X)->F {
        X x=oblique(v);
        return F(-8)*w2(c)*G(D,x,0,c)*G(D,x,1,c)*U(D,x,C,c);
    });
    integral("resto_T3_C_d",1,[](X c,X,X,X)->F {
        // U incluye el directo entero sobre las dos trazas.
        X a=-c, b=X(1)-c;
        return F(4)*w2(c)*(G(D,a,1,c)*U(D,a,C,c)+G(D,b,0,c)*U(D,b,C,c));
    });
    integral("resto_T3_repetida",1,[](X c,X,X,X)->F {
        // T_c ya contiene ambas oblicuas. Corregir una sola vez.
        return F(-2)*w2(c)*w(c)*edgeT(c);
    });
}

} // namespace resto
