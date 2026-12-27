#pragma once

// T1.md, z = 1. Cada integral incluye el signo, los dos ejes, las
// orientaciones y el divisor de simetría. El sector (15) ya está incluido.
namespace t1 {

inline int other(int i) { return i == D ? A : D; }
inline F square(F f) { return f*f; }
inline F weight(const Site& x) { return p(x.r,x.c); }
inline F u(int i, const Site& x, int j, const Site& y) {
    return U(i,x[i],j,y[j]);
}
inline F v(int i, const Site& x, int j, const Site& y) {
    return V(i,x[i],j,y[j]);
}
inline F oblique(const Site& x, const Site& y) {
    return v(D,x,D,y)+v(D,x,A,y)+v(A,x,D,y)+v(A,x,A,y);
}
inline F axial(const Site& x, const Site& y) {
    return u(R,x,R,y)+u(R,x,C,y)+u(C,x,R,y)+u(C,x,C,y);
}

// (7). Tras designar la ruta V, las dos familias admisibles en cada
// extremo de U son R y la oblicua complementaria.
inline F roots(X c) {
    const Site x{X(0),c}, y{X(1),c};
    const F rr=u(R,x,R,y);
    F sum(0);
    for (int i=D; i<=A; ++i) {
        for (int j=D; j<=A; ++j) {
            const int a=other(i), b=other(j);
            sum=sum+v(i,x,j,y)*(rr+u(R,x,b,y)+u(a,x,R,y)+u(a,x,b,y));
        }
    }
    return F(0.5)*square(w(c))*sum;
}

// (8). El L_i de esta sección tiene dos etiquetas de salida axiales.
inline F oneB(X c, const Site& y) {
    const Site t{X(1),c};
    return v(D,t,D,y)+v(A,t,D,y);
}
inline F oneL(int i, const Site& x, const Site& y) {
    const int a=other(i);
    return u(R,x,R,y)+u(R,x,C,y)+u(a,x,R,y)+u(a,x,C,y);
}
inline F oneGL(const Site& x, const Site& y) {
    return v(D,x,A,y)*oneL(D,x,y)+v(A,x,A,y)*oneL(A,x,y);
}
inline F oneWeight(X c, const Site& y) {
    return F(-2)*square(w(c))*weight(y);
}

// (10). Los argumentos c y d son las columnas de X e Y.
inline F distWeight(X r, X c, X d) {
    return p(r,c)*p(r,d)*w(c)*w(d);
}
inline F continuation(const Site& x, int e, X t) {
    return G(D,x[D],e,t)+G(A,x[A],e,t);
}

// (12)-(14). L es la parte S_j con las dos deltas simples ya integradas.
inline F regular(int j, const Site& x, const Site& y) {
    return L(j,x[D],y[j]);
}
inline F remaining(int j, const Site& x, const Site& y) {
    return v(A,x,other(j),y);
}
inline F regularBoth(const Site& x, const Site& y) {
    return regular(D,x,y)*remaining(D,x,y)+regular(A,x,y)*remaining(A,x,y);
}
inline Site fromObliques(X d, X a) {
    return Site{(X(1)+d+a)*0.5,(X(1)-d+a)*0.5};
}
inline F volume(int j, X u0, X u1, X u2, X u3) {
    const X dx=u0*2.0-X(1), ax=u1*2.0-X(1);
    const X dy=u2*2.0-X(1), ay=u3*2.0-X(1);
    if (!pos(X(1)-abs(dx)-abs(ax))) return F(0);
    if (!pos(X(1)-abs(dy)-abs(ay))) return F(0);
    const Site x=fromObliques(dx,ax), y=fromObliques(dy,ay);
    // 2^4 por las cuatro oblicuas y (1/2)^2 al recuperar las casillas.
    return F(4)*weight(x)*weight(y)*axial(x,y)*remaining(j,x,y)*regular(j,x,y);
}
inline F doubleWeight(const Site& x, const Site& y) {
    return weight(x)*weight(y)*square(w(x.c-x.r));
}
inline F doubleFree(int j, X r, X c, X s) {
    if (!pos(c-r)) return F(0);
    const X h=j==D ? X(1)+r-c : c-r;
    if (!pos(s-h)) return F(0);
    const Site x{r,c}, y{s,j==D ? s-h : X(1)+h-s};
    return doubleWeight(x,y)*axial(x,y)*remaining(j,x,y);
}

inline void run() {
    integral("T1_raices",1,[](X c,X,X,X)->F {
        return roots(c);
    });

    // Las seis filas de (8), en el orden de la tabla.
    integral("T1_una_cubo",3,[](X c,X s,X d,X)->F {
        const Site x{X(0),c}, y{s,d};
        return -oneWeight(c,y)*oneB(c,y)*oneGL(x,y);
    });
    integral("T1_una_R",2,[](X c,X d,X,X)->F {
        const Site x{X(0),c}, y{X(0),d};
        return oneWeight(c,y)*oneB(c,y)*(v(D,x,A,y)+v(A,x,A,y));
    });
    integral("T1_una_directa",2,[](X c,X d,X,X)->F {
        if (!pos(c-d)) return F(0);
        const Site x{X(0),c}, y{X(1)+d-c,d};
        return oneWeight(c,y)*oneGL(x,y);
    });
    integral("T1_una_A",2,[](X c,X d,X,X)->F {
        if (!pos(c-d)) return F(0);
        const Site x{X(0),c}, y{c-d,d};
        return oneWeight(c,y)*oneB(c,y)*oneL(A,x,y);
    });
    integral("T1_una_igual",1,[](X c,X,X,X)->F {
        const Site y{X(0),c};
        return -oneWeight(c,y)*oneB(c,y);
    });
    integral("T1_una_doble",1,[](X c,X,X,X)->F {
        if (!pos(c-X(0.5))) return F(0);
        const Site x{X(0),c}, y{X(0.5),c-X(0.5)};
        return F(-0.5)*oneWeight(c,y)*oneL(A,x,y);
    });

    // (10). La segunda continuación siempre llega a la pared 1.
    integral("T1_dist_vol",3,[](X r,X c,X d,X)->F {
        const Site x{r,c}, y{r,d};
        return F(0.5)*distWeight(r,c,d)*continuation(y,0,c)*continuation(x,1,d);
    });
    integral("T1_dist_simple",2,[](X c,X d,X,X)->F {
        const X q=abs(c-d), t=X(1)-q;
        return F(-0.5)*(distWeight(q,c,d)*continuation(Site{q,c},1,d)
                      + distWeight(t,c,d)*continuation(Site{t,d},0,c));
    });
    integral("T1_dist_doble",1,[](X c,X,X,X)->F {
        if (!pos(X(0.5)-c)) return F(0);
        return F(0.5)*distWeight(X(0.5),c,c+X(0.5));
    });

    // (11). Las tres parejas de identidades cuentan con medida entera.
    integral("T1_centro_O_vol",3,[](X r,X c,X d,X)->F {
        const Site x{r,c}, y{r,d};
        return F(0.5)*distWeight(r,c,d)*oblique(Site{X(0),c},Site{X(1),d})*oblique(x,y);
    });
    integral("T1_centro_O_igual",2,[](X r,X c,X,X)->F {
        return F(-1.5)*square(p(r,c))*square(w(c))*oblique(Site{X(0),c},Site{X(1),c});
    });

    // (14), parte S_j. La identidad oblicua A sólo cabe con j = D.
    integral("T1_centro_C_vol_D",4,[](X a,X b,X c,X d)->F {
        return mean4(D,a,b,c,d);
    });
    integral("T1_centro_C_vol_A",4,[](X a,X b,X c,X d)->F {
        return mean4(A,a,b,c,d);
    });
    integral("T1_centro_C_R",3,[](X r,X c,X d,X)->F {
        const Site x{r,c}, y{r,d};
        return -weight(x)*weight(y)*regularBoth(x,y);
    });
    integral("T1_centro_C_C",3,[](X r,X c,X s,X)->F {
        const Site x{r,c}, y{s,c};
        return -weight(x)*weight(y)*regularBoth(x,y);
    });
    integral("T1_centro_C_A",3,[](X r,X c,X s,X)->F {
        const X d=r+c-s;
        if (!pos(d)) return F(0);
        if (!pos(X(1)-d)) return F(0);
        const Site x{r,c}, y{s,d};
        return -weight(x)*weight(y)*regular(D,x,y)*axial(x,y);
    });
    integral("T1_centro_C_igual",2,[](X r,X c,X,X)->F {
        const Site x{r,c};
        return square(weight(x))*(F(3)*regular(D,x,x)+regular(A,x,x));
    });

    // (14), doble delta. D,D exige y = 1+x. D,A exige y = -x.
    integral("T1_centro_C_doble_D",3,[](X r,X c,X s,X)->F {
        return doubleFree(D,r,c,s);
    });
    integral("T1_centro_C_doble_A",3,[](X r,X c,X s,X)->F {
        return doubleFree(A,r,c,s);
    });
    integral("T1_centro_C_doble_D_A",2,[](X r,X c,X,X)->F {
        if (!pos(X(0.5)-r)) return F(0);
        if (!pos(c-X(0.5))) return F(0);
        const Site x{r,c}, y{r+X(0.5),c-X(0.5)};
        return F(-0.5)*doubleWeight(x,y)*axial(x,y);
    });
    integral("T1_centro_C_doble_A_R",2,[](X r,X c,X,X)->F {
        if (!pos(c-r)) return F(0);
        if (!pos(r*2.0-c)) return F(0);
        const Site x{r,c}, y{r,X(1)+c-r*2.0};
        return -doubleWeight(x,y)*remaining(A,x,y);
    });
    integral("T1_centro_C_doble_A_C",2,[](X r,X c,X,X)->F {
        if (!pos(c-r)) return F(0);
        const Site x{r,c}, y{X(1)-r,c};
        return -doubleWeight(x,y)*remaining(A,x,y);
    });
    integral("T1_centro_C_doble_A_igual",1,[](X c,X,X,X)->F {
        if (!pos(c-X(0.5))) return F(0);
        const Site x{X(0.5),c};
        return F(0.5)*doubleWeight(x,x);
    });
}

} // namespace t1
