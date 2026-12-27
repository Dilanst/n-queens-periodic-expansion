#pragma once

// Incluir despues de tri.h y de las declaraciones de tr y flip.
namespace obli {

// l[j==A][x<0][y<0](|x|,|y|) da la parte regular de RESTO.md (7).
// La doble delta se integra por separado en t1.h y resto.h.
inline Mat l[2][2][2];

inline void setup(const Mat &p, const Mat &D, const Mat &O) {
    assert(m>0 && m%2==0 && p.n==m && D.n==m && O.n==m);

    // a=|x|, b=|y|. M(a,t) = G_D^0(x,t) = D(a,t)+O(a,1-t).
    // G_D^1(y,t)=M(b,1-t), G_A^1(y,t)=M(b,t).
    // En la base plegada la reflexion t -> 1-t conserva la coordenada
    // local. La variable t es la segunda coordenada del polinomio.
    const Mat M=D+flip(O);
    Mat MW(m);
    for (int j=0;j<m;++j) {
        const P w=p(0,j,0).eval(0,-1);
        const P wt=(w*w).swapxy();
        for (int i=0;i<m;++i)
            for (int o:{0,1}) MW(i,j,o)=M(i,j,o)*wt;
    }

    for (int ja:{0,1}) {
        // B(a,b)=w(t_y)^2 M(a,t_y), t_y=1-b para DD, b para DA.
        // La simetria w(1-t)=w(t) permite usar B^t para la delta en x
        // y como segundo factor en la integral regular M * B^t.
        const Mat B=ja ? MW : flip(MW);
        const Mat Bt=tr(B);
        const Mat base=mul(M,Bt);
        l[ja][0][1]=base;
        l[ja][1][1]=base+Bt*(-1.);
        l[ja][0][0]=base+B*(-1.);
        l[ja][1][0]=l[ja][1][1]+B*(-1.);
    }
}

// Solo si toda la traza cae sobre el salto del directo de G:
// DD con b=1-a, o DA con b=a. Devuelve un polinomio en la coordenada
// local de a. En DA las dos deltas simples miran a lados opuestos de
// la diagonal. Se toma cada directo desde dentro de su propio soporte.
inline P innerTrace(int ja, int nx, int ny, int i) {
    const int o=sg(i)>0 ? 0 : 1;
    if (!ja) return l[0][nx][ny](i,m-1-i,o).trace();
    if (!nx) return l[1][0][ny](i,i,o).trace();
    const P onlyX=l[1][1][1](i,i,1-o).trace();
    if (ny) return onlyX;
    const P onlyY=l[1][0][0](i,i,o).trace();
    const P base=l[1][0][1](i,i,o).trace();
    return onlyX+onlyY-base;
}

} // namespace obli
