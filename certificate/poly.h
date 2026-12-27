#pragma once

#include <bitset>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <numeric>
#include <vector>

// Polítopo de dimensión plena en [-1,1]^dim. Cada cara se describe por
// los vértices que saturan las restricciones originales. Las decisiones
// combinatorias y los determinantes son enteros, también en caras no simples.
//
// Contrato numérico bajo binary64 al más próximo, sin reasociar las sumas
// (/fp:precise). La justificación de las cotas está al final de la clase.
struct Poly {
    static constexpr double vertex_abs_error = 0x1p-53;
    static constexpr double vol_rel_error = 1.e-14;
    static constexpr double cent_abs_error = 1.e-13;
    static constexpr double cov_abs_error = 1.e-13;

    int dim=0, n=0;
    double vertex[256][4]{};
    double cent[4]{}, vol=0;
    double cov[4][4]{};

    Poly() = default;
    explicit Poly(int d) : dim(d) {
        require(1<=d && d<=4);
        np=2*d;
        for (int j=0; j<d; ++j) {
            plane[2*j].a[j]=1;
            plane[2*j+1].a[j]=-1;
            plane[2*j].c=plane[2*j+1].c=1;
            cov[j][j]=1.0/3.0;
        }
        points.reserve(1<<d);
        for (int i=0; i<(1<<d); ++i) {
            Point v;
            for (int j=0; j<d; ++j) {
                const int bit=(i>>j)&1;
                v.x[j]=2*bit-1;
                v.on.set(2*j+bit);
            }
            append(v);
        }
        vol=1;
    }

    // Signo exacto de a.x+c en el vértice i.
    int sign(int i, const int a[4], int c) const {
        require(i>=0 && i<n);
        const int v=value(makePlane(a,c),points[i]);
        return (v>0)-(v<0);
    }

    // Precondición: hay vértices estrictamente a cada lado del plano.
    // plus conserva a.x+c >= 0, minus conserva a.x+c <= 0.
    void split(const int a[4], int c, Poly& plus, Poly& minus) const {
        require(&plus!=this && &minus!=this && &plus!=&minus);
        require(1<=dim && dim<=4 && n>=dim+1 && n<=256);
        require(np>=2*dim && np<2*dim+64 && np<capacity);
        const Plane h=makePlane(a,c);
        int side[256], positive[256], negative[256];
        int npos=0, nneg=0;
        for (int i=0; i<n; ++i) {
            side[i]=value(h,points[i]);
            if (side[i]>0) positive[npos++]=i;
            if (side[i]<0) negative[nneg++]=i;
        }
        require(npos>0 && nneg>0);
        Plane rev=h;
        rev.c=-rev.c;
        for (int j=0; j<dim; ++j) rev.a[j]=-rev.a[j];
        startChild(plus,h);
        startChild(minus,rev);
        for (int i=0; i<n; ++i) {
            Point v=points[i];
            if (!side[i]) v.on.set(np);
            if (side[i]>=0) plus.append(v);
            if (side[i]<=0) minus.append(v);
        }

        // Los otros vértices son intersecciones con interiores de aristas.
        // La cara mínima que contiene i,j satura sus restricciones comunes.
        // Es una arista exactamente cuando no contiene un tercer vértice.
        int crossings=0;
        for (int ip=0; ip<npos; ++ip) {
            const int i=positive[ip];
            for (int im=0; im<nneg; ++im) {
                const int j=negative[im];
                const Mask common=points[i].on & points[j].on;
                if (common.count()<static_cast<unsigned>(dim-1)) continue;
                bool edge=true;
                for (int k=0; k<n; ++k) {
                    if (k!=i && k!=j && (points[k].on & common)==common) {
                        edge=false;
                        break;
                    }
                }
                if (!edge) continue;
                Point v=intersection(points[i],points[j],side[i],side[j]);
                v.on=common;
                v.on.set(np);
                require(value(h,v)==0);
                plus.append(v);
                minus.append(v);
                ++crossings;
            }
        }
        // Si el plano pasa por vértices puede no cortar aristas abiertas.
        require(crossings+n-npos-nneg>=dim);
        plus.measure();
        minus.measure();
        require(std::abs((plus.vol+minus.vol)-vol)<=4.e-14*vol);
    }

private:
    static_assert(std::numeric_limits<double>::is_iec559 &&
                  std::numeric_limits<double>::digits==53, "binary64");
    static_assert(std::numeric_limits<int>::digits>=31, "int de 32 bits");
    static constexpr int capacity=72; // 8 planos de cubo y 64 cortes
    static constexpr int maxden=1<<20;
    using Mask=std::bitset<capacity>;
    using Wide=std::int64_t;

    static void require(bool ok) {
        assert(ok);
        if (!ok) std::abort();
    }

    struct Plane {
        signed char a[4]{};
        signed char c=0;
    };
    struct Point {
        int x[4]{}, q=1; // coordenadas homogéneas primitivas (x,q), q>0
        Mask on;
    };
    Plane plane[capacity]{};
    int np=0;
    std::vector<Point> points;

    Plane makePlane(const int a[4], int c) const {
        require(-16<=c && c<=16);
        Plane h;
        h.c=static_cast<signed char>(c);
        for (int j=0; j<dim; ++j) {
            require(-16<=a[j] && a[j]<=16);
            h.a[j]=static_cast<signed char>(a[j]);
        }
        return h;
    }

    // Por Cramer, q divide un determinante de d normales independientes.
    // Hadamard da |det| <= (16 sqrt(d))^d <= 2^20. En el cubo |x_j|<=q.
    // Por tanto |value|<=80*2^20 y basta int, incluso en sumas parciales.
    static int value(const Plane& h, const Point& v) {
        return h.c*v.q + h.a[0]*v.x[0] + h.a[1]*v.x[1]
                       + h.a[2]*v.x[2] + h.a[3]*v.x[3];
    }

    void startChild(Poly& child, const Plane& h) const {
        child.dim=dim;
        child.n=0;
        child.np=np+1;
        for (int i=0; i<np; ++i) child.plane[i]=plane[i];
        child.plane[np]=h;
        child.points.clear();
        child.points.reserve(n+dim);
    }

    void append(const Point& v) {
        require(n<256 && v.q>=1 && v.q<=maxden);
        for (int j=0; j<4; ++j) {
            require(-v.q<=v.x[j] && v.x[j]<=v.q);
            vertex[n][j]=static_cast<double>(v.x[j])/v.q;
        }
        points.push_back(v);
        ++n;
    }

    // Los dos coeficientes son positivos. Antes de reducir por el mcd,
    // cada componente está acotada por 160*2^40 < 2^48.
    Point intersection(const Point& u, const Point& v, int su, int sv) const {
        const Wide a=-Wide(sv), b=Wide(su);
        const Wide den=a*u.q+b*v.q;
        Wide num[4]{}, g=den;
        for (int j=0; j<dim; ++j) {
            num[j]=a*u.x[j]+b*v.x[j];
            g=std::gcd(g,num[j]);
        }
        require(g>=1 && den/g<=maxden);
        Point t;
        t.q=static_cast<int>(den/g);
        for (int j=0; j<dim; ++j) {
            require(-den<=num[j] && num[j]<=den);
            t.x[j]=static_cast<int>(num[j]/g);
        }
        return t;
    }

    // La expansión por menores no supera d! * 16^d en módulo.
    static int det3(const Plane& a, const Plane& b, const Plane& c,
                    int i, int j, int k) {
        return a.a[i]*(b.a[j]*c.a[k]-b.a[k]*c.a[j])
              -a.a[j]*(b.a[i]*c.a[k]-b.a[k]*c.a[i])
              +a.a[k]*(b.a[i]*c.a[j]-b.a[j]*c.a[i]);
    }
    int determinant(const int row[4]) const {
        const Plane& a=plane[row[0]];
        if (dim==1) return a.a[0];
        const Plane& b=plane[row[1]];
        if (dim==2) return a.a[0]*b.a[1]-a.a[1]*b.a[0];
        const Plane& c=plane[row[2]];
        if (dim==3) return det3(a,b,c,0,1,2);
        const Plane& d=plane[row[3]];
        return a.a[0]*det3(b,c,d,1,2,3)-a.a[1]*det3(b,c,d,0,2,3)
              +a.a[2]*det3(b,c,d,0,1,3)-a.a[3]*det3(b,c,d,0,1,2);
    }

    // m[0] es la masa. Siguen cuatro momentos de orden 1 y diez de orden 2.
    static constexpr int index2(int i, int j) { return 5+i*(i+1)/2+j; }
    struct Part {
        double m[15];
        void add(const Part& b) {
            for (int i=0; i<15; ++i) m[i]+=b.m[i];
        }
    };

    // Suma binaria. Como hay a lo sumo 72^4 < 2^25 cadenas, el camino
    // más largo hasta el total tiene a lo sumo 25 sumas. Sólo se leen
    // posiciones ocupadas, indicadas por los bits del contador.
    struct Sum {
        int count=0;
        Part bin[25];
        void push(Part part) {
            require(count+1<(1<<25));
            int i=0;
            while (count & (1<<i)) {
                part.add(bin[i]);
                ++i;
            }
            bin[i]=part;
            ++count;
        }
        Part finish() const {
            require(count>0);
            Part result{};
            for (int i=0; (count>>i)>0; ++i)
                if (count & (1<<i)) result.add(bin[i]);
            return result;
        }
    };

    // Para un símplex v_0,...,v_d las restricciones de soporte h_i de
    // la cadena anidada satisfacen h_i(v_j)=0 si j>i y h_i(v_i)>0.
    // La matriz de las diferencias v_j-v_d en estas coordenadas es
    // triangular. Su determinante es el producto de las d alturas.
    void simplex(const int ids[5], const int row[4], Sum& total) const {
        const int det=std::abs(determinant(row));
        require(1<=det && det<=maxden);
        double mass=1;
        for (int i=0; i<dim; ++i) {
            const Point& v=points[ids[i]];
            const int height=value(plane[row[i]],v);
            require(height>0);
            mass*=static_cast<double>(height)/v.q;
        }
        constexpr int divisor[5]={1,2,8,48,384}; // d! * 2^d
        mass/=det*divisor[dim];

        // E(lambda_i)=1/m y E(lambda_i lambda_j)=(1+delta_ij)/(m(m+1))
        // para las coordenadas baricéntricas, con m=d+1.
        Part z{};
        z.m[0]=mass;
        const int m=dim+1;
        double sum[4]{};
        for (int k=0; k<m; ++k) {
            const double* v=vertex[ids[k]];
            for (int i=0; i<dim; ++i) {
                sum[i]+=v[i];
                for (int j=0; j<=i; ++j)
                    z.m[index2(i,j)]+=v[i]*v[j];
            }
        }
        for (int i=0; i<dim; ++i) {
            z.m[1+i]=mass*(sum[i]/m);
            for (int j=0; j<=i; ++j) {
                double& t=z.m[index2(i,j)];
                t=mass*((t+sum[i]*sum[j])/(m*(m+1)));
            }
        }
        total.push(z);
    }

    // Triangulación por conos. El vértice list[0] se une a las facetas
    // que no lo contienen. En una cara de dimensión k las intersecciones
    // propias máximas con restricciones disponibles son sus facetas.
    // Este criterio elimina también las restricciones redundantes que
    // exponen una cara de dimensión inferior y las facetas repetidas.
    void triangulate(int k, const unsigned char* list, int size,
                     int ids[5], int row[4], Sum& total) const {
        require(k>=1 && size>=k+1);
        const int level=dim-k;
        const int apex=list[0];
        ids[level]=apex;
        const Mask& pivot=points[apex].on;
        if (k==1) {
            require(size==2);
            ids[dim]=list[1];
            const Mask end=points[list[1]].on & ~pivot;
            int t=0;
            while (t<np && !end[t]) ++t;
            require(t<np);
            row[level]=t;
            simplex(ids,row,total);
            return;
        }

        int hits[capacity]{};
        for (int i=1; i<size; ++i) {
            const Mask& active=points[list[i]].on;
            for (int t=0; t<np; ++t) hits[t]+=active[t] ? 1 : 0;
        }
        const int before=total.count;
        unsigned char subset[256];
        for (int t=0; t<np; ++t) {
            if (pivot[t] || hits[t]<k) continue;
            Mask shared;
            shared.set();
            int used=0;
            for (int i=1; i<size; ++i) {
                const Mask& active=points[list[i]].on;
                if (active[t]) {
                    shared &= active;
                    subset[used++]=list[i];
                }
            }
            require(used==hits[t]);
            shared &= ~pivot;
            bool maximal=true;
            // Si todas las incidencias de t satisfacen también s, se
            // retiene la cara mayor o, en empate, el primer representante.
            for (int s=0; s<np; ++s)
                if (shared[s] && (hits[s]>used || (hits[s]==used && s<t))) {
                    maximal=false;
                    break;
                }
            if (!maximal) continue;
            row[level]=t;
            triangulate(k-1,subset,used,ids,row,total);
        }
        require(total.count>before);
    }

    void measure() {
        require(n>=dim+1 && n<=256 && static_cast<int>(points.size())==n);
        int ids[5], row[4];
        unsigned char list[256];
        for (int i=0; i<n; ++i) list[i]=static_cast<unsigned char>(i);
        Sum total;
        triangulate(dim,list,n,ids,row,total);
        const Part z=total.finish();
        vol=z.m[0];
        require(vol>0 && vol<=1+vol_rel_error);
        for (int i=0; i<4; ++i) {
            cent[i]=z.m[1+i]/vol;
            require(std::abs(cent[i])<=1+cent_abs_error);
            for (int j=0; j<=i; ++j) {
                const double q=z.m[index2(i,j)]/vol-cent[i]*cent[j];
                require(std::abs(q)<=1+cov_abs_error);
                if (i==j) require(q>=-cov_abs_error);
                cov[i][j]=cov[j][i]=q;
            }
        }
    }

    // Redondeo. No se heredan errores del padre. Cada hijo usa directamente
    // sus coordenadas racionales y restricciones enteras. Sea u=2^-53,
    // gamma(k)=ku/(1-ku). Cada altura es >= 2^-20 y el divisor entero
    // total es < 2^29; toda masa no nula supera 2^-109. Hasta 4 divisiones
    // de alturas, 4 productos, una división y 25 sumas positivas dan error
    // relativo <= gamma(34) < vol_rel_error.
    //
    // Al desarrollar cada momento en monomios de las coordenadas, la suma
    // de módulos para un símplex está acotada por su masa, pues |x_i|<=1 y
    // los pesos baricéntricos son positivos y de suma uno. Al camino de
    // la masa se añaden a lo sumo 2 conversiones racionales, dos sumas de
    // hasta 5 vértices, un producto, una adición, una división y un producto
    // por la masa. El error absoluto de cada integral de momento queda
    // por debajo de gamma(52) por el volumen exacto. Al dividir por vol el
    // error absoluto es < 90u. Restar el producto de dos centros, todos
    // de módulo <=1+90u, deja < 280u de error absoluto por covarianza.
    // No se exige precisión relativa en una covarianza que pueda anularse.
    // No hay subdesbordamiento. Cada coordenada redondeada es múltiplo
    // de 2^-72, los productos de coordenadas son múltiplos de 2^-144 y
    // la mínima masa y los divisores anteriores dejan más de 600 bits de
    // margen para las sumas de momentos antes del centrado.
};
