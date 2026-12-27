"""Prepares an instrumented copy of cub.h and poly.h for the check of the domains.

Usage: python3 instrument.py <copy of the certificate directory>

The numerical part of the program is not changed.  The copy also writes the file tree.txt with, for each row, the tree
of divisions: the integer plane of every division, the computed volume, centroid and covariance of every polytope, and
the number of base boxes that reach each leaf, with the integer sums of their indices up to degree two.  A leaf is
counted separately when the integrand is zero because the point is outside the domain.  The sign of every comparison is
also evaluated with integers and compared with the sign that the program uses."""
import sys
d = sys.argv[1]
s = open(d + '/poly.h').read()
assert s.count('private:') == 1
open(d + '/poly.h', 'w').write(s.replace('private:', 'public:'))
s = open(d + '/cub.h').read()


def change(a, b):
    global s
    assert s.count(a) == 1, (a, s.count(a))
    s = s.replace(a, b)


change(''' explicit Sect(int d):p(d){}
 Sect() {}''', ''' int num=-1,parent=-1,side=0; array<int,5> cut{}; long long n[2]={0,0},s1[2][4]={},s2[2][10]={};
 explicit Sect(int d):p(d){}
 Sect() {}''')
change('Sect* here;', '''Sect* here;
long long tests=0,wrong=0;double least=1e9,zero=0;int idx[4];vector<Sect*> nodes;FILE*rec=nullptr;''')
change('''   double y=a.x+dot4(p.vertex[i],a.l);
''', '''   double y=a.x+dot4(p.vertex[i],a.l);
   {long long e=(long long)(16384*a.x)*p.points[i].q;
    for(int j=0;j<p.dim;j++)e+=(long long)(16384*a.l[j])*p.points[i].x[j];
    int se=(e>0)-(e<0),sf=(y>1e-11)-(y<-1e-11);tests++;if(se!=sf)wrong++;
    if(e!=0)least=min(least,(double)llabs(e)/(16384.*p.points[i].q));else zero=max(zero,std::abs(y));}
''')
change('''   ret.add(v,t->p);return;''', '''   ret.add(v,t->p);
   {int f=(v.c==0&&v.l[0]==0&&v.l[1]==0&&v.l[2]==0&&v.l[3]==0&&v.r==0&&v.h==0)?1:0;
    t->n[f]++;int q=0;
    for(int i=0;i<4;i++){t->s1[f][i]+=idx[i];for(int j=0;j<=i;j++)t->s2[f][q++]+=(long long)idx[i]*idx[j];}}
   return;''')
change('''   z={new Sect,new Sect};t->p.split(plane.data(),plane[4],z.first->p,z.second->p);''',
'''   z={new Sect,new Sect};t->p.split(plane.data(),plane[4],z.first->p,z.second->p);
   for(int q:{0,1}){Sect*h=q?z.second:z.first;h->num=nodes.size();h->parent=t->num;h->side=q?-1:1;h->cut=plane;
    nodes.push_back(h);}''')
change(' Sect root(d);Acc ret;', ' Sect root(d);Acc ret;nodes.clear();root.num=0;nodes.push_back(&root);')
change('for(int i=0;i<4;i++){args[i]=X((b%base+.5)/base);b/=base;',
       'for(int i=0;i<4;i++){idx[i]=i<d?int(b%base):0;args[i]=X((b%base+.5)/base);b/=base;')
change(' double v=ret.val/num,err=', ''' if(!rec)rec=fopen("tree.txt","w");
 fprintf(rec,"ROW %s %d %d %zu %lld\\n",name,d,base,nodes.size(),ret.num);
 for(Sect*h:nodes){fprintf(rec,"%d %d %d",h->num,h->parent,h->side);for(int z:h->cut)fprintf(rec," %d",z);
  fprintf(rec," %.17g",h->p.vol);
  for(int i=0;i<d;i++)fprintf(rec," %.17g",h->p.cent[i]);
  for(int i=0;i<d;i++)for(int j=0;j<=i;j++)fprintf(rec," %.17g",h->p.cov[i][j]);
  for(int f:{0,1}){fprintf(rec," %lld",h->n[f]);
   if(h->n[f]){for(int i=0;i<d;i++)fprintf(rec," %lld",h->s1[f][i]);
    int q=0;for(int i=0;i<4;i++)for(int j=0;j<=i;j++,q++)if(i<d)fprintf(rec," %lld",h->s2[f][q]);}}
  fprintf(rec,"\\n");}
 fflush(rec);
 fprintf(stderr,"%s nodes %zu tests %lld wrong %lld least nonzero %.3e largest zero %.3e\\n",name,nodes.size(),
  tests,wrong,least,zero);
 double v=ret.val/num,err=''')
open(d + '/cub.h', 'w').write(s)
