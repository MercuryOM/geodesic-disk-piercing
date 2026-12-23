#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using ll=long long;
using wide=__int128_t;
constexpr ll D=1000000000;
struct I{
 ll l,h;
 I(ll v=0):l(v*D),h(l){}
 I(ll a,ll b):l(a),h(b){assert(l<=h);}
 double mid()const{return (l+h)/(2.*D);}
};
I unit(ll a){return I(a,a);}
I lo(I a){return unit(a.l);}
I hi(I a){return unit(a.h);}
I samp(double x){assert(isfinite(x)&&abs(x)<1000);return unit(llround(x*D));}
I operator+(I a,I b){return I(a.l+b.l,a.h+b.h);}
I operator-(I a,I b){return I(a.l-b.h,a.h-b.l);}
I operator*(I a,I b){
 auto s={wide(a.l)*b.l,wide(a.l)*b.h,wide(a.h)*b.l,wide(a.h)*b.h};
 auto l=*min_element(s.begin(),s.end()),h=*max_element(s.begin(),s.end());
 return I((l-(l<0?D-1:0))/D,(h+(h>0?D-1:0))/D);
}
I operator/(I a,I b){
 assert(b.l>0);
 ll u=a.l<0?b.l:b.h,v=a.h<0?b.h:b.l;
 wide l=(wide(a.l)*D-(a.l<0?u-1:0))/u,h=(wide(a.h)*D+(a.h>0?v-1:0))/v;
 assert(l>-wide(1e18)&&h<wide(1e18));
 return I(l,h);
}
ll rt(ll a){
 wide n=wide(max(a,0LL))*D;
 ll x=sqrt((long double)n);
 while(wide(x)*x>n)--x;
 while(wide(x+1)*(x+1)<=n)++x;
 return x;
}
I root(I a){assert(a.h>=0);return I(rt(a.l),rt(a.h)+1);}
I sq(I a){I b=a*a;return I(max(b.l,0LL),b.h);}
I mn(I a,I b){return I(min(a.l,b.l),min(a.h,b.h));}
I mx(I a,I b){return I(max(a.l,b.l),max(a.h,b.h));}
bool ge(I a,I b){return a.l>=b.h;}
long long nboxes,nangles,miss;
struct Test {
 I R,C,S,H,x,y,s,c,f,P,T,Z,A,B;
 bool divcond(I d){ // sufficient inequality for all t
    I K=2*(d+Z-1),L=2*P-s;
    if(!ge(sq(K),sq(L))||!ge(Z,P))return false;
    return ge(root((sq(K)-sq(L))*(sq(Z)-sq(P)))+L*P,sq(Z)+(Z-1)*(2*d+Z-1));
 }
 I slope,u0,cut,cut0,sl;
 bool angle(I U,I z,int level){
    ++nangles;
    I umax=hi(U),zz=lo(z);
    if(mx(u0+slope*zz,cut0+sl*zz).l>umax.h)return true;
    I zh=hi(z);
    if(slope.l>100)zh=mn(zh,hi((umax-u0)/slope));
    if(sl.l>100)zh=mn(zh,hi((umax-cut0)/sl));
    if(zh.h<zz.l)return true;
    z=I(zz.l,zh.h);
    I v=root(1-sq(U)),X=c*U-f*v,Y=f*U+c*v;
    if(Y.h<0)return true;
    I b=1-mx(H,mx(lo(X),0-hi(X)));
    if(b.h<=0)return true;
    I proj=mn(1,C*X+S*Y);
    if((2*R-1-z).l>0)b=mn(b,2*(R*(1+proj)-1-z)/(2*R-1-z));
    if(b.h<=0||ge(1+zz,(cut+zz)*hi(b)))return true;
    if(ge(lo(Y)*(1+zz),B*hi(b))){
        I den=sq(R)-sq(A-1-z);
        if(den.l>0)b=mn(b,2*(A-1-z+R*proj)*(1+z)/den);
    }
    if(b.h<=0||ge(1+zz,(cut+zz)*hi(b)))return true;
    auto ok=[&](I h){return ge(2*(s*lo(U)-h)*(1+h),(sq(s)-sq(h))*hi(b));};
    if(ok(zz)&&ok(zh))return true;
    if(level>=26)return false;
    if(U.h-U.l> (z.h-z.l)/2){
       ll m=(U.l+U.h)/2;
       return angle(I(U.l,m),z,level+1)&&angle(I(m,U.h),z,level+1);
    }
    ll m=(z.l+z.h)/2;
    return angle(U,I(z.l,m),level+1)&&angle(U,I(m,z.h),level+1);
 }
 bool point(I xx,I yy){
    x=xx;y=yy;s=root(sq(x)+sq(y));
    if(x.l<0||y.l<=0||s.l<=D||s.h>=R.l||!ge(2+x,s)||!ge(y*C,x*S))return false;
    // Right-side sufficient conditions. Only the part R(1-C)<1.8 remains.
    if(x.l<D && !(ge(y,B)&&ge(x+R*(1-C),1)) &&
       !ge(2*lo(R)*(C*x+S*y-1),sq(s)-1))return false;
    // Left-side projection vector (-V,Y) has dot product 1 with p.
    I W=root(sq(s)-1),V=(y*W-x)/sq(s),Y=(x*W+y)/sq(s);
    if(!ge(2,R*(C*(1-V)+S*Y)))return false;
    c=x/s;f=y/s;
    Z=hi(R);P=hi(Z*mn(1,C*c+S*f));
    if(!ge(2,s*(1-H))||!ge(2*lo(R),s))return false;
    I minD=lo(1/(1-H));
    if(divcond(mn(lo(R),minD)))return true;
    slope=lo((1-c)/(s-1));u0=lo(slope-c);
    sl=lo(1/s);cut0=lo((1-s)/s);
    I N=s-1+Z;
    if(ge(N,P)&& (N-P).l>100){
        T=hi((sq(N)-sq(Z))/(2*(N-P)));
        if(T.l>100&&T.h<=s.l){
           sl=lo(1/T);
           if(ge(P,T))cut0=lo(s/T-1);
           else cut0=lo((1+root(sq(Z)-sq(P))-Z)/T);
        }
    }
    if(mx(u0,cut0).l<0)return false;
    if(mx(u0,cut0).l>D)return true;
    if(!divcond(lo(R))&&!((ge(slope*s,1)&&ge(2*lo(R)*u0,s))||(ge(sl*s,1)&&ge(2*lo(R)*cut0,s))))return false;
    // For a real near center, either d<R or divcond(cut) excludes d>=cut+z.
    cut=hi(R);
    if(divcond(cut)){
        ll a=minD.l,b=cut.h;
        for(int i=0;i<11;i++){
            ll m=(a+b)/2;
            if(divcond(unit(m)))b=m;else a=m;
        }
        cut=unit(b);
    }
    return angle(I(mx(u0,cut0).l,D),I(0,D),0);
 }
 bool solve(I r,I q,I h){
    R=r;H=h;C=1-2*sq(q);S=2*q*root(1-sq(q));A=R*C;B=R*S;
    if(ge(4,R*(1+3*C))||ge(R*(1-C),unit(1800000000LL)))return true;
    if(C.l<=0||R.h-R.l>D/6||q.h-q.l>D/20)return false;
    if(R.l>2*D&&point(0,samp(1.999999)))return true;
    if(R.l>3*D&&point(0,samp(2.10)))return true;
    // Floating point only proposes points. point() checks the rounded rational pair.
    double r1=R.h/double(D),jj=2*asin(q.h/double(D));
    double vd=acos(clamp(cos(jj)-2/r1,-1.,1.))-jj;
    if(vd<=0)return false;
    double base=max(0.,1-(R*(1-C)).l/double(D));
    for(double pad:{.00002,.0005,.003,.012,.032,.072,.13}){
      double v=vd-pad;
      if(v<.01)continue;
      double l=min(1.,base+.000001),u=1.;
      auto yof=[&](double x){return max(.1,(1+x*cos(v))/sin(v));};
      auto cond=[&](double x){
        double y=yof(x);
        return y>=B.h/double(D)||2*R.l/double(D)*(C.l/double(D)*x+S.l/double(D)*y-1)>x*x+y*y-1;
      };
      if(!cond(l)){
        for(int i=0;i<25;i++){
            double a=(l+u)*.5;
            if(cond(a))u=a;else l=a;
        }
        l=u;
      }
      if(point(samp(l),samp(yof(l))))return true;
      if(point(1,samp(yof(1))))return true;
    }
    return false;
 }
};
constexpr int cap=18;
ofstream cert("leaves.txt");
void box(I R,I q,I H,int level){
    ++nboxes;Test a;
    if(a.solve(R,q,H)){
        cert<<R.l<<" "<<R.h<<" "<<q.l<<" "<<q.h<<" "<<H.l<<" "<<a.x.l<<" "<<a.y.l<<" "<<a.cut.l<<"\n";
        return;
    }
    if(level==cap){
        if(++miss<=6)cout<<"gap "<<R.mid()<<" "<<q.mid()<<" "<<H.mid()<<"\n";
        return;
    }
    if(R.h-R.l>5*(q.h-q.l)){
        ll m=(R.l+R.h)/2;box(I(R.l,m),q,H,level+1);box(I(m,R.h),q,H,level+1);
    }else{
        ll m=(q.l+q.h)/2;box(R,I(q.l,m),H,level+1);box(R,I(m,q.h),H,level+1);
    }
}
int main(){
 long long gaps=0;
 int tab[][2]={{1400,0},{2150,40},{2280,80},{2450,150},{2650,210},{2850,260},{3000,290},{3100,310},{3200,330},{3300,350},{3400,370},{3500,390},{3600,400},{3700,410},{3800,420},{3900,440},{4000,0}};
 for(int i=0;i<16;i++){

    nboxes=nangles=miss=0;
    box(I(tab[i][0]*1000000LL,tab[i+1][0]*1000000LL),I(0,707106782),unit(tab[i][1]*1000000LL),0);
    gaps+=miss;
    cout<<i<<" boxes "<<nboxes<<" angles "<<nangles<<" gaps "<<miss<<endl;
 }
 return gaps ? 1 : 0;
}

