import AdS5CFT4.Gauge.RNSphereJTFrame
/-! Direct signed Koszul connection and ordered curvature planes
for the actual round S³ coframe and two-variable conformal base.
The t and x derivative coefficients are separately retained. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real Finset
open KerrHopf (wedge)
open scoped BigOperators

def comm(C:Coeff)(k i j:Ix):ℝ:=-dFrame C k i j
def conn(C:Coeff)(k i j:Ix):ℝ:=
  (comm C k i j-sign k*sign i*comm C i j k+sign k*sign j*comm C j k i)/2
def dConn(D0 D1:Coeff)(a k i j:Ix):ℝ:=if a=0 then conn D0 k i j else if a=1 then conn D1 k i j else 0
def ordered(C D0 D1:Coeff)(a b:Ix):ℝ:=
  dConn D0 D1 a a b b-dConn D0 D1 b a a b+
    ∑j:Ix,(conn C j b b*conn C a a j-conn C j a b*conn C a b j-comm C j a b*conn C a j b)
def scalar(C D0 D1:Coeff):ℝ:=∑a:Ix,∑b:Ix,sign b*ordered C D0 D1 a b

def baseCurv(C D0 D1:Coeff):ℝ:=2*(D0.a0+C.a0^2-D1.a1-C.a1^2)
def lapU(C D0 D1:Coeff):ℝ:=-D0.u0-C.a0*C.u0+D1.u1+C.a1*C.u1
def gradU(C:Coeff):ℝ:=-C.u0^2+C.u1^2


end AdS5CFT4.Gauge.RNSphereJT
