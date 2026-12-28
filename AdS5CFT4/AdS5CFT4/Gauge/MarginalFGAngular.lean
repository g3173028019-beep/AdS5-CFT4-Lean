import AdS5CFT4.Gauge.MarginalFGRadial
import AdS5CFT4.Protected.PBHMetric
/-! Literal spatial derivative of the massless scalar density
current in arbitrary boundary coordinates. The two independent
density coefficients are C0=√g gⁱʲ and C2=√g(Pⁱʲ−Jgⁱʲ/2);
their actual metric jets are checked separately at a normal
orthonormal point. A regular scalar specifies actual first and
second directional derivatives, not abstract independent numbers. -/
noncomputable section
namespace AdS5CFT4.Gauge.MarginalFG
open Real Matrix Finset
open AdS5CFT4.Protected.PBH (B X M shift Dx)
open scoped BigOperators
theorem shift0(x:X)(i:B):shift x i 0=x:=by ext j;simp [shift]
structure ScalarJet where
  f:X→ℝ
  grad:X→B→ℝ
  hess:X→B→B→ℝ
  first:∀x i,HasDerivAt (fun t=>f (shift x i t)) (grad x i) 0
  second:∀x i j,HasDerivAt (fun t=>grad (shift x i t) j) (hess x i j) 0
structure DensityJet where
  C:X→M
  dC:X→B→B→B→ℝ
  first:∀x k i j,HasDerivAt (fun t=>C (shift x k t) i j) (dC x k i j) 0
def scalarFlux(C:DensityJet)(u:ScalarJet)(x:X)(i:B):ℝ:=
    ∑j:B,C.C x i j*Dx u.f x j
def scalarDiv(C:DensityJet)(u:ScalarJet)(x:X):ℝ:=
    ∑i:B,Dx (fun y=>scalarFlux C u y i) x i
def localReadout(C:DensityJet)(u:ScalarJet)(x:X):ℝ:=
    ∑i:B,∑j:B,(C.dC x i i j*u.grad x j+C.C x i j*u.hess x i j)
theorem actual_grad_slot(u:ScalarJet)(x:X)(i:B):Dx u.f x i=u.grad x i:=(u.first x i).deriv
theorem actual_scalar_div(C:DensityJet)(u:ScalarJet)(x:X):
    scalarDiv C u x=localReadout C u x:=by
  unfold scalarDiv localReadout
  apply sum_congr rfl
  intro i _
  unfold Dx scalarFlux
  simp_rw [actual_grad_slot]
  have J:=HasDerivAt.fun_sum (u:=univ) (fun (j:B) _=> (C.first x i i j).mul (u.second x i j))
  simpa only [shift0,Pi.mul_apply] using J.deriv
def profileJet(s a b ell:ScalarJet)(z:ℝ):ScalarJet where
  f:=fun x=>profile (s.f x) (a.f x) (b.f x) (ell.f x) z
  grad:=fun x i=>s.grad x i+a.grad x i*z^2+z^4*(b.grad x i+ell.grad x i*log z)
  hess:=fun x i j=>s.hess x i j+a.hess x i j*z^2+z^4*(b.hess x i j+ell.hess x i j*log z)
  first:=fun x i=>by
    unfold profile
    exact ((s.first x i).add ((a.first x i).mul_const (z^2))).add
      (((b.first x i).add ((ell.first x i).mul_const (log z))).const_mul (z^4))
  second:=fun x i j=>by
    exact ((s.second x i j).add ((a.second x i j).mul_const (z^2))).add
      (((b.second x i j).add ((ell.second x i j).mul_const (log z))).const_mul (z^4))
def densityProfile(C0 C2:DensityJet)(z:ℝ):DensityJet where
  C:=fun x i j=>C0.C x i j+z^2*C2.C x i j
  dC:=fun x k i j=>C0.dC x k i j+z^2*C2.dC x k i j
  first:=fun x k i j=>(C0.first x k i j).add ((C2.first x k i j).const_mul (z^2))
def angularRemainder(C0 C2:DensityJet)(a b ell:ScalarJet)(x:X)(z:ℝ):ℝ:=
    z^4*(scalarDiv C0 b x+log z*scalarDiv C0 ell x+scalarDiv C2 a x)+
    z^6*(scalarDiv C2 b x+log z*scalarDiv C2 ell x)
theorem actual_angular_profile(C0 C2:DensityJet)(s a b ell:ScalarJet)(x:X)(z:ℝ):
    scalarDiv (densityProfile C0 C2 z) (profileJet s a b ell z) x=
      scalarDiv C0 s x+z^2*(scalarDiv C0 a x+scalarDiv C2 s x)+
      angularRemainder C0 C2 a b ell x z:=by
  unfold angularRemainder
  simp_rw [actual_scalar_div,localReadout]
  simp only [densityProfile,profileJet,Fin.sum_univ_four]
  ring
theorem actual_normal_laplace(C0:DensityJet)(u:ScalarJet)(x:X)
    (N:C0.C x=1)(D:∀i j,C0.dC x i i j=0):
    scalarDiv C0 u x=∑i:B,u.hess x i i:=by
  rw [actual_scalar_div]
  simp [localReadout,N,D,Matrix.one_apply]
/-- P₄ in invariant divergence form, with the trace conventions
set by the independently measured g₂. The two density currents
are actual spatial derivatives; equality a=(□s)/4 is the
forced leading KG condition, not an arbitrary gauge choice. -/
def Paneitz(C0 C2:DensityJet)(s lap:ScalarJet)(x:X):ℝ:=
    scalarDiv C0 lap x+4*scalarDiv C2 s x
theorem actual_Paneitz_coeff(C0 C2:DensityJet)(s a lap:ScalarJet)(x:X)
    (A:∀y i,a.grad y i=lap.grad y i/4)
    (D:∀y i j,a.hess y i j=lap.hess y i j/4):
    scalarDiv C0 a x+scalarDiv C2 s x=Paneitz C0 C2 s lap x/4:=by
  unfold Paneitz
  simp_rw [actual_scalar_div,localReadout,A,D]
  simp only [Fin.sum_univ_four]
  ring
#print axioms actual_scalar_div
#print axioms actual_angular_profile
#print axioms actual_Paneitz_coeff
end AdS5CFT4.Gauge.MarginalFG
