import AdS5CFT4.SUSY.ColliderShockHessian
/-! # Local WFF photon quadrupole from the actual Coulomb Hessian
For the Ricci-flat transverse shock away from its source, the relevant
Weyl component is proportional to the Hessian of 1/r. The projected
complex polarization tensor is the sum of its real and imaginary
directional second derivatives. This verifies the actual transverse
quadrupole, not the existence of a nonzero WFF coefficient for N=4.
The latter would require the separate string EFT matching. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.SUSY.ColliderWFF
abbrev V:=Fin 3→ℝ
def dot(a b:V):ℝ:=∑i,a i*b i
def size(a:V):ℝ:=dot a a
def quad(n v w:V):ℝ:=3*((dot n v)^2+(dot n w)^2)-size v-size w
def realShock(r:ℝ)(n v:V):ℝ→ℝ:=ShockHessian.flat (size v) (r*dot n v) (r^2)
theorem vertex {r:ℝ}(hr:0<r)(n v w:V):
    HasDerivAt (fun t↦deriv (realShock r n v) t+deriv (realShock r n w) t) (quad n v w/r^3) 0:=by
  have A:=ShockHessian.flatSecond (size v) (r*dot n v) r hr
  have B:=ShockHessian.flatSecond (size w) (r*dot n w) r hr
  convert A.add B using 1
  · rfl
  · unfold quad;field_simp [hr.ne'];ring
def axis(i:Fin 3):V:=fun j↦if i=j then 1 else 0
theorem trace_free(n:V)(N:size n=1):∑i:Fin 3,quad n (axis i) (fun _↦0)=0:=by
  simp [quad,axis,dot,size,Fin.sum_univ_three] at *
  nlinarith [N]
theorem angular_mean(n0 n1 n2:ℝ)(h:n0^2+n1^2+n2^2=1):3*(n0^2+n1^2+n2^2)-3=0:=by linarith
#print axioms vertex
#print axioms trace_free
end AdS5CFT4.SUSY.ColliderWFF
