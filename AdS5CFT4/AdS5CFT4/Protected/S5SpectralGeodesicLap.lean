import AdS5CFT4.Protected.S5SpectralCurveDeriv
/-! Exact local Laplace–Beltrami eigenvalue of the full measured
homogeneous harmonic layer from genuine real geodesic Hessians.
Trace over an arbitrary actual real tangent orthonormal frame
of the round metric, not just one convenient coordinate curve.
Independent Euler identities supply both the radial derivative
and second radial Hessian terms; no spherical eigenvalue is
inserted as an axiom. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Spectral
open KK.Polarization MixedExchange RoundFive ShapeTensor MvPolynomial Finset
open scoped BigOperators
def eulerAt(p:P)(x:V):ℂ:=∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ)
def radialHessAt(p:P)(x:V):ℂ:=∑i:Axis,∑j:Axis,
 evalReal (pderiv j (pderiv i p)) x*(x j:ℂ)*(x i:ℂ)
def sphereRough(p:P)(x:V)(F:Frame x):ℂ:=∑i:ShapeTensor.T,deriv (deriv (curveEval p x (F.E i))) 0
lemma actual_euler(p:P)(x:V)(k:ℕ)(H:p.IsHomogeneous k):eulerAt p x=(k:ℂ)*evalReal p x:=by
 have E:=congrArg (eval (castV x)) H.sum_X_mul_pderiv
 unfold eulerAt evalReal
 simp only [map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,map_natCast] at E
 simpa [castV,mul_comm] using E
lemma actual_radial_hess(p:P)(x:V)(k:ℕ)(H:p.IsHomogeneous (k+2)):
 radialHessAt p x=((k:ℂ)+1)*((k:ℂ)+2)*evalReal p x:=by
 unfold radialHessAt
 have E(i:Axis):(∑j:Axis,evalReal (pderiv j (pderiv i p)) x*(x j:ℂ)*(x i:ℂ))=
   ((k:ℂ)+1)*evalReal (pderiv i p) x*(x i:ℂ):=by
   rw [←sum_mul]
   have H':(pderiv i p).IsHomogeneous (k+1):=by simpa using H.pderiv (i:=i)
   have A:=actual_euler (pderiv i p) x (k+1) H'
   unfold eulerAt at A
   rw [A];push_cast;rfl
 simp_rw [E,mul_assoc,←mul_sum]
 rw [show (∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ))=eulerAt p x from rfl,actual_euler p x (k+2) H]
 push_cast;ring
lemma actual_tangent_Hess(p:P)(x:V)(F:Frame x):
 (∑e:ShapeTensor.T,∑i:Axis,∑j:Axis,evalReal (pderiv j (pderiv i p)) x*(F.E e j:ℂ)*(F.E e i:ℂ))=
 evalReal (lap p) x-radialHessAt p x:=by
 have E(i j:Axis):(∑e:ShapeTensor.T,evalReal (pderiv j (pderiv i p)) x*(F.E e j:ℂ)*(F.E e i:ℂ))=
  evalReal (pderiv j (pderiv i p)) x*((if j=i then 1 else 0)-(x j:ℂ)*(x i:ℂ)):=by
   simp_rw [mul_assoc,←mul_sum,cast_complete]
 have S:(∑e:ShapeTensor.T,∑i:Axis,∑j:Axis,evalReal (pderiv j (pderiv i p)) x*(F.E e j:ℂ)*(F.E e i:ℂ))=
   ∑i:Axis,∑j:Axis,∑e:ShapeTensor.T,evalReal (pderiv j (pderiv i p)) x*(F.E e j:ℂ)*(F.E e i:ℂ):=by
   rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm]
 rw [S];simp_rw [E,mul_sub,sum_sub_distrib]
 have J(i:Axis):(∑j:Axis,evalReal (pderiv j (pderiv i p)) x*(if j=i then 1 else 0))=evalReal (pderiv i (pderiv i p)) x:=by
   simp [mul_ite]
 simp_rw [J]
 unfold radialHessAt evalReal
 rw [dlap,map_sum]
 simp_rw [mul_assoc]
theorem actual_geometric_Lap(p:P)(x:V)(F:Frame x)(k:ℕ)(H:p.IsHomogeneous (k+2)):
 sphereRough p x F=evalReal (lap p) x-((k:ℂ)+2)*((k:ℂ)+6)*evalReal p x:=by
 unfold sphereRough
 simp_rw [actual_geodesic_Hess,sum_sub_distrib,actual_tangent_Hess,actual_radial_hess p x k H]
 have A:(∑_:ShapeTensor.T,∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ))=5*((k:ℂ)+2)*evalReal p x:=by
   rw [show (∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ))=eulerAt p x from rfl,actual_euler p x (k+2) H]
   norm_num [Finset.sum_const];push_cast;ring
 rw [A];ring
theorem physical_full_harmonic_layer(k:ℕ)(p:Harmonic k)(x:V)(F:Frame x):
 sphereRough p.val.val x F= -((k:ℂ)+2)*((k:ℂ)+6)*evalReal p.val.val x:=by
 rw [actual_geometric_Lap _ _ _ k p.val.property,harmonic_jet k p]
 unfold evalReal;simp
 ring
end AdS5CFT4.Protected.S5Spectral
#print axioms AdS5CFT4.Protected.S5Spectral.actual_euler
#print axioms AdS5CFT4.Protected.S5Spectral.actual_geometric_Lap
#print axioms AdS5CFT4.Protected.S5Spectral.physical_full_harmonic_layer
