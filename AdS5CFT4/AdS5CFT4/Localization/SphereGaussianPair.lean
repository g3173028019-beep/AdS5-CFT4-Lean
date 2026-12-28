import AdS5CFT4.Localization.Hermite
/-! # Actual correlated two-source Gaussian colour moments
The two linear forms X=aU, Y=bU+cV are on a genuine independent
standard real Gaussian product. Their second and fourth moments
are derived from the measured tilted-moment recurrence, not a
postulated Wick contraction. In particular Cov(X²,Y²)=2(ab)².
The finite-colour Wilson quadratic trace will use this independent
per-adjoint-coordinate result.
-/
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.SphereGaussianPair
abbrev P:=ℝ×ℝ
abbrev μ:Measure P:=stdGaussian.prod stdGaussian
def x(a:ℝ)(p:P):ℝ:=a*p.1
def y(b c:ℝ)(p:P):ℝ:=b*p.1+c*p.2
theorem moment_i(n:ℕ):Integrable (fun u:ℝ ↦u^n) stdGaussian:=by
  simpa using integrable_tiltedMoment n 0
theorem moment(n:ℕ):(∫u:ℝ,u^n ∂stdGaussian)=tiltedMoment n 0:=by simp [tiltedMoment]
theorem m1:(∫u:ℝ,u^1 ∂stdGaussian)=0:=by rw [moment,tiltedMoment_one];simp
theorem m2:(∫u:ℝ,u^2 ∂stdGaussian)=1:=by
  rw [moment]
  have H:=tiltedMoment_recurrence 0 0
  norm_num [tiltedMoment_zero] at H ⊢;exact H
theorem m3:(∫u:ℝ,u^3 ∂stdGaussian)=0:=by
  rw [moment]
  have H:=tiltedMoment_recurrence 1 0
  have E:tiltedMoment 1 0=0:=by rw [←moment,m1]
  norm_num [E] at H ⊢;exact H
theorem m4:(∫u:ℝ,u^4 ∂stdGaussian)=3:=by
  rw [moment]
  have H:=tiltedMoment_recurrence 2 0
  have E:tiltedMoment 2 0=1:=by rw [←moment,m2]
  norm_num [E] at H ⊢;exact H
def mono(i j:ℕ)(p:P):ℝ:=p.1^i*p.2^j
theorem mono_i(i j:ℕ):Integrable (mono i j) μ:=(moment_i i).mul_prod (moment_i j)
theorem mono_int(i j:ℕ):(∫p,mono i j p ∂μ)=(∫u:ℝ,u^i ∂stdGaussian)*(∫u:ℝ,u^j ∂stdGaussian):=by
  unfold mono;exact integral_prod_mul (μ:=stdGaussian) (ν:=stdGaussian) (fun u:ℝ ↦u^i) (fun u:ℝ ↦u^j)
theorem m0:(∫u:ℝ,u^0 ∂stdGaussian)=1:=by simp
theorem x_sq_eq(a:ℝ)(p:P):(x a p)^2=a^2*mono 2 0 p:=by unfold x mono;ring
theorem y_sq_eq(b c:ℝ)(p:P):(y b c p)^2=b^2*mono 2 0 p+2*b*c*mono 1 1 p+c^2*mono 0 2 p:=by unfold y mono;ring
theorem xy_eq(a b c:ℝ)(p:P):x a p*y b c p=a*b*mono 2 0 p+a*c*mono 1 1 p:=by unfold x y mono;ring
theorem sq_prod_eq(a b c:ℝ)(p:P):(x a p)^2*(y b c p)^2=
    a^2*b^2*mono 4 0 p+2*a^2*b*c*mono 3 1 p+a^2*c^2*mono 2 2 p:=by unfold x y mono;ring
theorem x_sq_i(a:ℝ):Integrable (fun p ↦(x a p)^2) μ:=by simp_rw [x_sq_eq];exact (mono_i 2 0).const_mul _
theorem y_sq_i(b c:ℝ):Integrable (fun p ↦(y b c p)^2) μ:=by
  simp_rw [y_sq_eq]
  exact (((mono_i 2 0).const_mul _).add ((mono_i 1 1).const_mul _)).add ((mono_i 0 2).const_mul _)
theorem sq_prod_i(a b c:ℝ):Integrable (fun p ↦(x a p)^2*(y b c p)^2) μ:=by
  simp_rw [sq_prod_eq]
  exact (((mono_i 4 0).const_mul _).add ((mono_i 3 1).const_mul _)).add ((mono_i 2 2).const_mul _)
theorem x_sq(a:ℝ):(∫p,(x a p)^2 ∂μ)=a^2:=by
  simp_rw [x_sq_eq]
  rw [integral_const_mul,mono_int,m2,m0];ring
theorem y_sq(b c:ℝ):(∫p,(y b c p)^2 ∂μ)=b^2+c^2:=by
  simp_rw [y_sq_eq]
  have A:Integrable (fun p:P ↦b^2*mono 2 0 p) μ:=(mono_i 2 0).const_mul _
  have B:Integrable (fun p:P ↦2*b*c*mono 1 1 p) μ:=(mono_i 1 1).const_mul _
  have C:Integrable (fun p:P ↦c^2*mono 0 2 p) μ:=(mono_i 0 2).const_mul _
  have D:Integrable (fun p:P ↦b^2*mono 2 0 p+2*b*c*mono 1 1 p) μ:=A.add B
  rw [integral_add D C,integral_add A B]
  simp only [integral_const_mul,mono_int,m0,m1,m2];ring
theorem xy(a b c:ℝ):(∫p,x a p*y b c p ∂μ)=a*b:=by
  simp_rw [xy_eq]
  rw [integral_add ((mono_i 2 0).const_mul _) ((mono_i 1 1).const_mul _)]
  simp only [integral_const_mul,mono_int,m0,m1,m2];ring
theorem sq_prod(a b c:ℝ):(∫p,(x a p)^2*(y b c p)^2 ∂μ)=a^2*(3*b^2+c^2):=by
  simp_rw [sq_prod_eq]
  have A:Integrable (fun p:P ↦a^2*b^2*mono 4 0 p) μ:=(mono_i 4 0).const_mul _
  have B:Integrable (fun p:P ↦2*a^2*b*c*mono 3 1 p) μ:=(mono_i 3 1).const_mul _
  have C:Integrable (fun p:P ↦a^2*c^2*mono 2 2 p) μ:=(mono_i 2 2).const_mul _
  have D:Integrable (fun p:P ↦a^2*b^2*mono 4 0 p+2*a^2*b*c*mono 3 1 p) μ:=A.add B
  rw [integral_add D C,integral_add A B]
  simp only [integral_const_mul,mono_int,m0,m1,m2,m3,m4];ring
theorem sq_covariance(a b c:ℝ):
    (∫p,(x a p)^2*(y b c p)^2 ∂μ)-(∫p,(x a p)^2 ∂μ)*(∫p,(y b c p)^2 ∂μ)=
      2*(∫p,x a p*y b c p ∂μ)^2:=by
  rw [sq_prod,x_sq,y_sq,xy];ring
#print axioms sq_prod
#print axioms sq_covariance
end AdS5CFT4.Localization.SphereGaussianPair
