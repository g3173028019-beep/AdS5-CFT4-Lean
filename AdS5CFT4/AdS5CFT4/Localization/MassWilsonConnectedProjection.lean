import AdS5CFT4.Localization.MassWilsonRankTwo
import AdS5CFT4.Localization.JointHermiteProjection
/-! The actual disconnected part of the three-mark insertion cancels
against the logarithmic normalization. The remaining three-body
connected correction is an explicit negative semidefinite quadratic
form in the true Hermite kernel, not an assumed independence formula.
-/
noncomputable section
open MeasureTheory Finset Real Matrix
namespace AdS5CFT4.Localization.MassWilson
open JointHermite JointHermite3 HermiteKernel

def connected3(N:ℕ)(p:tripleR):ℝ:=
  tripleKernel N p-pairKernel N p.1.1 p.1.2*kernel N p.2 p.2

theorem connected3_shape(N:ℕ)(x y z:ℝ):
    connected3 N ((x,y),z)= -(kernel N x z)^2*kernel N y y-
      (kernel N y z)^2*kernel N x x+2*kernel N x y*kernel N y z*kernel N z x:=by
  unfold connected3 tripleKernel pairKernel
  rw [Matrix.det_fin_three]
  simp [kernelMatrix,coords,kernel_symmetric N y x,kernel_symmetric N z x,kernel_symmetric N z y]
  ring

theorem connected3_nonpos(N:ℕ)(x y z:ℝ):connected3 N ((x,y),z)≤0:=by
  rw [connected3_shape,kernel_symmetric N z x]
  let a:=kernel N x x
  let b:=kernel N y y
  let c:=kernel N x y
  let u:=kernel N x z
  let v:=kernel N y z
  have A:0≤a:=diag_nonnegative N x
  have B:0≤b:=diag_nonnegative N y
  have C:0≤a*b-c^2:=pair_nonnegative N x y
  change -u^2*b-v^2*a+2*c*v*u≤0
  rcases A.eq_or_lt with A|A
  · have E:a=0:=A.symm
    rw [E,zero_mul,zero_sub] at C
    have F:c=0:=by nlinarith [sq_nonneg c]
    rw [E,F]
    nlinarith [mul_nonneg B (sq_nonneg u)]
  · have T:0≤ (a*v-c*u)^2+(a*b-c^2)*u^2:=add_nonneg (sq_nonneg _) (mul_nonneg C (sq_nonneg _))
    have E:0≤a*(b*u^2+a*v^2-2*c*v*u):=by nlinarith only [T]
    have F:0≤b*u^2+a*v^2-2*c*v*u:=(mul_nonneg_iff_of_pos_left A).mp E
    linarith

theorem diag_tilt_integrable(N:ℕ)(t:ℝ):
    Integrable (fun z:ℝ↦exp (t*z)*kernel N z z) stdGaussian:=by
  simp_rw [diag_expand,mul_sum]
  apply integrable_finsetSum
  intro i _
  apply (tilted_orb_zero_int i i t).congr
  filter_upwards with z
  unfold tiltedOrb
  ring

theorem three_kernel_test_int(n:ℕ)(s t:ℝ):
    Integrable (fun p:tripleR↦tripleMixed s t p*tripleKernel (n+3) p) tripleMeasure:=by
  simp_rw [←actual_three_kernel_sum,mul_sum]
  exact integrable_finsetSum _ (fun a _↦integrable_finsetSum _ (fun b _↦integrable_finsetSum _ (fun c _↦
    triple_det_integrable _ (triple_mixed_admissible _ s t) ![a,b,c])))

theorem disconnected_test_int(N:ℕ)(s t:ℝ):
    Integrable (fun p:tripleR↦tripleMixed s t p*(pairKernel N p.1.1 p.1.2*kernel N p.2 p.2)) tripleMeasure:=by
  have H:Integrable (fun p:ℝ×ℝ↦pairReadout s p*pairKernel N p.1 p.2) plane:=
    joint_product_integrable N _ (pair_admissible N s)
  apply (H.mul_prod (diag_tilt_integrable N t)).congr
  filter_upwards with p
  unfold tripleMixed
  ring

theorem disconnected_integral{N:ℕ}(N0:0<N)(s t:ℝ):
    (∫p:tripleR,tripleMixed s t p*(pairKernel N p.1.1 p.1.2*kernel N p.2 p.2) ∂tripleMeasure)=
      (∫p:ℝ×ℝ,pairReadout s p*pairKernel N p.1 p.2 ∂plane)*((N:ℝ)*circleMean N t):=by
  have E:(fun p:tripleR↦tripleMixed s t p*(pairKernel N p.1.1 p.1.2*kernel N p.2 p.2))=
      fun p:(ℝ×ℝ)×ℝ↦(pairReadout s p.1*pairKernel N p.1.1 p.1.2)*(exp (t*p.2)*kernel N p.2 p.2):=by
    funext p
    unfold tripleMixed
    ring
  rw [E,tripleMeasure,integral_prod_mul (fun p:ℝ×ℝ↦pairReadout s p*pairKernel N p.1 p.2)
    (fun z:ℝ↦exp (t*z)*kernel N z z),true_diag_mean N N0 t]

theorem actual_connected_integral(n:ℕ)(s t:ℝ):
    (∫p:tripleR,tripleMixed s t p*connected3 (n+3) p ∂tripleMeasure)=
      (∫p:tripleR,tripleMixed s t p*tripleKernel (n+3) p ∂tripleMeasure)-
      (∫p:ℝ×ℝ,pairReadout s p*pairKernel (n+3) p.1 p.2 ∂plane)*((n+3:ℝ)*circleMean (n+3) t):=by
  simp_rw [connected3,mul_sub]
  rw [integral_sub (three_kernel_test_int n s t) (disconnected_test_int _ s t),
      disconnected_integral (by omega:0<n+3) s t]
  push_cast
  ring

theorem connected_circle_response(n:ℕ)(s t:ℝ):
    circleMixed (N:=n+3) (by omega) true s t=
      ((∫p:ℝ×ℝ,pairMixed s t p*pairKernel (n+3) p.1 p.2 ∂plane)+
       (∫p:tripleR,tripleMixed s t p*connected3 (n+3) p ∂tripleMeasure))/
         ((n+3:ℝ)*circleMean (n+3) t):=by
  rw [actual_mixed_projection,actual_connected_integral]
  have A:0<(n+3:ℝ)*circleMean (n+3) t:=mul_pos (by positivity) (circleMean_pos (by omega) t)
  let den:ℝ:=(n+3:ℝ)*circleMean (n+3) t
  have H:den≠0:=A.ne'
  let P:ℝ:=∫p:ℝ×ℝ,pairMixed s t p*pairKernel (n+3) p.1 p.2 ∂plane
  let R:ℝ:=∫p:ℝ×ℝ,pairReadout s p*pairKernel (n+3) p.1 p.2 ∂plane
  let T:ℝ:=∫p:tripleR,tripleMixed s t p*tripleKernel (n+3) p ∂tripleMeasure
  change (P+T)/den-R=(P+(T-R*den))/den
  field_simp [H]
  ring

#print axioms connected3_nonpos
#print axioms connected_circle_response
end AdS5CFT4.Localization.MassWilson
