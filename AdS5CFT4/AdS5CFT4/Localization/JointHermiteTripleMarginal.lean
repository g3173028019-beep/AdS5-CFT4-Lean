import AdS5CFT4.Localization.MassWilsonConnectedProjection
/-! Reproducing projection of the actual finite three-mark Hermite kernel.
The third-coordinate marginal of the connected correction is exactly
−2 D₂; adding back the N diagonal mass gives (N−2)D₂. This checks the
ordered physical count and unnormalized/disconnected conventions. -/
noncomputable section
open MeasureTheory Finset Real
namespace AdS5CFT4.Localization.JointHermite3
open JointHermite HermiteKernel WilsonMultiplicative MassWilson

theorem cross_product_sum(N:ℕ)(x y z:ℝ):
    kernel N y z*kernel N z x=∑a:Fin N,∑b:Fin N,
      (hfun a y*hfun b x/(b.val.factorial:ℝ))*orbitalPair a b z:=by
  rw [kernel_fin,kernel_fin,sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  unfold orbitalPair
  ring

theorem cross_product_int(N:ℕ)(x y:ℝ):Integrable (fun z:ℝ↦kernel N y z*kernel N z x) stdGaussian:=by
  simp_rw [cross_product_sum]
  exact integrable_finsetSum _ (fun a _↦integrable_finsetSum _ (fun b _↦
    (orbital_integrable a b).const_mul _))

theorem cross_projection(N:ℕ)(x y:ℝ):
    (∫z:ℝ,kernel N y z*kernel N z x ∂stdGaussian)=kernel N y x:=by
  simp_rw [cross_product_sum]
  rw [integral_finsetSum _ (fun a _↦integrable_finsetSum _ (fun b _↦(orbital_integrable a b).const_mul _))]
  simp_rw [integral_finsetSum _ (fun b _↦(orbital_integrable _ b).const_mul _),integral_const_mul,orbital_integral]
  simp only [mul_ite,mul_one,mul_zero]
  have E(a:Fin N):(∑b:Fin N,if a=b then hfun a y*hfun b x/(b.val.factorial:ℝ) else 0)=
    hfun a y*hfun a x/(a.val.factorial:ℝ):=by simp [eq_comm]
  simp_rw [E,←kernel_fin]

theorem square_integrable(N:ℕ)(x:ℝ):Integrable (fun z:ℝ↦(kernel N x z)^2) stdGaussian:=by
  have H:=cross_product_int N x x
  simp_rw [kernel_symmetric N _ x] at H
  simpa [pow_two] using H

theorem connected_marginal(N:ℕ)(x y:ℝ):
    (∫z:ℝ,connected3 N ((x,y),z) ∂stdGaussian)= -2*pairKernel N x y:=by
  simp_rw [connected3_shape]
  have A:Integrable (fun z:ℝ↦ -(kernel N x z)^2*kernel N y y) stdGaussian:=
    ((square_integrable N x).neg).mul_const _
  have B:Integrable (fun z:ℝ↦ (kernel N y z)^2*kernel N x x) stdGaussian:=
    (square_integrable N y).mul_const _
  have C:Integrable (fun z:ℝ↦2*kernel N x y*kernel N y z*kernel N z x) stdGaussian:=by
    apply ((cross_product_int N x y).const_mul (2*kernel N x y)).congr
    filter_upwards with z
    ring
  have F:=integral_add (A.sub B) C
  simp only [Pi.sub_apply] at F
  rw [F,integral_sub A B,integral_mul_const,integral_neg,integral_mul_const]
  have D:(∫z:ℝ,2*kernel N x y*kernel N y z*kernel N z x ∂stdGaussian)=
      2*kernel N x y*kernel N y x:=by
    simp_rw [mul_assoc (2*kernel N x y)]
    rw [integral_const_mul,cross_projection]
  rw [D]
  have E(x:ℝ):(∫z:ℝ,(kernel N x z)^2 ∂stdGaussian)=kernel N x x:=by
    simpa [exchangeKernel] using projection_x N x 1
  rw [E,E,kernel_symmetric N y x,pairKernel]
  ring

theorem actual_third_marginal(N:ℕ)(x y:ℝ):
    (∫z:ℝ,tripleKernel N ((x,y),z) ∂stdGaussian)=(N-2:ℝ)*pairKernel N x y:=by
  have E(z:ℝ):tripleKernel N ((x,y),z)=connected3 N ((x,y),z)+pairKernel N x y*kernel N z z:=by
    unfold connected3
    ring
  have A:Integrable (fun z:ℝ↦connected3 N ((x,y),z)) stdGaussian:=by
    have H:=((square_integrable N x).neg.mul_const (kernel N y y)).sub
      ((square_integrable N y).mul_const (kernel N x x))
    have G:Integrable (fun z:ℝ↦2*kernel N x y*(kernel N y z*kernel N z x)) stdGaussian:=
      (cross_product_int N x y).const_mul _
    apply (H.add G).congr
    filter_upwards with z
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,connected3_shape]
    ring
  have B:Integrable (fun z:ℝ↦pairKernel N x y*kernel N z z) stdGaussian:=by
    simpa using (diag_tilt_integrable N 0).const_mul (pairKernel N x y)
  simp_rw [E]
  rw [integral_add A B,connected_marginal,integral_const_mul,diag_mass]
  ring

#print axioms actual_third_marginal
end AdS5CFT4.Localization.JointHermite3
