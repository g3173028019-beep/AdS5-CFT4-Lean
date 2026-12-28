import AdS5CFT4.Localization.DGWBorelPhysicalAllOrder
import AdS5CFT4.Localization.DGWBorelTaylorExtract
import AdS5CFT4.Localization.DGWBorelLargeOrder
import AdS5CFT4.Localization.DGWBorelZetaLimit
/-! Exact normalized large-order form of all measured perturbative
coefficients, with the original Matsubara factor and half-integer
Gaussian Gamma normalization. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWBorelAllOrder
open DGWRankPolynomial DGWRankBorel MassKernel

theorem leroy_normalization {n:ℕ}(N:2≤n)(k:ℕ):
    orderCoeff n (k+1)=(2/sqrt π)*Gamma (((k+1:ℕ):ℝ)+1/2)*TaylorCoeff n (k+1)*moment (2*(k+1)+1):=by
  unfold orderCoeff
  rw [exact_m,extract_eq N]

def asympScale(n k:ℕ):ℝ:=(2/sqrt π)*Gamma ((k:ℝ)+1/2)*(-1)^k*Cb k (2*n)
theorem actual_large_order {n:ℕ}(N:2≤n):
    Tendsto (fun k:ℕ↦orderCoeff n (k+1)/asympScale n (k+1)) atTop
      (𝓝 ((Q n).eval (-1))) :=by
  have K:Tendsto (fun k:ℕ↦k+1) atTop atTop:=tendsto_atTop_mono (fun k↦by change k≤k+1;omega) tendsto_id
  have A:=(Tcoeff_scaled N).comp K
  have H:=A.mul matsubara_large_order
  simp only [mul_one] at H
  convert H using 1
  funext k
  simp only [Function.comp_apply]
  unfold asympScale
  rw [leroy_normalization N k]
  push_cast
  have G:Gamma ((k:ℝ)+1+1/2)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  have R:sqrt π≠0:=(sqrt_pos.2 pi_pos).ne'
  field_simp [G,R,pow_ne_zero _ (by norm_num:(-1:ℝ)≠0),(Cb_pos _ _).ne']

#print axioms leroy_normalization
#print axioms actual_large_order
end AdS5CFT4.Localization.DGWBorelAllOrder
