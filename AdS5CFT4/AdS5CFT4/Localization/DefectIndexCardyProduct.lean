import AdS5CFT4.Localization.DefectIndexThetaLimit
import AdS5CFT4.Localization.DefectIndexResidues
/-! # Actual convergent normalized Cardy product of a surface insertion
Fix finite rank N+1 and scaled holonomies u_i=σ v_i. Take σ=ie→0⁺i,
τ=ρσ with real 0<ρ<1/2 in the paper's permitted strip. The four
transformed theta arguments in 2306.05463 Eq.3.31 are retained with
their exact holonomy dependence. The three fractional shifts give
both small q-Pochhammer arguments; the unshifted one gives 1−x_i/x_j
rather than 1. The *sum* over residues cancels that remaining factor.
No interchange of this limit with rank or the 4d contour integral.
-/
open Complex Real Filter Set Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexCardyProduct
open DefectIndexTheta DefectIndexResidues
def decay(a e:ℝ):ℂ:=(Real.exp (-2*Real.pi*a/e):ℂ)
def sigma(e:ℝ):ℂ:=(e:ℂ)*Complex.I
def kappa(e:ℝ):ℂ:=Complex.I/(e:ℂ)
theorem decay_ne(a e:ℝ):decay a e≠0:=by unfold decay;exact_mod_cast Real.exp_ne_zero _
theorem decay_limit {a:ℝ}(A:0 < a):
    Tendsto (decay a) (𝓝[>] 0) (𝓝 0):=by
  have K:Tendsto (fun e:ℝ ↦ -2*Real.pi*a*e⁻¹) (𝓝[>] 0) atBot:=
    (tendsto_const_mul_atBot_of_neg (show -2*Real.pi*a < 0 by
      nlinarith [mul_pos Real.pi_pos A])).2 tendsto_inv_nhdsGT_zero
  have T:=Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp K)
  change Tendsto (fun e:ℝ ↦(Real.exp (-2*Real.pi*a/e):ℂ)) (𝓝[>] 0) (𝓝 0)
  simpa only [Function.comp_def,div_eq_mul_inv,Complex.ofReal_zero] using T
theorem decay_div(a e:ℝ):
    decay 1 e/decay a e=decay (1-a) e:=by
  unfold decay
  rw [←Complex.ofReal_div,←Real.exp_sub]
  congr 1
  ring
theorem exp_im(a e:ℝ):exp2 (Complex.I*(a:ℂ)/(e:ℂ))=decay a e:=by
  unfold exp2 decay
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  calc _=(2*(Real.pi:ℂ)*(a:ℂ)/(e:ℂ))*Complex.I^2:=by ring
       _=_:=by rw [Complex.I_sq];ring
theorem exp_kappa(e:ℝ):exp2 (kappa e)=decay 1 e:=by
  simpa [kappa] using exp_im 1 e
def shifted(c:ℂ)(a e:ℝ):ℂ:=physical (kappa e) (c+Complex.I*(a:ℂ)/(e:ℂ))
theorem shifted_exact(c:ℂ)(a e:ℝ):
    shifted c a e=theta (decay 1 e) (exp2 c*decay a e):=by
  unfold shifted physical
  rw [exp_kappa,exp2_add,exp_im]
theorem shifted_limit(c:ℂ){a:ℝ}(A:0 < a)(B:a < 1):
    Tendsto (shifted c a) (𝓝[>] 0) (𝓝 1):=by
  change Tendsto (fun e ↦shifted c a e) (𝓝[>] 0) (𝓝 1)
  simp_rw [shifted_exact]
  have Q:=decay_limit (a:=1) (by norm_num)
  have Z: Tendsto (fun e ↦exp2 c*decay a e) (𝓝[>] 0) (𝓝 0):=by
    simpa using (decay_limit A).const_mul (exp2 c)
  have W:Tendsto (fun e ↦decay 1 e/(exp2 c*decay a e)) (𝓝[>] 0) (𝓝 0):=by
    have T:=(decay_limit (sub_pos.mpr B)).const_mul ((exp2 c)⁻¹)
    simp only [mul_zero] at T
    apply T.congr';filter_upwards [] with e
    rw [←decay_div];ring
  simpa using theta_limit Q Z W
theorem unshifted_limit(c:ℂ):
    Tendsto (fun e ↦physical (kappa e) c) (𝓝[>] 0) (𝓝 (1-exp2 c)):=by
  simp_rw [physical,exp_kappa]
  have Q:=decay_limit (a:=1) (by norm_num)
  have W:Tendsto (fun e ↦decay 1 e/exp2 c) (𝓝[>] 0) (𝓝 0):=by
    simpa using Q.div_const (exp2 c)
  simpa using theta_limit Q tendsto_const_nhds W
/-- Residual pair after the modular transformation and two tau shifts. -/
def pair(ρ:ℝ)(d:ℂ)(e:ℝ):ℂ:=
  (shifted (d+2/3-(ρ:ℂ)/3) (2/3) e*shifted (-d-2/3+(ρ:ℂ)/3) (1/3) e)/
  (shifted (d+1/3-2*(ρ:ℂ)/3) (1/3) e*physical (kappa e) (-d))
theorem pair_limit(ρ:ℝ)(d:ℂ)(D:exp2 (-d)≠1):
    Tendsto (pair ρ d) (𝓝[>] 0) (𝓝 ((1-exp2 (-d))⁻¹)):=by
  unfold pair
  have A:=shifted_limit (d+2/3-(ρ:ℂ)/3) (a:=2/3) (by norm_num) (by norm_num)
  have B:=shifted_limit (-d-2/3+(ρ:ℂ)/3) (a:=1/3) (by norm_num) (by norm_num)
  have C:=shifted_limit (d+1/3-2*(ρ:ℂ)/3) (a:=1/3) (by norm_num) (by norm_num)
  have E:=unshifted_limit (-d)
  have T:=(A.mul B).div (C.mul E) (by simpa using sub_ne_zero.mpr D.symm)
  convert T using 1 <;>simp [one_div,Pi.div_apply]
def residual {N:ℕ}(ρ:ℝ)(v:Fin (N+1)→ℂ)(e:ℝ):ℂ:=
  ∑i,∏j∈univ.erase i,pair ρ (v j-v i) e
theorem residual_limit {N:ℕ}(ρ:ℝ)(v:Fin (N+1)→ℂ)
    (H:Function.Injective (fun i ↦exp2 (v i))):
    Tendsto (residual ρ v) (𝓝[>] 0) (𝓝 1):=by
  apply normalized_limit (fun i ↦exp2 (v i)) H (fun _ ↦exp2_ne _) (fun e i j ↦pair ρ (v j-v i) e)
  intro i j J
  have X:exp2 (-(v j-v i))=exp2 (v i)/exp2 (v j):=by rw [neg_sub,exp2_sub]
  have D:exp2 (-(v j-v i))≠1:=by
    rw [X];intro E
    exact H.ne J.symm (by simpa using (div_eq_iff (exp2_ne _)).mp E)
  simpa only [X] using pair_limit ρ (v j-v i) D
#print axioms decay_limit
#print axioms shifted_limit
#print axioms residual_limit
end AdS5CFT4.Localization.DefectIndexCardyProduct
