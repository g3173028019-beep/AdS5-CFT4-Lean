import AdS5CFT4.Perturbative.BESAllClassicalPeriod
import AdS5CFT4.Perturbative.BESDressingStrong
/-! Actual all-charge AFS limit of the physical real BES coefficients.
No uniformity in charge and no summation over charges is asserted.
Each pair has its own honest absolutely integrable majorant,
and the opposite-parity period has already been evaluated. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MeasureTheory
open scoped Topology

def allStrongDensity(n m:ℕ)(g x:ℝ):ℝ:=allClassical n m x*boseMoment 1 (x/g)

theorem allStrong_meas(n m:ℕ)(g:ℝ):Measurable (allStrongDensity n m g):=by
  unfold allStrongDensity allClassical boseMoment
  have A:=((allJ_cont (n+1)).measurable.mul (allJ_cont (m+1)).measurable).div (measurable_id.pow_const 2)
  exact A.mul (by fun_prop)

theorem allStrong_point(n m:ℕ)(x:ℝ)(X:0<x):
    Tendsto (fun g:ℝ=>allStrongDensity n m g x) atTop (𝓝 (allClassical n m x)):=by
  have T:Tendsto (fun g:ℝ=>x/g) atTop (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul x
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
      exact div_pos X G
  simpa only [allStrongDensity,mul_one,Function.comp_def] using
    (thermal_near_zero.comp T).const_mul (allClassical n m x)

theorem allStrong_integral(n m:ℕ):
    Tendsto (fun g:ℝ=>∫x in Ioi 0,allStrongDensity n m g x) atTop
      (𝓝 (∫x in Ioi 0,allClassical n m x)):=by
  refine tendsto_integral_filter_of_dominated_convergence (fun x=>‖allClassical n m x‖)
    (Eventually.of_forall (fun g=>(allStrong_meas n m g).aestronglyMeasurable))
    ?_ (allClassical_L1 n m).norm ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    have F:=thermal_factor_bound (div_pos (show 0<x from X) G)
    unfold allStrongDensity
    rw [norm_mul,Real.norm_eq_abs (boseMoment 1 (x/g)),abs_of_nonneg F.1]
    exact (mul_le_mul_of_nonneg_left F.2 (norm_nonneg _)).trans_eq (mul_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact allStrong_point n m x X

def allPhase(n m:ℕ):ℝ:=2*(n+1)*(m+1)*cos (π*((m:ℝ)-n-1)/2)

theorem allCoefficient_change(n m:ℕ){g:ℝ}(G:0<g):
    allCoefficient g n m/g=allPhase n m*(∫x in Ioi 0,allStrongDensity n m g x):=by
  unfold allCoefficient allPhase
  have E:(∫t in Ioi 0,allKernel g n m t)=∫t in Ioi 0,g^2*allStrongDensity n m g (g*t):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t T
    have P:0<t:=T
    unfold allKernel allStrongDensity allClassical boseMoment
    dsimp only
    rw [show g*t/g=t by field_simp,pow_one]
    field_simp [G.ne',P.ne',(sub_pos.mpr (one_lt_exp_iff.mpr P)).ne'] <;>ring
  rw [E,integral_const_mul,integral_comp_mul_left_Ioi (allStrongDensity n m g) 0 G,mul_zero,smul_eq_mul]
  field_simp [G.ne'] <;>ring

theorem allCoefficient_strong_general(n m:ℕ):
    Tendsto (fun g:ℝ=>allCoefficient g n m/g) atTop
      (𝓝 (allPhase n m*(∫x in Ioi 0,allClassical n m x))):=by
  apply ((allStrong_integral n m).const_mul (allPhase n m)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  exact (allCoefficient_change n m G).symm

theorem allCoefficient_AFS_odd(n k:ℕ):
    Tendsto (fun g:ℝ=>allCoefficient g n (n+2*k+1)/g) atTop
      (𝓝 (if k=0 then 1 else 0)):=by
  have H:=allCoefficient_strong_general n (n+2*k+1)
  rw [allClassical_period] at H
  by_cases K:k=0
  · subst k
    simp only [mul_zero,add_zero,if_true] at H ⊢
    have E:allPhase n (n+1)=2*(n+1:ℝ)*(n+2:ℝ):=by
      unfold allPhase
      push_cast
      rw [show (n:ℝ)+1-n-1=0 by ring]
      simp only [mul_zero,zero_div,cos_zero,mul_one]
      ring
    rw [E] at H
    have F:2*(n+1:ℝ)*(n+2:ℝ)*(1/(2*(n+1:ℝ)*(n+2:ℝ)))=1:=by
      field_simp
    rw [F] at H
    exact H
  · simpa [K] using H

theorem allPhase_even(n k:ℕ):allPhase n (n+2*(k+1))=0:=by
  unfold allPhase
  have E:π*(((n+2*(k+1):ℕ):ℝ)-n-1)/2=(k:ℝ)*π+π/2:=by push_cast;ring
  rw [E,cos_add,cos_pi_div_two,sin_pi_div_two,sin_nat_mul_pi]
  ring

theorem allCoefficient_AFS(n m:ℕ)(P:n<m):
    Tendsto (fun g:ℝ=>allCoefficient g n m/g) atTop (𝓝 (if m=n+1 then 1 else 0)):=by
  by_cases E:(m-n)%2=0
  · let k:ℕ:=(m-n)/2-1
    have M:m=n+2*(k+1):=by dsimp [k];omega
    rw [M]
    have H:=allCoefficient_strong_general n (n+2*(k+1))
    rw [allPhase_even,zero_mul] at H
    simpa [show n+2*(k+1)≠n+1 by omega] using H
  · let k:ℕ:=(m-n)/2
    have M:m=n+2*k+1:=by dsimp [k];omega
    rw [M]
    have K:(n+2*k+1=n+1)↔k=0:=by omega
    simp only [K]
    exact allCoefficient_AFS_odd n k

#print axioms allCoefficient_AFS
end AdS5CFT4.Perturbative.BES
