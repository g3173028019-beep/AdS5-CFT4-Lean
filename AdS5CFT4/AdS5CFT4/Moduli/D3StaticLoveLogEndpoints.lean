import AdS5CFT4.Moduli.D3StaticLoveLogCoeff
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Exact endpoint values of the regular Legendre mode from finite
coefficient telescoping and the already verified Wallis product,
including the honest one-sided limits of the open-disk sums. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Real Filter Set Finset
open scoped Topology BigOperators
open AdS5CFT4.Moduli.BFScreen (hc hc_exact hc_pos)

theorem hc_tendsto_zero:Tendsto hc atTop (𝓝 0):=by
  have A:Tendsto (fun n:ℕ=>2*(n:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have J:Tendsto (fun n:ℕ=>1/(2*(n:ℝ)+1)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop A
  have W:=Wallis.tendsto_W_nhds_pi_div_two
  have Q:=J.div W (by positivity)
  simp only [zero_div] at Q
  apply Q.congr
  intro n
  rw [hc_exact]
  simp only [Pi.div_apply]
  rw [div_div,mul_comm (2*(n:ℝ)+1) (Wallis.W n)]

theorem n_hc_tendsto:Tendsto (fun n:ℕ=>(n:ℝ)*hc n) atTop (𝓝 (1/π)):=by
  have W:=Wallis.tendsto_W_nhds_pi_div_two
  have A:Tendsto (fun n:ℕ=>(2:ℝ)*(n:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have J:Tendsto (fun n:ℕ=>(1/2:ℝ)/(2*(n:ℝ)+1)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop A
  have H:=((J.const_sub (1/2:ℝ)).div W (by positivity))
  rw [sub_zero,show (1/2:ℝ)/(π/2)=1/π by ring] at H
  apply H.congr
  intro n
  rw [hc_exact]
  simp only [Pi.div_apply]
  field_simp [show 2*(n:ℝ)+1≠0 by positivity, (Wallis.W_pos n).ne']
  ring

theorem gc_sum_one:HasSum gc (4/π):=by
  have H:=(n_hc_tendsto.const_mul 4).add hc_tendsto_zero
  rw [add_zero,show 4*(1/π)=4/π by ring] at H
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>(gc_pos n).le) _).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply H.congr
  intro n
  rw [gc_partial]
  ring

theorem g1c_sum_one:HasSum (fun n:ℕ=>(n:ℝ)*gc n) (1/π):=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>mul_nonneg (by positivity) (gc_pos n).le) _).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact n_hc_tendsto.congr (fun n=>(g1c_partial n).symm)

theorem shifted_g1_sum:HasSum (fun n:ℕ=>((n:ℝ)+1)*gc (n+1)) (1/π):=by
  have H:=(hasSum_nat_add_iff' 1).mpr g1c_sum_one
  simpa [Finset.sum_range_one] using H

def ext0(q:ℝ):ℝ:=∑'n:ℕ,q^n*gc n
def ext1(q:ℝ):ℝ:=∑'n:ℕ,q^n*((n:ℝ)+1)*gc (n+1)

theorem ext0_cont:ContinuousOn ext0 (Icc (0:ℝ) 1):=by
  unfold ext0
  apply continuousOn_tsum (u:=gc)
  · intro n;fun_prop
  · exact gc_sum_one.summable
  · intro n q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hq.1 _) (gc_pos n).le)]
    exact mul_le_of_le_one_left (gc_pos n).le (pow_le_one₀ hq.1 hq.2)

theorem ext1_cont:ContinuousOn ext1 (Icc (0:ℝ) 1):=by
  unfold ext1
  apply continuousOn_tsum (u:=fun n:ℕ=>((n:ℝ)+1)*gc (n+1))
  · intro n;fun_prop
  · exact shifted_g1_sum.summable
  · intro n q hq
    have P:0≤((n:ℝ)+1)*gc (n+1):=mul_nonneg (by positivity) (gc_pos _).le
    rw [mul_assoc,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hq.1 _) P)]
    exact mul_le_of_le_one_left P (pow_le_one₀ hq.1 hq.2)

theorem approach_interval:𝓝[<](1:ℝ)≤𝓝[Icc (0:ℝ) 1] 1:=by
  rw [nhdsWithin,nhdsWithin,le_inf_iff]
  refine ⟨inf_le_left,?_⟩
  apply le_principal_iff.mpr
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with q hq
  exact ⟨hq.1.le,hq.2.le⟩

theorem actual_g0_endpoint:Tendsto g0 (𝓝[<]1) (𝓝 (4/π)):=by
  have L:=(ext0_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left approach_interval
  have E:ext0 1=4/π:=by unfold ext0;simpa using gc_sum_one.tsum_eq
  rw [E] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with q hq
  exact (g0_series (by rw [abs_of_nonneg hq.1.le];exact hq.2)).tsum_eq

theorem actual_g1_endpoint:Tendsto g1 (𝓝[<]1) (𝓝 (1/π)):=by
  have L:=(ext1_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left approach_interval
  have E:ext1 1=1/π:=by unfold ext1;simpa using shifted_g1_sum.tsum_eq
  rw [E] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with q hq
  exact (g1_series (by rw [abs_of_nonneg hq.1.le];exact hq.2)).tsum_eq

#print axioms actual_g0_endpoint
#print axioms actual_g1_endpoint
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
