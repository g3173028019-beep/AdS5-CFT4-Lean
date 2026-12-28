import AdS5CFT4.Protected.IIBOscillatorHagedornFubini
noncomputable section
namespace AdS5CFT4.Protected.IIBOscillatorHagedorn
open Real Filter Set Finset
open scoped Topology
lemma scaled_limit(k:ℕ):Tendsto (fun t=>scaled t k) (𝓝[>] 0) (𝓝 (1/(odd k)^2)):=by
 have E:HasDerivAt (fun t:ℝ=>exp (odd k*t)) (odd k) 0:=by simpa using ((hasDerivAt_id (0:ℝ)).const_mul (odd k)).exp
 have J:Tendsto (fun t:ℝ=>(exp (odd k*t)-1)/t) (𝓝[>] 0) (𝓝 (odd k)):=by
  simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using E.tendsto_slope_zero_right
 have H:=(J.inv₀ (odd_pos k).ne').const_mul (1/odd k)
 rw [show (1/odd k)*(odd k)⁻¹=1/(odd k)^2 by ring] at H
 apply H.congr';filter_upwards with t
 unfold scaled rowValue;simp only [inv_div,div_eq_mul_inv,mul_inv_rev,inv_inv];ring

theorem actual_high_temperature:Tendsto (fun t:ℝ=>t*logZ t) (𝓝[>] 0) (𝓝 (2*π^2)):=by
 have J:=tendsto_tsum_of_dominated_convergence odd_Basel.summable scaled_limit (show ∀ᶠt:ℝ in 𝓝[>] 0,∀k,‖scaled t k‖≤1/(odd k)^2 by
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht k
  rw [Real.norm_of_nonneg (scaled_bounds t ht k).1];exact (scaled_bounds t ht k).2)
 rw [odd_Basel.tsum_eq] at J
 have K:=((tendsto_id (α:=ℝ) (x:=𝓝 0)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).mul_const (log 16)
 have D:=(J.const_mul 16).add K
 simp only [zero_mul,add_zero] at D
 rw [show 16*(π^2/8)=2*π^2 by ring] at D
 apply D.congr';filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
 rw [actual_Lambert t ht];unfold scaled;rw [tsum_mul_left];simp only [id_eq];ring
#print axioms actual_high_temperature
end AdS5CFT4.Protected.IIBOscillatorHagedorn
