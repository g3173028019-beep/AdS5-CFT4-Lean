import AdS5CFT4.Gauge.R4TauPhysical
import AdS5CFT4.Gauge.R4TauOriginalField
/-! The physical finite coefficients are limits of the explicit
cutoff readout and its actual first γ jet. No interchange of a
finite-γ resummation and the boundary limit is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Tau
open Real Set Filter
open AdS5CFT4.Gauge.R4Chaos (radiusAtT fixed_radius_jet)
open scoped Topology
def localCut(γ u:ℝ):ℝ:=ct0 u+γ*ct1 u+γ*(Cw u-deriv Aw u)/2
def subtractedCut(γ u:ℝ):ℝ:=radialP γ u+localCut γ u
def cutMix(u:ℝ):ℝ:=wt u*l21 u-AdS5CFT4.Gauge.R4Kappa.BA1 u*l2 u+
    ct1 u+(Cw u-deriv Aw u)/2
theorem actual_subtracted_gamma(u:ℝ):HasDerivAt (fun γ=>subtractedCut γ u) (cutMix u) 0:=by
  have A:HasDerivAt (fun γ=>localCut γ u) (ct1 u+(Cw u-deriv Aw u)/2) 0:=by
    unfold localCut
    convert (((hasDerivAt_id' (0:ℝ)).mul_const (ct1 u+(Cw u-deriv Aw u)/2)).const_add (ct0 u)) using 1 <;>first | rfl | (funext t;ring) | ring
  apply (((actual_radial_gamma_jet u).2).fun_add A).congr_deriv
  unfold cutMix;ring
theorem actual_subtracted_base_limit:
    Tendsto (subtractedCut 0) (𝓝[>] 0) (𝓝 (1-log 2)):=by
  have T:=base_UV_finite.add actual_local_terms.2.1
  simp only [add_zero] at T
  apply T.congr
  intro u
  unfold subtractedCut localCut
  ring
theorem actual_subtracted_mix_limit:
    Tendsto cutMix (𝓝[>] 0) (𝓝 (995/2-165*log 2)):=by
  have A:=actual_mixed_UV_finite
  simp_rw [(actual_radial_gamma_jet _).2.deriv] at A
  have T:=(A.add actual_local_terms.2.2).add (actual_local_terms.1.div_const 2)
  unfold cutMix
  simpa only [add_zero,zero_div] using T
def omegaCut(T γ n u:ℝ):ℝ:=n*(radiusAtT T γ)^2/(16*π^2)*subtractedCut γ u
theorem actual_omega_cut_gamma(T n u:ℝ):
    HasDerivAt (fun γ=>omegaCut T γ n u) (n*T^2/16*(cutMix u-30*subtractedCut 0 u)) 0:=by
  have R:=fixed_radius_jet T
  apply ((((R.2.pow 2).const_mul n).div_const (16*π^2)).fun_mul (actual_subtracted_gamma u)).congr_deriv
  simp only [Pi.pow_apply,R.1]
  norm_num
  field_simp [pi_ne_zero] <;>ring
theorem actual_omega_cut_limits {T:ℝ}(ht:0<T)(n:ℝ):
    Tendsto (omegaCut T 0 n) (𝓝[>] 0) (𝓝 (omegaCoeff T 0 n))∧
    Tendsto (fun u=>deriv (fun γ=>omegaCut T γ n u) 0) (𝓝[>] 0)
      (𝓝 (deriv (fun γ=>omegaCoeff T γ n) 0)):=by
  have R:=fixed_radius_jet T
  have W:=actual_omega_coeff_jet ht n
  constructor
  · unfold omegaCut
    rw [R.1,W.1]
    have P:n*(π*T)^2/(16*π^2)=n*T^2/16:=by field_simp [pi_ne_zero]
    simp only [P]
    exact actual_subtracted_base_limit.const_mul _
  · simp_rw [(actual_omega_cut_gamma T n _).deriv,W.2.deriv]
    have J:=(actual_subtracted_mix_limit.sub (actual_subtracted_base_limit.const_mul 30)).const_mul (n*T^2/16)
    convert J using 1
    ring
def etaCut(T γ n u:ℝ):ℝ:= -(n*(radiusAtT T γ)^3/(8*π^2))*radialIm γ u
theorem actual_eta_cut_gamma(T n u:ℝ):
    HasDerivAt (fun γ=>etaCut T γ n u)
      (-(π*n*T^3/8)*(-45*radialIm 0 u+(-wt u*l11 u+AdS5CFT4.Gauge.R4Kappa.BA1 u*l1 u))) 0:=by
  have R:=fixed_radius_jet T
  apply (((((R.2.pow 3).const_mul n).div_const (8*π^2)).neg).fun_mul (actual_first_frequency_gamma u)).congr_deriv
  simp only [Pi.pow_apply,R.1]
  norm_num
  simp only [R.1]
  field_simp [pi_ne_zero] <;>ring
theorem actual_eta_cut_limits {T:ℝ}(ht:0<T)(n:ℝ):
    Tendsto (etaCut T 0 n) (𝓝[>] 0) (𝓝 (eta T 0 n))∧
    Tendsto (fun u=>deriv (fun γ=>etaCut T γ n u) 0) (𝓝[>] 0)
      (𝓝 (deriv (fun γ=>eta T γ n) 0)):=by
  have R:=fixed_radius_jet T
  have W:=actual_eta_jet ht n
  have L:Tendsto (radialIm 0) (𝓝[>] (0:ℝ)) (𝓝 (-1)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
    exact (actual_first_frequency_base ⟨up,uh⟩).symm
  constructor
  · unfold etaCut
    rw [R.1,W.1]
    have P: -(n*(π*T)^3/(8*π^2))= -(π*n*T^3/8):=by field_simp [pi_ne_zero] <;>ring
    simp only [P]
    simpa using L.const_mul (-(π*n*T^3/8))
  · simp_rw [(actual_eta_cut_gamma T n _).deriv,W.2.deriv]
    have A:=actual_first_frequency_UV
    simp_rw [(actual_first_frequency_gamma _).deriv] at A
    have J:=((L.const_mul (-45)).add A).const_mul (-(π*n*T^3/8))
    convert J using 1
    ring
#print axioms actual_omega_cut_limits
#print axioms actual_eta_cut_limits
end AdS5CFT4.Gauge.R4Tau
