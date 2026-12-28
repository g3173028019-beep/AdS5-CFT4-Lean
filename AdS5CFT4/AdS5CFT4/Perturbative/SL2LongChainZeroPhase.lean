import AdS5CFT4.Perturbative.SL2FiniteGCountJet
import AdS5CFT4.Perturbative.BETHEFiniteGRapidityJet
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Genuine small-momentum phase on the actual physical finite-g
SL(2) branch. The complete dressing phase has a quadratic bound,
and the Zhukovsky rational correction likewise vanishes faster than momentum,
and the remaining bare phase contributes +1, for every fixed g. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency true

theorem amplitude_zero(g:ℝ):amplitude g 0=0:=by simp [amplitude,ρ]
theorem real_charge_zero(g:ℝ)(n:ℕ):chargeReal g 0 n=0:=by simp [chargeReal]
theorem energy_zero(g:ℝ):energy g 0=1:=by simp [energy]

theorem bare_zero_jet(g:ℝ):HasDerivAt (bareAngle g) 1 0:=by
  have D:=((energy_jet g 0).mul (halfCos_jet 0))
  have J:HasDerivAt (cotRecip g) (1/2) 0:=by
    have H:= (halfSin_jet 0).div D (by simp [energy_zero])
    convert H using 1
    · funext p;rfl
    · simp [energy_zero]
  have A:HasDerivAt (fun p=>arctan (cotRecip g p)) (1/2) 0:=by
    have H:cotRecip g 0=0:=by simp [cotRecip]
    simpa [Function.comp_def,H] using (Real.hasDerivAt_arctan (cotRecip g 0)).comp 0 J
  unfold bareAngle
  convert A.const_mul 2 using 1
  norm_num

theorem dressing_ratio_limit(g:ℝ):
    Tendsto (fun p=>theta g p (-p)/p) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  let G:=|g|+1
  have H:|g|≤G:=by dsimp [G];linarith
  have R:=radius_pos ((abs_nonneg _).trans H)
  have Q:∀ᶠ p:ℝ in 𝓝[>] (0:ℝ),p<radius G:=(gt_mem_nhds R).filter_mono nhdsWithin_le_nhds
  have B:Tendsto (fun p:ℝ=>256*G^4*zeta 2*p) (𝓝[>] 0) (𝓝 0):=by
    have T:Continuous (fun p:ℝ=>256*G^4*zeta 2*p):=continuous_const.mul continuous_id
    simpa using (T.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  apply squeeze_zero_norm' _ B
  filter_upwards [Q,self_mem_nhdsWithin] with p P W
  have A:0<p:=W
  have J:=uniform_small_pair g G p H (show |p|≤radius G by rw [abs_of_pos A];exact P.le)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos A]
  apply (div_le_iff₀ A).mpr
  exact J.trans_eq (by ring)

theorem extra_ratio_bound(g G p:ℝ)(H:|g|≤G)(P:0<p)(Q:p≤radius G):
    |pairExtra g p/p|≤(16/3)*g^2*p:=by
  have A:=amp_small_chart H (show |p|≤radius G by rwa [abs_of_pos P])
  have N:0<extraDen g p:=by linarith [extraDen_lb A]
  have J:|extraNum g p|≤g^2*p^2:=by
    unfold extraNum
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have B:=actual_amplitude_small g p
    rw [abs_of_pos P] at B
    have C:amplitude g p^2≤g^2*p^2:=by
      rw [←sq_abs,←sq_abs g,←mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) B _
    exact (mul_le_mul C (abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  change |(4*arctan (extraNum g p/extraDen g p))/p|≤_
  rw [abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4),abs_of_pos P]
  have M:|extraNum g p/extraDen g p|≤(4/3)*g^2*p^2:=by
    rw [abs_div,abs_of_pos N]
    apply (div_le_iff₀ N).mpr
    have E:=mul_le_mul_of_nonneg_left (extraDen_lb A) (show 0≤(4/3)*g^2*p^2 by positivity)
    linarith only [J,E]
  apply (div_le_iff₀ P).mpr
  have S:=mul_le_mul_of_nonneg_left ((Real.abs_arctan_le_abs (x:=extraNum g p/extraDen g p)).trans M) (show 0≤(4:ℝ) by norm_num)
  exact S.trans_eq (by ring)

theorem extra_ratio_limit(g:ℝ):
    Tendsto (fun p=>pairExtra g p/p) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  let G:=|g|+1
  have H:|g|≤G:=by dsimp [G];linarith
  have R:=radius_pos ((abs_nonneg _).trans H)
  have Q:∀ᶠ p:ℝ in 𝓝[>] (0:ℝ),p<radius G:=(gt_mem_nhds R).filter_mono nhdsWithin_le_nhds
  have B:Tendsto (fun p:ℝ=>(16/3)*g^2*p) (𝓝[>] 0) (𝓝 0):=by
    have T:Continuous (fun p:ℝ=>(16/3)*g^2*p):=continuous_const.mul continuous_id
    simpa using (T.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  apply squeeze_zero_norm' _ B
  filter_upwards [Q,self_mem_nhdsWithin] with p P W
  rw [Real.norm_eq_abs]
  exact extra_ratio_bound g G p H W P.le

theorem actual_SL2_phase_ratio(g:ℝ):
    Tendsto (fun p=>anglePairSL2 g p/p) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have A:Tendsto (fun p=>bareAngle g p/p) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa [zero_add,bareAngle,cotRecip,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (bare_zero_jet g).tendsto_slope_zero_right
  have B:=((dressing_ratio_limit g).const_mul 2)
  have D:= (A.sub B).add (extra_ratio_limit g)
  simp only [mul_zero,sub_zero,add_zero] at D
  apply D.congr'
  exact Eventually.of_forall (fun p=>by unfold anglePairSL2 scatteringAngle;ring)

#print axioms actual_SL2_phase_ratio
end AdS5CFT4.Perturbative.BetheFiniteG
