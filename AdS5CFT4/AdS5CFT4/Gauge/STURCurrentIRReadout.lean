import AdS5CFT4.Gauge.STURCurrentIRWaves
import Mathlib.Analysis.SpecialFunctions.Exp
/-! The normalizable coefficients of the selected unit-source
AdS2 waves are actual boundary limits; do not differentiate a
formal series. Complex exponential's checked little-o estimate
controls the cubic term, fixing the mass-two normalization and
its independent ω³ flux. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentIR
open Real Complex Filter Set Finset
open scoped Topology

theorem massless_response (s:ℂ):
    Tendsto (fun x:ℝ=>(F0 s x-1)/(x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (-s)):=by
  have E:HasDerivAt (F0 s) (-s) 0:=by simpa [D0,F0] using F0_jet s 0
  have J:=E.tendsto_slope_zero_right
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
  simp [F0,smul_eq_mul,Complex.real_smul,div_eq_mul_inv] <;>ring

theorem cexp_cubic (s:ℂ):
    Tendsto (fun x:ℝ=>(F0 s x-(1-s*(x:ℂ)+s^2*(x:ℂ)^2/2-s^3*(x:ℂ)^3/6))/(x:ℂ)^3)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  by_cases S:s=0
  · subst s; simp [F0]
  have T:Tendsto (fun x:ℝ=>-s*(x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=((Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).const_mul (-s)
    simpa using E
  have H:=(Complex.exp_sub_sum_range_succ_isLittleO_pow 3).tendsto_div_nhds_zero.comp T
  have P(z:ℂ):(∑i∈Finset.range 4,z^i/(i.factorial:ℂ))=1+z+z^2/2+z^3/6:=by
    norm_num [Finset.sum_range_succ] <;>ring
  simp_rw [P] at H
  have L:=H.mul_const ((-s)^3)
  simp only [zero_mul] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
  simp only [Function.comp_apply]
  unfold F0
  field_simp [Complex.ofReal_ne_zero.mpr xp.ne',S] <;>ring

theorem massive_response (s:ℂ):
    Tendsto (fun x:ℝ=>(F2 s x-(x:ℂ)⁻¹+s^2*(x:ℂ)/2)/(x:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (s^3/3)):=by
  have T:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have A:=((T.const_mul s).const_add 1).mul (cexp_cubic s)
  have E:=(A.add_const (s^3/3)).sub (T.const_mul (s^4/6))
  simp only [mul_zero,add_zero,one_mul,zero_add,sub_zero] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
  unfold F2
  field_simp [Complex.ofReal_ne_zero.mpr xp.ne'] <;>ring

/-- Standard retarded choice s=-iω converts the exactly read
normalizable coefficients into physical IR symplectic weights
(2Δ−1)Im(response); they agree with the independent inward flux. -/
theorem retarded_coefficients (ω:ℝ):
    (-(-Complex.I*(ω:ℂ))).im=ω ∧
    (3*(((-Complex.I*(ω:ℂ))^3)/3)).im=ω^3:=by
  constructor <;>simp [Complex.mul_im,Complex.mul_re,pow_succ] <;>ring

#print axioms massless_response
#print axioms massive_response
#print axioms retarded_coefficients
end AdS5CFT4.Gauge.STURCurrentIR
