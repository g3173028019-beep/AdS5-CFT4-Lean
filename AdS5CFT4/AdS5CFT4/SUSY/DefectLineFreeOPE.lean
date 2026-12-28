import AdS5CFT4.SUSY.DefectLineFree
import AdS5CFT4.SUSY.DefectLineShortSign
import Mathlib.Analysis.Calculus.LHopital
/-! Actual lowest long coefficient in the leading Gaussian D1
correlator. Subtract the identity and normalized protected B2
contribution (topological F=3 gives squared B2 coupling 2).
The remaining reduced function is compared to the genuine Δ=2
Gauss seed using analytic derivatives/limits, not a truncated fit.
Physical assumptions: selected leading free worldsheet limit,
standard OPE block normalization and the topological selection rule. -/
noncomputable section
open Real Filter Set
open scoped Topology ENNReal
namespace AdS5CFT4.SUSY.DefectLine.SignAudit
open Blocks

theorem B2_squared_of_top{a:ℝ}(E:topo free0 free1 free2 (1/2)=1+a):a=2:=by
 rw [free_top (by norm_num: (1/2:ℝ)≠0) (by norm_num: (1/2:ℝ)≠1)] at E
 linarith

def bTail(x:ℝ):ℝ:=bH x-1-x/2
def freeRem(x:ℝ):ℝ:=freeF x-x-2*shortF x
def long2Real(x:ℝ):ℝ:=(f (x:ℂ)).re

lemma real_disk{x:ℝ}(hx:x∈Ioo (0:ℝ) 1):‖(x:ℂ)‖ₑ<1:=by
 apply ENNReal.coe_lt_coe.mpr
 change ‖(x:ℂ)‖<1
 simpa [Complex.norm_real,abs_of_pos hx.1] using hx.2
lemma bTail0:bTail 0=0:=by simp [bTail,bH0]
lemma tailJet{x:ℝ}(rx:‖(x:ℂ)‖ₑ<1):
 HasDerivAt bTail (bHp x-1/2) x:=by
 have H:=((b_jet rx).sub_const 1).sub ((hasDerivAt_id x).div_const 2)
 convert H using 1
 · rfl
lemma tailSlope_limit:
 Tendsto (fun x:ℝ=>(bHp x-1/2)/(2*x)) (𝓝[>] 0) (𝓝 (3/10)):=by
 have H:HasDerivAt bHp (3/5) 0:=by simpa [bHpp0] using bp_jet (x:=0) (by norm_num)
 have E:=H.tendsto_slope_zero_right
 rw [bHp0] at E
 have K:=E.const_mul (1/2:ℝ)
 norm_num at K
 apply K.congr'
 filter_upwards [self_mem_nhdsWithin] with x hx
 have hp:0<x:=hx
 field_simp [hp.ne']
 <;>ring

theorem bTail_limit:
 Tendsto (fun x:ℝ=>bTail x/x^2) (𝓝[>]0) (𝓝 (3/10)):=by
 have H0:=tailJet (x:=0) (by norm_num)
 have H: Tendsto bTail (𝓝[>]0) (𝓝 0):=by
  have T:Tendsto bTail (𝓝[>] (0:ℝ)) (𝓝 (bTail 0)):=H0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [bTail0] using T
 have Q:Tendsto (fun x:ℝ=>x^2) (𝓝[>]0) (𝓝 0):=by
  have T:ContinuousAt (fun x:ℝ=>x^2) 0:=continuousAt_id.pow 2
  simpa using T.tendsto.mono_left nhdsWithin_le_nhds
 exact HasDerivAt.lhopital_zero_right_on_Ioo (show (0:ℝ)<1 by norm_num)
  (fun x hx=>tailJet (real_disk hx))
  (fun x _=>by simpa using hasDerivAt_pow 2 x)
  (fun x hx=>by have H:0<x:=hx.1;positivity)
  H Q tailSlope_limit

theorem rem_scaled{x:ℝ}(hx:x≠0)(h1:x≠1):
 freeRem x/x^3=2*(bTail x/x^2)-1/(1-x):=by
 unfold freeRem freeF shortF bTail
 field_simp [hx,sub_ne_zero.mpr h1.symm]
 <;>ring
theorem free_long_remainder:
 Tendsto (fun x:ℝ=>freeRem x/x^3) (𝓝[>]0) (𝓝 (-2/5)):=by
 have D:ContinuousAt (fun x:ℝ=>(1:ℝ)-x) 0:=continuousAt_const.sub continuousAt_id
 have H:ContinuousAt (fun x:ℝ=>1/(1-x)) 0:=continuousAt_const.div D (show (1:ℝ)-0≠0 by norm_num)
 have T:Tendsto (fun x:ℝ=>1/(1-x)) (𝓝[>]0) (𝓝 1):=by
  simpa using H.tendsto.mono_left nhdsWithin_le_nhds
 have E:=(bTail_limit.const_mul 2).sub T
 have V:2*(3/10:ℝ)-1= -2/5:=by norm_num
 rw [V] at E
 apply E.congr'
 filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
 exact (rem_scaled hx.1.ne' hx.2.ne).symm

lemma long2_scaled:
 Tendsto (fun x:ℝ=>long2Real x/x^3) (𝓝[>]0) (𝓝 (-1)):=by
 have C:ContinuousAt H 0:=gauss_cont0 3 4 8 (by decide)
 have C':ContinuousAt H ((0:ℝ):ℂ):=by simpa only [Complex.ofReal_zero] using C
 have D0:ContinuousAt (fun x:ℝ=>H (x:ℂ)) 0:=C'.comp Complex.continuous_ofReal.continuousAt
 have D:ContinuousAt (fun x:ℝ=> -(H (x:ℂ)).re) 0:=(Complex.continuous_re.continuousAt.comp D0).neg
 have L:Tendsto (fun x:ℝ=> -(H (x:ℂ)).re) (𝓝[>]0) (𝓝 (-(H ((0:ℝ):ℂ)).re)):=D.tendsto.mono_left nhdsWithin_le_nhds
 have H0:H (0:ℂ)=1:=gauss_normalization _ _ _
 simp only [Complex.ofReal_zero,H0,Complex.one_re] at L
 apply L.congr'
 filter_upwards [self_mem_nhdsWithin] with x hx
 have hp:0<x:=hx
 unfold long2Real f
 rw [Complex.mul_re,Complex.neg_re,Complex.neg_im,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,
  neg_zero,zero_mul,sub_zero]
 field_simp [hp.ne']

/-- The actual ratio of the free long remainder to the normalized
Δ=2 long seed tends to 2/5. This determines its leading squared
OPE coefficient when the usual unique leading long exchange is
used; no higher-twist spectrum or degeneracy resolution is assumed. -/
theorem free_a2:
 Tendsto (fun x:ℝ=>freeRem x/long2Real x) (𝓝[>]0) (𝓝 (2/5)):=by
 have E:=free_long_remainder.div long2_scaled (by norm_num: (-1:ℝ)≠0)
 have V:(-2/5:ℝ)/(-1)=2/5:=by norm_num
 rw [V] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin] with x hx
 exact div_div_div_cancel_right₀ (pow_ne_zero 3 (show 0<x from hx).ne') (freeRem x) (long2Real x)

#print axioms B2_squared_of_top
#print axioms bTail_limit
#print axioms free_a2
end AdS5CFT4.SUSY.DefectLine.SignAudit
