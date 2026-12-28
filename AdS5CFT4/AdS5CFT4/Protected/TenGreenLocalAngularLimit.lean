import AdS5CFT4.Protected.TenGreenLocalAngularTrig
import AdS5CFT4.Protected.TenGreenLocalLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! The same high KK level in the original angular projector:
at θ=η/(k+2) the actual normalized spherical harmonic has a
finite tangent-space limit. Its multiplicity matches the ordinary
five-dimensional shell momentum measure after the radial scale. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open AdS5CFT4.Moduli.Multipoles Real Filter Set Asymptotics
open scoped Topology

def normalizedZ(k:ℕ)(θ:ℝ):ℂ:=gegen k (Real.cos θ:ℂ) 1/gegen k (1:ℂ) 1
def S(η h:ℝ):ℝ:=Real.sin (η*h)/h
def flatAngle(η:ℝ):ℝ:=3*(Real.sin η-η*Real.cos η)/η^3
def angularScaled(η h:ℝ):ℝ:=
 3*(Real.sin η*Real.cos (η*h)-Real.cos η*S η h)/((1-h^2)*S η h^3)

lemma sinRatio:Tendsto (fun t:ℝ=>Real.sin t/t) (𝓝[>] 0) (𝓝 1):=by
 have H:Real.sin ~[𝓝[>] (0:ℝ)] id:=Real.isEquivalent_sin.mono nhdsWithin_le_nhds
 have nz:∀ᶠ t:ℝ in 𝓝[>] 0,id t≠0:=by
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (show 0<x from hx).ne'
 exact (isEquivalent_iff_tendsto_one nz).mp H

lemma S_lead{η:ℝ}(hη:0<η):Tendsto (S η) (𝓝[>] 0) (𝓝 η):=by
 have T:=(sinRatio.comp (scale_zero_right hη)).const_mul η
 rw [mul_one] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 unfold S
 simp only [Function.comp_apply]
 field_simp [hη.ne',(show 0<h from hh).ne']

theorem local_angle_limit{η:ℝ}(hη:0<η):
 Tendsto (angularScaled η) (𝓝[>] 0) (𝓝 (flatAngle η)):=by
 have hzero:Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have C: Tendsto (fun h:ℝ=>Real.cos (η*h)) (𝓝[>] 0) (𝓝 1):=by
   have T:=Real.continuous_cos.continuousAt.tendsto.comp (hzero.const_mul η)
   simpa [Function.comp_def] using T
 have T:=((C.const_mul (Real.sin η)).sub ((S_lead hη).const_mul (Real.cos η))).const_mul 3
 have Q:0< (1-0^2:ℝ)*η^3:=by norm_num;positivity
 have E:=T.div ((tendsto_const_nhds.sub (hzero.pow 2)).mul ((S_lead hη).pow 3)) Q.ne'
 unfold angularScaled flatAngle
 convert E using 2 <;>ring

theorem actual_normalized_angle(k:ℕ){η:ℝ}
 (h:Real.sin (η*invCharge k)≠0):
 normalizedZ k (η*invCharge k)=(angularScaled η (invCharge k):ℂ):=by
 have N:0<(k:ℝ)+2:=by positivity
 have E:((k:ℝ)+2)*(η*invCharge k)=η:=by unfold invCharge;field_simp [N.ne']
 rw [normalizedZ,actual_trig k h,E,gegen_diag]
 unfold angularScaled S invCharge
 have A:(Real.sin (η*((k:ℝ)+2)⁻¹):ℂ)≠0:=Complex.ofReal_ne_zero.mpr h
 simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.ofReal_natCast,Complex.ofReal_one]
 have K1:(k:ℂ)+1≠0:=by exact_mod_cast (show (k:ℝ)+1≠0 by positivity)
 have K2:(k:ℂ)+2≠0:=by exact_mod_cast N.ne'
 have K3:(k:ℂ)+3≠0:=by exact_mod_cast (show (k:ℝ)+3≠0 by positivity)
 have K4:1-((k:ℂ)+2)⁻¹^2=((k:ℂ)+1)*((k:ℂ)+3)/((k:ℂ)+2)^2:=by
   field_simp [K2];ring
 rw [K4]
 field_simp [K1,K2,K3,A] <;>ring

theorem actual_KK_angular{η:ℝ}(hη:0<η):
 Tendsto (fun k:ℕ=>normalizedZ k (η*invCharge k)) atTop (𝓝 (flatAngle η:ℂ)):=by
 have T:=(Complex.continuous_ofReal.tendsto (flatAngle η)).comp ((local_angle_limit hη).comp inv_charge_limit)
 have Q:∀ᶠ k:ℕ in atTop,η*invCharge k<π:=
   (((scale_zero_right hη).comp inv_charge_limit).mono_right nhdsWithin_le_nhds).eventually
    (Iio_mem_nhds pi_pos)
 apply T.congr'
 filter_upwards [Q] with k hk
 have pos:0<η*invCharge k:=mul_pos hη (inv_pos.mpr (by positivity))
 exact (actual_normalized_angle k (sin_pos_of_pos_of_lt_pi pos hk).ne').symm

#print axioms actual_normalized_angle
#print axioms actual_KK_angular
end AdS5CFT4.Protected.TenGreen.Local
