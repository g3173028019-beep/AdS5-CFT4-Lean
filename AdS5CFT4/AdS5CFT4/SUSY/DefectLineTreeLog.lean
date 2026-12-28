import AdS5CFT4.SUSY.DefectLineFreeOPE
import AdS5CFT4.Localization.DefectQuarticOPE
/-! Independent cross-lane dictionary of the actual tree logarithm.
Localization has derived the literal δ12δ34 contact integral with
global L1. The Γ-normalized bosonic singlet leading behavior is
read directly from the independently checked actual long f₂ and
the R projectors. No bootstrap spectrum is assumed here. -/
noncomputable section
open Real Set Filter
open scoped Topology ENNReal
namespace AdS5CFT4.SUSY.DefectLine.SignAudit
open Blocks
open AdS5CFT4.Localization.DefectQuarticDynamicDictionary
open AdS5CFT4.Localization.DefectQuarticOPE
lemma inv_log_limit:Tendsto (fun x:ℝ=>(log x)⁻¹) (𝓝[>] 0) (𝓝 0):=
 tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
theorem tree_log_limit:Tendsto (fun x:ℝ=>2*x^2*closed x/(x^2*log x))
 (𝓝[>] 0) (𝓝 (-2)):=by
 have E:=(actual_OPE_limit.mul inv_log_limit).sub_const (1:ℝ)
 have F:=E.const_mul (2:ℝ)
 norm_num at F
 apply F.congr'
 filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
 have h:log x≠0:=(log_neg hx.1 hx.2).ne
 field_simp [hx.1.ne',h]
 <;>ring
theorem measured_tree_log{L:ℝ}(hL:0<L):
 Tendsto (fun x:ℝ=>L*(tree L x*x^2/(AdS5CFT4.Localization.DefectQuarticDynamicDictionary.norm L)^2)/(x^2*log x)) (𝓝[>] 0) (𝓝 (-2)):=by
 apply tree_log_limit.congr'
 filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
 rw [normalized_tree hL hx.1 hx.2]
 field_simp [hL.ne']
def singletScaled(x:ℂ):ℂ:=H x+x*Hp x-2*x*H x-x^2*Hp x+3*x^2*H x/5+x^3*Hp x/5
lemma R00_factor{x:ℂ}(rx:‖x‖ₑ<1)(hx:x≠0):R00 x=x^2*singletScaled x:=by
 rw [R00,(fjet rx).deriv]
 unfold f singletScaled
 field_simp [hx]
 <;>ring
lemma singlet_cont0:ContinuousAt singletScaled 0:=by
 have A:ContinuousAt H 0:=gauss_cont0 3 4 8 (by decide)
 have E:‖(0:ℂ)‖ₑ<(slope (gauss 3 4 8)).radius:=by
  simpa only [enorm_zero] using zero_lt_one.trans_le (Hrad.trans (slope_radius _))
 have B:ContinuousAt Hp 0:=(slope_deriv (slope (gauss 3 4 8)) E).continuousAt
 unfold singletScaled
 fun_prop (disch:=assumption)
theorem singlet_normalization:
 Tendsto (fun x:ℝ=>(R00 (x:ℂ)).re/x^2) (𝓝[>] 0) (𝓝 1):=by
 have C0:ContinuousAt singletScaled ((0:ℝ):ℂ):=by simpa only [Complex.ofReal_zero] using singlet_cont0
 have D0:ContinuousAt (fun x:ℝ=>singletScaled (x:ℂ)) 0:=C0.comp Complex.continuous_ofReal.continuousAt
 have C:ContinuousAt (fun x:ℝ=>(singletScaled (x:ℂ)).re) 0:=Complex.continuous_re.continuousAt.comp D0
 have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 have h0: (singletScaled 0).re=1:=by simp [singletScaled,H,gauss_normalization]
 simp only [Complex.ofReal_zero,h0] at E
 apply E.congr'
 filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
 rw [R00_factor (real_disk hx) (by exact_mod_cast hx.1.ne')]
 rw [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 field_simp [hx.1.ne']
/-- Actual normalization of the standard SL(2) conformal factor
of the lowest exchange, independent of the reduced superblock. -/
def g2H(x:ℝ):ℝ:=((gauss 2 2 4).sum (x:ℂ)).re
theorem actual_g2H:Tendsto g2H (𝓝[>] 0) (𝓝 1):=by
 have C:=gauss_cont0 2 2 4 (by decide)
 have C0:ContinuousAt (gauss 2 2 4).sum ((0:ℝ):ℂ):=by norm_num [Complex.ofReal_zero] at C ⊢; exact C
 have D0:ContinuousAt (fun x:ℝ=>(gauss 2 2 4).sum (x:ℂ)) 0:=C0.comp Complex.continuous_ofReal.continuousAt
 have D:ContinuousAt g2H 0:=Complex.continuous_re.continuousAt.comp D0
 have E:=D.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 simpa [g2H,gauss_normalization] using E
#print axioms measured_tree_log
#print axioms singlet_normalization
#print axioms actual_g2H
end AdS5CFT4.SUSY.DefectLine.SignAudit
