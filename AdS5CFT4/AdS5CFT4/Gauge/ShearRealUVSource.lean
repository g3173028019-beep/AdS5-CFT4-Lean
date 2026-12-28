import AdS5CFT4.Gauge.ShearRealJostKernel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # True d=4 stress UV data and the resonant logarithm
In geometric inverse radius s the actual tensor equation is
φ''+(f'/f−3/s)φ'+ω²φ/f²=0. Its source polynomial is
1+(ω²/4)s²−(ω⁴/16)s⁴log(s).  The logarithm is subtracted before
solving the bounded remainder; the finite s⁴ coefficient stays free. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Real Set
def alpha (ω:ℝ):ℝ:=ω^2/4
def beta (ω:ℝ):ℝ:= -ω^4/16
def rlog (s:ℝ):ℝ:=s*Real.log s
def source (ω s:ℝ):ℝ:=1+alpha ω*s^2+beta ω*(s^3*rlog s)
def sourceD (ω s:ℝ):ℝ:=2*alpha ω*s+beta ω*(s^2*(4*rlog s+s))
def sourceDD (ω s:ℝ):ℝ:=2*alpha ω+beta ω*s*(12*rlog s+7*s)
theorem rlog_cont:Continuous rlog:=Real.continuous_mul_log
theorem rlog_d {s:ℝ} (h:0<s):HasDerivAt rlog (Real.log s+1) s:=by
  apply ((hasDerivAt_id' s).mul (Real.hasDerivAt_log h.ne')).congr_deriv
  field_simp [h.ne'] <;>ring
theorem source_cont (ω:ℝ):Continuous (source ω):=
  (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).add (continuous_const.mul ((continuous_id.pow 3).mul rlog_cont))
theorem sourceD_cont (ω:ℝ):Continuous (sourceD ω):=
  (continuous_const.mul continuous_id).add (continuous_const.mul ((continuous_id.pow 2).mul ((continuous_const.mul rlog_cont).add continuous_id)))
theorem source_d (ω:ℝ) {s:ℝ} (h:0<s):HasDerivAt (source ω) (sourceD ω s) s:=by
  have x:=hasDerivAt_id' s
  unfold source
  apply ((((x.pow 2).const_mul (alpha ω)).const_add 1).add (((x.pow 3).mul (rlog_d h)).const_mul (beta ω))).congr_deriv
  unfold sourceD rlog;simp only [Pi.pow_apply];norm_num <;>ring
theorem sourceDD_d (ω:ℝ) {s:ℝ} (h:0<s):HasDerivAt (sourceD ω) (sourceDD ω s) s:=by
  have x:=hasDerivAt_id' s
  unfold sourceD
  apply (((x.const_mul (2*alpha ω))).add (((x.pow 2).mul (((rlog_d h).const_mul 4).add x)).const_mul (beta ω))).congr_deriv
  unfold sourceDD rlog;simp only [Pi.pow_apply,Pi.add_apply];norm_num <;>ring
def drift (s:ℝ):ℝ:= -4*s^3/black s
def mass (ω s:ℝ):ℝ:=ω^2/(black s)^2
def regMass (ω s:ℝ):ℝ:= -16*s^2/black s+mass ω s
theorem regMass_eq (ω:ℝ) {s:ℝ} (h:0<s):regMass ω s=4*drift s/s+mass ω s:=by
  unfold regMass drift;field_simp [h.ne'];ring
def residue (ω s:ℝ):ℝ:=ω^2*beta ω*Real.log s
   -4/black s*(2*alpha ω+beta ω*s*(4*rlog s+s))
   +ω^2*(2-s^4)/(black s)^2*source ω s
theorem source_residue (ω:ℝ) {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    sourceDD ω s+(drift s-3/s)*sourceD ω s+mass ω s*source ω s=s^4*residue ω s:=by
  have f:0<black s:=bpos ⟨h.1.le,h.2⟩
  unfold sourceDD drift sourceD mass residue source rlog alpha beta
  field_simp [h.1.ne',f.ne']
  unfold black;ring
theorem source_at_zero (ω:ℝ):source ω 0=1:=by simp [source]
theorem sourceD_at_zero (ω:ℝ):sourceD ω 0=0:=by simp [sourceD]
#print axioms source_residue
#print axioms source_d
#print axioms sourceDD_d
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

