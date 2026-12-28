import AdS5CFT4.Localization.CurvatureNotebookConjugate
import AdS5CFT4.Localization.BoundaryFlavorSinhc
/-! The literal real circle weight of the boundary dressing factor of
Correa--Maldacena--Sever arXiv:1203.1913 Eqs.(16)--(19).
The original crossing-path / boundary CDD prescription is a
physical input, whereas our normalization uses the actual unit-circle
measure and the regular positive hyperbolic sine ratio. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z zinv w z_ne zinv_inv zprod z_cont w_cont)
open CuspLaurent (char char_norm char_shift reflect char_reflect_one)
open CurvatureNotebookBessel (w_periodic w_inversion w_reflect w_conj z_conj)

def sincH(v:ℂ):ℂ:=if v=0 then 1 else Complex.sinh v/v
def logReal(g t:ℝ):ℝ:=Real.log (BoundaryFlavor.sinhc (2*π*g*(w t).re))
def L(g t:ℝ):ℂ:=(logReal g t:ℂ)

lemma sinhc_cont:Continuous BoundaryFlavor.sinhc:=by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases X:x=0
  · subst x
    rw [ContinuousAt,BoundaryFlavor.sinhc_zero]
    exact BoundaryFlavor.sinhc_at_zero
  · have C:ContinuousAt (fun z:ℝ=>Real.sinh z/z) x:=continuous_sinh.continuousAt.div continuousAt_id X
    apply C.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds X] with t T
    simp [BoundaryFlavor.sinhc,T]

lemma sincH_real(v:ℝ):sincH (v:ℂ)=(BoundaryFlavor.sinhc v:ℂ):=by
  by_cases V:v=0
  · simp [V,sincH,BoundaryFlavor.sinhc_zero]
  · simp [sincH,BoundaryFlavor.sinhc,V,←Complex.ofReal_sinh]

lemma z_inversion(t:ℝ):z (-t)=zinv t:=by
  unfold z zinv char
  push_cast
  congr 1
  ring
lemma w_real(t:ℝ):((w t).re:ℂ)=w t:=by
  have H:=w_conj t
  rw [w_inversion] at H
  apply Complex.ext <;> simp
  have E:=congrArg Complex.im H
  simp only [Complex.conj_im] at E
  linarith

lemma z_norm(t:ℝ):‖z t‖=1:=char_norm 1 t
lemma w_norm(t:ℝ):‖w t‖≤2:=by
  unfold w
  exact (norm_add_le _ _).trans (by rw [z_norm];change 1+‖char (-1) t‖≤2;rw [char_norm];norm_num)

lemma L_cont(g:ℝ):Continuous (L g):=by
  unfold L logReal
  have C:Continuous (fun t=>2*π*g*(w t).re):=continuous_const.mul (Complex.continuous_re.comp w_cont)
  exact Complex.continuous_ofReal.comp ((sinhc_cont.comp C).log (fun t=>(BoundaryFlavor.sinhc_pos _).ne'))
lemma L_periodic(g:ℝ):Function.Periodic (L g) 1:=by intro t;unfold L logReal;rw [w_periodic]
lemma L_inversion(g t:ℝ):L g (-t)=L g t:=by unfold L logReal;rw [w_inversion]
lemma L_reflect(g t:ℝ):L g (reflect t)=L g t:=by
  unfold L logReal
  rw [w_reflect,Complex.neg_re,mul_neg,BoundaryFlavor.sinhc_even]
lemma L_real(g t:ℝ):conj (L g t)=L g t:=Complex.conj_ofReal _
lemma log_nonneg(g t:ℝ):0≤logReal g t:=Real.log_nonneg (BoundaryFlavor.sinhc_ge _)
lemma L_bound(g t:ℝ):‖L g t‖≤4*π*|g|:=by
  rw [L,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_nonneg _ _),logReal]
  apply (Real.log_le_log (BoundaryFlavor.sinhc_pos _) (BoundaryFlavor.sinhc_bound _)).trans
  rw [Real.log_exp,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num: (0:ℝ)<2),abs_of_pos Real.pi_pos]
  have W:|(w t).re|≤2:=(Complex.abs_re_le_norm _).trans (w_norm _)
  have P:0≤2*π*|g|:=by positivity
  calc
    2 * π * |g| * |(w t).re|≤2 * π * |g| * 2:=mul_le_mul_of_nonneg_left W P
    _=4*π*|g|:=by ring

theorem original_log(g t:ℝ):Complex.log (sincH (2*π*(g:ℂ)*w t))=L g t:=by
  rw [←w_real t]
  change Complex.log (sincH ((2:ℂ)*(π:ℂ)*(g:ℂ)*((w t).re:ℂ)))=_
  rw [show (2:ℂ)*(π:ℂ)*(g:ℂ)*((w t).re:ℂ)=(↑(2*π*g*(w t).re):ℂ) by push_cast;ring,sincH_real]
  exact (Complex.ofReal_log (BoundaryFlavor.sinhc_pos _).le).symm

#print axioms original_log
#print axioms L_bound
end AdS5CFT4.Localization.BoundaryDressing
