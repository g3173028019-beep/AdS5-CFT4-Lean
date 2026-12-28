import AdS5CFT4.SUSY.DefectLineLongSign
import AdS5CFT4.SUSY.DefectLineWardSolve
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Harmonics and normalization of the short defect block. -/
noncomputable section
open Real Filter
open scoped Topology ENNReal
namespace AdS5CFT4.SUSY.DefectLine.SignAudit
open Blocks FormalMultilinearSeries

def bp:=gauss 1 2 4
def bH(x:ℝ):ℝ:=(bp.sum (x:ℂ)).re
def bHp(x:ℝ):ℝ:=((slope bp).sum (x:ℂ)).re
def bHpp(x:ℝ):ℝ:=((slope (slope bp)).sum (x:ℂ)).re
lemma bRad:1≤bp.radius:=gauss_radius _ _ _ (regN 4 (by decide))
lemma bPos0:‖(0:ℂ)‖ₑ<bp.radius:=by simpa only [enorm_zero] using zero_lt_one.trans_le bRad
lemma sum_at_zero(p:ScalarSeries)(h:‖(0:ℂ)‖ₑ<p.radius):p.sum 0=p.coeff 0:=by
 rw [←(powers p h).tsum_eq,tsum_eq_single 0 (fun n hn=>by simp [hn]),pow_zero,one_mul]
lemma bCoeff0:bp.coeff 0=1:=by
 rw [←sum_at_zero bp bPos0]
 exact gauss_normalization _ _ _
lemma bCoeff1:bp.coeff 1=1/2:=by
 have E:=gauss_step 1 2 4 (regN 4 (by decide)) 0
 change ((0:ℂ)+1)*(4+(0:ℂ))*bp.coeff (0+1)=(1+(0:ℂ))*(2+(0:ℂ))*bp.coeff 0 at E
 rw [bCoeff0] at E
 norm_num at E
 linear_combination E/4
lemma bCoeff2:bp.coeff 2=3/10:=by
 have E:=gauss_step 1 2 4 (regN 4 (by decide)) 1
 change ((1:ℂ)+1)*(4+(1:ℂ))*bp.coeff (1+1)=(1+(1:ℂ))*(2+(1:ℂ))*bp.coeff 1 at E
 rw [bCoeff1] at E
 norm_num at E
 linear_combination E/10
lemma bH0:bH 0=1:=by simp [bH,bp,gauss_normalization]
lemma bHp0:bHp 0=1/2:=by
 unfold bHp
 rw [Complex.ofReal_zero,sum_at_zero _ (bPos0.trans_le (slope_radius _)),slope_coeff,bCoeff1]
 norm_num [Complex.div_re]
lemma bHpp0:bHpp 0=3/5:=by
 unfold bHpp
 rw [Complex.ofReal_zero,sum_at_zero _ ((bPos0.trans_le (slope_radius _)).trans_le (slope_radius _)),
    slope_coeff,slope_coeff,bCoeff2]
 norm_num [Complex.mul_re,Complex.div_re]
theorem b_jet{x:ℝ}(rx:‖(x:ℂ)‖ₑ<1):HasDerivAt bH (bHp x) x:=
 (slope_deriv bp (rx.trans_le bRad)).real_of_complex
theorem bp_jet{x:ℝ}(rx:‖(x:ℂ)‖ₑ<1):HasDerivAt bHp (bHpp x) x:=
 (slope_deriv (slope bp) ((rx.trans_le bRad).trans_le (slope_radius _))).real_of_complex
def shortF(x:ℝ):ℝ:=x*(1-bH x)
def shortR20(x:ℝ):ℝ:= -out1 shortF x-out2 1 shortF x/2
def shortN(x:ℝ):ℝ:=(1-x/2)*bHp x-bH x/2
theorem short_jet{x:ℝ}(rx:‖(x:ℂ)‖ₑ<1):
 HasDerivAt shortF (1-bH x-x*bHp x) x:=by
 have H:=(hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (b_jet rx))
 convert H using 1
 · rfl
 · simp [id_eq];ring
theorem short_factor{x:ℝ}(rx:‖(x:ℂ)‖ₑ<1):
 shortR20 x=x^2*shortN x:=by
 unfold shortR20 out1 out2
 rw [(short_jet rx).deriv]
 unfold shortF shortN
 ring
lemma shortN0:shortN 0=0:=by rw [shortN,bH0,bHp0];norm_num
theorem shortN_jet:HasDerivAt shortN (1/10) 0:=by
 have R:‖((0:ℝ):ℂ)‖ₑ<1:=by norm_num
 have T:HasDerivAt (fun x:ℝ=>1-x/2) (-1/2) 0:=by
  convert (hasDerivAt_const 0 (1:ℝ)).sub ((hasDerivAt_id 0).div_const 2) using 1
  · rfl
  · norm_num
 have H:=(T.mul (bp_jet R)).sub ((b_jet R).div_const 2)
 convert H using 1
 · rfl
 · rw [bHp0,bHpp0]
   norm_num

theorem short_B20_positive_leading:
 Tendsto (fun x:ℝ=>shortR20 x/x^3) (𝓝[>]0) (𝓝 (1/10)):=by
 have H:=shortN_jet.tendsto_slope_zero_right
 rw [shortN0] at H
 apply H.congr'
 filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
 have rx:‖(x:ℂ)‖ₑ<1:=by apply ENNReal.coe_lt_coe.mpr;change ‖(x:ℂ)‖<1;simpa [Complex.norm_real,abs_of_pos hx.1] using hx.2
 rw [short_factor rx]
 simp only [zero_add,sub_zero,smul_eq_mul]
 field_simp [hx.1.ne']

#print axioms shortN_jet
#print axioms short_B20_positive_leading
end AdS5CFT4.SUSY.DefectLine.SignAudit
