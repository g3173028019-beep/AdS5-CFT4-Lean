import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Localized BPS D5 baryon vertex, not the smeared static
wrapped-sphere or non-BPS hanging string saddle. Source
hep-th/9907022v3 Eqs.2.30–32,2.56–57,2.62, ν=0:
the SO5-invariant spike on 0<θ<π has
r=C (θ−sinθ cosθ)^(1/3)/sinθ, F=d(r cosθ)/dθ.
The genuine D5 Gauss law displacement is measured in stripped
R⁴ units below; the overall N-string tadpole is already checked
in Localization.BaryonVertex. No coincident endpoint regularity
or all non-symmetric solution uniqueness follows. -/
noncomputable section
namespace AdS5CFT4.SUSY.BaryonBPS
open Real
def eta (θ:ℝ):ℝ:=θ-sin θ*cos θ
def Y (C θ:ℝ):ℝ:=C*(eta θ)^(1/3:ℝ)
def radius (C θ:ℝ):ℝ:=Y C θ/sin θ
def slope(C θ:ℝ):ℝ:=radius C θ*(2*sin θ^2/(3*eta θ)-cos θ/sin θ)
def electric(C θ:ℝ):ℝ:=slope C θ*cos θ-radius C θ*sin θ
def height(C θ:ℝ):ℝ:=slope C θ*sin θ+radius C θ*cos θ
def delta(θ:ℝ):ℝ:=sin θ^4
def displacement(θ:ℝ):ℝ:= -3/2*eta θ+sin θ^3*cos θ

lemma eta_pos {θ:ℝ}(hp:0<θ):0<eta θ:=by
 have H:=sin_lt (show 0<2*θ by linarith)
 rw [sin_two_mul] at H
 unfold eta;linarith
lemma sinp {θ:ℝ}(hp:0<θ)(hπ:θ<π):0<sin θ:=sin_pos_of_pos_of_lt_pi hp hπ
lemma eta_jet(θ:ℝ):HasDerivAt eta (2*sin θ^2) θ:=by
 unfold eta
 apply ((hasDerivAt_id θ).sub ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ))).congr_deriv
 nlinarith [sin_sq_add_cos_sq θ]
theorem radius_times_sin(C:ℝ){θ:ℝ}(hp:0<θ)(hπ:θ<π):
 radius C θ*sin θ=Y C θ:=by unfold radius;exact div_mul_cancel₀ _ (sinp hp hπ).ne'
lemma radius_pos {C θ:ℝ}(Cp:0<C)(hp:0<θ)(hπ:θ<π):0<radius C θ:=by
 unfold radius Y
 exact div_pos (mul_pos Cp (rpow_pos_of_pos (eta_pos hp) _)) (sinp hp hπ)

lemma Y_jet(C:ℝ){θ:ℝ}(hp:0<θ):
 HasDerivAt (Y C) (Y C θ*2*sin θ^2/(3*eta θ)) θ:=by
 have H:=((eta_jet θ).rpow_const (p:=1/3) (Or.inl (eta_pos hp).ne')).const_mul C
 change HasDerivAt (fun t:ℝ=>C*(eta t)^(1/3:ℝ)) _ θ
 apply H.congr_deriv
 unfold Y
 rw [rpow_sub_one (eta_pos hp).ne']
 field_simp [(eta_pos hp).ne']
theorem radius_jet(C:ℝ){θ:ℝ}(hp:0<θ)(hπ:θ<π):
 HasDerivAt (radius C) (slope C θ) θ:=by
 unfold radius slope
 apply ((Y_jet C hp).div (hasDerivAt_sin θ) (sinp hp hπ).ne').congr_deriv
 simp only [radius]
 field_simp [(eta_pos hp).ne',(sinp hp hπ).ne']
theorem electric_jet(C:ℝ){θ:ℝ}(hp:0<θ)(hπ:θ<π):
 HasDerivAt (fun t:ℝ=>radius C t*cos t) (electric C θ) θ:=by
 apply ((radius_jet C hp hπ).mul (hasDerivAt_cos θ)).congr_deriv
 unfold electric;ring
theorem height_jet(C:ℝ){θ:ℝ}(hp:0<θ)(hπ:θ<π):
 HasDerivAt (fun t:ℝ=>radius C t*sin t) (height C θ) θ:=by
 exact (radius_jet C hp hπ).mul (hasDerivAt_sin θ)
theorem height_calc(C:ℝ){θ:ℝ}(hp:0<θ)(hπ:θ<π):
 height C θ=2*radius C θ*sin θ^3/(3*eta θ):=by
 unfold height slope
 field_simp [(eta_pos hp).ne',(sinp hp hπ).ne']
 ring
theorem height_pos {C θ:ℝ}(Cp:0<C)(hp:0<θ)(hπ:θ<π):0<height C θ:=by
 rw [height_calc C hp hπ]
 exact div_pos (mul_pos (mul_pos (by norm_num) (radius_pos Cp hp hπ))
  (pow_pos (sinp hp hπ) _)) (mul_pos (by norm_num) (eta_pos hp))
theorem electric_calc(C:ℝ){θ:ℝ}(hp:0<θ)(hπ:θ<π):
 electric C θ=2*radius C θ*sin θ^2*cos θ/(3*eta θ)-radius C θ/sin θ:=by
 unfold electric slope
 field_simp [(eta_pos hp).ne',(sinp hp hπ).ne']
 nlinarith [sin_sq_add_cos_sq θ,
   congrArg (fun x:ℝ=>x*radius C θ*(3*eta θ)) (sin_sq_add_cos_sq θ)]

theorem real_det(C θ:ℝ):radius C θ^2+slope C θ^2-electric C θ^2=height C θ^2:=by
 unfold electric height
 nlinarith [congrArg (fun z:ℝ=>z*(radius C θ^2+slope C θ^2)) (sin_sq_add_cos_sq θ)]
theorem normalized_DBI {C θ:ℝ}(Cp:0<C)(hp:0<θ)(hπ:θ<π):
 sqrt (radius C θ^2+slope C θ^2-electric C θ^2)=height C θ:=by
 rw [real_det,sqrt_sq (height_pos Cp hp hπ).le]
theorem gauss_jet(θ:ℝ):HasDerivAt displacement (-4*delta θ) θ:=by
 unfold displacement delta
 have H1:HasDerivAt (fun t:ℝ=> -3/2*eta t) (-3/2*(2*sin θ^2)) θ:=
   (eta_jet θ).const_mul _
 have H2:=((hasDerivAt_sin θ).pow 3).mul (hasDerivAt_cos θ)
 apply (H1.add H2).congr_deriv
 simp only [Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
 nlinarith [sin_sq_add_cos_sq θ,congrArg (fun x:ℝ=>x*sin θ^2) (sin_sq_add_cos_sq θ)]
/-- Actual electric Legendre displacement on the positive determinant
branch equals the independently integrated Gauss-law function. -/
theorem displacement_match {C θ:ℝ}(Cp:0<C)(hp:0<θ)(hπ:θ<π):
 delta θ*electric C θ/sqrt (radius C θ^2+slope C θ^2-electric C θ^2)=displacement θ:=by
 rw [normalized_DBI Cp hp hπ,div_eq_iff (height_pos Cp hp hπ).ne',electric_calc C hp hπ,height_calc C hp hπ]
 unfold delta displacement
 field_simp [(eta_pos hp).ne',(sinp hp hπ).ne']
 ring
theorem original_slope_BPS {C θ:ℝ}(Cp:0<C)(hp:0<θ)(hπ:θ<π):
 slope C θ/radius C θ=
 (delta θ*sin θ+displacement θ*cos θ)/(delta θ*cos θ-displacement θ*sin θ):=by
 have D:delta θ*cos θ-displacement θ*sin θ=3/2*eta θ*sin θ:=by
  unfold delta displacement;ring
 have Dpos:0<delta θ*cos θ-displacement θ*sin θ:=by
  rw [D]
  exact mul_pos (mul_pos (by norm_num) (eta_pos hp)) (sinp hp hπ)
 have hd:=displacement_match Cp hp hπ
 rw [normalized_DBI Cp hp hπ, div_eq_iff (height_pos Cp hp hπ).ne'] at hd
 apply (div_eq_div_iff (radius_pos Cp hp hπ).ne' Dpos.ne').mpr
 unfold electric height at hd
 linear_combination hd
#print axioms radius_jet
#print axioms normalized_DBI
#print axioms gauss_jet
#print axioms displacement_match
#print axioms original_slope_BPS
end AdS5CFT4.SUSY.BaryonBPS
