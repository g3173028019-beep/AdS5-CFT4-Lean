import AdS5CFT4.Gauge.CurrentCylinderProjectionJet
/-! Actual gradient-harmonic projection of the mixed tensor. The
same angular flux as the S³ Gegenbauer eigenfunctions is used.
The physical projected Ward relation follows from a smooth
endpoint-zero product, with no unproved termwise differentiation. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Protected.GlobalCylinder (angularFlux zonal literal_flux)
def mixedD(C s θ:ℝ):ℝ:=
    -C*sinh s*(cos θ*D (cosh s) θ-4*sin θ^2)/(8*(D (cosh s) θ)^5)
lemma mixed_first {s:ℝ}(sp:0<s)(C θ:ℝ):
    HasDerivAt (mixed C s) (mixedD C s θ) θ:=by
  obtain ⟨_,_,cp,_⟩:=actual_radial_time sp
  have d:D (cosh s) θ≠0:=(D_pos cp θ).ne'
  have N:=((hasDerivAt_sin θ).const_mul (-C*sinh s)).div
    (((D_first (cosh s) θ).pow 4).const_mul 8)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ d))
  convert N using 1
  · funext t;unfold mixed;simp only [Pi.div_apply,Pi.pow_apply] <;>ring
  · unfold mixedD
    simp only [Pi.pow_apply]
    field_simp [d] <;>ring
lemma mixed_cont {s:ℝ}(sp:0<s)(C:ℝ):Continuous (mixed C s):=by
  obtain ⟨_,_,cp,_⟩:=actual_radial_time sp
  exact (continuous_const.mul continuous_sin).div
    (continuous_const.mul ((continuous_const.sub continuous_cos).pow 4))
      (fun θ=>mul_ne_zero (by norm_num) (pow_ne_zero _ (D_pos cp θ).ne'))

lemma regular_Ward {s:ℝ}(sp:0<s)(C θ:ℝ):
    2*cos θ*mixed C s θ+sin θ*mixedD C s θ=sin θ*sinh s*densityC C (cosh s) θ:=by
  obtain ⟨_,_,cp,_⟩:=actual_radial_time sp
  unfold mixed mixedD densityC
  field_simp [(D_pos cp θ).ne']
  unfold D
  have H:=sin_sq_add_cos_sq θ
  linear_combination (4*C*sin θ)*H

def Wmixed(C s:ℝ)(l:ℕ)(θ:ℝ):ℝ:=S (l+1) θ*sin θ*mixed C s θ
lemma Wmixed_jet {s:ℝ}(sp:0<s)(C:ℝ)(l:ℕ)(θ:ℝ):
    HasDerivAt (Wmixed C s l) (angularFlux l θ*mixed C s θ+sinh s*polarC C l (cosh s) θ) θ:=by
  convert (((S_first (l+1) θ).mul (hasDerivAt_sin θ)).mul (mixed_first sp C θ)) using 1
  · funext t;rfl
  · unfold angularFlux polarC S T
    simp only [Pi.mul_apply]
    have H:=regular_Ward sp C θ
    linear_combination -(sin (((l:ℝ)+1)*θ))*H

lemma angularFlux_cont(l:ℕ):Continuous (angularFlux l):=by unfold angularFlux;fun_prop
def mixedProjection(C s:ℝ)(l:ℕ):ℝ:=
    4*π/((l:ℝ)*(l+2)*(l+1))*(∫θ in (0:ℝ)..π,angularFlux l θ*mixed C s θ)

theorem literal_mixed_measure(C s:ℝ)(l:ℕ):
    mixedProjection C s l=
       4*π/((l:ℝ)*(l+2)*(l+1))*(∫θ in (0:ℝ)..π,sin θ^2*deriv (zonal l) θ*mixed C s θ):=by
  unfold mixedProjection
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le
  intro θ ht
  dsimp only
  rw [literal_flux l (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']

theorem actual_projected_Ward {s:ℝ}(sp:0<s)(C:ℝ)(l:ℕ)(hl:1≤l):
    ((l:ℝ)*(l+2))*mixedProjection C s l= -deriv (fun t=>projection C (cosh t) l) s:=by
  obtain ⟨_,_,cp,_⟩:=actual_radial_time sp
  have P:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
  have F:IntervalIntegrable (fun θ=>angularFlux l θ*mixed C s θ) volume 0 π:=
    ((angularFlux_cont l).mul (mixed_cont sp C)).intervalIntegrable _ _
  have G:IntervalIntegrable (fun θ=>sinh s*polarC C l (cosh s) θ) volume 0 π:=
    ((continuous_const.mul (polarC_cont cp C l))).intervalIntegrable _ _
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun θ _=>Wmixed_jet sp C l θ) (F.add G)
  have A:Wmixed C s l π=0:=by simp [Wmixed,sin_pi]
  have B:Wmixed C s l 0=0:=by simp [Wmixed,sin_zero]
  rw [A,B,sub_self,intervalIntegral.integral_add F G,intervalIntegral.integral_const_mul] at H
  rw [(actual_projected_time sp C l).deriv]
  unfold mixedProjection
  field_simp [P.ne',show (l:ℝ)+1≠0 by positivity,show (l:ℝ)+2≠0 by positivity]
  linear_combination H
#print axioms literal_mixed_measure
#print axioms actual_projected_Ward
end AdS5CFT4.Gauge.CurrentCylinder
