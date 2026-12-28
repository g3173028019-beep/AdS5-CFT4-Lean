import AdS5CFT4.Protected.ShadowStarTriangle
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The power kernels' ultraviolet regularization threshold
is sharp, not merely a sufficient condition of the Feynman
parameter proof. The centered Riesz UV test uses the actual
Euclidean polar measure. The other two centered experiment
insertions remain smooth/nonzero in a small separate ball. -/
noncomputable section
namespace AdS5CFT4.Protected.Shadow
open Real MeasureTheory Set Metric
open AdS5CFT4.Protected.Witten (E)

theorem four_UV_exact(a R:ℝ)(hR:0<R):
    IntegrableOn (distRiesz a (0:E 4)) (ball (0:E 4) R) ↔ a<2:=by
  have H:=integrableOn_fun_norm_addHaar (volume:Measure (E 4)) (f:=fun t=>t^(-2*a)) (r:=R)
  change IntegrableOn (fun x:E 4=>dist x 0 ^(-2*a)) (ball 0 R)↔a<2
  simp_rw [dist_zero_right]
  rw [H,show Module.finrank ℝ (E 4)=4 by simp [E]]
  have J:EqOn (fun y:ℝ=>y^(4-1:ℕ) • y^(-2*a)) (fun y=>y^(3-2*a)) (Ioo 0 R):=by
    intro y hy
    simp only [smul_eq_mul,show 4-1= (3:ℕ) by decide]
    rw [←Real.rpow_natCast,←Real.rpow_add hy.1]
    norm_num [sub_eq_add_neg]
  rw [integrableOn_congr_fun J measurableSet_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h <;> linarith

theorem actual_centered_star_UV(a b c:ℝ)(ha:2≤a)(hb:0≤b)(hc:0≤c)(q r:E 4)(hq:q≠0)(hr:r≠0):
    ¬Integrable (tripleRiesz a b c 0 q r):=by
  intro I
  have Q:0<dist (0:E 4) q:=dist_pos.mpr hq.symm
  have T:0<dist (0:E 4) r:=dist_pos.mpr hr.symm
  let R:=min (dist (0:E 4) q) (dist (0:E 4) r)/2
  have hR:0<R:=div_pos (lt_min Q T) (by norm_num)
  have rQ:R<dist (0:E 4) q:=by unfold R;linarith [min_le_left (dist (0:E 4) q) (dist (0:E 4) r)]
  have rT:R<dist (0:E 4) r:=by unfold R;linarith [min_le_right (dist (0:E 4) q) (dist (0:E 4) r)]
  let C:=(R+dist (0:E 4) q)^(-2*b)*(R+dist (0:E 4) r)^(-2*c)
  have hC:0<C:=by unfold C;positivity
  have B:IntegrableOn (fun y:E 4=>C*distRiesz a 0 y) (ball 0 R):=by
    apply I.integrableOn.mono'
    · unfold distRiesz
      apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have Y:dist y 0<R:=hy
      have Ynq:y≠q:=by intro h;rw [h,dist_comm] at Y;linarith
      have Ynr:y≠r:=by intro h;rw [h,dist_comm] at Y;linarith
      have P:0<dist y q:=dist_pos.mpr Ynq
      have S:0<dist y r:=dist_pos.mpr Ynr
      have B:dist y q≤R+dist 0 q:=by linarith [dist_triangle y 0 q]
      have D:dist y r≤R+dist 0 r:=by linarith [dist_triangle y 0 r]
      have X:=Real.rpow_le_rpow_of_nonpos P B (show -2*b≤0 by linarith)
      have W:=Real.rpow_le_rpow_of_nonpos S D (show -2*c≤0 by linarith)
      unfold tripleRiesz distRiesz
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      unfold C
      calc _ ≤ (dist y q)^(-2*b)*(dist y r)^(-2*c)*(dist y 0)^(-2*a):=by gcongr
           _=_:=by ring
  have J:=B.const_mul C⁻¹
  have K:IntegrableOn (distRiesz a (0:E 4)) (ball 0 R):=by
    simpa only [IntegrableOn,←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul] using J
  exact (not_lt_of_ge ha) ((four_UV_exact a R hR).mp K)
#print axioms four_UV_exact
#print axioms actual_centered_star_UV
end AdS5CFT4.Protected.Shadow
