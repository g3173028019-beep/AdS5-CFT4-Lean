import AdS5CFT4.Gauge.STUSumRuleExactFGReadout
/-! Exact (not merely polynomial) STU FG metric binding:
new depth coordinate is ζ²=uFG. Time/spatial factors in this
coordinate are actual original static pullbacks and radial
coefficient is exactly 1/[4(uFG)²]. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
theorem actual_G_square {Q:Charge}{M u:ℝ}(hp:0<Harm Q u)(dp:0<discOld Q M u):
    (G Q M u)^2=(Harm Q u)^(1/3:ℝ)/discOld Q M u:=by
  unfold G
  rw [mul_pow]
  have E:((Harm Q u)^(1/6:ℝ))^2=(Harm Q u)^(1/3:ℝ):=by
    rw [←rpow_two,←rpow_mul hp.le];congr 1 <;>ring
  have D:((discOld Q M u)^(-1/2:ℝ))^2=(discOld Q M u)⁻¹:=by
    rw [←rpow_two,←rpow_mul dp.le,show (-1/2:ℝ)*2= -1 by ring,rpow_neg_one]
  rw [E,D,div_eq_mul_inv]
  exact (div_eq_mul_inv _ _).symm
theorem actual_exact_static_bind {Q:Charge}{M z:ℝ}(zp:0<z)(qp:∀i,0≤Q i)
    (dp:0<discOld Q M (z^2)):
    coordFG Q M (z^2)*xEF Q 1 z⁻¹=exactSpace Q M (z^2)∧
    coordFG Q M (z^2)*fEF Q M 1 z⁻¹=exactTime Q M (z^2)∧
    (cEF Q z⁻¹)^2/fEF Q M 1 z⁻¹/(4*z^6)=(G Q M (z^2))^2/(4*(z^2)^2):=by
  have H:=actual_static_components (M:=M) zp qp
  have E:z^4=(z^2)^2:=by ring
  rw [E] at H
  unfold exactSpace exactTime coordFG
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm (z^2) (scaleFG Q M (z^2)),mul_assoc,H.1]
  · rw [mul_comm (z^2) (scaleFG Q M (z^2)),mul_assoc,H.2.1]
    unfold discOld
    ring
  · rw [actual_G_square (actual_Harm_pos zp qp) dp]
    unfold discOld
    have J:=H.2.2
    by_cases F:fEF Q M 1 z⁻¹=0
    · have N:0<(Harm Q (z^2)-M*(z^2)^2)*(Harm Q (z^2))^(-2/3:ℝ):=mul_pos dp (rpow_pos_of_pos (actual_Harm_pos zp qp) _)
      rw [F,mul_zero] at H
      exact (ne_of_gt N) H.2.1.symm |>.elim
    · have D:(Harm Q (z^2)-M*(z^2)^2)≠0:=dp.ne'
      field_simp [zp.ne',F,D] at J ⊢
      linear_combination J
#print axioms actual_exact_static_bind
end AdS5CFT4.Gauge.STUSumRule
