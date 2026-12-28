import AdS5CFT4.Gauge.RP5KKPrimary
/-! Exact common-energy generating functions of the projected
primary spectrum. Polynomial coefficients result from summing
the earlier actual KK characters; separately normalized by
(1-y⁴)^5 and (1-y⁴)^6 to keep the algebra bounded. -/
noncomputable section
namespace AdS5CFT4.Gauge.RP5KK
open Real AdS5CFT4.Moduli.KKWeyl
def polyU(y:ℝ):ℝ:=y^16+8*y^15+32*y^14+88*y^13+207*y^12+400*y^11+644*y^10+
    896*y^9+1123*y^8+1192*y^7+1112*y^6+920*y^5+665*y^4+384*y^3+196*y^2+80*y+20
def polyV(y:ℝ):ℝ:=y^20+8*y^19+33*y^18+96*y^17+229*y^16+458*y^15+784*y^14+
    1176*y^13+1526*y^12+1764*y^11+1806*y^10+1626*y^9+1207*y^8+818*y^7+
    432*y^6+140*y^5-25*y^4-40*y^3-47*y^2-30*y-10
theorem mom_explicit {t:ℝ}(ht:t<1):
    mom 0 t=1/(1-t) ∧
    mom 1 t=t/(1-t)^2 ∧
    mom 2 t=t*(1+t)/(1-t)^3 ∧
    mom 3 t=t*(1+4*t+t^2)/(1-t)^4 ∧
    mom 4 t=t*(1+11*t+11*t^2+t^3)/(1-t)^5 ∧
    mom 5 t=t*(1+26*t+66*t^2+26*t^3+t^4)/(1-t)^6:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact mom_closed ht (0:Fin 6) | exact mom_closed ht (1:Fin 6) |
    exact mom_closed ht (2:Fin 6) | exact mom_closed ht (3:Fin 6) |
    exact mom_closed ht (4:Fin 6) | exact mom_closed ht (5:Fin 6)
theorem primary_polyU {y:ℝ}(hy:0<y)(hy1:y<1):
    primarySum y*(1-y^4)^5=y^4*(1-y)^8*polyU y:=by
  have H:=pow_lt_one₀ hy.le hy1 (by norm_num:4≠0)
  have E:=mom_explicit H
  unfold primarySum sumA prim level
  norm_num [Nat.mul_zero]
  rw [(primary_two y).1,E.1,E.2.1,E.2.2.1,E.2.2.2.1,E.2.2.2.2.1]
  unfold A0 A1 A2 A3 A4 polyU
  field_simp [(sub_pos.mpr H).ne']
  ring
theorem primary_polyV {y:ℝ}(hy:0<y)(hy1:y<1):
    primaryESum y*(1-y^4)^6= -8*y^4*(1-y)^8*polyV y:=by
  have H:=pow_lt_one₀ hy.le hy1 (by norm_num:4≠0)
  have E:=mom_explicit H
  unfold primaryESum sumB primE level
  norm_num [Nat.mul_zero]
  rw [(primary_two y).2,E.1,E.2.1,E.2.2.1,E.2.2.2.1,E.2.2.2.2.1,E.2.2.2.2.2]
  unfold B0 B1 B2 B3 B4 B5 polyV
  field_simp [(sub_pos.mpr H).ne']
  ring
theorem primary_closed {y:ℝ}(hy:0<y)(hy1:y<1):
    primarySum y=y^4*(1-y)^3*polyU y/((1+y)^5*(1+y^2)^5) ∧
    primaryESum y= -8*y^4*(1-y)^2*polyV y/((1+y)^6*(1+y^2)^6):=by
  have H:1-y^4≠0:=(sub_pos.mpr (pow_lt_one₀ hy.le hy1 (by norm_num:4≠0))).ne'
  have E:1-y^4=(1-y)*(1+y)*(1+y^2):=by ring
  have A:=primary_polyU hy hy1
  have B:=primary_polyV hy hy1
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero _ H)
    rw [A,E]
    field_simp [show 1+y≠0 by positivity,show 1+y^2≠0 by positivity]
  · apply mul_right_cancel₀ (pow_ne_zero _ H)
    rw [B,E]
    field_simp [show 1+y≠0 by positivity,show 1+y^2≠0 by positivity]
#print axioms primary_polyU
#print axioms primary_polyV
#print axioms primary_closed
end AdS5CFT4.Gauge.RP5KK
