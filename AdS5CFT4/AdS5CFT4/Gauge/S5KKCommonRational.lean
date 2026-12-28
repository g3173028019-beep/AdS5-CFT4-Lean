import AdS5CFT4.Gauge.S5KKCommonPrimary
import AdS5CFT4.Gauge.RP5KKPrimaryRational
/-! Complete S5 simultaneous common energy rational trace, same
physical field/descendant cutoff as the historical analytic
candidate, now tied to actual convergent HasSum. -/
noncomputable section
namespace AdS5CFT4.Gauge.S5KKCommon
open Real AdS5CFT4.Moduli.KKWeyl
open AdS5CFT4.Gauge.RP5KK (mom_explicit)
def polyU(y:ℝ):ℝ:=3*y^6+24*y^5+81*y^4+144*y^3+146*y^2+80*y+20
def polyV(y:ℝ):ℝ:=(y+2)*(6*y^7+36*y^6+90*y^5+108*y^4+56*y^3-12*y^2-25*y-10)
theorem body_poly {y:ℝ}(hy:0<y)(hy1:y<1):
    bodySum y*(1-y^2)^5=y^4*(1-y)^8*polyU y:=by
  have H:=pow_lt_one₀ hy.le hy1 (by norm_num:2≠0)
  have E:=mom_explicit H
  unfold bodySum sumA pBody
  norm_num
  rw [(primary_two y).1,(primary_three y).1,E.1,E.2.1,E.2.2.1,E.2.2.2.1,E.2.2.2.2.1]
  unfold A0 A1 A2 A3 A4 polyU
  field_simp [(sub_pos.mpr H).ne']
  ring
theorem energy_poly {y:ℝ}(hy:0<y)(hy1:y<1):
    energySum y*(1-y^2)^6= -4*y^4*(1-y)^8*polyV y:=by
  have H:=pow_lt_one₀ hy.le hy1 (by norm_num:2≠0)
  have E:=mom_explicit H
  unfold energySum sumB pEnergy
  norm_num
  rw [(primary_two y).2,(primary_three y).2,E.1,E.2.1,E.2.2.1,E.2.2.2.1,E.2.2.2.2.1,E.2.2.2.2.2]
  unfold B0 B1 B2 B3 B4 B5 polyV
  field_simp [(sub_pos.mpr H).ne']
  ring
theorem primary_closed {y:ℝ}(hy:0<y)(hy1:y<1):
    bodySum y=y^4*(1-y)^3*polyU y/(1+y)^5 ∧
    energySum y= -4*y^4*(1-y)^2*polyV y/(1+y)^6:=by
  have H:1-y^2≠0:=(sub_pos.mpr (pow_lt_one₀ hy.le hy1 (by norm_num:2≠0))).ne'
  have E:1-y^2=(1-y)*(1+y):=by ring
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero _ H)
    rw [body_poly hy hy1,E]
    field_simp [show 1+y≠0 by positivity] <;>ring
  · apply mul_right_cancel₀ (pow_ne_zero _ H)
    rw [energy_poly hy hy1,E]
    field_simp [show 1+y≠0 by positivity] <;>ring
def polyW(y:ℝ):ℝ:=20*y^4+60*y^3+89*y^2+60*y+20
theorem actualW(y:ℝ):polyW y=2*y^2*polyU y-polyV y:=by
  unfold polyW polyU polyV;ring
def denom(y:ℝ):ℝ:=(1+y)^10
theorem energy_closed {y:ℝ}(hy:0<y)(hy1:y<1):
    totalEnergy y=y^4*polyW y/((1-y)^2*denom y):=by
  have A:=primary_closed hy hy1
  rw [actual_total_sum hy hy1,A.1,A.2,actualW]
  rw [show 1-y^2=(1-y)*(1+y) by ring]
  unfold denom
  field_simp [(sub_pos.mpr hy1).ne',show 1+y≠0 by positivity] <;>ring
def pole:ℝ:=249/1024
def remPoly(y:ℝ):ℝ:=-y*(249*y^8+2988*y^7+16932*y^6+40276*y^5+54470*y^4+
  40276*y^3+16932*y^2+2988*y+249)/1024
theorem exact_division(y:ℝ):
    y^4*polyW y=pole*y*denom y+(1-y)^2*remPoly y:=by
  unfold polyW pole denom remPoly;ring
theorem energy_remainder {y:ℝ}(hy:0<y)(hy1:y<1):
    totalEnergy y-pole*y/(1-y)^2=remPoly y/denom y:=by
  rw [energy_closed hy hy1,exact_division]
  have G:denom y≠0:=by unfold denom;positivity
  field_simp [(sub_pos.mpr hy1).ne',G] <;>ring
theorem remainder_at_one:remPoly 1/denom 1= -685/4096:=by norm_num [remPoly,denom]
#print axioms body_poly
#print axioms energy_poly
#print axioms energy_closed
#print axioms energy_remainder
end AdS5CFT4.Gauge.S5KKCommon
