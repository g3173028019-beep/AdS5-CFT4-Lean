import AdS5CFT4.Moduli.SphereChargedCriticalCurve
/-! Exact Hagedorn equation in the positive Boltzmann
coordinates, before any near-Bose asymptotic expansion.
The factor 16 in the critical dilute correction counts
the actual lowest gapped modes, not a fitted coefficient. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Filter Set
open scoped Topology

def aBoltz(b:ℝ):ℝ:=exp (-2*b)
def sBoltz(b χ:ℝ):ℝ:=exp (-2*b*(1-χ))
def tBoltz(b χ:ℝ):ℝ:=exp (-2*b*(1+χ))
def aRoot(χ:ℝ):ℝ:=aBoltz (criticalB χ)
def sRoot(χ:ℝ):ℝ:=sBoltz (criticalB χ) χ
def tRoot(χ:ℝ):ℝ:=tBoltz (criticalB χ) χ

theorem boltzmann_squares(b χ:ℝ):
    exp (-b)^2=aBoltz b ∧
      exp (-b)^2*exp (2*(b*χ))=sBoltz b χ ∧
      exp (-b)^2*exp (-(2*(b*χ)))=tBoltz b χ ∧
      exp (-b)^3*exp (b*χ)=aBoltz b*sqrt (sBoltz b χ) ∧
      exp (-b)^3*exp (-(b*χ))=aBoltz b*sqrt (tBoltz b χ):=by
  have A:exp (-b)^2=aBoltz b:=by unfold aBoltz;rw [←exp_nat_mul];congr 1;norm_num <;>ring
  have S:exp (-b)^2*exp (2*(b*χ))=sBoltz b χ:=by rw [A];unfold aBoltz sBoltz;rw [←exp_add];congr 1;ring
  have T:exp (-b)^2*exp (-(2*(b*χ)))=tBoltz b χ:=by rw [A];unfold aBoltz tBoltz;rw [←exp_add];congr 1;ring
  refine ⟨A,S,T,?_,?_⟩
  · unfold aBoltz sBoltz
    rw [←exp_half,←exp_nat_mul,←exp_add,←exp_add]
    congr 1
    norm_num;ring
  · unfold aBoltz tBoltz
    rw [←exp_half,←exp_nat_mul,←exp_add,←exp_add]
    congr 1
    norm_num;ring

theorem exact_root_equation{b χ:ℝ}(bp:0<b)(E:total b χ=1):
    1-sBoltz b χ=tBoltz b χ+aBoltz b*(sBoltz b χ+tBoltz b χ+7+8*sqrt (sBoltz b χ)+8*sqrt (tBoltz b χ))+
      7*aBoltz b^2-aBoltz b^3:=by
  obtain ⟨A,S,T,F,G⟩:=boltzmann_squares b χ
  have D:1-exp (-b)^2≠0:=(sub_pos.mpr (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr bp)) (by decide:2≠0))).ne'
  have E':(weight2 (b*χ)*exp (-b)^2*(1+exp (-b)^2)+(6*exp (-b)^4-2*exp (-b)^6)+weight1 (b*χ)*4*exp (-b)^3)=(1-exp (-b)^2)^3:=by
    rw [total_formula bp] at E
    unfold totalFormula scalarTrace vectorTrace fermiTrace at E
    field_simp [D] at E
    nlinarith only [E]
  have K:weight2 (b*χ)*exp (-b)^2=4*aBoltz b+sBoltz b χ+tBoltz b χ:=by
    unfold weight2
    rw [←A,←S,←T,show -2*(b*χ)=-(2*(b*χ)) by ring]
    ring
  have J:weight1 (b*χ)*4*exp (-b)^3=8*aBoltz b*sqrt (sBoltz b χ)+8*aBoltz b*sqrt (tBoltz b χ):=by
    unfold weight1
    linear_combination 8*F+8*G
  have A4:exp (-b)^4=(aBoltz b)^2:=by rw [←A];ring
  have A6:exp (-b)^6=(aBoltz b)^3:=by rw [←A];ring
  rw [K,J,A4,A6,A] at E'
  linear_combination -E'

theorem critical_root_equation{χ:ℝ}(H:|χ|<1):
    1-sRoot χ=tRoot χ+aRoot χ*(sRoot χ+tRoot χ+7+8*sqrt (sRoot χ)+8*sqrt (tRoot χ))+7*aRoot χ^2-aRoot χ^3:=by
  exact exact_root_equation (criticalB_spec H).1 (criticalB_spec H).2

#print axioms exact_root_equation
end AdS5CFT4.Moduli.ChargedLetters
