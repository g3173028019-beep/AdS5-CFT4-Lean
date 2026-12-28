import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The actual root and discriminant of the AdS4-sliced Einstein-dilaton
first integral. Use y=e^{-2A}, a=c²/24. The subcritical branch
turns at the smaller positive root; the critical double root and
supercritical obstruction are exact and not numerical estimates.
The fourth-degree polynomial is factored globally at criticality. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus
open Set Real
def firstIntegral(a y:ℝ):ℝ:=1-y+a*y^4
def critical:ℝ:=27/256
def rootParam(y:ℝ):ℝ:=(y-1)/y^4
lemma rootParam_derivative {y:ℝ}(hy:0<y):
    HasDerivAt rootParam ((4-3*y)/y^5) y:=by
  unfold rootParam
  convert ((hasDerivAt_id' y).sub_const 1).fun_div (hasDerivAt_pow 4 y) (pow_ne_zero _ hy.ne') using 1
  norm_num
  field_simp [hy.ne']
  ring
lemma rootParam_cont:ContinuousOn rootParam (Icc (1:ℝ) (4/3)):=by
  intro y hy
  unfold rootParam
  apply ContinuousAt.continuousWithinAt
  have hy':y≠0:=by linarith [hy.1]
  fun_prop (disch:=exact pow_ne_zero _ hy')
lemma rootParam_mono:StrictMonoOn rootParam (Icc (1:ℝ) (4/3)):=by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) rootParam_cont
  intro y hy
  rw [interior_Icc] at hy
  have hy':0<y:=by linarith [hy.1]
  rw [(rootParam_derivative hy').deriv]
  exact div_pos (by linarith [hy.2]) (pow_pos hy' _)
lemma rootParam_lower:rootParam 1=0:=by norm_num [rootParam]
lemma rootParam_upper:rootParam (4/3)=critical:=by norm_num [rootParam,critical]
theorem unique_subcritical {a:ℝ}(h0:0≤a)(h1:a<critical):
    ∃!y:ℝ,1≤y∧y<4/3∧firstIntegral a y=0:=by
  obtain ⟨y,hy,he⟩:=intermediate_value_Icc
    (show (1:ℝ)≤4/3 by norm_num) rootParam_cont
    (show a∈Icc (rootParam 1) (rootParam (4/3)) by rw [rootParam_lower,rootParam_upper];exact ⟨h0,h1.le⟩)
  have hy':y<4/3:=by
    apply lt_of_le_of_ne hy.2
    intro e;rw [e,rootParam_upper] at he
    linarith
  have hy0:0<y:=by linarith [hy.1]
  have R:firstIntegral a y=0:=by
    unfold rootParam at he
    field_simp [hy0.ne'] at he
    unfold firstIntegral
    linear_combination -he
  refine ⟨y,⟨hy.1,hy',R⟩,?_⟩
  intro v hv
  have hv0:0<v:=by linarith [hv.1]
  have V:rootParam v=a:=by
    unfold rootParam
    apply (div_eq_iff (pow_ne_zero _ hv0.ne')).2
    unfold firstIntegral at hv
    linarith [hv.2.2]
  exact rootParam_mono.injOn ⟨hv.1,hv.2.1.le⟩ hy (V.trans he.symm)
theorem critical_factor (y:ℝ):
    firstIntegral critical y=(3*y-4)^2*(3*y^2+8*y+16)/256:=by
  unfold firstIntegral critical;ring
theorem critical_iff {y:ℝ}(hy:0<y):firstIntegral critical y=0↔y=4/3:=by
  rw [critical_factor]
  have H:0<3*y^2+8*y+16:=by positivity
  constructor
  · intro e
    have E:= (div_eq_zero_iff).mp e
    rcases E with E|E
    · rcases mul_eq_zero.mp E with j|j
      · have J:=eq_zero_of_pow_eq_zero j
        linarith
      · exact False.elim (H.ne' j)
    · norm_num at E
  · intro e;rw [e];norm_num
theorem supercritical_no_turn {a y:ℝ}(ha:critical<a)(hy:0<y):
    0<firstIntegral a y:=by
  rw [show firstIntegral a y=firstIntegral critical y+(a-critical)*y^4 by unfold firstIntegral;ring,critical_factor]
  positivity
def quotient(y0 y:ℝ):ℝ:=1-rootParam y0*(y0^3+y0^2*y+y0*y^2+y^3)
lemma factor_for_root {y0:ℝ}(h:0<y0)(y:ℝ):
    firstIntegral (rootParam y0) y=(y0-y)*quotient y0 y:=by
  unfold firstIntegral quotient rootParam
  field_simp [h.ne'];ring
lemma quotient_at_turn {y0:ℝ}(h:0<y0):quotient y0 y0=(4-3*y0)/y0:=by
  unfold quotient rootParam
  field_simp [h.ne'];ring
theorem regular_quotient {y0 y:ℝ}(H:1≤y0)(H':y0<4/3)(h:0≤y)(hy:y≤y0):
    0<quotient y0 y∧quotient y0 y≤1:=by
  have hy0:0<y0:=by linarith
  have A:0≤rootParam y0:=div_nonneg (by linarith) (by positivity)
  have M:y0^3+y0^2*y+y0*y^2+y^3≤4*y0^3:=by
    have E:y^2≤y0^2:=pow_le_pow_left₀ h hy 2
    have F:y^3≤y0^3:=pow_le_pow_left₀ h hy 3
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg y0),mul_le_mul_of_nonneg_left E hy0.le]
  have Z:rootParam y0*(y0^3+y0^2*y+y0*y^2+y^3)≤rootParam y0*(4*y0^3):=mul_le_mul_of_nonneg_left M A
  have P:0<quotient y0 y0:=by rw [quotient_at_turn hy0];exact div_pos (by linarith) hy0
  unfold quotient at *
  constructor
  · nlinarith
  · exact sub_le_self _ (mul_nonneg A (by positivity))
theorem before_turn_positive {y0 y:ℝ}(H:1≤y0)(H':y0<4/3)(h:0≤y)(hy:y<y0):
    0<firstIntegral (rootParam y0) y:=by
  rw [factor_for_root (show 0<y0 by linarith) y]
  exact mul_pos (sub_pos.mpr hy) (regular_quotient H H' h hy.le).1
#print axioms unique_subcritical
#print axioms critical_iff
#print axioms supercritical_no_turn
#print axioms regular_quotient
end AdS5CFT4.Protected.DilatonJanus
