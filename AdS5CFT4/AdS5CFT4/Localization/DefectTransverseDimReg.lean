import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual crossed-rung scalar defect two-point integral, from the
finite straight Wilson line [-L,L] and marked positions 0<τ<L.
The lower strip is not extended before evaluating the finite domains.
Use 0<ε<1, where the original corner singularity is jointly integrable
although the inner endpoint at u=0 alone is singular. -/
noncomputable section
open Real MeasureTheory Filter Set
namespace AdS5CFT4.Localization.DefectTransverseDimReg

def corner(e a b:ℝ):ℝ:=∫u in (0:ℝ)..a,∫v in (0:ℝ)..b,(u+v)^(e-2)
theorem corner_inner {e b u:ℝ}(E:0<e)(E1:e<1)(B:0<b)(U:0<u):
    (∫v in (0:ℝ)..b,(u+v)^(e-2))=((u+b)^(e-1)-u^(e-1))/(e-1):=by
  rw [intervalIntegral.integral_comp_add_left (f:=fun z:ℝ↦z^(e-2)) u,add_zero]
  have H:(0:ℝ)∉ (uIcc u (u+b)):=by rw [uIcc_of_le (by linarith)];intro H;linarith [H.1]
  rw [integral_rpow (Or.inr ⟨by linarith,H⟩)]
  rw [show e-2+1=e-1 by ring]

theorem corner_outer_integrable {e a b:ℝ}(E:0<e)(E1:e<1)(A:0<a)(B:0<b):
    IntervalIntegrable (fun u:ℝ↦∫v in (0:ℝ)..b,(u+v)^(e-2)) volume 0 a:=by
  have D:IntervalIntegrable (fun u:ℝ↦(u+b)^(e-1)) volume 0 a:=by
    apply ContinuousOn.intervalIntegrable
    have H:ContinuousOn (fun u:ℝ↦u+b) (uIcc (0:ℝ) a):=by fun_prop
    exact H.rpow_const (fun u U↦Or.inl (by rw [uIcc_of_le A.le] at U;linarith [U.1] :0<u+b).ne')
  have C:IntervalIntegrable (fun u:ℝ↦u^(e-1)) volume 0 a:=intervalIntegral.intervalIntegrable_rpow' (by linarith)
  apply ((D.sub C).div_const (e-1)).congr_uIoo
  intro u U
  rw [uIoo_of_le A.le] at U
  exact (corner_inner E E1 B U.1).symm

theorem actual_corner {e a b:ℝ}(E:0<e)(E1:e<1)(A:0<a)(B:0<b):
    corner e a b=(a^e+b^e-(a+b)^e)/(e*(1-e)):=by
  unfold corner
  have J:(∫u in (0:ℝ)..a,∫v in (0:ℝ)..b,(u+v)^(e-2))=
      ∫u in (0:ℝ)..a,((u+b)^(e-1)-u^(e-1))/(e-1):=by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u U
    rw [uIoc_of_le A.le] at U
    exact corner_inner E E1 B U.1
  rw [J,intervalIntegral.integral_div]
  have D:IntervalIntegrable (fun u:ℝ↦(u+b)^(e-1)) volume 0 a:=by
    apply ContinuousOn.intervalIntegrable
    have H:ContinuousOn (fun u:ℝ↦u+b) (uIcc (0:ℝ) a):=by fun_prop
    exact H.rpow_const (fun u U↦Or.inl (by rw [uIcc_of_le A.le] at U;linarith [U.1] :0<u+b).ne')
  have C:IntervalIntegrable (fun u:ℝ↦u^(e-1)) volume 0 a:=intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_sub D C,intervalIntegral.integral_comp_add_right (f:=fun z:ℝ↦z^(e-1)) b,zero_add,
    integral_rpow (Or.inl (by linarith : -1<e-1)),integral_rpow (Or.inl (by linarith : -1<e-1)),
    show e-1+1=e by ring,zero_rpow E.ne']
  field_simp [E.ne',(show e-1≠0 by linarith),(show 1-e≠0 by linarith)] <;>ring

def leftRung(e L τ:ℝ):ℝ:=∫x in (-L)..0,∫y in 0..τ,(y-x)^(e-2)
def rightRung(e L τ:ℝ):ℝ:=∫x in 0..τ,∫y in τ..L,(y-x)^(e-2)

theorem left_chart(e L τ:ℝ):leftRung e L τ=corner e L τ:=by
  unfold leftRung corner
  have H:=intervalIntegral.integral_comp_neg (f:=fun x:ℝ↦∫y in (0:ℝ)..τ,(y-x)^(e-2)) (a:=0) (b:=L)
  simpa only [neg_zero,sub_neg_eq_add,add_comm] using H.symm

theorem right_chart(e L τ:ℝ):rightRung e L τ=corner e τ (L-τ):=by
  unfold rightRung corner
  have H:=intervalIntegral.integral_comp_sub_left (f:=fun x:ℝ↦∫y in τ..L,(y-x)^(e-2)) (a:=0) (b:=τ) τ
  simp only [sub_self,sub_zero] at H
  rw [←H]
  apply intervalIntegral.integral_congr;intro u _
  have G:=intervalIntegral.integral_comp_add_right (f:=fun y:ℝ↦(y-(τ-u))^(e-2)) (a:=0) (b:=L-τ) τ
  simp only [zero_add,sub_add_cancel] at G
  change (∫y in τ..L,(y-(τ-u))^(e-2))=(∫v in (0:ℝ)..L-τ,(u+v)^(e-2))
  rw [←G]
  apply intervalIntegral.integral_congr;intro v _
  congr 1;ring

theorem crossed_ladders {e L τ:ℝ}(E:0<e)(E1:e<1)(T:0<τ)(L0:τ<L):
    leftRung e L τ+rightRung e L τ=((L-τ)^e+2*τ^e-(L+τ)^e)/(e*(1-e)):=by
  rw [left_chart,right_chart,actual_corner E E1 (by linarith) T,actual_corner E E1 T (by linarith),
    show τ+(L-τ)=L by ring]
  ring

#print axioms actual_corner
#print axioms crossed_ladders
end AdS5CFT4.Localization.DefectTransverseDimReg
