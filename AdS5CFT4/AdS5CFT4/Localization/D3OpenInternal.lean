import Mathlib
/-! Actual five independent S⁵ normal angular directions of
the pointlike internal position of a Wilson D3. Their great-circle
pullbacks have unit target gradient metric; multiplication by L²
is the actual target-space radius factor. No chosen S⁵ axis mass is
introduced. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.D3Open
abbrev S5V:=Fin 6→ℝ
def sphereDot (v w:S5V):ℝ:=∑i:Fin 6,v i*w i
def axis (j:Fin 5):S5V:=Fin.cases 0 (fun i↦if i=j then 1 else 0)
def greatCircle (j:Fin 5)(a:ℝ):S5V:=Fin.cases (cos a) (fun i↦if i=j then sin a else 0)
def angularTangent(j:Fin 5)(a:ℝ):S5V:=Fin.cases (-sin a) (fun i↦if i=j then cos a else 0)
theorem initial_tangent(j:Fin 5):angularTangent j 0=axis j:=by
  funext i
  cases i using Fin.cases <;>simp [angularTangent,axis]
theorem tangent_gram(i j:Fin 5):sphereDot (axis i) (axis j)=if i=j then 1 else 0:=by
  unfold sphereDot axis
  rw [Fin.sum_univ_succ]
  simp
  by_cases H:i=j
  · subst j
    simp
  · simp [H,Ne.symm H]
theorem greatCircle_unit(j:Fin 5)(a:ℝ):sphereDot (greatCircle j a) (greatCircle j a)=1:=by
  unfold sphereDot greatCircle
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,ite_mul,zero_mul,mul_ite,mul_zero]
  simp_rw [show ∀i:Fin 5,(if i=j then if i=j then sin a*sin a else 0 else 0)=
    (if i=j then sin a*sin a else 0) by intro i;by_cases J:i=j <;>simp [J]]
  have H:(∑i:Fin 5,if i=j then sin a*sin a else 0)=sin a*sin a:=by simp
  rw [H]
  nlinarith [sin_sq_add_cos_sq a]
theorem actual_angle_D(j:Fin 5)(i:Fin 6)(a:ℝ):
    HasDerivAt (fun x↦greatCircle j x i) (angularTangent j a i) a:=by
  cases i using Fin.cases
  · exact hasDerivAt_cos _
  · rename_i n
    by_cases H:n=j
    · simp [greatCircle,angularTangent,H,hasDerivAt_sin]
    · simp [greatCircle,angularTangent,H,hasDerivAt_const]
theorem actual_pullback(j:Fin 5)(a v w:ℝ):
    sphereDot (v • angularTangent j a) (w • angularTangent j a)=v*w:=by
  unfold sphereDot angularTangent
  rw [Fin.sum_univ_succ]
  simp only [Pi.smul_apply,smul_eq_mul,Fin.cases_zero,Fin.cases_succ,mul_ite,mul_zero,
    ite_mul,zero_mul]
  simp_rw [show ∀i:Fin 5,(if i=j then if i=j then v*cos a*(w*cos a) else 0 else 0)=
    (if i=j then v*cos a*(w*cos a) else 0) by intro i;by_cases J:i=j <;>simp [J]]
  have H:(∑i:Fin 5,if i=j then v*cos a*(w*cos a) else 0)=v*cos a*(w*cos a):=by simp
  rw [H]
  linear_combination (v*w)*(sin_sq_add_cos_sq a)
#print axioms tangent_gram
#print axioms greatCircle_unit
#print axioms actual_angle_D
#print axioms actual_pullback
end AdS5CFT4.Localization.D3Open
