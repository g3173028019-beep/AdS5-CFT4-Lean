import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual equal-area polar chart on the unit momentum-direction sphere.
For u strictly between −1,1 the two coordinate derivatives give the Gram
determinant one. Thus the physical dΩ/(4π) is du dφ/(4π), with endpoint poles
and azimuth seam of measure zero (standard surface-area chart theorem). -/
noncomputable section
namespace AdS5CFT4.Gauge.HTL
open Real MeasureTheory Set
def radius(u:ℝ):ℝ:=sqrt (1-u^2)
def spatial(u φ:ℝ):Fin 3→ℝ:=![radius u*cos φ,radius u*sin φ,u]
def polarTangent(u φ:ℝ):Fin 3→ℝ:=![-u/radius u*cos φ,-u/radius u*sin φ,1]
def azimuthTangent(u φ:ℝ):Fin 3→ℝ:=![-radius u*sin φ,radius u*cos φ,0]
def rdot(v w:Fin 3→ℝ):ℝ:=∑i,v i*w i

theorem root_pos {u:ℝ}(p:u^2<1):0<radius u:=sqrt_pos.2 (sub_pos.2 p)
theorem root_sq {u:ℝ}(p:u^2≤1):radius u^2=1-u^2:=sq_sqrt (sub_nonneg.mpr p)
theorem radius_jet {u:ℝ}(p:u^2<1):HasDerivAt radius (-u/radius u) u:=by
  have H:=((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)).sqrt (sub_pos.2 p).ne'
  convert H using 1
  · rfl
  · change -u/sqrt (1-u^2)=(0-(2:ℝ)*u^(2-1))/(2*sqrt (1-u^2));ring

theorem polar_jet {u:ℝ}(p:u^2<1)(φ:ℝ)(i:Fin 3):HasDerivAt (fun x=>spatial x φ i) (polarTangent u φ i) u:=by
  fin_cases i
  · exact (radius_jet p).mul_const _
  · exact (radius_jet p).mul_const _
  · exact hasDerivAt_id u

theorem azimuth_jet (u φ:ℝ)(i:Fin 3):HasDerivAt (fun x=>spatial u x i) (azimuthTangent u φ i) φ:=by
  fin_cases i
  · simpa [spatial,azimuthTangent,mul_neg,neg_mul] using (Real.hasDerivAt_cos φ).const_mul (radius u)
  · exact (Real.hasDerivAt_sin φ).const_mul _
  · exact hasDerivAt_const φ u

theorem gram {u:ℝ}(p:u^2<1)(φ:ℝ):
    rdot (polarTangent u φ) (polarTangent u φ)=1/(1-u^2) ∧
    rdot (azimuthTangent u φ) (azimuthTangent u φ)=1-u^2 ∧
    rdot (polarTangent u φ) (azimuthTangent u φ)=0:=by
  have A:=root_sq p.le;have H:=root_pos p
  have B:=sin_sq_add_cos_sq φ
  refine ⟨?_,?_,?_⟩
  · calc rdot (polarTangent u φ) (polarTangent u φ)=u^2/(radius u)^2*(sin φ^2+cos φ^2)+1:=by
           norm_num [rdot,polarTangent,Fin.sum_univ_succ]
           linear_combination (u^2/(radius u)^2)*B
         _=1/(1-u^2):=by rw [B,A];field_simp [(sub_pos.mpr p).ne'] <;>ring
  · norm_num [rdot,azimuthTangent,Fin.sum_univ_succ]
    calc _=(radius u)^2*(sin φ^2+cos φ^2):=by ring
         _=1-u^2:=by rw [B,A];ring
  · norm_num [rdot,polarTangent,azimuthTangent,Fin.sum_univ_succ];ring

theorem area_gram {u:ℝ}(p:u^2<1)(φ:ℝ):
    sqrt (rdot (polarTangent u φ) (polarTangent u φ)*rdot (azimuthTangent u φ) (azimuthTangent u φ)-
      (rdot (polarTangent u φ) (azimuthTangent u φ))^2)=1:=by
  obtain ⟨P,A,M⟩:=gram p φ;rw [P,A,M];simp [(sub_pos.mpr p).ne']

theorem azimuth_average: (∫φ in (0:ℝ)..2*π,cos φ^2)/(2*π)=1/2:=by
  rw [integral_cos_sq]
  simp [Real.cos_two_pi,Real.sin_two_pi,Real.pi_ne_zero] <;>field_simp [Real.pi_ne_zero] <;>ring
#print axioms polar_jet
#print axioms area_gram
#print axioms azimuth_average
end AdS5CFT4.Gauge.HTL
