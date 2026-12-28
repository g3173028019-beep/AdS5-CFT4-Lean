import AdS5CFT4.Localization.DefectQuarticPartial
import AdS5CFT4.Localization.DefectQuarticCauchy
/-! # Actual x integration of the separated quartic worldsheet
Each term in the verified fracSum fraction is a genuine L¹
function on the real x line. In particular the odd first-power
terms remain in their integrable paired difference. Perform
ordinary Bochner integral linearity and the already derived
Cauchy moments, then reduce the resulting radial rational function.
-/
open MeasureTheory Real Set Finset
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticXIntegral
open DefectQuarticPartial DefectQuarticTopRaw DefectQuarticCauchy

def f0(z x:ℝ):ℝ:=a0 (z^2)*k1 z x
def f1(z x:ℝ):ℝ:=b0 (z^2)*k2 z x
def f2(z x:ℝ):ℝ:=a1 (z^2)*(k1 z (x+1)+k1 z (x-1))
def f3(z x:ℝ):ℝ:=b1 (z^2)*oddPair z x
def f4(z x:ℝ):ℝ:=a2 (z^2)*(k2 z (x+1)+k2 z (x-1))
def f5(z x:ℝ):ℝ:=b2 (z^2)*(o2 z (x+1)-o2 z (x-1))
def terms(z:ℝ):Fin 6→ℝ→ℝ:=![f0 z,f1 z,f2 z,f3 z,f4 z,f5 z]

theorem partial_terms(z x:ℝ):
    fracSum (z^2) x=∑i:Fin 6,terms z i x:=by
  simp [terms,Fin.sum_univ_succ,f0,f1,f2,f3,f4,f5,fracSum,k1,k2,o2,oddPair,den,A,M,rightDen]
  ring

theorem term_L1 {z:ℝ}(Z:0<z)(i:Fin 6):Integrable (terms z i):=by
  fin_cases i
  · exact (k1_integrable Z).const_mul _
  · exact (k2_integrable Z).const_mul _
  · exact (((k1_integrable Z).comp_add_right 1).add ((k1_integrable Z).comp_sub_right 1)).const_mul _
  · exact (pair_integrable Z).const_mul _
  · exact (((k2_integrable Z).comp_add_right 1).add ((k2_integrable Z).comp_sub_right 1)).const_mul _
  · exact (((o2_integrable Z).comp_add_right 1).sub ((o2_integrable Z).comp_sub_right 1)).const_mul _

theorem term0 {z:ℝ}(Z:0<z):(∫x:ℝ,f0 z x)=a0 (z^2)*(π/z):=by
  unfold f0
  rw [integral_const_mul,k1_integral Z]
theorem term1 {z:ℝ}(Z:0<z):(∫x:ℝ,f1 z x)=b0 (z^2)*(π/(2*z^3)):=by
  unfold f1
  rw [integral_const_mul,k2_integral Z]
theorem term2 {z:ℝ}(Z:0<z):(∫x:ℝ,f2 z x)=2*a1 (z^2)*(π/z):=by
  unfold f2
  rw [integral_const_mul,integral_add ((k1_integrable Z).comp_add_right 1) ((k1_integrable Z).comp_sub_right 1),
    integral_add_right_eq_self,integral_sub_right_eq_self,k1_integral Z]
  ring
theorem term3 {z:ℝ}(Z:0<z):(∫x:ℝ,f3 z x)=0:=by
  unfold f3
  rw [integral_const_mul,pair_integral Z,mul_zero]
theorem term4 {z:ℝ}(Z:0<z):(∫x:ℝ,f4 z x)=2*a2 (z^2)*(π/(2*z^3)):=by
  unfold f4
  rw [integral_const_mul,integral_add ((k2_integrable Z).comp_add_right 1) ((k2_integrable Z).comp_sub_right 1),
    integral_add_right_eq_self,integral_sub_right_eq_self,k2_integral Z]
  ring
theorem term5 {z:ℝ}(Z:0<z):(∫x:ℝ,f5 z x)=0:=by
  unfold f5
  rw [integral_const_mul,integral_sub ((o2_integrable Z).comp_add_right 1) ((o2_integrable Z).comp_sub_right 1),
    integral_add_right_eq_self,integral_sub_right_eq_self,o2_integral Z,sub_self,mul_zero]

theorem actual_x_integral {z:ℝ}(Z:0<z):
    (∫x:ℝ,original z x)=π*radial z:=by
  simp_rw [literal_projection Z,partial_fraction (sq_pos_of_pos Z),partial_terms]
  rw [integral_finsetSum _ (fun i _ ↦term_L1 Z i)]
  simp [Fin.sum_univ_succ,terms,term0 Z,term1 Z,term2 Z,term3 Z,term4 Z,term5 Z]
  rw [←radial_fraction Z]
  ring

#print axioms term_L1
#print axioms actual_x_integral
end AdS5CFT4.Localization.DefectQuarticXIntegral
