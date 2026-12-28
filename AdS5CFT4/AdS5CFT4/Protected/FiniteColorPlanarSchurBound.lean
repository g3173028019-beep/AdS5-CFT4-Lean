import AdS5CFT4.Protected.FiniteColorPlanarMatrixSource
import AdS5CFT4.Protected.FiniteColorPlanarOrbitMetric
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open AdS5CFT4.Protected.MultiFlavorJM (eNormSq)
open scoped Classical BigOperators
variable {m:ℕ}
def scalarCoeffCap(m:ℕ):ℝ:=4*((m+2:ℕ):ℝ)^2
lemma scalarCoeffCap_nonneg(m:ℕ):0≤scalarCoeffCap m:=by unfold scalarCoeffCap;positivity
lemma actual_scalar_weighted_row(adj:Bool)(v:PN (m+2)→ℂ)(q:PN (m+2)):
 ‖scalarCoeffAct adj v q‖^2≤(∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖)*(∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖*‖v p‖^2):=by
 have H:‖scalarCoeffAct adj v q‖≤∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖*‖v p‖:=by
   unfold scalarCoeffAct
   simpa only [norm_mul] using norm_sum_le univ (fun p:PN (m+2)=>scalarMarkedCoeff adj q p*v p)
 have C: (∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖*‖v p‖)^2≤(∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖)*(∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖*‖v p‖^2):=by
   apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
   · intro p _;positivity
   · intro p _;positivity
   · intro p _;exact le_of_eq (by ring)
 exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans C
theorem actual_scalar_coeffAct_bound(adj:Bool)(v:PN (m+2)→ℂ):eNormSq (scalarCoeffAct adj v)≤scalarCoeffCap m^2*eNormSq v:=by
 have R(q:PN (m+2)):(∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖)≤scalarCoeffCap m:=actual_scalar_coeff_row adj q
 have col (p:PN (m+2)):(∑q:PN (m+2),‖scalarMarkedCoeff adj q p‖)≤scalarCoeffCap m:=actual_scalar_coeff_col adj p
 unfold eNormSq
 calc _≤∑q:PN (m+2),((∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖)*(∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖*‖v p‖^2)):=sum_le_sum (fun q _=>actual_scalar_weighted_row adj v q)
      _≤∑q:PN (m+2),scalarCoeffCap m*(∑p:PN (m+2),‖scalarMarkedCoeff adj q p‖*‖v p‖^2):=sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (R q) (sum_nonneg (fun _ _=>by positivity)))
      _=scalarCoeffCap m*∑p:PN (m+2),(∑q:PN (m+2),‖scalarMarkedCoeff adj q p‖)*‖v p‖^2:=by
        rw [←mul_sum];apply congrArg (fun t:ℝ=>scalarCoeffCap m*t)
        rw [sum_comm];apply sum_congr rfl;intro p _;rw [←sum_mul]
      _≤scalarCoeffCap m*∑p:PN (m+2),scalarCoeffCap m*‖v p‖^2:=mul_le_mul_of_nonneg_left (sum_le_sum (fun p _=>mul_le_mul_of_nonneg_right (col p) (sq_nonneg _))) (scalarCoeffCap_nonneg m)
      _=_:=by rw [←mul_sum];ring
#print axioms actual_scalar_weighted_row
#print axioms actual_scalar_coeffAct_bound
end AdS5CFT4.SUSY.FullMixed
