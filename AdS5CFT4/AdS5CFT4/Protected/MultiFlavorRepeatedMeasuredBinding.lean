import AdS5CFT4.Protected.RepeatedWickMeasuredLite
import AdS5CFT4.Protected.MultiFlavorRepeatedMarked
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial MeasureTheory
open AdS5CFT4.Protected.RepeatedWickLite (actual_sewing sew)
open scoped Classical ComplexConjugate BigOperators
variable {F:Type*}[Fintype F] {n:ℕ}
theorem actual_repeated_Sewasured(N:ℕ)(f:Fin n→F):Sewasured N f:=by
 unfold Sewasured
 intro s t u v
 unfold Gaussian.inner wordLiteral
 simp only [map_prod,eval_X]
 have H:=actual_sewing (entry f t v) (entry f s u)
 simpa only [map_prod,sew,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using H
#print axioms actual_repeated_Sewasured
end AdS5CFT4.Protected.MultiFlavorJM
