import AdS5CFT4.Localization.RankJumpShiftedPositive
import AdS5CFT4.Localization.Eigenvalue
import Mathlib.Algebra.MvPolynomial.Basic
/-! Positive finite-rank Weyl measure after exact root pairing.
Both ranks and flux parity arbitrary. Polynomial insertions are
bounded in actual L¹ by a positive Cartan polynomial, not by
cutting off the integration domain at the sinh zero. -/
noncomputable section
open Real Finset MeasureTheory MvPolynomial
open scoped ENNReal
namespace AdS5CFT4.Localization.RankJumpShifted
variable {N:ℕ}

def pairShift(odd:Bool):ℝ:=if odd then 1 else 1/2
def oneWeight(odd:Bool)(m:ℕ)(a:ℝ):ℝ:=if odd then oddWeight m a else evenWeight m a
def onePoly(odd:Bool)(m:ℕ)(a:ℝ):ℝ:=∏j∈range m,(a^2+((j:ℝ)+pairShift odd)^2)
def matrixWeight(odd:Bool)(m:ℕ)(s:ℝ)(x:cartan N):ℝ:=∏i,oneWeight odd m (s*x i)
def majorPoly(odd:Bool)(m:ℕ)(s:ℝ):MvPolynomial (Fin N) ℝ:=
  ∏i:Fin N,∏j∈range m,((C s*X i)^2+C (((j:ℝ)+pairShift odd)^2))

theorem one_pos(odd:Bool)(m:ℕ)(a:ℝ):0<oneWeight odd m a:=by
  cases odd <;>simp [oneWeight,even_weight_pos,odd_weight_pos]
theorem one_bound(odd:Bool)(m:ℕ)(a:ℝ):oneWeight odd m a≤onePoly odd m a:=by
  cases odd
  · simpa [oneWeight,onePoly,pairShift,evenPoly] using even_weight_bound m a
  · simpa [oneWeight,onePoly,pairShift,oddPoly] using odd_weight_bound m a
theorem one_measurable(odd:Bool)(m:ℕ):Measurable (oneWeight odd m):=by
  cases odd
  · exact even_weight_meas m
  · exact odd_weight_meas m

theorem matrix_pos(odd:Bool)(m:ℕ)(s:ℝ)(x:cartan N):
    0 < matrixWeight odd m s x:=by
  unfold matrixWeight
  exact prod_pos (fun i _=>one_pos odd m (s*x i))
theorem major_eval(odd:Bool)(m:ℕ)(s:ℝ)(x:cartan N):
    eval x (majorPoly odd m s)=∏i,onePoly odd m (s*x i):=by
  simp only [majorPoly,onePoly,map_prod,map_add,map_pow,map_mul,eval_C,eval_X]
theorem matrix_bound(odd:Bool)(m:ℕ)(s:ℝ)(x:cartan N):
    matrixWeight odd m s x≤eval x (majorPoly odd m s):=by
  unfold matrixWeight
  rw [major_eval]
  exact prod_le_prod₀ (fun i _=>(one_pos odd m (s*x i)).le) (fun i _=>one_bound odd m (s*x i))
theorem matrix_measurable(odd:Bool)(m:ℕ)(s:ℝ):
    Measurable (matrixWeight (N:=N) odd m s):=by
  unfold matrixWeight
  exact Finset.measurable_prod _ (fun i _=>(one_measurable odd m).comp (by fun_prop))


#print axioms major_eval
#print axioms matrix_bound
end AdS5CFT4.Localization.RankJumpShifted
