import AdS5CFT4.Localization.BlackStringProduct
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
/-! Selected type-IIB eight-derivative C⁴ invariant on the genuine
AdS5×S5 equal-radius vacuum. Reuse Localization's actual ten-dimensional
Schouten subtraction and original two quartic contractions. At zero
blackening H, the ten-dimensional Weyl tensor itself vanishes. For
any genuinely differentiable orthonormal Weyl family, and continuous
volume factor, the actual contracted density has quartic leading
limit, so there is no local linear/quadratic/cubic vertex from this
specified C⁴ term. This is not the full IIB supersymmetric eight-
derivative completion involving F5, nor an integrated assertion
without domination and boundary subtraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitonCubic
open Real Filter Finset
open scoped Topology BigOperators
open AdS5CFT4.Localization.BlackStringProduct
open AdS5CFT4.Localization.BlackR4Contraction

abbrev WC:=Tensor Ten ℝ
theorem actual_vacuum_Weyl {L r:ℝ}(lp:0<L)(rp:0<r):tenC L 0 r=0:=by
  rw [ten_reduction lp le_rfl rp]
  funext a b c d
  cases a <;>cases b <;>cases c <;>cases d <;>
    simp [liftC,AdS5CFT4.Localization.BlackStringWeyl.X]

def dividedC(C:ℝ→WC)(t:ℝ):WC:=fun a b c d=>C t a b c d/t
def actualW(C:WC):ℝ:=twiceW C/2
theorem W_scale (t:ℝ)(C:WC):actualW (fun a b c d=>t*C a b c d)=t^4*actualW C:=by
  unfold actualW
  rw [scaleW]
  ring

theorem dividedWeyl_entry {C:ℝ→WC}{D:WC}(Z:C 0=0)
    (J:∀a b c d,HasDerivAt (fun t=>C t a b c d) (D a b c d) 0)(a b c d:Ten):
    Tendsto (fun t=>dividedC C t a b c d) (𝓝[≠] 0) (𝓝 (D a b c d)):=by
  have U:=(J a b c d).tendsto_slope_zero
  simpa only [zero_add,Z,Pi.zero_apply,sub_zero,smul_eq_mul,←div_eq_inv_mul,dividedC] using U
#print axioms actual_vacuum_Weyl
#print axioms dividedWeyl_entry
end AdS5CFT4.Gauge.GravitonCubic
