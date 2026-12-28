import AdS5CFT4.Moduli.LLMGinibreConditionalDet
import AdS5CFT4.Moduli.LLMGinibreRadialMoment
/-! Fubini at a fixed first row + unitary change only in the remaining
independent rows + exact gamma radial moment. Recursive determinant
moments are computed from the original matrix law, including K>N and
N=0; no eigenvalue Jacobian, matrix integral evaluation or QR random
factor independence is imported. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ginibre
open Matrix MeasureTheory Set
open AdS5CFT4.Protected.Gaussian (ensemble)
open scoped BigOperators ENNReal Topology

theorem real_recursion(n k:ℕ):dint (n+1) k=ENNReal.ofReal (((n+k).factorial:ℝ)/n.factorial)*dint n k:=by
  have spl:=splitRows_law n (n+1)
  unfold dint;rw [←spl.lintegral_comp (dweight_meas _ _)]
  rw [lintegral_prod (fun z↦dweight (n+1) k (Fin.cons z.1 z.2)) ((dweight_meas _ _).comp spl.measurable).aemeasurable]
  simp_rw [conditional_det];rw [lintegral_mul_const _ (by fun_prop),enn_length];rfl

theorem exact_enn(n k:ℕ):dint n k=∏i:Fin n,ENNReal.ofReal (((i.val+k).factorial:ℝ)/i.val.factorial):=by
  induction n with
  | zero=>simp [dint,dweight]
  | succ n ih=>
    rw [real_recursion,Fin.prod_univ_castSucc,ih]
    simp [mul_comm]
#print axioms exact_enn
end AdS5CFT4.Moduli.LLM.Ginibre
