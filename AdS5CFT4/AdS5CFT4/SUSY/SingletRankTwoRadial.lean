import AdS5CFT4.SUSY.FiniteRadialScaling
import AdS5CFT4.SUSY.FiniteRadialLogMoment
import AdS5CFT4.Protected.SO6SingletSmallRankResolved
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Actual low-rank O₂O₂ nonprotected leading-log correlator

Use the independent original SU(2) two-state trace quotient,
its measured Gaussian Gram and original D₂/(2N) action. This
re-derives the actual radial exponential, not the resolvent or
the eigenvalues from a fitted spectral ansatz. The standard
frozen-generator radial propagation and stated higher-loop bound
are the physical input. Scaling parameter is loop coefficient
gYM² N/(8π²) times radial logarithmic time.
-/
noncomputable section
namespace AdS5CFT4.SUSY.FiniteRadial.RankTwo
open AdS5CFT4.Protected.SixSinglet.SmallRank Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator Topology

def U:Mat 2 2:=!![7,1;-2,-3]
def V:Mat 2 2:=!![3/19,1/19;-2/19,-7/19]
def E:Fin 2→ℝ:=![16,-3]
def w:Fin 2→ℝ:=![9/209,200/209]
def response (τ:ℝ):ℝ:=moment w E 0 τ

def Uunit:(Mat 2 2)ˣ where
  val:=U
  inv:=V
  val_inv:=by ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [U,V,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  inv_val:=by ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [U,V,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

lemma actual_diagonal (τ:ℝ):
    -τ • h2 = U*diagonal (fun i=> -τ*E i)*V:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [h2,U,V,E,Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Matrix.vecMul_diagonal] <;>ring

lemma actual_exponential (τ:ℝ):
    exp (-τ • h2)=U*diagonal (fun i=>Real.exp (-τ*E i))*V:=by
  rw [actual_diagonal]
  change exp ((Uunit:Mat 2 2)*diagonal (fun i=> -τ*E i)*(↑Uunit⁻¹:Mat 2 2))=_
  rw [Matrix.exp_units_conj,Matrix.exp_diagonal]
  change U * diagonal (exp (fun i=> -τ*E i)) * V = _
  rw [Pi.exp_def]
  simp_rw [←Real.exp_eq_exp_ℝ]

lemma measured_norm:metric g2 v2 v2=1760:=by
  norm_num [metric,g2,v2,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem actual_response (τ:ℝ):
    measured g2 (exp (-τ • h2)) v2/metric g2 v2 v2 = response τ := by
  rw [actual_exponential,measured_norm]
  unfold measured response moment
  norm_num [U,V,E,w,g2,v2,Matrix.diagonal_apply,Matrix.mulVec,dotProduct,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul_diagonal]
  ring

theorem exact_two_exponentials (τ:ℝ):
    response τ=(9/209)*Real.exp (-16*τ)+(200/209)*Real.exp (3*τ) := by
  unfold response moment
  norm_num [w,E,Fin.sum_univ_two]
  ring

theorem strictly_mixed_response (τ:ℝ):
    0<response τ ∧ 0<deriv (deriv (fun t=>Real.log (response t))) τ := by
  have W (i:Fin 2):0≤w i:=by fin_cases i <;>norm_num [w]
  have P:∃ i,0<w i:=⟨0,by norm_num [w]⟩
  have D:=moment_positive w E W P τ
  refine ⟨D,?_⟩
  unfold response
  rw [actual_log_curvature w E W P τ]
  apply div_pos _ (pow_pos D _)
  exact variance_strict w E W 0 1 (by norm_num [w]) (by norm_num [w])
    (by norm_num [E]) τ

theorem actual_crossover (R:ℝ→Mat 2 2)(C τ:ℝ)
    (bound:∀ᶠ g in 𝓝[>] (0:ℝ),‖R g‖≤C):
    Tendsto (fun g=>measured g2 (evolutionMatrix h2 R τ g) v2/metric g2 v2 v2)
      (𝓝[>] (0:ℝ)) (𝓝 (response τ)) := by
  rw [←actual_response]
  exact (actual_measured_scaling g2 h2 v2 R C τ bound).div_const _

#print axioms actual_exponential
#print axioms actual_response
#print axioms strictly_mixed_response
#print axioms actual_crossover
end AdS5CFT4.SUSY.FiniteRadial.RankTwo
