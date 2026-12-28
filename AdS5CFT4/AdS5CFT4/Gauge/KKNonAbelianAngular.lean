import AdS5CFT4.Gauge.KKNonAbelianSphereMoments
import AdS5CFT4.Gauge.KKNonAbelianONeill
/-! Actual all-generator spherical metric overlap. The row vectors
are genuine real Euclidean vectors and the angular mean is the
measured round sphere covariance, not a separate Killing norm
input for a guessed gauge-action coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open MeasureTheory Matrix AdS5CFT4.Moduli Real
open scoped BigOperators

def rowVector(A:Mat)(i:I):D3Transverse:=WithLp.toLp 2 (A i)
theorem row_action(A:Mat)(y:D3Transverse)(i:I):
    inner ℝ (rowVector A i) y=action A (fun j=>y j) i:=by
  rw [PiLp.inner_apply]
  simp [action,Matrix.mulVec,dotProduct,rowVector,Real.inner_apply,mul_comm]
theorem row_inner(A B:Mat)(i:I):
    inner ℝ (rowVector A i) (rowVector B i)=∑j:I,A i j*B i j:=by
  rw [PiLp.inner_apply]
  simp [rowVector,Real.inner_apply,mul_comm]

def angularPair(A B:Mat)(ω:FiveSphere):ℝ:=dot (action A (fun i=>ω.val i)) (action B (fun i=>ω.val i))
def frobenius(A B:Mat):ℝ:=∑i:I,∑j:I,A i j*B i j

theorem actual_angular_pair_decomp(A B:Mat)(ω:FiveSphere):
    angularPair A B ω=∑i:I,biObs (rowVector A i) (rowVector B i) ω:=by
  unfold angularPair dot biObs
  simp_rw [row_action]

theorem actual_angular_pair_integrable(A B:Mat):Integrable (angularPair A B) sphereMeasure:=by
  have E:angularPair A B=fun ω=>∑i:I,biObs (rowVector A i) (rowVector B i) ω:=funext (actual_angular_pair_decomp A B)
  rw [E]
  exact integrable_finsetSum _ (fun i _=>biObs_integrable (rowVector A i) (rowVector B i))

theorem actual_all_generator_overlap(A B:Mat):
    (∫ω:FiveSphere,angularPair A B ω ∂sphereMeasure)=π^3/6*frobenius A B:=by
  simp_rw [actual_angular_pair_decomp]
  rw [integral_finsetSum Finset.univ (fun i _=>biObs_integrable (rowVector A i) (rowVector B i))]
  simp_rw [actual_bilinear_sphere,row_inner]
  unfold frobenius
  rw [Finset.mul_sum]
theorem actual_trace_pair(A B:Mat):frobenius A B=(Aᵀ*B).trace:=by
  unfold frobenius Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_comm
theorem actual_skew_trace_pair(A B:Mat)(h:skew A):frobenius A B= -(A*B).trace:=by
  rw [actual_trace_pair]
  have E:Aᵀ= -A:=by
    ext i j
    exact h j i
  rw [E,Matrix.neg_mul,Matrix.trace_neg]
def adjointNorm(A B:Mat):ℝ:= -(A*B).trace/2
theorem actual_skew_all_generator_mean(A B:Mat)(h:skew A):
    (∫ω:FiveSphere,angularPair A B ω ∂sphereMeasure)/π^3=adjointNorm A B/3:=by
  rw [actual_all_generator_overlap,actual_skew_trace_pair A B h]
  unfold adjointNorm
  field_simp [pi_ne_zero]
  <;>ring

def YMnorm(B:Conn)(D:X→Conn)(ε:X→ℝ):ℝ:=
  ∑μ:X,∑ν:X,ε μ*ε ν*adjointNorm (curvature B D μ ν) (curvature B D μ ν)
theorem actual_curvature_angular_integral(B:Conn)(D:X→Conn)(ε:X→ℝ)
    (hb:∀μ,skew (B μ))(hd:∀μ ν,skew (D μ ν)):
    (∫ω:FiveSphere,curvatureEnergy B D ε (fun i=>ω.val i) ∂sphereMeasure)=π^3/3*YMnorm B D ε:=by
  have E(ω:FiveSphere):curvatureEnergy B D ε (fun i=>ω.val i)=
      ∑μ:X,∑ν:X,ε μ*ε ν*angularPair (curvature B D μ ν) (curvature B D μ ν) ω:=rfl
  simp_rw [E]
  rw [integral_finsetSum Finset.univ (fun μ _=>integrable_finsetSum _ (fun ν _=>
      (actual_angular_pair_integrable (curvature B D μ ν) (curvature B D μ ν)).const_mul (ε μ*ε ν)))]
  have H (μ:X):(∫ω:FiveSphere,∑ν:X,ε μ*ε ν*angularPair (curvature B D μ ν) (curvature B D μ ν) ω ∂sphereMeasure)=
      ∑ν:X,ε μ*ε ν*(∫ω:FiveSphere,angularPair (curvature B D μ ν) (curvature B D μ ν) ω ∂sphereMeasure):=by
    rw [integral_finsetSum Finset.univ (fun ν _=>(actual_angular_pair_integrable (curvature B D μ ν) (curvature B D μ ν)).const_mul (ε μ*ε ν))]
    simp_rw [integral_const_mul]
  simp_rw [H,actual_all_generator_overlap]
  have P (μ ν:X):frobenius (curvature B D μ ν) (curvature B D μ ν)=-(curvature B D μ ν*curvature B D μ ν).trace:=
    actual_skew_trace_pair _ _ (curvature_skew B D hb hd μ ν)
  simp_rw [P]
  unfold YMnorm adjointNorm
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  ring
#print axioms actual_all_generator_overlap
#print axioms actual_skew_all_generator_mean
#print axioms actual_curvature_angular_integral
end AdS5CFT4.Gauge.KKNonAbelian
