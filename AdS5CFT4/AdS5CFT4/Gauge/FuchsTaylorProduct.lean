import AdS5CFT4.Gauge.FuchsTaylorEvaluate
import AdS5CFT4.Gauge.FuchsTaylorRecurrence
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Bilinear
/-! Genuine Cauchy product of an absolutely summable operator
series and a vector series. Uses the operator norm and Bochner
summability, so evaluating the formal Fuchs recurrence is a
proof of the actual analytic differential equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Complex Finset Filter
open scoped BigOperators
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
theorem operator_pair_summable{f:ℕ→End E}{g:ℕ→E}(hf:Summable (fun n=>‖f n‖))(hg:Summable (fun n=>‖g n‖)):
    Summable (fun q:ℕ×ℕ=>f q.1 (g q.2)):=by
  apply Summable.of_norm_bounded (hf.mul_of_nonneg hg (fun _=>norm_nonneg _) (fun _=>norm_nonneg _))
  intro q;exact (f q.1).le_opNorm (g q.2)
theorem operator_cauchy{f:ℕ→End E}{g:ℕ→E}(hf:Summable (fun n=>‖f n‖))(hg:Summable (fun n=>‖g n‖)):
    (∑'n,f n) (∑'n,g n)=∑'n:ℕ,∑q∈antidiagonal n,f q.1 (g q.2):=by
  let H:=operator_pair_summable hf hg
  have S:Summable (fun q:Σ n:ℕ,antidiagonal n=>f (q.2:ℕ×ℕ).1 (g (q.2:ℕ×ℕ).2)):=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr H
  have HF(j:ℕ):Summable (fun k=>f j (g k)):=(f j).summable hg.of_norm
  calc
    _ = ∑'i:ℕ,f i (∑'j,g j):=(ContinuousLinearMap.apply ℂ E (∑'j,g j)).map_tsum hf.of_norm
    _ = ∑'i:ℕ,∑'j:ℕ,f i (g j):=tsum_congr fun i=>(f i).map_tsum hg.of_norm
    _ = ∑'q:ℕ×ℕ,f q.1 (g q.2):=(H.tsum_prod' HF).symm
    _ = ∑'q:Σ n:ℕ,antidiagonal n,f (q.2:ℕ×ℕ).1 (g (q.2:ℕ×ℕ).2):=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (fun q:ℕ×ℕ=>f q.1 (g q.2))).symm
    _ = _:=by
      rw [S.tsum_sigma' (fun n=>(hasSum_fintype _).summable)]
      apply tsum_congr;intro n
      rw [tsum_fintype]
      change (∑b:↥(antidiagonal n),f b.val.1 (g b.val.2))=_
      exact Finset.sum_finset_coe (fun q:ℕ×ℕ=>f q.1 (g q.2)) (antidiagonal n)
def convCoeff(A:ℕ→End E)(c:ℕ→E)(n:ℕ):E:=∑q∈antidiagonal n,A q.1 (c q.2)
theorem eval_operator_product(A:ℕ→End E)(c:ℕ→E)(t:ℝ)
    (HA:Summable (fun n:ℕ=>‖t^n • A n‖))(HC:Summable (fun n:ℕ=>‖t^n • c n‖)):
    seriesEval A t (seriesEval c t)=seriesEval (convCoeff A c) t:=by
  unfold seriesEval
  rw [operator_cauchy HA HC]
  apply tsum_congr
  intro n
  unfold convCoeff
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have H:=mem_antidiagonal.mp hq
  rw [show t^n=t^q.1*t^q.2 by rw [←H,pow_add]]
  rw [←smul_smul]
  change (t^q.1 • A q.1) (t^q.2 • c q.2)=t^q.1 • (t^q.2 • A q.1 (c q.2))
  change t^q.1 • A q.1 (t^q.2 • c q.2)=_
  congr 1
  exact ((A q.1).restrictScalars ℝ).map_smul (t^q.2) (c q.2)
theorem conv_zero(A:ℕ→End E)(c:ℕ→E):convCoeff A c 0=A 0 (c 0):=by simp [convCoeff]
theorem conv_succ(A:ℕ→End E)(c:ℕ→E)(n:ℕ):
    convCoeff A c (n+1)=A 0 (c (n+1))+∑j:Fin (n+1),A (j.val+1) (c (n-j.val)):=by
  unfold convCoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,←Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Fin.val_succ]
  congr 2 <;>omega
#print axioms operator_cauchy
#print axioms eval_operator_product
#print axioms conv_succ
end AdS5CFT4.Gauge.FuchsTaylor
