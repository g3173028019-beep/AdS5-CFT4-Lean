import AdS5CFT4.Localization.BetaMomentBalance
/-! The actual finite complex color moment map and its adjoint for a
positive diagonal Gram matrix. From the literal matrix commutator
diagonal obtain positive directed squared-entry fluxes, then the
independently verified balance identity forces simultaneous
commutation with the Gram metric. This is a core D-flat uniqueness
calculation rather than a purely formal name. -/
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.BetaMoment
open BetaMomentBalance
abbrev MatC(d:ℕ):=Matrix (Fin d) (Fin d) ℂ
def adjMetric{d:ℕ}(G GI A:MatC d):MatC d:=GI*Aᴴ*G
def normalMoment{d m:ℕ}(A:Fin m→MatC d):MatC d:=∑r,(A r*(A r)ᴴ-(A r)ᴴ*A r)
def metricMoment{d m:ℕ}(G GI:MatC d)(A:Fin m→MatC d):MatC d:=
  ∑r,(A r*adjMetric G GI (A r)-adjMetric G GI (A r)*A r)
def diagMetric{d:ℕ}(g:Fin d→ℝ):MatC d:=Matrix.diagonal (fun i↦(g i:ℂ))
def diagInverse{d:ℕ}(g:Fin d→ℝ):MatC d:=Matrix.diagonal (fun i↦(((g i)⁻¹:ℝ):ℂ))
def flow{d m:ℕ}(A:Fin m→MatC d)(i j:Fin d):ℝ:=∑r,Complex.normSq (A r i j)
lemma weighted_adj_apply{d:ℕ}(g:Fin d→ℝ)(A:MatC d)(i j:Fin d):
    adjMetric (diagMetric g) (diagInverse g) A i j=
      ((g j/g i:ℝ):ℂ)*conj (A j i):=by
  simp [adjMetric,diagMetric,diagInverse,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.conjTranspose_apply,
    Complex.ofReal_div,Complex.ofReal_inv,div_eq_mul_inv]
  ring
lemma ordinary_diag{d:ℕ}(A:MatC d)(i:Fin d):
    ((A*Aᴴ-Aᴴ*A) i i).re=∑j,(Complex.normSq (A i j)-Complex.normSq (A j i)):=by
  rw [Matrix.sub_apply,Complex.sub_re,Matrix.mul_apply,Matrix.mul_apply,Complex.re_sum,Complex.re_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp [Matrix.conjTranspose_apply,Complex.mul_re,Complex.normSq_apply,Complex.star_def]
lemma weighted_diag{d:ℕ}(g:Fin d→ℝ)(A:MatC d)(i:Fin d):
    ((A*adjMetric (diagMetric g) (diagInverse g) A-
      adjMetric (diagMetric g) (diagInverse g) A*A) i i).re=
      ∑j,((g i/g j)*Complex.normSq (A i j)-(g j/g i)*Complex.normSq (A j i)):=by
  rw [Matrix.sub_apply,Complex.sub_re,Matrix.mul_apply,Matrix.mul_apply,Complex.re_sum,Complex.re_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [weighted_adj_apply,weighted_adj_apply]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring
lemma flow_nonnegative{d m:ℕ}(A:Fin m→MatC d)(i j:Fin d):0≤flow A i j:=
  sum_nonneg (fun r _↦Complex.normSq_nonneg _)
lemma normal_balance{d m:ℕ}(A:Fin m→MatC d)(D:normalMoment A=0)(i:Fin d):balance (flow A) i=0:=by
  have R:=congrArg (fun M:MatC d↦(M i i).re) D
  simp only [normalMoment,Matrix.sum_apply,Complex.re_sum,ordinary_diag,Matrix.zero_apply,Complex.zero_re] at R
  unfold balance flow
  simp_rw [←sum_sub_distrib]
  rw [sum_comm]
  exact R
lemma metric_balance{d m:ℕ}(g:Fin d→ℝ)(A:Fin m→MatC d)
    (D:metricMoment (diagMetric g) (diagInverse g) A=0)(i:Fin d):
    balance (weighted g (flow A)) i=0:=by
  have R:=congrArg (fun M:MatC d↦(M i i).re) D
  simp only [metricMoment,Matrix.sum_apply,Complex.re_sum,weighted_diag,Matrix.zero_apply,Complex.zero_re] at R
  unfold balance weighted flow
  simp_rw [mul_sum,←sum_sub_distrib]
  rw [sum_comm]
  exact R
/-- If the original color matrices are D-flat and their actual
positive diagonal metric adjoint moment map is also zero, then every
matrix commutes with the true diagonal metric. -/
theorem actual_diag_commutes{d m:ℕ}(g:Fin d→ℝ)(G:∀i,0<g i)(A:Fin m→MatC d)
    (D0:normalMoment A=0)(D1:metricMoment (diagMetric g) (diagInverse g) A=0)(r:Fin m):
    Commute (diagMetric g) (A r):=by
  change diagMetric g*A r=A r*diagMetric g
  ext i j
  simp only [diagMetric,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases E:A r i j=0
  · simp [E]
  · have N:0<flow A i j:=by
      unfold flow
      exact sum_pos' (fun s _↦Complex.normSq_nonneg _) ⟨r,mem_univ _,Complex.normSq_pos.mpr E⟩
    have F:=balanced_metric_commutes g (flow A) G (flow_nonnegative A)
      (normal_balance A D0) (metric_balance g A D1) i j N
    rw [F,mul_comm]
#print axioms actual_diag_commutes
end AdS5CFT4.Localization.BetaMoment
