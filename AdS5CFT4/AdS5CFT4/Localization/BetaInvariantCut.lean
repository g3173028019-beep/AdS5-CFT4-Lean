import AdS5CFT4.Localization.BetaMomentDiagonal
/-! An actual coordinate-invariant cut of D-flat color matrices
has no outgoing block in either direction. This is obtained from
the positive trace of the genuine D-moment (not F-flatness). -/
noncomputable section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.BetaMoment
open BetaMomentBalance

theorem cut_reverse{d m:ℕ}(A:Fin m → MatC d)(g:Fin d → ℝ)
    (G:∀i,g i=0 ∨ g i=1)(D:normalMoment A=0)
    (H:∀r i j,g i=0 → g j=1 → A r i j=0):
    ∀r i j,g i=1 → g j=0 → A r i j=0:=by
  have S:score g (flow A)=0:=score_zero g _ (normal_balance A D)
  have N(i j:Fin d):0 ≤ (g i-g j)*flow A i j:=by
    rcases G i with I|I <;> rcases G j with J|J
    · rw [I,J,sub_self,zero_mul]
    · rw [I,J]
      have E:flow A i j=0:=by unfold flow;simp [fun r=>H r i j I J]
      rw [E,mul_zero]
    · rw [I,J,sub_zero,one_mul];exact flow_nonnegative A i j
    · rw [I,J,sub_self,zero_mul]
  have T:(∑i:Fin d,∑j:Fin d,(g i-g j)*flow A i j)=0:=S
  intro r i j I J
  have U:(∑j:Fin d,(g i-g j)*flow A i j)=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _=>sum_nonneg (fun b _=>N a b))).1 T i (mem_univ _)
  have V:(g i-g j)*flow A i j=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _=>N i b)).1 U j (mem_univ _)
  rw [I,J,sub_zero,one_mul] at V
  unfold flow at V
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun a _=>Complex.normSq_nonneg _)).1 V r (mem_univ _))

theorem cut_invariance_iff{d m:ℕ}(A:Fin m → MatC d)(g:Fin d → ℝ)
    (G:∀i,g i=0 ∨ g i=1)(D:normalMoment A=0)
    (H:∀r i j,g i=0 → g j=1 → A r i j=0):
    ∀r,Commute (diagMetric g) (A r):=by
  have J:=cut_reverse A g G D H
  intro r
  change diagMetric g*A r=A r*diagMetric g
  ext i j
  simp only [diagMetric,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rcases G i with I|I <;> rcases G j with K|K
  · rw [I,K];simp
  · rw [I,K,H r i j I K];simp
  · rw [I,K,J r i j I K];simp
  · rw [I,K];simp

#print axioms cut_reverse
#print axioms cut_invariance_iff
end AdS5CFT4.Localization.BetaMoment
