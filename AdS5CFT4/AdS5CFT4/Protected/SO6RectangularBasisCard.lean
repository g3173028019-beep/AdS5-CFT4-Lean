import AdS5CFT4.Protected.SO6RectangularColorFrame
/-! The number of traceless generator coordinates follows directly
from the actual trace-basis resolution of matrix units. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.AdjointBox
open scoped Classical
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
lemma project_read(N:ℕ)(i j:Fin N):
 (project (unit i j)) i j=1-(if i=j then (N:ℂ)⁻¹ else 0):=by
 by_cases H:i=j
 · subst j;simp [project,unit ,Matrix.one_apply,div_eq_mul_inv]
 · simp [project,unit ,Matrix.one_apply,H]

lemma project_trace_super(N:ℕ)(hN:0<N):
 (∑i:Fin N,∑j:Fin N,(project (unit i j)) i j)=(N:ℂ)^2-1:=by
 simp only [project_read,Finset.sum_sub_distrib,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 simp
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']

theorem actual_basis_card(hN:0<N)(B:TraceBasis N ι):
 (Fintype.card ι:ℂ)=(N:ℂ)^2-1:=by
 have E(i j:Fin N):(project (unit i j)) i j=
   ∑a:ι,2*B.T a j i*B.T a i j:=by
   rw [basis_resolution hN B (unit i j)]
   simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,unit,Matrix.trace_mul_single]
 rw [←project_trace_super N hN]
 simp_rw [E]
 calc
  (Fintype.card ι:ℂ)=∑a:ι,1:=by simp
  _=∑a:ι,2*(B.T a*B.T a).trace:=by
   apply sum_congr rfl;intro a _
   rw [B.orthogonal,if_pos rfl];norm_num
  _=∑a:ι,∑i:Fin N,∑j:Fin N,2*B.T a j i*B.T a i j:=by
   apply sum_congr rfl;intro a _
   unfold Matrix.trace
   simp only [Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum]
   apply sum_congr rfl;intro i _
   apply sum_congr rfl;intro j _
   ring
  _=∑i:Fin N,∑a:ι,∑j:Fin N,2*B.T a j i*B.T a i j:=by rw [Finset.sum_comm]
  _=∑i:Fin N,∑j:Fin N,∑a:ι,2*B.T a j i*B.T a i j:=by
   apply sum_congr rfl;intro i _;rw [Finset.sum_comm]

#print axioms actual_basis_card
end AdS5CFT4.Protected.RectangularGram
