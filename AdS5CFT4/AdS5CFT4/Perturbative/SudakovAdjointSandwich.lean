import AdS5CFT4.Perturbative.SudakovAdjointCasimir

/-! Actual adjoint sandwich on an arbitrary commutator
matrix insertion, not merely a chosen generator. This
stronger statement is needed for the cancellation of the
fully crossing three-chord diagram: the inserted middle
factor can itself be a commutator. Also derive the true
quadratic trace sum from the normalized finite SU(N)
basis, including its N²−1 color multiplicity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SudakovColor
open Matrix Finset
open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.WilsonWeb AdS5CFT4.Perturbative.ThermalHard
open scoped BigOperators
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

theorem actual_adjoint_sandwich (h:0 < N)(B:TraceBasis N ι)(X:M N):
    (∑a:ι,insertion (B.T a)*insertion X*insertion (B.T a))=
      ((N:ℂ)/2) • insertion X:=by
  have E:(∑a:ι,insertion (bracket (B.T a) (bracket (B.T a) X)))=
      (N:ℂ) • insertion X:=by
    rw [←insertion_sum,fundamental_double_bracket h B,insertion_sub,insertion_smul,
      insertion_center,sub_zero]
  have S(a:ι):insertion (bracket (B.T a) (bracket (B.T a) X))=
      (insertion (B.T a)*insertion (B.T a))*insertion X+
       insertion X*(insertion (B.T a)*insertion (B.T a))-
       2•(insertion (B.T a)*insertion X*insertion (B.T a)):=by
    rw [insertion_bracket,insertion_bracket]
    simp only [mul_sub,sub_mul,Matrix.mul_assoc,two_nsmul]
    abel
  simp_rw [S,sum_sub_distrib,sum_add_distrib,two_nsmul,sum_add_distrib,
    ←Matrix.sum_mul,←Matrix.mul_sum] at E
  change quad B*insertion X+insertion X*quad B-
    ((∑a:ι,insertion (B.T a)*insertion X*insertion (B.T a))+
      (∑a:ι,insertion (B.T a)*insertion X*insertion (B.T a)))=_ at E
  rw [quad_left h B,quad_right h B] at E
  ext i j
  have Q:=congrArg (fun A:K N=>A i j) E
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at Q ⊢
  linear_combination -Q/2

theorem insertion_trace_pair (A X:M N):
    (insertion A*insertion X).trace=2*(N:ℂ)*(A*X).trace-2*A.trace*X.trace:=by
  unfold insertion
  simp only [mul_sub,sub_mul,lr_mul,mul_one,one_mul,Matrix.trace_sub,lr_trace,
    Matrix.trace_one,Fintype.card_fin]
  rw [Matrix.trace_mul_comm X A]
  ring

theorem actual_basis_card (h:0 < N)(B:TraceBasis N ι):
    (Fintype.card ι:ℂ)=(N:ℂ)^2-1:=by
  have E:=congrArg Matrix.trace (actual_quadratic h B)
  rw [Matrix.trace_sum,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul] at E
  simp only [B.orthogonal,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at E
  unfold CF at E
  field_simp [show (N:ℂ)≠0 by exact_mod_cast h.ne'] at E
  linear_combination E

theorem actual_sum_square_trace (h:0 < N)(B:TraceBasis N ι):
    (∑a:ι,(insertion (B.T a)*insertion (B.T a)).trace)=(N:ℂ)*((N:ℂ)^2-1):=by
  simp only [insertion_trace_pair,B.traceless,B.orthogonal,ite_true,mul_zero,sub_zero]
  rw [show (2:ℂ)*N*(1/2)=N by ring,sum_const,Finset.card_univ,nsmul_eq_mul,actual_basis_card h B]
  ring

#print axioms actual_adjoint_sandwich
#print axioms actual_sum_square_trace
end AdS5CFT4.Perturbative.SudakovColor
