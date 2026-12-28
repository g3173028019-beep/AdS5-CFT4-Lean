import AdS5CFT4.SUSY.MarginalSpectralJets
/-! Exact second-order Feynman--Hellmann in the measured
orthonormal frame of a finite Hermitian spectral problem.
The diagonal direct second derivative is kept: it is
not in general zero for renormalized marginal deformations. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpectral
open Complex Filter Finset
open scoped Topology
variable {I:Type*}[Fintype I][DecidableEq I]

structure InitialFrame(P:SpectralPath I)(a:I)(E:I→ℝ):Prop where
  diagonal : ∀ i j,P.H 0 i j=if i=j then (E i:ℂ) else 0
  vector : ∀ i,P.v 0 i=if i=a then 1 else 0
  eigenvalue : P.e 0=(E a:ℂ)
  isolated : ∀ i≠a,E i≠E a

lemma diagonal_reads(P:SpectralPath I){a:I}{E:I→ℝ}
    (F:InitialFrame P a E)(M:I→I→ℂ)(w:I→ℂ)(i:I):
    (∑j,M i j*P.v 0 j)=M i a ∧
      (∑j,P.H 0 i j*w j)=(E i:ℂ)*w i:=by
  constructor
  · simp_rw [F.vector,mul_ite,mul_one,mul_zero]
    simp
  · simp_rw [F.diagonal,ite_mul,zero_mul]
    simp

theorem actual_first_read(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E)(i:I):
    P.H1 0 i a+(E i:ℂ)*P.v1 0 i=
      P.e1 0*(if i=a then 1 else 0)+(E a:ℂ)*P.v1 0 i:=by
  have T:=(actual_first_equation P).self_of_nhds i
  unfold firstL firstR at T
  rw [sum_add_distrib,(diagonal_reads P F (P.H1 0) (P.v1 0) i).1,
    (diagonal_reads P F (P.H1 0) (P.v1 0) i).2,F.eigenvalue,F.vector] at T
  exact T

theorem first_FH(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E):
    P.e1 0=P.H1 0 a a:=by
  have T:=actual_first_read P F a
  simp at T
  linear_combination -T

theorem actual_offdiag_vector(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E)
    {i:I}(h:i≠a):P.v1 0 i=P.H1 0 i a/((E a:ℂ)-(E i:ℂ)):=by
  have D:((E a:ℂ)-(E i:ℂ))≠0:=
    sub_ne_zero.mpr (by exact_mod_cast (F.isolated i h).symm)
  apply (eq_div_iff D).2
  have T:=actual_first_read P F i
  simp only [h,ite_false,mul_zero,zero_add] at T
  linear_combination -T

theorem second_FH_unresolved(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E):
    P.e2=P.H2 a a+2*∑j∈univ.erase a,P.H1 0 a j*P.v1 0 j:=by
  have T:=actual_second_equation P a
  unfold secondL secondR at T
  simp_rw [mul_assoc] at T
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,
    (diagonal_reads P F P.H2 P.v2 a).1,(diagonal_reads P F P.H2 P.v2 a).2,
    F.vector,F.eigenvalue,if_pos rfl,mul_one,first_FH P F] at T
  have S:=sum_erase_add (s:=univ) (f:=fun j=>P.H1 0 a j*P.v1 0 j) (mem_univ a)
  rw [←S] at T
  linear_combination -T

theorem actual_second_FH(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E):
    P.e2=P.H2 a a+2*∑j∈univ.erase a,
      (Complex.normSq (P.H1 0 j a):ℂ)/((E a:ℂ)-(E j:ℂ)):=by
  rw [second_FH_unresolved P F]
  congr 1
  congr 1
  apply sum_congr rfl
  intro j hj
  have J:j≠a:=(mem_erase.mp hj).1
  rw [actual_offdiag_vector P F J,actual_H1_hermitian P a j,←mul_div_assoc,mul_comm (star _)]
  simp only [Complex.star_def,Complex.mul_conj]

#print axioms first_FH
#print axioms actual_offdiag_vector
#print axioms actual_second_FH
end AdS5CFT4.SUSY.MarginalSpectral
