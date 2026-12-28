import AdS5CFT4.SUSY.SixImpurityMeasuredPair
import AdS5CFT4.SUSY.SixImpurityEigenvector
/-! Every root of the exact two-loop truncated pencil is a
genuine nonzero measured SU trace eigenstate, and is REAL for
every real pencil parameter. This is finite-dimensional spectral
consistency from actual BKS Bargmann symmetry and actual
nonzero probes; large parameter is not a reliable all-loop
physics extrapolation. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Matrix
open AdS5CFT4.Protected.Gaussian (inner)
open SL2Finite (bra_smul ket_smul)

theorem actual_truncated_root {N:ℕ}(h:4≤N)(H:BKSRead N)(t:ℝ)(x:ℂ)
    (E:char (N:ℂ) (t:ℂ) x=0):
    ∃v:Fin 3→ℂ,v≠0 ∧ actualState N v≠0 ∧
      physicalPencil (t:ℂ) (actualState N v)=x • actualState N v ∧
      (starRingEnd ℂ) x=x:=by
  have T:(rows (N:ℂ) (t:ℂ) x).det=0:=E
  obtain ⟨v,V,R⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr T
  rw [rows,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at R
  have P:actualState N v≠0:=physical_state_nonzero h v V
  have A:physicalPencil (t:ℂ) (actualState N v)=x • actualState N v:=by
    rw [physical_pencil_read H,R.symm,actualState_smul]
  refine ⟨v,V,P,A,?_⟩
  have B:=physical_pencil_Hermitian t (actualState N v) (actualState N v)
  rw [A,bra_smul,ket_smul] at B
  have S:((starRingEnd ℂ) x-x)*inner (actualState N v) (actualState N v)=0:=by linear_combination B
  exact sub_eq_zero.mp ((mul_eq_zero.mp S).resolve_right (measured_state_nonzero h v V))

#print axioms actual_truncated_root
end AdS5CFT4.SUSY.SixImpurity
