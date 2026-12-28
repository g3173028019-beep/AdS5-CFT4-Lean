import AdS5CFT4.Perturbative.BMNDaughterProjection
import AdS5CFT4.Perturbative.BMNTwoLoopEigenvector
/-! # Reuse the existing exact finite cosine-wave biorthogonality.
The raw split daughter's physical covector is the *same* linear
functional as readGap in the earlier actual two-loop contact analysis.
No independent Fourier norm is postulated or re-proved here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Finset Module TwoLoop
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem same_readGap (c:ThreeColors ι) (J:ℕ) (p:ℂ):
    daughterCovector c J p=readGap c J (modeF p):=rfl
theorem measured_pair (c:ThreeColors ι) (J:ℕ) (p:ℂ) (P:p≠0) (H:p^(J+1)=1) (m:Gap J):
    daughterCovector c J p (eigenTrace J m)=pair J (modeF p) (modeF (momentum J m)):=by
  unfold eigenTrace pair
  simp only [map_sum,map_smul,smul_eq_mul,covector_word _ _ _ _ _ P H,modeF]
  simp_rw [mul_comm (phase (momentum J m) _)]
  exact Fin.sum_univ_eq_sum_range (fun r:ℕ=>phase p r*phase (momentum J m) r) (J+1)
def daughterNorm (J:ℕ) (m:Gap J):ℂ:=
    if (m:ℕ)=0 then 4*(J+1:ℕ) else 2*(J+1:ℕ)*(momentum J m)⁻¹
theorem momentum_zero (J:ℕ):momentum J 0=1:=by simp [momentum,angle]
theorem diagonal_read (c:ThreeColors ι) (J:ℕ) (m:Gap J):
    daughterCovector c J (momentum J m) (eigenTrace J m)=daughterNorm J m:=by
  rw [measured_pair c J (momentum J m) (Complex.exp_ne_zero _) (momentum_period J m)]
  unfold daughterNorm
  by_cases H:(m:ℕ)=0
  · simp only [H,ite_true,momentum_zero,pair,modeF,phase,one_zpow]
    norm_num <;>ring
  · rw [if_neg H,cosine_norm (z:=momentum J m) (Complex.exp_ne_zero _) (momentum_period J m)
      (nondegenerate (Nat.pos_of_ne_zero H) (by have :=m.isLt;change (m:ℕ)<J/2+1 at this;omega))]
theorem daughterNorm_ne_zero (J:ℕ) (m:Gap J):daughterNorm J m≠0:=by
  unfold daughterNorm
  split
  · exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero J))
  · have N:momentum J m≠0:=Complex.exp_ne_zero _
    have JN:((J+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero J)
    exact mul_ne_zero (mul_ne_zero (by norm_num) JN) (inv_ne_zero N)
theorem offdiag_read (c:ThreeColors ι) (J:ℕ) (i m:Gap J) (H:m≠i):
    daughterCovector c J (momentum J m) (eigenTrace J i)=0:=by
  rw [measured_pair c J (momentum J m) (Complex.exp_ne_zero _) (momentum_period J m)]
  exact pair_off J i m H
/-- This is the literal coefficient in the actual complete planar
daughter eigenbasis. It is not a projection using the exact finite-N
multitrace Wick inner product. -/
theorem actual_daughter_coefficient (c:ThreeColors ι) (J k:ℕ) (z:ℂ) (m:Gap (J-k)):
    (completeEigenbasis c (J-k)).repr (daughterVector J k z) m =
      (∑ r∈range (J+1),if k<r then phase z r*
        (phase (momentum (J-k) m) (r-k:ℕ)-phase (momentum (J-k) m) (r-1-k:ℕ)) else 0) /
        daughterNorm (J-k) m:=by
  let b:=completeEigenbasis c (J-k)
  let l:=daughterCovector c (J-k) (momentum (J-k) m)
  let v:=daughterVector (ι:=ι) J k z
  have B (i:Gap (J-k)):b i=eigenTrace (ι:=ι) (J-k) i:=by
    apply Subtype.ext
    exact (completeEigenbasis_apply c (J-k) i).trans (eigenTrace_coe (J-k) i).symm
  have E (i:Gap (J-k)):l (b i)=if m=i then daughterNorm (J-k) m else 0:=by
    rw [B]
    by_cases R:m=i
    · subst i;rw [if_pos rfl];exact diagonal_read c (J-k) m
    · rw [if_neg R];exact offdiag_read c (J-k) i m R
  have L:l v=b.repr v m*daughterNorm (J-k) m:=by
    conv_lhs => rw [←b.sum_repr v]
    simp only [map_sum,map_smul,E,smul_eq_mul,mul_ite,mul_zero]
    simp
  have F:=actual_daughter_projection c J k z (momentum (J-k) m) (Complex.exp_ne_zero _) (momentum_period (J-k) m)
  change l v=_ at F
  change b.repr v m=_
  rw [←F,L]
  exact (mul_div_cancel_right₀ _ (daughterNorm_ne_zero _ _)).symm
end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.actual_daughter_coefficient
