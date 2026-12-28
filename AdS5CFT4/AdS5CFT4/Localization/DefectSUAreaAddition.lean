import AdS5CFT4.Localization.DefectLaguerreAddition
/-! Positive coefficients for SU(N) area-source mixture. Subtracting
the U(1) center at fixed N is NOT assumed to preserve positivity.
Instead telescope the exact Laguerre addition into actual lower-rank
traceless observables and a positive extra Gaussian variance. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.DefectSUArea
open AdS5CFT4.Localization DefectLaguerreAddition

def D:ℕ→ℝ→ℝ
 | 0,z=>1
 | m+1,z=>L (m+1) z-L m z

theorem L_zero(m:ℕ):L m 0=1:=by
  rw [L,laguerre_negative]
  rw [sum_eq_single 0]
  · simp
  · intro i _ I;simp [zero_pow I]
  · simp

theorem delta_sum(n:ℕ)(z:ℝ):(∑m∈range (n+1),D m z)=L n z:=by
  induction n with
  | zero=> simp [D,L,laguerre_negative]
  | succ n ih => rw [sum_range_succ,ih,D];ring

theorem delta_pos(n:ℕ){z:ℝ}(Z:0<z):0<D n z:=by
  cases n with
  | zero=>simp [D]
  | succ n =>
    rw [D,L_pad (N:=n+2) (by omega),L_pad (N:=n+2) (by omega),←sum_sub_distrib]
    apply sum_pos'
    · intro i _
      have E:(n.choose i:ℝ)≤((n+1).choose i:ℝ):=by exact_mod_cast Nat.choose_le_succ n i
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right E (pow_nonneg Z.le _)) (by positivity)
    · refine ⟨1,mem_range.mpr (by omega),?_⟩
      simp only [Nat.choose_one_right,pow_one,Nat.factorial_one,Nat.cast_one,div_one,Nat.cast_add,Nat.cast_one]
      linarith only [Z]

theorem assoc_sum(n:ℕ)(u:ℝ):
    associatedAtNeg (n+1) u=∑j∈range (n+1),L j u:=by
  simpa only [add_zero,L_zero,mul_one] using addition n u 0

theorem assoc_split(n:ℕ)(u v:ℝ):
    associatedAtNeg (n+1) (u+v)=∑m∈range (n+1),associatedAtNeg (m+1) u*D (n-m) v:=by
  rw [addition]
  simp_rw [assoc_sum,sum_mul]
  have E:(∑m∈range (n+1),∑j∈range (m+1),L j u*D (n-m) v)=
      ∑j∈range (n+1),∑m∈Ico j (n+1),L j u*D (n-m) v:=by
    simp_rw [range_eq_Ico]
    exact (sum_Ico_Ico_comm 0 (n+1) (fun j m↦L j u*D (n-m) v)).symm
  rw [E]
  apply sum_congr rfl
  intro j J
  have K:j≤n:=mem_range_succ_iff.mp J
  rw [←mul_sum,sum_Ico_reflect (fun m↦D m v) j (by omega : n+1≤n+1)]
  rw [Nat.sub_self,←range_eq_Ico,show n+1-j=n-j+1 by omega,delta_sum]

#print axioms delta_pos
#print axioms assoc_split
end AdS5CFT4.Localization.DefectSUArea
