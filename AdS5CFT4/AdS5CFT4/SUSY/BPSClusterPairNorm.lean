import AdS5CFT4.SUSY.BPSClusterGrade
/-! Actual normalized opposite-parity partners, including the leading
nonprotected levels emerging from a shortening wall. The selected BPS-gap
operator is positive by measured Q-adjoint norms and no postulated spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def stateNorm(v:J→ℂ):ℝ:=∑i,Complex.normSq (v i)

lemma actual_stateNorm(v:J→ℂ):star v ⬝ᵥ v=(stateNorm v:ℂ):=by
  simp [stateNorm,dotProduct,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

lemma stateNorm_nonneg(v:J→ℂ):0≤stateNorm v:=Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _

lemma stateNorm_pos(v:J→ℂ)(N:v≠0):0<stateNorm v:=by
  obtain ⟨i,hi⟩:∃i,v i≠0:=by
    by_contra! H
    exact N (funext H)
  exact (Complex.normSq_pos.mpr hi).trans_le (Finset.single_le_sum (fun _ _=>Complex.normSq_nonneg _) (Finset.mem_univ i))

lemma actual_stateNorm_smul(z:ℂ)(v:J→ℂ):stateNorm (z•v)=Complex.normSq z*stateNorm v:=by
  simp [stateNorm,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]

lemma actual_gap_eigen_pair(q:Mat J)(v:J→ℂ)(e:ℝ)(V:BPSGap q*ᵥv=(e:ℂ)•v):
    packetRead v (BPSGap q) v=(e*stateNorm v:ℝ):=by
  unfold packetRead
  rw [V,dotProduct_smul,actual_stateNorm]
  simp [smul_eq_mul]

theorem actual_gap_energy_nonneg(q:Mat J)(v:J→ℂ)(N:v≠0)(e:ℝ)(V:BPSGap q*ᵥv=(e:ℂ)•v):0≤e:=by
  have E:=actual_gap_eigen_pair q v e V
  rw [actual_gap_norm] at E
  norm_cast at E
  have F:0≤e*stateNorm v:=by rw [←E];exact add_nonneg (stateNorm_nonneg _) (stateNorm_nonneg _)
  exact nonneg_of_mul_nonneg_left F (stateNorm_pos v N)

lemma actual_dirac_norm(q:Mat J)(N:q*q=0)(v:J→ℂ)(e:ℝ)(V:BPSGap q*ᵥv=(e:ℂ)•v):
    stateNorm (gapDirac q*ᵥv)=e*stateNorm v:=by
  have E:=measured_frame_gram (gapDirac q) v
  rw [gapDirac_adj,gap_dirac_square q N,actual_gap_eigen_pair q v e V] at E
  exact_mod_cast E.symm

theorem actual_unit_gap_pair(Γ q:Mat J)(S:star Γ=Γ)(O:OddFor Γ q)(N:q*q=0)
    (v:J→ℂ)(U:stateNorm v=1)(ε:ℂ)(e:ℝ)(E:0<e)
    (P:Γ*ᵥv=ε•v)(V:BPSGap q*ᵥv=(e:ℂ)•v):
    let w:=((Real.sqrt e:ℂ)⁻¹)•(gapDirac q*ᵥv)
    stateNorm w=1 ∧ Γ*ᵥw=(-ε)•w ∧ BPSGap q*ᵥw=(e:ℂ)•w ∧
      gapDirac q*ᵥw=(Real.sqrt e:ℂ)•v:=by
  dsimp only
  have NV:v≠0:=by intro Z;simp [Z,stateNorm] at U
  obtain ⟨W,A,B,C⟩:=actual_gap_pair Γ q S O N v NV ε e E.ne' P V
  have h:(Real.sqrt e:ℂ)≠0:=by exact_mod_cast Real.sqrt_ne_zero'.mpr E
  have R:(Real.sqrt e:ℂ)^2=e:=by rw [←Complex.ofReal_pow,Real.sq_sqrt E.le]
  refine ⟨?_,?_,?_,?_⟩
  · rw [actual_stateNorm_smul,Complex.normSq_inv,Complex.normSq_ofReal,Real.mul_self_sqrt E.le,
      actual_dirac_norm q N v e V,U,mul_one,inv_mul_cancel₀ E.ne']
  · rw [mulVec_smul,A,smul_smul,smul_smul,mul_comm]
  · rw [mulVec_smul,B,smul_smul,smul_smul,mul_comm]
  · rw [mulVec_smul,C,smul_smul,←R,pow_two,←mul_assoc,inv_mul_cancel₀ h,one_mul]

#print axioms actual_gap_energy_nonneg
#print axioms actual_dirac_norm
#print axioms actual_unit_gap_pair
end AdS5CFT4.SUSY.Riesz
