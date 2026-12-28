import AdS5CFT4.SUSY.RankWallFields
/-! The actual pole lies in su(k), not merely the ambient u(k)
Hermitian matrices. Its residue Casimir prevents any additional
active-spectator mixing in a commuting infinitesimal gauge
parameter for k≥2. We only analyze the local rank-jump residue
boundary data, not quantized defect boundary fields. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.RankWallFields
open AdS5CFT4.Localization.RankJumpNahm

theorem residue_hermitian(k:ℕ)(i:Fin 3):(residue k i).IsHermitian:=by
 fin_cases i
 · exact hermitianX k
 · exact hermitianY k
 · exact hermitianZ k
theorem residue_traceless(k:ℕ)(i:Fin 3):(residue k i).trace=0:=by
 have E:=congrArg Matrix.trace (residue_comm k i)
 change ((residue k (next i))*(residue k (next2 i))-
   (residue k (next2 i))*(residue k (next i))).trace=(Complex.I • residue k i).trace at E
 rw [Matrix.trace_sub,Matrix.trace_mul_comm (residue k (next i)) (residue k (next2 i)),sub_self,Matrix.trace_smul] at E
 exact (mul_eq_zero.mp E.symm).resolve_left Complex.I_ne_zero
theorem field_hermitian(k:ℕ)(i:Fin 3)(z:ℝ):(field k i z).IsHermitian:=by
 change ((z⁻¹:ℂ) • residue k i)ᴴ=(z⁻¹:ℂ) • residue k i
 rw [Matrix.conjTranspose_smul,show star (z⁻¹:ℂ)=(z⁻¹:ℂ) by simp,
   show (residue k i)ᴴ=residue k i from residue_hermitian k i]
theorem field_traceless(k:ℕ)(i:Fin 3)(z:ℝ):(field k i z).trace=0:=by
 rw [field,phi,Matrix.trace_smul,residue_traceless,smul_zero]
def extResidue(k n:ℕ)(i:Fin 3):Matrix (Fin k⊕Fin n) (Fin k⊕Fin n) ℂ:=
 fromBlocks (residue k i) 0 0 0
def activeProjector(k n:ℕ):Matrix (Fin k⊕Fin n) (Fin k⊕Fin n) ℂ:=
 fromBlocks 1 0 0 0
theorem ext_casimir(k n:ℕ):
 (∑i:Fin 3,extResidue k n i*extResidue k n i)=
 (((k:ℂ)^2-1)/4) • activeProjector k n:=by
 ext i j
 rcases i with i|i <;>rcases j with j|j
 · have E:=congrArg (fun A:M k=>A i j) (casimir (k:=k))
   simpa [Fin.sum_univ_succ,extResidue,Matrix.fromBlocks_multiply,activeProjector,residue,
      Matrix.add_apply,Matrix.smul_apply,add_assoc] using E
 all_goals simp [Fin.sum_univ_succ,extResidue,Matrix.fromBlocks_multiply,activeProjector]

theorem no_cross_gauge(k n:ℕ)
 (U:Matrix (Fin (k+2)⊕Fin n) (Fin (k+2)⊕Fin n) ℂ)
 (h:∀i:Fin 3,U*extResidue (k+2) n i=extResidue (k+2) n i*U):
 U.toBlocks₁₂=0 ∧ U.toBlocks₂₁=0:=by
 let Q:=activeProjector (k+2) n
 have J:U*((((k+2:ℂ)^2-1)/4) • Q)=((((k+2:ℂ)^2-1)/4) • Q)*U:=by
  change U*((((k+2:ℂ)^2-1)/4) • activeProjector (k+2) n)=_
  rw [show ((((k+2:ℂ)^2-1)/4) • activeProjector (k+2) n)=
    ∑i:Fin 3,extResidue (k+2) n i*extResidue (k+2) n i by simpa only [Nat.cast_add,Nat.cast_ofNat] using (ext_casimir (k+2) n).symm]
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc
   _=(U*extResidue (k+2) n i)*extResidue (k+2) n i:=by rw [Matrix.mul_assoc]
   _=(extResidue (k+2) n i*U)*extResidue (k+2) n i:=by rw [h i]
   _=extResidue (k+2) n i*(U*extResidue (k+2) n i):=by rw [Matrix.mul_assoc]
   _=extResidue (k+2) n i*(extResidue (k+2) n i*U):=by rw [h i]
   _=_:=by rw [Matrix.mul_assoc]
 have hNZ:((k+2:ℂ)^2-1)/4≠0:=by
  have hk:0≤(k:ℝ):=by positivity
  have E:0<((k+2:ℝ)^2-1)/4:=by nlinarith [sq_nonneg (k:ℝ)]
  exact_mod_cast E.ne'
 rw [Matrix.mul_smul,Matrix.smul_mul] at J
 have H:=smul_right_injective _ hNZ J
 rw [←Matrix.fromBlocks_toBlocks U] at H
 have H':(0:Matrix (Fin (k+2)) (Fin n) ℂ)=U.toBlocks₁₂∧U.toBlocks₂₁=0:=by
  simpa [Q,activeProjector,Matrix.fromBlocks_multiply] using H
 exact ⟨H'.1.symm,H'.2⟩

#print axioms residue_hermitian
#print axioms residue_traceless
#print axioms no_cross_gauge
end AdS5CFT4.SUSY.RankWallFields
