import AdS5CFT4.Localization.RankJumpNahm

/-! Actual quadratic color operator of the uncondensed
transverse scalars φ4,φ5,φ6 about the rank-jump fuzzy funnel.
The original SYM quartic commutator potential gives
Σ_i [φ_i^cl,[φ_i^cl,W]] on such a fluctuation (the scalar
kinetic normalization and background-gauge quadratic
reduction as in Buhl-Mortensen et al. 1606.01886 §2).
We measure the full finite rectangular blocks; no guessed
mass or large-k limit is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectEasy
open Matrix AdS5CFT4.Localization.RankJumpNahm

abbrev Full(k n:ℕ):=Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℂ
abbrev Upper(k n:ℕ):=Matrix (Fin k) (Fin n) ℂ
abbrev Lower(k n:ℕ):=Matrix (Fin n) (Fin k) ℂ
def block(k n:ℕ)(T:M k):Full k n:=fromBlocks T 0 0 0
def off(k n:ℕ)(A:Upper k n)(B:Lower k n):Full k n:=fromBlocks 0 A B 0
def bracket {k n:ℕ}(U V:Full k n):Full k n:=U*V-V*U

theorem off_add(k n:ℕ)(A C:Upper k n)(B D:Lower k n):
    off k n (A+C) (B+D)=off k n A B+off k n C D:=by
  apply Matrix.ext; intro i j; cases i <;> cases j <;>simp [off,Matrix.fromBlocks]

theorem off_smul(k n:ℕ)(a:ℂ)(A:Upper k n)(B:Lower k n):
    off k n (a • A) (a • B)=a • off k n A B:=by
  apply Matrix.ext; intro i j;cases i <;>cases j <;>simp [off,Matrix.fromBlocks]

theorem bracket_block(k n:ℕ)(T:M k)(A:Upper k n)(B:Lower k n):
    bracket (block k n T) (off k n A B)=off k n (T*A) (-(B*T)):=by
  unfold bracket block off
  simp only [Matrix.fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add]
  apply Matrix.ext;intro i j;cases i <;>cases j <;>simp [Matrix.fromBlocks]

theorem double_block(k n:ℕ)(T:M k)(A:Upper k n)(B:Lower k n):
    bracket (block k n T) (bracket (block k n T) (off k n A B))=
      off k n ((T*T)*A) (B*(T*T)):=by
  rw [bracket_block,bracket_block,Matrix.mul_assoc,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]

def Mass(k n:ℕ)(z:ℝ)(W:Full k n):Full k n:=
  bracket (block k n ((-(z:ℂ)⁻¹) • X k)) (bracket (block k n ((-(z:ℂ)⁻¹) • X k)) W)+
  bracket (block k n ((-(z:ℂ)⁻¹) • Y k)) (bracket (block k n ((-(z:ℂ)⁻¹) • Y k)) W)+
  bracket (block k n ((-(z:ℂ)⁻¹) • Z k)) (bracket (block k n ((-(z:ℂ)⁻¹) • Z k)) W)

theorem scaled_casimir(k:ℕ)(a:ℂ):
    (a • X k)*(a • X k)+(a • Y k)*(a • Y k)+(a • Z k)*(a • Z k)=
      (a^2*(((k:ℂ)^2-1)/4)) • (1:M k):=by
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_add]
  rw [casimir,smul_smul]
  simp only [pow_two]

/-- Every original upper/lower rectangular matrix degree
of freedom, including the Hermitian physical choice
B=Aᴴ, has the exact easy scalar mass. -/
theorem true_offdiag_mass(k n:ℕ)(z:ℝ)(A:Upper k n)(B:Lower k n):
    Mass k n z (off k n A B)=
      (((z:ℂ)⁻¹)^2*(((k:ℂ)^2-1)/4)) • off k n A B:=by
  unfold Mass
  simp only [double_block,←off_add,←Matrix.add_mul,←Matrix.mul_add]
  rw [scaled_casimir,neg_sq]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,off_smul]

theorem Hermitian_offdiag_mass(k n:ℕ)(z:ℝ)(A:Upper k n):
    Mass k n z (off k n A Aᴴ)=
      (((z:ℂ)⁻¹)^2*(((k:ℂ)^2-1)/4)) • off k n A Aᴴ:=
  true_offdiag_mass k n z A Aᴴ

#print axioms true_offdiag_mass
#print axioms Hermitian_offdiag_mass
end AdS5CFT4.Perturbative.DefectEasy
