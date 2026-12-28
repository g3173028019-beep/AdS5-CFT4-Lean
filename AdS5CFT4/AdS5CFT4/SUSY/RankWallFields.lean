import AdS5CFT4.Localization.RankJumpNahm
/-! Literal finite-rank Nahm pole (three noncommuting Hermitian
scalar fields) on the positive side of a D3-D5 interface.
Re-use the previously kernel-checked irreducible SU2 matrices
and actual coordinate derivatives, not a commuting residue.
The zero spectator block extends to arbitrary larger color rank;
no distributional product through x³=0 is defined.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.RankWallFields
open AdS5CFT4.Localization.RankJumpNahm

def residue(k:ℕ):Fin 3→M k:=![X k,Y k,Z k]
def next(i:Fin 3):Fin 3:=![1,2,0] i
def next2(i:Fin 3):Fin 3:=![2,0,1] i
theorem residue_comm(k:ℕ)(i:Fin 3):
 AdS5CFT4.Localization.RankJumpNahm.comm (residue k (next i)) (residue k (next2 i))=Complex.I • residue k i:=by
 fin_cases i
 · exact YZ
 · exact ZX
 · exact XY
def field(k:ℕ)(i:Fin 3)(z:ℝ):M k:=phi (residue k i) z
def fieldD(k:ℕ)(i:Fin 3)(z:ℝ):M k:=Complex.I • AdS5CFT4.Localization.RankJumpNahm.comm (field k (next i) z) (field k (next2 i) z)
theorem actual_nahm(k:ℕ)(i:Fin 3){z:ℝ}(hz:z≠0):
 HasDerivAt (field k i) (fieldD k i z) z:=
 nahm (residue_comm k i) hz
theorem actual_d_formula(k:ℕ)(i:Fin 3)(z:ℝ):
 fieldD k i z= (-(z:ℂ)⁻¹^2) • residue k i:=by
 unfold fieldD field phi AdS5CFT4.Localization.RankJumpNahm.comm
 simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_sub]
 rw [←AdS5CFT4.Localization.RankJumpNahm.comm,residue_comm,smul_smul]
 congr 1
 calc
  _=Complex.I^2*(z:ℂ)⁻¹^2:=by ring
  _=_:=by rw [Complex.I_sq];ring
theorem homogeneity(k:ℕ)(i:Fin 3){z:ℝ}(hz:z≠0):
 (z:ℂ) • fieldD k i z= -(field k i z):=by
 rw [actual_d_formula,field,phi,smul_smul,←neg_smul]
 congr 1
 have H:(z:ℂ)≠0:=by exact_mod_cast hz
 field_simp [H]
theorem actual_pole(k:ℕ)(i:Fin 3){z:ℝ}(hz:z≠0):
 (z:ℂ) • field k i z=residue k i:=by
 rw [field,phi,smul_smul]
 have H:(z:ℂ)≠0:=by exact_mod_cast hz
 rw [mul_inv_cancel₀ H,one_smul]

def extendedField(k n:ℕ)(i:Fin 3)(z:ℝ):Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℂ:=
 fromBlocks (field k i z) 0 0 0
def extendedD(k n:ℕ)(i:Fin 3)(z:ℝ):Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℂ:=
 fromBlocks (fieldD k i z) 0 0 0
theorem extended_nahm_value(k n:ℕ)(i:Fin 3)(z:ℝ):
 Complex.I • (extendedField k n (next i) z*extendedField k n (next2 i) z-
   extendedField k n (next2 i) z*extendedField k n (next i) z)=extendedD k n i z:=by
 simp [extendedD,extendedField,fieldD,AdS5CFT4.Localization.RankJumpNahm.comm,Matrix.fromBlocks_multiply,sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add,
   Matrix.fromBlocks_smul]

lemma Xdiag(k:ℕ)(j:Fin k):X k j j=0:=by simp [X,E,F]
lemma Ydiag(k:ℕ)(j:Fin k):Y k j j=0:=by simp [Y,E,F]
lemma residue00_zero(k:ℕ):
 residue (k+2) 0 0 0=0 ∧ residue (k+2) 1 0 0=0:=⟨Xdiag _ _,Ydiag _ _⟩
lemma residue00_nonzero(k:ℕ):residue (k+2) 2 0 0≠0:=by
 change Z (k+2) 0 0≠0
 rw [Z,diagonal_apply_eq]
 have E:t (k+2) 0=((k:ℝ)+1)/2:=by
  simp [t];push_cast;ring
 rw [E]
 exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
theorem derivative00(k:ℕ){z:ℝ}(hz:z≠0):
 fieldD (k+2) 0 z 0 0=0 ∧ fieldD (k+2) 1 z 0 0=0 ∧ fieldD (k+2) 2 z 0 0≠0:=by
 simp only [actual_d_formula,Matrix.smul_apply,smul_eq_mul]
 have H:(z:ℂ)≠0:=by exact_mod_cast hz
 simp only [(residue00_zero k).1,(residue00_zero k).2,mul_zero,true_and]
 exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero H))) (residue00_nonzero k)

#print axioms actual_nahm
#print axioms homogeneity
#print axioms actual_pole
#print axioms extended_nahm_value
#print axioms derivative00
end AdS5CFT4.SUSY.RankWallFields
