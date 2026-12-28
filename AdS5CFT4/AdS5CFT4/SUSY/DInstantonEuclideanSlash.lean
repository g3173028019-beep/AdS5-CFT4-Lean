import AdS5CFT4.SUSY.SchurIIBMajoranaMatrix

/-! Wick rotate the actual IIB ten-dimensional Clifford matrices,
not merely impose a positive scalar norm by hand. Euclidean
Γ^0_E=iΓ^0_L and all remaining gammas unchanged. This proves
injectivity of the actual dilatino slash for any nonzero real
orthonormal gradient. All vectors are complexified chiral IIB
data when used below; no Lorentz MW reality is imposed in
Euclidean ten dimensions. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.EuInstanton

def EΓ(i:I10):M32:=(if i=Sum.inl 0 then Complex.I else 1) • g10 i
lemma EΓ_sq(i:I10):EΓ i*EΓ i=1:=by
 unfold EΓ
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,g10_sq,smul_smul]
 by_cases h:i=Sum.inl 0
 · simp [sig10,h,Complex.I_mul_I]
 · simp [sig10,h]
lemma EΓ_anti(i j:I10)(h:i≠j):EΓ i*EΓ j= -(EΓ j*EΓ i):=by
 unfold EΓ
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,g10_anti h]
 simp only [smul_neg,smul_mul_assoc,mul_smul_comm,smul_smul]
lemma EΓ_cliff(i j:I10):
 EΓ i*EΓ j+EΓ j*EΓ i=if i=j then (2:ℂ) • (1:M32) else 0:=by
 by_cases h:i=j
 · subst j; rw [EΓ_sq,if_pos rfl,two_smul]
 · rw [if_neg h,EΓ_anti i j h,neg_add_cancel]
def slash(p:I10→ℝ):M32:=∑i:I10,(p i:ℂ) • EΓ i
def euNorm(p:I10→ℝ):ℝ:=∑i:I10,(p i)^2
lemma slash_product(p:I10→ℝ):
 slash p*slash p=∑i:I10,∑j:I10,((p i:ℂ)*(p j:ℂ)) • (EΓ i*EΓ j):=by
 unfold slash
 simp only [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [Finset.sum_comm]
 simp only [mul_comm]
theorem slash_square(p:I10→ℝ):slash p*slash p=(euNorm p:ℂ) • (1:M32):=by
 have H:slash p*slash p+slash p*slash p=(2*(euNorm p:ℂ)) • (1:M32):=by
  rw [slash_product]
  have E:(∑i:I10,∑j:I10,((p i:ℂ)*(p j:ℂ)) • (EΓ i*EΓ j))=
     ∑i:I10,∑j:I10,((p i:ℂ)*(p j:ℂ)) • (EΓ j*EΓ i):=by
   rw [Finset.sum_comm];simp [mul_comm]
  nth_rw 2 [E]
  rw [←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib,←smul_add,EΓ_cliff,smul_ite,smul_zero,smul_smul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [←Finset.sum_smul]
  congr 1
  unfold euNorm
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i hi;ring
 ext i j
 have E:=congrArg (fun M:M32=>M i j) H
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at E ⊢
 linear_combination E/2
lemma norm_pos(p:I10→ℝ)(h:p≠0):0<euNorm p:=by
 have N:∃i,p i≠0:=by
  by_contra! Q;apply h;ext i;exact Q i
 obtain ⟨i,H⟩:=N
 unfold euNorm
 exact Finset.sum_pos' (fun j hj=>sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero H⟩
theorem slash_kernel(p:I10→ℝ)(hp:p≠0)(v:S32→ℂ):slash p *ᵥ v=0↔v=0:=by
 constructor
 · intro H
   have E:=congrArg (fun u:S32→ℂ=>slash p *ᵥ u) H
   rw [Matrix.mulVec_mulVec,slash_square,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at E
   exact (smul_eq_zero.mp E).resolve_left (by exact_mod_cast (norm_pos p hp).ne')
 · rintro rfl;simp
#print axioms EΓ_cliff
#print axioms slash_square
#print axioms slash_kernel
end AdS5CFT4.SUSY.IIBSpin.EuInstanton
