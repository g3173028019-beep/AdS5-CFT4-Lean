import AdS5CFT4.SUSY.SchurAdS5Dirac
/-! Real Euclidean Poincaré coordinate X=(z,x−y) and the actual
five-dimensional Clifford slash. The radial source projector is
the explicit rank-two negative eigenspace already read from Γ₀. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open Matrix Finset Real
set_option backward.isDefEq.respectTransparency false
abbrev EC:=Fin 5→ℝ
def radiusSq(X:EC):ℝ:=∑i:Fin 5,(X i)^2
def eslash(X:EC):Mat:=∑i:Fin 5,(X i:ℂ) • Γ i
theorem radiusSq_pos(X:EC)(h:0<X 0):0<radiusSq X:=by
 exact lt_of_lt_of_le (sq_pos_of_pos h)
   (Finset.single_le_sum (fun i _=>sq_nonneg (X i)) (Finset.mem_univ (0:Fin 5)))
theorem eslash_anti(X:EC)(i:Fin 5):
 Γ i*eslash X+eslash X*Γ i=(2*(X i:ℂ)) • (1:Mat):=by
 unfold eslash
 simp only [mul_sum,sum_mul,Matrix.mul_smul,Matrix.smul_mul]
 rw [←Finset.sum_add_distrib]
 simp_rw [←smul_add,gamma_cliff]
 simp only [smul_ite,smul_zero]
 rw [Finset.sum_ite_eq]
 simp [smul_smul,mul_comm]
theorem eslash_square(X:EC):eslash X*eslash X=(radiusSq X:ℂ) • (1:Mat):=by
 have A:eslash X*eslash X=∑i:Fin 5,(X i:ℂ) • (Γ i*eslash X):=by
  calc _=(∑i:Fin 5,(X i:ℂ) • Γ i)*eslash X:=rfl
       _=_:=by simp [sum_mul,Matrix.smul_mul]
 have B:eslash X*eslash X=∑i:Fin 5,(X i:ℂ) • (eslash X*Γ i):=by
  calc _=eslash X*(∑i:Fin 5,(X i:ℂ) • Γ i):=rfl
       _=_:=by simp [mul_sum,Matrix.mul_smul]
 have E:eslash X*eslash X+eslash X*eslash X=(2:ℂ) • ((radiusSq X:ℂ) • (1:Mat)):=by
  calc _=(∑i:Fin 5,(X i:ℂ) • (Γ i*eslash X))+
       (∑i:Fin 5,(X i:ℂ) • (eslash X*Γ i)):=congrArg₂ (·+·) A B
       _=∑i:Fin 5,(X i:ℂ) • (Γ i*eslash X+eslash X*Γ i):=by
        rw [←sum_add_distrib];simp_rw [smul_add]
       _=(2:ℂ) • ((radiusSq X:ℂ) • (1:Mat)):=by
        simp_rw [eslash_anti,smul_smul]
        rw [←Finset.sum_smul]
        congr 1
        unfold radiusSq
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl;intro i _
        ring
 apply Matrix.ext;intro i j
 have Q:=congrArg (fun M:Mat=>M i j) E
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at Q ⊢
 linear_combination Q/2
def sourceProj:Mat:=Pr (-1)
theorem sourceProj_radial:Γ 0*sourceProj= -sourceProj:=by
 unfold sourceProj Pr
 rw [Matrix.mul_smul,mul_add,Matrix.mul_smul,gamma_square,mul_one]
 module
theorem slash_source_radial(X:EC):
 Γ 0*(eslash X*sourceProj)=(2*(X 0:ℂ)) • sourceProj+eslash X*sourceProj:=by
 have E:=eslash_anti X 0
 have H:=congrArg (fun M:Mat=>M*sourceProj) E
 simp only [add_mul,Matrix.smul_mul,one_mul,mul_assoc,sourceProj_radial,mul_neg] at H
 rw [←sub_eq_add_neg] at H
 exact sub_eq_iff_eq_add.mp H
theorem slash_source_square(X:EC):eslash X*(eslash X*sourceProj)=(radiusSq X:ℂ) • sourceProj:=by
 rw [←mul_assoc,eslash_square,Matrix.smul_mul,one_mul]
#print axioms eslash_anti
#print axioms eslash_square
#print axioms sourceProj_radial
#print axioms slash_source_radial
#print axioms slash_source_square
end AdS5CFT4.SUSY.SchurKK
