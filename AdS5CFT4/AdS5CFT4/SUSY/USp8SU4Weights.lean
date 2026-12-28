import AdS5CFT4.SUSY.USp8BranchCoefficients
/-! Actual diagonal of SU4 × U1 inside the complexified paired
torus, with determinant-one fundamental weights u. Evaluate
elementary exterior characters literally, including the reciprocal
dual and the U1 powers. Unit modulus is only needed for compact
group interpretation, not the Laurent polynomial identities. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Polynomial
def elem(b:Fin 4→ℂ)(k:ℕ):ℂ:=(poly4 b).coeff (4-k)
def c1(b:Fin 4→ℂ):ℂ:=b 0+b 1+b 2+b 3
def c2(b:Fin 4→ℂ):ℂ:=b 0*b 1+b 0*b 2+b 0*b 3+b 1*b 2+b 1*b 3+b 2*b 3
def c3(b:Fin 4→ℂ):ℂ:=b 0*b 1*b 2+b 0*b 1*b 3+b 0*b 2*b 3+b 1*b 2*b 3
def c4(b:Fin 4→ℂ):ℂ:=b 0*b 1*b 2*b 3
lemma elem_one(b:Fin 4→ℂ):elem b 1=c1 b:=by
 simp [elem,c1,poly4,Fin.prod_univ_four,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,Polynomial.coeff_C,Polynomial.coeff_X] <;>ring
lemma elem_two(b:Fin 4→ℂ):elem b 2=c2 b:=by
 simp [elem,c2,poly4,Fin.prod_univ_four,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,Polynomial.coeff_C,Polynomial.coeff_X] <;>ring
lemma elem_three(b:Fin 4→ℂ):elem b 3=c3 b:=by
 simp [elem,c3,poly4,Fin.prod_univ_four,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,Polynomial.coeff_C,Polynomial.coeff_X] <;>ring
lemma elem_four(b:Fin 4→ℂ):elem b 4=c4 b:=by
 simp [elem,c4,poly4,Fin.prod_univ_four,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,Polynomial.coeff_C,Polynomial.coeff_X] <;>ring
def dualWeights(b:Fin 4→ℂ):Fin 4→ℂ:=fun i=>(b i)⁻¹
def determinantOne(b:Fin 4→ℂ):Prop:=c4 b=1
lemma nonzero_weight(b:Fin 4→ℂ)(h:determinantOne b)(i:Fin 4):b i≠0:=by
 intro hi
 unfold determinantOne c4 at h
 fin_cases i <;> simp_all
lemma dual_one(b:Fin 4→ℂ)(h:determinantOne b):c1 (dualWeights b)=c3 b:=by
 have h0:=nonzero_weight b h 0
 have h1:=nonzero_weight b h 1
 have h2:=nonzero_weight b h 2
 have h3:=nonzero_weight b h 3
 unfold determinantOne c4 at h
 have R0:(b 0)⁻¹=b 1*b 2*b 3:=by field_simp;linear_combination -h
 have R1:(b 1)⁻¹=b 0*b 2*b 3:=by field_simp;linear_combination -h
 have R2:(b 2)⁻¹=b 0*b 1*b 3:=by field_simp;linear_combination -h
 have R3:(b 3)⁻¹=b 0*b 1*b 2:=by field_simp;linear_combination -h
 simp only [c1,c3,dualWeights,R0,R1,R2,R3]
 ring
lemma dual_det(b:Fin 4→ℂ)(h:determinantOne b):determinantOne (dualWeights b):=by
 unfold determinantOne c4 dualWeights at *
 calc
  _=(b 0*b 1*b 2*b 3)⁻¹:=by rw [mul_inv_rev,mul_inv_rev,mul_inv_rev];ring
  _=1:=by rw [h,inv_one]
lemma dual_invol(b:Fin 4→ℂ):dualWeights (dualWeights b)=b:=by
 ext i;simp [dualWeights]
lemma dual_three(b:Fin 4→ℂ)(h:determinantOne b):c3 (dualWeights b)=c1 b:=by
 rw [←dual_one _ (dual_det b h),dual_invol]
lemma dual_two(b:Fin 4→ℂ)(h:determinantOne b):c2 (dualWeights b)=c2 b:=by
 have h0:=nonzero_weight b h 0
 have h1:=nonzero_weight b h 1
 have h2:=nonzero_weight b h 2
 have h3:=nonzero_weight b h 3
 unfold determinantOne c4 at h
 have R01:(b 0)⁻¹*(b 1)⁻¹=b 2*b 3:=by field_simp;linear_combination -h
 have R02:(b 0)⁻¹*(b 2)⁻¹=b 1*b 3:=by field_simp;linear_combination -h
 have R03:(b 0)⁻¹*(b 3)⁻¹=b 1*b 2:=by field_simp;linear_combination -h
 have R12:(b 1)⁻¹*(b 2)⁻¹=b 0*b 3:=by field_simp;linear_combination -h
 have R13:(b 1)⁻¹*(b 3)⁻¹=b 0*b 2:=by field_simp;linear_combination -h
 have R23:(b 2)⁻¹*(b 3)⁻¹=b 0*b 1:=by field_simp;linear_combination -h
 simp only [c2,dualWeights,R01,R02,R03,R12,R13,R23]
 ring
def paired(t:ℂ)(b:Fin 4→ℂ):I8→ℂ:=
 fun j=>Fin.addCases (motive:=fun _=>ℂ) (fun i=>t*b i) (fun i=>t⁻¹*(b i)⁻¹) j
lemma paired_p(t:ℂ)(b:Fin 4→ℂ)(i:Fin 4):paired t b (p i)=t*b i:=by simp [paired,p]
lemma paired_m(t:ℂ)(b:Fin 4→ℂ)(i:Fin 4):paired t b (m i)=t⁻¹*(b i)⁻¹:=by simp only [paired,m,Fin.addCases_right]
lemma paired_product(t:ℂ)(ht:t≠0)(b:Fin 4→ℂ)(h:determinantOne b)(i:Fin 4):
 paired t b (p i)*paired t b (m i)=1:=by
 rw [paired_p,paired_m]
 have hi:=nonzero_weight b h i
 field_simp
theorem paired_eplus(t:ℂ)(b:Fin 4→ℂ):
 eplus (paired t b) 1=t*c1 b ∧
 eplus (paired t b) 2=t^2*c2 b ∧
 eplus (paired t b) 3=t^3*c3 b ∧
 eplus (paired t b) 4=t^4*c4 b:=by
 change elem (fun i=>paired t b (p i)) 1=_∧elem _ 2=_∧elem _ 3=_∧elem _ 4=_
 simp [paired_p,elem_one,elem_two,elem_three,elem_four,c1,c2,c3,c4]
 constructor
 · ring
 constructor
 · ring
 constructor <;>ring
theorem paired_eminus(t:ℂ)(b:Fin 4→ℂ):
 eminus (paired t b) 1=t⁻¹*c1 (dualWeights b) ∧
 eminus (paired t b) 2=(t⁻¹)^2*c2 (dualWeights b) ∧
 eminus (paired t b) 3=(t⁻¹)^3*c3 (dualWeights b) ∧
 eminus (paired t b) 4=(t⁻¹)^4*c4 (dualWeights b):=by
 change elem (fun i=>paired t b (m i)) 1=_∧elem _ 2=_∧elem _ 3=_∧elem _ 4=_
 simp [paired_m,elem_one,elem_two,elem_three,elem_four,c1,c2,c3,c4,dualWeights]
 constructor
 · ring
 constructor
 · ring
 constructor <;>ring
#print axioms dual_two
#print axioms paired_product
#print axioms paired_eplus
#print axioms paired_eminus
end AdS5CFT4.SUSY.USp8
