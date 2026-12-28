import AdS5CFT4.Protected.BKSLongRelativePhysical
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open scoped Classical BigOperators ComplexConjugate
variable {N:ℕ}
def ncRelPacket(N:ℕ)(v:Fin 3→ℂ):Poly 2 N:=∑i:Fin 3,C (v i)*ncRelBasis N i
lemma ncRelPacket_read(v:Fin 3→ℂ):ncRelPacket N v=ncAllRankState N (ncRelV (N:ℂ)*ᵥv):=by
 unfold ncRelPacket ncRelBasis ncAllRankState
 simp only [Fin.sum_univ_three,Matrix.mulVec,dotProduct,map_add,map_mul];ring
lemma ncRelPacket_cover(hN:4≤N)(w:Fin 3→ℂ):∃v,ncRelPacket N v=ncAllRankState N w:=by
 have T:(4:ℝ)≤N:=by exact_mod_cast hN
 have E:(N:ℂ)^2-4≠0:=by exact_mod_cast (show (N:ℝ)^2-4≠0 by nlinarith)
 have H:(ncRelV (N:ℂ)).det≠0:=by rw [ncRelV_det];exact mul_ne_zero (mul_ne_zero (by norm_num) E) (pow_ne_zero 2 (ncDen_nonzero (N:=N) (by omega)))
 have U:IsUnit (ncRelV (N:ℂ)):=(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr H)
 obtain ⟨v,hv⟩:=Matrix.mulVec_surjective_iff_isUnit.mpr U w
 exact ⟨v,by rw [ncRelPacket_read,hv]⟩
def ncRelE2(F:Poly 2 N):ℝ:=(Gaussian.inner F (D2 0 1 F)).re
def ncRelE4(F:Poly 2 N):ℝ:=(Gaussian.inner F (D4 F)).re
lemma ncRelE2_pos(F:Poly 2 N)(h:D2 0 1 F≠0):0<ncRelE2 F:=by
 have H0:AdS5CFT4.Perturbative.HolomorphicFterm.H F≠0:=by intro Z;apply h;rw [actual_BKS_D2_H,Z,mul_zero]
 obtain ⟨e,he⟩:∃e,AdS5CFT4.Perturbative.HolomorphicFterm.low e F≠0:=by
   by_contra! E;exact H0 ((AdS5CFT4.Perturbative.HolomorphicFterm.actual_kernel F).mpr E)
 unfold ncRelE2
 rw [←actual_ncD2_hermitian,actual_BKS_D2_H,show 2*AdS5CFT4.Perturbative.HolomorphicFterm.H F=2•AdS5CFT4.Perturbative.HolomorphicFterm.H F by simp [nsmul_eq_mul],inner_nsmul_actual,AdS5CFT4.Perturbative.HolomorphicFterm.actual_gram]
 norm_num [Complex.mul_re,Complex.re_sum]
 have P:0<∑i, (Gaussian.inner (AdS5CFT4.Perturbative.HolomorphicFterm.low i F) (AdS5CFT4.Perturbative.HolomorphicFterm.low i F)).re := Finset.sum_pos' (fun i _=>AdS5CFT4.Perturbative.HolomorphicFterm.gaussian_nonneg _) ⟨e,Finset.mem_univ _,Gaussian.self_pos _ he⟩
 positivity
lemma ncRelE2_nonneg(F:Poly 2 N):0≤ncRelE2 F:=by
 by_cases h:D2 0 1 F=0
 · rw [ncRelE2,h,ncAll_zero_right];norm_num
 · exact (ncRelE2_pos F h).le
lemma ncRelOff(hN:2≤N)(i j:Fin 3)(h:i≠j):Gaussian.inner (ncRelBasis N i) (D2 0 1 (ncRelBasis N j))=0:=by rw [actual_ncRelBasis_D2Gram hN];simp [Matrix.smul_apply,Matrix.diagonal_apply,h]
lemma ncRelPacket_D2(v:Fin 3→ℂ):D2 0 1 (ncRelPacket N v)=∑i:Fin 3,C (v i)*D2 0 1 (ncRelBasis N i):=by simp only [ncRelPacket,Fin.sum_univ_three,ncD2_add,bks_D2_C]
lemma ncRelPacket_D4(v:Fin 3→ℂ):D4 (ncRelPacket N v)=∑i:Fin 3,C (v i)*D4 (ncRelBasis N i):=by simp only [ncRelPacket,Fin.sum_univ_three,ncD4_add,bks_D4_C]
lemma ncRelGramSum(v:Fin 3→ℂ)(g:Fin 3→Poly 2 N)(h:∀i j:Fin 3,i≠j→Gaussian.inner (ncRelBasis N i) (g j)=0):Gaussian.inner (ncRelPacket N v) (∑j:Fin 3,C (v j)*g j)=∑i:Fin 3,conj (v i)*(v i*Gaussian.inner (ncRelBasis N i) (g i)):=by
 rw [ncRelPacket,inner_sum_left]
 simp only [inner_const_mul_actual_left,inner_sum_right,inner_const_mul_actual_right]
 apply sum_congr rfl;intro i _
 rw [sum_eq_single i]
 · ring
 · intro j _ hij;rw [h i j (Ne.symm hij),mul_zero,mul_zero]
 · simp
def ncRelSq(z:ℂ):ℝ:=z.re^2+z.im^2
lemma ncRelSq_nonneg(z:ℂ):0≤ncRelSq z:=by unfold ncRelSq;positivity
lemma ncRel_re_mul(z w:ℂ):(conj z*(z*w)).re=ncRelSq z*w.re:=by simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,ncRelSq];ring
def ncRelRateR(n:ℝ):Fin 3→ℝ:=![-2*n,-4*(n-1),-4*(n+1)]
lemma ncRelRate_cast(N:ℕ)(i:Fin 3):ncRelRate (N:ℂ) i=(ncRelRateR (N:ℝ) i:ℂ):=by fin_cases i <;>simp [ncRelRate,ncRelRateR]
theorem actual_ncRelE2_sum(hN:2≤N)(v:Fin 3→ℂ):ncRelE2 (ncRelPacket N v)=∑i:Fin 3,ncRelSq (v i)*ncRelE2 (ncRelBasis N i):=by
 unfold ncRelE2
 rw [ncRelPacket_D2,ncRelGramSum v (fun i=>D2 0 1 (ncRelBasis N i)) (ncRelOff hN),Complex.re_sum]
 simp_rw [ncRel_re_mul]
theorem actual_ncRelE4_sum(hN:2≤N)(v:Fin 3→ℂ):ncRelE4 (ncRelPacket N v)=∑i:Fin 3,ncRelSq (v i)*(ncRelRateR (N:ℝ) i*ncRelE2 (ncRelBasis N i)):=by
 have G(i j:Fin 3)(h:i≠j):Gaussian.inner (ncRelBasis N i) (D4 (ncRelBasis N j))=0:=by rw [actual_ncRelBasis_D4 (by omega),inner_const_mul_actual_right,ncRelOff hN i j h,mul_zero]
 unfold ncRelE4
 rw [ncRelPacket_D4,ncRelGramSum v (fun i=>D4 (ncRelBasis N i)) G,Complex.re_sum]
 apply sum_congr rfl;intro i _
 rw [actual_ncRelBasis_D4 (by omega),inner_const_mul_actual_right,ncRel_re_mul,ncRelRate_cast]
 simp [Complex.mul_re,ncRelE2]
theorem actual_ncRel_bound(hN:4≤N)(w:Fin 3→ℂ): -4*((N:ℝ)+1)*ncRelE2 (ncAllRankState N w)≤ncRelE4 (ncAllRankState N w)∧ncRelE4 (ncAllRankState N w)≤ -2*(N:ℝ)*ncRelE2 (ncAllRankState N w):=by
 obtain ⟨v,hv⟩:=ncRelPacket_cover hN w
 rw [←hv,actual_ncRelE2_sum (by omega),actual_ncRelE4_sum (by omega),mul_sum,mul_sum]
 have n4:(4:ℝ)≤N:=by exact_mod_cast hN
 have L(i:Fin 3): -4*((N:ℝ)+1)≤ncRelRateR (N:ℝ) i:=by fin_cases i <;>norm_num [ncRelRateR] <;>linarith
 have U(i:Fin 3):ncRelRateR (N:ℝ) i≤ -2*(N:ℝ):=by fin_cases i <;>norm_num [ncRelRateR] <;>linarith
 constructor <;>apply sum_le_sum <;>intro i _
 · have T:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (L i) (ncRelE2_nonneg (ncRelBasis N i))) (ncRelSq_nonneg (v i));convert T using 1 <;>ring
 · have T:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (U i) (ncRelE2_nonneg (ncRelBasis N i))) (ncRelSq_nonneg (v i));convert T using 1 <;>ring
theorem actual_ncRel_truncated_pos(hN:4≤N)(w:Fin 3→ℂ)(t:ℝ)(ht:0≤t)(hs:4*((N:ℝ)+1)*t≤1):0≤ncRelE2 (ncAllRankState N w)+t*ncRelE4 (ncAllRankState N w):=by
 have T:=mul_le_mul_of_nonneg_left (actual_ncRel_bound hN w).1 ht
 have S0:=mul_le_mul_of_nonneg_right hs (ncRelE2_nonneg (ncAllRankState N w))
 nlinarith
theorem actual_ncRel_critical(hN:4≤N):D2 0 1 (ncRelBasis N 2)+C (1/(4*((N:ℂ)+1)))*D4 (ncRelBasis N 2)=0 ∧ D2 0 1 (ncRelBasis N 2)≠0:=by
 refine ⟨?_,actual_ncRel_D2_nonzero hN 2⟩
 rw [actual_ncRelBasis_D4 (by omega),←mul_assoc,←map_mul]
 have T:(1/(4*((N:ℂ)+1)))*ncRelRate (N:ℂ) 2= -1:=by
   change 1/(4*((N:ℂ)+1))*(-4*((N:ℂ)+1))= -1
   have H:4*((N:ℂ)+1)≠0:=by exact_mod_cast (show (4:ℝ)*((N:ℝ)+1)≠0 from (show 0<(4:ℝ)*((N:ℝ)+1) by positivity).ne')
   rw [show -4*((N:ℂ)+1)= -(4*((N:ℂ)+1)) by ring,mul_neg,div_mul_cancel₀ _ H] <;> ring
 rw [T];simp
#print axioms actual_ncRel_bound
#print axioms actual_ncRel_truncated_pos
#print axioms actual_ncRel_critical
end AdS5CFT4.Protected.TwoLoopBPS
