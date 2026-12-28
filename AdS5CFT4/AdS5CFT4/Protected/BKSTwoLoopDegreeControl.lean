import AdS5CFT4.Protected.BKSCubicGradientBound
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open AdS5CFT4.Protected.MultiFlavorJM (scalarPairLow)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left)
open scoped Classical BigOperators
variable {N J:ℕ}
lemma bks_low_homogeneous(F:Poly 2 N)(h:F.IsHomogeneous J)(i j:Fin N):(scalarPairLow 0 1 (i,j) F).IsHomogeneous (J-2):=by
 unfold scalarPairLow
 apply IsHomogeneous.sum
 intro k _
 have A:(pderiv (1,k,j) (pderiv (0,i,k) F)).IsHomogeneous (J-1-1):=(h.pderiv (i:=(0,i,k))).pderiv
 have B:(pderiv (0,k,j) (pderiv (1,i,k) F)).IsHomogeneous (J-1-1):=(h.pderiv (i:=(1,i,k))).pderiv
 simpa [Nat.sub_sub] using A.sub B
theorem actual_homogeneous_grad_norm(F:Poly 2 N)(h:F.IsHomogeneous J):
 (∑e:Coord 2 N,bksNormSq (pderiv e F))=(J:ℝ)*bksNormSq F:=by
 have E:=congrArg (fun A:Poly 2 N=>Gaussian.inner A F) h.sum_X_mul_pderiv
 rw [inner_sum_left,inner_nsmul_actual] at E
 simp_rw [actual_adjoint] at E
 simpa [bksNormSq,Complex.re_sum,Complex.mul_re] using congrArg Complex.re E
theorem actual_lowGradient_total(F:Poly 2 N)(h:F.IsHomogeneous J):
 bksLowGradientEnergy 0 F+bksLowGradientEnergy 1 F=((J-2:ℕ):ℝ)*bksLowEnergy F:=by
 have E(i j:Fin N):(∑r:Ix N,bksNormSq (pderiv (0,r) (scalarPairLow 0 1 (i,j) F)))+(∑r:Ix N,bksNormSq (pderiv (1,r) (scalarPairLow 0 1 (i,j) F)))=
 ((J-2:ℕ):ℝ)*bksNormSq (scalarPairLow 0 1 (i,j) F):=by
   have T:=actual_homogeneous_grad_norm (scalarPairLow 0 1 (i,j) F) (bks_low_homogeneous F h i j)
   rw [Fintype.sum_prod_type,Fin.sum_univ_two] at T
   exact T
 unfold bksLowGradientEnergy bksLowEnergy
 rw [←sum_add_distrib]
 calc
  _=∑i:Fin N,∑j:Fin N,((∑r:Ix N,bksNormSq (pderiv (0,r) (scalarPairLow 0 1 (i,j) F)))+(∑r:Ix N,bksNormSq (pderiv (1,r) (scalarPairLow 0 1 (i,j) F)))):=by
    apply sum_congr rfl;intro i _;rw [sum_add_distrib]
  _=∑i:Fin N,∑j:Fin N,((J-2:ℕ):ℝ)*bksNormSq (scalarPairLow 0 1 (i,j) F):=by
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;exact E i j
  _=_:=by simp only [Finset.mul_sum]
lemma bks_onlyPair(p:AdS5CFT4.Perturbative.HolomorphicFterm.Pair (Fin 2)):p=⟨(0,1),by decide⟩:=by
 rcases p with ⟨⟨i,j⟩,h⟩;fin_cases i <;>fin_cases j <;>first | rfl | (norm_num at h)
theorem actual_BKS_D2_energy(F:Poly 2 N):(Gaussian.inner (D2 0 1 F) F).re=2*bksLowEnergy F:=by
 rw [actual_BKS_D2_H]
 have T:(2:Poly 2 N)*AdS5CFT4.Perturbative.HolomorphicFterm.H F=2•AdS5CFT4.Perturbative.HolomorphicFterm.H F:=by simp [nsmul_eq_mul]
 rw [T,inner_nsmul_actual,AdS5CFT4.Perturbative.HolomorphicFterm.actual_gram]
 have E:(∑e:AdS5CFT4.Perturbative.HolomorphicFterm.Gen (Fin 2) (Fin N),Gaussian.inner (AdS5CFT4.Perturbative.HolomorphicFterm.low e F) (AdS5CFT4.Perturbative.HolomorphicFterm.low e F))=
 ∑i:Fin N,∑j:Fin N,Gaussian.inner (scalarPairLow 0 1 (i,j) F) (scalarPairLow 0 1 (i,j) F):=by
   rw [Fintype.sum_prod_type,sum_eq_single (⟨(0,1),by decide⟩:AdS5CFT4.Perturbative.HolomorphicFterm.Pair (Fin 2))]
   · rw [Fintype.sum_prod_type];rfl
   · intro p _ ne;exact False.elim (ne (bks_onlyPair p))
   · simp
 rw [E]
 norm_num [Complex.mul_re,Complex.re_sum,bksLowEnergy,bksNormSq]
lemma actual_BKS_D2_energy_nonneg(F:Poly 2 N):0≤(Gaussian.inner (D2 0 1 F) F).re:=by
 rw [actual_BKS_D2_energy];unfold bksLowEnergy
 exact mul_nonneg (by norm_num) (sum_nonneg (fun i _=>sum_nonneg (fun j _=>bksNorm_nonneg _)))
theorem actual_BKS_D4_relative(F:Poly 2 N)(g:∀u v:Fin N,totalGauss u v F=0)(h:F.IsHomogeneous J):
 -4*(N:ℝ)*((J-2:ℕ):ℝ)*(Gaussian.inner (D2 0 1 F) F).re≤(Gaussian.inner (D4 F) F).re:=by
 have E:=add_le_add (actual_cubicEnergy_gradient_bound 0 F) (actual_cubicEnergy_gradient_bound 1 F)
 rw [←mul_add,actual_lowGradient_total F h] at E
 rw [actual_BKS_D4_gauss_re F g,actual_BKS_D2_energy]
 nlinarith
/-- Actual two-loop truncated positive form in the stated small coupling range, not all-loop convergence. -/
theorem actual_BKS_two_loop_truncated_pos(F:Poly 2 N)(g:∀u v:Fin N,totalGauss u v F=0)(h:F.IsHomogeneous J)(t:ℝ)(ht:0≤t)(hs:4*(N:ℝ)*((J-2:ℕ):ℝ)*t≤1):
 0≤t*(Gaussian.inner (D2 0 1 F) F).re+t^2*(Gaussian.inner (D4 F) F).re:=by
 have A:=mul_le_mul_of_nonneg_left (actual_BKS_D4_relative F g h) (sq_nonneg t)
 have B:=mul_le_mul_of_nonneg_right hs (mul_nonneg ht (actual_BKS_D2_energy_nonneg F))
 nlinarith
#print axioms actual_homogeneous_grad_norm
#print axioms actual_BKS_D4_relative
#print axioms actual_BKS_two_loop_truncated_pos
end AdS5CFT4.Protected.TwoLoopBPS
