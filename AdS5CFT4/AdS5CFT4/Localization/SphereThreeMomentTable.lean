import AdS5CFT4.Localization.SpherePairBilinear
import AdS5CFT4.Localization.SphereThreeGaussian
/-! # Actual measured small-moment tables for two local insertions
L=iU+V is null, whereas P=W+iZ and M=W-iZ have PM=2.
Evaluate the actual polynomial moments required in the Wilson
two-rung insertion times two distinct quadratic local insertions,
including the vanishing X²L⁴ and the surviving P²M²=8.
-/
open Complex MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereThreeMomentTable
open SpherePairBilinear SphereGaussianPair SphereComplexGaussian

def L(p:P):ℂ:=linear Complex.I 1 p
def plus(p:P):ℂ:=linear 1 Complex.I p
def minus(p:P):ℂ:=linear 1 (-Complex.I) p

theorem local_left_i(a:ℝ)(j n:ℕ):Integrable (fun p:P ↦(X a p)^j*L p^n) μ:=by
  have H(p:P):X a p=linear (a:ℂ) 0 p:=by simp [X,linear]
  simp_rw [H,L]
  exact integrable _ _ _ _ _ _

theorem local_right_i(j k:ℕ):Integrable (fun p:P ↦plus p^j*minus p^k) μ:=
  integrable _ _ _ _ _ _

theorem conjugate_table(j k:Fin 3):
    (∫p:P,plus p^(j:ℕ)*minus p^(k:ℕ) ∂μ)=
      if j=k then if j=0 then 1 else if j=1 then 2 else 8 else 0:=by
  unfold plus minus
  rw [actual]
  fin_cases j <;> fin_cases k <;>
    norm_num [coeff,factor,Finset.sum_range_succ,gm0,gm1,gm2,gm3,gm4,pow_succ] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem left_zero(n:Fin 5):
    (∫p:P,(X (0:ℝ) p)^0*L p^(n:ℕ) ∂μ)=if n=0 then 1 else 0:=by
  have H(p:P):L p=Y 1 p:=by unfold L linear Y;norm_num
  simp_rw [pow_zero,one_mul,H]
  fin_cases n
  · simp
  all_goals
    apply SphereComplexMoment.no_self_contractions (a:=0) (b:=1)
    decide

theorem left_two(a:ℝ)(n:Fin 5):
    (∫p:P,(X a p)^2*L p^(n:ℕ) ∂μ)=
      if n=0 then (a:ℂ)^2 else if n=2 then -2*(a:ℂ)^2 else 0:=by
  have H(p:P):X a p=linear (a:ℂ) 0 p:=by simp [X,linear]
  simp_rw [H,L]
  rw [actual]
  have I4:Complex.I^4=1:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num
  have I3:Complex.I^3= -Complex.I:=by rw [show (3:ℕ)=2+1 by decide,pow_add,Complex.I_sq];ring
  fin_cases n <;>
    norm_num [coeff,factor,Finset.sum_range_succ,gm0,gm1,gm2,gm3,gm4,gm5,gm6,pow_succ] <;>
    try ring_nf
  all_goals norm_num [Complex.I_sq,I4,I3,show Nat.choose 4 2=6 by decide] <;> ring

#print axioms conjugate_table
#print axioms left_two
end AdS5CFT4.Localization.SphereThreeMomentTable
