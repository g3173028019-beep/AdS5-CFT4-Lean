import AdS5CFT4.Localization.SphereComplexColor
/-! # Actual polynomial moments of two complex linear forms on a real pair
Used for the three-insertion degeneracy-free separated correlation.
All coefficients and all actual real Gaussian moments are
retained; two finite binomial sums are integrated by Fubini.
-/
open Complex MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SpherePairBilinear
open SphereComplexColor SphereGaussianPair

def linear (a b:ℂ)(p:P):ℂ:=a*(p.1:ℂ)+b*(p.2:ℂ)
def factor(a b:ℂ)(m i:ℕ):ℂ:=(m.choose i:ℂ)*a^i*b^(m-i)
def coeff(a b c d:ℂ)(m n i j:ℕ):ℂ:=factor a b m i*factor c d n j

theorem point(a b c d:ℂ)(m n:ℕ)(p:P):
    linear a b p^m*linear c d p^n=
      ∑i∈range (m+1),∑j∈range (n+1),coeff a b c d m n i j*cm (i+j) (m-i+(n-j)) p:=by
  unfold linear
  rw [add_pow,add_pow,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold coeff factor cm mono
  push_cast
  simp only [mul_pow,pow_add]
  ring

theorem summand_i(a b c d:ℂ)(m n i j:ℕ):
    Integrable (fun p:P ↦coeff a b c d m n i j*cm (i+j) (m-i+(n-j)) p) μ:=
  (cm_i _ _).const_mul _

theorem integrable(a b c d:ℂ)(m n:ℕ):
    Integrable (fun p:P ↦linear a b p^m*linear c d p^n) μ:=by
  simp_rw [point]
  exact integrable_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦summand_i a b c d m n i j))

def gm(j:ℕ):ℂ:=(∫u:ℝ,u^j ∂stdGaussian:ℝ)
theorem gm0:gm 0=1:=by rw [gm,m0,ofReal_one]
theorem gm1:gm 1=0:=by rw [gm,m1,ofReal_zero]
theorem gm2:gm 2=1:=by rw [gm,m2,ofReal_one]
theorem gm3:gm 3=0:=by rw [gm,m3,ofReal_zero]
theorem gm4:gm 4=3:=by simp [gm,m4]
theorem m5:(∫u:ℝ,u^5 ∂stdGaussian)=0:=by
  rw [SphereGaussianPair.moment]
  have H:=tiltedMoment_recurrence 3 0
  have E:tiltedMoment 3 0=0:=by rw [←SphereGaussianPair.moment,m3]
  norm_num [E] at H ⊢
  exact H
theorem m6:(∫u:ℝ,u^6 ∂stdGaussian)=15:=by
  rw [SphereGaussianPair.moment]
  have H:=tiltedMoment_recurrence 4 0
  have E:tiltedMoment 4 0=3:=by rw [←SphereGaussianPair.moment,m4]
  norm_num [E] at H ⊢
  exact H
theorem gm5:gm 5=0:=by rw [gm,m5,ofReal_zero]
theorem gm6:gm 6=15:=by simp [gm,m6]

theorem actual(a b c d:ℂ)(m n:ℕ):
    (∫p:P,linear a b p^m*linear c d p^n ∂μ)=
      ∑i∈range (m+1),∑j∈range (n+1),coeff a b c d m n i j*gm (i+j)*gm (m-i+(n-j)):=by
  simp_rw [point]
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦summand_i a b c d m n i j))]
  simp only [integral_finsetSum _ (fun j _ ↦summand_i a b c d _ _ _ j)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul,cm_int,gm,gm]
  ring

#print axioms actual
#print axioms gm6
end AdS5CFT4.Localization.SpherePairBilinear
