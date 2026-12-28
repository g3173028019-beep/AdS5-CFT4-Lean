import AdS5CFT4.Localization.WallLineDenominator
/-! The analytic massless wall itself, with its true Weyl
denominators and the original m=0 sine-ratio coefficient
(arXiv:1401.3379 Eq.5.15) has the minuscule eigencharacter.
Real regular Cartan arguments suffice; shifted points remain
regular because of the exact denominator anti-periodicity. -/
noncomputable section
open Finset Real
open scoped Classical
namespace AdS5CFT4.Localization.WallLine
def wall{n:ℕ}(a b:V n):ℂ:=(actualMatrix a b).det/(Complex.I^(n.choose 2)*denC a*denC b)
def realV{n:ℕ}(b:Fin n→ℝ):V n:=fun i↦b i
def sineArg{n:ℕ}(b:V n)(i j:Fin n):ℂ:=((Real.pi:ℂ)*(b i-b j))*Complex.I
def coeff{n:ℕ}(b:V n)(S:Finset (Fin n)):ℂ:=
  ∏i∈S,∏j∈(univ\S),Complex.sin (-sineArg b i j)/Complex.sin (sineArg b i j)
theorem real_sinh_nonzero {x:ℝ}(X:x≠0):Complex.sinh (x:ℂ)≠0:=by
  rw [←Complex.ofReal_sinh]
  exact_mod_cast (Real.sinh_ne_zero.mpr X)
theorem sine_nonzero{n:ℕ}(b:Fin n→ℝ)(B:Function.Injective b){i j:Fin n}(H:i≠j):
    Complex.sin (sineArg (realV b) i j)≠0:=by
  unfold sineArg realV
  rw [Complex.sin_mul_I]
  apply mul_ne_zero _ Complex.I_ne_zero
  have D:Real.pi*(b i-b j)≠0:=mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr (fun h↦H (B h)))
  simpa only [Complex.ofReal_mul,Complex.ofReal_sub] using real_sinh_nonzero D

theorem coeff_real{n:ℕ}(b:Fin n→ℝ)(B:Function.Injective b)(S:Finset (Fin n)):
    coeff (realV b) S=(-1:ℂ)^(S.card*(n-S.card)):=by
  unfold coeff
  calc
    _ = ∏i∈S,∏j∈(univ\S),(-1:ℂ) :=by
      apply prod_congr rfl
      intro i I
      apply prod_congr rfl
      intro j J
      have H:i≠j:=fun h↦(mem_sdiff.mp J).2 (h ▸ I)
      rw [Complex.sin_neg,neg_div,div_self (sine_nonzero b B H)]
    _ = _ :=by simp [card_sdiff,←pow_mul,mul_comm]
theorem real_den_nonzero{n:ℕ}(b:Fin n→ℝ)(B:Function.Injective b):denC (realV b)≠0:=by
  unfold denC
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j J
  have H:i<j:=(mem_filter.mp J).2
  unfold root realV
  apply mul_ne_zero (by norm_num)
  have D:Real.pi*(b j-b i)≠0:=mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr (fun h↦H.ne (B h).symm))
  simpa only [Complex.ofReal_mul,Complex.ofReal_sub] using real_sinh_nonzero D

theorem weighted_wall{n:ℕ}(a b:V n)(S:Finset (Fin n)):
    (-1:ℂ)^(S.card*(n-S.card))*wall a (shifted b S)=
      (actualMatrix a (shifted b S)).det/(Complex.I^(n.choose 2)*denC a*denC b):=by
  unfold wall
  rw [den_shift]
  have H:(-1:ℂ)^(S.card*(n-S.card))≠0:=pow_ne_zero _ (by norm_num)
  rw [←mul_div_assoc,show Complex.I^(n.choose 2)*denC a*((-1:ℂ)^(S.card*(n-S.card))*denC b)=
      (-1:ℂ)^(S.card*(n-S.card))*(Complex.I^(n.choose 2)*denC a*denC b) by ring]
  exact mul_div_mul_left _ _ H

def lineOp{n:ℕ}(k:ℕ)(a b:V n):ℂ:=
  ∑S∈(univ:Finset (Fin n)).powersetCard k,coeff b S*wall a (shifted b S)
theorem true_intertwining{n:ℕ}(k:ℕ)(a b:Fin n→ℝ)(A:∑i,a i=0)(B:Function.Injective b):
    lineOp k (realV a) (realV b)=W k (realV a)*wall (realV a) (realV b):=by
  have H:∑i,realV a i=0:=by simpa [realV] using congrArg Complex.ofReal A
  unfold lineOp
  simp_rw [coeff_real b B,weighted_wall]
  rw [←sum_div,actual_determinant_eigen _ _ H]
  unfold wall
  rw [mul_div_assoc]

theorem shifted_regular {n:ℕ}(b:Fin n→ℝ)(B:Function.Injective b)(S:Finset (Fin n)):
    denC (shifted (realV b) S)≠0:=by
  rw [den_shift]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (real_den_nonzero b B)
#print axioms true_intertwining
#print axioms shifted_regular
end AdS5CFT4.Localization.WallLine
