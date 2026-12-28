import AdS5CFT4.Localization.WallRadialLaguerreCoefficients

/-! The all-degree finite Laguerre composition rule that converts
the original evaluated radial Fourier moment sum into a *single*
dual-width protected polynomial. The binomial identity is exact
even for complex weights, not an asymptotic or formal series step. -/
noncomputable section
open Polynomial Finset Complex
namespace AdS5CFT4.Localization.WallRadial
open TTStarLaguerreTower TTStarRadialMeasure

lemma coeffClosed_factor {a:ℝ}{k j l:ℕ}(L:l≤j)(J:j≤k):
    coeffClosed a k j*coeffClosed a j l=coeffClosed a k l*((k-l).choose (j-l):ℝ):=by
  have D:k-j+(j-l)=k-l:=by omega
  have E:j-l+(k-j)=k-l:=by omega
  have R:(l:ℝ)+((j-l:ℕ):ℝ)=j:=by rw [Nat.cast_sub L];ring
  have B:((k.choose j:ℝ)*(j.choose l:ℝ))=
    (k.choose l:ℝ)*((k-l).choose (j-l):ℝ):=by exact_mod_cast Nat.choose_mul (n:=k) L
  have S:(-1:ℝ)^(k-l)=(-1:ℝ)^(k-j)*(-1:ℝ)^(j-l):=by rw [←D,pow_add]
  unfold coeffClosed
  rw [S]
  have H:rising (a+l) (k-l)=rising (a+l) (j-l)*rising (a+j) (k-j):=by
    rw [←E,rising_concat,show a+(l:ℝ)+((j-l:ℕ):ℝ)=a+j by linarith only [R]]
  rw [H]
  linear_combination (((-1:ℝ)^(k-j)*(-1:ℝ)^(j-l))*
    rising (a+l) (j-l)*rising (a+j) (k-j))*B

lemma LP_coeff (n k j:ℕ): (LP n k).coeff j=(coeffClosed (αr n) k j:ℂ):=by
  simp [LP,Polynomial.coeff_map,P_coeff_all]

lemma LP_coeff_above {n k j:ℕ}(H:k<j):(LP n k).coeff j=0:=by
  rw [LP_coeff]
  simp [coeffClosed,Nat.choose_eq_zero_of_lt H]

lemma LP_degree (n k:ℕ):(LP n k).natDegree=k:=by
  unfold LP
  rw [Polynomial.natDegree_map_eq_of_injective (f:=Complex.ofRealHom) Complex.ofReal_injective _,TTStarLaguerreTower.degree]

lemma pair_factor {n k j l:ℕ}(L:l≤j)(J:j≤k):
    (LP n k).coeff j*(LP n j).coeff l=(LP n k).coeff l*(((k-l).choose (j-l):ℕ):ℂ):=by
  simp_rw [LP_coeff]
  exact_mod_cast coeffClosed_factor (a:=αr n) L J

def transformPoly (n k:ℕ)(u:ℂ):ℂ[X]:=
  ∑j∈range (k+1),C ((LP n k).coeff j*u^j)*LP n j

lemma term_factor (n k l j:ℕ)(u:ℂ)(L:l≤j)(J:j≤k):
    (LP n k).coeff j*u^j*(LP n j).coeff l=
      ((LP n k).coeff l*u^l)*((((k-l).choose (j-l):ℕ):ℂ)*u^(j-l)):=by
  have P:u^j=u^l*u^(j-l):=by rw [←pow_add,show l+(j-l)=j by omega]
  rw [P]
  rw [show (LP n k).coeff j*(u^l*u^(j-l))*(LP n j).coeff l=
      ((LP n k).coeff j*(LP n j).coeff l)*(u^l*u^(j-l)) by ring,pair_factor L J]
  ring

lemma transform_coeff (n k l:ℕ)(u:ℂ):
    (transformPoly n k u).coeff l=(LP n k).coeff l*u^l*(1+u)^(k-l):=by
  unfold transformPoly
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul]
  by_cases L:l≤k
  · have G : Ico l (k+1) ⊆ range (k+1):=by
      intro j J
      exact mem_range.mpr (mem_Ico.mp J).2
    rw [←sum_subset G]
    · calc
        _=∑j∈Ico l (k+1),((LP n k).coeff l*u^l)*
          ((((k-l).choose (j-l):ℕ):ℂ)*u^(j-l)):=by
            apply sum_congr rfl;intro j J
            exact term_factor n k l j u (mem_Ico.mp J).1 (by have := (mem_Ico.mp J).2;omega)
        _=_:=by
          rw [←mul_sum,sum_Ico_eq_sum_range,show k+1-l=k-l+1 by omega]
          simp_rw [show ∀j:ℕ,l+j-l=j by omega]
          congr 1
          rw [add_comm 1 u,add_pow]
          apply sum_congr rfl;intro j _
          simp
          ring
    · intro j J K
      have B:j<l:=by
        by_contra E
        exact K (mem_Ico.mpr ⟨le_of_not_gt E,mem_range.mp J⟩)
      rw [LP_coeff_above B,mul_zero]
  · have B:k<l:=by omega
    rw [LP_coeff_above B,zero_mul,zero_mul]
    apply sum_eq_zero
    intro j J
    have T:j<l:=by have:=mem_range.mp J;omega
    rw [LP_coeff_above T,mul_zero]

def targetPoly (n k:ℕ)(u:ℂ):ℂ[X]:=
  ∑l∈range (k+1), C ((LP n k).coeff l*u^l*(1+u)^(k-l))*X^l

theorem transform_identity (n k:ℕ)(u:ℂ):transformPoly n k u=targetPoly n k u:=by
  ext l
  rw [transform_coeff,targetPoly,finsetSum_coeff]
  simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  rw [sum_eq_single l]
  · simp
  · intro j _ J;simp [Ne.symm J]
  · intro H
    have E:k<l:=by simp only [mem_range,not_lt] at H;omega
    simp [LP_coeff_above E]

theorem target_eval (n k:ℕ)(u q:ℂ)(U:1+u≠0):
    (targetPoly n k u).eval q=(1+u)^k*(LP n k).eval (u*q/(1+u)):=by
  rw [targetPoly,eval_finsetSum,eval_eq_sum_range]
  simp only [LP_degree,eval_mul,eval_C,eval_pow,eval_X,mul_sum]
  apply sum_congr rfl;intro l L
  have H:l≤k:=by have := mem_range.mp L;omega
  have P:(1+u)^k=(1+u)^(k-l)*(1+u)^l:=by rw [←pow_add,show k-l+l=k by omega]
  rw [P,div_pow,mul_pow]
  field_simp [U] <;>ring

theorem transformed_eval (n k:ℕ)(u q:ℂ)(U:1+u≠0):
    ∑j∈range (k+1),(LP n k).coeff j*u^j*(LP n j).eval q=
      (1+u)^k*(LP n k).eval (u*q/(1+u)):=by
  rw [←target_eval n k u q U,←transform_identity]
  simp [transformPoly,eval_finsetSum]

#print axioms P_coeff_all
#print axioms transformed_eval
end AdS5CFT4.Localization.WallRadial
