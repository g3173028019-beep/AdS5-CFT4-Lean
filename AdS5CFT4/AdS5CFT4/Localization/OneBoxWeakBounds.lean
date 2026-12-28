import AdS5CFT4.Localization.OneBoxWeakJets
import AdS5CFT4.Localization.OneBoxCollision
/-! The two scaling derivatives are dominated by an integrable Gaussian
radius polynomial times one fixed Cauchy kernel. This holds throughout
|s|≤1, not just pointwise at s=0. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.OneBox

theorem profile1_bound(x:ℝ):|profile1 x|≤2*(1+x^2)⁻¹:=by
  have A:|x|≤1+x^2:=by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  unfold profile1
  rw [abs_div,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),
      abs_of_pos (by positivity : 0<(1+x^2)^2),←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left A (show 0≤2*(1+x^2) by positivity)]

theorem profile2_bound(x:ℝ):|profile2 x|≤8*(1+x^2)⁻¹:=by
  have A:|1-3*x^2|≤1+3*x^2:=by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg x]
  have B:2*|1-3*x^2|≤8*(1+x^2)^2:=by
    nlinarith [sq_nonneg (x^2)]
  unfold profile2
  rw [abs_div,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),
      abs_of_pos (by positivity : 0<(1+x^2)^3),←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right B (show 0≤1+x^2 by positivity)]

theorem profile1_uniform(x:ℝ):|profile1 x|≤2:=by
  refine (profile1_bound x).trans ?_
  rw [←div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

def rdom{N:ℕ}(a:cartan N):ℝ:=1+∑i:Fin N,(a i)^2

theorem rdom_ge_one{N:ℕ}(a:cartan N):1≤rdom a:=by
  unfold rdom
  have H:0≤∑i:Fin N,(a i)^2:=by positivity
  linarith

theorem rdom_sq_bound{N:ℕ}(a:cartan N)(i:Fin N):1+(a i)^2≤rdom a:=by
  unfold rdom
  gcongr
  exact single_le_sum (fun _ _↦sq_nonneg _) (mem_univ i)

theorem rdom_abs_bound{N:ℕ}(a:cartan N)(i:Fin N):|a i|≤rdom a:=by
  have A:=rdom_sq_bound a i
  nlinarith [sq_nonneg (|a i|-1),sq_abs (a i)]

theorem g1_uniform{N:ℕ}(a:cartan N)(u s:ℝ)(i:Fin N):|g1 (a i) u s|≤2*rdom a:=by
  unfold g1
  rw [abs_mul,abs_neg]
  have B:=rdom_abs_bound a i
  have C:=profile1_uniform (u-s*a i)
  nlinarith [mul_le_mul B C (abs_nonneg _) (by linarith [rdom_ge_one a])]

theorem g1_local{N:ℕ}(a:cartan N)(u s:ℝ)(S:|s|≤1)(i:Fin N):
    |g1 (a i) u s|≤4*(rdom a)^2*(1+u^2)⁻¹:=by
  have A:|s*a i|≤|a i|:=by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) S
  have L:=shifted_lorentz_bound (s*a i) u |a i| A
  have U:=profile1_bound (u-s*a i)
  have V:=rdom_abs_bound a i
  have W:=rdom_sq_bound a i
  have B: |profile1 (u-s*a i)|≤4*rdom a*(1+u^2)⁻¹:=by
    refine U.trans ?_
    have E:=mul_le_mul_of_nonneg_left L (show (0:ℝ)≤2 by norm_num)
    rw [sq_abs] at E
    have F:=mul_le_mul_of_nonneg_right W (show 0≤(1+u^2)⁻¹ by positivity)
    nlinarith [E,F]
  unfold g1
  rw [abs_mul,abs_neg]
  nlinarith [mul_le_mul V B (abs_nonneg _) (by linarith [rdom_ge_one a])]

theorem g2_local{N:ℕ}(a:cartan N)(u s:ℝ)(S:|s|≤1)(i:Fin N):
    |g2 (a i) u s|≤16*(rdom a)^2*(1+u^2)⁻¹:=by
  have A:|s*a i|≤|a i|:=by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) S
  have L:=shifted_lorentz_bound (s*a i) u |a i| A
  have U:=profile2_bound (u-s*a i)
  have W:=rdom_sq_bound a i
  have B: |profile2 (u-s*a i)|≤16*rdom a*(1+u^2)⁻¹:=by
    refine U.trans ?_
    have E:=mul_le_mul_of_nonneg_left L (show (0:ℝ)≤8 by norm_num)
    rw [sq_abs] at E
    have F:=mul_le_mul_of_nonneg_right W (show 0≤(1+u^2)⁻¹ by positivity)
    nlinarith [E,F]
  unfold g2
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_le_mul (show (a i)^2≤rdom a by linarith) B (abs_nonneg _) (by linarith [rdom_ge_one a])]

theorem product_bound{N:ℕ}(a:cartan N)(u s:ℝ)(T:Finset (Fin N)):|product a u T s|≤1:=by
  unfold product g
  rw [abs_of_nonneg (prod_nonneg (fun i _↦profile_nonneg _))]
  exact prod_le_one₀ (fun i _↦profile_nonneg _) (fun i _↦profile_le_one _)

theorem product1_bound{N:ℕ}(a:cartan N)(u s:ℝ)(T:Finset (Fin N)):
    |product1 a u T s|≤2*(N:ℝ)*rdom a:=by
  unfold product1
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑i∈T,|product a u (T.erase i) s*g1 (a i) u s|)≤ ∑_i∈T,2*rdom a:=by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (product_bound a u s (T.erase i))).trans
        (g1_uniform a u s i)
    _≤2*(N:ℝ)*rdom a:=by
      have C:T.card≤N:=by simpa using card_le_univ T
      have D:(T.card:ℝ)≤N:=by exact_mod_cast C
      simp
      nlinarith [mul_le_mul_of_nonneg_right D (show 0≤rdom a by linarith [rdom_ge_one a])]

theorem product1_local{N:ℕ}(a:cartan N)(u s:ℝ)(S:|s|≤1):
    |weak1 s (a,u)|≤4*(N:ℝ)*(rdom a)^2*(1+u^2)⁻¹:=by
  unfold weak1 product1
  rw [abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑i:Fin N,|product a u (univ.erase i) s*g1 (a i) u s|)≤
       ∑_i:Fin N,4*(rdom a)^2*(1+u^2)⁻¹:=by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (product_bound a u s (univ.erase i))).trans
        (g1_local a u s S i)
    _=_:=by simp;ring

theorem product2_local{N:ℕ}(a:cartan N)(u s:ℝ)(S:|s|≤1):
    |weak2 s (a,u)|≤ (N:ℝ)*(8*(N:ℝ)+16)*(rdom a)^3*(1+u^2)⁻¹:=by
  unfold weak2 product2
  rw [abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑i:Fin N,|product1 a u (univ.erase i) s*g1 (a i) u s+
      product a u (univ.erase i) s*g2 (a i) u s|)≤
      ∑_i:Fin N,(8*(N:ℝ)+16)*(rdom a)^3*(1+u^2)⁻¹:=by
      apply sum_le_sum
      intro i _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      have A:=mul_le_mul (product1_bound a u s (univ.erase i)) (g1_local a u s S i)
        (abs_nonneg _) (by
          have R:0≤rdom a:=by linarith [rdom_ge_one a]
          positivity)
      have B:|product a u (univ.erase i) s| * |g2 (a i) u s|≤16*(rdom a)^2*(1+u^2)⁻¹:=
        (mul_le_of_le_one_left (abs_nonneg _) (product_bound a u s (univ.erase i))).trans
        (g2_local a u s S i)
      have R:=rdom_ge_one a
      have E:(rdom a)^2≤(rdom a)^3:=by nlinarith [mul_nonneg (sq_nonneg (rdom a)) (sub_nonneg.mpr R)]
      nlinarith [mul_le_mul_of_nonneg_right E (show 0≤16*(1+u^2)⁻¹ by positivity)]
    _=_:=by simp;ring

#print axioms product2_local
end AdS5CFT4.Localization.OneBox
