import AdS5CFT4.Localization.AnnularWilsonFixedRank
/-! # Uniform source Taylor tail through positivity of real edge crossings
For nonnegative sources, each monomial connected covariance is
nonnegative by the actual Hermite ladder and crossing formula. Doubling
both sources multiplies each omitted degree pair by at least 2^K.
The previously proved true Fermi-edge exponential variance bound
then controls the entire omitted Taylor tail uniformly in rank. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.Annular
open JointHermite

theorem entry_nonnegative(N p i j:ℕ):0≤entry N p i j:=by
  induction p generalizing i j with
  | zero => rw [entry_zero];split <;> norm_num
  | succ p ih=>
    rw [recurrence]
    unfold up down scale
    exact add_nonneg (mul_nonneg (by positivity) (ih _ _)) (mul_nonneg (by positivity) (ih _ _))

theorem connected_nonnegative(n p q:ℕ):0≤connected n p q:=by
  rw [exact_crossing]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  exact mul_nonneg (entry_nonnegative _ _ _ _) (entry_nonnegative _ _ _ _)

def partialWilson(n D:ℕ)(u v:ℝ):ℝ:=
  polynomialConnected n D (expCoeff u) (expCoeff v)

def coefficientPair(n:ℕ)(u v:ℝ)(z:ℕ×ℕ):ℝ:=
  expCoeff u z.1*expCoeff v z.2*connected n z.1 z.2

theorem partial_sum(n D:ℕ)(u v:ℝ):partialWilson n D u v=
    ∑z∈(range D).product (range D),coefficientPair n u v z:=by
  rw [partialWilson,polynomial_connected_linear]
  exact (sum_product (range D) (range D) (coefficientPair n u v)).symm

theorem pair_nonnegative(n:ℕ){u v:ℝ}(U:0≤u)(V:0≤v)(z:ℕ×ℕ):
    0≤coefficientPair n u v z:=by
  unfold coefficientPair
  exact mul_nonneg (mul_nonneg (by unfold expCoeff;positivity) (by unfold expCoeff;positivity))
    (connected_nonnegative n z.1 z.2)

theorem partial_monotone(n:ℕ){u v:ℝ}(U:0≤u)(V:0≤v):Monotone (fun D:ℕ↦partialWilson n D u v):=by
  intro K D H
  change partialWilson n K u v≤partialWilson n D u v
  rw [partial_sum,partial_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · exact product_subset_product (range_mono H) (range_mono H)
  · exact fun z _ _↦pair_nonnegative n U V z

theorem coeff_mono{u v:ℝ}(U:0≤u)(UV:u≤v)(p:ℕ):expCoeff u p≤expCoeff v p:=by
  unfold expCoeff
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ U UV _) (by positivity)

theorem partial_source_mono(n D:ℕ){u v A B:ℝ}(U:0≤u)(V:0≤v)(UA:u≤A)(VB:v≤B):
    partialWilson n D u v≤partialWilson n D A B:=by
  rw [partial_sum,partial_sum]
  apply sum_le_sum
  intro z _
  unfold coefficientPair
  exact mul_le_mul_of_nonneg_right (mul_le_mul (coeff_mono U UA _) (coeff_mono V VB _)
    (by unfold expCoeff;positivity) (by have:=U.trans UA;unfold expCoeff;positivity))
    (connected_nonnegative n z.1 z.2)

theorem wilson_source_mono(n:ℕ){u v A B:ℝ}(U:0≤u)(V:0≤v)(UA:u≤A)(VB:v≤B):
    wilsonConnected n u v≤wilsonConnected n A B:=
  le_of_tendsto_of_tendsto (fixed_rank_wilson_limit n u v) (fixed_rank_wilson_limit n A B)
    (Eventually.of_forall (fun D↦partial_source_mono n D U V UA VB))

theorem pair_double(n:ℕ)(u v:ℝ)(z:ℕ×ℕ):
    coefficientPair n (2*u) (2*v) z=(2:ℝ)^(z.1+z.2)*coefficientPair n u v z:=by
  unfold coefficientPair expCoeff
  rw [mul_pow,mul_pow,pow_add]
  ring

theorem pair_tail_bound(n K:ℕ){u v:ℝ}(U:0≤u)(V:0≤v)(z:ℕ×ℕ)(H:K≤z.1+z.2):
    coefficientPair n u v z≤((2:ℝ)^K)⁻¹*coefficientPair n (2*u) (2*v) z:=by
  rw [pair_double,←mul_assoc]
  have A:1≤((2:ℝ)^K)⁻¹*(2:ℝ)^(z.1+z.2):=by
    rw [inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) H)
  simpa using mul_le_mul_of_nonneg_right A (pair_nonnegative n U V z)

theorem partial_tail(n K D:ℕ)(KD:K≤D){u v:ℝ}(U:0≤u)(V:0≤v):
    0≤partialWilson n D u v-partialWilson n K u v ∧
    partialWilson n D u v-partialWilson n K u v≤((2:ℝ)^K)⁻¹*partialWilson n D (2*u) (2*v):=by
  refine ⟨sub_nonneg.mpr (partial_monotone n U V KD),?_⟩
  let A:Finset (ℕ×ℕ):=(range D).product (range D)
  let B:Finset (ℕ×ℕ):=(range K).product (range K)
  have H:B⊆A:=product_subset_product (range_mono KD) (range_mono KD)
  simp only [partial_sum]
  change (∑z∈A,coefficientPair n u v z)-(∑z∈B,coefficientPair n u v z)≤_
  rw [←sum_sdiff H,add_sub_cancel_right]
  calc
    (∑z∈A \ B,coefficientPair n u v z)≤
        ∑z∈A \ B,((2:ℝ)^K)⁻¹*coefficientPair n (2*u) (2*v) z:=by
      apply sum_le_sum
      intro z Z
      have P:z∉B:=(mem_sdiff.mp Z).2
      have J:K≤z.1+z.2:=by
        by_contra! E
        exact P (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
      exact pair_tail_bound n K U V z J
    _≤((2:ℝ)^K)⁻¹*(∑z∈A,coefficientPair n (2*u) (2*v) z):=by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (show A \ B⊆A from sdiff_subset) (fun z _ _↦pair_nonnegative n (by positivity) (by positivity) z)

theorem fixed_tail(n K:ℕ){u v:ℝ}(U:0≤u)(V:0≤v):
    0≤wilsonConnected n u v-partialWilson n K u v ∧
    wilsonConnected n u v-partialWilson n K u v≤((2:ℝ)^K)⁻¹*wilsonConnected n (2*u) (2*v):=by
  have A: Tendsto (fun D:ℕ↦partialWilson n D u v-partialWilson n K u v) atTop
      (𝓝 (wilsonConnected n u v-partialWilson n K u v)):=
    (fixed_rank_wilson_limit n u v).sub_const _
  have B:Tendsto (fun D:ℕ↦((2:ℝ)^K)⁻¹*partialWilson n D (2*u) (2*v)) atTop
      (𝓝 (((2:ℝ)^K)⁻¹*wilsonConnected n (2*u) (2*v))):=
    (fixed_rank_wilson_limit n (2*u) (2*v)).const_mul _
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds A ?_,le_of_tendsto_of_tendsto A B ?_⟩
  · filter_upwards [eventually_ge_atTop K] with D H
    exact (partial_tail n K D H U V).1
  · filter_upwards [eventually_ge_atTop K] with D H
    exact (partial_tail n K D H U V).2

def tailCap(u v:ℝ):ℝ:=4*(2*(u+v))^2*Real.exp (6*(2*(u+v))^2)

theorem scaled_variance_bound(n:ℕ){w:ℝ}(W:0≤w):
    wilsonConnected n w w≤4*w^2*Real.exp (6*w^2):=by
  have J:0<(n+2:ℝ):=by positivity
  have E:w*scale (n+2)=sqrt (w^2/((n+2:ℕ):ℝ)):=by
    unfold scale
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq W,div_eq_mul_inv]
  have H:=HermiteKernel.connected_planar_bound (N:=n+2) (u:=w^2) (sq_nonneg _) (by omega)
  rw [←E] at H
  exact H

theorem uniform_wilson_tail(n K:ℕ){u v:ℝ}(U:0≤u)(V:0≤v):
    0≤wilsonConnected n u v-partialWilson n K u v ∧
    wilsonConnected n u v-partialWilson n K u v≤((2:ℝ)^K)⁻¹*tailCap u v:=by
  have H:=fixed_tail n K U V
  refine ⟨H.1,H.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (wilson_source_mono n (by positivity : 0≤2*u) (by positivity : 0≤2*v)
    (by linarith : 2*u≤2*(u+v)) (by linarith : 2*v≤2*(u+v))).trans
    (scaled_variance_bound n (by positivity))

#print axioms uniform_wilson_tail
end AdS5CFT4.Localization.Annular
