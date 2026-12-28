import AdS5CFT4.Localization.JanusComplexRadial
/-! Exact all-order radial moments for the actual complex Janus
width. Differentiate the original Gaussian under the proven
integral bound and independently differentiate its true closed
partition. No analytic continuation of an unevaluated positive
moment or formal power series is required. -/
open Complex MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.JanusRadialCorrelation
open JanusGaugeFrame TTStarRadialMeasure

def α(N:ℕ):ℂ:=(shape N:ℂ)
lemma b_nonzero{b:ℂ}(B:0<b.re):b≠0:=by intro E;rw [E] at B;simp at B
lemma real_nhds{b:ℂ}(B:0<b.re):{z:ℂ|0<z.re}∈𝓝 b:=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds B
lemma partition_formula{N:ℕ}(N0:0<N){b:ℂ}(B:0<b.re):
    Z N b=((Real.pi:ℂ)/b)^(α N):=by
  rw [gaussian N0 B]
  unfold α shape d
  push_cast
  rfl
theorem partition_D{N:ℕ}(N0:0<N){b:ℂ}(B:0<b.re):
    HasDerivAt (Z N) (-α N*Z N b/b) b:=by
  have B0:=b_nonzero B
  have P:((Real.pi:ℂ)/b).re>0:=by
    rw [Complex.div_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero]
    exact div_pos (mul_pos Real.pi_pos B) (Complex.normSq_pos.mpr B0)
  have S:((Real.pi:ℂ)/b)∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl P)
  have W:((Real.pi:ℂ)/b)≠0:=div_ne_zero (by exact_mod_cast Real.pi_ne_zero) B0
  have A:=((hasDerivAt_const b (Real.pi:ℂ)).div (hasDerivAt_id b) B0).cpow_const (c:=α N) S
  have H:HasDerivAt (fun z:ℂ↦((Real.pi:ℂ)/z)^(α N))
      (-α N*((Real.pi:ℂ)/b)^(α N)/b) b:=by
    convert A using 1
    · rfl
    · simp only [Pi.div_apply,id_eq,zero_mul,zero_sub,mul_one]
      rw [Complex.cpow_sub _ _ W,Complex.cpow_one]
      field_simp [B0,Real.pi_ne_zero,W]
      <;>ring
  rw [←partition_formula N0 B] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [real_nhds B] with z Z
  exact partition_formula N0 Z

lemma factor_D(k:ℕ)(c:ℂ){b:ℂ}(B:b≠0):
    HasDerivAt (fun z:ℂ↦c/z^k) (-(k:ℂ)*c/b^(k+1)) b:=by
  cases k with
  | zero => simp;exact hasDerivAt_const b c
  | succ n =>
    have H:HasDerivAt (fun z:ℂ↦z^(n+1)) ((n+1:ℕ)*b^n) b:=by
      convert (hasDerivAt_id b).pow (n+1) using 1
      · rfl
      · simp
    have I:HasDerivAt (fun z:ℂ↦c/z^(n+1)) _ b:=(hasDerivAt_const b c).div H (pow_ne_zero _ B)
    convert I using 1
    simp only [zero_mul,zero_sub,Nat.cast_succ,pow_succ]
    field_simp [B]
    <;>ring

theorem all_moments{N:ℕ}(N0:1<N)(k:ℕ){b:ℂ}(B:0<b.re):
    moment N k b=(rising (shape N) k:ℂ)/b^k*Z N b:=by
  induction k generalizing b with
  | zero => simp [moment_zero,rising]
  | succ k ih =>
    have B0:=b_nonzero B
    have D:HasDerivAt (fun t:ℂ↦(rising (shape N) k:ℂ)/t^k*Z N t)
        (-(rising (shape N) (k+1):ℂ)/b^(k+1)*Z N b) b:=by
      convert (factor_D k (rising (shape N) k:ℂ) B0).mul (partition_D (by omega:0<N) B) using 1
      rw [rising_succ,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,←α,pow_succ]
      field_simp [B0]
      <;>ring
    have E:HasDerivAt (moment N k) (-(rising (shape N) (k+1):ℂ)/b^(k+1)*Z N b) b:=by
      apply D.congr_of_eventuallyEq
      filter_upwards [real_nhds B] with z Z
      exact ih Z
    have T:=moment_D N0 k B
    have P:=T.unique E
    rw [neg_div,neg_mul] at P
    exact neg_injective P

theorem partition_nonzero{N:ℕ}(N0:0<N){b:ℂ}(B:0<b.re):Z N b≠0:=by
  rw [partition_formula N0 B]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (b_nonzero B)))
theorem normalized_moment{N:ℕ}(N0:1<N)(k:ℕ){b:ℂ}(B:0<b.re):
    moment N k b/Z N b=(rising (shape N) k:ℂ)/b^k:=by
  rw [all_moments N0 k B,mul_div_cancel_right₀ _ (partition_nonzero (by omega) B)]
#print axioms partition_D
#print axioms all_moments
#print axioms normalized_moment
end AdS5CFT4.Localization.JanusRadialCorrelation
