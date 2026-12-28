import Mathlib
/-! Exact summability disk for a finite sum of simple poles on the negative
real axis with common positive residue of the logarithmic derivative.
No cancellation can enlarge the Taylor disk: each coefficient is a
same-sign sum of positive inverse pole powers. -/
noncomputable section
open Real Complex Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros
def poleCoeff {ι:Type*}(I:Finset ι)(s:ι→ℝ)(k:ℕ):ℝ:=∑i∈I,((s i)⁻¹)^(k+1)
def poleTerm {ι:Type*}(I:Finset ι)(s:ι→ℝ)(z:ℂ)(k:ℕ):ℂ:=(-z)^k*(poleCoeff I s k:ℂ)
theorem single_series {s:ℝ}(S:0<s){z:ℂ}(Z:‖z‖<s):
    HasSum (fun k:ℕ↦(-z)^k*((s⁻¹:ℝ):ℂ)^(k+1)) (1/(z+(s:ℂ))):=by
  have s0:(s:ℂ)≠0:=by exact_mod_cast S.ne'
  have H:‖-z/(s:ℂ)‖<1:=by rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos S,div_lt_one S];exact Z
  have E:HasSum (fun k:ℕ↦(-z/(s:ℂ))^k*(s:ℂ)⁻¹) ((1-(-z/(s:ℂ)))⁻¹*(s:ℂ)⁻¹):=
    (hasSum_geometric_of_norm_lt_one H).mul_right _
  have J:z+(s:ℂ)≠0:=by
    intro K
    have F:z=-(s:ℂ):=eq_neg_of_add_eq_zero_left K
    rw [F,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos S] at Z
    exact (lt_irrefl _) Z
  convert E using 1
  · funext k;push_cast;rw [div_pow,pow_succ,div_eq_mul_inv,inv_pow];ring
  · field_simp [s0,J]
    ring_nf
    rw [←add_mul,mul_inv_cancel₀ J]
theorem sum_series {ι:Type*}(I:Finset ι)(s:ι→ℝ)(S:∀i∈I,0<s i){z:ℂ}(Z:∀i∈I,‖z‖<s i):
    HasSum (poleTerm I s z) (∑i∈I,1/(z+(s i:ℂ))):=by
  have H:=hasSum_sum (s:=I) (fun i hi↦single_series (S i hi) (Z i hi))
  convert H using 1
  funext k;unfold poleTerm poleCoeff;push_cast;rw [mul_sum]
theorem term_norm {ι:Type*}(I:Finset ι)(s:ι→ℝ)(S:∀i∈I,0<s i)(z:ℂ)(k:ℕ):
    ‖poleTerm I s z k‖=‖z‖^k*poleCoeff I s k:=by
  have P:0≤poleCoeff I s k:=sum_nonneg fun i hi↦by positivity [S i hi]
  unfold poleTerm
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg P]
theorem not_summable {ι:Type*}(I:Finset ι)(s:ι→ℝ)(S:∀i∈I,0<s i){z:ℂ}
    {j:ι}(J:j∈I)(Z:s j≤‖z‖):¬Summable (poleTerm I s z):=by
  have P:=S j J
  have B(k:ℕ):0<(s j)⁻¹:=inv_pos.mpr P
  have E(k:ℕ):(s j)⁻¹≤‖poleTerm I s z k‖:=by
    rw [term_norm I s S]
    have H:((s j)⁻¹)^(k+1)≤poleCoeff I s k:=single_le_sum (f:=fun i↦((s i)⁻¹)^(k+1)) (fun i hi↦by positivity [S i hi]) J
    apply le_trans _ (mul_le_mul_of_nonneg_left H (pow_nonneg (norm_nonneg _) _))
    rw [pow_succ,←mul_assoc,←mul_pow]
    exact le_mul_of_one_le_left (B k).le (one_le_pow₀ (by rw [←div_eq_mul_inv,le_div_iff₀ P,one_mul];exact Z))
  intro H
  have T:Tendsto (fun k↦‖poleTerm I s z k‖) atTop (𝓝 0):=by simpa using H.tendsto_atTop_zero.norm
  exact (not_le_of_gt (B 0)) (le_of_tendsto_of_tendsto' tendsto_const_nhds T E)
theorem exact_disk {ι:Type*}(I:Finset ι)(s:ι→ℝ)(S:∀i∈I,0<s i)(z:ℂ):
    Summable (poleTerm I s z)↔∀i∈I,‖z‖<s i:=by
  constructor
  · intro H i I0;by_contra! Z;exact not_summable I s S I0 Z H
  · intro Z;exact (sum_series I s S Z).summable
#print axioms sum_series
#print axioms exact_disk
end AdS5CFT4.Localization.WilsonZeros
