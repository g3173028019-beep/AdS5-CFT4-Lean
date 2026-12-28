import AdS5CFT4.Localization.SymmetricCenter
import AdS5CFT4.Localization.Planar
/-! Fixed finite rank and nonzero Wilson source: the annealed series of
actual symmetric characters has zero radius, even after removing the U(1)
center for N>1. This is distinct from the planar compact-spectrum Bose
saddle, and prohibits a literal annealed positive fugacity at finite N. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.SymmetricBose
open SymmetricCharacter
theorem associated_ge {N:ℕ}(N0:0<N)(x:ℝ)(X:0≤x):
    (N:ℝ)≤associatedAtNeg N x:=by
  unfold associatedAtNeg
  have H:=single_le_sum (s:=range N) (f:=fun j↦(N.choose (j+1):ℝ)*x^j/j.factorial)
    (fun j _↦by positivity) (mem_range.mpr N0)
  simpa using H
theorem winding_lower {N:ℕ}(N0:0<N)(t:ℝ):exp (t^2/2)≤wilson N t:=by
  rw [wilson_associated]
  apply (le_div_iff₀ (by exact_mod_cast N0)).mpr
  exact mul_le_mul_of_nonneg_left (associated_ge N0 _ (sq_nonneg _)) (exp_pos _).le
theorem su_char_lower {N k:ℕ}(N1:1<N)(K:0<k)(t:ℝ):
    exp (((1-(N:ℝ)⁻¹)/2)*t^2*(k:ℝ)^2)≤charSU N k t:=by
  have N0:0<N:=by omega
  have X:=mul_le_mul_of_nonneg_left (trace_lower N0 K t) (exp_pos (-((k:ℝ)*t)^2/(2*N))).le
  rw [character_center N0]
  apply le_trans _ X
  have P: exp (((1-(N:ℝ)⁻¹)/2)*t^2*(k:ℝ)^2)=exp (-((k:ℝ)*t)^2/(2*N))*exp (((k:ℝ)*t)^2/2):=by
    rw [←exp_add];congr 1;field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne'];ring
  rw [P]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (winding_lower N0 ((k:ℝ)*t)).trans
  exact le_mul_of_one_le_left (by
    exact (exp_pos _).le.trans (winding_lower N0 ((k:ℝ)*t))) (by exact_mod_cast N0)
theorem growth {a z:ℝ}(A:0<a)(Z:0<z):
    Tendsto (fun k:ℕ↦z^k*exp (a*(k:ℝ)^2)) atTop atTop:=by
  have E(k:ℕ):z^k*exp (a*(k:ℝ)^2)=exp ((k:ℝ)*log z+a*(k:ℝ)^2):=by
    rw [exp_add,exp_natCast_mul,exp_log Z]
  simp_rw [E]
  apply tendsto_exp_atTop.comp
  apply tendsto_atTop_mono' atTop (f₁:=fun k:ℕ↦(k:ℝ)) _ tendsto_natCast_atTop_atTop
  have H:Tendsto (fun k:ℕ↦a*(k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop A
  filter_upwards [H.eventually (eventually_ge_atTop (1-log z)),eventually_ge_atTop 1] with k HK K
  have KK:0≤(k:ℝ):=by positivity
  change 1-log z≤a*(k:ℝ) at HK
  nlinarith only [mul_nonneg KK (sub_nonneg.mpr HK)]
theorem actual_series_diverges {N:ℕ}(N1:1<N){t z:ℝ}(T:t≠0)(Z:0<z):
    ¬Summable (fun k:ℕ↦z^k*charSU N k t):=by
  have P:0<(1-(N:ℝ)⁻¹)/2*t^2:=by
    apply mul_pos _ (sq_pos_of_ne_zero T)
    have H:(1:ℝ)<N:=by exact_mod_cast N1
    have K:(N:ℝ)⁻¹<1:=inv_lt_one_of_one_lt₀ H
    linarith
  have L:=growth P Z
  have H:Tendsto (fun k:ℕ↦z^k*charSU N k t) atTop atTop:=by
    apply tendsto_atTop_mono' atTop _ L
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k K
    exact mul_le_mul_of_nonneg_left (su_char_lower N1 K t) (pow_nonneg Z.le _)
  intro S
  exact not_tendsto_nhds_of_tendsto_atTop H 0 S.tendsto_atTop_zero
#print axioms actual_series_diverges
end AdS5CFT4.Localization.SymmetricBose
