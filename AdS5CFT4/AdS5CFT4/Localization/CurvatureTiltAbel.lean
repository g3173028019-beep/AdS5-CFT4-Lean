import AdS5CFT4.Localization.CurvatureTiltDamped
import AdS5CFT4.Localization.CurvatureTiltKernelSum
import AdS5CFT4.Localization.CurvatureGammaPhaseBinding
/-! The actual real radial Abel removal at finite angle and at
the subtracted origin. The latter is absolutely convergent
without any arbitrary additive renormalization. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureTiltKernel

lemma near_radial:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),0≤r ∧ r<1:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with r R P
  exact ⟨P.le,R⟩

theorem actual_Abel {φ:ℝ}(A:0<φ)(B:φ<π)(u:ℝ):
    Tendsto (fun r:ℝ=>dampedKernel r u φ) (𝓝[<] (1:ℝ))
      (𝓝 (Complex.exp ((2*φ*u:ℝ):ℂ)*rationalKernel φ u)):=by
  have H:=Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (actual_rational_limit A B u)
  rw [tendsto_map'_iff] at H
  have HR:Tendsto (fun r:ℝ=>∑'n:ℕ,term φ u n*((r:ℂ)^n))
      (𝓝[<] (1:ℝ)) (𝓝 (rationalKernel φ u)):=H
  have L:=((Complex.continuous_ofReal.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds).mul HR
  simp only [Complex.ofReal_one,one_mul] at L
  have J:=L.const_mul (Complex.exp ((2*φ*u:ℝ):ℂ))
  apply J.congr
  intro r
  unfold dampedKernel dampedTerm
  rw [←tsum_mul_left,←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ]
  push_cast
  ring

lemma origin_term(u:ℝ)(n:ℕ):
    term 0 u n-term 0 0 n=2*I*(u:ℂ)^2/((p n:ℂ)*((p n:ℂ)^2+(u:ℂ)^2)):=by
  unfold term wave plusDen minusDen
  simp only [mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,neg_zero,zero_add,zero_sub]
  have P:((p n:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (p_pos n).ne'
  have Q:((u:ℂ)+I*(p n:ℂ))≠0:=plus_ne u n
  have R:((u:ℂ)-I*(p n:ℂ))≠0:=minus_ne u n
  have T:((p n:ℂ)^2+(u:ℂ)^2)≠0:=by
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (p_pos n)) (sq_nonneg u)).ne'
  field_simp [P,Q,R,T,Complex.I_ne_zero]
  ring_nf
  rw [show Complex.I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num,Complex.I_sq]
  ring

def originDiff(u:ℝ)(n:ℕ):ℂ:=term 0 u n-term 0 0 n

lemma origin_bound(u:ℝ)(n:ℕ):‖originDiff u n‖≤2*u^2/(p n)^3:=by
  unfold originDiff
  rw [origin_term,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_I,Complex.norm_ofNat,mul_one,
    norm_mul,←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p_pos n),sq_abs,
    abs_of_nonneg (show 0≤(p n)^2+u^2 from add_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply div_le_div_of_nonneg_left (by positivity) (pow_pos (p_pos n) _)
  calc
    _=p n*(p n)^2:=by ring
    _≤_:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (p_pos n).le

lemma origin_summable(u:ℝ):Summable (fun n:ℕ=>2*u^2/(p n)^3):=by
  have H:Summable (fun n:ℕ=>1/(p n)^3):=
    AdS5CFT4.Localization.CurvatureNotebook.p_sum 3 (by decide)
  apply (H.mul_left (2*u^2)).congr
  intro n;ring

#print axioms actual_Abel
#print axioms origin_bound
end AdS5CFT4.Localization.CurvatureTiltKernel
