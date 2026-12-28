import AdS5CFT4.Moduli.D3PartialNearBounds

/-! Actual slope control and endpoint convergence from fixed-radius
Cauchy continuity for every angular momentum. The exterior Jost
existence/continuity at x=1 is the retained physical input: the
crossover to x=a, including its slope, is no longer a premise. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Partial
open Complex Real Set MeasureTheory Filter
open scoped Topology

private theorem mPower_jet (ℓ:ℕ){t:ℝ}(tp:0<t):
    HasDerivAt (fun y:ℝ=>(y:ℂ)^(M ℓ)) ((M ℓ:ℂ)*(t:ℂ)^(M ℓ)/(t:ℂ)) t:=by
  have dx:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 t:=by simpa using (hasDerivAt_id t).ofReal_comp
  apply (dx.fun_pow (M ℓ)).congr_deriv
  have nt:(t:ℂ)≠0:=by exact_mod_cast tp.ne'
  have H:(t:ℂ)^(M ℓ)=(t:ℂ)^(M ℓ-1)*(t:ℂ):=by
    conv_lhs=>rw [←Nat.sub_add_cancel (Mpos ℓ),pow_succ]
  rw [H];field_simp

theorem slope_integral {ℓ:ℕ}{a x:ℝ}(D:FullPair ℓ a)(xp:0<x)(xl:x≤1):
    D.v x/(x:ℂ)^(M ℓ)=D.v 1+
      ∫t in x..1,(potential a t:ℂ)*D.g t/(t:ℂ)^(M ℓ):=by
  let F(t:ℝ):ℂ:=D.v t/(t:ℂ)^(M ℓ)
  have der(t:ℝ)(tp:0<t):HasDerivAt F (-((potential a t:ℂ)*D.g t/(t:ℂ)^(M ℓ))) t:=by
    have nt:(t:ℂ)≠0:=by exact_mod_cast tp.ne'
    have H:=(D.dd t tp).div (mPower_jet ℓ tp) (pow_ne_zero _ nt)
    apply H.congr_deriv
    field_simp [nt,pow_ne_zero _ nt]
    <;>ring
  have cg:ContinuousOn D.g (uIcc x 1):=fun t ht=>(D.d t (xp.trans_le ((uIcc_of_le xl) ▸ ht).1)).continuousAt.continuousWithinAt
  have ck:ContinuousOn (fun t:ℝ=>(potential a t:ℂ)/(t:ℂ)^(M ℓ)) (uIcc x 1):=by
    intro t ht
    have tp:=xp.trans_le ((uIcc_of_le xl) ▸ ht).1
    apply ContinuousAt.continuousWithinAt
    unfold potential;fun_prop (disch:=positivity)
  have ci:IntervalIntegrable (fun t:ℝ=>-((potential a t:ℂ)*D.g t/(t:ℂ)^(M ℓ))) volume x 1:=by
    have H:(fun t:ℝ=>-((potential a t:ℂ)*D.g t/(t:ℂ)^(M ℓ)))=
        -((fun t:ℝ=>(potential a t:ℂ)/(t:ℂ)^(M ℓ))*D.g):=by funext t;dsimp;ring
    rw [H]
    exact ((ck.mul cg).neg).intervalIntegrable
  have cf:ContinuousOn F (Icc x 1):=fun t ht=>(der t (xp.trans_le ht.1)).continuousAt.continuousWithinAt
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le xl cf
    (fun t ht=>der t (xp.trans ht.1)) ci
  rw [intervalIntegral.integral_neg] at H
  simp only [F,Complex.ofReal_one,one_pow,div_one] at H
  linear_combination H

theorem slope_bound {ℓ:ℕ}{a:ℝ}(D:FullPair ℓ a)(ap:0<a)(al:a≤1):
    ‖(a:ℂ)*D.v a‖≤a^(N ℓ)*‖D.v 1‖+2*a*stateSize D:=by
  have S0:0≤stateSize D:=by unfold stateSize;positivity
  have B(t:ℝ)(ht:t∈uIoc a 1):‖(potential a t:ℂ)*D.g t/(t:ℂ)^(M ℓ)‖≤2*stateSize D/a^(M ℓ):=by
    rw [uIoc_of_le al] at ht
    have tp:=ap.trans ht.1
    have P:=potential_bound ap ht.1.le
    have V:=uniform_bound D ap al t ⟨ht.1.le,ht.2⟩
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg P.1,abs_of_pos tp]
    apply div_le_div₀ (by positivity) (mul_le_mul P.2 V (norm_nonneg _) (by norm_num))
      (pow_pos ap _) ?_
    gcongr
    exact ht.1.le
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const B
  rw [abs_of_nonneg (sub_nonneg.mpr al)] at I
  have I':‖∫t in a..1,(potential a t:ℂ)*D.g t/(t:ℂ)^(M ℓ)‖≤2*stateSize D/a^(M ℓ):=
    I.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have A:=congrArg norm (slope_integral D ap al)
  simp only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap] at A
  have C:‖D.v a‖/a^(M ℓ)≤‖D.v 1‖+2*stateSize D/a^(M ℓ):=by
    rw [A];exact (norm_add_le _ _).trans (add_le_add (le_refl _) I')
  have B':‖D.v a‖≤(‖D.v 1‖+2*stateSize D/a^(M ℓ))*a^(M ℓ):=(div_le_iff₀ (pow_pos ap _)).mp C
  simp only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ap]
  apply (mul_le_mul_of_nonneg_left B' ap.le).trans_eq
  rw [Nsucc,pow_succ]
  field_simp [ap.ne',pow_ne_zero _ ap.ne'] <;>ring

theorem actual_crossover_limits {ℓ:ℕ}(D:∀a:ℝ,FullPair ℓ a)(E:FullPair ℓ 0)(C:ℂ)
    (g0:Tendsto E.g (𝓝[>]0) (𝓝 C))
    (G1:Tendsto (fun a:ℝ=>(D a).g 1) (𝓝[>]0) (𝓝 (E.g 1)))
    (V1:Tendsto (fun a:ℝ=>(D a).v 1) (𝓝[>]0) (𝓝 (E.v 1))):
    Tendsto (fun a:ℝ=>(D a).g a) (𝓝[>]0) (𝓝 C) ∧
      Tendsto (fun a:ℝ=>(a:ℂ)*(D a).v a) (𝓝[>]0) (𝓝 0):=by
  have a0:Tendsto (fun a:ℝ=>a) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have SS:Tendsto (fun a:ℝ=>stateSize (D a)) (𝓝[>]0) (𝓝 (stateSize E)):=by
    unfold stateSize
    exact (G1.norm.const_mul 2).add (V1.norm.div_const 2)
  have Sh:Tendsto (fun a:ℝ=>stateShift (D a) E) (𝓝[>]0) (𝓝 0):=by
    have G:=(G1.sub tendsto_const_nhds).norm
    have V:=(V1.sub tendsto_const_nhds).norm.div_const 4
    have Q:=G.add V
    simpa [stateShift] using Q
  have B:∀ᶠa in 𝓝[>] (0:ℝ),a∈Ioc (0:ℝ) 1:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:0<(1:ℝ)))] with a ap al
    exact ⟨ap,al.le⟩
  have Δ:Tendsto (fun a:ℝ=>(D a).g a-E.g a) (𝓝[>]0) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have U:=(Sh.const_mul 2).add (a0.mul SS)
    simp only [mul_zero,zero_mul,add_zero] at U
    apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ U
    filter_upwards [B] with a ha
    exact uniform_comparison (D a) E ha.1 ha.2 a ⟨le_rfl,ha.2⟩
  constructor
  · have L:=Δ.add g0
    simp only [zero_add] at L
    apply L.congr
    intro a
    ring
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have T:=(a0.pow (N ℓ)).mul V1.norm
    have Nn:N ℓ≠0:=Nat.ne_of_gt ((by decide:0<4).trans_le (Nfour ℓ))
    simp only [zero_pow Nn,zero_mul] at T
    have U:=T.add ((a0.const_mul 2).mul SS)
    simp only [mul_zero,zero_mul,add_zero] at U
    apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ U
    filter_upwards [B] with a ha
    exact slope_bound (D a) ha.1 ha.2

#print axioms slope_bound
#print axioms actual_crossover_limits
end AdS5CFT4.Moduli.Absorb.Partial
