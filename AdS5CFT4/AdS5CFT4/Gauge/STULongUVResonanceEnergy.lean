import AdS5CFT4.Gauge.STULongUVGrowthEnergy
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Finset
open scoped Topology ComplexConjugate
theorem uv_resonant_energy_nonneg(x R:ℂ)(t K:ℝ)(tp:0<t)(K0:0≤K)
    (H:‖R‖≤K/sqrt t):0≤3*Complex.normSq x/t^2+2*(conj x*R).re+K^2*t/3:=by
  have A:=Complex.abs_re_le_norm (conj x*R)
  rw [norm_mul,Complex.norm_conj] at A
  have L:-(‖x‖*‖R‖)≤(conj x*R).re:=by linarith [neg_le_abs (conj x*R).re]
  have P:‖x‖*‖R‖≤‖x‖*(K/sqrt t):=mul_le_mul_of_nonneg_left H (norm_nonneg _)
  have E:3*‖x‖^2/t^2-2*‖x‖*(K/sqrt t)+K^2*t/3=(3*‖x‖/t-K*sqrt t)^2/3:=by
    let u:=sqrt t
    have up:0<u:=sqrt_pos.mpr tp
    have T:t=u^2:=(sq_sqrt tp.le).symm
    change 3*‖x‖^2/t^2-2*‖x‖*(K/u)+K^2*t/3=(3*‖x‖/t-K*u)^2/3
    rw [T]
    field_simp [up.ne'] <;>ring
  have Q:0≤(3*‖x‖/t-K*sqrt t)^2/3:=by positivity
  rw [←E] at Q
  rw [Complex.normSq_eq_norm_sq]
  linarith
/-- The actual indicial exponent-two coordinate has no divergent
mode under an O(t⁻¹/²) perturbing force. The completed square
supplies a genuine ordinary differential estimate. -/
theorem uv_resonant_coordinate_bound{x R:ℝ→ℂ}{δ K:ℝ}(dp:0<δ)(K0:0≤K)
    (J:∀t∈Ioo 0 δ,HasDerivAt x (((2/t:ℝ)) • x t+(t:ℝ) • R t) t)
    (B:∀t∈Ioo 0 δ,‖R t‖≤K/sqrt t):
    ∃C:ℝ,0≤C∧∀t∈Ioo 0 (δ/2),‖x t‖≤C*sqrt t:=by
  let E(t:ℝ):ℝ:=Complex.normSq (x t)/t+(K^2/6)*t^2
  let d(t:ℝ):ℝ:=3*Complex.normSq (x t)/t^2+2*(conj (x t)*R t).re+K^2*t/3
  have V(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt E (d t) t:=by
    have G:=uv_normSq_jet (J t ht)
    apply ((G.div (hasDerivAt_id' t) ht.1.ne').add (((hasDerivAt_id' t).pow 2).const_mul (K^2/6))).congr_deriv
    dsimp [d]
    norm_num [Complex.real_smul,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    field_simp [ht.1.ne'] <;>ring
  have Mono:MonotoneOn E (Ioo 0 δ):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ) (fun t ht=>(V t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(V t (by simpa only [interior_Ioo] using ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have T:t∈Ioo 0 δ:=by simpa only [interior_Ioo] using ht
    rw [(V t T).deriv]
    exact uv_resonant_energy_nonneg (x t) (R t) t K T.1 K0 (B t T)
  let A:=E (δ/2)
  have A0:0≤A:=by unfold A E;exact add_nonneg (div_nonneg (Complex.normSq_nonneg _) (by positivity)) (by positivity)
  refine ⟨sqrt A,sqrt_nonneg _,?_⟩
  intro t ht
  have T:t∈Ioo 0 δ:=⟨ht.1,by linarith [ht.2]⟩
  have M:E t≤A:=Mono T ⟨by positivity,by linarith⟩ ht.2.le
  have U:‖x t‖^2/t≤E t:=by
    unfold E
    rw [Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (by positivity)
  have W:‖x t‖^2≤(sqrt A*sqrt t)^2:=by
    rw [mul_pow,sq_sqrt A0,sq_sqrt ht.1.le]
    exact (div_le_iff₀ ht.1).mp (U.trans M)
  nlinarith [norm_nonneg (x t),mul_nonneg (sqrt_nonneg A) (sqrt_nonneg t)]
#print axioms uv_resonant_energy_nonneg
#print axioms uv_resonant_coordinate_bound
end AdS5CFT4.Gauge.STULongDual
