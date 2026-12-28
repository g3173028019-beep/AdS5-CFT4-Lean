import AdS5CFT4.SUSY.RadialSpectralEffective

/-! The effective energy/convergent moment hierarchy
approaches the actual lowest visible energy, even when
the raw reference measure has unbounded unsmeared energy
moments. Shift the reference time by one and prove the
new weighted measure is genuinely summable first. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse
open Real Set Filter
open scoped Topology Classical

lemma moment_shift_laplace (f:ℝ→ℝ)(k:ℕ)(a t:ℝ):
    exp (t*a)*moment f k t =
      exp a*(exp ((t-1)*a)*laplace (fun e=>momentCell f k e 1) (t-1)):=by
  unfold moment laplace
  simp_rw [←tsum_mul_left]
  apply tsum_congr
  intro e
  unfold momentCell
  have U:exp a*exp ((t-1)*a)=exp (t*a):=by rw [←exp_add];congr 1;ring
  have V:exp (-(1:ℝ)*e)*exp (-(t-1)*e)=exp (-t*e):=by rw [←exp_add];congr 1;ring
  calc
    _=exp (t*a)*(f e*e^k*exp (-t*e)):=by ring
    _=(exp a*exp ((t-1)*a))*(f e*e^k*(exp (-(1:ℝ)*e)*exp (-(t-1)*e))):=by rw [U,V]
    _=_:=by ring

theorem actual_normalized_moment_limit (f:ℝ→ℝ)(F:Summable fun e=>‖f e‖)(L:∀e<0,f e=0)
    (k:ℕ)(a:ℝ)(A:∀e<a,f e=0):
    Tendsto (fun t=>exp (t*a)*moment f k t) atTop (𝓝 (f a*a^k)):=by
  let g:ℝ→ℝ:=fun e=>momentCell f k e 1
  have S:Summable (fun e=>‖g e‖):=
    (F.mul_right (momentBound k 1)).of_nonneg_of_le (fun e=>norm_nonneg _) (moment_norm_bound f L k zero_lt_one le_rfl)
  have G:∀e<a,g e=0:=by intro e h;simp [g,momentCell,A e h]
  have D:=actual_lowest_limit g a S G
  have U:Tendsto (fun t:ℝ=>t-1) atTop atTop:=by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have V:exp a*g a=f a*a^k:=by
    unfold g momentCell
    simp only [neg_mul,one_mul,exp_neg]
    rw [show exp a*(f a*(a^k*(exp a)⁻¹))=f a*a^k*(exp a*(exp a)⁻¹) by ring,
      mul_inv_cancel₀ (exp_pos a).ne',mul_one]
  have J:=(D.comp U).const_mul (exp a)
  rw [V] at J
  apply J.congr'
  exact Eventually.of_forall (fun t=>(moment_shift_laplace f k a t).symm)

theorem actual_effective_limit (f:ℝ→ℝ)(F:Summable fun e=>‖f e‖)(L:∀e<0,f e=0)
    (a:ℝ)(A:∀e<a,f e=0)(W:0<f a):
    Tendsto (effectiveEnergy f) atTop (𝓝 a):=by
  have T0:=actual_normalized_moment_limit f F L 0 a A
  have T1:=actual_normalized_moment_limit f F L 1 a A
  simp only [pow_zero,pow_one,mul_one] at T0 T1
  have J:=T1.div T0 W.ne'
  rw [mul_div_cancel_left₀ a W.ne'] at J
  apply J.congr'
  exact Eventually.of_forall (fun t=>by
    change (exp (t*a)*moment f 1 t)/(exp (t*a)*moment f 0 t)=moment f 1 t/moment f 0 t
    rw [mul_div_mul_left _ _ (exp_pos (t*a)).ne'])

#print axioms actual_normalized_moment_limit
#print axioms actual_effective_limit
end AdS5CFT4.SUSY.RadialSpectralInverse
