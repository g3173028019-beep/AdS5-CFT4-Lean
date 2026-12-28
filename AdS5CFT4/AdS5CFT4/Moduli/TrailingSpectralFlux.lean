import AdS5CFT4.Moduli.TrailingCompactFlux
/-! Actual worldsheet symplectic current. Conservation uses the differentiated
two-component solution, and is valid at every cutoff at nonzero Fourier frequency.
Local real counterterms cannot change its dissipative part. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Volterra
open Real Set Filter MeasureTheory
open scoped Topology
def oscillate (a:ℝ):ℂ:= -Complex.I*(a:ℂ)
def overlap (f j:ℂ):ℝ:=f.re*j.re+f.im*j.im
theorem overlap_derivative {α a b x:ℝ}{w:ℂ}{f j:ℝ→ℂ}(ha:α≠0)(hb:b≠0)
    (F:HasDerivAt f w x)(J:HasDerivAt j (-w/(b:ℂ)) x)
    (E:(a:ℂ)*w=oscillate α*(f x-(b:ℂ)*j x)):
    HasDerivAt (fun t=>overlap (f t) (j t)) 0 x:=by
  have re:=congrArg Complex.re E;have im:=congrArg Complex.im E
  simp [oscillate,Complex.mul_re,Complex.mul_im] at re im
  have balance:b*overlap w (j x)=overlap w (f x):=by
    apply mul_left_cancel₀ ha;unfold overlap;linear_combination w.im*re-w.re*im
  have Fr : HasDerivAt (fun t=>(f t).re) w.re x:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt x F
  have Fi : HasDerivAt (fun t=>(f t).im) w.im x:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt x F
  have Jr : HasDerivAt (fun t=>(j t).re) (-w/(b:ℂ)).re x:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt x J
  have Ji : HasDerivAt (fun t=>(j t).im) (-w/(b:ℂ)).im x:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt x J
  apply ((Fr.fun_mul Jr).fun_add (Fi.fun_mul Ji)).congr_deriv
  simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.neg_re,Complex.neg_im]
  unfold overlap at balance;field_simp [hb];linear_combination balance

theorem conserved (d:Fin 5) {α:ℝ}(nz:α≠0)(h:‖oscillate α‖<1/4){x:ℝ}(hx:0<x)(hu:x≤1):
    overlap (profile d (oscillate α) x) (P d (oscillate α) x)=1:=by
  let s:=oscillate α
  have D(t:ℝ)(ht:t∈uIcc x 1):HasDerivAt (fun y=>overlap (profile d s y) (P d s y)) 0 t:=by
    rw [uIcc_of_le hu] at ht
    have hp:=hx.trans_le ht.1
    apply overlap_derivative (a:=1-t^4) (b:=t^d.val) nz (pow_ne_zero _ hp.ne') (profile_deriv d s t)
    · simpa only [g,Complex.ofReal_pow,neg_div] using momentum_deriv d s hp ht.2
    · simpa only [Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one] using momentum_relation d h hp ht.2
  have c:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=1) (f':=fun _=>(0:ℝ)) D intervalIntegrable_const
  have one:overlap (profile d s 1) (P d s 1)=1:=by simp [profile_horizon,momentum_horizon,overlap]
  rw [one,intervalIntegral.integral_zero] at c;change overlap (profile d s x) (P d s x)=1;linarith
theorem dissipative (A ω:ℝ)(hω:ω≠0){f j:ℂ}(hf:f≠0)(E:overlap f j=1):
    -((A:ℂ)*oscillate ω*j/f).im/ω=A/Complex.normSq f:=by
  rw [Complex.div_im];unfold overlap at E
  simp only [oscillate,Complex.mul_im,Complex.mul_re,Complex.neg_im,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,neg_zero,neg_mul,
    mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,zero_add,add_zero,neg_one_mul,neg_neg]
  field_simp [(Complex.normSq_pos.mpr hf).ne',hω];linear_combination A*E
#print axioms conserved
end AdS5CFT4.Moduli.Trailing.Volterra
