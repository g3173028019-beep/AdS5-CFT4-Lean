import AdS5CFT4.SUSY.HahnVerticalProfile

/-! # An honest first Mellin inversion before the lightcone limit
The unspecialized second Mellin frequency makes one beta exponent complex.
Two shifts of the other (real) exponent suffice for absolute integrability,
uniformity in that second frequency not being needed at this step. -/
open Real Set MeasureTheory FourierTransform
open scoped FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.ComplexBeta
open BetaContour AdS4CFT3.MellinContactDoubleFourier

theorem cont (A B:ℂ):Continuous (L A B):=by
  unfold L X Y
  exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp (continuous_sigmoid.log
    (fun x↦(sigmoid_pos x).ne'))).mul_const _).add ((Complex.continuous_ofReal.comp
    ((continuous_const.sub continuous_sigmoid).log (fun x↦(sub_pos.mpr (sigmoid_lt_one x)).ne'))).mul_const _))

theorem normL (A B:ℂ)(t:ℝ):‖L A B t‖=‖profile A.re B.re t‖:=by
  unfold L profile;simp [L,Complex.norm_exp,Complex.add_re,Complex.mul_re]

theorem intL {A B:ℂ}(a:0<A.re)(b:0<B.re):Integrable (L A B):=by
  apply (ip a b).norm.mono' (cont A B).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t↦(normL A B t).le)

theorem ft {A B:ℂ}(a:0<A.re)(b:0<B.re)(x:ℝ):
    𝓕 (L A B) x=ratio (A+freq x) (B-freq x):=by
  rw [formula,←euler (by simpa [freq] using a) (by simpa [freq] using b)]
  apply integral_congr_ae;filter_upwards with t
  unfold L phase;rw [←Complex.exp_add];congr 1
  have H:((X t:ℂ)-(Y t:ℂ))=t:=by exact_mod_cast logit t
  unfold freq;push_cast;linear_combination (-2*(π:ℂ)*x*Complex.I)*(-H)

theorem cft {A B:ℂ}(a:0<A.re)(b:0<B.re):Continuous (𝓕 (L A B)):=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (intL a b)

theorem shiftB {z w:ℂ}(a:0<z.re)(b:0<w.re):
    w*(w+1)*ratio z w=(z+w)*(z+w+1)*ratio z (w+2):=by
  have pos:0<(z+w).re:=by simpa using add_pos a b
  have nz (v:ℂ)(h:0<v.re):v≠0:=fun H↦by simp [H] at h
  have bn:0<(w+1).re:=by simp;linarith
  have sn:0<(z+w+1).re:=by simp only [Complex.add_re,Complex.one_re] at *;linarith only [pos]
  unfold ratio
  rw [show z+(w+2)=(z+w+1)+1 by ring,show w+2=(w+1)+1 by ring,
    Complex.Gamma_add_one _ (nz _ bn),Complex.Gamma_add_one _ (nz _ b),
    Complex.Gamma_add_one _ (nz _ sn),Complex.Gamma_add_one _ (nz _ pos)]
  field_simp [nz _ sn,nz _ pos,Complex.Gamma_ne_zero_of_re_pos pos] <;>ring

theorem intFT {A:ℂ}{B:ℝ}(a:0<A.re)(b:0<B):Integrable (𝓕 (L A (B:ℂ))):=by
  let C:=‖(A+B)*(A+B+1)‖*(∫t,‖L A ((B:ℂ)+2) t‖)
  have BP:0<((B:ℂ)+2).re:=by simp;linarith
  have k:2*π/B≠0:=by positivity
  apply ((integrable_inv_one_add_mul_sq k).const_mul (C/B^2)).mono' (cft a b).aestronglyMeasurable
  filter_upwards with x
  have eq: ((B:ℂ)-freq x)*((B:ℂ)-freq x+1)*𝓕 (L A (B:ℂ)) x=
      (A+B)*(A+B+1)*𝓕 (L A ((B:ℂ)+2)) x:=by
    rw [ft a b,ft a BP,shiftB (by simpa [freq] using a) (by simpa [freq] using b)]
    congr 2 <;>ring
  have eqn:=congrArg norm eq
  simp only [norm_mul] at eqn
  have bound:‖(B:ℂ)-freq x‖*‖(B:ℂ)-freq x+1‖*‖𝓕 (L A (B:ℂ)) x‖≤C:=by
    rw [eqn];unfold C;rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (by positivity)
  have Z:‖(B:ℂ)-freq x‖^2=B^2+(2*π*x)^2:=square_minus B x
  have Y:‖(B:ℂ)-freq x+1‖^2=(B+1)^2+(2*π*x)^2:=by
    convert square_minus (B+1) x using 2 <;>push_cast <;>ring
  have le:‖(B:ℂ)-freq x‖≤‖(B:ℂ)-freq x+1‖:=by nlinarith only [Z,Y,b,norm_nonneg ((B:ℂ)-freq x+1)]
  have T:0<B^2+(2*π*x)^2:=by positivity
  calc ‖𝓕 (L A (B:ℂ)) x‖≤C/(B^2+(2*π*x)^2):=by
         apply (le_div_iff₀ T).mpr;rw [←Z,pow_two];calc
           _=‖(B:ℂ)-freq x‖*‖(B:ℂ)-freq x‖*‖𝓕 (L A (B:ℂ)) x‖:=by ring
           _≤_:=le_trans (by gcongr) bound
       _=(C/B^2)*(1+(2*π/B*x)^2)⁻¹:=by field_simp [b.ne'] <;>ring

theorem reflect (A B:ℂ)(t:ℝ):L A B (-t)=L B A t:=by
  unfold L X Y;rw [sigmoid_neg,sub_sub_cancel,add_comm]

theorem double {A:ℂ}{B:ℝ}(a:0<A.re)(b:0<B)(x:ℝ):𝓕 (𝓕 (L A (B:ℂ))) x=L B A x:=by
  have H:=congrFun ((cont A _).fourierInv_fourier_eq (intL a b) (intFT a b)) (-x)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,reflect] at H;exact H

theorem glue4 {A C:ℂ}{B D:ℝ}(a:0<A.re)(b:0<B)(c:0<C.re)(d:0<D)(v:ℝ):
    (∫x,phase x v*(Complex.Gamma (A+freq x)*Complex.Gamma ((B:ℂ)-freq x))*
      (Complex.Gamma (C+freq x)*Complex.Gamma ((D:ℂ)-freq x)))=
    (Complex.Gamma (A+B)*Complex.Gamma (C+D))*(∫t,L C (D:ℂ) t*L (B:ℂ) A (t+v)):=by
  let f:=fun x:ℝ↦phase x v*𝓕 (L A (B:ℂ)) x
  have contf:Continuous f:=(by unfold phase;fun_prop:Continuous (fun x:ℝ↦phase x v)).mul (cft a b)
  have intf:Integrable f:=by
    apply (intFT a b).norm.mono' contf.aestronglyMeasurable
    filter_upwards with x;unfold f;rw [norm_mul,phase_norm,one_mul]
  have FT (t:ℝ):𝓕 f t=L (B:ℂ) A (t+v):=by
    rw [formula,←double a b (t+v),formula];apply integral_congr_ae;filter_upwards with x
    unfold f;rw [phase_add];ring
  have H:=translated f (L C (D:ℂ)) contf (cont C _) intf (intL c d) 0
  simp only [add_zero,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at H
  simp_rw [FT] at H
  rw [←H,←integral_const_mul];apply integral_congr_ae;filter_upwards with x
  have un (Z:ℂ)(z:0<Z.re)(h:ℝ)(k:0<h): Complex.Gamma (Z+freq x)*Complex.Gamma ((h:ℂ)-freq x)=
      Complex.Gamma (Z+h)*𝓕 (L Z (h:ℂ)) x:=by
    rw [ft z k,ratio,show Z+freq x+((h:ℂ)-freq x)=Z+h by ring]
    field_simp [Complex.Gamma_ne_zero_of_re_pos (show 0<(Z+h).re by simpa using add_pos z k)]
  unfold f;rw [un A a B b,un C c D d];ring

theorem glue {A:ℂ}{B D:ℝ}(a:0<A.re)(b:0<B)(d:0<D)(v:ℝ):
    (∫x,phase x v*(Complex.Gamma (A+freq x)*Complex.Gamma ((B:ℂ)-freq x))*
      (Complex.Gamma (A+freq x)*Complex.Gamma ((D:ℂ)-freq x)))=
    (Complex.Gamma (A+B)*Complex.Gamma (A+D))*(∫t,L A (D:ℂ) t*L (B:ℂ) A (t+v)):=glue4 a b a d v

#print axioms glue
end AdS5CFT4.SUSY.ComplexBeta
