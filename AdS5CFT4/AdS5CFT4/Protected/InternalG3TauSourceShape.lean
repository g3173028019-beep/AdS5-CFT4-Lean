import AdS5CFT4.Protected.InternalG3TauSourceKernel
/-! Exact dilation of the true long-leg source shape and its
one-higher-power moment. This uses the independent dimension-four
Gaussian/Gamma kernel mass; the affine boundary Jacobian is
kept explicit rather than evaluating a formal delta function. -/
noncomputable section
namespace AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
open Real MeasureTheory Set
open AdS5CFT4.Protected.Witten
def rawShape(p:ℕ)(v:E4):ℝ:=((1+‖v‖^2)^p)⁻¹
def shape(p:ℕ)(v:E4):ℝ:=sourceNorm p*rawShape p v
def moved(z:ℝ)(w v:E4):E4:=w+z•v
lemma raw_shape_eq(p:ℕ)(v:E4):rawShape p v=kernelShape 4 p v:=by
 unfold rawShape kernelShape
 rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
lemma mass_ne(p:ℕ)(hp:2<p):kernelMass 4 p≠0:=by
 rw [mass_four (by exact_mod_cast hp)]
 have P:2<(p:ℝ):=by exact_mod_cast hp
 exact (div_pos (by positivity) (mul_pos (by linarith) (by linarith))).ne'
lemma shape_integrable(p:ℕ)(hp:2<p):Integrable (shape p):=by
 unfold shape
 simp_rw [raw_shape_eq]
 exact (kernelShape_integrable 4 (by norm_num;exact_mod_cast hp)).const_mul _
theorem shape_unit_mass(p:ℕ)(hp:2<p):(∫v:E4,shape p v)=1:=by
 unfold shape sourceNorm
 simp_rw [raw_shape_eq]
 rw [integral_const_mul,←kernelMass,inv_mul_cancel₀ (mass_ne p hp)]
theorem shape_frac_mass(p:ℕ)(hp:2<p):
 (∫v:E4,shape p v*(1+‖v‖^2)⁻¹)=((p:ℝ)-2)/p:=by
 have J(v:E4):shape p v*(1+‖v‖^2)⁻¹=sourceNorm p*rawShape (p+1) v:=by
   unfold shape rawShape
   rw [pow_succ (1+‖v‖^2) p,mul_inv]
   ring
 simp_rw [J,raw_shape_eq]
 rw [integral_const_mul,←kernelMass,sourceNorm,
   mass_four (by exact_mod_cast hp),mass_four (by exact_mod_cast (show 2<p+1 by omega))]
 push_cast
 have A:(p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
 have B:(p:ℝ)-1≠0:=by linarith [show (p:ℝ)>2 by exact_mod_cast hp]
 have C:(p:ℝ)-2≠0:=by linarith [show (p:ℝ)>2 by exact_mod_cast hp]
 rw [show (p:ℝ)+1-1=p by ring,show (p:ℝ)+1-2=p-1 by ring]
 field_simp [A,B,C,Real.pi_ne_zero]

lemma moved_distance(z:ℝ)(hz:0<z)(w v:E4):dist (moved z w v) w=z*‖v‖:=by
 unfold moved
 rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]

theorem actual_heavy_shape(p:ℕ)(z:ℝ)(hz:0<z)(w v:E4):
 bulk p z (moved z w v) w=z⁻¹^p*shape p v:=by
 unfold bulk shape rawShape
 rw [moved_distance z hz]
 have A:z/((z*‖v‖)^2+z^2)=z⁻¹*(1+‖v‖^2)⁻¹:=by
   field_simp [hz.ne',show 0<(z*‖v‖)^2+z^2 by positivity,show 0<(1+‖v‖^2) by positivity]
   ring
 rw [A,mul_pow,inv_pow]
 ring

lemma heavy_fraction(z:ℝ)(hz:0<z)(w v:E4):
 frac z (moved z w v) w=(1+‖v‖^2)⁻¹:=by
 unfold frac
 rw [moved_distance z hz]
 field_simp [hz.ne',show 0<(z*‖v‖)^2+z^2 by positivity,show 0<(1+‖v‖^2) by positivity]
 ring

def test(q:ℕ)(x y w:E4)(chi:E4→ℝ)(z:ℝ)(v:E4):ℝ:=
 chi (moved z w v)*short q z (moved z w v) x*short 4 z (moved z w v) y
def weight(q:ℕ)(x y w:E4)(z:ℝ)(v:E4):ℝ:=
 ((q+4:ℕ):ℝ)*(1-2*(1+‖v‖^2)⁻¹)+(q:ℝ)*(1-2*frac z (moved z w v) x)-4*(1-2*frac z (moved z w v) y)
def scaledFlux(q:ℕ)(x y w:E4)(chi:E4→ℝ)(z:ℝ)(v:E4):ℝ:=
 shape (q+4) v*test q x y w chi z v*weight q x y w z v

theorem actual_scaled_flux(q:ℕ)(hq:0<q)(z:ℝ)(hz:0<z)(x y w v:E4)(chi:E4→ℝ):
 z^4*(chi (moved z w v)*sourceFlux q z (moved z w v) x y w)=
 sourceNorm q*sourceNorm 4*scaledFlux q x y w chi z v:=by
 rw [show z^4*(chi (moved z w v)*sourceFlux q z (moved z w v) x y w)=
   chi (moved z w v)*(z^4*sourceFlux q z (moved z w v) x y w) by ring,
   shifted_source_factor q hq z hz,actual_heavy_shape _ z hz,heavy_fraction z hz,
   bulk_factor q,bulk_factor 4]
 unfold scaledFlux test weight
 have F:z⁻¹^(q+4)*z^q*z^4=1:=by
   rw [mul_assoc,←pow_add,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hz.ne')]
 calc
   _=z⁻¹^(q+4)*z^q*z^4*(sourceNorm q*sourceNorm 4*
      (shape (q+4) v*(chi (moved z w v)*short q z (moved z w v) x*short 4 z (moved z w v) y)*
      (((q+4:ℕ):ℝ)*(1-2*(1+‖v‖^2)⁻¹)+(q:ℝ)*(1-2*frac z (moved z w v) x)-4*(1-2*frac z (moved z w v) y)))):=by ring
   _=_:=by rw [F,one_mul]

#print axioms shape_unit_mass
#print axioms shape_frac_mass
#print axioms actual_scaled_flux
end AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
