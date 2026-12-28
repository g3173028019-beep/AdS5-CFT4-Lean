import AdS5CFT4.Protected.TauKKGravitonNorm
/-! Absolute selected oriented TT–scalar–scalar vertex from the
original kinetic density and actual angular projection. Two
different modes may have equal degrees: their opposite complex
polarizations are kept independent. Multiplying by two gives the
real mixed term (two Hermitian orientations). The coupling is in
unit AdS coordinates and unit tensor trace polarization. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
open Complex Real MeasureTheory Finset Matrix
open AdS5CFT4.Gauge.GravitonCubic
open AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
open scoped Classical ComplexConjugate

def cubicCoupling(P:ℝ)(k l:ℕ):ℝ:=
 2*P*spinScale P (k+l)*canonScale P k*canonScale P l*externalAngularNorm (k+l)

lemma canon_scale_pos{P:ℝ}(hP:0<P)(k:ℕ):0<canonScale P k:=by
 unfold canonScale
 exact inv_pos.mpr (sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hP) (norm_pos k)))

lemma cubic_coupling_pos{P:ℝ}(hP:0<P)(k l:ℕ):0<cubicCoupling P k l:=by
 unfold cubicCoupling
 have A:=spin_scale_pos hP (k+l)
 have B:=canon_scale_pos hP k
 have C:=canon_scale_pos hP l
 have D:=norm_pos (k+l)
 positivity

lemma cubic_coupling_sq{P:ℝ}(hP:0<P)(k l:ℕ):
 cubicCoupling P k l^2=2*externalAngularNorm (k+l)/
 (P*externalAngularNorm k*externalAngularNorm l):=by
 unfold cubicCoupling
 simp only [mul_pow,spin_scale_sq hP,canon_scale_sq hP]
 field_simp [hP.ne',(norm_pos k).ne',(norm_pos l).ne',(norm_pos (k+l)).ne']

def degRatio(k l:ℕ):ℝ:=((k:ℝ)+1)*(k+2)*(l+1)*(l+2)/(((k:ℝ)+l+1)*(k+l+2))

lemma angular_gaunt_ratio(k l:ℕ):
 externalAngularNorm (k+l)/(externalAngularNorm k*externalAngularNorm l)=
 degRatio k l/(2*π^3):=by
 rw [external_measured_norm,external_measured_norm,external_measured_norm,pow_add]
 unfold degRatio
 push_cast
 field_simp [Real.pi_ne_zero,show (4:ℝ)^k≠0 by positivity,show (4:ℝ)^l≠0 by positivity,
   show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity,show (l:ℝ)+1≠0 by positivity,
   show (l:ℝ)+2≠0 by positivity,show (k:ℝ)+l+1≠0 by positivity,show (k:ℝ)+l+2≠0 by positivity]

theorem absolute_vertex_sq{P:ℝ}(hP:0<P)(k l:ℕ):
 cubicCoupling P k l^2=degRatio k l/(P*π^3):=by
 rw [cubic_coupling_sq hP]
 calc _=2/P*(externalAngularNorm (k+l)/(externalAngularNorm k*externalAngularNorm l)):=by ring
      _=_:=by rw [angular_gaunt_ratio];ring

theorem absolute_vertex{P:ℝ}(hP:0<P)(k l:ℕ):
 cubicCoupling P k l=sqrt (degRatio k l/(P*π^3)):=by
 rw [←absolute_vertex_sq hP,Real.sqrt_sq_eq_abs,abs_of_pos (cubic_coupling_pos hP _ _)]

theorem actual_quantized_vertex{P:ℝ}{N:ℕ}(hN:0<N)(Pval:P=(N:ℝ)^2/(8*π^5))(k l:ℕ):
 cubicCoupling P k l=(2*sqrt 2*π/(N:ℝ))*sqrt (degRatio k l):=by
 have hP:0<P:=by rw [Pval];positivity
 rw [absolute_vertex hP,Pval]
 have E:degRatio k l/((N:ℝ)^2/(8*π^5)*π^3)=(8*π^2/(N:ℝ)^2)*degRatio k l:=by
  field_simp [Real.pi_ne_zero,show (N:ℝ)≠0 by exact_mod_cast hN.ne']
 rw [E,sqrt_mul (by positivity),sqrt_div (by positivity),sqrt_mul (by norm_num:0≤(8:ℝ)),
   sqrt_sq (le_of_lt Real.pi_pos),sqrt_sq (by positivity)]
 have J:sqrt (8:ℝ)=2*sqrt 2:=by rw [show (8:ℝ)=4*2 by norm_num,sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
 rw [J]

theorem actual_canonical_vertex{P:ℝ}(hP:0<P)(k l:ℕ)(hkl:0<k+l)(a:ℂ)(H:M)(v w:I→ℂ):
 2*P*(∫s:RoundFive.S,angularTensor k l ((spinScale P (k+l):ℂ)*a) H
    (fun i=>(canonScale P k:ℂ)*v i) (fun i=>(canonScale P l:ℂ)*w i) s ∂RoundFive.angular)=
 cubicCoupling P k l*(a*pairC H v w).re:=by
 rw [actual_three_angle k l hkl]
 have E:pairC H (fun i=>(canonScale P k:ℂ)*v i) (fun i=>(canonScale P l:ℂ)*w i)=
  (canonScale P k:ℂ)*(canonScale P l:ℂ)*pairC H v w:=by
   simpa using pairC_scaled H 1 (canonScale P k) (canonScale P l) v w
 rw [E]
 unfold cubicCoupling
 simp only [mul_assoc,Complex.re_ofReal_mul]
 have K: a*((canonScale P k:ℂ)*((canonScale P l:ℂ)*pairC H v w))=
  (canonScale P k:ℂ)*((canonScale P l:ℂ)*(a*pairC H v w)):=by ring
 rw [K,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
 ring

#print axioms absolute_vertex
#print axioms actual_quantized_vertex
#print axioms actual_canonical_vertex
end AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
