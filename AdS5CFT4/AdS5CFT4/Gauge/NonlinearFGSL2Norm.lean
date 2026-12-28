import AdS5CFT4.Gauge.NonlinearFGSL2Mobius
/-! Actual upper-half-plane target metric isometry and
Christoffel compensation of the nonlinear scalar tension.
The J₂ term from the genuine second derivative of a
Möbius transformed scalar is necessary. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG.SL2
open Real Complex
open scoped ComplexConjugate
theorem jac_norm(g:GroupElt)(z:ℂ):
    Complex.normSq (J1 g z)=1/(Complex.normSq (den g z))^2:=by
  unfold J1
  rw [Complex.normSq_div,map_pow,Complex.normSq_one]
theorem complex_conj_norm(z:ℂ):conj z*z=(Complex.normSq z:ℂ):=by
  apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;>ring
theorem actual_target_metric_isometry(g:GroupElt){z:ℂ}(zp:0<z.im)(p q:ℂ):
    (conj (J1 g z*p)*(J1 g z*q)).re/(mob g z).im^2=
      (conj p*q).re/z.im^2:=by
  have E:conj (J1 g z*p)*(J1 g z*q)=(Complex.normSq (J1 g z):ℂ)*(conj p*q):=by
    rw [map_mul,←complex_conj_norm (J1 g z)];ring
  rw [E,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,jac_norm,actual_mob_im g zp]
  have d:0<normSq (den g z):=Complex.normSq_pos.mpr (den_ne g zp)
  field_simp [d.ne',zp.ne']
theorem actual_connection_compensation(g:GroupElt){z:ℂ}(zp:0<z.im):
    J2 g z+Complex.I/((mob g z).im:ℂ)*(J1 g z)^2=
      Complex.I/(z.im:ℂ)*J1 g z:=by
  have D:=den_ne g zp
  have N:0<Complex.normSq (den g z):=Complex.normSq_pos.mpr D
  have B:(z.im:ℂ)≠0:=ofReal_ne_zero.mpr zp.ne'
  have N0:(Complex.normSq (den g z):ℂ)≠0:=ofReal_ne_zero.mpr N.ne'
  have E:Complex.I*(conj (den g z)-den g z)=2*(g.c:ℂ)*(z.im:ℂ):=by
    apply Complex.ext <;>simp [den,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;>ring
  rw [actual_mob_im g zp]
  push_cast
  unfold J1 J2
  rw [←complex_conj_norm (den g z)]
  field_simp [D,B,show conj (den g z)≠0 by simpa using D]
  linear_combination E
theorem actual_tension_covariance(g:GroupElt){z:ℂ}(zp:0<z.im)(lap grad2:ℂ):
    J1 g z*lap+J2 g z*grad2+Complex.I/((mob g z).im:ℂ)*((J1 g z)^2*grad2)=
      J1 g z*(lap+Complex.I/(z.im:ℂ)*grad2):=by
  linear_combination grad2*(actual_connection_compensation g zp)
theorem actual_tension_norm(g:GroupElt){z:ℂ}(zp:0<z.im)(T:ℂ):
    normSq (J1 g z*T)/(mob g z).im^2=normSq T/z.im^2:=by
  rw [normSq_mul,jac_norm,actual_mob_im g zp]
  have d:0<normSq (den g z):=Complex.normSq_pos.mpr (den_ne g zp)
  field_simp [d.ne',zp.ne']
#print axioms actual_target_metric_isometry
#print axioms actual_connection_compensation
#print axioms actual_tension_covariance
#print axioms actual_tension_norm
end AdS5CFT4.Gauge.NonlinearFG.SL2
