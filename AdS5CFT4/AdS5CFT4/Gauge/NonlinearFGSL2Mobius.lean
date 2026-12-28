import AdS5CFT4.Gauge.NonlinearFGAnomaly
import Mathlib.Analysis.Complex.Basic
/-! Genuine finite classical SL(2,R) transformation of the upper
half-plane source, not the quantum modular group. The actual
Möbius denominator, imaginary part, first and second ordinary
derivatives along arbitrary real coordinate paths are computed.
They are the ingredients of the sigma tension covariance. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG.SL2
open Real Complex Filter
open scoped Topology ComplexConjugate
structure GroupElt where
  a:ℝ
  b:ℝ
  c:ℝ
  d:ℝ
  det:a*d-b*c=1
def den(g:GroupElt)(z:ℂ):ℂ:=(g.c:ℂ)*z+g.d
def mob(g:GroupElt)(z:ℂ):ℂ:=((g.a:ℂ)*z+g.b)/den g z
def J1(g:GroupElt)(z:ℂ):ℂ:=1/(den g z)^2
def J2(g:GroupElt)(z:ℂ):ℂ:= -2*(g.c:ℂ)/(den g z)^3
theorem den_ne(g:GroupElt){z:ℂ}(zp:0<z.im):den g z≠0:=by
  intro E
  have I:=congrArg Complex.im E
  simp [den,Complex.mul_im] at I
  have C:g.c=0:=I.resolve_right zp.ne'
  have R:=congrArg Complex.re E
  simp [den,C] at R
  have D:=g.det
  rw [C,R] at D
  norm_num at D
theorem actual_mob_im(g:GroupElt){z:ℂ}(zp:0<z.im):
    (mob g z).im=z.im/Complex.normSq (den g z):=by
  unfold mob
  rw [Complex.div_im]
  have N:Complex.normSq (den g z)≠0:=(Complex.normSq_pos.mpr (den_ne g zp)).ne'
  field_simp [N]
  simp [den,Complex.mul_im,Complex.mul_re]
  linear_combination z.im*g.det
theorem mob_im_pos(g:GroupElt){z:ℂ}(zp:0<z.im):0<(mob g z).im:=by
  rw [actual_mob_im g zp];exact div_pos zp (Complex.normSq_pos.mpr (den_ne g zp))
theorem actual_mob_jet(g:GroupElt){f:ℝ→ℂ}{t:ℝ}{p:ℂ}
    (D:HasDerivAt f p t)(P:0<(f t).im):
    HasDerivAt (fun s=>mob g (f s)) (J1 g (f t)*p) t:=by
  unfold mob den J1
  have N:=den_ne g P
  unfold den at N
  have E:((g.a:ℂ)*g.d-(g.b:ℂ)*g.c)=1:=by exact_mod_cast g.det
  apply (((D.const_mul (g.a:ℂ)).add_const (g.b:ℂ)).div
    ((D.const_mul (g.c:ℂ)).add_const (g.d:ℂ)) N).congr_deriv
  change ((g.a:ℂ)*p*((g.c:ℂ)*f t+g.d)-((g.a:ℂ)*f t+g.b)*((g.c:ℂ)*p))/((g.c:ℂ)*f t+g.d)^2 = (1/((g.c:ℂ)*f t+g.d)^2)*p
  field_simp [N]
  linear_combination p*E
theorem actual_J1_jet(g:GroupElt){f:ℝ→ℂ}{t:ℝ}{p:ℂ}
    (D:HasDerivAt f p t)(P:0<(f t).im):
    HasDerivAt (fun s=>J1 g (f s)) (J2 g (f t)*p) t:=by
  have V:=((D.const_mul (g.c:ℂ)).add_const (g.d:ℂ)).pow 2
  have E:((g.c:ℂ)*f t+g.d)^2≠0:=pow_ne_zero _ (den_ne g P)
  unfold J1 J2 den
  apply ((hasDerivAt_const t (1:ℂ)).div V E).congr_deriv
  norm_num
  field_simp [den_ne g P]
  <;>ring
theorem actual_mob_second_product(g:GroupElt){f p:ℝ→ℂ}{t:ℝ}{d e:ℂ}
    (D:HasDerivAt f d t)(P:0<(f t).im)(Dp:HasDerivAt p e t):
    HasDerivAt (fun s=>J1 g (f s)*p s) (J1 g (f t)*e+J2 g (f t)*d*p t) t:=by
  apply ((actual_J1_jet g D P).mul Dp).congr_deriv
  ring
#print axioms actual_mob_im
#print axioms actual_mob_jet
#print axioms actual_mob_second_product
end AdS5CFT4.Gauge.NonlinearFG.SL2
