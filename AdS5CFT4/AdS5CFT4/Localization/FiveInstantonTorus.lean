import AdS5CFT4.Localization.FiveInstantonD4
import AdS5CFT4.Localization.TensorTorusKK
/-! # Two-scale torus compactification of the instanton particle
The period-one metric ds²=(A/y)(du+x dv)²+Ay dv² is decomposed
into actual KK circle radius and base circumference. The original
free tensor Fourier spectrum is rewritten in terms of these two
radii. The D0/5d instanton charge is compared to the fiber KK label
with the stated physical identification (not a multi-instanton
state construction). -/
open Real Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.FiveInstanton
open TensorTorus

def radiusU(A y:ℝ):ℝ:=sqrt (A/y)/(2*π)
def radiusV(A y:ℝ):ℝ:=sqrt (A*y)/(2*π)
theorem radiusU_pos{A y:ℝ}(P:0<A)(Y:0<y):0<radiusU A y:=by unfold radiusU;positivity
theorem radiusV_pos{A y:ℝ}(P:0<A)(Y:0<y):0<radiusV A y:=by unfold radiusV;positivity
theorem radiusU_sq{A y:ℝ}(P:0<A)(Y:0<y):
    radiusU A y^2=(A/y)/(2*π)^2:=by
  dsimp [radiusU];rw [div_pow,sq_sqrt (by positivity)]
theorem radiusV_sq{A y:ℝ}(P:0<A)(Y:0<y):
    radiusV A y^2=(A*y)/(2*π)^2:=by
  dsimp [radiusV];rw [div_pow,sq_sqrt (by positivity)]
theorem radius_ratio{A y:ℝ}(P:0<A)(Y:0<y):
    radiusV A y=y*radiusU A y:=by
  have H:=radiusU_sq P Y
  have J:=radiusV_sq P Y
  have R:radiusV A y^2=(y*radiusU A y)^2:=by rw [mul_pow,H,J];field_simp [Y.ne',pi_ne_zero] <;> ring
  have Vpos:=radiusV_pos P Y
  have B:=mul_pos Y (radiusU_pos P Y)
  nlinarith only [R,Vpos,B,sq_nonneg (radiusV A y-y*radiusU A y)]
-- The previous equality may also be used in squared-radius form.
theorem geometry_metric(x y A:ℝ)(Y:0<y)(P:0<A)(v:TorusOne):
    (∑i:Fin 2,∑j:Fin 2,torusMetric x y A i j*v i*v j)=
      (2*π*radiusU A y)^2*(v 0+x*v 1)^2+(2*π*radiusV A y)^2*(v 1)^2:=by
  simp [torusMetric,Fin.sum_univ_two,mul_pow,radiusU_sq P Y,radiusV_sq P Y]
  field_simp [Y.ne',pi_ne_zero] <;> ring
theorem actual_split_kk(x y A:ℝ)(Y:0<y)(P:0<A)(n m:ℤ):
    kkMassSq x y A (n,m)=((n:ℝ)/radiusU A y)^2+
      (((m:ℝ)-x*(n:ℝ))/radiusV A y)^2:=by
  rw [div_pow,div_pow,radiusU_sq P Y,radiusV_sq P Y]
  unfold kkMassSq
  simp only [Prod.fst,Prod.snd]
  field_simp [Y.ne',P.ne',pi_ne_zero] <;> ring
def coupling4Sq(g5 R:ℝ):ℝ:=g5/(2*π*R)
def kkG5(R:ℝ):ℝ:=8*π^2*R
def BPSmass(g5:ℝ)(n:ℤ):ℝ:=(8*π^2/g5)*|(n:ℝ)|
theorem actual_KK_mass{R:ℝ}(R0:0<R)(n:ℤ):BPSmass (kkG5 R) n=|(n:ℝ)|/R:=by
  unfold BPSmass kkG5
  field_simp [R0.ne',pi_ne_zero] <;> ring
theorem g5_radius_D4{gs l:ℝ}:g5Sq gs l=kkG5 (gs*l):=by unfold kkG5 g5Sq;ring
theorem tau_kinetic{A y:ℝ}(P:0<A)(Y:0<y):
    4*π/coupling4Sq (kkG5 (radiusU A y)) (radiusV A y)=y:=by
  rw [radius_ratio P Y]
  unfold coupling4Sq kkG5
  field_simp [(radiusU_pos P Y).ne',Y.ne',pi_ne_zero] <;> ring
theorem wrapped_particle_action{g5 R:ℝ}(G:0<g5)(R0:0<R)(n:ℤ):
    2*π*R*BPSmass g5 n=(8*π^2/coupling4Sq g5 R)*|(n:ℝ)|:=by
  unfold BPSmass coupling4Sq
  field_simp [G.ne',R0.ne',pi_ne_zero] <;> ring
theorem wrapped_tau_action{A y:ℝ}(P:0<A)(Y:0<y)(n:ℤ):
    2*π*radiusV A y*BPSmass (kkG5 (radiusU A y)) n=2*π*y*|(n:ℝ)|:=by
  rw [actual_KK_mass (radiusU_pos P Y),radius_ratio P Y]
  field_simp [(radiusU_pos P Y).ne'] <;> ring
/-- Parallel transport of a fiber momentum mode through a unit base circle;
its true phase is the KK connection's x-dependent holonomy. -/
def chargedTransport(x:ℝ)(n:ℤ)(v:ℝ):ℂ:=Complex.exp (Complex.I*(2*π*(n:ℝ)*x*v:ℝ))
theorem actual_parallel(x:ℝ)(n:ℤ)(v:ℝ):
    HasDerivAt (chargedTransport x n) (Complex.I*(2*π*(n:ℝ)*x:ℝ)*chargedTransport x n v) v:=by
  unfold chargedTransport
  have H:=(((hasDerivAt_id' v).const_mul (2*π*(n:ℝ)*x)).ofReal_comp).const_mul Complex.I
  simpa [mul_comm,mul_left_comm,mul_assoc] using H.cexp
theorem charged_monodromy(x:ℝ)(n:ℤ)(v:ℝ):
    chargedTransport x n (v+1)=chargedTransport x n v*Complex.exp (Complex.I*(2*π*(n:ℝ)*x:ℝ)):=by
  unfold chargedTransport
  rw [←Complex.exp_add];congr 1;push_cast;ring
theorem wrapped_fugacity{A y:ℝ}(P:0<A)(Y:0<y)(x:ℝ)(n:ℤ):
    Complex.exp (-(2*π*radiusV A y*BPSmass (kkG5 (radiusU A y)) n:ℝ))*
      chargedTransport x n 1=
      Complex.exp (-(2*π*y*|(n:ℝ)|:ℝ)+Complex.I*(2*π*(n:ℝ)*x:ℝ)):=by
  rw [wrapped_tau_action P Y]
  unfold chargedTransport
  rw [←Complex.exp_add];congr 1;push_cast;ring
#print axioms geometry_metric
#print axioms actual_split_kk
#print axioms tau_kinetic
#print axioms wrapped_particle_action
#print axioms wrapped_fugacity
end AdS5CFT4.Localization.FiveInstanton
