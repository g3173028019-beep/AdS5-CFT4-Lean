import AdS5CFT4.Moduli.D3BornInfeldGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Fiol–Martínez-Montoya arXiv:1907.08161 Eqs2.13,4.1–4.3.
Leading far-zone LW scalar and derivative matching, standard EM LW
transverse amplitude and equal scalar/vector charge are physical
inputs. Lorentz −+++; actual improved stress, not canonical alone.
Measured axial angular specialization dΩ=2πdμ; no all-g identity. -/
noncomputable section
namespace AdS5CFT4.Moduli.ConformalRadiation
open Real MeasureTheory Set
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross)
def phi(c:ℝ)(d tau:ℝ→ℝ)(w:ℝ):ℝ:=c/d (tau w)
def phiSq(c:ℝ)(d tau:ℝ→ℝ)(w:ℝ):ℝ:=phi c d tau w^2
def scalarFlux(c:ℝ)(d tau:ℝ→ℝ)(w:ℝ):ℝ:=
 (deriv (phi c d tau) w)^2-(1/6:ℝ)*deriv (deriv (phiSq c d tau)) w
lemma phiJet(c:ℝ)(d d1 tau:ℝ→ℝ)(pos:∀s,0<d s)
 (D:∀s,HasDerivAt d (d1 s) s)(T:∀w,HasDerivAt tau (1/d (tau w)) w)(w:ℝ):
 HasDerivAt (phi c d tau) (-c*d1 (tau w)/d (tau w)^3) w:=by
 apply ((hasDerivAt_const w c).div ((D (tau w)).comp w (T w)) (pos _).ne').congr_deriv
 simp only [Function.comp_apply,Pi.pow_apply]
 field_simp [(pos (tau w)).ne'] <;>ring
lemma squareJet(c:ℝ)(d d1 tau:ℝ→ℝ)(pos:∀s,0<d s)
 (D:∀s,HasDerivAt d (d1 s) s)(T:∀w,HasDerivAt tau (1/d (tau w)) w)(w:ℝ):
 HasDerivAt (phiSq c d tau) (-2*c^2*d1 (tau w)/d (tau w)^4) w:=by
 apply ((phiJet c d d1 tau pos D T w).pow 2).congr_deriv
 unfold phi
 field_simp [(pos (tau w)).ne'] <;>ring <;> field_simp [(pos (tau w)).ne'] <;>ring
lemma actual_scalar_second(c:ℝ)(d d1 d2 tau:ℝ→ℝ)(pos:∀s,0<d s)
 (D:∀s,HasDerivAt d (d1 s) s)(D1:∀s,HasDerivAt d1 (d2 s) s)(T:∀w,HasDerivAt tau (1/d (tau w)) w)(w:ℝ):
 HasDerivAt (deriv (phiSq c d tau)) (c^2*(8*d1 (tau w)^2/d (tau w)^6-2*d2 (tau w)/d (tau w)^5)) w:=by
 have E:deriv (phiSq c d tau)=fun w=> -2*c^2*d1 (tau w)/d (tau w)^4:=by
   funext w;exact (squareJet c d d1 tau pos D T w).deriv
 rw [E]
 apply ((((D1 (tau w)).comp w (T w)).const_mul (-2*c^2)).div (((D (tau w)).comp w (T w)).pow 4) (pow_ne_zero _ (pos _).ne')).congr_deriv
 simp only [Function.comp_apply,Pi.pow_apply]
 field_simp [(pos (tau w)).ne'] <;>ring
/-- Genuine unit-normal transverse Maxwell amplitude and actual radial Poynting contraction. -/
def transv(n a:Vec):Vec:=fun i=>n i*dot n a-a i
def emFlux(c:ℝ)(n a:Vec):ℝ:=c^2*dot n (cross (transv n a) (cross n (transv n a)))
lemma triple_power(n p:Vec):dot n (cross p (cross n p))=dot n n*dot p p-(dot n p)^2:=by
 norm_num [dot,cross] <;>ring
lemma transverse_dot(n a:Vec):dot n (transv n a)=(dot n n-1)*dot n a:=by unfold transv dot;ring
lemma transverse_square(n a:Vec):dot (transv n a) (transv n a)=dot a a+(dot n n-2)*(dot n a)^2:=by unfold transv dot;ring
lemma actual_em(c:ℝ)(n a:Vec)(hn:dot n n=1):emFlux c n a=c^2*(dot a a-(dot n a)^2):=by
 rw [emFlux,triple_power,transverse_dot,transverse_square,hn];ring
/-- In the instantaneous rest frame d=1, d1=−n·a,
 d2=|a|²−n·j from u·a=0 and u·j=−a². j here is spatial jerk. -/
theorem actual_rest_flux(c:ℝ)(n a j:Vec)(d d1 d2 tau:ℝ→ℝ)(pos:∀s,0<d s)
 (D:∀s,HasDerivAt d (d1 s) s)(D1:∀s,HasDerivAt d1 (d2 s) s)(T:∀w,HasDerivAt tau (1/d (tau w)) w)
 (w:ℝ)(hn:dot n n=1)(h:d (tau w)=1)(h1:d1 (tau w)= -dot n a)(h2:d2 (tau w)=dot a a-dot n j):
 emFlux c n a+scalarFlux c d tau w=c^2/3*(4*dot a a-4*(dot n a)^2-dot n j):=by
 rw [actual_em c n a hn,scalarFlux,(phiJet c d d1 tau pos D T w).deriv,(actual_scalar_second c d d1 d2 tau pos D D1 T w).deriv,h,h1,h2];ring
/-- Literal leading conformal stress differs from the minimal result
 by a derivative of the squared retarded scalar envelope. Genuine
 FTC for a finite pulse with endpoint derivative equality (e.g.
 acceleration vanishes on both inertial ends). -/
theorem actual_pulse (F:ℝ→ℝ)(a b:ℝ)(H:∀w,HasDerivAt (deriv (fun s=>F s^2)) (deriv (deriv (fun s=>F s^2)) w) w)
 (I:IntervalIntegrable (fun w=>(deriv F w)^2) volume a b)
 (J:IntervalIntegrable (deriv (deriv (fun s=>F s^2))) volume a b)
 (endEq:deriv (fun s=>F s^2) b=deriv (fun s=>F s^2) a):
 (∫w in a..b,(deriv F w)^2-(1/6:ℝ)*deriv (deriv (fun s=>F s^2)) w)=(∫w in a..b,(deriv F w)^2):=by
 rw [intervalIntegral.integral_sub I (J.const_mul _),intervalIntegral.integral_const_mul,
   intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _=>H w) J,endEq,sub_self,mul_zero,sub_zero]
/-- Axially symmetric measured direction μ=cosθ; dΩ=2π dμ.
 This is the specialization of the preceding actual pointwise
 formula with acceleration A and longitudinal jerk J. -/
def axial(c A J μ:ℝ):ℝ:=c^2/3*(4*A^2*(1-μ^2)-J*μ)
lemma actual_axis_binding(c A J:ℝ)(n:Vec):
 let a:Vec:=![0,0,A]; let j:Vec:=![0,0,J]
 c^2/3*(4*dot a a-4*(dot n a)^2-dot n j)=axial c A J (n 2):=by
 dsimp only;norm_num [dot,axial] <;>ring <;>simp
#print axioms actual_axis_binding
def axialEnergy(c A J:ℝ):ℝ:=2*π*(∫μ in (-1:ℝ)..1,axial c A J μ)
def axialMomentum(c A J:ℝ):ℝ:=2*π*(∫μ in (-1:ℝ)..1,μ*axial c A J μ)
lemma actual_axial_energy(c A J:ℝ):axialEnergy c A J=(4*π*c^2)*(8/9)*A^2:=by
 let F:=fun μ:ℝ=>c^2/3*(4*A^2*(μ-μ^3/3)-J*μ^2/2)
 have H:∀x:ℝ,HasDerivAt F (axial c A J x) x:=by
   intro x
   apply (((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).const_mul (4*A^2)).sub (((hasDerivAt_pow 2 x).const_mul J).div_const 2)).const_mul (c^2/3)).congr_deriv
   unfold axial;ring
 have C:Continuous (axial c A J):=by unfold axial;fun_prop
 unfold axialEnergy
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>H x) (C.intervalIntegrable _ _)]
 dsimp [F];ring
lemma actual_axial_momentum(c A J:ℝ):axialMomentum c A J= -(4*π*c^2)*J/9:=by
 let F:=fun μ:ℝ=>c^2/3*(4*A^2*(μ^2/2-μ^4/4)-J*μ^3/3)
 have H:∀x:ℝ,HasDerivAt F (x*axial c A J x) x:=by
   intro x
   apply (((((((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 4)).const_mul (4*A^2)).sub (((hasDerivAt_pow 3 x).const_mul J).div_const 3)).const_mul (c^2/3))).congr_deriv
   unfold axial;ring
 have C:Continuous (fun x=>x*axial c A J x):=by unfold axial;fun_prop
 unfold axialMomentum
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>H x) (C.intervalIntegrable _ _)]
 dsimp [F];ring
/-- Independent *known* holographic Eq4.2 and weak B normalizations
 enter only here, not the true retarded derivatives or measured integrals. -/
def paperPattern(B A J μ:ℝ):ℝ:=B/6*(4*A^2*(1-μ^2)-J*μ)
lemma normalized_match(c B A J μ:ℝ)(h:c^2=B/2):axial c A J μ=paperPattern B A J μ:=by unfold axial paperPattern;rw [h];ring
#print axioms actual_scalar_second
#print axioms actual_rest_flux
#print axioms actual_pulse
#print axioms actual_axial_energy
#print axioms actual_axial_momentum
#print axioms normalized_match
end AdS5CFT4.Moduli.ConformalRadiation
