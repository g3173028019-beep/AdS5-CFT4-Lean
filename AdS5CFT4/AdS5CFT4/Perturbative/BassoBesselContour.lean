import AdS5CFT4.Perturbative.BassoAngularMoments
import AdS5CFT4.Perturbative.BassoIntegratingFactor
import Mathlib.MeasureTheory.Integral.CircleIntegral
/-! # Exact residue on every positive-radius Bethe contour
The angular moment of z^J E(z) is the oriented integral of z^(J−1) E(z)
divided by 2πi. Every radius gives the same Bessel number, evaluated using
the already checked infinite series in the chiral Wilson-edge construction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Complex MeasureTheory Filter Set Angular
open AdS5CFT4.Localization.ChiralEdgeLimit AdS5CFT4.Localization.WilsonChiralBessel
set_option linter.unusedSimpArgs false
def bessel (J:ℕ) (L:ℝ):=edgeI J (L^2/4)
def radMode (J:ℕ) (L R θ:ℝ):=(circleMap 0 R θ)^J*E L (circleMap 0 R θ)
theorem rad_to_weight (J:ℕ) (L R θ:ℝ):radMode J L R θ=
    (R:ℂ)^J*weight J (-(L*R)/2:ℝ) (-L/(2*R):ℝ) θ:=by
  have Z:circleMap 0 R θ=(R:ℂ)*ch 1 θ:=by rw [circleMap_zero];simp [ch,mul_comm I]
  have U:(ch 1 θ)⁻¹=ch (-1) θ:=by unfold ch;rw [←Complex.exp_neg];congr 1;push_cast;ring
  unfold radMode E weight;rw [Z,mul_pow,char_pow,mul_inv_rev,U];push_cast
  simp only [mul_one];rw [mul_assoc];congr 2;congr 1;ring
theorem rad_cont (J:ℕ) (L R:ℝ):Continuous (radMode J L R):=by
  simp_rw [funext (rad_to_weight J L R)];unfold weight ch;fun_prop
theorem rad_moment (J:ℕ) {R L:ℝ} (RR:0<R) (LL:0≤L):
    avg (radMode J L R)=(-1:ℂ)^J*(bessel J L:ℝ):=by
  rw [funext (rad_to_weight J L R),avg_const_mul,real_moment,
    show -(L*R)/2*(-L/(2*R))=L^2/4 by field_simp [RR.ne'];ring]
  unfold bessel edgeI;rw [show L^2/4=(L/2)^2 by ring,Real.sqrt_sq (by positivity : 0≤L/2)]
  push_cast;rw [←mul_assoc,←mul_pow,←mul_assoc,←mul_pow]
  congr 2;field_simp [Complex.ofReal_ne_zero.mpr RR.ne'] <;> ring

theorem oriented_integral (J:ℕ) {R L:ℝ} (RR:0<R) (LL:0≤L):
    (∮ z in C(0,R),z^J*E L z)=(2*(Real.pi:ℂ)*I)*((-1:ℂ)^(J+1)*(bessel (J+1) L:ℝ)):=by
  have H:=rad_moment (J+1) RR LL
  unfold avg at H
  have N:((2*Real.pi:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have M:(∫θ in (0:ℝ)..2*Real.pi,radMode (J+1) L R θ)=((2*Real.pi:ℝ):ℂ)*((-1:ℂ)^(J+1)*(bessel (J+1) L:ℝ)):=by
    rw [←H];field_simp [N]
  unfold circleIntegral; simp only [deriv_circleMap,smul_eq_mul]
  rw [show (fun θ:ℝ=>circleMap 0 R θ*I*((circleMap 0 R θ)^J*E L (circleMap 0 R θ)))=
    (fun θ=>I*radMode (J+1) L R θ) by funext θ;unfold radMode;rw [pow_succ];ring,
    intervalIntegral.integral_const_mul,M];push_cast;ring
theorem first_term_pos (J:ℕ) {L:ℝ} (LL:0<L):0<bessel J L:=by
  let u:=L^2/4
  have U:0<u:=by dsimp [u];positivity
  have A:=AdS5CFT4.Localization.ChiralBesselRecurrence.summable_a J U.le
  have V:0<thick J u:=by
    apply A.tsum_pos (fun n=>by unfold AdS5CFT4.Localization.ChiralBesselRecurrence.a;positivity) 0
    unfold AdS5CFT4.Localization.ChiralBesselRecurrence.a;positivity
  exact mul_pos (pow_pos (Real.sqrt_pos.mpr U) _) V
end AdS5CFT4.Perturbative.Basso
#print axioms AdS5CFT4.Perturbative.Basso.oriented_integral
