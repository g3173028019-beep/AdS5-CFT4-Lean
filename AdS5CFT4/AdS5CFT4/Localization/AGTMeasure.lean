import AdS5CFT4.Localization.AGTDOZZ
import AdS5CFT4.Localization.MagneticCircle
import AdS5CFT4.Localization.VafaWittenEta
/-! The actual Liouville torus one-point integral on the physical
b=1 weight-one branch. Its normalized momentum-dependent DOZZ
coefficient is 4p² (previous theorem). The shifted character
exponent uses c=25, Δ=1+p²: Δ-c/24 = p²-1/24. Hence with
the supplied analytic Euler-block product the full holomorphic
character is exp(2π i τ p²)/η(τ). We independently evaluate
the genuine real Cartan integral and compare to the original
SU(2) Mehta vacuum. Full ℝ represents both reflected momenta;
using p>0 changes only the τ-independent overall constant. -/
noncomputable section
open Real MeasureTheory UpperHalfPlane ModularForm
namespace AdS5CFT4.Localization.AGT

def block(z:ℍ)(p:ℝ):ℂ:=Complex.exp (2*π*Complex.I*(z:ℂ)*(p:ℂ)^2)/eta (z:ℂ)
def onePoint(z:ℍ):ℝ:=∫p:ℝ,4*p^2*‖block z p‖^2
lemma character_weight(p:ℝ):1+p^2-(25:ℝ)/24=p^2-1/24:=by ring
lemma block_norm(z:ℍ)(p:ℝ):
    ‖block z p‖^2=Real.exp (-(4*π*z.im)*p^2)/‖eta (z:ℂ)‖^2:=by
  unfold block
  rw [norm_div,Complex.norm_exp,div_pow,←Real.exp_natCast_mul]
  congr 2
  rw [←Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  norm_num
  ring
theorem actual_partition(z:ℍ):onePoint z=MagneticCircle.vacuum z.im/‖eta (z:ℂ)‖^2:=by
  unfold onePoint MagneticCircle.vacuum
  simp_rw [block_norm,←mul_div_assoc,←integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p↦by ring)
lemma vacuum_closed{y:ℝ}(Y:0<y):MagneticCircle.vacuum y=1/(4*π*y*sqrt y):=by
  rw [MagneticCircle.vacuum_value Y]
  have E:(MagneticCircle.v y:ℝ)=1/(8*π*y):=by
    change 1/(8*π*|y|)=_
    rw [abs_of_pos Y]
  rw [E]
  have G:2*π*(1/(8*π*y))=1/(4*y):=by field_simp [pi_ne_zero,Y.ne'] <;> ring
  rw [G,sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one,sqrt_mul (by norm_num:0≤(4:ℝ))]
  norm_num
  field_simp [pi_ne_zero,Y.ne',(sqrt_pos.2 Y).ne'] <;> norm_num
theorem one_point_exact(z:ℍ):onePoint z=1/(4*π*z.im*sqrt z.im*‖eta (z:ℂ)‖^2):=by
  rw [actual_partition,vacuum_closed z.im_pos,div_div]
#print axioms actual_partition
#print axioms one_point_exact
end AdS5CFT4.Localization.AGT
