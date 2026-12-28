import AdS5CFT4.Gauge.RNOffCartanCurvature
import AdS5CFT4.Gauge.RNScalarExterior
import AdS5CFT4.Gauge.RNScalarEqualSTU
/-! Genuine original SO(6) gauge kinetic density of the static homogeneous
charged transverse root on RN-AdS5. The background is subtracted before
taking the quadratic form. The independent actual RN static metric and
volume are reused, but the transverse vector contractions are derived
from the original 5d two-form, not a scalar weight with changed charge. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffCartan
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.SO6 (Ix gaugeDensity curvature)
open AdS5CFT4.Gauge.RNScalar
open AdS5CFT4.Moduli.Charge

def rawStatic(L u F g b bd s t sd td:ℝ):ℝ:=
  -Real.sqrt (-(staticGram L u F).det)*
  (∑i:Ix,∑j:Ix,staticInverse L u F i i*staticInverse L u F j j*
    (gaugeDensity (1:AdS5CFT4.Gauge.SO6.Mat)
      (curvature g (connection b s t) (part bd sd td) i j)-
      gaugeDensity 1 (backgroundF bd i j)))

theorem original_transverse_radial {L u F:ℝ}(lp:0<L)(up:0<u)(fp:0<F)
    (g b bd s t sd td:ℝ):
    rawStatic L u F g b bd s t sd td=
      u/L*(F*(sd^2+td^2)-(2*g*b)^2/F*(s^2+t^2)):=by
  unfold rawStatic
  rw [actual_volume lp up fp]
  simp_rw [true_offCartan_curvature g b bd s t sd td]
  have Z:gaugeDensity (1:AdS5CFT4.Gauge.SO6.Mat) 0=0:=by
    simp [gaugeDensity,AdS5CFT4.Gauge.SO6.quadratic]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [backgroundF,rootF,staticInverse,Matrix.diagonal_apply,mode_smul,mode_neg,actual_root_kinetic,Z]
  field_simp [lp.ne',up.ne',fp.ne']
  ring

/-- Original equal three geometric Cartan gauge potentials are φ/√3;
the gauge coupling is L⁻¹ and the previously independently matched
boundary unit source is A_R=φ/L. -/
def equalPotential(L H a u:ℝ):ℝ:=phi H a u/Real.sqrt 3
theorem actual_vector_R_charge {L H a u:ℝ}(lp:0<L):
    2*(1/L)*equalPotential L H a u=diagonalCharge*Aphys L H a u:=by
  unfold equalPotential diagonalCharge Aphys
  ring

def radialVector(L H a u s t sd td:ℝ):ℝ:=
  u/L*(exteriorF L H a u*(sd^2+td^2)-
    diagonalCharge^2*(Aphys L H a u)^2/exteriorF L H a u*(s^2+t^2))
theorem true_RN_vector_density {L H a u:ℝ}(lp:0<L)(hp:0<H)(h:H<u)
    (ext:a^2*L^2=6*H^6)(bd s t sd td:ℝ):
    rawStatic L u (exteriorF L H a u) (1/L) (equalPotential L H a u) bd s t sd td=
      radialVector L H a u s t sd td:=by
  rw [original_transverse_radial lp (hp.trans h) (exterior_positive lp hp h ext),
    actual_vector_R_charge lp]
  unfold radialVector
  ring

def radialThroat(L H a u s t sd td:ℝ):ℝ:=
  u/L*((u-H)^2*throatB L H u*(sd^2+td^2)-
    diagonalCharge^2*(throatC L H a u)^2/throatB L H u*(s^2+t^2))
theorem actual_vector_throat {L H a u:ℝ}(lp:0<L)(hp:0<H)(h:H<u)
    (ext:a^2*L^2=6*H^6)(s t sd td:ℝ):
    radialVector L H a u s t sd td=radialThroat L H a u s t sd td:=by
  unfold radialVector radialThroat
  rw [true_factor_F lp hp (hp.trans h) ext,true_factor_A lp hp (hp.trans h)]
  field_simp [(sub_pos.mpr h).ne',(B_positive lp hp (hp.trans h)).ne'] <;>ring

/-- The BF coefficient belongs to the original transverse vector
functional, now independently derived. Different radial factor u/L
instead of u³/L³; both are finite positive at the extremal horizon. -/
def vectorBeta(L H a:ℝ):ℝ:=
  1/4-diagonalCharge^2*(throatC L H a H/throatB L H H)^2
theorem actual_vector_BF {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6):
    vectorBeta L H a=1/36:=by
  have E:vectorBeta L H a=betaIR L H a diagonalCharge 0:=by
    unfold vectorBeta betaIR reducedPotential
    ring
  rw [E,physical_BF_factor lp hp ext,diagonal_charge_sq]
  norm_num

theorem actual_vector_above_BF {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6):
    0<vectorBeta L H a:=by rw [actual_vector_BF lp hp ext];norm_num
#print axioms original_transverse_radial
#print axioms true_RN_vector_density
#print axioms actual_vector_throat
#print axioms actual_vector_BF
end AdS5CFT4.Gauge.RNOffCartan
