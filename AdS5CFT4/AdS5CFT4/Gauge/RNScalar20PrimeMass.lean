import AdS5CFT4.Gauge.RNScalarCharge
import AdS5CFT4.Protected.GaugedMaurerMetric
/-! Use the actual already derived 20′ scalar potential and
Maurer metric coefficients of the five-dimensional SL(6)/SO(6)
truncation (Cvetič–Lü–Pope–Sadrzadeh–Tran, hep-th/0003103,
eqs. 8–9). The selected real plane is canonically normalized
with m²L²=−4 and complex charge two. Gauge kinetic mixing with
the equal diagonal field is absent by the independent exact
matrix identity in RNScalarCharge. The truncation itself is a
specified physical input, not newly proved nonlinear IIB reduction. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open AdS5CFT4.Protected.GaugedScalar Matrix NormedSpace
open scoped Matrix.Norms.Operator
theorem genuine_potential_coefficient (s t:ℂ):
    coef (mode s t) 2= -2*(s^2+t^2):=by
  rw [(potential_jets (mode s t) (mode_trace s t)).2.2.1,mode_square_trace]
  ring
theorem genuine_kinetic_coefficient (A s t ds dt:ℂ):
    mc (mode s t) (covMode A s t ds dt) 0/4=
      ((ds+2*A*t)^2+(dt-2*A*s)^2)/2:=by
  rw [(metric_jets _ _).1,kinetic_trace]
def massSquared (L:ℝ):ℝ:= -4/L^2
theorem canonical_mass (L:ℝ) (s t:ℂ):
    coef (mode s t) 2/(L:ℂ)^2=((massSquared L:ℝ):ℂ)/2*(s^2+t^2):=by
  rw [genuine_potential_coefficient]
  unfold massSquared
  push_cast
  ring
theorem canonical_mass_dimless {L:ℝ} (lp:0<L):massSquared L*L^2= -4:=by
  unfold massSquared
  field_simp [lp.ne']
theorem genuine_20prime_quadratic (L:ℝ) (A s t ds dt:ℂ):
    -mc (mode s t) (covMode A s t ds dt) 0/4-coef (mode s t) 2/(L:ℂ)^2=
      -((ds+2*A*t)^2+(dt-2*A*s)^2)/2-((massSquared L:ℝ):ℂ)/2*(s^2+t^2):=by
  have K:=genuine_kinetic_coefficient A s t ds dt
  have P:=canonical_mass L s t
  linear_combination -K-P
theorem bilinear_trace_sym (U F G:M6):((U*F*U)*G).trace=((U*G*U)*F).trace:=by
  rw [Matrix.mul_assoc (U*F) U G,Matrix.mul_assoc (U*G) U F,Matrix.trace_mul_comm (U*F) (U*G)]
theorem gauge_bilinear_sym (X F G:M6):gaugeBilinear X F G=gaugeBilinear X G F:=
  congrArg (fun z:ℂ => -z) (bilinear_trace_sym (exp (-X)) F G)
theorem complete_background_cross (s t a:ℂ) (G:M6):
    gaugeBilinear (mode s t) (a • J) G+gaugeBilinear (mode s t) G (a • J)=
      -2*(a • J*G).trace:=by
  have A:gaugeBilinear (mode s t) (a • J) G= -(a • J*G).trace:=actual_background_kinetic s t a G
  have B:gaugeBilinear (mode s t) G (a • J)= -(a • J*G).trace:=
    (gauge_bilinear_sym (mode s t) G (a • J)).trans A
  calc _= -(a • J*G).trace+ -(a • J*G).trace:=congrArg₂ (·+·) A B
       _=_:=by ring
#print axioms canonical_mass
#print axioms genuine_20prime_quadratic
#print axioms complete_background_cross
end AdS5CFT4.Gauge.RNScalar

