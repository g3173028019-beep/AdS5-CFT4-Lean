import AdS5CFT4.Gauge.NullAxionKKMetric
import AdS5CFT4.Gauge.NullAxionEinstein
/-! Genuine Scherk–Schwarz scalar reduction and the selected
four-dimensional Einstein-frame massive vector normalization.
Original EH KK curvature term is standard Eq.(30) input of
1105.0612; the axion norm, gauging and radius potential are
independently read from the actual inverse metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullAxion
open Real Matrix
def horizScalar(L S z k:ℝ)(p:J→ℝ)(i:J):ℝ:=p i-(if i=1 then k*pot L S z else 0)
def scalarCovector(k:ℝ)(p:J→ℝ)(i:I):ℝ:=
    if i=0 then p 0 else if i=1 then k else if i=2 then p 1 else if i=3 then p 2 else p 3
theorem actual_Dchi {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(k:ℝ)(p:J→ℝ):
    (∑i:I,∑j:I,scalarCovector k p i*inverse L (S^2) z i j*scalarCovector k p j)=
      S*covSquare4 L S z (horizScalar L S z k p)+k^2/S^2:=by
  rw [actual_Einstein_frame_covector hl hs hz]
  have E:horiz L S z (scalarCovector k p)=horizScalar L S z k p:=by
    ext i;fin_cases i <;>norm_num [horiz,horizScalar,scalarCovector,physicalIndex] <;>ring
  rw [E];rfl
def scalarShift(k shift χ:ℝ):ℝ:=χ+k*shift
theorem true_gauge_horizontal(p d a k:ℝ):p+k*d-k*(a+d)=p-k*a:=by ring
def W(k φ:ℝ):ℝ:=k^2*exp (2*φ)
def V(L S k φ:ℝ):ℝ:=W k φ/(2*S^3)-12/(S*L^2)
def mSq(S k φ:ℝ):ℝ:=W k φ/S^3
def ellSq(L S:ℝ):ℝ:=S*L^2
theorem actual_radius_equation {L S k φ:ℝ}(hl:0<L)(hs:0<S)(hS:S^2=sourceQ L k φ):
    W k φ*L^2=4*S^2:=by
  rw [hS]
  unfold W sourceQ
  ring
theorem physical_mass_and_potential {L S k φ:ℝ}(hl:0<L)(hs:0<S)(hS:S^2=sourceQ L k φ):
    mSq S k φ*ellSq L S=4 ∧ V L S k φ= -10/ellSq L S:=by
  have E:W k φ=4*S^2/L^2:=(eq_div_iff (pow_ne_zero _ hl.ne')).mpr (actual_radius_equation hl hs hS)
  unfold mSq ellSq V
  rw [E]
  constructor <;>field_simp [hl.ne',hs.ne'] <;>ring

/-- For circle period 2πR and IIB axion identified modulo one,
single-valuedness of the genuine axion phase is equivalent to
the integer winding. No assertion about a continuum global
dilaton-shift symmetry at the quantum level. -/
def axPhase(k u:ℝ):ℂ:=Complex.exp (2*(Real.pi:ℂ)*Complex.I*((k*u:ℝ):ℂ))
theorem integer_winding (R k:ℝ)(n:ℤ)(w:2*π*R*k=(n:ℝ))(u:ℝ):
    axPhase k (u+2*π*R)=axPhase k u:=by
  have E:(k*(2*π*R):ℝ)=(n:ℝ):=by linarith only [show k*(2*π*R)=2*π*R*k by ring,w]
  unfold axPhase
  have A:2*(π:ℂ)*Complex.I*((k*(u+2*π*R):ℝ):ℂ)=
      2*(π:ℂ)*Complex.I*((k*u:ℝ):ℂ)+(n:ℂ)*(2*(π:ℂ)*Complex.I):=by
    rw [show (k*(u+2*π*R):ℝ)=k*u+n by rw [mul_add,E]]
    push_cast
    ring
  rw [A,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
theorem winding_iff(R k:ℝ):
    (∀u:ℝ,axPhase k (u+2*π*R)=axPhase k u) ↔ ∃n:ℤ,2*π*R*k=(n:ℝ):=by
  constructor
  · intro H
    have E:=H 0
    simp [axPhase] at E
    obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp E
    have A:=congrArg Complex.im hn
    have B:(2*π)*(k*(2*π*R))=(2*π)*(n:ℝ):=by
      simp [Complex.mul_im,Complex.mul_re,mul_assoc] at A
      linear_combination A
    have C:=mul_left_cancel₀ (by positivity : 2*π≠0) B
    exact ⟨n,by linarith only [C,show 2*π*R*k=k*(2*π*R) by ring]⟩
  · rintro ⟨n,h⟩ u
    exact integer_winding R k n h u
#print axioms actual_Dchi
#print axioms true_gauge_horizontal
#print axioms physical_mass_and_potential
#print axioms integer_winding
#print axioms winding_iff
end AdS5CFT4.Gauge.NullAxion
