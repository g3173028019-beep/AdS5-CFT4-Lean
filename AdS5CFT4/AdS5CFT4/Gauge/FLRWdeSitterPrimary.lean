import AdS5CFT4.Gauge.FLRWdeSitterKMS
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Absolute rescaling of the unit hyperbolic-time analytic response
to the actual dS chord. The positive factor 2/H² has its real log;
branch bookkeeping is not left to a complex power multiplicativity
assumption. This selected Weyl-transformed conformal-vacuum primary
obeys the lower-strip analytic KMS interchange. Coincidence
distributions and interacting-state reconstruction remain distinct. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real Complex
open AdS5CFT4.Gauge.Rindler (primary chord chord_slit)

def complexDSChord (H:ℝ)(z:ℂ):ℂ:=((2/H^2:ℝ):ℂ)*chord 1 ((H:ℂ)*z)

theorem actual_positive_chord_branch {H:ℝ}(hp:0<H)(Δ C:ℝ){z:ℂ}(hz:z∈dSstrip H):
    dSanalytic H Δ C z=(C:ℂ)*Complex.exp (-(Δ:ℂ)*Complex.log (complexDSChord H z)):=by
  have H2:0<H^2/2:=by positivity
  have p:0<2/H^2:=by positivity
  have nz:=Complex.slitPlane_ne_zero (chord_slit (h:=1) le_rfl (scaled_dS_strip hp hz))
  unfold dSanalytic primary complexDSChord
  rw [Complex.log_ofReal_mul p nz,mul_add,Complex.exp_add,Complex.ofReal_mul]
  have L:Real.log (2/H^2)= -Real.log (H^2/2):=by
    rw [show 2/H^2=(H^2/2)⁻¹ by field_simp [hp.ne'],Real.log_inv]
  have E:Complex.exp (-(Δ:ℂ)*(Real.log (2/H^2):ℂ))=(((H^2/2)^Δ:ℝ):ℂ):=by
    rw [L,Real.rpow_def_of_pos H2,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [E]
  ring

theorem actual_real_chord_analytic_continuation {H:ℝ}(hn:H≠0)(t s:ℝ):
    ((deSitterChord H t s:ℝ):ℂ)=complexDSChord H (t-s:ℝ):=by
  rw [actual_deSitter_chord hn t s]
  unfold complexDSChord chord
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_cosh] <;>ring

#print axioms actual_positive_chord_branch
#print axioms actual_real_chord_analytic_continuation
end AdS5CFT4.Gauge.FLRW
