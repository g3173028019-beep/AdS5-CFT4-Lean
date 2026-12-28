import AdS5CFT4.Gauge.FLRWDiracMode
import AdS5CFT4.Gauge.FLRWConformalSymplectic
/-! Actual positive normal contraction of the Dirac current.
For gamma^0 squared = -1 the conventional adjoint is −ψ†γ^0,
so J^0=ψ†ψ. Its proper-volume density is conserved for the
literal conformal plane modes. No quantum Hilbert space or
observer-independent particle prescription is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW.Dirac
open Matrix Complex
open scoped BigOperators ComplexConjugate
open AdS5CFT4.Gauge.FLRW
open AdS5CFT4.SUSY.SchurKK (Spin Mat)

def spinNorm(s:Spin→ℂ):ℝ:=∑i:Spin,Complex.normSq (s i)
def normalCurrent(s:Spin→ℂ):ℂ:=
  -(∑i:Spin,conj (s i)*((gamma 0*gamma 0)*ᵥs) i)
theorem genuine_normal_current(s:Spin→ℂ):normalCurrent s=(spinNorm s:ℂ):=by
  have G:gamma 0*gamma 0= -(1:Mat):=by rw [gamma_square];norm_num [signature]
  unfold normalCurrent spinNorm
  rw [G,Matrix.neg_mulVec,Matrix.one_mulVec,←Finset.sum_neg_distrib]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re,Complex.mul_im]
  apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;>ring

theorem real_weight_square {a:ℝ}(ap:0<a):a^3*weight a^2=1:=by
  have sn:Real.sqrt a≠0:=(Real.sqrt_pos.mpr ap).ne'
  unfold weight
  field_simp [ap.ne',sn]
  rw [Real.sq_sqrt ap.le]

theorem phase_normSq(ω k y x:ℝ):Complex.normSq (phase ω k y x)=1:=by
  rw [←Complex.sq_norm,phase,Complex.norm_exp]
  simp [Complex.mul_re]

theorem actual_mode_spinNorm {a η:ℝ→ℝ}{x:X4}
    (ap:0<a (x 0))(ω k:ℝ)(s:Spin→ℂ):
    spinNorm (spinField a η ω k s x)=weight (a (x 0))^2*spinNorm s:=by
  unfold spinNorm spinField amplitude
  simp only [Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Complex.normSq_ofReal,phase_normSq,mul_one]
  rw [Finset.mul_sum,pow_two]

theorem actual_slice_current {a η:ℝ→ℝ}{x:X4}
    (ap:0<a (x 0))(ω k:ℝ)(s:Spin→ℂ):
    (actualSliceVolume a x:ℂ)*normalCurrent (spinField a η ω k s x)=(spinNorm s:ℂ):=by
  rw [genuine_slice_volume ap,genuine_normal_current,actual_mode_spinNorm ap]
  rw [←Complex.ofReal_mul,←mul_assoc,real_weight_square ap,one_mul]

theorem actual_massless_polarization {a v η:ℝ→ℝ}{x:X4}
    (ap:0<a (x 0))(da:HasDerivAt a (v (x 0)) (x 0))(dη:HasDerivAt η (1/a (x 0)) (x 0))
    (k:ℝ)(s:Spin→ℂ)(pol:gamma 0*ᵥs=gamma 1*ᵥs):
    originalDirac a v (spinField a η k k s) x=0:=by
  rw [true_conformal_mode ap da dη]
  unfold spinField
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    Matrix.mulVec_smul,Matrix.mulVec_smul,pol]
  module

#print axioms genuine_normal_current
#print axioms actual_slice_current
#print axioms actual_massless_polarization
end AdS5CFT4.Gauge.FLRW.Dirac
