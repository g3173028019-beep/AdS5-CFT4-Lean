import AdS5CFT4.Perturbative.QSCHahnPhysical
import AdS5CFT4.Perturbative.QSCHahnJet
/-! Positive even-spin normalization of the leading QSC μ1-difference
derivative, with its nonzero normalization denominator proved. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset

def normAlpha(M:ℕ):ℂ:=1/(4*I*(harmonic (2*M):ℂ))
def normalizedMu1(M:ℕ)(u:ℂ):ℂ:=normAlpha M*mu1 (2*M) u
theorem normalized_jet(M:ℕ)(H:(harmonic (2*M):ℂ)≠0):
    HasDerivAt (fun u:ℂ=>normalizedMu1 M u-normalizedMu1 M (u+I)) 1 0:=by
  have E:(fun u:ℂ=>normalizedMu1 M u-normalizedMu1 M (u+I))=
      (fun u:ℂ=>normAlpha M*(q (2*M) (u-I/2)-q (2*M) (u+I/2))):=by
    funext u
    unfold normalizedMu1 mu1
    rw [show u+I-I/2=u+I/2 by ring]
    ring
  have C:normAlpha M*(4*I*(harmonic (2*M):ℂ))=1:=by
    unfold normAlpha
    field_simp [H,I_ne_zero]
  rw [E,←C]
  exact (unscaled_norm_jet M).const_mul (normAlpha M)

theorem normalized_positive_spin(M:ℕ)(P:0<M):
    HasDerivAt (fun u:ℂ=>normalizedMu1 M u-normalizedMu1 M (u+I)) 1 0:=by
  apply normalized_jet
  have H:0<TwistTwo.H (2*M):=by
    unfold TwistTwo.H
    exact Finset.sum_pos (fun k _=>one_div_pos.mpr (TwistTwo.pos_pos k)) ⟨0,mem_range.mpr (by omega)⟩
  have J:(harmonic (2*M):ℝ)≠0:=by rw [actual_gauge_harmonic];exact H.ne'
  exact_mod_cast J

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.normalized_positive_spin
