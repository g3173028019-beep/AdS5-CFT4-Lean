import AdS5CFT4.Perturbative.QSCHahnReadout
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! The physical normalization of the leading μ1 shift is an actual
derivative of the already established QSC spectral polynomial. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex

theorem unscaled_norm_jet(M:ℕ):
    HasDerivAt (fun u:ℂ=>q (2*M) (u-I/2)-q (2*M) (u+I/2))
      (4*I*(harmonic (2*M):ℂ)) 0:=by
  have A:=HasDerivAt.comp_sub_const (0:ℂ) (I/2) (q_hasDerivAt (2*M) ((0:ℂ)-I/2))
  have B:=HasDerivAt.comp_add_const (0:ℂ) (I/2) (q_hasDerivAt (2*M) ((0:ℂ)+I/2))
  rw [zero_sub,←neg_div,derivative_minus] at A
  rw [zero_add,derivative_plus] at B
  have J:=A.sub B
  have E:2*I*(harmonic (2*M):ℂ)-(-2*I*(harmonic (2*M):ℂ))=4*I*(harmonic (2*M):ℂ):=by ring
  rw [E] at J
  exact J

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.unscaled_norm_jet
