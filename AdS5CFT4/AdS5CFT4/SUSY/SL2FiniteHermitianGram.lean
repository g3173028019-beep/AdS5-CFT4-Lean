import AdS5CFT4.SUSY.SL2FiniteHermitianColor
import AdS5CFT4.Perturbative.BargmannTransport
/-! Actual Gaussian/Bargmann adjoint, inherited from independent
complex color coordinates, not Euclidean pairing of trace
labels. These lemmas also account for the complex-conjugate
left scalar in every original normal-ordered matrix element. -/
noncomputable section
open MvPolynomial BigOperators MeasureTheory
namespace AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.Gaussian (inner)
open AdS5CFT4.Perturbative.BargmannTransport
lemma bra_smul{α:Type*}[Fintype α](c:ℂ)(P Q:MvPolynomial α ℂ):
 inner (c • P) Q=(starRingEnd ℂ c)*inner P Q:=by
 unfold AdS5CFT4.Protected.Gaussian.inner
 simp only [MvPolynomial.smul_eval,map_mul]
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with z
 ring
lemma ket_smul{α:Type*}[Fintype α](c:ℂ)(P Q:MvPolynomial α ℂ):
 inner P (c • Q)=c*inner P Q:=by
 unfold AdS5CFT4.Protected.Gaussian.inner
 simp only [MvPolynomial.smul_eval]
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with z
 ring
lemma pd_bra{α:Type*}[Fintype α](i:α)(P Q:MvPolynomial α ℂ):
 inner (pderiv i P) Q=inner P (X i*Q):=by
 rw [←inner_conj Q (pderiv i P),←actual_adjoint i Q P,inner_conj]
def mono{α:Type*}(a b c d:α)(P:MvPolynomial α ℂ):MvPolynomial α ℂ:=
 X a*(X b*(pderiv d (pderiv c P)))
theorem mono_adjoint{α:Type*}[Fintype α](a b c d:α)(P Q:MvPolynomial α ℂ):
 inner (mono a b c d P) Q=inner P (mono c d a b Q):=by
 unfold mono
 rw [actual_adjoint,actual_adjoint,pd_bra,pd_bra]
#print axioms bra_smul
#print axioms mono_adjoint
end AdS5CFT4.SUSY.SL2Finite
