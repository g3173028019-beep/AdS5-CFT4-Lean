import AdS5CFT4.Localization.N1StarFuzzyBasis
import AdS5CFT4.Moduli.CoulombHessian
import AdS4CFT3.AngularCasimir
/-! # Actual gauge-mass quadratic form and ordinary angular operator
A constant classical vacuum A_i=m J_i gives the covariant-scalar
kinetic mass from the actual commutators. For any matrix gauge
polarization B, trace cyclicity and Hermiticity identify its
positive Gram form with the genuine nested-adjoint Laplacian.
The already constructed full finite basis therefore diagonalizes
that operator. The ordinary three-coordinate angular Casimir
uses the dimension-independent *actual differential* theorem
reused from 4/3, without ABJM physical inputs. This is an exact
finite angular cutoff relation for a selected classical mass
deformation, not a derivation of full 6d interacting SYM.
-/
noncomputable section
open Matrix Finset
namespace AdS5CFT4.Localization.N1StarFuzzyMass
open N1StarFuzzyAlgebra N1StarFuzzyBasis RankJumpNahm
theorem Gram{k:ℕ}{T:Mat k}(H:T.IsHermitian)(A:Mat k):
    trace ((ad T A)ᴴ*(ad T A))=trace (Aᴴ*ad T (ad T A)):=by
  change trace ((RankJumpNahm.comm T A)ᴴ*RankJumpNahm.comm T A)=
    trace (Aᴴ*RankJumpNahm.comm T (RankJumpNahm.comm T A))
  unfold RankJumpNahm.comm
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,H.eq]
  have E: (Aᴴ*T-T*Aᴴ)*(T*A-A*T)=Aᴴ*T*T*A-Aᴴ*T*A*T-T*Aᴴ*T*A+T*Aᴴ*A*T:=by noncomm_ring
  have F:Aᴴ*(T*(T*A-A*T)-(T*A-A*T)*T)=Aᴴ*T*T*A-Aᴴ*T*A*T-Aᴴ*T*A*T+Aᴴ*A*T*T:=by noncomm_ring
  rw [E,F]
  simp only [trace_add,trace_sub]
  have J:trace (T*Aᴴ*T*A)=trace (Aᴴ*T*A*T):=by
    calc _=trace (T*(Aᴴ*T*A)):=by congr 1;noncomm_ring
         _=trace ((Aᴴ*T*A)*T):=trace_mul_comm _ _
  have K:trace (T*Aᴴ*A*T)=trace (Aᴴ*A*T*T):=by
    calc _=trace (T*(Aᴴ*A*T)):=by congr 1;noncomm_ring
         _=trace ((Aᴴ*A*T)*T):=trace_mul_comm _ _
  rw [J,K]
def massForm{k:ℕ}(m:ℝ)(A:Mat k):ℝ:=
  Moduli.frobeniusSq (ad ((m:ℂ) • X k) A)+Moduli.frobeniusSq (ad ((m:ℂ) • Y k) A)+
  Moduli.frobeniusSq (ad ((m:ℂ) • Z k) A)
theorem actual_mass_form{k:ℕ}(m:ℝ)(A:Mat k):
    (massForm m A:ℂ)=(m:ℂ)^2*trace (Aᴴ*lap A):=by
  unfold massForm
  push_cast
  simp only [ad_smul,Moduli.frobeniusSq_real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [←Moduli.trace_adjoint_mul_self,←Moduli.trace_adjoint_mul_self,←Moduli.trace_adjoint_mul_self,
    Gram (hermitianX k),Gram (hermitianY k),Gram (hermitianZ k),←mul_add,←mul_add,←trace_add,←trace_add,
    ←Matrix.mul_add,←Matrix.mul_add,←physicalLap,actual_laplacian]
theorem actual_mass_eigen{k:ℕ}(m:ℝ)(i:Index k):
    massForm m (harmonics k i)=m^2*(i.1.val:ℝ)*(i.1.val+1)*Moduli.frobeniusSq (harmonics k i):=by
  apply Complex.ofReal_injective
  rw [actual_mass_form,actual_basis,Matrix.mul_smul,trace_smul,smul_eq_mul,Moduli.trace_adjoint_mul_self]
  push_cast;ring
theorem mass_nonneg{k:ℕ}(m:ℝ)(A:Mat k):0 ≤ massForm m A:=by
  unfold massForm
  positivity [Moduli.frobeniusSq_nonneg (ad ((m:ℂ) • X k) A),
    Moduli.frobeniusSq_nonneg (ad ((m:ℂ) • Y k) A),Moduli.frobeniusSq_nonneg (ad ((m:ℂ) • Z k) A)]
theorem harmonic_mass_ratio{k:ℕ}(m:ℝ)(i:Index k):
    massForm m (harmonics k i)/Moduli.frobeniusSq (harmonics k i)=m^2*(i.1.val:ℝ)*(i.1.val+1):=by
  rw [actual_mass_eigen,mul_div_cancel_right₀]
  intro H
  exact (harmonics k).ne_zero i ((Moduli.frobeniusSq_eq_zero _).mp H)

abbrev P3:=MvPolynomial (Fin 3) ℂ
open AdS4CFT3.AngularCasimir MvPolynomial
theorem ordinary_angular(l:ℕ)(p:P3)(H:flatLaplacian p=0)(D:p.IsHomogeneous l):
    sphereCasimir p=(l:P3)*((l:P3)+1)*p:=by
  rw [sphereCasimir_harmonic_homogeneous l p H D]
  simp only [Fintype.card_fin,Nat.cast_ofNat];ring
/-- The mass scale ties the actual fuzzy matrix basis to the ordinary
angular differential operator at radius |m|⁻¹. Interacting six-dimensional
compactification and the full mass-deformed 4d multiplet are separate. -/
theorem selected_dictionary{k:ℕ}(m:ℝ)(i:Index k)(p:P3)
    (H:flatLaplacian p=0)(D:p.IsHomogeneous i.1.val):
    ((m^2:ℝ):ℂ) • sphereCasimir p=
      ((massForm m (harmonics k i)/Moduli.frobeniusSq (harmonics k i):ℝ):ℂ) • p:=by
  rw [ordinary_angular _ p H D,harmonic_mass_ratio]
  push_cast
  simp [Algebra.smul_def]
  ring
#print axioms Gram
#print axioms actual_mass_form
#print axioms harmonic_mass_ratio
#print axioms selected_dictionary
end AdS5CFT4.Localization.N1StarFuzzyMass
