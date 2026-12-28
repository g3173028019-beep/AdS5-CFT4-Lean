import AdS5CFT4.SUSY.PWMMAction
import AdS5CFT4.Localization.N1StarFuzzyMass
/-! Actual zero-magnetic-field vacuum and the genuine six transverse
scalar masses of the plane-wave reduction.  The SU(2) matrices and
complete finite-colour harmonic basis are reused, not the N=1* mass
law. Here a right-frame flat connection has X_i=−(2/R)J_i.
Its reduced model label does not by itself distinguish original 4d
large-gauge equivalence classes. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PWMM
open AdS4CFT3.OneLoop.Frame AdS5CFT4.Gauge
open Localization.RankJumpNahm (X Y Z XY YZ ZX hermitianX hermitianY hermitianZ)
open Localization.N1StarFuzzyAlgebra Localization.N1StarFuzzyBasis
variable {k:ℕ}
def J(k:ℕ)(i:Fin 3):CMat k:=if i=0 then X k else if i=1 then Y k else Z k
def vacuum(R:ℝ)(k:ℕ):XYZ k:=fun i=> (-α R) • J k i
lemma true_J_comm(k:ℕ)(i:Fin 3):
 bracket (J k (cyc₁ i)) (J k (cyc₂ i))=Complex.I • J k i:=by
 fin_cases i
 · exact YZ
 · exact ZX
 · exact XY
lemma br_smul(c d:ℂ)(A B:CMat k):bracket (c • A) (d • B)=(c*d) • bracket A B:=by
 simp [bracket,smul_mul_smul,mul_comm c d,smul_sub] <;>module
theorem actual_flat_vacuum(R:ℝ)(k:ℕ)(i:Fin 3):magnetic R (vacuum R k) i=0:=by
 rw [magnetic_read]
 simp only [vacuum,br_smul,true_J_comm,smul_smul]
 rw [show -Complex.I*(-α R * -α R*Complex.I)= (α R)^2 by
   calc _ = -(Complex.I*Complex.I)*(α R)^2:=by ring
        _ = (α R)^2:=by rw [Complex.I_mul_I,neg_neg,one_mul]]
 module
theorem actual_vacuum_hermitian(R:ℝ)(k:ℕ)(i:Fin 3):(vacuum R k i).IsHermitian:=by
 have H:(J k i).IsHermitian:=by
  fin_cases i
  · exact hermitianX k
  · exact hermitianY k
  · exact hermitianZ k
 exact H.smul (by simp [α,IsSelfAdjoint])
def scalarMass(R:ℝ)(k:ℕ)(u:CMat k):CMat k:=
 -(∑i:Fin 3,gradΦ (vacuum R k i) (gradΦ (vacuum R k i) u))+
 (((1/R^2:ℝ):ℂ) • u)
lemma grad_vacuum(R:ℝ)(k:ℕ)(i:Fin 3)(u:CMat k):
 gradΦ (vacuum R k i) u=(Complex.I*α R) • ad (J k i) u:=by
 unfold gradΦ vacuum
 change (-Complex.I) • ad ((-α R) • J k i) u=_
 rw [ad_smul,smul_smul];simp
lemma actual_ad_sum(R:ℝ)(k:ℕ)(u:CMat k):
 (∑i:Fin 3,gradΦ (vacuum R k i) (gradΦ (vacuum R k i) u))=
 (-(α R)^2) • physicalLap u:=by
 simp_rw [grad_vacuum,map_smul,smul_smul]
 rw [show Complex.I*α R*(Complex.I*α R)= -(α R)^2 by
   calc _ = Complex.I*Complex.I*(α R)^2:=by ring
        _ = _:=by rw [Complex.I_mul_I,neg_one_mul]]
 rw [←Finset.smul_sum]
 congr 1
 simp [Fin.sum_univ_three,J,physicalLap]
theorem actual_scalar_mass(R:ℝ)(k:ℕ)(u:CMat k):
 scalarMass R k u=(α R)^2 • physicalLap u+(((1/R^2:ℝ):ℂ) • u):=by
 rw [scalarMass,actual_ad_sum,neg_smul,neg_neg]
theorem actual_scalar_spectrum(R:ℝ)(hr:R≠0)(k:ℕ)(i:Index k):
 scalarMass R k (vector i)=(((2*(i.1.val:ℂ)+1)/(R:ℂ))^2) • vector i:=by
 rw [actual_scalar_mass,actual_laplacian]
 have L:lap (vector i)=((i.1.val:ℂ)*(i.1.val+1)) • vector i:=ladder_lap _ _
 rw [L,smul_smul,←add_smul]
 congr 1
 simp only [α,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]
 have hR:(R:ℂ)≠0:=by exact_mod_cast hr
 field_simp [hR] <;>ring
theorem actual_complete_scalar_basis(R:ℝ)(hr:R≠0)(k:ℕ)(i:Index k):
 scalarMass R k (harmonics k i)=(((2*(i.1.val:ℂ)+1)/(R:ℂ))^2) • harmonics k i:=by
 rw [actual_scalar_mass,actual_laplacian,actual_basis,smul_smul,←add_smul]
 congr 1
 simp only [α,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]
 have hR:(R:ℂ)≠0:=by exact_mod_cast hr
 field_simp [hR] <;>ring
#print axioms actual_flat_vacuum
#print axioms actual_vacuum_hermitian
#print axioms actual_scalar_mass
#print axioms actual_complete_scalar_basis
end AdS5CFT4.SUSY.PWMM
