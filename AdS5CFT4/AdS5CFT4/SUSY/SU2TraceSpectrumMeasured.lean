import AdS5CFT4.SUSY.SU2TraceSpectrumGramProject
import AdS5CFT4.SUSY.SU2TraceSpectrumPhysicalRead

/-! Orthogonality in the TRUE finite-color projected
Gaussian Gram, not the coefficient-space Euclidean metric.
The same actual D₂ source is Hermitian by its F-term
sum of adjoint-pair products, and each nonzero eigenline
has strictly positive measured norm. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.SU2Trace
open AdS5CFT4.Protected.Gaussian
open Finset MvPolynomial
open scoped BigOperators ComplexConjugate

lemma gaussian_scale_right (x y:P2)(z:ℂ):inner x (MvPolynomial.C z*y)=z*inner x y:=by
  rw [inner_coeff,inner_coeff,Finset.mul_sum]
  apply sum_congr rfl
  intro d _
  simp [MvPolynomial.coeff_C_mul]
  ring

lemma gaussian_scale_left (x y:P2)(z:ℂ):inner (MvPolynomial.C z*x) y=conj z*inner x y:=by
  rw [←BargmannTransport.inner_conj y (MvPolynomial.C z*x),gaussian_scale_right,map_mul,BargmannTransport.inner_conj]

lemma measured_tower_eigen(p q r:ℕ)(hr:r≤1)(i:Fin (min p q+1)):
    oneLoop (measuredState (towerFamily p q r i))=
      MvPolynomial.C (levelValue (p+q+r) i)*measuredState (towerFamily p q r i):=by
  have h:i.val≤min p q:=by have E:=i.isLt;omega
  rw [measured_operator_read,towerFamily,towerState_eigen _ _ _ _ hr h]
  unfold measuredState
  rw [map_mul,embedding_coeff,map_mul]
  simp

theorem actual_measured_orthogonal(p q r:ℕ)(hr:r≤1)(i j:Fin (min p q+1))(D:i≠j):
    inner (measuredState (towerFamily p q r i)) (measuredState (towerFamily p q r j))=0:=by
  have H:=HolomorphicFterm.actual_hermitian
    (measuredState (towerFamily p q r i)) (measuredState (towerFamily p q r j))
  rw [actual_bool_H,actual_bool_H,measured_tower_eigen _ _ _ hr i,
    measured_tower_eigen _ _ _ hr j,gaussian_scale_left,gaussian_scale_right,
    energy_re,energy_re,Complex.conj_ofReal] at H
  have E:((strippedEnergy (p+q+r) (i:ℕ)):ℂ)≠((strippedEnergy (p+q+r) (j:ℕ)):ℂ):=by
    rw [←energy_re,←energy_re]
    exact (levelValue_injective p q r).ne D
  have J:=sub_eq_zero.mpr H
  rw [←sub_mul] at J
  exact (mul_eq_zero.mp J).resolve_left (sub_ne_zero.mpr E)

theorem actual_measured_nonzero_norm(p q r:ℕ)(i:Fin (min p q+1)):
    0<(inner (measuredState (towerFamily p q r i)) (measuredState (towerFamily p q r i))).re:=
  self_pos _ (measuredState_nonzero _ (towerState_nonzero _ _ _ _))

#print axioms measured_tower_eigen
#print axioms actual_measured_orthogonal
#print axioms actual_measured_nonzero_norm
end AdS5CFT4.SUSY.SU2TraceSpectrum
