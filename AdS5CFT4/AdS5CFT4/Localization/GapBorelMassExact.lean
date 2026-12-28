import AdS5CFT4.Localization.GapBorelMassIteration
import AdS5CFT4.Localization.InverseGapMarginal
/-! # Exact all-rank unweighted zero-vector Borel moment
The universal rational integration-by-parts factor is precisely
minus the genuine variance-two Gaussian inverse-gap polynomial
moment. The independently proved finite-rank Vandermonde–Stein
inverse-square expectation determines the exact mass for all N,
without requiring the conjectural arbitrary-rank Jacobi equality.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal
namespace AdS5CFT4.Localization.GapBorel
open InverseGap JointHermite

def G(h:ℕ):ℝ:=∫z:ℝ,z^(2*h) ∂gaussianReal 0 2

theorem G_formula(h:ℕ):G h=2^h*tiltedMoment (2*h) 0:=by
  have S:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
  have M:stdGaussian.map (fun x:ℝ↦sqrt 2*x)=gaussianReal 0 2:=by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero,mul_one]
    congr 1
    apply NNReal.eq
    exact S
  unfold G
  rw [←M,integral_map (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul,pow_mul (sqrt (2:ℝ)),S]
  congr 1
  simp [tiltedMoment]
  fun_prop

theorem G_recur(h:ℕ):G (h+1)=(4*(h:ℝ)+2)*G h:=by
  rw [G_formula,G_formula,show 2*(h+1)=2*h+2 by omega,tiltedMoment_recurrence]
  simp only [zero_mul,zero_add,add_zero,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  push_cast
  ring

theorem aMass_gaussian(h:ℕ):-(4:ℝ)^(h+1)*aMass (h+1)=2*G h:=by
  induction h with
  | zero=>norm_num [aMass,G]
  | succ h ih=>
    rw [aMass,G_recur,pow_succ]
    push_cast
    linear_combination (4*(h:ℝ)+2)*ih

theorem term_mass(n h:ℕ):
    -(1:ℝ)/4*(c n h*aMass h)=
      (1/2)*((gapPolynomial (n+2)).coeff (2*h)*(∫z:ℝ,z^(2*h-2) ∂gaussianReal 0 2)):=by
  by_cases H:h=0
  · subst h
    simp [c,coeff0]
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero H
    have E:2*(k+1)-2=2*k:=by omega
    rw [E,←show G k=(∫z:ℝ,z^(2*k) ∂gaussianReal 0 2) by rfl]
    unfold c
    rw [show (4:ℝ)^k.succ=(4:ℝ)^k*4 from pow_succ 4 k]
    have L:=aMass_gaussian k
    rw [pow_succ] at L
    linear_combination ((gapPolynomial (n+2)).coeff (2*(k+1))/4)*L

theorem generated_mass_exact(n:ℕ):
    (∫t in Ioi (0:ℝ),generatedB n t)=(n+2:ℝ)*(n+1)/4:=by
  rw [generated_mass_iterate,mul_sum]
  simp_rw [term_mass]
  rw [←mul_sum]
  have E:(∑h∈indices n,(gapPolynomial (n+2)).coeff (2*h)*(∫z:ℝ,z^(2*h-2) ∂gaussianReal 0 2))=
      ∫z:ℝ,dividedGap n z ∂gaussianReal 0 2:=by
    unfold dividedGap indices
    rw [integral_finsetSum _ (fun h _↦(DGWThreeGap.power_integrable 2 (2*h-2)).const_mul _)]
    simp_rw [integral_const_mul]
  rw [E]
  have L:(∫z:ℝ,dividedGap n z ∂gaussianReal 0 2)=∫z:ℝ,invSq z*gapWeight n z ∂gaussianReal 0 2:=
    integral_congr_ae (gaussian_nonzero.mono (fun z H↦(divided_exact n H).symm))
  rw [L,true_gap_inverse]
  ring
#print axioms generated_mass_exact
end AdS5CFT4.Localization.GapBorel
