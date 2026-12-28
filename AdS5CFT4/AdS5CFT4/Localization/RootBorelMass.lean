import AdS5CFT4.Localization.RootBorelReadout
import AdS5CFT4.Localization.GapBorelReciprocalExact
/-! The ordinary and reciprocal moments of the genuine finite-polynomial
rational transform. Reciprocal mass is one quarter of the original
Gaussian polynomial mass; unweighted mass is one half the genuine
inverse-square moment whenever collision removes the constant term.
They are separate measured identities, not an asserted inversion. -/
noncomputable section
open Real Finset Polynomial MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace AdS5CFT4.Localization.RootBorel
open GapBorel

lemma B_L1(P:ℝ[X]):IntegrableOn (B P) (Ioi 0):=
  (integrable_finsetSum _ (fun h _↦(D_t_int h).const_mul (coeff P h))).const_mul (3/2)
lemma recip_eq(P:ℝ[X]):(fun t:ℝ↦B P t/t)=(fun t↦3/2*∑h∈ix P,coeff P h*(D h t/t)):=by
  funext t
  unfold B
  simp only [div_eq_mul_inv,mul_assoc,sum_mul,mul_sum]
lemma B_recip_L1(P:ℝ[X]):IntegrableOn (fun t:ℝ↦B P t/t) (Ioi 0):=by
  rw [recip_eq]
  exact (integrable_finsetSum _ (fun h _↦(D_recip_int h).const_mul _)).const_mul _
theorem reciprocal(P:ℝ[X])(E:∀x:ℝ,P.eval (-x)=P.eval x):
    (∫t in Ioi (0:ℝ),B P t/t)=1/4*(∫z:ℝ,P.eval z ∂gaussianReal 0 2):=by
  rw [recip_eq,integral_const_mul,integral_finsetSum _ (fun h _↦(D_recip_int h).const_mul _)]
  simp_rw [integral_const_mul,D_recip_mass]
  have L:(∑h∈ix P,coeff P h*(plusMass h/6))=(∑h∈ix P,coeff P h*plusMass h)/6:=by
    rw [Finset.sum_div];apply sum_congr rfl;intro h _;ring
  have M:(∑h∈ix P,coeff P h*plusMass h)=∫z:ℝ,P.eval z ∂gaussianReal 0 2:=by
    unfold coeff
    simp_rw [mul_assoc,plusMass_gaussian,G,←integral_const_mul]
    rw [←integral_finsetSum _ (fun h _↦(DGWThreeGap.power_integrable 2 (2*h)).const_mul _)]
    simp_rw [←actual_even P E]
  rw [L,M]
  ring

def divided(P:ℝ[X])(z:ℝ):ℝ:=∑h∈ix P,P.coeff (2*h)*z^(2*h-2)
lemma divided_exact(P:ℝ[X])(E:∀x:ℝ,P.eval (-x)=P.eval x)(Z:P.eval 0=0){x:ℝ}(X0:x≠0):
    divided P x=x⁻¹^2*P.eval x:=by
  unfold divided
  rw [actual_even P E x,mul_sum]
  apply sum_congr rfl;intro h _
  by_cases H:h=0
  · subst h;simp [Polynomial.coeff_zero_eq_eval_zero,Z]
  · have V:2*h=2*h-2+2:=by omega
    conv_rhs=>rw [V,pow_add]
    field_simp [X0]
    rw [←V]
lemma mass_term(P:ℝ[X])(Z:P.eval 0=0)(h:ℕ):
    -(1:ℝ)/4*(coeff P h*aMass h)=1/2*(P.coeff (2*h)*(∫z:ℝ,z^(2*h-2) ∂gaussianReal 0 2)):=by
  by_cases H:h=0
  · subst h;simp [coeff,Polynomial.coeff_zero_eq_eval_zero,Z]
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero H
    have E:2*(k+1)-2=2*k:=by omega
    rw [E,←show G k=(∫z:ℝ,z^(2*k) ∂gaussianReal 0 2) by rfl]
    unfold coeff
    rw [show (4:ℝ)^k.succ=(4:ℝ)^k*4 from pow_succ 4 k]
    have L:=aMass_gaussian k
    rw [pow_succ] at L
    linear_combination (P.coeff (2*(k+1))/4)*L

theorem ordinary(P:ℝ[X])(E:∀x:ℝ,P.eval (-x)=P.eval x)(Z:P.eval 0=0):
    (∫t in Ioi (0:ℝ),B P t)=1/2*(∫x:ℝ,x⁻¹^2*P.eval x ∂gaussianReal 0 2):=by
  unfold B
  rw [integral_const_mul,integral_finsetSum _ (fun h _↦(D_t_int h).const_mul _)]
  simp_rw [integral_const_mul,D_t_mass]
  have L:(∑h∈ix P,coeff P h*(aMass h*(-(1:ℝ)/6)))=(∑h∈ix P,coeff P h*aMass h)*(-(1:ℝ)/6):=by
    rw [sum_mul];apply sum_congr rfl;intro h _;ring
  rw [L,show (3/2)*((∑h∈ix P,coeff P h*aMass h)*(-(1:ℝ)/6))= -(1:ℝ)/4*(∑h∈ix P,coeff P h*aMass h) by ring,mul_sum]
  simp_rw [mass_term P Z]
  rw [←mul_sum]
  have M:(∑h∈ix P,P.coeff (2*h)*(∫x:ℝ,x^(2*h-2) ∂gaussianReal 0 2))=∫x:ℝ,divided P x ∂gaussianReal 0 2:=by
    unfold divided
    rw [integral_finsetSum _ (fun h _↦(DGWThreeGap.power_integrable 2 (2*h-2)).const_mul _)]
    simp_rw [integral_const_mul]
  rw [M]
  congr 1
  apply integral_congr_ae
  exact (InverseGap.gaussian_nonzero).mono (fun x H↦divided_exact P E Z H)
#print axioms reciprocal
#print axioms ordinary
end AdS5CFT4.Localization.RootBorel
