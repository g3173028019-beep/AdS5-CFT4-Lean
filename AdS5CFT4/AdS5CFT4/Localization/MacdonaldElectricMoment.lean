import AdS5CFT4.Localization.MacdonaldLaurentScale
/-! # Rank-two exact electric half-index moments on the finite-product locus
t=q^(m+1), 0<q<1. The compact Macdonald weight is the actual finite
Pochhammer product, with the tail cancellation made explicit.
The weighted shift identities give true constant-term recurrences
for the fundamental and symmetric second Wilson norms. -/
open LaurentPolynomial Finset
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
def fMode(d:ℤ):LP:=T d+T (-d)
def scaledMode(q:ℝ)(d:ℤ):LP:=C (q^d)*T d+C (q^(-d))*T (-d)
theorem scale_mode(q:ℝ)(hq:q≠0)(d:ℤ):
    scaleLaurent q hq (fMode d)=scaledMode q d:=by
  unfold fMode scaledMode
  rw [map_add]
  have H(k:ℤ):scaleLaurent q hq (T k)=C (q^k)*T k:=by
    simpa only [map_one,one_mul] using scale_monomial q hq k 1
  rw [H,H]
theorem scale_reverse_mode(q:ℝ)(hq:q≠0)(d:ℤ):
    scaleLaurent q hq (scaledMode q⁻¹ d)=fMode d:=by
  unfold scaledMode fMode
  rw [map_add,scale_monomial,scale_monomial]
  have H(k:ℤ):(q⁻¹)^k*q^k=1:=by
    rw [inv_zpow,inv_mul_cancel₀ (zpow_ne_zero _ hq)]
  rw [H,H,map_one,one_mul,one_mul]
theorem weighted_mode_ct(q:ℝ)(hq:q≠0)(m:ℕ)(d:ℤ):
    (plusWeight q m*scaledMode q d+minusWeight q m*scaledMode q⁻¹ d).coeff 0=
      ((plusWeight q m+minusWeight q m)*fMode d).coeff 0:=by
  have A:plusWeight q m*scaledMode q d=scaleLaurent q hq (minusWeight q m*fMode d):=by
    rw [map_mul,shifted_weight,scale_mode]
  have B:scaleLaurent q hq (minusWeight q m*scaledMode q⁻¹ d)=plusWeight q m*fMode d:=by
    rw [map_mul,shifted_weight,scale_reverse_mode]
  rw [A,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scale_const,add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,←B,scale_const,add_comm]
theorem constant_mul_coeff(a:ℝ)(P:LP)(d:ℤ):(C a*P).coeff d=a*P.coeff d:=by
  have E:((AddMonoidAlgebra.single (0:ℤ) a:LP)*P).coeff (0+d)=a*P.coeff d:=
    AddMonoidAlgebra.coeff_single_mul_add _ _ _ _
  rw [zero_add] at E
  rw [←single_eq_C]
  exact E
private theorem modes_one(q:ℝ)(hq:q≠0):
    scaledMode q 1=C q*T 1+C q⁻¹*T (-1) ∧
    scaledMode q⁻¹ 1=C q⁻¹*T 1+C q*T (-1):=by
  simp [scaledMode]
private theorem modes_two(q:ℝ)(hq:q≠0):
    scaledMode q 2=C (q^2)*(T 1)^2+C ((q⁻¹)^2)*(T (-1))^2 ∧
    scaledMode q⁻¹ 2=C ((q⁻¹)^2)*(T 1)^2+C (q^2)*(T (-1))^2:=by
  simp only [scaledMode,zpow_ofNat,show (-2:ℤ)= -(2:ℤ) by rfl,zpow_neg,
    inv_pow,inv_inv,←LaurentPolynomial.T_pow]
  norm_num
theorem weighted_first(q:ℝ)(hq:q≠0)(m:ℕ):
    plusWeight q (m+1)*scaledMode q 1+minusWeight q (m+1)*scaledMode q⁻¹ 1=
      compactWeight q (m+1)*
      (C (q^(m+1)*q+q⁻¹)*fMode 1+C ((q^(m+1)-1)*(q-q⁻¹))):=by
  obtain ⟨H,J⟩:=modes_one q hq
  rw [H,J,root_plus_pair,root_minus_pair,root_pair]
  simp only [fMode,map_add,map_sub,map_mul,map_one]
  linear_combination (C (q^(m+1))-1)*(posProd q m 1*negProd q m 1)*
      (C q+C q⁻¹*T (-1)+C q⁻¹*T 1-C q⁻¹)*root_unit
theorem weighted_second(q:ℝ)(hq:q≠0)(m:ℕ):
    plusWeight q (m+1)*scaledMode q 2+minusWeight q (m+1)*scaledMode q⁻¹ 2=
      compactWeight q (m+1)*
      (C (q^(m+1)*q^2+(q⁻¹)^2)*fMode 2+
        C ((q^(m+1)-1)*(q^2-(q⁻¹)^2))*(fMode 1+1)):=by
  obtain ⟨H,J⟩:=modes_two q hq
  rw [H,J,root_plus_pair,root_minus_pair,root_pair]
  simp only [fMode,map_add,map_sub,map_mul,map_one]
  rw [←show (T (1:ℤ):LP)^2=T 2 by rw [LaurentPolynomial.T_pow];norm_num,
    ←show (T (-1:ℤ):LP)^2=T (-2) by rw [LaurentPolynomial.T_pow];norm_num]
  linear_combination (C (q^(m+1))-1)*(posProd q m 1*negProd q m 1)*
      (C (q^2)+C ((q⁻¹)^2)*T (-1)^2+C ((q⁻¹)^2)*T 1^2-C ((q⁻¹)^2))*root_unit
def momentCT(q:ℝ)(m:ℕ)(d:ℤ):ℝ:=(compactWeight q (m+1)*fMode d).coeff 0
def vacuumCT(q:ℝ)(m:ℕ):ℝ:=(compactWeight q (m+1)).coeff 0
theorem momentCT_eq(q:ℝ)(m:ℕ)(d:ℤ):momentCT q m d=(compactWeight q (m+1)*fMode d).coeff 0:=rfl
theorem vacuumCT_eq(q:ℝ)(m:ℕ):vacuumCT q m=(compactWeight q (m+1)).coeff 0:=rfl
theorem first_recurrence(q:ℝ)(hq:q≠0)(m:ℕ):
    ((1+q^(m+1))-(q^(m+1)*q+q⁻¹))*momentCT q m 1=
      (q^(m+1)-1)*(q-q⁻¹)*vacuumCT q m:=by
  have H:=weighted_mode_ct q hq (m+1) 1
  rw [weighted_first q hq,weights_sum] at H
  have E:compactWeight q (m+1)*(C (q^(m+1)*q+q⁻¹)*fMode 1+C ((q^(m+1)-1)*(q-q⁻¹)))=
      C (q^(m+1)*q+q⁻¹)*(compactWeight q (m+1)*fMode 1)+C ((q^(m+1)-1)*(q-q⁻¹))*compactWeight q (m+1):=by ring
  rw [E,show C (1+q^(m+1))*compactWeight q (m+1)*fMode 1=
      C (1+q^(m+1))*(compactWeight q (m+1)*fMode 1) by ring] at H
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,constant_mul_coeff,←momentCT_eq,←vacuumCT_eq] at H
  linarith
theorem second_recurrence(q:ℝ)(hq:q≠0)(m:ℕ):
    ((1+q^(m+1))-(q^(m+1)*q^2+(q⁻¹)^2))*momentCT q m 2=
      (q^(m+1)-1)*(q^2-(q⁻¹)^2)*(momentCT q m 1+vacuumCT q m):=by
  have H:=weighted_mode_ct q hq (m+1) 2
  rw [weighted_second q hq,weights_sum] at H
  have E:compactWeight q (m+1)*
      (C (q^(m+1)*q^2+(q⁻¹)^2)*fMode 2+
        C ((q^(m+1)-1)*(q^2-(q⁻¹)^2))*(fMode 1+1))=
      C (q^(m+1)*q^2+(q⁻¹)^2)*(compactWeight q (m+1)*fMode 2)+
      C ((q^(m+1)-1)*(q^2-(q⁻¹)^2))*(compactWeight q (m+1)*fMode 1+compactWeight q (m+1)):=by ring
  rw [E,show C (1+q^(m+1))*compactWeight q (m+1)*fMode 2=
      C (1+q^(m+1))*(compactWeight q (m+1)*fMode 2) by ring] at H
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,constant_mul_coeff,←momentCT_eq,←vacuumCT_eq] at H
  linarith
#print axioms weighted_first
#print axioms weighted_second
#print axioms first_recurrence
#print axioms second_recurrence
end AdS5CFT4.Localization.MacdonaldLine
