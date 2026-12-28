import AdS5CFT4.Perturbative.TwistTwoOPELogReadout
import AdS5CFT4.Perturbative.TwistTwoOPEHarmonicSquare

/-! Exact even-spin double-log moment. The original measured
Legendre expansion is independently known; the new denominator-
squared readout is evaluated on both sides using actual finite
polynomial derivative and adjacent-degree harmonic identities. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Polynomial Finset AdS5CFT4.SUSY.RChannel

def sqReadout(m:ℕ):ℝ[X] →ₗ[ℝ] ℝ where
  toFun p:=∑ k∈range m,p.coeff (k+1)/((k:ℝ)+1)^2
  map_add' p q:=by simp only [coeff_add,add_div,sum_add_distrib]
  map_smul' c p:=by
    simp only [smul_eq_C_mul,coeff_C_mul,smul_eq_mul,RingHom.id_apply,mul_div_assoc,Finset.mul_sum]

def H2(m:ℕ):ℝ:=∑ k∈range m,1/((k:ℝ)+1)^2

theorem sq_leg(m j:ℕ)(H:j≤m):sqReadout m (realLeg j)= -2*(_root_.harmonic j:ℝ)^2:=by
  change (∑ k∈range m,(realLeg j).coeff (k+1)/((k:ℝ)+1)^2)=_
  rw [←sum_subset (range_subset_range.mpr H) (by
    intro k hk hn
    rw [coeff_eq_zero_of_natDegree_lt (by rw [real_degree];simp only [mem_range] at hn;omega),zero_div])]
  have E:=congrArg (fun x:ℚ=>(x:ℝ)) (TwistThreeWilson.square_harmonic_identity j)
  unfold TwistThreeWilson.squareSum TwistThreeWilson.squareSummand TwistThreeWilson.rationalSummand at E
  push_cast at E
  have C (k:ℕ):((j+k).choose j)=((j+k).choose k):=Nat.choose_symm_add
  simpa [realLeg,coeff_map,coeff_shiftedLegendre,C,div_div,pow_two] using E

theorem sq_extension(m:ℕ)(p:ℝ[X])(H:p.natDegree≤m):
    sqReadout (m+1) p=sqReadout m p:=by
  change (∑ k∈range (m+1),p.coeff (k+1)/((k:ℝ)+1)^2)=
    ∑ k∈range m,p.coeff (k+1)/((k:ℝ)+1)^2
  rw [sum_range_succ,coeff_eq_zero_of_natDegree_lt (by omega),zero_div,add_zero]

theorem reflect_derivative(m:ℕ):
    derivative ((1-X:ℝ[X])^(m+1))=C (-(m:ℝ)-1)*(1-X)^m:=by
  rw [derivative_pow_succ]
  simp [nsmul_eq_mul]
  ring

theorem reflect_inverse_square(m:ℕ):
    (∑ k∈range (m+1),((1-X:ℝ[X])^m).coeff k/((k:ℝ)+1)^2)=
      (_root_.harmonic (m+1):ℝ)/((m:ℝ)+1):=by
  have A(k:ℕ):((1-X:ℝ[X])^(m+1)).coeff (k+1)/((k:ℝ)+1)=
      (-(m:ℝ)-1)*(((1-X:ℝ[X])^m).coeff k/((k:ℝ)+1)^2):=by
    have E:=congrArg (fun f:ℝ[X]=>f.coeff k) (reflect_derivative m)
    rw [coeff_derivative,coeff_C_mul] at E
    push_cast at E
    field_simp
    nlinarith [E]
  have L:=log_reflect (m+1)
  change (∑ k∈range (m+1),((1-X:ℝ[X])^(m+1)).coeff (k+1)/((k:ℝ)+1))=_ at L
  simp_rw [A] at L
  rw [←mul_sum] at L
  apply (eq_div_iff (show (m:ℝ)+1≠0 by positivity)).mpr
  linear_combination -L

theorem sq_reflect(m:ℕ):
    sqReadout m ((1-X:ℝ[X])^m)= -((_root_.harmonic m:ℝ)^2+H2 m)/2:=by
  induction m with
  | zero=>simp [sqReadout,H2,harmonic]
  | succ m IH=>
    rw [show (1-X:ℝ[X])^(m+1)=(1-X)^m-X*(1-X)^m by rw [pow_succ];ring,
      map_sub,sq_extension m _ (reflect_degree m),IH]
    have E:sqReadout (m+1) (X*(1-X)^m)=
        ∑ k∈range (m+1),((1-X:ℝ[X])^m).coeff k/((k:ℝ)+1)^2:=by
      change (∑ k∈range (m+1),(X*(1-X:ℝ[X])^m).coeff (k+1)/((k:ℝ)+1)^2)=_
      simp_rw [coeff_X_mul]
    rw [E,reflect_inverse_square,harmonic_succ]
    simp only [H2,sum_range_succ]
    push_cast
    simp only [one_div,←inv_pow]
    ring

theorem sq_monomial(m:ℕ)(H:0<m):sqReadout m ((X:ℝ[X])^m)=1/(m:ℝ)^2:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero H.ne'
  change (∑ k∈range (n+1),((X:ℝ[X])^(n+1)).coeff (k+1)/((k:ℝ)+1)^2)=_
  simp only [coeff_X_pow,Nat.add_right_cancel_iff,ite_div,zero_div]
  rw [sum_ite_eq']
  simp

theorem sq_read_even(m:ℕ):
    sqReadout m (evenExpansion m)=
      -2*(∑ j∈range (m+1),if Even j then legWeight m j*(_root_.harmonic j:ℝ)^2 else 0):=by
  unfold evenExpansion
  rw [map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases H:Even j
  · rw [if_pos H,if_pos H,←smul_eq_C_mul,map_smul,smul_eq_mul,
      sq_leg m j (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring
  · simp [H]

theorem actual_even_harmonic_square(m:ℕ)(H:0<m):
    4*(∑ j∈range (m+1),if Even j then legWeight m j*(_root_.harmonic j:ℝ)^2 else 0)=
      ((_root_.harmonic m:ℝ)^2+H2 m)/2-1/(m:ℝ)^2:=by
  have E:=congrArg (fun f:ℝ[X]=>sqReadout m f) (actual_even_expansion m)
  rw [sq_read_even,←smul_eq_C_mul,map_smul,smul_eq_mul,map_add,sq_monomial m H,sq_reflect] at E
  linear_combination -2*E

#print axioms actual_even_harmonic_square
end AdS5CFT4.Perturbative.TwistTwoOPE
