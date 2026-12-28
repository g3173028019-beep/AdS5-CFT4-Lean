import AdS5CFT4.Perturbative.TwistTwoOPEEvenProjection
import AdS5CFT4.Perturbative.TwistThreeWilsonHarmonic
/-! The finite coefficient functional corresponding to the
subtracted polynomial moment ∫(p(t)-p(0))/t. Evaluate it on the
actual Legendre basis by the independently proved Baxter/Wilson
harmonic sum, and on the two monomials by actual beta moments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Polynomial Finset AdS5CFT4.SUSY.RChannel

def logReadout(m:ℕ):ℝ[X] →ₗ[ℝ] ℝ where
  toFun p:=∑ k∈range m,p.coeff (k+1)/((k:ℝ)+1)
  map_add' p q:=by
    simp only [coeff_add,add_div,sum_add_distrib]
  map_smul' c p:=by
    simp only [smul_eq_C_mul,coeff_C_mul,smul_eq_mul,RingHom.id_apply,mul_div_assoc,Finset.mul_sum]

theorem legendre_readout(m j:ℕ)(h:j≤m):
    logReadout m (realLeg j)= -2*(_root_.harmonic j:ℝ):=by
  change (∑ k∈range m,(realLeg j).coeff (k+1)/((k:ℝ)+1))=_
  rw [←sum_subset (range_subset_range.mpr h) (by
    intro k hk hn
    rw [coeff_eq_zero_of_natDegree_lt (by rw [real_degree];simp only [mem_range] at hn;omega),zero_div])]
  have E:=congrArg (fun x:ℚ=>(x:ℝ)) (TwistThreeWilson.harmonic_identity j)
  unfold TwistThreeWilson.rationalSum TwistThreeWilson.rationalSummand at E
  push_cast at E
  have C (k:ℕ):((j+k).choose j)=((j+k).choose k):=Nat.choose_symm_add
  simpa [realLeg,coeff_map,coeff_shiftedLegendre,C] using E

theorem bounded_extension(m:ℕ)(p:ℝ[X])(h:p.natDegree≤m):
    logReadout (m+1) p=logReadout m p:=by
  change (∑ k∈range (m+1),p.coeff (k+1)/((k:ℝ)+1))=
    ∑ k∈range m,p.coeff (k+1)/((k:ℝ)+1)
  rw [sum_range_succ,coeff_eq_zero_of_natDegree_lt (by omega),zero_div,add_zero]

theorem moment_monomial(k:ℕ):moment ((X:ℝ[X])^k)=1/((k:ℝ)+1):=by
  have H:=monomial_beta k 0
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,Nat.add_zero] at H
  rw [H,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have Z:(k.factorial:ℝ)≠0:=by positivity
  field_simp [Z]

theorem actual_moment_coeff(m:ℕ)(p:ℝ[X])(h:p.natDegree≤m):
    moment p=∑ k∈range (m+1),p.coeff k/((k:ℝ)+1):=by
  have E:=congrArg (fun f:ℝ[X]=>gram f 1)
    (p.as_sum_range_C_mul_X_pow' (show p.natDegree<m+1 by omega))
  rw [gram_sum_left] at E
  simp only [gram,mul_one,moment_const,moment_monomial] at E
  simpa only [div_eq_mul_inv,one_div,one_mul] using E

theorem log_X_mul(m:ℕ)(p:ℝ[X])(h:p.natDegree≤m):
    logReadout (m+1) (X*p)=moment p:=by
  change (∑ k∈range (m+1),(X*p).coeff (k+1)/((k:ℝ)+1))=_
  simp_rw [coeff_X_mul]
  exact (actual_moment_coeff m p h).symm

theorem reflect_degree(m:ℕ):((1-X:ℝ[X])^m).natDegree≤m:=by
  have D:(1-X:ℝ[X]).natDegree≤1:=(natDegree_sub_le _ _).trans (by simp)
  exact (natDegree_pow_le_of_le m D).trans (by simp)

theorem reflect_moment(m:ℕ):moment ((1-X:ℝ[X])^m)=1/((m:ℝ)+1):=by
  have H:=monomial_beta 0 m
  simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,Nat.zero_add] at H
  rw [H,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have Z:(m.factorial:ℝ)≠0:=by positivity
  field_simp [Z]

theorem log_reflect(m:ℕ):logReadout m ((1-X:ℝ[X])^m)= -(_root_.harmonic m:ℝ):=by
  induction m with
  | zero=>simp [logReadout,harmonic]
  | succ m ih=>
    rw [show (1-X:ℝ[X])^(m+1)=(1-X)^m-X*(1-X)^m by rw [pow_succ];ring,
      map_sub,bounded_extension m _ (reflect_degree m),log_X_mul m _ (reflect_degree m),
      reflect_moment,ih,harmonic_succ]
    push_cast
    ring

theorem log_monomial(m:ℕ)(h:0<m):
    logReadout m ((X:ℝ[X])^m)=1/(m:ℝ):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  change (∑ k∈range (n+1),((X:ℝ[X])^(n+1)).coeff (k+1)/((k:ℝ)+1))=_
  simp only [coeff_X_pow,Nat.add_right_cancel_iff,ite_div,zero_div]
  rw [sum_ite_eq']
  simp

end AdS5CFT4.Perturbative.TwistTwoOPE
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.legendre_readout
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.log_reflect
