import AdS5CFT4.Moduli.LLMEdgeCommutator
/-! Exact inclusive spectral weights in each of the two chiral
directions of an arbitrary finite sea, with both weights measured as
norms of genuine polynomial operators. No incomplete intermediate-state
sum is taken as the norm on the downward channel. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open Matrix MvPolynomial Finset Ginibre
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient (numerator)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS5CFT4.Protected AdS5CFT4.Perturbative.BargmannTransport
open scoped BigOperators ComplexConjugate
def powerExponent {N:ℕ}(u:Fin N→ℕ)(p:Perm N):Fin N→₀ℕ:=Finsupp.indicator univ (fun j _↦u (p j))
theorem monomials {N:ℕ}(u:Fin N→ℕ):numerator u=∑p:Perm N,monomial (powerExponent u p) (epsilon p):=by
  rw [numerator,Matrix.det_apply'];apply sum_congr rfl;intro p _
  simp only [Matrix.of_apply];rw [MvPolynomial.prod_X_pow]
  have c:((p.sign:ℤ):P N)=C (epsilon p):=by simp [epsilon]
  rw [c,C_mul_monomial,mul_one];rfl
theorem slater_comm {N:ℕ}(u:Fin N→ℕ)(d:ℕ):
    commutator N d (numerator u)=C (∑n:Fin N,drift (u n) d)*numerator u:=by
  rw [monomials,map_sum,mul_sum];apply sum_congr rfl;intro p _;rw [mono_comm]
  simp only [powerExponent,Finsupp.indicator_apply,mem_univ,ite_true,dite_true]
  rw [Equiv.sum_comp p (fun n:Fin N↦drift (u n) d)]

theorem drift_real(n d:ℕ):drift n d=((upWeight n d-falling n d:ℝ):ℂ):=by
  have rise:((n+d).descFactorial d:ℝ)=upWeight n d:=by
    have e:=Nat.factorial_mul_descFactorial (Nat.le_add_left d n)
    rw [Nat.add_sub_cancel_right] at e
    unfold upWeight;apply (eq_div_iff (by positivity)).mpr;rw [mul_comm];exact_mod_cast e
  have fall:(n.descFactorial d:ℝ)=falling n d:=by
    unfold falling;split_ifs with h
    · unfold upWeight;rw [Nat.sub_add_cancel h];apply (eq_div_iff (by positivity)).mpr
      rw [mul_comm];exact_mod_cast Nat.factorial_mul_descFactorial h
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
  unfold drift;rw [←rise,←fall];push_cast;rfl
theorem true_drift {N:ℕ}(m:GNO N)(d:ℕ):
    commutator N d (numerator (fill m).val)=
      C ((plusStrength (univ.image (fill m).val) d-minusStrength (univ.image (fill m).val) d:ℝ):ℂ)*
        numerator (fill m).val:=by
  rw [slater_comm,cancel_blocked,sum_image (fun a _ b _ e↦(fill m).property.injective e),Complex.ofReal_sum]
  simp only [drift_real]
theorem scalar_right {N:ℕ}(a:ℂ)(F G:P N):Gaussian.inner F (C a*G)=a*Gaussian.inner F G:=by
  rw [←inner_conj,scalar_left,map_mul,starRingEnd_self_apply,inner_conj]
theorem commute_measured {N:ℕ}(d:ℕ)(F:P N):
    Gaussian.inner (monomialTrace N d*F) (monomialTrace N d*F)-Gaussian.inner (lower d F) (lower d F)=
    Gaussian.inner F (commutator N d F):=by
  rw [comm_apply,lower_fun,lower_fun,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,measured_lower]
  have q:=congrArg conj (measured_lower d (lower d F) F)
  simp only [inner_conj] at q
  rw [q]
theorem num_pair {N:ℕ}(u:Occupation N):
    Gaussian.inner (numerator u.val) (numerator u.val)=(metric u:ℂ):=by
  unfold Gaussian.inner;simp_rw [eval_num];rw [measured_orth];simp
theorem complete_down {N:ℕ}(m:GNO N){d:ℕ}(hd:0<d):
    let F:=lower d (numerator (fill m).val)
    Gaussian.inner F F=(metric (fill m):ℂ)*((minusStrength (univ.image (fill m).val) d:ℝ):ℂ):=by
  dsimp only
  have q:=commute_measured d (numerator (fill m).val)
  rw [complete_up m hd,true_drift,scalar_right,num_pair,Complex.ofReal_sub] at q
  linear_combination -q
#print axioms true_drift
#print axioms complete_down
end AdS5CFT4.Moduli.LLM.Edge
