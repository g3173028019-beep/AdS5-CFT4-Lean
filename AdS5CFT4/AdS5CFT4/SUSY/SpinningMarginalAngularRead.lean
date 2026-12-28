import AdS5CFT4.SUSY.SpinningMarginalRadialFrame
/-! Selected parity-even spinning primary pair: the actual unit-cylinder
angle integral is a specific linear combination of the tensor OPE
coefficients. The sign is in the original cyclic Costa-et-al V basis.
Different spins are killed by the literal null harmonic measure. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open MeasureTheory Set BigOperators Complex

def angularCoefficient(k:ℕ):ℂ:=(-1:ℂ)^k/((2:ℂ)^k*(k+1))

lemma actual_unequal_pair(z w:Four)(hz:dot z z=0)(hw:dot w w=0)
    (p q:ℕ)(N:p≠q):(∫s:S,pol z s.val^p*pol w s.val^q ∂angular)=0:=by
  rcases Nat.even_or_odd (p+q) with E|O
  · obtain ⟨n,D⟩:=E
    exact actual_unequal_even z w hz hw p q n (by omega) N
  · exact actual_odd_pair z w p q O

lemma term_integral_equal(l j:ℕ)(J:j≤l)(z w:Four)(hz:dot z z=0)(hw:dot w w=0):
    (∫s:S,structureTerm l l j z w s ∂angular)=
      2*(Real.pi:ℂ)^2*(dot z w)^l*angularCoefficient (l-j):=by
  have F(s:S):structureTerm l l j z w s=
      ((dot z w)^j*(-1:ℂ)^(l-j))*(pol z s.val^(l-j)*pol w s.val^(l-j)):=by
    rw [actual_structure,show -pol w s.val=(-1:ℂ)*pol w s.val by ring,mul_pow]
    ring
  simp_rw [F,integral_const_mul,actual_equal_null_pair z w hz hw]
  unfold angularCoefficient
  have D:(dot z w)^j*(dot z w)^(l-j)=(dot z w)^l:=by rw [←pow_add,Nat.add_sub_of_le J]
  calc
    _=2*(Real.pi:ℂ)^2*((dot z w)^j*(dot z w)^(l-j))*
      ((-1:ℂ)^(l-j)/((2:ℂ)^(l-j)*(((l-j:ℕ):ℂ)+1))):=by ring
    _=_:=by rw [D]

lemma term_integral_unequal(l m j:ℕ)(J:j≤min l m)(N:l≠m)(z w:Four)
    (hz:dot z z=0)(hw:dot w w=0):
    (∫s:S,structureTerm l m j z w s ∂angular)=0:=by
  have A:j≤l:=J.trans (min_le_left _ _)
  have B:j≤m:=J.trans (min_le_right _ _)
  have C:l-j≠m-j:=by omega
  have F(s:S):structureTerm l m j z w s=
      ((dot z w)^j*(-1:ℂ)^(m-j))*(pol z s.val^(l-j)*pol w s.val^(m-j)):=by
    rw [actual_structure,show -pol w s.val=(-1:ℂ)*pol w s.val by ring,mul_pow]
    ring
  simp_rw [F,integral_const_mul,actual_unequal_pair z w hz hw (l-j) (m-j) C,mul_zero]

lemma pol_cont(z:Four):Continuous (fun s:S=>pol z s.val):=by
  unfold pol dot
  apply continuous_finsetSum _ 
  intro i _
  apply Continuous.mul continuous_const
  fin_cases i <;> simp only [real4,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three]
  all_goals fun_prop

lemma term_cont(l m j:ℕ)(z w:Four):Continuous (structureTerm l m j z w):=by
  simp_rw [show structureTerm l m j z w=fun s=>dot z w ^ j*pol z s.val^(l-j)*(-pol w s.val)^(m-j)
    from funext (actual_structure l m j z w)]
  exact (continuous_const.mul ((pol_cont z).pow _)).mul (((pol_cont w).neg).pow _)

def threePoint(l m:ℕ)(c:ℕ→ℂ)(z w:Four)(s:S):ℂ:=
  ∑j∈Finset.range (min l m+1),c j*structureTerm l m j z w s

def rawMixedCoefficient(l:ℕ)(c:ℕ→ℂ):ℂ:=
  ∑j∈Finset.range (l+1),c j*angularCoefficient (l-j)

theorem actual_spinning_cylinder_equal(l:ℕ)(c:ℕ→ℂ)(z w:Four)(hz:dot z z=0)(hw:dot w w=0):
    (∫s:S,threePoint l l c z w s ∂angular)=
      2*(Real.pi:ℂ)^2*(dot z w)^l*rawMixedCoefficient l c:=by
  unfold threePoint rawMixedCoefficient
  rw [min_self,integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul,term_integral_equal l j (by have:=Finset.mem_range.mp hj;omega) z w hz hw]
    ring
  · intro j _
    exact (continuous_const.mul (term_cont l l j z w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem actual_spinning_cylinder_unequal(l m:ℕ)(N:l≠m)(c:ℕ→ℂ)(z w:Four)
    (hz:dot z z=0)(hw:dot w w=0):
    (∫s:S,threePoint l m c z w s ∂angular)=0:=by
  unfold threePoint
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro j hj
    rw [integral_const_mul,term_integral_unequal l m j (by have:=Finset.mem_range.mp hj;omega) N z w hz hw,mul_zero]
  · intro j _
    exact (continuous_const.mul (term_cont l m j z w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

#print axioms actual_spinning_cylinder_equal
#print axioms actual_spinning_cylinder_unequal
end AdS5CFT4.SUSY.SpinningMarginal
