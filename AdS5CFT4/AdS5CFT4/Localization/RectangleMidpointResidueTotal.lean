import AdS5CFT4.Localization.RectangleMidpointWeights
/-! Cancellation of the actual sum of all upper and lower simple-pole
residues, without taking a real part by definition or integrating a
non-absolutely-integrable individual pole. -/
noncomputable section
open Complex Polynomial Finset
namespace AdS5CFT4.Localization.RectangleMidpoint
theorem nodal_quads{N:ℕ}(A:ℝ)(a:Fin N→ℝ):
    Lagrange.nodal univ (pole A a)=∏i:Fin N,quad A 0 (a i):=by
  unfold Lagrange.nodal
  rw [Fintype.prod_sum_type,←prod_mul_distrib]
  apply prod_congr rfl;intro i _
  have J:(C (I*(A:ℂ)):ℂ[X])^2= -C ((A:ℂ)^2):=by
    rw [←C_pow,mul_pow,I_sq,neg_one_mul,C_neg]
  simp only [pole,quad,zero_sub,ofReal_neg,C_neg,C_sub,C_add,ofReal_pow]
  linear_combination -J

theorem quad_gap(A B a:ℝ):
    quad A B a-quad A 0 a= -C (B:ℂ):=by
  unfold quad
  push_cast
  simp only [map_sub,map_zero]
  ring

theorem product_degree{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(s:Finset (Fin N)):
    (∏i∈s,quad A B (a i)).natDegree=2*s.card:=by
  rw [natDegree_prod_of_monic _ _ (fun i _↦quad_monic A B (a i))]
  simp [quad_degree,mul_comm]

theorem degree_drop{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(s:Finset (Fin N)):
    ((∏i∈s,quad A B (a i))-(∏i∈s,quad A 0 (a i))).natDegree ≤ 2*s.card-2:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi IH =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    by_cases H:s=∅
    · subst s;simp [quad_gap]
    · have S:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr H)
      rw [show quad A B (a i)*(∏j∈s,quad A B (a j))-quad A 0 (a i)*(∏j∈s,quad A 0 (a j))=
        quad A B (a i)*((∏j∈s,quad A B (a j))-(∏j∈s,quad A 0 (a j)))+
        (quad A B (a i)-quad A 0 (a i))*(∏j∈s,quad A 0 (a j)) by ring]
      apply natDegree_add_le_of_degree_le
      · apply natDegree_mul_le.trans
        rw [quad_degree]
        omega
      · rw [quad_gap]
        apply natDegree_mul_le.trans
        rw [natDegree_neg,natDegree_C,product_degree]
        omega

theorem residue_total_zero{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(H:Function.Injective a):
    (∑i:Sum (Fin N) (Fin N),residue A B a i)=0:=by
  classical
  by_cases N0:N=0
  · subst N;simp
  · have J:=Lagrange.coeff_eq_sum (s:=univ) (v:=pole A a) (P:=numerator A B a)
        (pole_injective A0 a H).injOn (numerator_degree A B a)
    have D:(numerator A B a).natDegree ≤ 2*N-2:=by
      unfold numerator
      rw [nodal_quads]
      simpa using degree_drop A B a univ
    have Z:(numerator A B a).coeff ((univ:Finset (Sum (Fin N) (Fin N))).card-1)=0:=by
      apply coeff_eq_zero_of_natDegree_lt
      simp only [card_univ,Fintype.card_sum,Fintype.card_fin]
      omega
    rw [Z] at J
    refine Eq.trans ?_ J.symm
    apply sum_congr rfl;intro i _
    unfold residue Lagrange.nodalWeight
    rw [prod_inv_distrib,div_eq_mul_inv]
#print axioms residue_total_zero
end AdS5CFT4.Localization.RectangleMidpoint
