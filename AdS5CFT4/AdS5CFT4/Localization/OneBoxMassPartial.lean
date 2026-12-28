import AdS5CFT4.Localization.OneBoxIntegral

/-! All-mass extension of the genuine one-box finite residue formula.
The real numerator has factors ((z−a_i)^2−m²), not just m=0.
No contour deformation or exchange with the infinite instanton sum.
-/
noncomputable section
open Complex Finset Polynomial
namespace AdS5CFT4.Localization.OneBox

def massPoly (a m : ℝ) : ℂ[X] := (X-C (a:ℂ))^2 - C ((m:ℂ)^2)

theorem massPoly_factor (a m : ℝ) :
    massPoly a m = (X-C ((a:ℂ)+(m:ℂ)))*(X-C ((a:ℂ)-(m:ℂ))) := by
  unfold massPoly
  rw [C_add,C_sub,map_pow]
  ring

theorem massPoly_monic (a m : ℝ) : (massPoly a m).Monic := by
  rw [massPoly_factor]
  exact (monic_X_sub_C _).mul (monic_X_sub_C _)

theorem massPoly_degree (a m : ℝ) : (massPoly a m).natDegree=2 := by
  rw [massPoly_factor,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C]

def massNumerator {N : ℕ} (a : Fin N→ℝ) (m : ℝ) : ℂ[X] :=
  Lagrange.nodal univ (pole a) - ∏ i : Fin N,massPoly (a i) m

def massResidue {N : ℕ} (a : Fin N→ℝ) (m : ℝ) (i : Sum (Fin N) (Fin N)) : ℂ :=
  (massNumerator a m).eval (pole a i)*Lagrange.nodalWeight univ (pole a) i

theorem massNumerator_degree {N : ℕ} (a : Fin N→ℝ) (m : ℝ) :
    (massNumerator a m).degree < (univ:Finset (Sum (Fin N) (Fin N))).card := by
  have M : (∏ i : Fin N,massPoly (a i) m).Monic :=
    monic_prod_of_monic _ _ (fun i _ ↦ massPoly_monic (a i) m)
  have E : (∏ i : Fin N,massPoly (a i) m).natDegree=2*N := by
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ massPoly_monic (a i) m)]
    simp [massPoly_degree,mul_comm]
  have F : (Lagrange.nodal univ (pole a)).Monic := Lagrange.nodal_monic
  have G : (Lagrange.nodal univ (pole a)).degree=(∏i:Fin N,massPoly (a i) m).degree := by
    rw [Lagrange.degree_nodal,degree_eq_natDegree M.ne_zero,E]
    simp [mul_two,two_mul]
  unfold massNumerator
  rw [←Lagrange.degree_nodal (s:=univ) (v:=pole a)]
  exact degree_sub_lt_left G F.ne_zero (F.trans M.symm)

theorem massNumerator_eval {N : ℕ} (a : Fin N→ℝ) (m : ℝ) (i : Sum (Fin N) (Fin N)) :
    (massNumerator a m).eval (pole a i) =
      -(∏ j : Fin N,((pole a i-(a j:ℂ))^2-(m:ℂ)^2)) := by
  simp only [massNumerator,eval_sub,Lagrange.eval_nodal_at_node (mem_univ i),eval_prod,massPoly,eval_pow,eval_X,eval_C,zero_sub]

theorem mass_partial {N : ℕ} (a : Fin N→ℝ) (A : Function.Injective a) (m x : ℝ) :
    (massNumerator a m).eval (x:ℂ)/(Lagrange.nodal univ (pole a)).eval (x:ℂ) =
      ∑ i : Sum (Fin N) (Fin N), massResidue a m i/((x:ℂ)-pole a i) := by
  have H:=Lagrange.eq_interpolate (s:=univ) (v:=pole a) (f:=massNumerator a m)
    (pole_injective a A).injOn (massNumerator_degree a m)
  have E:=Lagrange.eval_interpolate_not_at_node (s:=univ) (v:=pole a) (x:=(x:ℂ))
    (fun i↦(massNumerator a m).eval (pole a i)) (fun i _↦not_pole a x i)
  rw [←H] at E
  rw [E,mul_comm,mul_div_cancel_right₀ _ (Lagrange.eval_nodal_not_at_node (fun i _↦not_pole a x i))]
  apply sum_congr rfl;intro i _
  unfold massResidue
  ring

def massTerm {N : ℕ} (a : Fin N→ℝ) (m : ℝ) (i : Fin N) : ℂ :=
  ∏ j ∈ univ.erase i,ratio m (a j-a i)

theorem ratio_conj (m d : ℝ) : ratio m (-d)=star (ratio m d) := by
  unfold ratio
  change _ = (starRingEnd ℂ) _
  simp [ofReal_neg,_root_.map_div,map_pow,map_add,map_sub,map_mul,Complex.conj_I,map_ofNat]
  rw [show (-(d:ℂ)+I)^2=((d:ℂ)-I)^2 by ring]
  congr 1
  ring

theorem ratio_factor (m d : ℝ) :
    ratio m d=(((d:ℂ)+I)^2-(m:ℂ)^2)*(d:ℂ)⁻¹*((d:ℂ)+2*I)⁻¹ := by
  unfold ratio
  rw [div_eq_mul_inv,mul_inv_rev]
  ring

theorem massNumerator_upper {N : ℕ} (a : Fin N→ℝ) (m : ℝ) (i : Fin N) :
    (massNumerator a m).eval (pole a (Sum.inl i)) =
      (1+(m:ℂ)^2)*(∏ j ∈ univ.erase i,((((a i-a j:ℝ):ℂ)+I)^2-(m:ℂ)^2)) := by
  rw [massNumerator_eval,←prod_erase_mul _ _ (mem_univ i)]
  simp_rw [pole]
  have E(j : Fin N) : (a i:ℂ)+I-(a j:ℂ)=((a i-a j:ℝ):ℂ)+I := by push_cast;ring
  simp only [E,sub_self,ofReal_zero,zero_add,I_sq]
  ring

theorem massNumerator_lower {N : ℕ} (a : Fin N→ℝ) (m : ℝ) (i : Fin N) :
    (massNumerator a m).eval (pole a (Sum.inr i)) =
      (1+(m:ℂ)^2)*(∏ j ∈ univ.erase i,((((a i-a j:ℝ):ℂ)-I)^2-(m:ℂ)^2)) := by
  rw [massNumerator_eval,←prod_erase_mul _ _ (mem_univ i)]
  simp_rw [pole]
  have E(j : Fin N) : (a i:ℂ)-I-(a j:ℂ)=((a i-a j:ℝ):ℂ)-I := by push_cast;ring
  simp only [E,sub_self,ofReal_zero,zero_sub,neg_sq,I_sq]
  ring

theorem massResidue_upper {N : ℕ} (a : Fin N→ℝ) (m : ℝ) (i : Fin N) :
    massResidue a m (Sum.inl i)=(1+(m:ℂ)^2)*((2*I)⁻¹*star (massTerm a m i)) := by
  rw [massResidue,massNumerator_upper,nodalWeight_upper]
  unfold massTerm
  rw [star_prod]
  simp_rw [←ratio_conj,neg_sub,ratio_factor,prod_mul_distrib]
  ring

theorem massResidue_lower {N : ℕ} (a : Fin N→ℝ) (m : ℝ) (i : Fin N) :
    massResidue a m (Sum.inr i)=(1+(m:ℂ)^2)*((-(2*I))⁻¹*massTerm a m i) := by
  rw [massResidue,massNumerator_lower,nodalWeight_lower]
  unfold massTerm
  simp_rw [ratio_factor,prod_mul_distrib]
  have A:(∏j∈univ.erase i,((((a j-a i:ℝ):ℂ)+I)^2-(m:ℂ)^2))=
      (∏j∈univ.erase i,((((a i-a j:ℝ):ℂ)-I)^2-(m:ℂ)^2)):=by
    apply prod_congr rfl;intro j _;push_cast;ring
  rw [A]
  have B:(∏j∈univ.erase i,((a i-a j:ℝ):ℂ)⁻¹)*
      (∏j∈univ.erase i,(((a i-a j:ℝ):ℂ)-2*I)⁻¹)=
      (∏j∈univ.erase i,((a j-a i:ℝ):ℂ)⁻¹)*
      (∏j∈univ.erase i,(((a j-a i:ℝ):ℂ)+2*I)⁻¹):=by
    rw [←prod_mul_distrib,←prod_mul_distrib]
    apply prod_congr rfl;intro j _
    set d:ℂ:=((a j-a i:ℝ):ℂ)
    have E:((a i-a j:ℝ):ℂ)=-d:=by dsimp [d];push_cast;ring
    rw [E,show -d-2*I= -(d+2*I) by ring]
    simp only [inv_neg,neg_mul_neg]
  rw [mul_assoc ((-(2*I))⁻¹),B]
  ring

#print axioms mass_partial
#print axioms massResidue_upper
#print axioms massResidue_lower
end AdS5CFT4.Localization.OneBox
