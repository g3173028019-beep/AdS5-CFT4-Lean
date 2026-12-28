import AdS5CFT4.Localization.RectangleMidpointActual
/-! The exact physical ordered rectangle integrand has uniform negative
sign even for genuinely mixed p,q. The marked derivative term cannot
overcome the loss of the finite product of nonnegative edge weights.
This is a property of the supplied orbit formula, not a derivation of
the physical orbit selection. -/
noncomputable section
open Real Complex Finset MeasureTheory Filter
namespace AdS5CFT4.Localization.RectangleMidpoint
open InstantonRectangle RectangleRank

theorem one_mark_bound {ι:Type*}[DecidableEq ι](w:ι→ℝ)(H:∀i,0≤w i)(L:∀i,w i≤1)(s:Finset ι):
    (∑j∈s,(1-w j)*(∏k∈s.erase j,w k))≤1-∏j∈s,w j:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s h ih=>
    rw [sum_insert h,prod_insert h,erase_insert h]
    have E:(∑j∈s,(1-w j)*(∏k∈(insert i s).erase j,w k))=
        w i*(∑j∈s,(1-w j)*(∏k∈s.erase j,w k)):=by
      rw [mul_sum]
      apply sum_congr rfl;intro j J
      have I:j≠i:=by intro V;subst j;exact h J
      rw [erase_insert_of_ne I.symm,prod_insert (by simp [h])]
      ring
    rw [E]
    have M:=mul_le_mul_of_nonneg_left ih (H i)
    have P:0≤∏j∈s,w j:=prod_nonneg (fun j _↦H j)
    have Q:∏j∈s,w j≤1:=prod_le_one₀ (fun j _↦H j) (fun j _↦L j)
    nlinarith [mul_nonneg (sub_nonneg.mpr (L i)) (sub_nonneg.mpr Q)]

theorem weight_physical {A B:ℝ}(A0:0<A)(B0:0≤B)(B1:B≤A^2)(d:ℝ):
    0≤weight A B d ∧ weight A B d≤1:=by
  simpa only [weight,lor,realEdge,lorentz,one_div] using realEdge_range A0 B0 B1 d

theorem kernel_nonpos_physical{N:ℕ}{A B:ℝ}(A0:0<A)(B0:0≤B)(B1:B≤A^2)(a:Fin N→ℝ)(x:ℝ):
    productKernel A B a x≤0:=by
  have V:∏j:Fin N,weight A B (x-a j)≤1:=prod_le_one₀
    (fun j _↦(weight_physical A0 B0 B1 _).1) (fun j _↦(weight_physical A0 B0 B1 _).2)
  simpa only [productKernel,weight,lor,div_eq_mul_inv,sub_nonpos] using V

theorem jet_physical{N:ℕ}{A B:ℝ}(A0:0<A)(B0:0≤B)(B1:B≤A^2)(a:Fin N→ℝ)(x:ℝ):
    0≤productJet A B a x ∧ productJet A B a x≤(2/A)*(-productKernel A B a x):=by
  have H(j:Fin N):0≤weight A B (x-a j):=(weight_physical A0 B0 B1 _).1
  have L(j:Fin N):weight A B (x-a j)≤1:=(weight_physical A0 B0 B1 _).2
  have W:productKernel A B a x=(∏j:Fin N,weight A B (x-a j))-1:=by
    simp only [productKernel,weight,lor,div_eq_mul_inv]
  constructor
  · unfold productJet weightD
    exact sum_nonneg (fun j _↦mul_nonneg (by positivity) (prod_nonneg (fun i _↦H i)))
  · rw [W,neg_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_mark_bound (fun j:Fin N↦weight A B (x-a j)) H L univ) (by positivity))
    unfold productJet
    rw [mul_sum]
    apply sum_le_sum;intro j _
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun i _↦H i))
    unfold weightD weight
    have V:=lor_range A0 (x-a j)
    have M:=mul_le_mul_of_nonneg_right V.2 (show 0≤2*A*B*lor A (x-a j) from mul_nonneg (by positivity) V.1)
    have E:2*A*B*lor A (x-a j)*(A^2)⁻¹=(2/A)*(1-(1-B*lor A (x-a j))):=by field_simp [A0.ne'];ring
    rw [←E]
    convert M using 1 <;>ring
theorem physical_coeff {p q:ℝ}(P:0<p)(Q:0<q):
    0≤(corr p q/(2*(strength p q:ℂ))).re ∧
      (coeff p q).re-(corr p q/(2*(strength p q:ℂ))).re*(2/width p q)=4/strength p q:=by
  have C:coeff (p:ℂ) q=((2/p^2+2/q^2:ℝ):ℂ):=by
    unfold coeff
    push_cast
    ring
  have R:corr (p:ℂ) q/(2*(strength p q:ℂ))=((((p+q)*(p-q)^2/(p*q))/(2*(p*q)):ℝ):ℂ):=by
    unfold corr strength
    push_cast
    ring
  rw [C,R,Complex.ofReal_re,Complex.ofReal_re]
  refine ⟨by positivity,?_⟩
  unfold width strength
  field_simp [P.ne',Q.ne',(add_pos P Q).ne'] <;>ring

theorem signed_arithmetic (C D A E K J:ℝ)(D0:0≤D)(J0:0≤J)(U:J≤A*(-K))(H:C-D*A=E):
    C*K≤C*K+D*J ∧ C*K+D*J≤E*K:=by
  refine ⟨le_add_of_nonneg_right (mul_nonneg D0 J0),?_⟩
  have M:=mul_le_mul_of_nonneg_left U D0
  calc _≤C*K+D*(A*(-K)):=add_le_add le_rfl M
       _=(C-D*A)*K:=by ring
       _=_:=by rw [H]
theorem actual_sign{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(i:Fin N)(x:ℝ):
    (coeff p q).re*productKernel (width p q) (strength p q) a x≤
      (reduced p q a i (chart p q (x-a i))).re-(coeff p q).re ∧
    (reduced p q a i (chart p q (x-a i))).re-(coeff p q).re≤
      (4/strength p q)*productKernel (width p q) (strength p q) a x:=by
  rw [chart_reduced P Q a i]
  have A:=width_pos P Q
  have B:0≤ strength p q:=by unfold strength;positivity
  have V:=jet_physical A B (strength_le p q) a x
  have C:=physical_coeff P Q
  exact signed_arithmetic _ _ _ _ _ _ C.1 V.1 V.2 C.2
#print axioms actual_sign
end AdS5CFT4.Localization.RectangleMidpoint
