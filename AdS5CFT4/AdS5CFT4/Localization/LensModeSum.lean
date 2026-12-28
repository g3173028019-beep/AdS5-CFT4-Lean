import AdS5CFT4.Localization.LensModeLattice
/-! # Absolutely convergent lens scalar derivative-mode sums
This proves the actual projected double sum, not merely the
displayed rational expression in the one-loop prescription.
The two terms are the true disjoint signed orbital-momentum
branches; their geometric sums converge for 0<p,q<1.
-/
noncomputable section
namespace AdS5CFT4.Localization.LensHolonomy
def modeWeight{r m:ℕ}(p q:ℝ)(ab:Modes r m):ℝ:=p^ab.val.1*q^ab.val.2
def modeSum(r m:ℕ)(p q:ℝ):ℝ:=∑'ab:Modes r m,modeWeight p q ab
theorem mode_sum_summable(r m:ℕ){p q:ℝ}(P:0<p)(P1:p<1)(Q:0<q)(Q1:q<1):
    Summable (modeWeight (r:=r) (m:=m) p q):=by
  have S:Summable (fun ab:ℕ×ℕ↦p^ab.1*q^ab.2):=
    (summable_geometric_of_lt_one P.le P1).mul_of_nonneg
      (summable_geometric_of_lt_one Q.le Q1)
      (fun n↦pow_nonneg P.le n) (fun n↦pow_nonneg Q.le n)
  exact S.comp_injective Subtype.val_injective
theorem positive_grid{r m:ℕ}(M:m<r)(p q:ℝ)(bk:ℕ×ℕ):
    modeWeight p q (modeMap M (Sum.inl bk))=p^m*((p*q)^bk.1*(p^r)^bk.2):=by
  rcases bk with ⟨b,k⟩
  unfold modeWeight
  rw [mode_left]
  simp [pow_add,pow_mul,mul_pow];ring
theorem negative_grid{r m:ℕ}(M:m<r)(p q:ℝ)(ak:ℕ×ℕ):
    modeWeight p q (modeMap M (Sum.inr ak))=q^(r-m)*((p*q)^ak.1*(q^r)^ak.2):=by
  rcases ak with ⟨a,k⟩
  unfold modeWeight
  rw [mode_right]
  simp [pow_add,pow_mul,mul_pow];ring
theorem geom_grid{A B:ℝ}(A0:0<A)(A1:A<1)(B0:0<B)(B1:B<1)(c:ℝ):
    (∑'ak:ℕ×ℕ,c*(A^ak.1*B^ak.2))=c/((1-A)*(1-B)):=by
  have S:Summable (fun ak:ℕ×ℕ↦A^ak.1*B^ak.2):=
    (summable_geometric_of_lt_one A0.le A1).mul_of_nonneg
      (summable_geometric_of_lt_one B0.le B1)
      (fun n↦pow_nonneg A0.le n) (fun n↦pow_nonneg B0.le n)
  rw [tsum_mul_left,S.tsum_prod]
  simp_rw [tsum_mul_left,tsum_geometric_of_lt_one B0.le B1,tsum_mul_right,tsum_geometric_of_lt_one A0.le A1]
  rw [div_eq_mul_inv,mul_inv]
theorem mode_sum_true{r m:ℕ}(M:m<r){p q:ℝ}(P:0<p)(P1:p<1)(Q:0<q)(Q1:q<1):
    modeSum r m p q=(p^m/(1-p^r)+q^(r-m)/(1-q^r))/(1-p*q):=by
  have R:0<r:=by omega
  have A0:0<p*q:=mul_pos P Q
  have A1:p*q<1:=by nlinarith [mul_pos P (sub_pos.mpr Q1)]
  have P0:0<p^r:=pow_pos P _
  have P2:p^r<1:=pow_lt_one₀ P.le P1 R.ne'
  have Q0:0<q^r:=pow_pos Q _
  have Q2:q^r<1:=pow_lt_one₀ Q.le Q1 R.ne'
  let e:=modeEquiv M
  let F:((ℕ×ℕ)⊕(ℕ×ℕ))→ℝ:=fun x↦modeWeight p q (e x)
  have S:Summable F:=(mode_sum_summable r m P P1 Q Q1).comp_injective e.injective
  unfold modeSum
  rw [←e.tsum_eq (modeWeight p q)]
  change (∑'x,F x)=_
  have S1:Summable (F ∘ Sum.inl):=S.comp_injective Sum.inl_injective
  have S2:Summable (F ∘ Sum.inr):=S.comp_injective Sum.inr_injective
  rw [Summable.tsum_sum S1 S2]
  have L(x:ℕ×ℕ):F (Sum.inl x)=p^m*((p*q)^x.1*(p^r)^x.2):=positive_grid M p q x
  have H(x:ℕ×ℕ):F (Sum.inr x)=q^(r-m)*((p*q)^x.1*(q^r)^x.2):=negative_grid M p q x
  have EL:(∑'x:ℕ×ℕ,F (Sum.inl x))=(∑'x:ℕ×ℕ,p^m*((p*q)^x.1*(p^r)^x.2)):=tsum_congr L
  have EH:(∑'x:ℕ×ℕ,F (Sum.inr x))=(∑'x:ℕ×ℕ,q^(r-m)*((p*q)^x.1*(q^r)^x.2)):=tsum_congr H
  rw [EL,EH,geom_grid A0 A1 P0 P2,geom_grid A0 A1 Q0 Q2,add_div,div_div,div_div]
  rw [mul_comm (1-p^r),mul_comm (1-q^r)]
/-- At r=2m the nontrivial sign holonomy truly has equal-magnitude
positive and negative residue classes. -/
theorem half_mode_sum{m:ℕ}(M:0 < m){p q:ℝ}(P:0<p)(P1:p<1)(Q:0<q)(Q1:q<1):
    modeSum (2*m) m p q=(p^m/(1-p^(2*m))+q^m/(1-q^(2*m)))/(1-p*q):=by
  rw [mode_sum_true (show m < 2*m by omega) P P1 Q Q1,show 2*m-m=m by omega]
#print axioms mode_sum_summable
#print axioms mode_sum_true
#print axioms half_mode_sum
end AdS5CFT4.Localization.LensHolonomy
