import AdS5CFT4.Localization.MacdonaldMinusculeSubsets
/-! # Exact top-k forward and reverse root products
All cross-root ratios in the independent minuscule difference
operator are evaluated at the actual initial/reached torus points.
Their contiguous products telescope uniformly in rank and k,
including empty and determinant minuscule representations. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine

private theorem nonzero_onepow{t:ℝ}(ht:0<t)(ht1:t<1){n:ℕ}(hn:n≠0):1-t^n≠0:=
  (sub_pos.mpr (pow_lt_one₀ ht.le ht1 hn)).ne'
private theorem nonzero_qpow{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(n:ℕ):1-q*t^n≠0:=by
  have H:t^n≤1:=pow_le_one₀ ht.le ht1.le
  exact (sub_pos.mpr (show q*t^n<1 by nlinarith)).ne'
private theorem telescoped_plus{t:ℝ}(ht:0<t)(ht1:t<1)(l m:ℕ):
    (∏j∈range l,(1-t^(m+j+2))/(1-t^(m+j+1)))=
      (1-t^(m+l+1))/(1-t^(m+1)):=by
  induction l with
  | zero=>simp [nonzero_onepow ht ht1 (by omega:m+1≠0)]
  | succ l ih=>
    rw [prod_range_succ,ih]
    have H:=nonzero_onepow ht ht1 (by omega:m+l+1≠0)
    rw [show m+(l+1)+1=m+l+2 by omega]
    field_simp [H,nonzero_onepow ht ht1 (by omega:m+1≠0)]
    <;> ring
private theorem telescoped_minus{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(l m:ℕ):
    (∏j∈range l,(1-q*t^(m+j))/(1-q*t^(m+j+1)))=(1-q*t^m)/(1-q*t^(m+l)):=by
  induction l with
  | zero=>simp [nonzero_qpow hq hq1 ht ht1 m]
  | succ l ih=>
    rw [prod_range_succ,ih]
    field_simp [nonzero_qpow hq hq1 ht ht1] <;> ring
theorem forward_cross{t:ℝ}(ht:0<t)(ht1:t<1)(l m:ℕ):
    (∏j∈range l,(t*vacuum t (l+m)-vacuum t j)/(vacuum t (l+m)-vacuum t j))=
      (1-t^(m+l+1))/(1-t^(m+1)):=by
  unfold vacuum
  calc
    _ = ∏j∈range l,(1-t^(m+(l-1-j)+2))/(1-t^(m+(l-1-j)+1)):=by
      apply prod_congr rfl;intro j hj
      have J:j<l:=mem_range.mp hj
      have E:j+(m+(l-1-j)+1)=l+m:=by omega
      have E2:j+(m+(l-1-j)+2)=l+m+1:=by omega
      have T:t^(l+m)<t^j:=pow_lt_pow_right_of_lt_one₀ ht ht1 (by omega)
      have H:=nonzero_onepow ht ht1 (by omega:m+(l-1-j)+1≠0)
      have P:t^(l+m)=t^j*t^(m+(l-1-j)+1):=by rw [←pow_add,E]
      have P2:t*t^(l+m)=t^j*t^(m+(l-1-j)+2):=by rw [←pow_add,E2,pow_succ];ring
      apply (div_eq_div_iff (sub_ne_zero.mpr T.ne) H).2
      rw [P2,P];ring
    _ = ∏j∈range l,(1-t^(m+j+2))/(1-t^(m+j+1)):=
      prod_range_reflect (fun j↦(1-t^(m+j+2))/(1-t^(m+j+1))) l
    _ = _:=telescoped_plus ht ht1 l m
theorem reverse_cross{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(l k m:ℕ)(M:m<k):
    (∏j∈range l,(shiftSubset q (top l k) (vacuum t) j-t⁻¹*shiftSubset q (top l k) (vacuum t) (l+m))/
      (shiftSubset q (top l k) (vacuum t) j-shiftSubset q (top l k) (vacuum t) (l+m)))=
      (1-q*t^m)/(1-q*t^(m+l)):=by
  calc
    _ = ∏j∈range l,(1-q*t^(m+(l-1-j)))/(1-q*t^(m+(l-1-j)+1)):=by
      apply prod_congr rfl;intro j hj
      have J:j<l:=mem_range.mp hj
      have K:l+m∈top l k:=mem_Ico.mpr ⟨by omega,by omega⟩
      have K':j∉top l k:=by intro E;have:= (mem_Ico.mp E).1;omega
      simp only [shiftSubset,K,K',ite_true,ite_false,vacuum]
      have E:j+(m+(l-1-j)+1)=l+m:=by omega
      have E0:j+(m+(l-1-j))+1=l+m:=by omega
      have P:t^(l+m)=t^j*t^(m+(l-1-j)+1):=by rw [←pow_add,E]
      have P0:t⁻¹*(q*t^(l+m))=q*t^j*t^(m+(l-1-j)):=by
        rw [show t^(l+m)=t^(j+(m+(l-1-j))+1) by rw [E0],pow_succ,pow_add]
        field_simp [ht.ne']
      rw [P0,P]
      have H:=nonzero_qpow hq hq1 ht ht1 (m+(l-1-j)+1)
      have J0:t^j≠0:=pow_ne_zero _ ht.ne'
      have R:t^j-q*(t^j*t^(m+(l-1-j)+1))≠0:=by
        rw [show t^j-q*(t^j*t^(m+(l-1-j)+1))=t^j*(1-q*t^(m+(l-1-j)+1)) by ring]
        exact mul_ne_zero J0 H
      apply (div_eq_div_iff R H).2
      ring
    _ = ∏j∈range l,(1-q*t^(m+j))/(1-q*t^(m+j+1)):=
      prod_range_reflect (fun j↦(1-q*t^(m+j))/(1-q*t^(m+j+1))) l
    _ = _:=telescoped_minus hq hq1 ht ht1 l m
theorem top_forward{t:ℝ}(ht:0<t)(ht1:t<1)(l k:ℕ):
    plusSubset (l+k) k t (vacuum t) (top l k)=
      t^(chooseTri k)*∏m∈range k,(1-t^(m+l+1))/(1-t^(m+1)):=by
  rw [plusSubset,top_compl,top,prod_Ico_eq_prod_range,Nat.add_sub_cancel_left]
  congr 1
  apply prod_congr rfl;intro m _
  exact forward_cross ht ht1 l m
theorem top_reverse{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(l k:ℕ):
    minusSubset (l+k) k t (shiftSubset q (top l k) (vacuum t)) (top l k)=
      (t^(chooseTri k))⁻¹*∏m∈range k,(1-q*t^m)/(1-q*t^(m+l)):=by
  rw [minusSubset,top_compl]
  conv_lhs => rw [show top l k=Ico l (l+k) by rfl,prod_Ico_eq_prod_range,Nat.add_sub_cancel_left]
  congr 1
  apply prod_congr rfl;intro m hm
  exact reverse_cross hq hq1 ht ht1 l k m (mem_range.mp hm)
def minusculeProduct(q t:ℝ)(l k:ℕ):ℝ:=
    ∏m∈range k,((1-t^(m+l+1))/(1-t^(m+1)))*((1-q*t^m)/(1-q*t^(m+l)))
theorem antisymmetric_return{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(l k:ℕ):
    subsetReturn (l+k) k q t (vacuum t)=minusculeProduct q t l k:=by
  rw [only_top_return,top_forward ht ht1,top_reverse hq hq1 ht ht1,minusculeProduct,prod_mul_distrib]
  have H:t^(chooseTri k)≠0:=pow_ne_zero _ ht.ne'
  field_simp [H] <;> ring
#print axioms top_forward
#print axioms top_reverse
#print axioms antisymmetric_return
end AdS5CFT4.Localization.MacdonaldLine
