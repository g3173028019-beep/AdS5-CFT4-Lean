import AdS5CFT4.Localization.DGWBorelTaylor
/-! The exact large-order coefficient of the finite-rank Borel kernel.
All lower translated-numerator powers are suppressed by their explicit
binomial ratios. This is a true fixed N estimate, not a fit at ranks 2,3. -/
noncomputable section
open Real Polynomial Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWRankPolynomial

def Cb(k a:ℕ):ℝ:=((k+a).choose a:ℝ)
theorem Cb_pos(k a:ℕ):0<Cb k a:=by unfold Cb;exact_mod_cast Nat.choose_pos (show a≤k+a by omega)
theorem Cb_step(k a:ℕ):Cb k a/Cb k (a+1)=(a+1:ℝ)/((k:ℝ)+a+1):=by
  have H:=congrArg (fun x:ℕ↦(x:ℝ)) (Nat.add_one_mul_choose_eq (k+a) a)
  push_cast at H
  rw [show k+a+1=k+(a+1) by omega] at H
  unfold Cb
  have A:((k+(a+1)).choose (a+1):ℝ)≠0:=(Cb_pos k (a+1)).ne'
  have B:(k:ℝ)+a+1≠0:=by positivity
  field_simp [A,B]
  linear_combination H

theorem choose_ratio_limit(a b:ℕ)(H:a≤b):
    Tendsto (fun k:ℕ↦Cb k a/Cb k b) atTop (𝓝 (if a=b then 1 else 0)):=by
  induction b with
  | zero=>
    have E:a=0:=by omega
    subst a
    simp only [if_true]
    convert tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop) using 1
    funext k;exact div_self (Cb_pos k 0).ne'
  | succ b ih=>
    by_cases E:a=b+1
    · subst a
      simp only [if_true]
      convert tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop) using 1
      funext k;exact div_self (Cb_pos k (b+1)).ne'
    · have L:a≤b:=by omega
      have I:=ih L
      have A:Tendsto (fun k:ℕ↦(k:ℝ)+b+1) atTop atTop:=
        tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_right _ (b:ℝ) tendsto_natCast_atTop_atTop)
      have D:Tendsto (fun k:ℕ↦(b+1:ℝ)/((k:ℝ)+b+1)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop A
      convert I.mul D using 1
      · funext k
        rw [←Cb_step]
        field_simp [(Cb_pos k b).ne',(Cb_pos k (b+1)).ne']
      · simp [E]
theorem Tcoeff_scaled {n:ℕ}(N:2≤n):
    Tendsto (fun k:ℕ↦TaylorCoeff n k/(((-1:ℝ)^k)*Cb k (2*n))) atTop (𝓝 ((Q n).eval (-1))) :=by
  have E(k:ℕ):TaylorCoeff n k/(((-1:ℝ)^k)*Cb k (2*n))=
      ∑i∈range (2*n),qshift n i*(Cb k (2*n-i)/Cb k (2*n)):=by
    unfold TaylorCoeff
    rw [mul_div_mul_left _ _ (pow_ne_zero k (by norm_num:(-1:ℝ)≠0)),sum_div]
    apply sum_congr rfl;intro i I
    unfold Cb;ring
  simp_rw [E]
  have A(i:ℕ)(I:i∈range (2*n)):Tendsto (fun k:ℕ↦qshift n i*(Cb k (2*n-i)/Cb k (2*n)))
      atTop (𝓝 (if i=0 then (Q n).eval (-1) else 0)):=by
    have H:2*n-i≤2*n:=Nat.sub_le _ _
    have T:2*n-i=2*n ↔ i=0:=by have:=Finset.mem_range.mp I;omega
    have L:=(choose_ratio_limit (2*n-i) (2*n) H).const_mul (qshift n i)
    by_cases J:i=0
    · subst i
      simpa [qshift,shifted_at_zero] using L
    · simpa [T,J] using L
  have S:=tendsto_finsetSum (range (2*n)) A
  simpa [show 0<2*n by omega] using S

theorem coefficient_ratio_nonzero {n:ℕ}(N:2≤n): (Q n).eval (-1)≠0:=(Q_at_minus_one_negative N).ne
#print axioms choose_ratio_limit
#print axioms Tcoeff_scaled
end AdS5CFT4.Localization.DGWRankPolynomial
