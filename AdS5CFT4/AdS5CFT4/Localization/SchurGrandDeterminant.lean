import AdS5CFT4.Localization.SchurGrandOccupancy
/-! The infinite grand determinant is the limit of the true
finite-mode measured coefficients. Use the actual previously
checked occupation limits and a uniform factorial envelope
summable across all ranks at every fixed real grand fugacity.
No interchange of divergent formal series. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurGrand
open SchurGas

def finiteSpec(n:ℕ)(r:ℝ)(s:Finset ℤ):ℝ:=
  finiteOccupation n (fun p:s=>lambda r (p:ℤ))

theorem finite_spec_actual(n:ℕ)(r:ℝ)(s:Finset ℤ):
    finiteSpec n r s=(∑a∈allowed n s,occupation r a)/n.factorial:=by
  classical
  unfold finiteSpec finiteOccupation
  have H:=subtype_sum n r s
  simp_rw [occWeight,←Complex.ofReal_prod] at H
  have E:(∑a:Fin n→s,if Function.Injective a then ∏i,lambda r (a i:ℤ) else 0)=
      ∑a∈allowed n s,occupation r a:=by
    have V:=congrArg Complex.re H
    simpa only [Complex.re_sum,apply_ite,Complex.ofReal_re,Complex.zero_re] using V
  convert congrArg (fun x:ℝ=>x/n.factorial) E using 1 <;>congr
  funext a;split_ifs <;>rfl

theorem finite_spec_limit(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Tendsto (finiteSpec n r) atTop (𝓝 (spectralCanonical n r)):=by
  simp_rw [show finiteSpec n r=(fun s=> (∑a∈allowed n s,occupation r a)/n.factorial) from funext (finite_spec_actual n r)]
  exact (occupation_limit n R R1).div_const _

theorem finite_spec_bound(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(s:Finset ℤ):
    0≤finiteSpec n r s ∧ finiteSpec n r s≤(total r)^n/n.factorial:=by
  rw [finite_spec_actual]
  exact ⟨div_nonneg (sum_nonneg (fun a _=>occupation_nonneg R _)) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (all_finite_bound n R R1 (allowed n s)) (Nat.cast_nonneg _)⟩

def grandGas(r κ:ℝ):ℝ:=∑'n:ℕ,spectralCanonical n r*κ^n

theorem actual_grand_limit{r:ℝ}(R:0<r)(R1:r<1)(κ:ℝ):
    Tendsto (fun s:Finset ℤ=>∏p∈s,(1+κ*lambda r p)) atTop (𝓝 (grandGas r κ)):=by
  have H:Tendsto (fun s:Finset ℤ=>∑'n:ℕ,finiteSpec n r s*κ^n) atTop (𝓝 (grandGas r κ)):=by
    unfold grandGas
    apply tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (total r*|κ|))
      (fun n=>(finite_spec_limit n R R1).mul_const (κ^n))
    filter_upwards with s
    intro n
    obtain ⟨A,B⟩:=finite_spec_bound n R R1 s
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg A,abs_pow,mul_pow]
    calc _≤((total r)^n/n.factorial)*|κ|^n:=mul_le_mul_of_nonneg_right B (pow_nonneg (abs_nonneg _) _)
         _=_:=by ring
  apply H.congr'
  filter_upwards with s
  simp_rw [finiteSpec]
  rw [finite_grand_product]
  exact Finset.prod_coe_sort s (fun p=>1+κ*lambda r p)

theorem actual_fredholm{r:ℝ}(R:0<r)(R1:r<1)(κ:ℝ):
    HasProd (fun p:ℤ=>1+κ*lambda r p) (grandGas r κ):=actual_grand_limit R R1 κ

theorem actual_grand_product{r:ℝ}(R:0<r)(R1:r<1)(κ:ℝ):
    (∏'p:ℤ,(1+κ*lambda r p))=grandGas r κ:=(actual_fredholm R R1 κ).tprod_eq

#print axioms finite_spec_actual
#print axioms actual_grand_product
end AdS5CFT4.Localization.SchurGrand
