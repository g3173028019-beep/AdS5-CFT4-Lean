import AdS5CFT4.Localization.SchurGasExteriorOrthogonal
import AdS5CFT4.Localization.SchurGasMeasuredInsertion
/-! Actual finite rank antisymmetric Wilson/conjugate Schur line
pair in the full canonical circle gas, before any rank or Cardy
limit. Physical line-index localization is external. -/
noncomputable section
open Complex MeasureTheory Filter Finset
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas
variable {n:ℕ}

def exteriorPair(k:ℕ)(x:Fin n→ℝ):ℂ:=exterior k x*conj (exterior k x)
theorem exterior_norm_le(k:ℕ)(x:Fin n→ℝ):‖exterior k x‖≤n.choose k:=by
  unfold exterior
  apply (norm_sum_le _ _).trans
  simp only [norm_prod,show ∀x:ℝ,‖phase x‖=1 by intro x;unfold phase;exact norm_exp_ofReal_mul_I _,
    prod_const_one,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul, mul_one]
  exact le_rfl

theorem exteriorPair_bound(k:ℕ)(x:Fin n→ℝ):‖exteriorPair k x‖≤(n.choose k:ℝ)^2:=by
  unfold exteriorPair
  rw [norm_mul,Complex.norm_conj,pow_two]
  exact mul_le_mul (exterior_norm_le k x) (exterior_norm_le k x) (norm_nonneg _) (Nat.cast_nonneg _)

theorem exterior_continuous(k:ℕ):Continuous (exterior k : (Fin n→ℝ)→ℂ):=by
  unfold exterior
  apply continuous_finsetSum;intro S _
  apply continuous_finsetProd;intro i _
  unfold phase
  fun_prop

theorem exteriorPair_continuous(k:ℕ):Continuous (exteriorPair k : (Fin n→ℝ)→ℂ):=
  (exterior_continuous k).mul (Complex.continuous_conj.comp (exterior_continuous k))
theorem exterior_count_bound(a:Fin n→ℤ)(k:ℕ):exteriorCount a k≤n.choose k:=by
  unfold exteriorCount
  exact (card_le_card (filter_subset _ _)).trans_eq (by simp)

theorem exterior_pair_product(k:ℕ)(a:Fin n→ℤ)(x:Fin n→ℝ):
    exteriorPair k x*(slater a x*conj (slater a x))=
      (exterior k x*slater a x)*conj (exterior k x*slater a x):=by
  simp only [exteriorPair,map_mul];ring

theorem exterior_integrable(k:ℕ)(a:Fin n→ℤ):
    Integrable (fun x=>exteriorPair k x*(slater a x*conj (slater a x))) (angles n):=by
  simp_rw [exterior_pair_product,actual_exterior_shift,map_sum,sum_mul,mul_sum]
  exact integrable_finsetSum _ (fun S _=>integrable_finsetSum _ (fun T _=>mixed_i _ _))

theorem full_exterior_integral(n:ℕ)(k:ℕ)(r:ℝ)(R:0<r)(R1:r<1):
    (∫x,exteriorPair k x*density n r x ∂angles n)=
      (∑'a:Fin n→ℤ,occupation r a*exteriorCount a k:ℝ):=by
  apply measured_observation (exteriorPair k) (fun a=>(exteriorCount a k:ℝ)) r R R1
    (n.choose k:ℝ) ((n.choose k:ℝ)^2)
  · exact exteriorPair_bound k
  · exact exteriorPair_continuous k
  · intro a
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast exterior_count_bound a k⟩
  · exact exterior_integrable k
  · intro a A
    simp_rw [exterior_pair_product]
    push_cast
    exact exterior_norm A k

def exteriorRatio(n k:ℕ)(r:ℝ):ℂ:=
  (∫x,exteriorPair k x*density n r x ∂angles n)/
    (∫x,density n r x ∂angles n)
def exteriorMean(n k:ℕ)(r:ℝ):ℝ:=
  (∑'a:Fin n→ℤ,occupation r a*exteriorCount a k)/
    (∑'a:Fin n→ℤ,occupation r a)

theorem exterior_ratio(n k:ℕ)(r:ℝ)(R:0<r)(R1:r<1):
    exteriorRatio n k r=(exteriorMean n k r:ℂ):=by
  have H:=actual_canonical n R R1
  unfold canonical spectralCanonical at H
  rw [Complex.ofReal_div,Complex.ofReal_natCast] at H
  have N:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have J:(∫x,density n r x ∂angles n)=((∑'a:Fin n→ℤ,occupation r a:ℝ):ℂ) :=
    (div_left_inj₀ N).mp H
  rw [exteriorRatio,full_exterior_integral n k r R R1,J,exteriorMean,Complex.ofReal_div]

#print axioms full_exterior_integral
#print axioms exterior_ratio
end AdS5CFT4.Localization.SchurGas
