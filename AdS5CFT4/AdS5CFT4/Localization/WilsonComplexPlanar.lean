import AdS5CFT4.Localization.WilsonNearestFiniteRoot
/-! Literal normalized associated Laguerre in the complex coupling
plane and genuine complex dominated limit to Bessel's entire series.
No extrapolation from positive real data. -/
noncomputable section
open Complex Filter Finset Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

def cScaled(n:ℕ)(z:ℂ):ℂ:=value n (z/((n:ℂ)+1))/((n:ℂ)+1)

def cRankTerm(N k:ℕ)(z:ℂ):ℂ:=(N.choose (k+1):ℂ)*(1/(N:ℂ))^(k+1)*z^k/(k.factorial:ℂ)
def cBessel(z:ℂ):ℂ:=∑'k:ℕ,z^k/((k.factorial:ℂ)*(k+1).factorial)

theorem cScaled_real(n:ℕ)(u:ℝ):cScaled n (u:ℂ)=(scaledPolynomial (n+1) u:ℂ):=by
  unfold cScaled scaledPolynomial
  have E:(u:ℂ)/((n:ℂ)+1)=((u/((n:ℝ)+1):ℝ):ℂ):=by push_cast;rfl
  rw [E,value_real,eval_associated]
  push_cast
  rfl

theorem cScaled_series(n:ℕ)(z:ℂ):cScaled n z=∑'k:ℕ,cRankTerm (n+1) k z:=by
  have E:(∑'k:ℕ,cRankTerm (n+1) k z)=∑k∈range (n+1),cRankTerm (n+1) k z:=by
    apply tsum_eq_sum
    intro k K
    simp only [mem_range,not_lt] at K
    simp [cRankTerm,Nat.choose_eq_zero_of_lt (by omega:n+1<k+1)]
  rw [E]
  unfold cScaled value cp poly GapRank.AP
  simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,sum_div,Complex.ofReal_natCast,Complex.ofReal_div,
    Complex.ofReal_one]
  push_cast
  apply sum_congr rfl
  intro k K
  unfold cRankTerm
  push_cast
  rw [pow_succ,div_pow]
  ring

lemma cRankTerm_bound(N k:ℕ)(z:ℂ)(N0:0<N):‖cRankTerm N k z‖ ≤ ‖z‖^k/k.factorial:=by
  unfold cRankTerm
  rw [norm_div,norm_mul,norm_mul,norm_natCast,norm_pow,norm_div,norm_one,norm_natCast,norm_pow,norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa using mul_le_mul_of_nonneg_right (rank_factor_bound N k N0) (pow_nonneg (norm_nonneg z) k)

lemma cRankTerm_limit(k:ℕ)(z:ℂ):
    Tendsto (fun N:ℕ=>cRankTerm N k z) atTop (𝓝 (z^k/((k.factorial:ℂ)*(k+1).factorial))):=by
  have H:Tendsto (fun N:ℕ=>(planarRankTerm N k 1:ℂ)) atTop
      (𝓝 ((1^k/((k.factorial:ℝ)*(k+1).factorial):ℝ):ℂ)):=
    (Complex.continuous_ofReal.tendsto _).comp (planarRankTerm_tendsto k 1)
  have T:=H.mul_const (z^k)
  have E(N:ℕ):((planarRankTerm N k 1:ℝ):ℂ)*z^k=cRankTerm N k z:=by
    unfold planarRankTerm cRankTerm
    push_cast
    simp only [one_pow,mul_one]
    ring
  have J:((1^k/((k.factorial:ℝ)*(k+1).factorial):ℝ):ℂ)*z^k=
      z^k/((k.factorial:ℂ)*(k+1).factorial):=by push_cast;simp;ring
  rw [J] at T
  exact T.congr E

theorem actual_complex_limit(z:ℂ):Tendsto (fun n:ℕ=>cScaled n z) atTop (𝓝 (cBessel z)):=by
  simp_rw [cScaled_series,cBessel]
  apply tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial ‖z‖)
    (fun k=>(cRankTerm_limit k z).comp (tendsto_add_atTop_nat 1))
  exact Filter.Eventually.of_forall fun n k=>cRankTerm_bound (n+1) k z (by omega)

lemma cBessel_real(u:ℝ):cBessel (u:ℂ)=(besselRatio u:ℂ):=by
  unfold cBessel besselRatio
  calc
    _ = ∑'k:ℕ,((u^k/((k.factorial:ℝ)*(k+1).factorial):ℝ):ℂ) := by
      apply tsum_congr
      intro k
      push_cast <;> rfl
    _ = _ := by rw [Complex.ofReal_tsum]

#print axioms actual_complex_limit
#print axioms cBessel_real
end AdS5CFT4.Localization.WilsonZeros
