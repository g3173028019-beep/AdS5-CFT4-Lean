import AdS5CFT4.SUSY.CollinearCauchyStieltjesSeries
/-! Coefficient uniqueness from measured real Stieltjes values almost
everywhere, proved directly by a bounded-tail estimate at arbitrarily
small positive t. This avoids presupposing the analyticity of an
unsmeared CFT correlator or deconvolving finite noisy data. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Set Filter MeasureTheory
open scoped Topology Classical

lemma actual_bounded_tail(d:ℕ→ℝ)(M:ℝ)(M0:0≤M)(B:∀n,‖d n‖≤M)(n:ℕ)(t:ℝ)(T:t∈Ioo (0:ℝ) 1)
    (H:HasSum (fun k:ℕ=>t^k*d (k+n)) 0):
    ‖d n‖≤M*t/(1-t):=by
  have F:HasSum (fun k:ℕ=>t^(k+1)*d (k+1+n)) (-d n):=by
    simpa using (hasSum_nat_add_iff' 1).mpr H
  have N:‖t‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos T.1] using T.2
  have A:HasSum (fun k:ℕ=>t^(k+1)*M) (M*t/(1-t)):=by
    have W:HasSum (fun k:ℕ=>t^k) ((1-t)⁻¹):=hasSum_geometric_of_norm_lt_one N
    convert (W.mul_left (M*t)) using 1
    · funext k;rw [pow_succ];ring
    · ring
  have L(k:ℕ):‖t^(k+1)*d (k+1+n)‖≤t^(k+1)*M:=by
    rw [norm_mul,norm_pow,Real.norm_of_nonneg T.1.le]
    exact mul_le_mul_of_nonneg_left (B _) (pow_nonneg T.1.le _)
  have S:Summable (fun k=>‖t^(k+1)*d (k+1+n)‖):=A.summable.of_nonneg_of_le (fun _=>norm_nonneg _) L
  calc
    ‖d n‖=‖∑'k:ℕ,t^(k+1)*d (k+1+n)‖:=by rw [F.tsum_eq,norm_neg]
    _≤∑'k:ℕ,‖t^(k+1)*d (k+1+n)‖:=norm_tsum_le_tsum_norm S
    _≤∑'k:ℕ,t^(k+1)*M:=S.tsum_le_tsum L A.summable
    _=M*t/(1-t):=A.tsum_eq

theorem actual_bounded_series_ae_unique(d:ℕ→ℝ)(M:ℝ)(M0:0≤M)(B:∀n,‖d n‖≤M)
    (H:∀ᵐ t ∂unitMeasure,HasSum (fun k:ℕ=>t^k*d k) 0):∀n,d n=0:=by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    by_contra N
    have P:0<‖d n‖:=norm_pos_iff.mpr N
    let δ:=min (1/2:ℝ) (‖d n‖/(2*(M+1)))
    have D:0<δ:=lt_min (by norm_num) (div_pos P (by positivity))
    have D1:δ≤1/2:=min_le_left _ _
    have DN:δ≤‖d n‖/(2*(M+1)):=min_le_right _ _
    let ν:Measure ℝ:=volume.restrict (Ioo 0 δ)
    have L:(Ioo 0 δ)⊆Ioo (0:ℝ) 1:=fun t ht=>⟨ht.1,ht.2.trans_le (D1.trans (by norm_num))⟩
    have F:∀ᵐ t ∂ν,HasSum (fun k:ℕ=>t^k*d k) 0:=ae_restrict_of_ae_restrict_of_subset L H
    have U:ν≠0:=by
      unfold ν
      rw [ne_eq,Measure.restrict_eq_zero,Real.volume_Ioo,sub_zero,ENNReal.ofReal_eq_zero]
      exact not_le.mpr D
    letI:NeBot (ae ν):=ae_neBot.mpr U
    obtain ⟨t,ht,hF⟩:=((ae_restrict_mem measurableSet_Ioo).and F).exists
    have T:t∈Ioo (0:ℝ) 1:=L ht
    have Z:(∑k∈Finset.range n,t^k*d k)=0:=Finset.sum_eq_zero (fun k hk=>by rw [ih k (Finset.mem_range.mp hk),mul_zero])
    have Q:HasSum (fun k:ℕ=>t^(k+n)*d (k+n)) 0:=by
      simpa [Z] using (hasSum_nat_add_iff' n).mpr hF
    have K:HasSum (fun k:ℕ=>t^k*d (k+n)) 0:=by
      apply (hasSum_mul_left_iff (pow_ne_zero n T.1.ne')).mp
      convert Q using 1
      · funext k;rw [pow_add];ring
      · ring
    have E:=actual_bounded_tail d M M0 B n t T K
    have E1:= (le_div_iff₀ (sub_pos.mpr T.2)).mp E
    have U1:t<1/2:=ht.2.trans_le D1
    have U2:t<‖d n‖/(2*(M+1)):=ht.2.trans_le DN
    have U3:= (lt_div_iff₀ (by positivity:0<2*(M+1))).mp U2
    nlinarith [mul_nonneg M0 T.1.le,mul_pos P (sub_pos.mpr U1)]

theorem actual_stieltjes_power_inverse{c:ℝ}{w v:ℝ→ℝ}(Q:ComplexSpin.LogEndpointInput c w)(R:ComplexSpin.LogEndpointInput c v)
    (E:stieltjes c w=ᵐ[unitMeasure]stieltjes c v):∀n,powerMass c w n=powerMass c v n:=by
  let d:ℕ→ℝ:=fun n=>powerMass c w n-powerMass c v n
  let M:ℝ:=(∫r,w r ∂CrossedDO.endpointMeasure c)+(∫r,v r ∂CrossedDO.endpointMeasure c)
  have Q0:0≤∫r,w r ∂CrossedDO.endpointMeasure c:=integral_nonneg_of_ae Q.positive
  have R0:0≤∫r,v r ∂CrossedDO.endpointMeasure c:=integral_nonneg_of_ae R.positive
  have M0:0≤M:=add_nonneg Q0 R0
  have B(n:ℕ):‖d n‖≤M:=by
    dsimp only [d,M]
    exact (norm_sub_le _ _).trans (by
      rw [Real.norm_of_nonneg (actual_powerMass_nonneg Q n),Real.norm_of_nonneg (actual_powerMass_nonneg R n)]
      exact add_le_add (actual_powerMass_upper Q n) (actual_powerMass_upper R n))
  have H:∀ᵐ t ∂unitMeasure,HasSum (fun k:ℕ=>t^k*d k) 0:=by
    filter_upwards [E,ae_restrict_mem measurableSet_Ioo] with t ht T
    have F:HasSum (fun k:ℕ=>t^k*powerMass c w k-t^k*powerMass c v k) (stieltjes c w t-stieltjes c v t):=
      (actual_stieltjesCell_series Q t T).sub (actual_stieltjesCell_series R t T)
    simpa [d,mul_sub,ht] using F
  intro n
  exact sub_eq_zero.mp (actual_bounded_series_ae_unique d M M0 B H n)

#print axioms actual_bounded_series_ae_unique
#print axioms actual_stieltjes_power_inverse
end AdS5CFT4.SUSY.CollinearCauchy
