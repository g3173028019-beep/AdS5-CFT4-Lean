import AdS5CFT4.Gauge.STULongParamUVRemainder
/-! Uniform polynomial bound in charge from the *actual*
UV energy inequality, a common analytic remainder, and
the measured value at a fixed cutoff. Crucial for exchanging
the parameter limit with the singular UV source limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter Finset AdS5CFT4.Gauge.FuchsTaylor
open scoped BigOperators Topology
theorem uv_energy_upper(z:State15):uvEnergy z≤15*‖z‖^2:=by
  unfold uvEnergy
  calc
    _ ≤ ∑i:Fin 15,‖z‖^2:=by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) _
    _ = _:=by simp
theorem uv_uniform_error_bound(ε t K:ℝ)(Λ S I0 B:End State15)(z y:State15)
    (ep:0≤ε)(tp:0≤t)(Kp:0≤K)(EK:ε*‖Λ‖≤1/120)
    (TK:t*(‖S‖*K*‖I0‖)≤1/120)(BB:‖B‖≤K)(YB:‖y‖≤‖I0‖*‖z‖):
    ‖(ε:ℂ) • Λ z+t • S (B y)‖≤(1/30:ℝ)*‖z‖:=by
  have N:‖(ε:ℂ) • Λ z‖≤(1/120:ℝ)*‖z‖:=by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ep]
    calc
      _ ≤ ε*(‖Λ‖*‖z‖):=mul_le_mul_of_nonneg_left (Λ.le_opNorm _) ep
      _ = ε*‖Λ‖*‖z‖:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right EK (norm_nonneg _)
  have P:‖(t:ℝ) • S (B y)‖≤(1/120:ℝ)*‖z‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg tp]
    calc
      _ ≤ t*(‖S‖*‖B y‖):=mul_le_mul_of_nonneg_left (S.le_opNorm _) tp
      _ ≤ t*(‖S‖*(‖B‖*‖y‖)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg S)) tp
      _ ≤ t*(‖S‖*(K*(‖I0‖*‖z‖))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul BB YB (norm_nonneg _) Kp) (norm_nonneg S)) tp
      _ = t*(‖S‖*K*‖I0‖)*‖z‖:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right TK (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add N P).trans (by nlinarith [norm_nonneg z]))
theorem uv_uniform_energy_norm{P:Type*} [TopologicalSpace P] [CompactSpace P]
    {z:P→ℝ→State15}{η:ℝ}(ηp:0<η)(ZC:Continuous (fun q=>z q (η/2)))
    (Mono:∀q: P,MonotoneOn (fun t=>t*uvEnergy (z q t)) (Ioo 0 η)):
    ∃C:ℝ,0<C∧∀q:P,∀t∈Ioo 0 (η/2),‖z q t‖≤C/sqrt t:=by
  let v0:C(P,State15):=⟨fun q=>z q (η/2),ZC⟩
  let B0:=η/2*15*‖v0‖^2
  have Bp:0≤B0:=by unfold B0;positivity
  refine ⟨sqrt B0+1,by positivity,?_⟩
  intro q t ht
  have T:t<η:=by linarith [ht.2]
  have PE:t*uvEnergy (z q t)≤η/2*uvEnergy (z q (η/2)):=
    Mono q ⟨ht.1,T⟩ ⟨by positivity,by linarith⟩ ht.2.le
  have B1:η/2*uvEnergy (z q (η/2))≤B0:=by
    have H:‖z q (η/2)‖≤‖v0‖:=ContinuousMap.norm_coe_le_norm v0 q
    calc
      _ ≤ η/2*(15*‖z q (η/2)‖^2):=mul_le_mul_of_nonneg_left (uv_energy_upper _) (by positivity)
      _ ≤ η/2*(15*‖v0‖^2):=by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) H 2) (by norm_num)) (by positivity)
      _ = _:=by unfold B0;ring
  have S0:(sqrt t*‖z q t‖)^2≤B0:=by rw [mul_pow,sq_sqrt ht.1.le];exact (mul_le_mul_of_nonneg_left (uv_energy_norm _) ht.1.le).trans (PE.trans B1)
  have F:sqrt t*‖z q t‖≤sqrt B0:=by
    nlinarith [sq_sqrt Bp,sqrt_nonneg B0,mul_nonneg (sqrt_nonneg t) (norm_nonneg (z q t))]
  apply (le_div_iff₀ (sqrt_pos.mpr ht.1)).mpr
  linarith
theorem uv_uniform_scaled_jet (s p e:ℂ)(y:ℝ→State15)(B:End State15)(t:ℝ)
    (J:HasDerivAt y ((t⁻¹:ℝ) • (uvLimitRHS s p (y t)+t • B (y t))) t):
    HasDerivAt (fun r=>uvBasisC s p e (y r)) ((t⁻¹:ℝ) • (uvDiag (uvBasisC s p e (y t))+(e • uvNilC s p (uvBasisC s p e (y t))+t • uvBasisC s p e (B (y t))))) t:=by
  let S:=uvBasisC s p e
  let R:=S.restrictScalars ℝ
  have F:=R.hasFDerivAt.comp_hasDerivAt t J
  apply F.congr_deriv
  rw [map_smul]
  congr 1
  change S (uvLimitRHS s p (y t)+t • B (y t))=_
  rw [map_add]
  have E:S (uvLimitRHS s p (y t))=uvDiag (S (y t))+e • uvNilC s p (S (y t)):=actual_uv_residue_basis s p e _
  rw [E]
  change (uvDiag (S (y t))+e • uvNilC s p (S (y t)))+R (t • B (y t))=_
  rw [map_smul];exact add_assoc _ _ _
theorem uniform_uv_power_bound {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (y:P→ℝ→State15)(B:ℝ→P→End State15)(S I0 Λ:End State15){ε K ρ:ℝ}
    (ep:0<ε)(Kp:0<K)(ρp:0<ρ)(EK:ε*‖Λ‖≤1/120)
    (Left:∀a:State15,I0 (S a)=a)
    (Y:∀t∈Ioo 0 ρ,Continuous (fun q=>y q t))
    (J:∀q t, t∈Ioo 0 ρ→HasDerivAt (fun r=>S (y q r)) ((t⁻¹:ℝ) • (uvDiag (S (y q t))+((ε:ℂ) • Λ (S (y q t))+t • S (B t q (y q t))))) t)
    (AB:∀q t,t∈Ioo 0 ρ→‖B t q‖≤K):
    ∃C δ:ℝ,0<C∧0<δ∧δ≤ρ∧∀q t,t∈Ioo 0 δ→‖y q t‖≤C/sqrt t:=by
  let z:=fun q t=>S (y q t)
  let Z:=fun q t=>(ε:ℂ) • Λ (z q t)+(t:ℝ) • S (B t q (y q t))
  let L:=‖S‖*K*‖I0‖
  let η:=min 1 (min ρ (1/(120*(L+1))))
  have L0:0≤L:=by unfold L;positivity
  have ηp:0<η:=lt_min one_pos (lt_min ρp (by positivity))
  have η1:η≤1:=min_le_left ..
  have ηρ:η≤ρ:=(min_le_right ..).trans (min_le_left ..)
  have H0 (t:ℝ)(ht:t∈Ioo 0 η):t∈Ioo (0:ℝ) ρ:=⟨ht.1,ht.2.trans_le ηρ⟩
  have EY (q:P)(t:ℝ):I0 (z q t)=y q t:=Left _
  have YB (q:P)(t:ℝ):‖y q t‖≤‖I0‖*‖z q t‖:=by rw [←EY q t];exact I0.le_opNorm _
  have D (q:P)(t:ℝ)(ht:t∈Ioo 0 η):HasDerivAt (z q) ((t⁻¹:ℝ) • (uvDiag (z q t)+Z q t)) t:=
    J q t (H0 t ht)
  have E (q:P)(t:ℝ)(ht:t∈Ioo 0 η):‖Z q t‖≤(1/30:ℝ)*‖z q t‖:=by
    have TK:t*L≤1/120:=by
      have H:t<1/(120*(L+1)):=ht.2.trans_le ((min_le_right ..).trans (min_le_right ..))
      have V:t*(120*(L+1))<1:=(lt_div_iff₀ (by positivity:0<120*(L+1))).mp H
      nlinarith [mul_nonneg ht.1.le L0]
    exact uv_uniform_error_bound ε t K Λ S I0 (B t q) (z q t) (y q t) ep.le ht.1.le Kp.le EK TK (AB q t (H0 t ht)) (YB q t)
  have Mono (q:P):MonotoneOn (fun t=>t*uvEnergy (z q t)) (Ioo 0 η):=
    actual_uv_growth_energy ηp (Z q) (D q) (E q)
  have t0:η/2∈Ioo (0:ℝ) ρ:=⟨by positivity,by linarith⟩
  obtain ⟨C,Cp,CB⟩:=uv_uniform_energy_norm (z:=z) ηp (S.continuous.comp (Y (η/2) t0)) Mono
  refine ⟨(‖I0‖+1)*C,η/2,by positivity,by positivity,by linarith,?_⟩
  intro q t ht
  calc
    _ ≤ ‖I0‖*‖z q t‖:=YB q t
    _ ≤ ‖I0‖*(C/sqrt t):=mul_le_mul_of_nonneg_left (CB q t ht) (norm_nonneg I0)
    _ ≤ _:=by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith [Cp]) (sqrt_nonneg t)
theorem actual_param_uv_uniform_bound{c:Fin 6→ℂ}(M:ParamMode c):
    ∃B:ℝ→C(ParamQ,End State15),∃K C δ:ℝ,0<K∧0<C∧0<δ∧δ≤1∧
      ∀q:ParamQ,∀t∈Ioo 0 δ,
        uvRankOperator (paramQ q) 1 2 4 t=uvRankOperator (paramQ q) 1 2 4 0+t • B t q∧
        ‖B t q‖≤K∧‖pModeUV M q t‖≤C/sqrt t:=by
  obtain ⟨B,K,ρ,Kp,ρp,AB⟩:=actual_param_uv_remainder
  let p:=I*4
  let d:=min 1 ρ
  have dp:0<d:=lt_min one_pos ρp
  have d1:d≤1:=min_le_left .. 
  have dρ:d≤ρ:=min_le_right ..
  have YY:∀t∈Ioo 0 d,Continuous (fun q=>pModeUV M q t):=by
    intro t ht;exact actual_param_uv_state_cont M ⟨ht.1,ht.2.trans_le d1⟩
  have JJ:∀q t,t∈Ioo 0 d→HasDerivAt (pModeUV M q)
      ((t⁻¹:ℝ) • (uvLimitRHS 2 p (pModeUV M q t)+t • B t q (pModeUV M q t))) t:=by
    intro q t ht
    have H:=actual_param_uv_state_ode M q ⟨ht.1,ht.2.trans_le d1⟩
    apply H.congr_deriv
    rw [(AB q t ht.1 (ht.2.trans_le dρ)).1]
    change (t⁻¹:ℝ) • (uvRankOperator (paramQ q) 1 2 4 0 (pModeUV M q t)+t • B t q (pModeUV M q t))=_
    have U0:uvRankOperator (paramQ q) 1 2 4 0 (pModeUV M q t)=uvLimitRHS 2 p (pModeUV M q t):=by
      simpa [p] using actual_uv_operator_zero (paramQ q) 1 (by norm_num:0<(2:ℂ).re) (by norm_num:(4:ℝ)≠0) (pModeUV M q t)
    rw [U0]
  let Λ:=uvNilC 2 p
  let ε:ℝ:=1/(120*(‖Λ‖+1))
  have ep:0<ε:=by unfold ε;positivity
  have e0:(ε:ℂ)≠0:=ofReal_ne_zero.mpr ep.ne'
  have EK:ε*‖Λ‖≤1/120:=by
    unfold ε
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num:0≤(1:ℝ))) (by positivity)).trans
    field_simp [show ‖Λ‖+1≠0 by positivity] <;>norm_num
  obtain ⟨C,δ,Cp,δp,δd,H⟩:=uniform_uv_power_bound (pModeUV M) (fun t q=>B t q)
    (uvBasisC 2 p (ε:ℂ)) (uvBasisInvC 2 p (ε:ℂ)) Λ ep Kp dp EK
    (uv_basis_left 2 p (ε:ℂ) e0) YY
    (fun q t ht=>uv_uniform_scaled_jet 2 p (ε:ℂ) (pModeUV M q) (B t q) t (JJ q t ht))
    (fun q t ht=>(AB q t ht.1 (ht.2.trans_le dρ)).2)
  exact ⟨B,K,C,δ,Kp,Cp,δp,δd.trans d1,fun q t ht=>⟨(AB q t ht.1 (ht.2.trans_le (δd.trans dρ))).1,(AB q t ht.1 (ht.2.trans_le (δd.trans dρ))).2,H q t ht⟩⟩
#print axioms actual_param_uv_uniform_bound
end AdS5CFT4.Gauge.STULongDual
