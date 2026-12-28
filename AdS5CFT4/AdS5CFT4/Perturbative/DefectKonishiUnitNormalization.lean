import AdS5CFT4.Perturbative.DefectKonishiNormalizedJet

/-! Bind the finite flux contribution in the normalized source (17)
directly to the *raw* independently computed DRED tadpole and the
unit-bulk-two-point counterterm Z given immediately before (17) in
arXiv:1704.07386v2, p.3:
δZ=(g² Δ1/2)[1/ε+1+γ_E+logπ].
The evaluation of this bulk two-point counterterm is source input;
the regulator cancellation and finite digamma/log constants are proved. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectKonishi
open Complex

def counterUnit(k:ℕ)(x eps z:ℝ):ℂ :=
  6*(x:ℂ)*((eps:ℂ)⁻¹+1+(Real.eulerMascheroniConstant:ℂ)+
    (Real.log Real.pi:ℂ))*treeK k z

theorem real_log4pi:Real.log (4*Real.pi)=2*Real.log 2+Real.log Real.pi:=by
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  norm_num

theorem unit_finite_source(k:ℕ)(hk:2≤k)(x eps z:ℝ)(he:eps≠0)(hz:z≠0):
    rawTadpole k x eps z+counterUnit k x eps z=
      (x:ℂ)*(4+fluxCoef k-12*(Real.log z:ℂ))*treeK k z:=by
  rw [actual_rawTadpole k hk x eps z hz]
  unfold counterUnit regulator fluxCoef schemeConstant
  rw [real_log4pi]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr he] <;> ring

theorem source_unit_normalization(k:ℕ)(hk:2≤k)(x eps:ℝ)(he:eps≠0)
    (v:Fin 6→ℝ)(C:cyclic v)(Q:∀i,raising v i=0)(P:0<v 0):
    normalizedJet k x v=treeCoefficient k*
      (1+(rawTadpole k x eps 1+counterUnit k x eps 1)/treeK k 1):=by
  rw [unit_finite_source k hk x eps 1 he (by norm_num),Real.log_one,Complex.ofReal_zero,
    mul_zero,sub_zero,mul_div_cancel_right₀ _ (treeK_nonzero k hk 1 (by norm_num))]
  unfold normalizedJet
  rw [normalized_mps_exact k v C Q P,normalized_amps_exact k v C Q P]
  ring

#print axioms unit_finite_source
#print axioms source_unit_normalization
end AdS5CFT4.Perturbative.DefectKonishi
