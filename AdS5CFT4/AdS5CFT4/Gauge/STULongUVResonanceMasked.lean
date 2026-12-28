import AdS5CFT4.Gauge.STULongUVResonanceBasis
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Gauge.UVLimit
open scoped Topology
theorem uv_masked_log_finite(s p:ℂ)(y z R:ℝ→State15)(src:UVSources)
    {δ K G:ℝ}(dp:0<δ)(d1:δ≤1)(K0:0≤K)(G0:0≤G)
    (ZE:∀t,z t=uvBasisC s p 1 (y t))
    (J:∀t∈Ioo 0 δ,HasDerivAt z ((t⁻¹:ℝ) • (uvDiag (z t)+uvNil s p (z t))+t • R t) t)
    (SB:∀t∈Ioo 0 δ,‖uvSourceRead (y t)-src‖≤K*sqrt t)
    (RB:∀t∈Ioo 0 δ,‖R t‖≤G/sqrt t):
    ∃a:State15,∃C:ℝ,0≤C∧∀t∈Ioo 0 δ,
      ‖uvMaskC (z t)-Real.log t • uvLogNilC s p src-a‖≤C*sqrt t:=by
  let M:=uvMaskC.restrictScalars ℝ
  let L:=(uvLogNilC s p).restrictScalars ℝ
  let f(t:ℝ):State15:=M (z t)-Real.log t • L src
  let D(t:ℝ):State15:=(t⁻¹:ℝ) • L (uvSourceRead (y t)-src)+t • M (R t)
  have E(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt f (D t) t:=by
    have A:=M.hasFDerivAt.comp_hasDerivAt t (J t ht)
    have B:=(Real.hasDerivAt_log ht.1.ne').smul_const (L src)
    apply (A.sub B).congr_deriv
    rw [map_add,map_smul,map_smul]
    change (t⁻¹:ℝ) • uvMaskC (uvDiag (z t)+uvNil s p (z t))+t • M (R t)-(t⁻¹:ℝ) • L src=_
    rw [uv_mask_residue,ZE,uv_nil_log_source]
    change (t⁻¹:ℝ) • L (uvSourceRead (y t))+t • M (R t)-(t⁻¹:ℝ) • L src=_
    unfold D
    rw [map_sub,smul_sub]
    abel
  let C:=‖L‖*K+‖M‖*G
  have C0:0≤C:=by unfold C;positivity
  have DB(t:ℝ)(ht:t∈Ioo 0 δ):‖D t‖≤C/sqrt t:=by
    have P:‖(t⁻¹:ℝ) • L (uvSourceRead (y t)-src)‖≤‖L‖*K/sqrt t:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)]
      calc
        _ ≤ t⁻¹*(‖L‖*‖uvSourceRead (y t)-src‖):=mul_le_mul_of_nonneg_left (L.le_opNorm _) (inv_pos.mpr ht.1).le
        _ ≤ t⁻¹*(‖L‖*(K*sqrt t)):=mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (SB t ht) (norm_nonneg L)) (inv_pos.mpr ht.1).le
        _ = _:=by field_simp [ht.1.ne',(sqrt_pos.mpr ht.1).ne'];rw [sq_sqrt ht.1.le];ring
    have Q:‖(t:ℝ) • M (R t)‖≤‖M‖*G/sqrt t:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
      calc
        _ ≤ t*(‖M‖*‖R t‖):=mul_le_mul_of_nonneg_left (M.le_opNorm _) ht.1.le
        _ ≤ t*(‖M‖*(G/sqrt t)):=mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (RB t ht) (norm_nonneg M)) ht.1.le
        _ ≤ ‖M‖*(G/sqrt t):=mul_le_of_le_one_left (by positivity) (ht.2.trans_le d1).le
        _ = _:=by ring
    exact (norm_add_le _ _).trans ((add_le_add P Q).trans_eq (by unfold C;ring))
  obtain ⟨a,_,H⟩:=derivative_endpoint dp C0 E DB
  exact ⟨a,2*C,by positivity,H⟩
#print axioms uv_masked_log_finite
end AdS5CFT4.Gauge.STULongDual
