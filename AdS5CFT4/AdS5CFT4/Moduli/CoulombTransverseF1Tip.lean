import AdS5CFT4.Moduli.CoulombTransverseF1Physical
import AdS5CFT4.Moduli.D3FiniteCenterOptical
/-! Near one fixed localized D3 source, the moving straight probe
ansatz has an actual Lorentzian obstruction if its other endpoint
moves transversely to the segment. This does not exclude bent
worldsheet solutions or a different dynamical source background. -/
noncomputable section
namespace AdS5CFT4.Moduli.TransverseF1
open Real Set MeasureTheory Filter

theorem perp_scale(c:ℝ)(v d:D3Transverse):perp (c • v) d=c • perp v d:=by
  unfold perp
  rw [real_inner_smul_left,mul_div_assoc,smul_sub,smul_smul]

theorem moving_tip_obstruction {N:ℕ}(Np:0<N){h:ℝ}(h0:0≤h)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(Qp:∀j,0<Q j)(i:Fin N)
    {d:D3Transverse}(dn:d≠0)(vb:D3Transverse){s:ℝ}(sp:0<s)
    (reg:P i+s • d∉range P)(small:s^2≤Q i*‖perp vb d‖^2/‖d‖^4):
    -(gram (multiWarp h P Q (P i+s • d)) (velocity 0 vb s) d).det≤0:=by
  let H:=multiWarp h P Q (P i+s • d)
  have Hp:0<H:=multiWarp_positive Np h0 P Q Qp _ reg
  have dp:0<‖d‖:=norm_pos_iff.mpr dn
  have B:=UniformShell.true_source_lower h0 P Q Qp (P i+s • d) i
  rw [show P i+s • d-P i=s • d by abel,norm_smul,Real.norm_eq_abs,abs_of_pos sp,mul_pow] at B
  change Q i/(s^4*‖d‖^4)≤H at B
  have S:s^2*‖d‖^4≤Q i*‖perp vb d‖^2:=(le_div_iff₀ (pow_pos dp _)).mp small
  have M:1≤H*‖perp (velocity 0 vb s) d‖^2:=by
    rw [velocity,smul_zero,zero_add,perp_scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    calc
      _≤(Q i*‖perp vb d‖^2)/(s^2*‖d‖^4):=(le_div_iff₀ (by positivity)).mpr (by simpa using S)
      _=(Q i/(s^4*‖d‖^4))*(s^2*‖perp vb d‖^2):=by field_simp [sp.ne',dp.ne'] <;>ring
      _≤_:=mul_le_mul_of_nonneg_right B (by positivity)
  change -(gram H (velocity 0 vb s) d).det≤0
  rw [determinant_perp Hp _ d dn]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr M)

theorem actual_tip_interval {N:ℕ}(Np:0<N){h:ℝ}(h0:0≤h)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(Qp:∀j,0<Q j)(i:Fin N)
    {d:D3Transverse}(dn:d≠0)(vb:D3Transverse)(vn:perp vb d≠0):
    ∃ε:ℝ,0<ε ∧ ε≤1 ∧ ∀ᵐ s ∂volume.restrict (Ioo 0 ε),
      P i+s • d∉range P ∧ -(gram (multiWarp h P Q (P i+s • d)) (velocity 0 vb s) d).det≤0:=by
  let C:=Q i*‖perp vb d‖^2/‖d‖^4
  have Cp:0<C:=div_pos (mul_pos (Qp i) (sq_pos_of_pos (norm_pos_iff.mpr vn))) (pow_pos (norm_pos_iff.mpr dn) _)
  let e:=min 1 (sqrt C)
  have ep:0<e:=lt_min zero_lt_one (sqrt_pos.mpr Cp)
  have ab:P i≠P i+d:=by intro E;apply dn;exact add_left_cancel (show P i+d=P i+0 by simpa using E.symm)
  have R:∀ᵐ s:ℝ ∂volume,P i+s • d∉range P:=by
    filter_upwards [line_avoids_sources_ae P ab] with s hs
    simpa [AffineMap.lineMap_apply_module',add_comm] using hs
  refine ⟨e,ep,min_le_left _ _,?_⟩
  filter_upwards [ae_restrict_of_ae R,ae_restrict_mem measurableSet_Ioo (μ:=volume)] with s reg hs
  refine ⟨reg,moving_tip_obstruction Np h0 P Q Qp i dn vb hs.1 reg ?_⟩
  change s^2≤C
  rw [←sq_sqrt Cp.le]
  exact pow_le_pow_left₀ hs.1.le (hs.2.le.trans (min_le_right _ _)) 2

#print axioms moving_tip_obstruction
#print axioms actual_tip_interval
end AdS5CFT4.Moduli.TransverseF1
