import AdS5CFT4.Perturbative.SL2GeneralFinitePhysical

/-! Exact total momentum of every actual finite-g solution in the chosen grid,
and actual cyclic projection. Existence of a finite-g all-root branch is
not assumed or concluded by this readout. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Filter Finset BES MagnonRep BetheFiniteG Complex
open scoped Topology

theorem finite_grid_momentum {n L:ℕ}(HL:2≤L)(k:Fin n→Fin (L-1))(g:ℝ)(r:Fin n→ℝ)
    (H:∀i,logMap L (g,r) i=General.target (General.gridOffset k) i):
    ∑i,momentum (r i)=2*π*((n:ℝ)-(General.gridCharge k:ℝ)/(L:ℝ)):=by
  have S:(L:ℝ)*(∑i,Real.arctan (2*r i))=π*((General.gridCharge k:ℝ)-(L:ℝ)*n/2):=by
    rw [←log_sum (L:=L) g r]
    simp_rw [H]
    rw [General.grid_target_sum]
  have L0:(L:ℝ)≠0:=by exact_mod_cast (show L≠0 by omega)
  have B:(∑i,Real.arctan (2*r i))=π*((General.gridCharge k:ℝ)/(L:ℝ)-n/2):=by
    apply mul_left_cancel₀ L0
    rw [S]
    field_simp [L0] <;>ring
  unfold momentum
  rw [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,B]
  ring

theorem actual_finite_cyclic_iff {n L:ℕ}(HL:2≤L)(k:Fin n→Fin (L-1))(g:ℝ)(r:Fin n→ℝ)
    (H:∀i,logMap L (g,r) i=General.target (General.gridOffset k) i):
    (∏i,MagnonRep.phase (momentum (r i)))=1↔L∣General.gridCharge k:=by
  unfold MagnonRep.phase
  rw [←Complex.exp_sum]
  have E:(∑i:Fin n,(momentum (r i):ℂ)*I)=((∑i:Fin n,momentum (r i):ℝ):ℂ)*I:=by
    push_cast
    rw [sum_mul]
  rw [E,finite_grid_momentum HL k g r H]
  have Z:((2*π*((n:ℝ)-(General.gridCharge k:ℝ)/(L:ℝ)):ℝ):ℂ)*I=
      (n:ℂ)*(2*π*I)-(2*π*I*(General.gridCharge k:ℂ)/(L:ℂ)):=by push_cast;ring
  rw [Z,Complex.exp_sub,Complex.exp_natCast_mul,Complex.exp_two_pi_mul_I,one_pow,one_div,inv_eq_one]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (show L≠0 by omega)

#print axioms finite_grid_momentum
#print axioms actual_finite_cyclic_iff
end AdS5CFT4.Perturbative.SL2.Finite
