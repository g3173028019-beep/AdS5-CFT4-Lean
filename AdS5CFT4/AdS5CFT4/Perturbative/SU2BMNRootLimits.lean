import AdS5CFT4.Perturbative.SU2BMNScaledRoots

/-! Leading actual SU2 BMN root limit from the physical J+2 count.
All compact-chart roots share the same limit; uniqueness at all
coupling in this growing chart is neither assumed nor required. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def sphereBMNP(ell:ℝ)(n:ℕ):ℝ:=2*Real.pi*(n:ℝ)/ell

theorem sphereBMN_count_exact{ell K P:ℝ}{J n:ℕ}(E:0<ell)(J0:0<J)
    (H:sphereBMNRoot ell J n K P):
    ell*P+2*(P/sphereBMNg ell J)-scatteringAngle (sphereBMNg ell J) (P/sphereBMNg ell J)=2*Real.pi*(n:ℝ):=by
  have N:(J:ℝ)≠0:=by exact_mod_cast J0.ne'
  have A:(J:ℝ)*(P/sphereBMNg ell J)=ell*P:=by
    unfold sphereBMNg
    field_simp [E.ne',N]
  have B:=H.2.1
  unfold count at B
  push_cast at B
  linarith

theorem actual_sphere_BMN_P_limit{ell K:ℝ}{n:ℕ}{P:ℕ→ℝ}(E:0<ell)
    (B:∀ᶠ J in atTop,sphereBMNRoot ell J n K (P J)):
    Tendsto P atTop (𝓝 (sphereBMNP ell n)):=by
  let g:=sphereBMNg ell
  have G:Tendsto g atTop atTop:=sphereBMNg_top E
  have JG:∀ᶠ J in atTop,0<g J∧K≤g J:=G (show ∀ᶠ x:ℝ in atTop,0<x∧K≤x from
    (eventually_gt_atTop 0).and (eventually_ge_atTop K))
  have T0:Tendsto (fun J=>P J/g J) atTop (𝓝 0):=by
    have U:Tendsto (fun J=>K/g J) atTop (𝓝 0):=by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using ((tendsto_inv_atTop_zero).comp G).const_mul K
    apply squeeze_zero' _ _ U
    · filter_upwards [B,JG] with J H A
      exact div_nonneg H.1.1.le A.1.le
    · filter_upwards [B,JG] with J H A
      exact div_le_div_of_nonneg_right H.1.2 A.1.le
  have S:Tendsto (fun J=>scatteringAngle (g J) (P J/g J)) atTop (𝓝 0):=by
    let C:=2*K+2*bmnPhaseCap K
    apply squeeze_zero_norm' _ (show Tendsto (fun J=>C/g J) atTop (𝓝 0) by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using ((tendsto_inv_atTop_zero).comp G).const_mul C)
    filter_upwards [B,JG] with J H A
    rw [Real.norm_eq_abs]
    exact scaled_SU2_angle_bound A.1 A.2 (by rw [abs_of_pos H.1.1];exact H.1.2)
  have T: Tendsto (fun J=>(2*Real.pi*(n:ℝ)-2*(P J/g J)+scatteringAngle (g J) (P J/g J))/ell)
    atTop (𝓝 (sphereBMNP ell n)):=by
    unfold sphereBMNP
    simpa only [mul_zero,sub_zero,add_zero] using
      (((T0.const_mul 2).const_sub (2*Real.pi*(n:ℝ))).add S).div_const ell
  apply T.congr'
  filter_upwards [B,eventually_gt_atTop (0:ℕ)] with J H J0
  apply (div_eq_iff E.ne').mpr
  linarith [sphereBMN_count_exact E J0 H]

#print axioms actual_sphere_BMN_P_limit
end AdS5CFT4.Perturbative.BetheFiniteG
