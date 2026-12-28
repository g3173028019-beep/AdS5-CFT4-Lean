import AdS5CFT4.Perturbative.SU2BMNScaledAngle

/-! Same physical trace length J+2 for two sphere impurities.
The first momentum correction uses the complete moving BES phase,
not a fixed-argument limit or a bare BDS truncation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem sphere_bmn_scale_identity{ell:ℝ}(E:0<ell)(J:ℕ):
    sphereBMNg ell J*ell=J:=by
  unfold sphereBMNg
  field_simp [E.ne']

theorem actual_sphere_BMN_P_first{ell K:ℝ}{n:ℕ}{P:ℕ→ℝ}(E:0<ell)(N:0<n)
    (B:∀ᶠ J in atTop,sphereBMNRoot ell J n K (P J)):
    Tendsto (fun J:ℕ=>(J:ℝ)*(P J-sphereBMNP ell n)) atTop
      (𝓝 (-sphereBMNP ell n*bmnEnergy (sphereBMNP ell n))):=by
  let g:=sphereBMNg ell
  let p:=sphereBMNP ell n
  have PL:=actual_sphere_BMN_P_limit E B
  have G:=sphereBMNg_top E
  have p0:0<p:=by unfold p sphereBMNP;positivity
  have T:=(actual_moving_SU2_BMN_phase G PL p0).sub (PL.const_mul 2)
  change Tendsto _ atTop (𝓝 (p*(2-bmnEnergy p)-2*p)) at T
  rw [show p*(2-bmnEnergy p)-2*p= -p*bmnEnergy p by ring] at T
  apply T.congr'
  filter_upwards [B,eventually_gt_atTop (0:ℕ)] with J H J0
  have HG:g J*ell=(J:ℝ):=sphere_bmn_scale_identity E J
  have HP:ell*p=2*Real.pi*(n:ℝ):=by unfold p sphereBMNP;field_simp [E.ne']
  have Q:ell*(P J-p)=scatteringAngle (g J) (P J/g J)-2*(P J/g J):=by
    have Z:=sphereBMN_count_exact E J0 H
    change ell*P J+2*(P J/g J)-scatteringAngle (g J) (P J/g J)=2*Real.pi*(n:ℝ) at Z
    linarith
  have gp:0<g J:=div_pos (Nat.cast_pos.mpr J0) E
  change g J*scatteringAngle (g J) (P J/g J)-2*P J=(J:ℝ)*(P J-p)
  rw [←HG,mul_assoc,Q]
  field_simp [gp.ne'] <;> ring

#print axioms actual_sphere_BMN_P_first
end AdS5CFT4.Perturbative.BetheFiniteG
