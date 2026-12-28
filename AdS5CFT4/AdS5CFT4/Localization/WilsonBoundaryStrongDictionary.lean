import AdS5CFT4.Localization.WilsonBoundaryStrongPropagation
/-! Root selection in the strong-coupling boundary convention. -/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def chargeEnergy(g:ℝ)(a L:ℕ)(φ θ:ℝ):ℝ:= -(signedAmplitude g a L φ θ)/2

lemma rad_ratio: Tendsto (fun g:ℝ=>g/rad g) atTop (𝓝 (1/4)):=by
  have H:=tendsto_inv_atTop_zero.pow 2 |>.const_add (16:ℝ)
  have J: Tendsto (fun g:ℝ=>Real.sqrt (16+g⁻¹^2)) atTop (𝓝 4):=by
    have E:Real.sqrt (16:ℝ)=4:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(16:ℝ)),Real.sqrt_nonneg (16:ℝ)]
    simpa [Function.comp_def,E] using Real.continuous_sqrt.continuousAt.tendsto.comp (show Tendsto (fun g:ℝ=>16+g⁻¹^2) atTop (𝓝 16) by simpa using H)
  have T:=J.inv₀ (by norm_num:(4:ℝ)≠0)
  rw [←one_div] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  change (Real.sqrt (16+g⁻¹^2))⁻¹=g/rad g
  have E:Real.sqrt (16+g⁻¹^2)=rad g/g:=by
    rw [show 16+g⁻¹^2=(1+16*g^2)/g^2 by field_simp [G.ne'];ring,
      Real.sqrt_div (by positivity),Real.sqrt_sq G.le]
    rfl
  rw [E,inv_div]

lemma charge_one_read{φ:ℝ}(P:0<φ)(Q:φ<π)(g:ℝ)(L:ℕ)(θ:ℝ):
    chargeEnergy g 1 L φ θ=(Real.cos φ-Real.cos θ)*signedF g 1/rad g*prop g^(L+1):=by
  have S:Real.sin φ≠0:=(Real.sin_pos_of_pos_of_lt_pi P Q).ne'
  unfold chargeEnergy signedAmplitude
  norm_num
  field_simp [S,(rad_pos g).ne'] <;> ring

theorem actual_strong_single_charge{φ:ℝ}(P:0<φ)(Q:φ<π)(θ:ℝ)(L:ℝ→ℕ)
    (H:Tendsto (fun g:ℝ=>(L g:ℝ)/g^3) atTop (𝓝 0)):
    Tendsto (fun g:ℝ=>chargeEnergy g 1 (L g) φ θ*Real.exp ((L g:ℝ)/(2*g))/g) atTop
      (𝓝 (16/Real.exp 2*(Real.cos φ-Real.cos θ))):=by
  have U:=true_propagation 1 Nat.one_pos L H
  simp only [Nat.cast_one,div_one,one_mul] at U
  have T:=((first_charge_dressing.mul rad_ratio).mul U).const_mul (Real.cos φ-Real.cos θ)
  rw [show (Real.cos φ-Real.cos θ)*(64/Real.exp 2*(1/4)*1)=16/Real.exp 2*(Real.cos φ-Real.cos θ) by ring] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  rw [charge_one_read P Q g (L g) θ]
  field_simp [G.ne']
  <;> ring

/-! Root selection in the strong-coupling boundary convention. -/
lemma interior_root_branch{g a:ℝ}(G:0<g)(A:0<a):
    Complex.I*(↑(Real.sqrt (1+(a/(4*g))^2)-a/(4*g)):ℂ)=mirrorMinus g a 0 ∧
      ‖Complex.I*(↑(Real.sqrt (1+(a/(4*g))^2)-a/(4*g)):ℂ)‖<1:=by
  have D:=delta_pos G A
  have E:Real.sqrt (1+(delta g a)^2)-delta g a=(Y g a)⁻¹:=by
    rw [←one_div]
    apply (eq_div_iff (Y_pos G A).ne').mpr
    rw [Y_delta]
    nlinarith [Real.sq_sqrt (show 0≤1+(delta g a)^2 by positivity)]
  have V:Complex.I*(↑(Real.sqrt (1+(delta g a)^2)-delta g a):ℂ)=mirrorMinus g a 0:=by rw [E,←minus_zero]
  change Complex.I*(↑(Real.sqrt (1+(delta g a)^2)-delta g a):ℂ)=_ ∧ ‖Complex.I*(↑(Real.sqrt (1+(delta g a)^2)-delta g a):ℂ)‖<1
  rw [V]
  exact ⟨rfl,minus_norm_lt G A⟩

#print axioms actual_strong_single_charge
#print axioms interior_root_branch
end AdS5CFT4.Localization.BoundaryDressing
