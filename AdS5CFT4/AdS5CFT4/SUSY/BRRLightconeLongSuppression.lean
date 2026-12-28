import AdS5CFT4.SUSY.LightconePhysicalModes
/-! The actual BRR long scalar sum has shifted ordinary block dimensions
Δ+4 and physical long threshold Δ>ℓ+2. Thus every nonzero crossed radial
cell has right exponent at least 3. Interior positivity gives a uniform
cubic bound at fixed first cross ratio; division by y² still tends to zero. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

lemma actual_right_ratio{ι:Type*}(d:ι→Mode)(x y b:ℝ)(Y:y∈UnitOpen)(B:b∈UnitOpen)(i:ι):
    lcCell d x y i=(rho y/rho b)^(d i).right*lcCell d x b i:=by
  have R:0<rho b:=radial_pos B.1 B.2
  have P:0≤rho y/rho b:=div_nonneg (radial_pos Y.1 Y.2).le R.le
  have E:rho y=(rho y/rho b)*rho b:=by field_simp [R.ne']
  unfold lcCell
  conv_lhs=>rw [E,mul_rpow P R.le]
  ring

lemma actual_right_comparison{ι:Type*}(d:ι→Mode)(P:Positive d)(S:InteriorSummable d)
    (κ:ℝ)(K:∀i,(d i).weight≠0→κ≤(d i).right)
    (x y b:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(B:b∈UnitOpen)(YB:y≤b):
    lcSum d x y≤(rho y/rho b)^κ*lcSum d x b:=by
  have R:0<rho y/rho b:=div_pos (radial_pos Y.1 Y.2) (radial_pos B.1 B.2)
  have Q:rho y/rho b≤1:=(div_le_one (radial_pos B.1 B.2)).mpr (radial_mono Y B YB)
  unfold lcSum
  rw [←tsum_mul_left]
  apply (S x X y Y).tsum_le_tsum _ ((S x X b B).mul_left _)
  intro i
  by_cases Z:(d i).weight=0
  · simp [lcCell,Z]
  rw [actual_right_ratio d x y b Y B]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge R Q (K i Z)) (lcCell_nonneg d P x b X B i)

/-- The dimension here is that of the shifted ordinary conformal block. -/
def ShiftedLong{ι:Type*}(d:ι→PrimaryDatum):Prop:=∀i,((d i).spin:ℝ)+6<(d i).dim

theorem actual_BRR_small_long{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (W:ShiftedLong d)(x:ℝ)(X:x∈UnitOpen):
    Tendsto (fun y:ℝ=>lcSum (allModes d) x y/y^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have B:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have R:0<rho (1/2):=radial_pos B.1 B.2
  have Q:0≤lcSum (allModes d) x (1/2):=tsum_nonneg (lcCell_nonneg _ (physical_modes_positive d) x _ X B)
  have K:∀p,(allModes d p).weight≠0→(3:ℝ)≤(allModes d p).right:=by
    intro p N
    have A:=(actual_mode_twist (d p.1) p.2 N).2
    change (3:ℝ)≤(primaryMode (d p.1) p.2).right
    linarith [W p.1]
  let C:ℝ:=lcSum (allModes d) x (1/2)/(rho (1/2))^3
  have T:Tendsto (fun y:ℝ=>C*y) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have Y:Tendsto (fun y:ℝ=>y) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using Y.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with y hy
    exact div_nonneg (tsum_nonneg (lcCell_nonneg _ (physical_modes_positive d) x y X hy)) (sq_nonneg y)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with y hy
    have Y:y∈UnitOpen:=⟨hy.1,hy.2.trans (by norm_num)⟩
    have E:=actual_right_comparison (allModes d) (physical_modes_positive d) S 3 K x y (1/2) X Y B hy.2.le
    rw [show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast] at E
    have F:(rho y/rho (1/2))^3≤(y/rho (1/2))^3:=by
      exact pow_le_pow_left₀ (div_nonneg (radial_pos Y.1 Y.2).le R.le)
        (div_le_div_of_nonneg_right (radial_le_source Y) R.le) _
    have J:=E.trans (mul_le_mul_of_nonneg_right F Q)
    apply (div_le_iff₀ (sq_pos_of_pos hy.1)).mpr
    calc
      _≤(y/rho (1/2))^3*lcSum (allModes d) x (1/2):=J
      _=C*y*y^2:=by dsimp [C];field_simp [R.ne'] <;> ring

#print axioms actual_right_comparison
#print axioms actual_BRR_small_long
end AdS5CFT4.SUSY.PositiveLightcone
