import AdS5CFT4.SUSY.LightconeWaveLowTwist
import AdS5CFT4.SUSY.BRRLightconeLongSuppression
/-! The spin-uniform wave comparison transported through the actual
physical positive primary expansion, including the original DO
normalization. The comparison is of whole original primary blocks,
not merely a low-left-exponent descendant mask. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing MarginalSpin Blocks
open scoped Topology Classical

lemma primaryBlock_nonneg(d:PrimaryDatum)(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):0≤primaryBlock d x y:=
  tsum_nonneg (lcCell_nonneg _ (primary_mode_nonneg d) x y X Y)

def lcLowHalf(d:PrimaryDatum):ℝ:=(d.dim-(d.spin:ℝ)-2)/2

lemma actual_primary_low_wave_read(d:PrimaryDatum)(W:(d.spin:ℝ)+6<d.dim)(R:DOBlockRead d):
    ∃c:ℝ,0≤c ∧ ∀x∈UnitOpen,∀y∈UnitOpen,x≠y→
      primaryBlock d x y=c*lcRealWave (lcLowHalf d) (lcLowHalf d+(d.spin+1:ℕ)) x y:=by
  obtain ⟨c,C⟩:=R
  let h:=lcLowHalf d
  let g:=h+(d.spin+1:ℕ)
  have H:0<h:=by dsimp [h,lcLowHalf];linarith
  have G:0<g:=by dsimp [g];positivity
  have Lc:(h:ℂ)=low (d.dim:ℂ) (d.spin:ℂ):=by simp [h,lcLowHalf,low]
  have Gc:(g:ℂ)=high (d.dim:ℂ) (d.spin:ℂ):=by
    dsimp [g,h,lcLowHalf,high]
    push_cast
    ring
  have E(x:ℝ)(X:x∈UnitOpen)(y:ℝ)(Y:y∈UnitOpen)(N:x≠y):
      primaryBlock d x y=c.re*lcRealWave h g x y:=by
    have T:=C x X y Y N
    unfold dolanOsborn at T
    rw [←Lc,←Gc,←actual_lc_wave h g x y H G X Y N] at T
    have P:=congrArg Complex.re T
    simpa [Complex.mul_re] using P
  refine ⟨c.re,?_,fun x X y Y N=>E x X y Y N⟩
  have X:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have Y:(3/4:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have L:=actual_lc_wave_lower h (1/2) (3/4) d.spin H X Y le_rfl le_rfl
  have P:0<lcRealWave h g (1/2) (3/4):=
    (mul_pos (mul_pos (by norm_num) (rpow_pos_of_pos X.1 _)) (actual_lc_seed_pos g _ G Y)).trans_le L
  have U:=primaryBlock_nonneg d (1/2) (3/4) X Y
  rw [E (1/2) X (3/4) Y (by norm_num)] at U
  exact nonneg_of_mul_nonneg_left U P

theorem actual_BRR_low_primary_compare(d:PrimaryDatum)(W:(d.spin:ℝ)+6<d.dim)(R:DOBlockRead d)
    (κ:ℝ)(K:(d.dim-(d.spin:ℝ))/2≤κ)(K4:κ≤4)
    (x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(B:x≤1/2)(T:3/4≤y):
    x^κ*primaryBlock d (1/2) y≤((9/2)*halfGauss)*primaryBlock d x y:=by
  obtain ⟨c,P,C⟩:=actual_primary_low_wave_read d W R
  have H:0<lcLowHalf d:=by unfold lcLowHalf;linarith
  have J:lcLowHalf d≤3:=by unfold lcLowHalf;linarith
  have E:lcLowHalf d+1≤κ:=by unfold lcLowHalf;linarith
  have Xb:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  rw [C (1/2) Xb y Y (by linarith),C x X y Y (by linarith)]
  have F:=mul_le_mul_of_nonneg_left (actual_low_wave_compare _ x y κ d.spin H J E X Y B T) P
  linarith only [F]

#print axioms actual_primary_low_wave_read
#print axioms actual_BRR_low_primary_compare
end AdS5CFT4.SUSY.PositiveLightcone
