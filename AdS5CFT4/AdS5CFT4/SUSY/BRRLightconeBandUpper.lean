import AdS5CFT4.SUSY.BRRLightconeTwistAccumulation
/-! Quantitative upper-twist suppression of the physical crossed edge,
even after removing arbitrary finite primary keys and lower families.
The estimate is interior and uniform in the unbounded spin sum. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

def bandKey{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)(k:ℝ)(i:ι):Prop:=
  i∉s ∧ ¬halfPrimaryTwist (d i)≤k
def middleBand{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)(k κ:ℝ):PrimaryCell ι→Mode:=
  primaryMask d (fun i=>bandKey d s k i ∧ halfPrimaryTwist (d i)<κ)
def upperBand{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)(k κ:ℝ):PrimaryCell ι→Mode:=
  primaryMask d (fun i=>bandKey d s k i ∧ ¬halfPrimaryTwist (d i)<κ)

lemma actual_upper_band_exponent{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)(k κ:ℝ):
    ∀p,(upperBand d s k κ p).weight≠0→κ≤(upperBand d s k κ p).left:=by
  intro p N
  have A:bandKey d s k p.1 ∧ ¬halfPrimaryTwist (d p.1)<κ:=by
    by_contra U
    apply N
    unfold upperBand primaryMask maskedMode
    dsimp only
    rw [if_neg U]
  have B:(primaryMode (d p.1) p.2).weight≠0:=by
    intro Z;apply N
    unfold upperBand primaryMask maskedMode
    dsimp only
    rw [if_pos A]
    exact Z
  exact (le_of_not_gt A.2).trans (actual_mode_twist (d p.1) p.2 B).1

theorem actual_middle_upper_split{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)(k κ:ℝ)
    (S:InteriorSummable (allModes d))(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    scaledTail (highRemaining d s k) 2 x y=
      scaledTail (middleBand d s k κ) 2 x y+scaledTail (upperBand d s k κ) 2 x y:=by
  have J:=actual_primary_mask_partition d S (bandKey d s k) (fun i=>halfPrimaryTwist (d i)<κ) x y X Y
  change lcSum (highRemaining d s k) x y=
    lcSum (middleBand d s k κ) x y+lcSum (upperBand d s k κ) x y at J
  unfold scaledTail
  rw [J,mul_add]

lemma actual_upper_band_normalized{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)(k κ:ℝ)(K:4<κ)
    (S:InteriorSummable (allModes d))(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(B:x≤1/2):
    scaledTail (upperBand d s k κ) 2 x y/x^4≤
      x^(κ-4)/(rho (1/2))^κ*((1-y)^2*lcSum (allModes d) (1/2) y):=by
  have Xb:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have R:0<rho (1/2):=radial_pos Xb.1 Xb.2
  let tail:=upperBand d s k κ
  have J:=actual_left_comparison tail (primary_mask_positive _ _) (primary_mask_summable _ S _)
    κ (actual_upper_band_exponent d s k κ) x (1/2) y X Xb Y B
  have P:=actual_primary_mask_le_all d S (fun i=>bandKey d s k i ∧ ¬halfPrimaryTwist (d i)<κ) (1/2) y Xb Y
  have U:0≤(rho x/rho (1/2))^κ:=rpow_nonneg (div_nonneg (radial_pos X.1 X.2).le R.le) _
  have A:=J.trans (mul_le_mul_of_nonneg_left P U)
  have F:(rho x/rho (1/2))^κ≤(x/rho (1/2))^κ:=
    rpow_le_rpow (div_nonneg (radial_pos X.1 X.2).le R.le)
      (div_le_div_of_nonneg_right (radial_le_source X) R.le) (by linarith)
  have E:0≤lcSum (allModes d) (1/2) y:=tsum_nonneg (lcCell_nonneg _ (physical_modes_positive d) _ _ Xb Y)
  have V:=A.trans (mul_le_mul_of_nonneg_right F E)
  have H:=mul_le_mul_of_nonneg_left V (sq_nonneg (1-y))
  unfold scaledTail
  rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  apply (div_le_iff₀ (pow_pos X.1 4)).mpr
  calc
    _≤(1-y)^2*((x/rho (1/2))^κ*lcSum (allModes d) (1/2) y):=H
    _=_:=by
      rw [div_rpow X.1.le R.le,rpow_sub X.1,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
      have D:(x^κ/x^4/(rho (1/2))^κ)*x^4=x^κ/(rho (1/2))^κ:=by
        calc
          _=(x^κ/(rho (1/2))^κ)/x^4*x^4:=by ring
          _=_:=div_mul_cancel₀ _ (pow_ne_zero _ X.1.ne')
      calc
        _=(x^κ/(rho (1/2))^κ)*((1-y)^2*lcSum (allModes d) (1/2) y):=by ring
        _=((x^κ/x^4/(rho (1/2))^κ)*x^4)*((1-y)^2*lcSum (allModes d) (1/2) y):=by rw [D]
        _=_:=by ring

#print axioms actual_middle_upper_split
#print axioms actual_upper_band_normalized
end AdS5CFT4.SUSY.PositiveLightcone
