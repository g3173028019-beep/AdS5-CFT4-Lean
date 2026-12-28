import AdS5CFT4.SUSY.BRRLightconeLongLimit
import AdS5CFT4.SUSY.LightconeDOEdge
/-! The actual BRR long-only scaled limit survives removal of every finite
collection of shifted Dolan--Osborn blocks; protected contributions have
already been separated at the crossing-source level. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

theorem actual_BRR_remaining_limit{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)
    (q:ℝ)(C:BRRLongCrossing d q)(S:InteriorSummable (allModes d))(W:ShiftedLong d)
    (R:∀i,DOBlockRead (d i))(x:ℝ)(X:x∈UnitOpen):
    Tendsto (scaledTail (remainingModes d s) 2 x) (𝓝[<] (1:ℝ)) (𝓝 (longBoundary x)):=by
  have H(i:ι):Subleading (d i) 2:=actual_DO_subleading _ (by linarith [W i]) (R i) 2 (by norm_num)
  have E:=actual_BRR_long_lightcone d q C S W x X
  have J:=tendsto_finsetSum s (fun i _=>H i x X)
  simp only [Finset.sum_const_zero] at J
  have V:Tendsto (fun y:ℝ=>(1-y)^2*lcSum (allModes d) x y-
      ∑i∈s,(1-y)^(2:ℝ)*primaryBlock (d i) x y) (𝓝[<] 1) (𝓝 (longBoundary x)):=by
    simpa only [sub_zero,Finset.sum_apply] using E.sub J
  apply V.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
  have Y:y∈UnitOpen:=hy
  have P:=actual_primary_tail_split d s S x y X Y
  unfold lcFour at P
  have Z:lcSum (allModes d) x y=(∑i∈s,primaryBlock (d i) x y)+lcSum (remainingModes d s) x y:=by linarith
  unfold scaledTail
  rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  rw [Z,←Finset.mul_sum]
  ring

lemma actual_BRR_limit_comparison{ι:Type*}(d:ι→Mode)(P:Positive d)(S:InteriorSummable d)
    (κ:ℝ)(K:∀i,(d i).weight≠0→κ≤(d i).left)
    (L:∀x∈UnitOpen,Tendsto (scaledTail d 2 x) (𝓝[<] (1:ℝ)) (𝓝 (longBoundary x)))
    (x b:ℝ)(X:x∈UnitOpen)(B:b∈UnitOpen)(XB:x≤b):
    longBoundary x≤(rho x/rho b)^κ*longBoundary b:=by
  have V:∀ᶠ y in 𝓝[<] (1:ℝ),scaledTail d 2 x y≤(rho x/rho b)^κ*scaledTail d 2 b y:=by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
    have Y:y∈UnitOpen:=hy
    have R:0≤(1-y)^(2:ℝ):=rpow_nonneg (by linarith [Y.2]) _
    have E:=mul_le_mul_of_nonneg_left (actual_left_comparison d P S κ K x b y X B Y XB) R
    simpa [scaledTail,mul_left_comm] using E
  exact le_of_tendsto_of_tendsto (L x X) ((L b B).const_mul _) V

lemma actual_BRR_left_gap_impossible(κ:ℝ)(K:4<κ)
    (L:∀x∈Ioo (0:ℝ) (1/2),longBoundary x≤(rho x/rho (1/2))^κ*longBoundary (1/2)):False:=by
  have B:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have R:0<rho (1/2):=radial_pos B.1 B.2
  have P:0≤longBoundary (1/2):=(by norm_num :0≤(1/2:ℝ)^4/6).trans (actual_long_boundary_positive _ B)
  have Y:0<(rho (1/2))^κ:=rpow_pos_of_pos R _
  let C:=longBoundary (1/2)/(rho (1/2))^κ
  have V:∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),(1:ℝ)/6≤x^(κ-4)*C:=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with x hx
    have X:x∈UnitOpen:=⟨hx.1,hx.2.trans (by norm_num)⟩
    have F:=actual_long_boundary_positive x X
    have U:(rho x/rho (1/2))^κ≤(x/rho (1/2))^κ:=
      rpow_le_rpow (div_nonneg (radial_pos X.1 X.2).le R.le)
        (div_le_div_of_nonneg_right (radial_le_source X) R.le) (by linarith)
    have J:=F.trans ((L x hx).trans (mul_le_mul_of_nonneg_right U P))
    rw [div_rpow hx.1.le R.le] at J
    have Z:0<x^4:=pow_pos hx.1 _
    rw [rpow_sub hx.1,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    rw [show (x^κ/x^4)*C = (x^κ/(rho (1/2))^κ*longBoundary (1/2))/x^4 by dsimp [C];ring]
    apply (le_div_iff₀ Z).mpr
    calc
      _=x^4/6:=by ring
      _≤x^κ/(rho (1/2))^κ*longBoundary (1/2):=J
  have T:Tendsto (fun x:ℝ=>x^(κ-4)*C) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have Z:Tendsto (fun x:ℝ=>x^(κ-4)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [zero_rpow (sub_ne_zero.mpr K.ne')] using
        (continuous_rpow_const (sub_nonneg.mpr K.le)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    simpa only [zero_mul] using Z.mul_const C
  have E:(1:ℝ)/6≤0:=le_of_tendsto_of_tendsto tendsto_const_nhds T V
  norm_num at E

#print axioms actual_BRR_remaining_limit
#print axioms actual_BRR_limit_comparison
#print axioms actual_BRR_left_gap_impossible
end AdS5CFT4.SUSY.PositiveLightcone
