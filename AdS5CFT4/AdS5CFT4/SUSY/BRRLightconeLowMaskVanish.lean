import AdS5CFT4.SUSY.BRRLightconeLowMaskCompare
import AdS5CFT4.SUSY.BRRLightconeLongLimit
import AdS5CFT4.SUSY.BRRLightconeBoundaryUpper
/-! Every fixed strictly lower-twist band of entire physical long primary
families gives zero scaled edge. Crucially, this follows from a uniform
block comparison and the exact upper fourth power of the BRR source.
No termwise interchange at a non-absolutely-convergent crossed boundary. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

lemma actual_BRR_small_boundary_ratio(κ ε:ℝ)(K:κ<4)(E:0<ε):
    ∃x∈Ioo (0:ℝ) (1/2),lowCompareConstant*longBoundary x<ε*x^κ:=by
  have H:0<4-κ:=by linarith
  have Z:Tendsto (fun x:ℝ=>x^(4-κ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [zero_rpow H.ne'] using (continuous_rpow_const H.le).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have T:=Z.const_mul (lowCompareConstant*(8/3))
  rw [mul_zero] at T
  have A:∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),lowCompareConstant*(8/3)*x^(4-κ)<ε:=
    (tendsto_order.1 T).2 ε E
  have F:∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),x∈Ioo 0 (1/2:ℝ):=Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨x,hx,hA⟩:=(F.and A).exists
  have X:x∈UnitOpen:=⟨hx.1,hx.2.trans (by norm_num)⟩
  have B:=actual_long_boundary_upper x X hx.2.le
  rw [rpow_sub hx.1,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at hA
  have P:0<x^κ:=rpow_pos_of_pos hx.1 _
  rw [←mul_div_assoc] at hA
  have J:=(div_lt_iff₀ P).mp hA
  refine ⟨x,hx,?_⟩
  calc
    _≤lowCompareConstant*((8/3)*x^4):=mul_le_mul_of_nonneg_left B lowCompareConstant_pos.le
    _<ε*x^κ:=by linarith only [J]

theorem actual_BRR_low_mask_half_vanish{ι:Type*}(d:ι→PrimaryDatum)(q:ℝ)(C:BRRLongCrossing d q)
    (S:InteriorSummable (allModes d))(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(keep:ι→Prop)
    (κ:ℝ)(K:∀i,keep i→((d i).dim-((d i).spin:ℝ))/2≤κ)(K4:κ<4):
    Tendsto (scaledTail (primaryMask d keep) 2 (1/2)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have Xb:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  apply tendsto_order.2
  constructor
  · intro a Ha
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
    exact Ha.trans_le (actual_primary_mask_scaled_nonneg d keep (1/2) y Xb hy)
  · intro ε E
    obtain ⟨x,hx,hA⟩:=actual_BRR_small_boundary_ratio κ ε K4 E
    have X:x∈UnitOpen:=⟨hx.1,hx.2.trans (by norm_num)⟩
    have P:0<x^κ:=rpow_pos_of_pos hx.1 _
    have L:=(actual_BRR_long_lightcone d q C S W x X).const_mul lowCompareConstant
    have F:∀ᶠ y:ℝ in 𝓝[<] (1:ℝ),
        lowCompareConstant*((1-y)^2*lcSum (allModes d) x y)<ε*x^κ:=
      (tendsto_order.1 L).2 _ hA
    filter_upwards [Ioo_mem_nhdsLT (show (3/4:ℝ)<1 by norm_num),F] with y hy hF
    have Y:y∈UnitOpen:=⟨(by norm_num : (0:ℝ)<3/4).trans hy.1,hy.2⟩
    have J:=actual_low_scaled_mask_compare d S W R keep κ K K4.le x y X Y hx.2.le hy.1.le
    by_contra! N
    have Z:=mul_le_mul_of_nonneg_left N P.le
    linarith only [Z,J.trans_lt hF]

theorem actual_BRR_low_mask_vanish{ι:Type*}(d:ι→PrimaryDatum)(q:ℝ)(C:BRRLongCrossing d q)
    (S:InteriorSummable (allModes d))(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(keep:ι→Prop)
    (κ:ℝ)(K:∀i,keep i→((d i).dim-((d i).spin:ℝ))/2≤κ)(K4:κ<4)
    (x:ℝ)(X:x∈UnitOpen)(B:x≤1/2):
    Tendsto (scaledTail (primaryMask d keep) 2 x) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have Xb:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have H:=actual_BRR_low_mask_half_vanish d q C S W R keep κ K K4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
    exact actual_primary_mask_scaled_nonneg d keep x y X hy
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
    have V:∀p,(primaryMask d keep p).weight≠0→0≤(primaryMask d keep p).left:=by
      intro p N
      have E:(allModes d p).weight≠0:=by
        intro J;apply N; by_cases U:keep p.1 <;> simp [primaryMask,maskedMode,U,J]
      exact ((physical_modes_twist d p E).1).le
    have J:=actual_left_comparison (primaryMask d keep) (primary_mask_positive d keep)
      (primary_mask_summable d S keep) 0 V x (1/2) y X Xb hy B
    rw [rpow_zero,one_mul] at J
    unfold scaledTail
    exact mul_le_mul_of_nonneg_left J (rpow_nonneg (by linarith [hy.2]) _)

#print axioms actual_BRR_small_boundary_ratio
#print axioms actual_BRR_low_mask_vanish
end AdS5CFT4.SUSY.PositiveLightcone
