import AdS5CFT4.SUSY.BRRLightconeBandUpper
import AdS5CFT4.SUSY.BRRLightconeBoundaryLead
/-! Universal measured aggregate OPE edge weight carried by every
near-twist-four original long-primary band, even after removal of any
finite set of states. The precise order is y→1 at fixed x, then x→0:
a nested-event estimate, not a uniform joint lightcone limit. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

theorem actual_BRR_upper_band_negligible{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)(k κ:ℝ)(K:4<κ)
    (q:ℝ)(C:BRRLongCrossing d q)(S:InteriorSummable (allModes d))(W:ShiftedLong d)
    (δ:ℝ)(D:0<δ):
    ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),∀ᶠ y:ℝ in 𝓝[<] (1:ℝ),
      0≤scaledTail (upperBand d s k κ) 2 x y/x^4 ∧
      scaledTail (upperBand d s k κ) 2 x y/x^4<δ:=by
  have B:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have R:0<rho (1/2):=radial_pos B.1 B.2
  let M:=longBoundary (1/2)+1
  have L:Tendsto (fun x:ℝ=>x^(κ-4)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have A:0<κ-4:=by linarith
    simpa [zero_rpow A.ne'] using (continuous_rpow_const A.le).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have E:=(L.div_const ((rho (1/2))^κ)).mul_const M
  simp only [zero_div,zero_mul] at E
  have F:∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),x^(κ-4)/(rho (1/2))^κ*M<δ:=(tendsto_order.1 E).2 _ D
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num),F] with x hx hF
  have X:x∈UnitOpen:=⟨hx.1,hx.2.trans (by norm_num)⟩
  have A:=actual_BRR_long_lightcone d q C S W (1/2) B
  have J:∀ᶠ y:ℝ in 𝓝[<] (1:ℝ),(1-y)^2*lcSum (allModes d) (1/2) y<M:=
    (tendsto_order.1 A).2 _ (by dsimp [M];linarith)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num),J] with y hy hJ
  have Y:y∈UnitOpen:=hy
  have P:0≤x^(κ-4)/(rho (1/2))^κ:=div_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg R.le _)
  refine ⟨div_nonneg (actual_primary_mask_scaled_nonneg d _ x y X Y) (pow_nonneg hx.1.le _),?_⟩
  exact ((actual_upper_band_normalized d s k κ K S x y X Y hx.2.le).trans
    (mul_le_mul_of_nonneg_left hJ.le P)).trans_lt hF

theorem actual_BRR_middle_band_normalization{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)
    (q:ℝ)(C:BRRLongCrossing d q)(S:InteriorSummable (allModes d))(W:ShiftedLong d)
    (R:∀i,DOBlockRead (d i))(k κ:ℝ)(K:k<4)(K4:4<κ)(δ:ℝ)(D:0<δ):
    ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),∀ᶠ y:ℝ in 𝓝[<] (1:ℝ),
      |scaledTail (middleBand d s k κ) 2 x y/x^4-1/6|<δ:=by
  have P:0<δ/3:=by positivity
  have A:∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),|longBoundary x/x^4-1/6|<δ/3:=by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp actual_long_boundary_lead (δ/3) P
  have B:=actual_BRR_upper_band_negligible d s k κ K4 q C S W (δ/3) P
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num),A,B] with x hx hA hB
  have X:x∈UnitOpen:=⟨hx.1,hx.2.trans (by norm_num)⟩
  have L:= (actual_BRR_high_remaining_limit d s q C S W R k K x X hx.2.le).div_const (x^4)
  have F:∀ᶠ y:ℝ in 𝓝[<] (1:ℝ),
      |scaledTail (highRemaining d s k) 2 x y/x^4-longBoundary x/x^4|<δ/3:=by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp L (δ/3) P
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num),F,hB] with y hy hF hU
  have Y:y∈UnitOpen:=hy
  have E:=actual_middle_upper_split d s k κ S x y X Y
  have J:scaledTail (highRemaining d s k) 2 x y/x^4=
      scaledTail (middleBand d s k κ) 2 x y/x^4+scaledTail (upperBand d s k κ) 2 x y/x^4:=by
    rw [E,add_div]
  rw [J] at hF
  have A1:=abs_lt.mp hA
  have F1:=abs_lt.mp hF
  exact abs_lt.mpr ⟨by linarith [A1.1,F1.1,hU.2],by linarith [A1.2,F1.2,hU.1]⟩

/-- The actual band corresponds to |Δ_phys−ℓ−4|<ε and all spin>L
after removing finitely many keys by local finiteness. Its measured
normalized double-edge packet tends universally to 1/6. -/
theorem actual_BRR_high_spin_band_weight{ι:Type*}(d:ι→PrimaryDatum)(c:ℝ)(_C0:3/4<c)
    (C:BRRLongCrossing d (1/c))(S:InteriorSummable (allModes d))(W:ShiftedLong d)
    (R:∀i,DOBlockRead (d i))(Loc:∀M:ℝ,{i:ι|(d i).dim≤M}.Finite)
    (L:ℕ)(ε δ:ℝ)(E:0<ε)(D:0<δ):
    ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),∀ᶠ y:ℝ in 𝓝[<] (1:ℝ),
      |scaledTail (primaryMask d (fun i=>L<(d i).spin ∧ |(d i).dim-4-((d i).spin:ℝ)-4|<ε)) 2 x y/x^4-1/6|<δ:=by
  let s:Finset ι:=(Loc ((L:ℝ)+8+ε)).toFinset
  -- Removing low-spin states is finite within the band, but the chosen
  -- dimension cutoff also removes some high-spin keys. Their finite
  -- subleading sum does not change the crossed normalized edge.
  have H:=actual_BRR_middle_band_normalization d s (1/c) C S W R (4-ε/2) (4+ε/2)
    (by linarith) (by linarith) (δ/2) (by positivity)
  -- Prove the high-spin mask directly by finite removal and restore
  -- the finitely many allowed band keys subsequently; done separately.
  have J:=actual_BRR_middle_band_normalization d ∅ (1/c) C S W R (4-ε/2) (4+ε/2)
    (by linarith) (by linarith) (δ/2) (by positivity)
  -- Between the two exact-band masks, positivity traps the measured
  -- high-spin band (perhaps differing by finitely many keys).
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),H,J] with x hx hH hJ
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num),hH,hJ] with y hy hH' hJ'
  let keep(i:ι):Prop:=L<(d i).spin ∧ |(d i).dim-4-((d i).spin:ℝ)-4|<ε
  have F:=pow_pos hx.1 4
  have A:∀i,bandKey d s (4-ε/2) i ∧ halfPrimaryTwist (d i)<4+ε/2→keep i:=by
    intro i Hi
    have T:4-ε/2<halfPrimaryTwist (d i):=lt_of_not_ge Hi.1.2
    have U:=Hi.2
    unfold halfPrimaryTwist at T U
    refine ⟨?_,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    by_contra! B
    have Bl:((d i).spin:ℝ)≤L:=by exact_mod_cast B
    have M:(d i).dim≤(L:ℝ)+8+ε:=by linarith
    exact Hi.1.1 (by simpa [s] using M)
  have B:∀i,keep i→bandKey d (∅:Finset ι) (4-ε/2) i ∧ halfPrimaryTwist (d i)<4+ε/2:=by
    intro i Hi
    obtain ⟨U,V⟩:=abs_lt.mp Hi.2
    unfold bandKey halfPrimaryTwist
    exact ⟨⟨by simp,by linarith⟩,by linarith⟩
  have mono (a b:ι→Prop)(H:∀i,a i→b i):
      scaledTail (primaryMask d a) 2 x y/x^4≤scaledTail (primaryMask d b) 2 x y/x^4:=by
    have Q:lcSum (primaryMask d a) x y≤lcSum (primaryMask d b) x y:=by
      apply (primary_mask_summable d S a x hx y hy).tsum_le_tsum _
        (primary_mask_summable d S b x hx y hy)
      intro p;rw [primaryMask,primaryMask,masked_cell,masked_cell]
      by_cases Ha:a p.1
      · rw [if_pos Ha,if_pos (H p.1 Ha)]
      · rw [if_neg Ha]
        split_ifs
        · exact lcCell_nonneg _ (physical_modes_positive d) x y hx hy p
        · exact le_rfl
    unfold scaledTail
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Q (rpow_nonneg (by linarith [hy.2]) _)) F.le
  have U:=mono _ keep A
  have V:=mono keep _ B
  change scaledTail (middleBand d s (4-ε/2) (4+ε/2)) 2 x y/x^4≤
    scaledTail (primaryMask d keep) 2 x y/x^4 at U
  change scaledTail (primaryMask d keep) 2 x y/x^4≤
    scaledTail (middleBand d ∅ (4-ε/2) (4+ε/2)) 2 x y/x^4 at V
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hH').1,U],by linarith [(abs_lt.mp hJ').2,V]⟩

#print axioms actual_BRR_upper_band_negligible
#print axioms actual_BRR_middle_band_normalization
#print axioms actual_BRR_high_spin_band_weight
end AdS5CFT4.SUSY.PositiveLightcone
