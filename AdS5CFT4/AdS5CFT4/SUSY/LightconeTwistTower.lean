import AdS5CFT4.SUSY.LightconePhysicalModes
/-! Twist accumulation in an actual unitary scalar CFT: remove finitely
many original primaries whose individual crossed-edge growth is subleading.
The remaining positive physical spectral expansion must still contain a
nonzero OPE mode below every left threshold Δ_ext+ε. Finite local
primary multiplicity then forces arbitrarily large spin. This does not
identify a particular long multiplet if protected towers can saturate it. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

def Subleading(d:PrimaryDatum)(Δ:ℝ):Prop:=∀x∈UnitOpen,
    Tendsto (fun y=>(1-y)^Δ*primaryBlock d x y) (𝓝[<] (1:ℝ)) (𝓝 0)

theorem actual_remaining_limit{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)
    (S:InteriorSummable (allModes d))(Δ:ℝ)(A:0<Δ)(C:Crossing (allModes d) Δ)
    (H:∀i∈s,Subleading (d i) Δ)(x:ℝ)(X:x∈UnitOpen):
    Tendsto (scaledTail (remainingModes d s) Δ x) (𝓝[<] (1:ℝ)) (𝓝 (lightconeLimit Δ x)):=by
  have E:=actual_crossing_lightcone (allModes d) (physical_modes_positive d) (physical_modes_twist d) S Δ A C x X
  have Z:Tendsto (fun y:ℝ=>(1-y)^Δ) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have W:Tendsto (fun z:ℝ=>z^Δ) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [zero_rpow A.ne'] using (continuous_rpow_const A.le).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    exact W.comp complement_lightcone_filter
  have J:=tendsto_finsetSum s (fun i hi=>H i hi x X)
  simp only [Finset.sum_const_zero] at J
  have W: Tendsto (fun y:ℝ=>scaledFour (allModes d) Δ x y-(1-y)^Δ-
      ∑i∈s,(1-y)^Δ*primaryBlock (d i) x y) (𝓝[<] 1) (𝓝 (lightconeLimit Δ x)):=by
    simpa only [sub_zero,Finset.sum_apply] using (E.sub Z).sub J
  apply W.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
  have Y:y∈UnitOpen:=hy
  unfold scaledFour scaledTail
  rw [actual_primary_tail_split d s S x y X Y,←Finset.mul_sum]
  ring

theorem actual_twist_after_finite_removal{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)
    (S:InteriorSummable (allModes d))(Δ κ:ℝ)(A:0<Δ)(B:Δ<κ)(C:Crossing (allModes d) Δ)
    (H:∀i∈s,Subleading (d i) Δ):
    ∃i,i∉s ∧ (d i).amplitude≠0 ∧ (d i).dim-((d i).spin:ℝ)<2*κ:=by
  obtain ⟨p,N,K⟩:=actual_lightcone_tail_low_exponent (remainingModes d s)
    (masked_positive _ (physical_modes_positive d) _)
    (masked_summable _ (physical_modes_positive d) S _) Δ κ A B
    (actual_remaining_limit d s S Δ A C H)
  have E:p.1∉s:=by
    by_contra! E
    apply N
    simp [remainingModes,maskedMode,E]
  have N1:(primaryMode (d p.1) p.2).weight≠0:=by
    intro Z;apply N;simp [remainingModes,maskedMode,E,allModes,Z]
  have F:(d p.1).amplitude≠0:=by
    intro Z;apply N1;simp [primaryMode,Z]
  have L:((d p.1).dim-((d p.1).spin:ℝ))/2≤(remainingModes d s p).left:=
    (actual_mode_twist (d p.1) p.2 N1).1
  exact ⟨p.1,E,F,by linarith⟩

theorem actual_arbitrarily_high_spin{ι:Type*}(d:ι→PrimaryDatum)
    (S:InteriorSummable (allModes d))(Δ:ℝ)(A:0<Δ)(C:Crossing (allModes d) Δ)
    (Sub:∀i,Subleading (d i) Δ)
    (Loc:∀M:ℝ,{i:ι|(d i).dim≤M}.Finite)
    (L:ℕ)(ε:ℝ)(E:0<ε):
    ∃i,L<(d i).spin ∧ (d i).amplitude≠0 ∧ (d i).dim-((d i).spin:ℝ)<2*Δ+ε:=by
  let s:Finset ι:=(Loc ((L:ℝ)+2*Δ+ε)).toFinset
  obtain ⟨i,Ni,Wi,Ti⟩:=actual_twist_after_finite_removal d s S Δ (Δ+ε/2) A (by linarith) C
    (fun i _=>Sub i)
  refine ⟨i,?_,Wi,by linarith⟩
  by_contra! B
  have P:(d i).dim≤(L:ℝ)+2*Δ+ε:=by
    have E:((d i).spin:ℝ)≤L:=by exact_mod_cast B
    linarith
  exact Ni (by simpa [s] using P)

#print axioms actual_remaining_limit
#print axioms actual_twist_after_finite_removal
#print axioms actual_arbitrarily_high_spin
end AdS5CFT4.SUSY.PositiveLightcone
