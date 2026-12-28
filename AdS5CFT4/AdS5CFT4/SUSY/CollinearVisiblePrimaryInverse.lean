import AdS5CFT4.SUSY.CollinearVisiblePrimaryShell
import AdS5CFT4.SUSY.CollinearPrimaryBoundedBelowInverse
/-! Full selected dDisc-visible primary OPE aggregate inverse.
The countable actual integer-weight endpoint samples determine raw
radial exponent aggregates, then exact angular-spin shells, then true
primary aggregates using the common normalized ordinary descendant
table. Integer-level induction uses only the lower bound on primary
energies. Every nonzero monodromy phase can be divided out exactly.
Equal dimension and spin degeneracies remain aggregated. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Complex Set Filter PositiveLightcone PositiveCrossing CrossedDO ComplexSpin RadialPrimary RadialSpectralInverse
open scoped Topology Classical

lemma actual_standardDesc_visible{ι:Type*}(d:ι→PrimaryDatum)(D:DescCoefficients)
    (W:StandardDescRead d D):StandardDescRead (visibleDatum∘d) D:=by
  intro i n j
  exact W i n j

theorem actual_BRRCrossed_visible_primary_reference_inverse
    {ι κ:Type*}[Countable ι][Countable κ](d:ι→PrimaryDatum)(e:κ→PrimaryDatum)
    (W:ShiftedLong d)(V:ShiftedLong e)(R:∀i,DOBlockRead (d i))(T:∀j,DOBlockRead (e j))
    (S:InteriorSummable (allModes d))(U:InteriorSummable (allModes e))
    (D:DescCoefficients)(D0:headUnit D)(F:StandardDescRead d D)(G:StandardDescRead e D)
    (H:∀m h:ℕ,brRComplexInversion d W R (sampleA m) (sampleA m/2) ((h:ℂ)+1)=
      brRComplexInversion e V T (sampleA m) (sampleA m/2) ((h:ℂ)+1)):
    visiblePrimaryMeasure (visibleDatum∘d)=visiblePrimaryMeasure (visibleDatum∘e):=by
  let d₁:=visibleDatum∘d
  let d₂:=visibleDatum∘e
  have S1:InteriorSummable (allModes d₁):=actual_visible_summable d S
  have S2:InteriorSummable (allModes d₂):=actual_visible_summable e U
  have A:∀l r,rawModeGroup (allModes d₁) l r=rawModeGroup (allModes d₂) l r:=
    actual_BRRCrossed_visible_radial_aggregate_inverse d e W V R T S U H
  have E:=actual_visible_angular_shell_inverse d₁ d₂ S1 S2 A
  have F1:=actual_standardDesc_visible d D F
  have F2:=actual_standardDesc_visible e D G
  apply actual_primary_inverse_bounded_below rightRef D D0
  · exact fun x hx j=>actual_visiblePrimary_zero_below d₁ x hx j
  · exact fun x hx j=>actual_visiblePrimary_zero_below d₂ x hx j
  · exact fun x j=>(actual_descendant_spin_group d₁ S1 D F1 x j).1
  · exact fun x j=>(actual_descendant_spin_group d₂ S2 D F2 x j).1
  · intro x j
    rw [←(actual_descendant_spin_group d₁ S1 D F1 x j).2,←(actual_descendant_spin_group d₂ S2 D F2 x j).2,
      actual_angularShell_weighted_group d₁ S1 x j,actual_angularShell_weighted_group d₂ S2 x j,E]

def primaryPhase(p:PrimaryKey):ℝ:=2*(Real.sin (π*((p.1-4-(p.2:ℝ))/2-2)))^2

def rawPrimaryMeasure{ι:Type*}(d:ι→PrimaryDatum)(p:PrimaryKey):ℝ:=
  keyWeight (ordinaryKey d) (fun i=>(d i).amplitude*(d i).B 0 (d i).spin) p

lemma actual_primary_phase_ref_read{ι:Type*}(d:ι→PrimaryDatum)(p:PrimaryKey):
    visiblePrimaryMeasure (visibleDatum∘d) p=rawPrimaryMeasure d p*(primaryPhase p*rightRef^p.1):=by
  unfold visiblePrimaryMeasure rawPrimaryMeasure
  have E:ordinaryKey (visibleDatum∘d)=ordinaryKey d:=rfl
  rw [E]
  unfold keyWeight
  rw [←tsum_mul_right]
  apply tsum_congr
  intro i
  have L:=congrArg Prod.fst i.2
  have J:=congrArg Prod.snd i.2
  change (d i.1).dim=p.1 at L
  change (d i.1).spin=p.2 at J
  unfold primaryRef visibleDatum primaryPhase brRPhase
  dsimp only [Function.comp_apply]
  rw [L,J]
  ring

theorem actual_BRRCrossed_visible_primary_OPE_inverse
    {ι κ:Type*}[Countable ι][Countable κ](d:ι→PrimaryDatum)(e:κ→PrimaryDatum)
    (W:ShiftedLong d)(V:ShiftedLong e)(R:∀i,DOBlockRead (d i))(T:∀j,DOBlockRead (e j))
    (S:InteriorSummable (allModes d))(U:InteriorSummable (allModes e))
    (D:DescCoefficients)(D0:headUnit D)(F:StandardDescRead d D)(G:StandardDescRead e D)
    (H:∀m h:ℕ,brRComplexInversion d W R (sampleA m) (sampleA m/2) ((h:ℂ)+1)=
      brRComplexInversion e V T (sampleA m) (sampleA m/2) ((h:ℂ)+1)):
    ∀p:PrimaryKey,primaryPhase p≠0 → rawPrimaryMeasure d p=rawPrimaryMeasure e p:=by
  have E:=actual_BRRCrossed_visible_primary_reference_inverse d e W V R T S U D D0 F G H
  intro p P
  have J:=congrFun E p
  rw [actual_primary_phase_ref_read d p,actual_primary_phase_ref_read e p] at J
  exact mul_right_cancel₀ (mul_ne_zero P (by unfold rightRef;positivity)) J

#print axioms actual_BRRCrossed_visible_primary_OPE_inverse
end AdS5CFT4.SUSY.CollinearVisible
