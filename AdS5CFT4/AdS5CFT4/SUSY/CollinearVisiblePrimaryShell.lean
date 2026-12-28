import AdS5CFT4.SUSY.CollinearVisiblePrimaryCells
/-! Actual energy-spin shell readout as the weighted descendant group.
The factor (j+1) cancels normalized Gegenbauer Fourier multiplicity,
and the fixed radial reference contributes precisely R^E on an
entire selected energy shell. All regrouping uses physical positive
summability from the measured mode fibers. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter PositiveLightcone PositiveCrossing RadialPrimary RadialSpectralInverse
open scoped Topology Classical

def angularTerm{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t:ℕ)(p:AngularCell ι):ℝ:=
  if (d p.1).dim+(p.2.1:ℝ)=E ∧ p.2.2=t then
    (d p.1).amplitude*(d p.1).B p.2.1 t/(t+1:ℝ) else 0

lemma actual_angularTerm_read{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t:ℕ)(p:AngularCell ι):
    angularTerm d E t p=shellCell d E t (0,p):=by
  unfold angularTerm shellCell
  dsimp only
  have C:((d p.1).dim+(p.2.1:ℝ)=E ∧ (p.2.2:ℝ)-2*((0:ℕ):ℝ)=t)↔
    ((d p.1).dim+(p.2.1:ℝ)=E ∧ p.2.2=t):=by simp
  simp only [C]
  split_ifs with J
  · simp [primaryMode,J.2]
  · rfl

lemma actual_angularTerm_summable{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(E:ℝ)(t:ℕ):
    Summable (angularTerm d E t):=by
  have H:=((summable_prod_of_nonneg (actual_shellCell_nonneg d E t)).mp (actual_shellCell_summable d S E t)).1 0
  exact H.congr (fun p=>(actual_angularTerm_read d E t p).symm)

lemma actual_angularShell_pair_read{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(E:ℝ)(t:ℕ):
    angularShellMass d E t=
      ∑'p:ι×ℕ,if (d p.1).dim+(p.2:ℝ)=E then (d p.1).amplitude*(d p.1).B p.2 t/(t+1:ℝ) else 0:=by
  have F:=((Equiv.prodAssoc ι ℕ ℕ).summable_iff.mpr (actual_angularTerm_summable d S E t))
  have N(p:(ι×ℕ)×ℕ):0≤angularTerm d E t ((Equiv.prodAssoc ι ℕ ℕ) p):=by
    rw [actual_angularTerm_read]
    exact actual_shellCell_nonneg _ _ _ _
  have H:=((summable_prod_of_nonneg N).mp F).1
  change (∑'p,angularTerm d E t p)=_
  rw [←(Equiv.prodAssoc ι ℕ ℕ).tsum_eq (angularTerm d E t)]
  change (∑'p:((ι×ℕ)×ℕ),(angularTerm d E t∘(Equiv.prodAssoc ι ℕ ℕ)) p)=_
  rw [F.tsum_prod' H]
  apply tsum_congr
  intro p
  rw [tsum_eq_single t]
  · simp [angularTerm]
  · intro j J
    simp [angularTerm,J]

theorem actual_angularShell_weighted_group{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(E:ℝ)(t:ℕ):
    groupWeight (totalEnergy (ordinaryKey d)) (measuredSpinCell d t) E=
      rightRef^E*(t+1:ℝ)*angularShellMass d E t:=by
  rw [group_indicator,actual_angularShell_pair_read d S,←tsum_mul_left]
  apply tsum_congr
  intro p
  unfold measuredSpinCell totalEnergy ordinaryKey
  dsimp
  by_cases H:(d p.1).dim+(p.2:ℝ)=E
  · simp [H]
    have N:(t+1:ℝ)≠0:=by positivity
    field_simp [N]
  · simp [H]

#print axioms actual_angularShell_weighted_group
end AdS5CFT4.SUSY.CollinearVisible
