import AdS5CFT4.SUSY.RadialAngularSpinMeasure

/-! Spin-resolved inverse from the actual two-variable
Euclidean long radial correlator. Distinct angular momentum
polynomials are resolved by the measured projection; equal
energy AND spin remains aggregated. No deconvolution of
higher-level primary/descendant coincidences is presumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Filter Set PositiveCrossing RadialSpectralInverse
open scoped Topology Interval Classical

theorem actual_angular_inverse {ι κ:Type*}[Countable ι][Countable κ]
    (d:ι→AngularDatum)(d':κ→AngularDatum){c c':ℝ}(hc:3/4<c)(hc':3/4<c')
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (cross':HasSum (fun i=>weight (baseData d' i)*kernel (baseData d' i).gLow (baseData d' i).gHigh) (S2 c'))
    (finite:∀b:ℝ,{e:ℝ|e≤b ∧ aggregateWeight (baseData d) e≠0}.Finite)
    (finite':∀b:ℝ,{e:ℝ|e≤b ∧ aggregateWeight (baseData d') e≠0}.Finite)
    (eq:∀ᶠ t in atTop,∀θ∈Icc (0:ℝ) π,
      angularLong d (radialTime t) θ=angularLong d' (radialTime t) θ):
    ∀j,spinMeasure d j=spinMeasure d' j:=by
  intro j
  apply actual_laplace_injective
  · simpa [Real.norm_of_nonneg (spinMeasure_nonneg d j _)] using spinMeasure_summable d hc cross j
  · simpa [Real.norm_of_nonneg (spinMeasure_nonneg d' j _)] using spinMeasure_summable d' hc' cross' j
  · intro e he;exact spinMeasure_lower d j (by linarith)
  · intro e he;exact spinMeasure_lower d' j (by linarith)
  · intro b
    apply (finite b).subset
    intro e he
    refine ⟨he.1,?_⟩
    intro Z
    have H:=actual_spinMeasure_dom d hc cross j e
    rw [Z] at H
    exact he.2 (le_antisymm H (spinMeasure_nonneg d j e))
  · intro b
    apply (finite' b).subset
    intro e he
    refine ⟨he.1,?_⟩
    intro Z
    have H:=actual_spinMeasure_dom d' hc' cross' j e
    rw [Z] at H
    exact he.2 (le_antisymm H (spinMeasure_nonneg d' j e))
  · filter_upwards [eq,eventually_gt_atTop (0:ℝ)] with t E ht
    rw [←actual_spin_laplace d hc cross ht j,←actual_spin_laplace d' hc' cross' ht j]
    have D:Summable (angCell d (radialTime t)):=
      (physical_angular_summable d hc cross (radialTime_pos t) (radialTime_lt ht)).1
    have D':Summable (angCell d' (radialTime t)):=
      (physical_angular_summable d' hc' cross' (radialTime_pos t) (radialTime_lt ht)).1
    rw [←actual_angular_full_projection d (radialTime_pos t).le j D,
      ←actual_angular_full_projection d' (radialTime_pos t).le j D']
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    dsimp
    rw [E θ hθ]

/-- At the globally lowest visible shifted energy, a
positive spin-resolved angular weight necessarily comes
from a genuine primary of precisely that spin. -/
theorem actual_lowest_spin {ι:Type*}(d:ι→AngularDatum){c a:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (j:ℕ)(P:0<spinMeasure d j a)(L:∀e<a,aggregateWeight (baseData d) e=0):
    ∃i,0<weight (baseData d i) ∧ (baseData d i).spin=j ∧ a=(baseData d i).dim+4:=by
  have N:∃p:Fiber (cellEnergy (baseData d)) a,0<spinCell d highR j p.1:=by
    by_contra! Q
    have E(p:Fiber (cellEnergy (baseData d)) a):spinCell d highR j p.1=0:=
      le_antisymm (Q p) (angCell_nonneg d high_pos.le (p.1,j))
    unfold spinMeasure groupWeight at P
    simp [E] at P
  obtain ⟨p,Q⟩:=N
  have R:0<radialCell (baseData d) highR p.1:=Q.trans_le (spinCell_dom d high_pos.le j p.1)
  let i:=p.1.1
  have W:0<weight (baseData d i):=actual_positive_cell_weight _ _ R
  have F:0<radialCell (baseData d) highR (i,0):=
    mul_pos (mul_pos W (baseData d i).radial.primary) (rpow_pos_of_pos high_pos _)
  have G:=actual_positive_aggregate_of_cell (baseData d) hc cross (i,0) F
  have J:p.1.2=0:=by
    by_contra Z
    have E:0<p.1.2:=Nat.pos_of_ne_zero Z
    have h:cellEnergy (baseData d) (i,0)<a:=by
      rw [←p.2]
      unfold cellEnergy
      dsimp [i]
      have E':0<(p.1.2:ℝ):=by exact_mod_cast E
      norm_num only [Nat.cast_zero]
      linarith
    rw [L _ h] at G
    exact lt_irrefl _ G
  have S:(baseData d i).spin=j:=by
    by_contra Z
    have Z':(d i).B 0 j=0:=(d i).primary_only _ (Ne.symm Z)
    unfold spinCell angCell at Q
    rw [J,show p.1.1=i by rfl,Z',mul_zero,zero_mul] at Q
    exact lt_irrefl _ Q
  exact ⟨i,W,S,by rw [←p.2,cellEnergy,J];simp [i]⟩

#print axioms actual_angular_inverse
#print axioms actual_lowest_spin
end AdS5CFT4.SUSY.RadialAngular
