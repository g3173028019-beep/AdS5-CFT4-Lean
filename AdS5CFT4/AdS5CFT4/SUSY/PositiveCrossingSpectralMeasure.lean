import AdS5CFT4.SUSY.PositiveCrossingPhysicalTailRead
import AdS5CFT4.SUSY.RadialSpectralLaplaceInverse
import AdS5CFT4.SUSY.RadialSpectralFiberSum

/-! Aggregate actual positive radial cells at identical
physical shifted energy. The chosen weights include the
reference radius highR power, a known strictly positive
factor. This change of variables is exactly the real
radial cylinder time t, not a postulated Laplace fit. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter Set RadialSpectralInverse
open scoped Topology Classical

abbrev EnergyFiber {ι:Type*}(d:ι→Datum)(e:ℝ):=Fiber (cellEnergy d) e

def aggregateWeight {ι:Type*}(d:ι→Datum)(e:ℝ):ℝ:=
  groupWeight (cellEnergy d) (radialCell d highR) e

lemma actual_aggregate_nonneg {ι:Type*}(d:ι→Datum)(e:ℝ):0≤aggregateWeight d e:=
  tsum_nonneg fun p=>cell_nonneg d high_pos.le p.1

lemma actual_aggregate_lower {ι:Type*}(d:ι→Datum){e:ℝ}(H:e<6):aggregateWeight d e=0:=by
  letI : IsEmpty (EnergyFiber d e):=⟨fun p=> (not_le_of_gt H) (by rw [←p.2];exact energy_ge_six d p.1)⟩
  unfold aggregateWeight groupWeight
  exact tsum_empty

theorem actual_aggregate_reference {ι:Type*}(d:ι→Datum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c)):
    Summable (aggregateWeight d) ∧
      (∑' e,aggregateWeight d e)=∑' p,radialCell d highR p:=by
  exact group_sum (cellEnergy d) (radialCell d highR)
    (actual_reference_cells d hc cross).1 (fun p=>cell_nonneg d high_pos.le p)


def radialTime(t:ℝ):ℝ:=highR*exp (-t)
lemma radialTime_pos (t:ℝ):0<radialTime t:=mul_pos high_pos (exp_pos _)
lemma radialTime_lt {t:ℝ}(H:0<t):radialTime t<highR:=by
  unfold radialTime
  exact mul_lt_of_lt_one_right high_pos (exp_lt_one_iff.mpr (by linarith))

theorem actual_radial_laplace {ι:Type*}(d:ι→Datum){c t:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (H:0<t):longRead d (radialTime t)=laplace (aggregateWeight d) t:=by
  have R:=actual_cells_summable d hc cross (radialTime_pos t) (radialTime_lt H)
  have P:radialTime t/highR=exp (-t):=by unfold radialTime;field_simp [high_pos.ne']
  have V:radialCell d (radialTime t)=fun p=>radialCell d highR p*exp (-t*cellEnergy d p):=by
    funext p
    rw [actual_cell_scaling d (radialTime_pos t),P,rpow_def_of_pos (exp_pos _),log_exp,mul_comm]
  calc
    longRead d (radialTime t)=∑'e,groupWeight (cellEnergy d) (radialCell d (radialTime t)) e:=
      (group_sum (cellEnergy d) _ R (fun p=>cell_nonneg d (radialTime_pos t).le p)).2.symm
    _=∑'e,aggregateWeight d e*exp (-t*e):=by
      apply tsum_congr
      intro e
      rw [V]
      exact group_weighted (cellEnergy d) (radialCell d highR) (fun e=>exp (-t*e)) e
    _=_:=rfl


/-- Actual lowest visible reference-weighted dimension/energy
singlet of the radial read, if nonzero and locally finite.
The lowest is a visible primary energy Δ+4 when a primary
coefficient is nonzero; the grouping itself does not label
spin or distinguish contributions at coincident energies. -/
theorem actual_visible_leading {ι:Type*}(d:ι→Datum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (finite:∀b:ℝ,{e:ℝ|e≤b ∧ aggregateWeight d e≠0}.Finite)
    (N:∃e,aggregateWeight d e≠0):
    ∃a:ℝ,0<aggregateWeight d a∧
      (∀e<a,aggregateWeight d e=0)∧
      Tendsto (fun t:ℝ=>exp (t*a)*longRead d (radialTime t)) atTop (𝓝 (aggregateWeight d a)):=by
  obtain ⟨a,A,L⟩:=least_support (aggregateWeight d) finite N
  have S:Summable (fun e=>‖aggregateWeight d e‖):=by
    simpa only [Real.norm_of_nonneg (actual_aggregate_nonneg d _)] using (actual_aggregate_reference d hc cross).1
  have T:=actual_lowest_limit (aggregateWeight d) a S L
  refine ⟨a,lt_of_le_of_ne (actual_aggregate_nonneg d a) (Ne.symm A),L,?_⟩
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [actual_radial_laplace d hc cross ht]

/-- Exact same diagonal radial correlator on a full small-r
interval implies equality of the actual aggregate reference
weights at EVERY shifted radial energy. No assertion that
the diagonal determines individual equal-energy primary,
spin or descendant amplitudes separately. -/
theorem actual_radial_inverse {ι κ:Type*}(d:ι→Datum)(d':κ→Datum){c c':ℝ}(hc:3/4<c)(hc':3/4<c')
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (cross':HasSum (fun j=>weight (d' j)*kernel (d' j).gLow (d' j).gHigh) (S2 c'))
    (finite:∀b:ℝ,{e:ℝ|e≤b ∧ aggregateWeight d e≠0}.Finite)
    (finite':∀b:ℝ,{e:ℝ|e≤b ∧ aggregateWeight d' e≠0}.Finite)
    (eq:∀ᶠ t in atTop,longRead d (radialTime t)=longRead d' (radialTime t)):
    aggregateWeight d=aggregateWeight d':=by
  apply actual_laplace_injective
  · simpa [Real.norm_of_nonneg (actual_aggregate_nonneg d _)] using (actual_aggregate_reference d hc cross).1
  · simpa [Real.norm_of_nonneg (actual_aggregate_nonneg d' _)] using (actual_aggregate_reference d' hc' cross').1
  · intro e h;exact actual_aggregate_lower d (by linarith)
  · intro e h;exact actual_aggregate_lower d' (by linarith)
  · exact finite
  · exact finite'
  · filter_upwards [eq,eventually_gt_atTop (0:ℝ)] with t h ht
    rwa [←actual_radial_laplace d hc cross ht,←actual_radial_laplace d' hc' cross' ht]

#print axioms actual_aggregate_reference
#print axioms actual_radial_laplace
#print axioms actual_visible_leading
#print axioms actual_radial_inverse
end AdS5CFT4.SUSY.PositiveCrossing
