import AdS5CFT4.SUSY.PositiveCrossingSpectralMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The lowest visible radial energy is a primary, not an
arbitrarily mislabeled descendant: a positive descendant
weight entails a positive corresponding a₀ weight. Its
dimension and aggregate coefficient can be recovered from
the actual asymptotic radial logarithm and leading amplitude. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter Set RadialSpectralInverse
open scoped Topology Classical

lemma actual_positive_cell_weight {ι:Type*}(d:ι→Datum)(p:ι×ℕ)
    (P:0<radialCell d highR p):0<weight (d p.1):=by
  by_contra! N
  have Z:=le_antisymm N (weight_nonneg (d p.1))
  unfold radialCell at P
  rw [Z,zero_mul,zero_mul] at P
  exact lt_irrefl _ P

lemma actual_positive_fiber {ι:Type*}(d:ι→Datum){e:ℝ}
    (P:0<aggregateWeight d e):∃p:EnergyFiber d e,0<radialCell d highR p.1:=by
  by_contra! N
  have Z(p:EnergyFiber d e):radialCell d highR p.1=0:=
    le_antisymm (N p) (cell_nonneg d high_pos.le p.1)
  unfold aggregateWeight groupWeight at P
  simp [Z] at P

lemma actual_positive_aggregate_of_cell {ι:Type*}(d:ι→Datum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (p:ι×ℕ)(P:0<radialCell d highR p):0<aggregateWeight d (cellEnergy d p):=by
  have S:Summable (fun q:EnergyFiber d (cellEnergy d p)=>radialCell d highR q.1):=
    (actual_reference_cells d hc cross).1.subtype _
  unfold aggregateWeight groupWeight
  exact P.trans_le (S.le_tsum ⟨p,rfl⟩ (fun q _=>cell_nonneg d high_pos.le q.1))

theorem lowest_is_primary {ι:Type*}(d:ι→Datum){c a:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (P:0<aggregateWeight d a)(L:∀e<a,aggregateWeight d e=0):
    ∃i,0<weight (d i) ∧ a=(d i).dim+4:=by
  obtain ⟨p,hp⟩:=actual_positive_fiber d P
  let i:=p.1.1
  have W:0<weight (d i):=actual_positive_cell_weight d p.1 hp
  have Q:0<radialCell d highR (i,0):=
    mul_pos (mul_pos W (d i).radial.primary) (rpow_pos_of_pos high_pos _)
  have B:=actual_positive_aggregate_of_cell d hc cross (i,0) Q
  have E:cellEnergy d (i,0)≤a:=by
    rw [←p.2]
    unfold cellEnergy
    dsimp [i]
    norm_num <;>linarith [show 0≤(p.1.2:ℝ) by positivity]
  have J:cellEnergy d (i,0)=a:=by
    by_contra N
    have T:=L _ (lt_of_le_of_ne E N)
    rw [T] at B
    exact lt_irrefl _ B
  refine ⟨i,W,?_⟩
  rw [←J,cellEnergy]
  simp

/-- A true asymptotic leading amplitude with nonzero limit
fixes the real logarithmic energy slope. -/
theorem actual_logSlope {g:ℝ→ℝ}{a w:ℝ}(W:0<w)
    (T:Tendsto (fun t=>exp (t*a)*g t) atTop (𝓝 w)):
    Tendsto (fun t=> -log (g t)/t) atTop (𝓝 a):=by
  have U:= (continuousAt_log W.ne').tendsto.comp T
  have V:Tendsto (fun t:ℝ=>a-log (exp (t*a)*g t)*t⁻¹) atTop (𝓝 a):=by
    have Prod:=U.mul tendsto_inv_atTop_zero
    simpa only [mul_zero,sub_zero,Function.comp_apply] using Prod.const_sub a
  apply V.congr'
  filter_upwards [T.eventually (Ioi_mem_nhds W),eventually_gt_atTop (0:ℝ)] with t J ht
  have P:0<g t:=pos_of_mul_pos_right J (exp_pos _).le
  rw [log_mul (exp_pos _).ne' P.ne',log_exp]
  field_simp [ht.ne']
  ring

theorem actual_lowest_visible_dimension {ι:Type*}(d:ι→Datum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (finite:∀b:ℝ,{e:ℝ|e≤b ∧ aggregateWeight d e≠0}.Finite)
    (N:∃e,aggregateWeight d e≠0):
    ∃i,0<weight (d i) ∧
      Tendsto (fun t=> -log (longRead d (radialTime t))/t-4) atTop (𝓝 ((d i).dim)) ∧
      Tendsto (fun t=>exp (t*((d i).dim+4))*longRead d (radialTime t)) atTop
        (𝓝 (aggregateWeight d ((d i).dim+4))) :=by
  obtain ⟨a,A,L,T⟩:=actual_visible_leading d hc cross finite N
  obtain ⟨i,W,E⟩:=lowest_is_primary d hc cross A L
  subst a
  exact ⟨i,W,by simpa using (actual_logSlope A T).sub_const 4,T⟩

#print axioms lowest_is_primary
#print axioms actual_logSlope
#print axioms actual_lowest_visible_dimension
end AdS5CFT4.SUSY.PositiveCrossing
