import AdS5CFT4.SUSY.RadialAngularFullProjection
import AdS5CFT4.SUSY.PositiveCrossingVisiblePrimary

/-! For each angular spin, the measured radial coefficient
is a separate positive discrete measure. Its weights sit
below the original energy-aggregated reference measure,
so the earlier local finiteness assumption suffices. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Filter Set PositiveCrossing RadialSpectralInverse
open scoped Topology Classical

def spinCell {ι:Type*}(d:ι→AngularDatum)(r:ℝ)(j:ℕ)(p:ι×ℕ):ℝ:=
  angCell d r (p,j)

lemma spinCell_dom {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0≤r)(j:ℕ)(p:ι×ℕ):
    spinCell d r j p≤radialCell (baseData d) r p:=by
  have A:=actual_angular_row d r p
  simpa [spinCell,A.tsum_eq] using A.summable.le_tsum j (fun k _=>angCell_nonneg d hr (p,k))

lemma spinCell_summable {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0≤r)
    (R:Summable (radialCell (baseData d) r))(j:ℕ):Summable (spinCell d r j):=
  Summable.of_nonneg_of_le (fun p=>angCell_nonneg d hr (p,j)) (spinCell_dom d hr j) R

theorem actual_spin_sum {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0≤r)(j:ℕ)
    (R:Summable (angCell d r)):spinRead d r j=∑'p,spinCell d r j p:=by
  let f(p:AngularCell ι):ℝ:=if p.2=j then angCell d r p else 0
  have N(p:AngularCell ι):0≤f p:=by unfold f;split_ifs <;>first|exact angCell_nonneg d hr p|norm_num
  have D(p:AngularCell ι):f p≤angCell d r p:=by
    unfold f;split_ifs <;>first|exact le_rfl|exact angCell_nonneg d hr p
  have S:=Summable.of_nonneg_of_le N D R
  have A:∀p:ι×ℕ,Summable (fun k:ℕ=>f (p,k)):=
    ((summable_prod_of_nonneg N).mp S).1
  unfold spinRead
  change (∑'p,f p)=_
  rw [S.tsum_prod' A]
  apply tsum_congr
  intro p
  rw [tsum_eq_single j (fun k hk=>by simp [f,hk])]
  simp [f,spinCell]

def spinMeasure {ι:Type*}(d:ι→AngularDatum)(j:ℕ)(e:ℝ):ℝ:=
  groupWeight (cellEnergy (baseData d)) (spinCell d highR j) e

lemma spinMeasure_nonneg {ι:Type*}(d:ι→AngularDatum)(j:ℕ)(e:ℝ):0≤spinMeasure d j e:=
  tsum_nonneg fun p=>angCell_nonneg d high_pos.le (p.1,j)

lemma spinMeasure_lower {ι:Type*}(d:ι→AngularDatum)(j:ℕ){e:ℝ}(E:e<6):
    spinMeasure d j e=0:=by
  letI:IsEmpty (Fiber (cellEnergy (baseData d)) e):=
    ⟨fun p=>(not_le_of_gt E) (by rw [←p.2];exact energy_ge_six _ p.1)⟩
  unfold spinMeasure groupWeight
  exact tsum_empty

lemma spinMeasure_summable {ι:Type*}(d:ι→AngularDatum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (j:ℕ):Summable (spinMeasure d j):=
  (group_sum (cellEnergy (baseData d)) _ (spinCell_summable d high_pos.le
    (actual_reference_cells (baseData d) hc cross).1 j)
      (fun p=>angCell_nonneg d high_pos.le (p,j))).1

theorem actual_spinMeasure_dom {ι:Type*}(d:ι→AngularDatum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (j:ℕ)(e:ℝ):spinMeasure d j e≤aggregateWeight (baseData d) e:=by
  have R:= (actual_reference_cells (baseData d) hc cross).1
  unfold spinMeasure aggregateWeight groupWeight
  exact (spinCell_summable d high_pos.le R j).subtype _ |>.tsum_le_tsum
    (fun p=>spinCell_dom d high_pos.le j p.1) (R.subtype _)

theorem actual_spin_laplace {ι:Type*}(d:ι→AngularDatum){c t:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (H:0<t)(j:ℕ):spinRead d (radialTime t) j=laplace (spinMeasure d j) t:=by
  have R:=actual_cells_summable (baseData d) hc cross (radialTime_pos t) (radialTime_lt H)
  have S:=spinCell_summable d (radialTime_pos t).le R j
  have V:spinCell d (radialTime t) j=fun p=>
      spinCell d highR j p*exp (-t*cellEnergy (baseData d) p):=by
    funext p
    have Q:radialTime t=highR*exp (-t):=rfl
    unfold spinCell angCell
    rw [Q,mul_rpow high_pos.le (exp_pos _).le,rpow_def_of_pos (exp_pos _),log_exp]
    ring
  calc
    _=∑'p,spinCell d (radialTime t) j p:=
      actual_spin_sum d (radialTime_pos t).le j (actual_angular_cell_sum d (radialTime_pos t).le R).1
    _=∑'e,groupWeight (cellEnergy (baseData d)) (spinCell d (radialTime t) j) e:=
      (group_sum (cellEnergy (baseData d)) _ S (fun p=>angCell_nonneg d (radialTime_pos t).le (p,j))).2.symm
    _=∑'e,spinMeasure d j e*exp (-t*e):=by
      apply tsum_congr
      intro e
      rw [V]
      exact group_weighted (cellEnergy (baseData d)) (spinCell d highR j) (fun e=>exp (-t*e)) e
    _=_:=rfl

#print axioms actual_spin_sum
#print axioms actual_spinMeasure_dom
#print axioms actual_spin_laplace
end AdS5CFT4.SUSY.RadialAngular
