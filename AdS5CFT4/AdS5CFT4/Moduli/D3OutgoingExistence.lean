import AdS5CFT4.Moduli.D3OutgoingOperator

/-! Construction and uniqueness of the actual unit-outgoing state at
s=1/x=0, continued over an arbitrary finite inverse-radius interval
without putting outgoing amplitudes or their continuity in by hand. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set MeasureTheory
open scoped Topology NNReal
def incomingData:V2:=(1,0)
def seed(k:ℝ):Ban where
  toFun s:=Real.exp (-k*(s:ℝ)) • incomingData
  continuous_toFun:=by fun_prop
def aff {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(X:Ban):Ban:=seed k+op hk a hr X
theorem contract {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(h:2*cBound a R≤k):
    ContractingWith (1/2:ℝ≥0) (aff hk a hr) :=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y;rw [dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  change ‖(seed k s+op hk a hr X s)-(seed k s+op hk a hr Y s)‖≤_
  rw [add_sub_add_left_eq_sub,←op_diff]
  apply (oppt hk a hr (X-Y) s).trans (mul_le_mul_of_nonneg_right _ (norm_nonneg _))
  norm_num;apply (div_le_iff₀ hk).mpr;linarith
def fixed {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(h:2*cBound a R≤k):Ban :=
  (contract hk a hr h).fixedPoint
theorem fixed_eq {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(h:2*cBound a R≤k):
    aff hk a hr (fixed hk a hr h)=fixed hk a hr h:=
  (contract hk a hr h).fixedPoint_isFixedPt
def unwind {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(h:2*cBound a R≤k)(t:ℝ):V2:=
  Real.exp (k*t) • lift (fixed hk a hr h) t
theorem unwind_ct {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(h:2*cBound a R≤k):
    Continuous (unwind hk a hr h):=by
  have w:Continuous (fun t:ℝ↦Real.exp (k*t)):=by fun_prop
  exact w.smul (lift_ct _)
theorem G_smul(a R t d:ℝ)(v:V2):G a R t (d • v)=d • G a R t v:=by
  ext <;> simp [G,Complex.real_smul] <;> ring
theorem unweighted {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(h:2*cBound a R≤k){s:ℝ}(hs:s∈Icc 0 1):
    unwind hk a hr h s=incomingData+∫t in 0..s,G a R t (unwind hk a hr h t) :=by
  let X:=fixed hk a hr h
  have e:=congrArg (fun Z:Ban↦Z (⟨s,hs⟩:Seg)) (fixed_eq hk a hr h)
  change Real.exp (-k*s) • incomingData+Real.exp (-k*s) • (∫t in 0..s,integ k a R X t)=X ⟨s,hs⟩ at e
  have cl:clip s=⟨s,hs⟩:=by exact projIcc_of_mem _ hs
  change Real.exp (k*s) • X (clip s) = _
  rw [cl,←e,smul_add,smul_smul,smul_smul,←Real.exp_add,show k*s+ -k*s=0 by ring,Real.exp_zero,one_smul,one_smul]
  simp only [unwind,G_smul,integ,X]
theorem unit_outgoing {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(h:2*cBound a R≤k):
    unwind hk a hr h 0=(1,0) :=by simpa [incomingData] using unweighted hk a hr h (s:=0) ⟨le_rfl,zero_le_one⟩
theorem outgoing_jet {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(h:2*cBound a R≤k)
    {s:ℝ}(hs:s∈Ioo 0 1):
    HasDerivAt (unwind hk a hr h) (G a R s (unwind hk a hr h s)) s :=by
  let X:=fixed hk a hr h
  let F:=fun t↦G a R t (unwind hk a hr h t)
  have eqF:F=integ k a R X:=by funext t;simp [F,unwind,integ,X,G_smul]
  have i:IntervalIntegrable F volume 0 s :=by rw [eqF];exact integ_int hk a hr _ ⟨hs.1.le,hs.2.le⟩
  have m:Measurable F:=G_meas _ _ _ (unwind_ct hk a hr h).measurable
  have c:ContinuousAt F s:=G_ct _ _ _ (mul_pos hr hs.1).ne' _ (unwind_ct hk a hr h).continuousAt
  have d:=intervalIntegral.integral_hasDerivAt_right i m.stronglyMeasurable.stronglyMeasurableAtFilter c
  apply (d.const_add incomingData).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact unweighted hk a hr h ⟨ht.1.le,ht.2.le⟩

#print axioms unit_outgoing
#print axioms outgoing_jet
end AdS5CFT4.Moduli.Absorb.Outer
