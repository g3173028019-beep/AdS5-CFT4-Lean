import AdS5CFT4.Gauge.STULongSmoothMatter
/-! Genuine local ordinary differential solution for any initial
fifteen-component vector at a regular exterior point, using the
Mathlib Picard theorem. This is a local IVP; it does not impose
ingoing or normalizable boundary data at the singular endpoints. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter
def augmentedSlope(M:ℝ→Base)(B:ℝ→BgJet)(P:ℝ→RadialMatter)(L:ℝ→ℝ)(Lq:N→ℝ→ℝ)(s k:ℂ)(x:IVPDomain):IVPDomain:=
  (1,stateSlope M B P L Lq s k x)
theorem aug_smooth(M:ℝ→Base)(B:ℝ→BgJet)(P:ℝ→RadialMatter)(L:ℝ→ℝ)(Lq:N→ℝ→ℝ)(s k:ℂ)(r:ℝ)(a:State15)
    (H:SmoothData M B P L Lq r)(hn:conDet (M r) (B r) s (Complex.I*k)≠0):
    ContDiffAt ℝ 1 (augmentedSlope M B P L Lq s k) (r,a):=
  contDiffAt_const.prodMk (state_slope_smooth M B P L Lq s k r a H hn)
theorem local_state_exists(M:ℝ→Base)(B:ℝ→BgJet)(P:ℝ→RadialMatter)(L:ℝ→ℝ)(Lq:N→ℝ→ℝ)(s k:ℂ)(r:ℝ)(a:State15)
    (H:SmoothData M B P L Lq r)(hn:conDet (M r) (B r) s (Complex.I*k)≠0):
    ∃u:ℝ→State15,u r=a∧∃ε>0,∀t∈Ioo (r-ε) (r+ε),
      HasDerivAt u (stateSlope M B P L Lq s k (t,u t)) t:=by
  obtain ⟨u,U,ε,ep,J⟩:=ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
    (aug_smooth M B P L Lq s k r a H hn) r
  let S:=Ioo (r-ε) (r+ε)
  have F (t:ℝ)(ht:t∈S):HasDerivAt (fun t=>(u t).1) 1 t:=
    (ContinuousLinearMap.fst ℝ ℝ State15).hasFDerivAt.comp_hasDerivAt t (J t ht)
  have Eq:S.EqOn (fun t=>(u t).1) (fun t=>t):=by
    apply IsOpen.eqOn_of_deriv_eq (x:=r) isOpen_Ioo (convex_Ioo ..).isPreconnected
    · exact fun t ht=>(F t ht).differentiableAt.differentiableWithinAt
    · exact differentiableOn_id
    · intro t ht;rw [(F t ht).deriv,deriv_id'']
    · change r-ε<r∧r<r+ε;constructor <;>linarith
    · exact congrArg Prod.fst U
  refine ⟨fun t=>(u t).2,congrArg Prod.snd U,ε,ep,?_⟩
  intro t ht
  have E:=(ContinuousLinearMap.snd ℝ ℝ State15).hasFDerivAt.comp_hasDerivAt t (J t ht)
  change HasDerivAt (fun t=>(u t).2) (stateSlope M B P L Lq s k (u t)) t at E
  have T:(u t)=(t,(u t).2):=Prod.ext (Eq ht) rfl
  rw [T] at E
  exact E
#print axioms local_state_exists
end AdS5CFT4.Gauge.STULongDual
