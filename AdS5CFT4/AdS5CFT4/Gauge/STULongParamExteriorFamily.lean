import AdS5CFT4.Gauge.STULongParamExteriorRows
import AdS5CFT4.Gauge.UniformFamilyBand
/-! The actual original regularized exterior matrix acting
on the entire continuous-parameter family. Its normed-band
continuity follows from true joint continuity on the compact
parameter space. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Gauge.UniformRadial AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
def paramExtMatrix(x:ℝ):C(ParamQ,End State15):=
  if xp:0<x then ⟨fun q=>fuchsOperator (paramQ q) 1 2 4 (1+x),
    continuous_iff_continuousAt.mpr fun q=>
      (actual_param_exterior_matrix_cont (z:=(x,q)) xp).comp
        (f:=fun q:ParamQ=>(x,q)) (continuousAt_const.prodMk continuousAt_id)⟩ else 0
theorem param_ext_matrix_read{x:ℝ}(xp:0<x)(q:ParamQ):
    paramExtMatrix x q=fuchsOperator (paramQ q) 1 2 4 (1+x):=by unfold paramExtMatrix;rw [dif_pos xp];rfl
theorem actual_param_ext_cont:ContinuousOn paramExtMatrix (Ioi (0:ℝ)):=by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  have E:EqOn (Function.uncurry fun x q=>paramExtMatrix x q)
      (fun z:HX=>fuchsOperator (paramQ z.2) 1 2 4 (1+z.1)) (Ioi (0:ℝ) ×ˢ univ):=by
    intro z hz
    exact param_ext_matrix_read hz.1 z.2
  apply ContinuousOn.congr _ E
  intro z hz
  exact (actual_param_exterior_matrix_cont hz.1).continuousWithinAt
theorem actual_param_compact_fuchs{l r0 u:ℝ}(lp:0<l)(R:r0∈Ioo l u)(a:ParamState):
    ∃y:ℝ→ParamState,y r0=a∧∀x∈Ioo l u,HasDerivAt y ((x⁻¹:ℝ) • familyOp (paramExtMatrix x) (y x)) x:=by
  have H:ContinuousOn paramExtMatrix (Icc l u):=actual_param_ext_cont.mono fun x hx=>lp.trans_le hx.1
  exact actual_family_band lp H R a
theorem actual_param_compact_eval{y:ℝ→ParamState}{x:ℝ}(xp:0<x)
    (J:HasDerivAt y ((x⁻¹:ℝ) • familyOp (paramExtMatrix x) (y x)) x)(q:ParamQ):
    HasDerivAt (fun x=>y x q) ((x⁻¹:ℝ) • fuchsOperator (paramQ q) 1 2 4 (1+x) (y x q)) x:=by
  have D:=family_eval_derivative J q
  apply D.congr_deriv
  change (x⁻¹:ℝ) • paramExtMatrix x q (y x q)=_
  rw [param_ext_matrix_read xp]
#print axioms actual_param_compact_fuchs
#print axioms actual_param_compact_eval
end AdS5CFT4.Gauge.STULongDual
