import AdS5CFT4.Gauge.STULongParamMatrixLift
import AdS5CFT4.Gauge.STULongParamSeed
import AdS5CFT4.Gauge.UniformFuchsSolution
import AdS5CFT4.Gauge.UniformFamilyAnalytic
/-! Actual common-radius convergent Frobenius solution as
one Banach-valued analytic function of the radial coordinate.
Every charge has the same prescribed physical horizon seed,
and evaluation supplies the literal original Fuchs equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set Finset AdS5CFT4.Gauge.UniformRadial AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology BigOperators
abbrev ParamState:=C(ParamQ,State15)
theorem param_fuchs_unit(t:ℝ)(q:ParamQ)(j:Fin 15):
    fuchsOperator (paramQ q) 1 2 4 (1+t) (stdVec j)=physicalFuchs (paramQ q) 1 2 4 (1+t) (stdVec j):=by
  rw [fuchs_operator_sum]
  simp [stdVec,Pi.single_apply]
theorem param_fuchs_analytic_family:
    ∃A:ℝ→C(ParamQ,End State15),AnalyticAt ℝ A 0∧
      ∀ᶠ t in 𝓝 (0:ℝ),∀q:ParamQ,A t q=fuchsOperator (paramQ q) 1 2 4 (1+t):=by
  apply matrix_family_analytic
  intro i j
  exact (actual_uniform_hor_row (stdVec j) i).congr fun t q=>congrFun (param_fuchs_unit t q j).symm i
theorem actual_param_fuchs_solution(c:Fin 6→ℂ):
    ∃y dy:ℝ→ParamState,AnalyticAt ℝ y 0∧(∀q:ParamQ,y 0 q=physicalSeed (paramQ q) 1 2 4 c)∧
      ∃δ>0,∀t:ℝ,0<t→t<δ→HasDerivAt y (dy t) t∧
        ∀q:ParamQ,t • dy t q=fuchsOperator (paramQ q) 1 2 4 (1+t) (y t q):=by
  obtain ⟨A,AA,AE⟩:=param_fuchs_analytic_family
  let f:=fun t=>familyOp (A t)
  have FA:AnalyticAt ℝ f 0:=family_op_analytic AA
  have A0 (q:ParamQ):A 0 q=fuchsOperator (paramQ q) 1 2 4 1:=by simpa using AE.self_of_nhds q
  let a:ParamState:=⟨fun q=>physicalSeed (paramQ q) 1 2 4 c,param_seed_cont c⟩
  have hp:(0:ℝ)<1:=by norm_num
  have hs:(0:ℝ)<(2:ℂ).re:=by norm_num
  have hk:(4:ℝ)≠0:=by norm_num
  have U (n:ℕ)(hn:1≤n):IsUnit (FuchsTaylor.shift (f 0) n):=by
    apply family_op_shift_unit
    intro q
    rw [A0]
    simpa using physical_shift_unit hp (param_charge_pos q) (param_temp_pos q) hs hk n hn
  have K:f 0 a=0:=by
    ext q i
    change A 0 q (physicalSeed (paramQ q) 1 2 4 c) i=0
    rw [A0]
    have H:=physical_seed_in_kernel hp (param_charge_pos q) (param_temp_pos q) hs hk c
    exact congrFun H i
  obtain ⟨y,dy,Y,Y0,δ,dp,J⟩:=AdS5CFT4.Gauge.BanachFuchs.actual_fuchs_analytic_solution FA U a K
  obtain ⟨ε,ep,HE⟩:=Metric.mem_nhds_iff.mp AE
  -- Work on a common positive band where the analytic matrix
  -- equals the original physical operator at every charge.
  refine ⟨y,dy,Y,?_,min δ ε,lt_min dp ep,?_⟩
  · intro q;rw [Y0];rfl
  · intro t tp ht
    have J0:=J t (by rw [Real.norm_eq_abs,abs_of_pos tp];exact ht.trans_le (min_le_left ..))
    refine ⟨J0.1,?_⟩
    intro q
    have E:=congrArg (fun v:ParamState=>v q) J0.2
    rw [zero_add] at E
    change t • dy t q=A t q (y t q) at E
    have I:t∈Metric.ball (0:ℝ) ε:=by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos tp];exact ht.trans_le (min_le_right ..)
    rw [HE I q] at E
    exact E
#print axioms actual_param_fuchs_solution
end AdS5CFT4.Gauge.STULongDual
