import AdS5CFT4.Gauge.STULongParamUVResponseContinuity
import Mathlib.Topology.Algebra.Group.Matrix
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.UniformRadial
open scoped Topology BigOperators
theorem actual_param_response_basis:
    ∃B:(q:ParamQ)→IngoingBasis (paramQ q) 1 (param_charge_pos q) 2 4,
      Continuous (fun q=>sourceMatrix (B q)) ∧ Continuous (fun q=>sourceEvans (B q)) ∧ Continuous (fun q=>finiteResponseMatrix (B q)):=by
  classical
  let M(j:Fin 6):ParamMode (horizonUnit j):=(actual_param_global_modes (horizonUnit j)).some
  have S(j:Fin 6):=actual_param_response_continuous (M j)
  choose src resp SC RC SL RL using S
  let δ:=Finset.univ.inf' Finset.univ_nonempty (fun j:Fin 6=>(M j).δ)
  have dp:0<δ:=by unfold δ;rw [Finset.lt_inf'_iff];exact fun j _=>(M j).δpos
  have MM(j:Fin 6)(q:ParamQ):EqOn ((M j).u q) (frobState (paramQ q) 1 2 (fun t=>(M j).y t q)) (Ioo 1 (1+δ)):=by
    intro r R
    have D:δ≤(M j).δ:=Finset.inf'_le _ (Finset.mem_univ j)
    exact (M j).matched q ⟨R.1,by linarith [R.2]⟩
  let B(q:ParamQ):IngoingBasis (paramQ q) 1 (param_charge_pos q) 2 4:=
    ⟨fun j t=>(M j).y t q,fun j=>(M j).u q,fun j=>family_eval_analytic (M j).analytic q,
      fun j=>(M j).seed q,fun j=>(M j).evolution q,δ,dp,fun j=>MM j q,
      fun j=>src j q,fun j=>resp j q,fun j=>SL j q,fun j=>RL j q⟩
  have C:Continuous (fun q=>sourceMatrix (B q)):=by
    apply continuous_pi;intro i;apply continuous_pi;intro j
    change Continuous (fun q=>physicalSourceL 2 (I*4) (src j q) i)
    exact ((continuous_pi_iff.mp (((physicalSourceL 2 (I*4)).continuous_of_finiteDimensional).comp (SC j))) i)
  have R:Continuous (fun q=>finiteResponseMatrix (B q)):=by
    apply continuous_pi;intro i;apply continuous_pi;intro j
    change Continuous (fun q=>resp j q i)
    exact (continuous_pi_iff.mp (RC j)) i
  exact ⟨B,C,C.matrix_det,R⟩
theorem actual_param_evans_basis:
    ∃B:(q:ParamQ)→IngoingBasis (paramQ q) 1 (param_charge_pos q) 2 4,
      Continuous (fun q=>sourceMatrix (B q)) ∧ Continuous (fun q=>sourceEvans (B q)):=by
  obtain ⟨B,C,D,_⟩:=actual_param_response_basis
  exact ⟨B,C,D⟩
#print axioms actual_param_response_basis
#print axioms actual_param_evans_basis
end AdS5CFT4.Gauge.STULongDual
