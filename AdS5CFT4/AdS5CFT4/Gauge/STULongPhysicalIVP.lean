import AdS5CFT4.Gauge.STULongStateReadout
import AdS5CFT4.Gauge.STULongConstraintPositive
/-! Exact fifteen-dimensional first-order IVP equivalence for
the actual unequal three-charge longitudinal mode, on the
nonexceptional constraint-determinant domain. Ordinary local
existence/smoothness and global horizon–UV matching are distinct. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Finset AdS5CFT4.Moduli.STU
open scoped BigOperators Topology
theorem x2_acc_from_two{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)
    (J:GenuineAt P r)(Jn:∀ᶠ t in 𝓝 r,GenuineAt P t)(L:ℝ)
    (X0:deriv (P.ξD 0) r=scalarAcceleration (cartanData P 0) r L (projectC (fun j=>cartanForce P j r) 0))
    (X1:deriv (P.ξD 1) r=scalarAcceleration (cartanData P 1) r L (projectC (fun j=>cartanForce P j r) 1)):
    deriv (P.ξD 2) r=scalarAcceleration (cartanData P 2) r L (projectC (fun j=>cartanForce P j r) 2):=by
  have Q0:∑i:N,(matterAt P r).xp i=0:=by rw [matterAt_physical E hr];exact actual_XD_trace Q r
  have D:=dependent_accel (P.M r) (matterAt P r) P.s P.k (profileState P r) (metricDr (modeAt P r)) L Q0
  rw [state_matches_trim P r J] at D
  rw [(accTrim (P.M r) (matterAt P r) (modeAt P r) _ L 2).2.1,
      (accTrim (P.M r) (matterAt P r) (modeAt P r) _ L 0).2.1,
      (accTrim (P.M r) (matterAt P r) (modeAt P r) _ L 1).2.1] at D
  simp_rw [x_acc_read P r L J] at D
  rw [←X0,←X1] at D
  have T:=true_trace_DD P r Jn J
  simp only [Fin.sum_univ_three] at T
  rw [D];linear_combination T
def stateOp(P:CoupledProfile)(Q:Charge)(h r:ℝ):State15:=
  stateRHS (P.M r) (physicalBGJet Q (horizonM Q h) r) (matterAt P r)
    (matterLogD Q (horizonM Q h) r) (fun i=>axionLogD Q (horizonM Q h) i r)
    P.s P.k (profileState P r)
def consAt(P:CoupledProfile)(Q:Charge)(h r:ℝ):Prop:=
  ∀R:ℂ→ₗ[ℝ]ℝ,actualCon (P.M r) (physicalBGJet Q (horizonM Q h) r) (matterAt P r) (modeAt P r) R
theorem state_equivalence{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)
    (J:GenuineAt P r)(Jn:∀ᶠ t in 𝓝 r,GenuineAt P t)
    (hn:conDet (P.M r) (physicalBGJet Q (horizonM Q h) r) P.s (Complex.I*P.k)≠0):
    consAt P Q h r ∧ (actualScalarCondition P r∧actualAxionCondition P r)↔
      HasDerivAt (profileState P) (stateOp P Q h r) r:=by
  let B:=physicalBGJet Q (horizonM Q h) r
  let L:=matterLogD Q (horizonM Q h) r
  let Lq:=fun i:N=>axionLogD Q (horizonM Q h) i r
  have HR:stateOp P Q h r=
    ![(metricSolved P B r).u,(metricSolved P B r).v,(metricSolved P B r).w,
    P.φD r,bAccelPoint (P.M r) (matterAt P r) (modeAt P r) (metricSolved P B r) L,
    P.ξD 0 r,xAccelPoint (P.M r) (matterAt P r) (modeAt P r) (metricSolved P B r) L 0,
    P.ξD 1 r,xAccelPoint (P.M r) (matterAt P r) (modeAt P r) (metricSolved P B r) L 1,
    P.ψD 0 r,axAccelPoint (P.M r) (matterAt P r) (modeAt P r) (Lq 0) 0,
    P.ψD 1 r,axAccelPoint (P.M r) (matterAt P r) (modeAt P r) (Lq 1) 1,
    P.ψD 2 r,axAccelPoint (P.M r) (matterAt P r) (modeAt P r) (Lq 2) 2]:=
    stateRHS_read P B r L Lq J
  have M:(consAt P Q h r)↔metricDr (modeAt P r)=metricSolved P B r:=
    actual_metric_first_order (P.M r) B (matterAt P r) (modeAt P r) hn
  rw [M,physical_matter_ODE E hr hp qp J]
  constructor
  · rintro ⟨D,A0,X,A⟩
    have O:profileDr P r=stateOp P Q h r:=by
      rw [HR,←D,b_acc_read P r L J,x_acc_read P r L J 0,x_acc_read P r L J 1]
      simp_rw [ax_acc_read]
      unfold profileDr metricDr modeAt
      funext i;fin_cases i <;>norm_num
      · exact A0
      · exact X 0
      · exact X 1
      · exact A 0
      · exact A 1
      · exact A 2
    rw [←O];exact actual_profile_jet P r J
  · intro D0
    have O:profileDr P r=stateOp P Q h r:=(actual_profile_jet P r J).unique D0
    rw [HR] at O
    have D:metricDr (modeAt P r)=metricSolved P B r:=by
      apply triple_ext
      · exact congrArg (fun d=>d (0:Fin 15)) O
      · exact congrArg (fun d=>d (1:Fin 15)) O
      · exact congrArg (fun d=>d (2:Fin 15)) O
    rw [←D,b_acc_read P r L J,x_acc_read P r L J 0,x_acc_read P r L J 1] at O
    simp_rw [ax_acc_read] at O
    have X0:deriv (P.ξD 0) r=scalarAcceleration (cartanData P 0) r L (projectC (fun j=>cartanForce P j r) 0):=congrArg (fun d=>d (6:Fin 15)) O
    have X1:deriv (P.ξD 1) r=scalarAcceleration (cartanData P 1) r L (projectC (fun j=>cartanForce P j r) 1):=congrArg (fun d=>d (8:Fin 15)) O
    have X2:=x2_acc_from_two E hr J Jn L X0 X1
    refine ⟨D,?_,?_,?_⟩
    · exact congrArg (fun d=>d (4:Fin 15)) O
    · intro i;fin_cases i
      · exact X0
      · exact X1
      · exact X2
    · intro i;fin_cases i
      · exact congrArg (fun d=>d (10:Fin 15)) O
      · exact congrArg (fun d=>d (12:Fin 15)) O
      · exact congrArg (fun d=>d (14:Fin 15)) O
#print axioms state_equivalence
end AdS5CFT4.Gauge.STULongDual
