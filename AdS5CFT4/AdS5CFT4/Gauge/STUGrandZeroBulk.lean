import AdS5CFT4.Gauge.STUGrandZeroGeometry
import AdS5CFT4.Moduli.STUScalarEquations
/-! Exact original Einstein/matter/Maxwell residuals for the
whole charge-parameter curve on its positive-temperature
exterior. Differentiate this exact family; the horizon-fixed
R=r−h chart is a pullback of the same solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero
open Real Set Filter
open scoped Topology
namespace Bulk
open AdS5CFT4.Moduli.STU
def einResidual(K R:ℝ)(x:Charge)(i j:Ix):ℝ:=
  let q:=Q K x
  let z:=r K R x
  ricci (U q (M K) 1) (V q (M K) 1) (W q 1) z i j-
    exp (-2*V q (M K) 1 z)*metric (U q (M K) 1 z) (V q (M K) 1 z) (W q 1 z) i j*
      sourceCoeff q (M K) 1 z i
def scalarResidual(K R:ℝ)(x:Charge)(i:Fin 3):ℝ:=
  let q:=Q K x
  let z:=r K R x
  scalarLaplacian q (M K) 1 z i-exp (-2*V q (M K) 1 z)*
    (scalarForce q (M K) 1 z i-meanForce q (M K) 1 z)
def maxwellResidual(K R:ℝ)(x:Charge)(i:Fin 3):ℝ:=
  deriv (fun z=>radialFlux (Q K x) (M K) 1 z i) (r K R x)
def constraintResidual(K R:ℝ)(x:Charge):ℝ:=
  lX (Q K x) 0 (r K R x)+lX (Q K x) 1 (r K R x)+lX (Q K x) 2 (r K R x)
theorem exact_residuals {K R:ℝ}(hK:0<K)(hR:0<R){x:Charge}(T:0<STUGrandZero.D x):
    (∀i j,einResidual K R x i j=0)∧(∀i,scalarResidual K R x i=0)∧
    (∀i,maxwellResidual K R x i=0)∧constraintResidual K R x=0:=by
  have E:=actual_exterior_pos hK hR T
  have Q0:=Q_nn K x
  have M0:0≤M K:=by unfold M;positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    exact sub_eq_zero.mpr (true_Einstein (by norm_num) E.1 Q0 E.2 M0 i j)
  · intro i
    exact sub_eq_zero.mpr (true_scalar_EOM (by norm_num) E.1 Q0 E.2 M0 i)
  · intro i
    exact Maxwell_flux_constant (by norm_num) E.1 Q0 i
  · exact true_X_constraint E.1 Q0
theorem eventual_temperature {x z:Charge}(T:0<STUGrandZero.D x):
    ∀ᶠt in 𝓝 (0:ℝ),0<STUGrandZero.D (path x z t):=by
  have C:ContinuousAt (fun t=>STUGrandZero.D (path x z t)) 0:=(D_jet x z).continuousAt
  exact C.tendsto.eventually (Ioi_mem_nhds (show 0<STUGrandZero.D (path x z 0) by simpa using T))
theorem original_linearized_rows {K R:ℝ}(hK:0<K)(hR:0<R){x z:Charge}(T:0<STUGrandZero.D x):
    (∀i j,HasDerivAt (fun t=>einResidual K R (path x z t) i j) 0 0)∧
    (∀i,HasDerivAt (fun t=>scalarResidual K R (path x z t) i) 0 0)∧
    (∀i,HasDerivAt (fun t=>maxwellResidual K R (path x z t) i) 0 0)∧
    HasDerivAt (fun t=>constraintResidual K R (path x z t)) 0 0:=by
  have E:=eventual_temperature (z:=z) T
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (E.mono (fun t H=>(exact_residuals hK hR H).1 i j))
  · intro i
    exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (E.mono (fun t H=>(exact_residuals hK hR H).2.1 i))
  · intro i
    exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (E.mono (fun t H=>(exact_residuals hK hR H).2.2.1 i))
  · exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (E.mono (fun t H=>(exact_residuals hK hR H).2.2.2))
#print axioms exact_residuals
#print axioms original_linearized_rows
end Bulk
end AdS5CFT4.Gauge.STUGrandZero
