import AdS5CFT4.Gauge.STUCriticalBulkFields
/-! A genuine directional linearization of the original static
STU Einstein, matter and Maxwell equations: the tangent is taken
along an exact family of solutions, not a separately fitted
linearized boundary ansatz. This is on the open exterior. The
ingoing metric has a horizon-fixed pullback R=r−h for each family
member. Coordinate covariance transfers the directional equation
to that chart; no complete arbitrary-perturbation gauge fixing
is asserted here. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter AdS5CFT4.Moduli.STU
open scoped Topology
def Qp(T x:ℝ):Charge:=oneCharge (hPath T x) x
def einResidual(T R x:ℝ)(i j:Ix):ℝ:=
  let Q:=Qp T x
  let M:=MPath T x
  let r:=rPath T R x
  ricci (U Q M 1) (V Q M 1) (W Q 1) r i j-
    exp (-2*V Q M 1 r)*metric (U Q M 1 r) (V Q M 1 r) (W Q 1 r) i j*sourceCoeff Q M 1 r i
def scalarResidual(T R x:ℝ)(i:Fin 3):ℝ:=
  let Q:=Qp T x
  let M:=MPath T x
  let r:=rPath T R x
  scalarLaplacian Q M 1 r i-exp (-2*V Q M 1 r)*
    (scalarForce Q M 1 r i-meanForce Q M 1 r)
def maxwellResidual(T R x:ℝ)(i:Fin 3):ℝ:=
  deriv (fun z=>radialFlux (Qp T x) (MPath T x) 1 z i) (rPath T R x)
def constraintResidual(T R x:ℝ):ℝ:=
  lX (Qp T x) 0 (rPath T R x)+lX (Qp T x) 1 (rPath T R x)+lX (Qp T x) 2 (rPath T R x)
theorem actual_path_mass_nonneg (T x:ℝ):0≤MPath T x:=by unfold MPath;positivity
theorem actual_path_charge_nonneg (T x:ℝ):∀i,0≤Qp T x i:=single_positive _ _
theorem actual_original_residuals {T R:ℝ}(tp:0<T)(Rp:0<R)(x:ℝ):
    (∀ i j,einResidual T R x i j=0)∧(∀ i,scalarResidual T R x i=0)∧
    (∀ i,maxwellResidual T R x i=0)∧constraintResidual T R x=0:=by
  have E:=actual_path_exterior tp Rp (x:=x)
  have Q:=actual_path_charge_nonneg T x
  have M:=actual_path_mass_nonneg T x
  have rp:=E.1
  have dp:0<D (Qp T x) (MPath T x) (rPath T R x):=E.2
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    exact sub_eq_zero.mpr (true_Einstein (by norm_num) rp Q dp M i j)
  · intro i
    exact sub_eq_zero.mpr (true_scalar_EOM (by norm_num) rp Q dp M i)
  · intro i
    exact Maxwell_flux_constant (by norm_num) rp Q i
  · exact true_X_constraint rp Q
theorem true_critical_bulk_direction {T R:ℝ}(tp:0<T)(Rp:0<R):
    (∀ i j,HasDerivAt (fun x=>einResidual T R x i j) 0 criticalX)∧
    (∀ i,HasDerivAt (fun x=>scalarResidual T R x i) 0 criticalX)∧
    (∀ i,HasDerivAt (fun x=>maxwellResidual T R x i) 0 criticalX)∧
    HasDerivAt (constraintResidual T R) 0 criticalX:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rw [show (fun x=>einResidual T R x i j)=(fun _=>0) from funext (fun x=>(actual_original_residuals tp Rp x).1 i j)]
    exact hasDerivAt_const _ _
  · intro i
    rw [show (fun x=>scalarResidual T R x i)=(fun _=>0) from funext (fun x=>(actual_original_residuals tp Rp x).2.1 i)]
    exact hasDerivAt_const _ _
  · intro i
    rw [show (fun x=>maxwellResidual T R x i)=(fun _=>0) from funext (fun x=>(actual_original_residuals tp Rp x).2.2.1 i)]
    exact hasDerivAt_const _ _
  · rw [show constraintResidual T R=(fun _=>0) from funext (fun x=>(actual_original_residuals tp Rp x).2.2.2)]
    exact hasDerivAt_const _ _
#print axioms actual_original_residuals
#print axioms true_critical_bulk_direction
end AdS5CFT4.Gauge.STUCritical
