import AdS5CFT4.SUSY.FiniteSchurPhysicalSpeed
/-! A literal finite physical leg along the true local marginal
trajectory. The at-point certificate lists the independently
checked equation, normalization, measured marginal derivative
and gap hypotheses. These are precisely the conditions used
for finite-coupling OPE variation. -/
noncomputable section
open BigOperators Matrix Filter Real
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

structure MarginalLeg (I:Type*) where
  H:ℝ→HMat I
  C:ℝ→HMat I
  E:ℝ→ℝ
  v:ℝ→Option I→ℂ
  g:ℝ

structure LegAt(A:MarginalLeg I)(t:ℝ) where
  gpos:0<A.g
  hermitian:(A.H t).IsHermitian
  eigen:∀ᶠ s in 𝓝 t,A.H s *ᵥ A.v s=(A.E s:ℂ) • A.v s
  normalized:∀ᶠ s in 𝓝 t,normVecSq (A.v s)=1
  source:∀i j,HasDerivAt (fun s=>A.H s i j) (marginalMatrix (A.C t) i j) t
  energy:HasDerivAt A.E (-(2*π^2)*(mixedRead (A.v t) (A.C t) (A.v t)).re) t
  state:∀i,DifferentiableAt ℝ (fun s=>A.v s i) t
  gap:∀i,A.g≤|seedEnergy (A.H t)-compE (A.H t) hermitian i|
  coupling:∑i,couplingWeight (measuredCoupling (A.H t) hermitian) i≤A.g^2/16
  window:A.E t∈FiniteSchur.window (seedEnergy (A.H t)) A.g

theorem actual_leg_speed(A:MarginalLeg I)(t:ℝ)(L:LegAt A t):
    stateSize (horizontalVec A.v t)≤(16*π^2/(3*A.g))*stateSize (A.C t *ᵥ A.v t):=
  actual_physical_horizontal_speed A.H A.C A.E A.v t _ A.g L.gpos L.hermitian
    L.eigen L.normalized.self_of_nhds L.energy L.source L.state L.gap L.coupling L.window

#print axioms actual_leg_speed
end AdS5CFT4.SUSY.FiniteSchur
