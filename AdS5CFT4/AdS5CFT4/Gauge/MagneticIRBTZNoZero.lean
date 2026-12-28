import AdS5CFT4.Gauge.MagneticIRBTZSturm

/-! Static physical source-free obstruction of the positive-mass
Cartan topological modes in the finite-T BTZ throat. The argument
uses the actual Sturm flux (x U')'=a²U/(1+x) and the actual boundary
work x U U'. It needs regular horizon and no sourced UV flux, not a
claim about the full retarded QNM spectrum or charged 5D geometry. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR
open Real Set Filter
open scoped Topology

def work (U:ℝ→ℝ) (x:ℝ) : ℝ := U x*(x*deriv U x)

def staticEq (s:ℝ) (U:ℝ→ℝ) : Prop :=
  ∀ x∈Ioi (0:ℝ), DifferentiableAt ℝ U x ∧
    HasDerivAt (fun y=>y*deriv U y) (s*U x/(1+x)) x

theorem actual_work {s:ℝ} {U:ℝ→ℝ} (E:staticEq s U) {x:ℝ} (hx:0<x) :
    HasDerivAt (work U) (x*(deriv U x)^2+s*(U x)^2/(1+x)) x := by
  have h:=((E x hx).1.hasDerivAt.mul (E x hx).2)
  apply h.congr_deriv
  ring

theorem work_monotone {s:ℝ} (hs:0<s) {U:ℝ→ℝ} (E:staticEq s U) :
    MonotoneOn (work U) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
  · intro x hx
    exact (actual_work E hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (actual_work E hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    change 0<x at hx
    rw [(actual_work E hx).deriv]
    positivity

theorem no_static_mode {s:ℝ} (hs:0<s) {U:ℝ→ℝ} (E:staticEq s U)
    (low:Tendsto (work U) (𝓝[>] 0) (𝓝 0))
    (high:Tendsto (work U) atTop (𝓝 0)) (x:ℝ) (hx:0<x) : U x=0 := by
  have M:=work_monotone hs E
  have Z(y:ℝ) (hy:0<y):work U y=0:=by
    apply le_antisymm
    · apply ge_of_tendsto high
      filter_upwards [eventually_ge_atTop y] with z hz
      exact M hy (hy.trans_le hz) hz
    · apply le_of_tendsto low
      filter_upwards [Ioo_mem_nhdsGT hy] with z hz
      exact M hz.1 hy hz.2.le
  have D:(work U)=ᶠ[𝓝 x] (fun _=>0):=
    (eventually_gt_nhds hx).mono fun y hy=>Z y hy
  have d0:=((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq D).deriv
  rw [(actual_work E hx).deriv] at d0
  have h0:0≤x*(deriv U x)^2:=by positivity
  have h1:0≤s*(U x)^2/(1+x):=by positivity
  by_contra hne
  have h2:0<s*(U x)^2/(1+x):=by positivity
  linarith

theorem regular_work {U:ℝ→ℝ} {u d:ℝ}
    (hU:Tendsto U (𝓝[>] 0) (𝓝 u))
    (hD:Tendsto (deriv U) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (work U) (𝓝[>] 0) (𝓝 0) := by
  have x:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have A:=hU.mul (x.mul hD)
  change Tendsto (fun x=>U x*(x*deriv U x)) (𝓝[>] 0) (𝓝 0)
  simpa using A

theorem normalizable_work {U:ℝ→ℝ}
    (hU:Tendsto U atTop (𝓝 0))
    (hF:Tendsto (fun x=>x*deriv U x) atTop (𝓝 0)) :
    Tendsto (work U) atTop (𝓝 0) := by
  change Tendsto (fun x=>U x*(x*deriv U x)) atTop (𝓝 0)
  simpa using hU.mul hF

/-- Direct consequence for the actual original Maxwell–CS modes,
with explicit horizon C¹ limits and normalizable massive UV flux. -/
theorem actual_no_zero {ell H mu:ℝ} (he:0<ell) (hH:0<H) (hm:mu≠0)
    {a b:ℝ→ℝ} (E:originalEigen ell H mu a b) {u d:ℝ}
    (low:Tendsto (compact ell H a) (𝓝[>] 0) (𝓝 u))
    (lowD:Tendsto (deriv (compact ell H a)) (𝓝[>] 0) (𝓝 d))
    (high:Tendsto (compact ell H a) atTop (𝓝 0))
    (highF:Tendsto (fun x=>x*deriv (compact ell H a) x) atTop (𝓝 0))
    (x:ℝ) (hx:0<x) : compact ell H a x=0 := by
  apply no_static_mode (s:=(mu*ell)^2/4) (by positivity)
    (U:=compact ell H a) _
    (regular_work low lowD) (normalizable_work high highF) x hx
  intro y hy
  refine ⟨(compact_jet hH hy E).differentiableAt,?_⟩
  apply (compact_equation he hH hy E).congr_deriv
  ring

#print axioms no_static_mode
#print axioms actual_no_zero
end AdS5CFT4.Gauge.MagneticIR
