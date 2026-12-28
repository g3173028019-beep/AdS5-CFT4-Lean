import AdS5CFT4.SUSY.TwoLoopCorrelator

/-! # The independent fourth-mass integrated functional at one loop
Use the position-space 32/π all-radius functional with its extra true
box and full 1+U+V polynomial [Chester–Pufu, eq. (2.16)]. Apply it
to the explicitly normalized separated-point graph, not to a holomorphic
Taylor coefficient or to an undetermined contact term. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.SUSY.FourthWard
open SeedGraphs IntegratedFrame BoxPeriod Localization.BoxAngular Localization.BoxParameter Localization.MassKernel

def iFour (T:ℝ→ℝ→ℝ) := 32/π*∫r in Ioi (0:ℝ),∫θ,
  r^3*sin θ^2/(D r θ)^2*((1+D r θ+r^2)*smallBox r θ)*T r θ ∂angles

def born (N:ℕ)(u v:ℝ):= -(((N:ℝ)^2-1)/8)*UDbox u v

theorem block_form (F:Graph):iFour (dressing F)= -4*iTwo
    (dressing (fun u v↦(1+u+v)*UDbox u v*F u v)) := by
  have H (r θ:ℝ):r^3*sin θ^2/(D r θ)^2*((1+D r θ+r^2)*smallBox r θ)*dressing F r θ=
      r^3*sin θ^2/(D r θ)^2*dressing (fun u v↦(1+u+v)*UDbox u v*F u v) r θ:=by
    unfold dressing;dsimp only;rw [bchart];ring
  unfold iFour iTwo;rw [show (32:ℝ)/π= -4*(-8/π) by ring]
  simp_rw [H];ring

theorem fourth_born (N:ℕ):iFour (dressing (born N))= -60*((N:ℝ)^2-1)*moment 5 := by
  rw [block_form,area]
  have Q:=square_measured;rw [area] at Q
  let c:= -(((N:ℝ)^2-1)/8)
  rw [supported_period (G:=fun u v↦c*orbit squareSeed u v)
    (fun u v d↦by rw [square_inventory d];unfold born c;ring),
    smul_period c (orbit_good sm square_good),orbit_period sm square_good]
  unfold c;linear_combination (3/2*((N:ℝ)^2-1))*Q

#print axioms fourth_born
end AdS5CFT4.SUSY.FourthWard
