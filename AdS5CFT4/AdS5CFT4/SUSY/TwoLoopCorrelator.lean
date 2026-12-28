import AdS5CFT4.SUSY.BoxExternalLegs
import AdS5CFT4.SUSY.TwoLoopOrbit

/-! # Position-space 2222 two-loop correlator and the sphere response
The compact diagram integrand, including the nontrivial square weight
1+U+V in the literature, now follows pointwise from the actual box.
Only the identification of these diagrams with the SYM order-a²
correlator is external. No perturbative quantum integrand is postulated
as a Lean axiom. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.SeedGraphs
open BoxPoly IntegratedFrame Localization.MassKernel BoxPeriod Ladder

theorem square_inventory {u v:ℝ}(d:0<disc u v) :
    orbit squareSeed u v=(1+u+v)*UDbox u v^2 := by
  have D':0<disc v u:=by rw [d_sym];exact d
  have U:0<u:=by unfold disc at D';nlinarith only [D',sq_nonneg (1+u-v)]
  have I:0<disc (v/u) u⁻¹:=by rw [discriminant_inv v u U.ne']; positivity
  have C:=box_swap I
  have B:=box_invert D'
  have A:=box_swap d
  unfold orbit order₃ sw iv squareSeed
  dsimp only
  rw [←C,B,←A]
  field_simp [U.ne'] <;> ring

/-- Equation (5.14) at unit a², with its three actual UD ladders. -/
def compactTwo (N:ℕ) (u v:ℝ) := (((N:ℝ)^2-1)/16)*
  ((UDtwo u v+v⁻¹*UDtwo v⁻¹ (u/v)+u⁻¹*UDtwo u⁻¹ (v/u))+
  ((1+u+v)/4)*(UDbox u v)^2)

theorem physical_diagrams (N:ℕ){u v:ℝ}(d:0<disc u v):twoLoop N u v=compactTwo N u v := by
  have V:0<v:=by unfold disc at d;nlinarith only [d,sq_nonneg (1+v-u)]
  have D':0<disc v u:=by rw [d_sym];exact d
  have U:0<u:=by unfold disc at D';nlinarith only [D',sq_nonneg (1+u-v)]
  unfold twoLoop compactTwo
  rw [ladder_inventory U.ne' V.ne',square_inventory d];ring

theorem supported_period {F G:Graph}(h:∀u v,0<disc u v→F u v=G u v) : period F=period G := by
  apply integral_congr_ae;filter_upwards with v
  apply integral_congr_ae;filter_upwards with u
  by_cases d:0<disc u v
  · rw [h u v d]
  · simp [K,Real.sqrt_eq_zero_of_nonpos (not_lt.mp d)]

theorem integrated_correlator (N:ℕ):iTwo (dressing (compactTwo N))= -75/8*((N:ℝ)^2-1)*moment 5 := by
  rw [←two_loop_measured N,area,area,supported_period (F:=compactTwo N) (G:=twoLoop N)
    (fun u v d↦(physical_diagrams N d).symm)]

theorem physical_second_to_sphere {N:ℕ}(N0:0<N) :
    Tendsto (fun s:ℝ↦(Localization.MassModular.G N s-3*s^2*moment 3*Localization.MassPairs.P N 2)/(4*N*s^2)^2)
      (𝓝[≠] 0) (𝓝 (iTwo (dressing (compactTwo N)))) := by
  rw [integrated_correlator,neg_div];exact Localization.MassQuartic.two_loop N0

#print axioms integrated_correlator
#print axioms physical_second_to_sphere
end AdS5CFT4.SUSY.SeedGraphs
