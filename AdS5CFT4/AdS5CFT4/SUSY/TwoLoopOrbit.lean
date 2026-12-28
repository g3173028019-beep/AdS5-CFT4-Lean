import AdS5CFT4.SUSY.MeasuredGraphSeeds
import AdS5CFT4.Localization.MassQuartic

/-! # All external-ordering periods and the two-loop finite-rank sphere test
Retain the three external orders of each Feynman topology separately.
Their integrals coincide by proven Jacobians of the genuinely L¹
cross-ratio density. This does not replace the full correlator by
a planar approximation or infer graph color coefficients from localization.
The assigned common Born color factor and relative 1/4 square-diagram
coefficient are the physical two-loop insertion input (DGW 5.14–15).
-/
open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.SeedGraphs
open IntegratedFrame BoxPeriod Ladder Localization.MassKernel

def order₃ (F:Graph) := sw (iv (sw F))
def orbit (F:Graph) (u v:ℝ) := F u v + sw F u v + order₃ F u v

theorem third_good {F:Graph}(M:MGraph F)(I:good F) : good (order₃ F) :=
  swap_ok (inv_ok (meas_sw M) (swap_ok I))
theorem third_period {F:Graph}(M:MGraph F)(I:good F) : period (order₃ F)=period F := by
  rw [order₃,swap_period (inv_ok (meas_sw M) (swap_ok I)),inv_period,swap_period I]

theorem joint_period {F:Graph}(I:good F) : period F=∫x,pair F x ∂half.prod half :=
  (integral_prod (pair F) I).symm
theorem add_good {F G:Graph}(I:good F)(J:good G):good (fun u v↦F u v+G u v) := by
  apply (I.add J).congr;apply ae_of_all;intro x;change pair F x+pair G x=_
  unfold pair;ring
theorem smul_good {F:Graph}(c:ℝ)(I:good F):good (fun u v↦c*F u v) := by
  apply (I.const_mul c).congr;apply ae_of_all;intro x;change c*pair F x=_
  unfold pair;ring
theorem add_period {F G:Graph}(I:good F)(J:good G):
    period (fun u v↦F u v+G u v)=period F+period G := by
  rw [joint_period (add_good I J),joint_period I,joint_period J,←integral_add I J]
  apply integral_congr_ae;apply ae_of_all;intro x;unfold pair;ring
theorem smul_period {F:Graph}(c:ℝ)(I:good F):period (fun u v↦c*F u v)=c*period F := by
  rw [joint_period (smul_good c I),joint_period I,←integral_const_mul]
  apply integral_congr_ae;apply ae_of_all;intro x;unfold pair;ring
theorem orbit_good {F:Graph}(M:MGraph F)(I:good F):good (orbit F) := add_good (add_good I (swap_ok I)) (third_good M I)
theorem orbit_period {F:Graph}(M:MGraph F)(I:good F):period (orbit F)=3*period F := by
  unfold orbit;rw [add_period (add_good I (swap_ok I)) (third_good M I),add_period I (swap_ok I),swap_period I,third_period M I];ring

/-- The ladder routing in (5.15) is an exact algebraic unfolding, with no
symmetry of the individual two-loop graph required. -/
theorem ladder_inventory {u v:ℝ}(U:u≠0)(V:v≠0):
    orbit ladderSeed u v=UDtwo u v + v⁻¹*UDtwo v⁻¹ (u/v)+u⁻¹*UDtwo u⁻¹ (v/u) := by
  unfold orbit order₃ sw iv ladderSeed
  dsimp only;rw [inv_inv,show (v/u)/u⁻¹=v by field_simp [U]]
  field_simp <;> ring

def twoLoop (N:ℕ) (u v:ℝ) := (((N:ℝ)^2-1)/16)*(orbit ladderSeed u v+(1/4)*orbit squareSeed u v)

theorem two_loop_measured (N:ℕ):iTwo (dressing (twoLoop N))= -75/8*((N:ℝ)^2-1)*moment 5 := by
  have A:=ladder_measured;have B:=square_measured
  rw [area] at A B
  rw [area]
  unfold twoLoop
  rw [smul_period _ (add_good (orbit_good lm ladder_good) (smul_good _ (orbit_good sm square_good))),
      add_period (orbit_good lm ladder_good) (smul_good _ (orbit_good sm square_good)),smul_period _ (orbit_good sm square_good),
      orbit_period lm ladder_good,orbit_period sm square_good]
  linear_combination (((N:ℝ)^2-1)/16)*3*A+(((N:ℝ)^2-1)/16)*(3/4)*B

theorem second_to_sphere {N:ℕ}(N0:0<N) :
    Tendsto (fun s:ℝ↦(Localization.MassModular.G N s-3*s^2*moment 3*Localization.MassPairs.P N 2)/(4*N*s^2)^2)
      (𝓝[≠] 0) (𝓝 (iTwo (dressing (twoLoop N)))) := by
  rw [two_loop_measured,neg_div];exact Localization.MassQuartic.two_loop N0

#print axioms two_loop_measured
#print axioms second_to_sphere
end AdS5CFT4.SUSY.SeedGraphs
