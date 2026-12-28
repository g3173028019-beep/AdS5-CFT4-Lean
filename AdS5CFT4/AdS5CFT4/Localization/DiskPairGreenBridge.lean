import AdS5CFT4.Localization.DiskPairFarLimit
import AdS5CFT4.Protected.BFGreenChordal
/-! # Exact pullback of the independently derived six-dimensional Newton Green
The closed inverse-propagator shape used for DiskPairFarLimit is precisely
the canonical BF scalar Green of Protected.BFGreenChordal on the two
parallel immersed circles, including the d² separation in the unused
boundary x₃ coordinate. Thus the whole actual product measure integral
uses the previously derived angular Green, rather than an assumed
chordal formula. The physical scalar coupling remains in DiskPairVertex.
-/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DiskPairGreenBridge
open DiskPairKernel DiskPairFarLimit
open AdS5CFT4.Protected.Witten.Contact.Four
open AdS5CFT4.Protected.Witten.BFExchange
def position(R z φ d:ℝ):E4:=WithLp.toLp 2 ![x R z φ,y R z φ,d,0]
theorem position_dist(R T z r φ ψ d:ℝ):
    dist (position T r ψ d) (position R z φ 0)^2=d^2+planeSq R T z r φ ψ:=by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  simp [position,planeSq,Fin.sum_univ_succ]
  ring
theorem literal_green {R T z r φ ψ d:ℝ}(Z:0<z)(U:0<r)(D:0<d):
    green z (position R z φ 0) r (position T r ψ d)=rawGreen R T z r φ ψ d:=by
  have P:position R z φ 0≠position T r ψ d:=by
    intro H
    have V:=congrArg (fun u:E4 ↦u 2) H
    simp [position] at V
    linarith
  rw [green_closed Z U (Or.inr P)]
  unfold rawGreen rawD discriminant B
  have K:E z r (position R z φ 0) (position T r ψ d)=rawE R T z r φ ψ d:=by
    unfold E rawE F
    rw [position_dist]
    ring
  rw [K,show 2*r*z=2*z*r by ring]
def actualDensity(R T d:ℝ)(p:Pair):ℝ:=
    (R/p.1.1^2)*(T/p.2.1^2)*
      green p.1.1 (position R p.1.1 p.1.2 0) p.2.1 (position T p.2.1 p.2.2 d)
theorem actual_exchange {R T d:ℝ}(D:0<d):
    (∫p,actualDensity R T d p ∂pair R T)=exchange R T d:=by
  unfold exchange
  apply integral_congr_ae
  filter_upwards [pair_mem R T] with p P
  unfold actualDensity areaWeighted
  rw [literal_green P.1.1.1 P.2.1.1 D]
theorem actual_far {R T:ℝ}(R0:0<R)(T0:0<T):
    Tendsto (fun e ↦(∫p,actualDensity R T (1/e) p ∂pair R T)/e^4)
      (𝓝[>] (0:ℝ)) (𝓝 (2*R^2*T^2)):=by
  apply (far_exchange R0 T0).congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  rw [actual_exchange (one_div_pos.2 E.out)]
#print axioms actual_exchange
#print axioms actual_far
end AdS5CFT4.Localization.DiskPairGreenBridge
