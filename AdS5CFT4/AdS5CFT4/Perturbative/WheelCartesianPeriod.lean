import AdS5CFT4.Perturbative.WheelFullAngles
import AdS5CFT4.Perturbative.WheelRadialMeasure

/-! # Primitive four-dimensional wheel period from the full projective chart

Fix one spoke to length one and rotate its direction to the north pole.
The other three log radii run over ℝ³, with independent angles. All four
rim propagators are original inverse squared Euclidean distances. The
spokes and r³dr Jacobians are explicit, not hidden in the spectral sum.
Coincident-radii strata are removed only AE at the justified interchange. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real Filter Set MeasureTheory
open scoped Chart
set_option linter.unusedSimpArgs false
def edge (a b x:ℝ) :=exp a*exp b*propagator (exp a) (exp b) x
def shell (P:Radii) :=8*angular (edge 0 P.2.1) (edge P.2.1 P.1) (edge 0 P.2.2) (edge P.2.2 P.1)
def separated (P:Radii) :=P.2.1≠0 ∧ P.2.1≠P.1 ∧ P.2.2≠0 ∧ P.2.2≠P.1

theorem separated_ae : ∀ᵐ P:Radii,separated P:=by
  change ∀ᵐ P ∂(volume:Measure ℝ).prod ((volume:Measure ℝ).prod volume),separated P
  apply (Measure.ae_prod_iff_ae_ae (by unfold separated;measurability)).mpr
  apply Eventually.of_forall;intro y
  apply (Measure.ae_prod_iff_ae_ae (by unfold separated;dsimp only;measurability)).mpr
  filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume y] with x X Y
  filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume y] with z Z V
  exact ⟨X,Y,Z,V⟩

theorem angular_scale (a b c d:ℝ) (f g h j:ℝ→ℝ) :
    angular (fun x=>a*f x) (fun x=>b*g x) (fun x=>c*h x) (fun x=>d*j x)=
      (a*b*c*d)*angular f g h j:=by
  unfold angular;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with P;simp [rim_factor];ring
theorem normEdge (a b:ℝ) : edge a b=fun x=>ratio a b*resolvent (ratio a b) x:=by
  funext x;exact physical_edge a b x
theorem pow_ratio (a b:ℝ) (n:ℕ) : (ratio a b)^(n+1)=green ((n:ℝ)+1) (a-b):=by
  unfold ratio green;rw [←exp_natCast_mul];push_cast;congr 1;ring

theorem spectral_shell {P:Radii} (S:separated P) : HasSum (fun n=>radTerm n P) (shell P):=by
  obtain ⟨x0,xy,z0,zy⟩:=S
  let x:=P.2.1;let y:=P.1;let z:=P.2.2
  have ⟨A,B⟩:=ratio_good x0.symm;have ⟨C,D⟩:=ratio_good xy
  have ⟨E,F⟩:=ratio_good z0.symm;have ⟨G,H⟩:=ratio_good zy
  have M:=full_angles A.le B C.le D E.le F G.le H
  let r:=ratio 0 x*ratio x y*ratio 0 z*ratio z y
  have W:=M.mul_left (8*r)
  unfold shell;simp only [normEdge,angular_scale]
  convert W using 1
  · funext n;change 8/((n:ℝ)+1)^2*fourEdges _ x y z=8*r*(r^n/((n:ℝ)+1)^2)
    have J : r^(n+1)=fourEdges ((n:ℝ)+1) x y z:=by
      dsimp [r];simp_rw [mul_pow,pow_ratio]
      unfold fourEdges green;simp only [zero_sub,abs_neg,abs_sub_comm x y,abs_sub_comm z y];ring
    rw [←J,pow_succ];ring
  · dsimp [r,x,y,z];ring

/-- Jacobians d⁴X/π² supply 2e⁴ᵗ per free vertex after angular normalization,
with one factor e⁻²ᵗ from each free spoke. The anchor's spoke is one. -/
def projective (P:Radii) (v:Angles) :=
  let x:=exp P.2.1;let y:=exp P.1;let z:=exp P.2.2
  8*weight v*(x^4*y^4*z^4)/(x^2*y^2*z^2)*
  (propagator 1 x (cosA v)*propagator x y (cosB v)*propagator 1 z (cosC v)*propagator z y (cosD v))
theorem exact_chart (P:Radii) (v:Angles) :
    projective P v=8*onRim (edge 0 P.2.1) (edge P.2.1 P.1) (edge 0 P.2.2) (edge P.2.2 P.1) v:=by
  unfold projective;rw [rim_factor];unfold edge;rw [exp_zero];field_simp <;> ring
theorem actual_slice (P:Radii) : (∫v:Angles,projective P v)=shell P:=by
  unfold shell angular;simp_rw [exact_chart,integral_const_mul]

theorem four_spoke_period :
    Integrable (fun P:Radii=>∫v:Angles,projective P v) ∧
    (∫P:Radii,∫v:Angles,projective P v)=20*Konishi.zeta 5:=by
  have E:(fun P:Radii=>∫v:Angles,projective P v)=ᵐ[volume](fun P:Radii=>∑'n,radTerm n P):=by
    filter_upwards [separated_ae] with P S;rw [actual_slice];exact (spectral_shell S).tsum_eq.symm
  exact ⟨full_positive_sum.1.congr E.symm,(integral_congr_ae E).trans full_positive_sum.2⟩

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.four_spoke_period
