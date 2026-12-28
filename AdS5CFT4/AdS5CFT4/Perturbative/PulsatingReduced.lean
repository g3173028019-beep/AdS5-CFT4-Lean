import AdS5CFT4.Perturbative.CircularFluctGeometry

/-! # Pulsating S² as a constrained section of the actual S³ metric
Use the already measured embedded angular chart p=π/2−θ, a=b=φ/2.
This gives (sinθ exp iφ, cosθ) in two complex planes, including collapse
points as regular Cartesian fields; the full angular metric is not assumed.
Classical sigma-model normalization T=L²/α' and t=κτ. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Pulse
open Real Penrose
set_option linter.unusedSimpArgs false

def sectionX (q p : ℝ) : Four := CircularFluct.chart (π/2-q) (p/2) (p/2)
def sectionV (q p x y : ℝ) : Four := CircularFluct.tangent (π/2-q) (p/2) (p/2) (-x) (y/2) (y/2)

theorem trig (q : ℝ) : cos (2*(π/2-q))= -cos (2*q) := by
  rw [show 2*(π/2-q)=π-2*q by ring,Real.cos_pi_sub]

theorem metric (q p x y u v : ℝ) :
    d4 (sectionV q p x y) (sectionV q p u v)=x*u+sin q^2*y*v := by
  rw [sectionV,sectionV,CircularFluct.true_metric]
  unfold CircularFluct.metric
  rw [trig,Real.cos_two_mul]
  linear_combination (-(y*v))*(Real.sin_sq_add_cos_sq q)

theorem sphere_unit (q p : ℝ) : d4 (sectionX q p) (sectionX q p)=1 := by
  simp [sectionX,CircularFluct.chart,d4,Fin.sum_univ_four,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub]
  linear_combination sin q^2*Real.sin_sq_add_cos_sq p+Real.sin_sq_add_cos_sq q

theorem seam (q s : ℝ) (m : ℤ) : sectionX q ((m:ℝ)*(s+2*π))=sectionX q ((m:ℝ)*s) := by
  have E (φ : ℝ) : sectionX q φ=![sin q*cos φ,sin q*sin φ,cos q,0] := by
    funext j;fin_cases j <;> simp [sectionX,CircularFluct.chart,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub] <;> ring
  rw [E,E,mul_add,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

def lag (T κ q m v : ℝ) := T/2*(-κ^2+v^2-m^2*sin q^2)
theorem actual_lag (T κ q m v : ℝ) :
    T*(-κ^2/2+CircularFluct.lag (π/2-q) (-v) 0 0 0 (m/2) (m/2))=lag T κ q m v := by
  simp only [CircularFluct.lag,CircularFluct.metric,Real.cos_two_mul,Real.cos_pi_div_two_sub,lag]
  ring

theorem virasoro (κ q m v : ℝ) :
    d4 (sectionV q 0 v 0) (sectionV q 0 0 m)=0 ∧
    (-κ^2+d4 (sectionV q 0 v 0) (sectionV q 0 v 0)+
       d4 (sectionV q 0 0 m) (sectionV q 0 0 m)=0 ↔ v^2+m^2*sin q^2=κ^2) := by
  simp [metric]
  constructor <;> intro h <;> nlinarith [h]

/-- Reduced canonical polar momentum and minus the physical energy are obtained
from literal Polyakov density differentiation; no oscillator spectrum assumed. -/
theorem momenta (T κ q m v : ℝ) :
    HasDerivAt (fun p=>lag T p q m v) (-T*κ) κ ∧
    HasDerivAt (fun p=>lag T κ q m p) (T*v) v ∧
    HasDerivAt (fun p=>lag T κ p m v) (-T*m^2*sin q*cos q) q := by
  refine ⟨?_,?_,?_⟩
  · convert ((((hasDerivAt_id κ).pow 2).neg.add_const (v^2-m^2*sin q^2)).const_mul (T/2)) using 1 <;> (try funext p) <;> simp [lag] <;> try ring <;> simp
  · convert ((((hasDerivAt_id v).pow 2).add_const (-κ^2-m^2*sin q^2)).const_mul (T/2)) using 1 <;> (try funext p) <;> simp [lag] <;> try ring <;> simp
  · convert ((((hasDerivAt_sin q).pow 2).const_mul (-m^2)).add_const (-κ^2+v^2)).const_mul (T/2) using 1 <;> (try funext p) <;> simp [lag] <;> try ring <;> simp

end AdS5CFT4.Perturbative.Pulse
#print axioms AdS5CFT4.Perturbative.Pulse.metric
#print axioms AdS5CFT4.Perturbative.Pulse.actual_lag
#print axioms AdS5CFT4.Perturbative.Pulse.momenta
