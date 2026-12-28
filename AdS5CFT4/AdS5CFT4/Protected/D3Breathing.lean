import AdS5CFT4.Protected.D3RadialRouthian

/-! # Reduced positive-radius D3 breathing mode at fixed charge
Exact second-order factorization with continuous coefficients. δs changes the
squared wrapped radius, ν=ds/dτ. Both branches have the same radial frequency
ωL=2; at the maximal S⁵ giant s=1 the coordinate expansion is singular and
we do not extrapolate to that endpoint. -/
noncomputable section
namespace AdS5CFT4.Protected.D3
open Real Filter
open scoped Topology

def kinetic (A χ ν : ℝ) := A*χ/(1+sqrt (1-χ*ν^2))
def stiffnessS (s p : ℝ) := (s/(1-s))/(sphereH s p+p)
def stiffnessA (s p : ℝ) := s/(adsH s p+p+2*s^2)

private theorem kinetic_identity {A χ ν : ℝ} (ht : 0≤1-χ*ν^2) :
    kinetic A χ ν*ν^2 = A*(1-sqrt (1-χ*ν^2)) := by
  have e := Real.sq_sqrt ht
  have hn : 0<1+sqrt (1-χ*ν^2) := by positivity
  unfold kinetic
  set Q := sqrt (1-χ*ν^2)
  field_simp [hn.ne']
  linear_combination A*e

theorem exact_sphere {s p ν : ℝ} (hs : 0<s) (h1 : s<1) (hp : 0<p) (ht : 0≤1-chiS s*ν^2) :
    sphereR s p ν+p = kinetic (sphereH s p) (chiS s) ν*ν^2 - stiffnessS s p*(s-p)^2 := by
  have hn : 0<sphereH s p+p := by linarith [(sphere_bound hs h1 hp.le).1]
  have q := sphere_gap hs h1 hp
  have Q : stiffnessS s p*(s-p)^2=sphereH s p-p := by
    rw [stiffnessS,(eq_div_iff hn.ne').mpr q];ring
  rw [kinetic_identity ht,Q,sphereR];ring

theorem exact_ads {s p ν : ℝ} (hs : 0<s) (hp : 0<p) (ht : 0≤1-chiA s*ν^2) :
    adsR s p ν+p = kinetic (adsH s p+s^2) (chiA s) ν*ν^2 - stiffnessA s p*(s-p)^2 := by
  have hn : 0<adsH s p+p+2*s^2 := by linarith [(ads_bound hs hp.le).1,sq_nonneg s]
  have q := ads_gap hs hp
  have Q : stiffnessA s p*(s-p)^2=adsH s p-p := by
    rw [stiffnessA,(eq_div_iff hn.ne').mpr q];ring
  rw [kinetic_identity ht,Q,adsR];ring

/-- Coefficients of ν² and (s−p)² at the actual stationary brane. -/
theorem sphere_coefficients {p : ℝ} (hp : 0<p) (h1 : p<1) :
    kinetic (sphereH p p) (chiS p) 0 = 1/(8*(1-p)) ∧
    stiffnessS p p = 4/(8*(1-p)) := by
  simp only [kinetic,stiffnessS,(sphere_bound hp h1 hp.le).2.mpr rfl,chiS,
    zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero,Real.sqrt_one]
  constructor <;> field_simp [hp.ne',show 1-p≠0 by linarith] <;> ring

theorem ads_coefficients {p : ℝ} (hp : 0<p) :
    kinetic (adsH p p+p^2) (chiA p) 0 = 1/(8*(1+p)) ∧
    stiffnessA p p = 4/(8*(1+p)) := by
  simp only [kinetic,stiffnessA,(ads_bound hp hp.le).2.mpr rfl,chiA,zero_pow (by decide : (2:ℕ)≠0),
    mul_zero,sub_zero,Real.sqrt_one]
  constructor <;> field_simp [hp.ne'] <;> ring

theorem sphere_continuity {p : ℝ} (hp : 0<p) (h1 : p<1) :
    ContinuousAt (fun z : ℝ×ℝ => kinetic (sphereH z.1 p) (chiS z.1) z.2) (p,0) ∧
    ContinuousAt (fun s => stiffnessS s p) p := by
  have hn : 1-p≠0 := by linarith
  have hH : sphereH p p+p ≠0 := by rw [(sphere_bound hp h1 hp.le).2.mpr rfl];positivity
  have hc : ContinuousAt (fun s => sphereH s p) p := by unfold sphereH;fun_prop (disch:=assumption)
  constructor
  · unfold kinetic chiS
    fun_prop (disch:=first | positivity | assumption | simp [hp.ne',hn])
  · unfold stiffnessS;fun_prop (disch:=first | positivity | assumption)

theorem ads_continuity {p : ℝ} (hp : 0<p) :
    ContinuousAt (fun z : ℝ×ℝ => kinetic (adsH z.1 p+z.1^2) (chiA z.1) z.2) (p,0) ∧
    ContinuousAt (fun s => stiffnessA s p) p := by
  have hH : adsH p p+p+2*p^2 ≠0 := by rw [(ads_bound hp hp.le).2.mpr rfl];positivity
  constructor
  · unfold kinetic chiA adsH;fun_prop (disch:=first | positivity | simp [hp.ne'])
  · have hc : ContinuousAt (fun s => adsH s p) p := by unfold adsH;fun_prop
    have hden : ContinuousAt (fun s : ℝ => adsH s p+p+2*s^2) p :=
      (hc.add continuousAt_const).add (continuousAt_const.mul (continuousAt_id.pow 2))
    exact continuousAt_id.div hden hH

/-- Quadratic homogeneous-mode action β(v²−4x²). β>0 on each interior BPS
branch; directly computing the Euler–Lagrange equation gives η''+4η=0. -/
def quadratic (β x v : ℝ) := β*(v^2-4*x^2)
theorem radial_equation {β : ℝ} (hb : 0<β) (η : ℝ→ℝ) (t : ℝ) (hd : DifferentiableAt ℝ (deriv η) t) :
    (deriv (fun u => deriv (fun v => quadratic β (η u) v) (deriv η u)) t =
      deriv (fun x => quadratic β x (deriv η t)) (η t)) ↔ deriv (deriv η) t+4*η t=0 := by
  have v (x y : ℝ) : deriv (fun u=>quadratic β x u) y=β*(2*y) := by
    simpa [quadratic] using ((((hasDerivAt_pow 2 y).sub_const (4*x^2)).const_mul β).deriv)
  have x (y w : ℝ) : deriv (fun u=>quadratic β u w) y = β*(-(4*(2*y))) := by
    simpa [quadratic] using (((((hasDerivAt_pow 2 y).const_mul 4).const_sub (w^2)).const_mul β).deriv)
  simp_rw [v,x]
  rw [((hd.hasDerivAt.const_mul (2:ℝ)).const_mul β).deriv]
  constructor <;> intro h <;> nlinarith

end AdS5CFT4.Protected.D3
#print axioms AdS5CFT4.Protected.D3.exact_sphere
#print axioms AdS5CFT4.Protected.D3.sphere_continuity
#print axioms AdS5CFT4.Protected.D3.radial_equation
