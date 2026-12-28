import AdS5CFT4.Protected.CartanAnomalyWeights
import AdS5CFT4.Protected.GaugedTreeUnits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # The 1/3 Chern–Simons primitive and the consistent R-current anomaly
Independent variation of a symmetric 5d local Cartan CS density discovers
the factor three in the Maxwell equation; one must not use the coefficient
of a Maxwell source as the coefficient of the boundary anomaly. In this
file the common orientation fixes S_CS=−κ∑A¹F²F³, with the bulk
inflow opposite to the signed anomaly it cancels on its oriented boundary. -/
noncomputable section
namespace AdS5CFT4.Protected.Cartan
open Real Matrix Set intervalIntegral
/-- Actual coordinate density on (τ,x,w,y,z): A¹=a(x,y)dτ, A²=b(x)dw,
A³=c(y)dz. Reordering each 1+2+2 wedge to the oriented volume gives
the two minus signs below. b',c' are physical field strengths, not squared norms. -/
def csDensity (a:ℝ→ℝ→ℝ) (b c:ℝ→ℝ) (x y:ℝ):ℝ:=
  a x y*deriv b x*deriv c y-b x*deriv (fun z=>a z y) x*deriv c y-
   c y*deriv (a x) y*deriv b x
lemma cs_var {a e:ℝ→ℝ→ℝ} (b c:ℝ→ℝ) {x y:ℝ}
    (ax:DifferentiableAt ℝ (fun z=>a z y) x) (ay:DifferentiableAt ℝ (a x) y)
    (ex:DifferentiableAt ℝ (fun z=>e z y) x) (ey:DifferentiableAt ℝ (e x) y):
    HasDerivAt (fun h=>csDensity (fun u v=>a u v+h*e u v) b c x y)
      (csDensity e b c x y) 0:=by
  have gx (h:ℝ):deriv (fun u=>a u y+h*e u y) x=deriv (fun u=>a u y) x+h*deriv (fun u=>e u y) x:=
    (ax.hasDerivAt.fun_add (ex.hasDerivAt.const_mul h)).deriv
  have gy (h:ℝ):deriv (fun v=>a x v+h*e x v) y=deriv (a x) y+h*deriv (e x) y:=
    (ay.hasDerivAt.fun_add (ey.hasDerivAt.const_mul h)).deriv
  have lin (h:ℝ):csDensity (fun u v=>a u v+h*e u v) b c x y=csDensity a b c x y+h*csDensity e b c x y:=by
    unfold csDensity;rw [gx,gy];ring
  simp_rw [lin];simpa using ((hasDerivAt_id (0:ℝ)).mul_const (csDensity e b c x y)).const_add (csDensity a b c x y)
/-- Subtraction of the two explicit boundary fluxes leaves exactly three
copies of δA¹∧F²∧F³. In particular it is not a freely adjusted 1/3. -/
theorem three_sources (e:ℝ→ℝ→ℝ) {b c:ℝ→ℝ} {x y:ℝ}
    (ex:DifferentiableAt ℝ (fun z=>e z y) x) (ey:DifferentiableAt ℝ (e x) y)
    (bx:DifferentiableAt ℝ b x) (cy:DifferentiableAt ℝ c y):
    csDensity e b c x y+
    deriv (fun z=>b z*e z y*deriv c y) x+deriv (fun z=>c z*e x z*deriv b x) y=
    3*e x y*deriv b x*deriv c y:=by
  rw [((bx.hasDerivAt.fun_mul ex.hasDerivAt).mul_const (deriv c y)).deriv,
      ((cy.hasDerivAt.fun_mul ey.hasDerivAt).mul_const (deriv b x)).deriv,csDensity];ring
/-- On the profiles used by the RR calculation the Maxwell kinetic density
is +|grad a|²/2 (electric, Lorentzian), so its Euler response is −P.
Compare the CS variation −3κF²F³ with the actual sourced Bianchi P+F²F³=0. -/
theorem calibrated (κ:ℝ):((∀ P f q:ℝ,P+3*κ*f*q=0 ↔ P+f*q=0) ↔ κ=1/3):=by
  constructor
  · intro h;have :=(h (-1) 1 1).2 (by norm_num);linarith
  · rintro rfl;intro P f q;ring_nf
/-- The physical source is the unit SO(2) rotation a=gA, g=L⁻¹.
The three gauge fields bring L³, exactly the normalization in K. -/
def inflow (L G:ℝ):ℝ:= 1/(16*π*G)*(1/3)*L^3
theorem from_flux {gs α L G10 G r:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
    (hG:0<G) (hr:0<r) (N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4) (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    inflow L G=(N:ℝ)^2/(24*π^2):=by
  have P:=GaugedScalar.Coupling.from_D3 hg ha hl ht hG hr N flux iib red
  have E:inflow L G=GaugedScalar.Coupling.newton L G/3:=by unfold inflow GaugedScalar.Coupling.newton;ring
  rw [E,P];ring
theorem planar_vs_finite {gs α L G10 G r:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
    (hG:0<G) (hr:0<r) (N:ℕ) (hN:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4) (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    inflow L G-boundaryCoefficient (AdS5CFT4.Gauge.Anomaly.adjointDim N)=weylUnit:=by
  rw [from_flux hg ha hl ht hG hr N flux iib red,actual_color N hN,weylUnit];ring
/-- Genuine slab gauge variation: A¹↦A¹+dλ, F remains fixed, and integrating
dλ along the holographic coordinate leaves only the two boundary endpoints. -/
theorem boundary_descent (f q κ a b:ℝ) (l:ℝ→ℝ) (d:ContDiff ℝ 1 l):
    (∫ r in a..b,-κ*f*q*deriv l r)= -κ*f*q*(l b-l a):=by
  rw [intervalIntegral.integral_const_mul]
  have h:∀ r∈uIcc a b,DifferentiableAt ℝ l r:=fun r _=>d.differentiable (by norm_num) r
  rw [intervalIntegral.integral_deriv_eq_sub (fun r hr=>h r hr)
    ((contDiff_one_iff_deriv.mp d).2.intervalIntegrable ..)]
end AdS5CFT4.Protected.Cartan
#print axioms AdS5CFT4.Protected.Cartan.planar_vs_finite
#print axioms AdS5CFT4.Protected.Cartan.boundary_descent
