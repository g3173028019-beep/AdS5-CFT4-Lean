import AdS5CFT4.Protected.CartanCSVariation
import AdS5CFT4.Protected.CartanElectricMagnetic
/-! # From the ten-dimensional self-dual flux to the selected 4d R-symmetry anomaly
The same coefficient is read three independent ways: from the exterior derivative
of the original 10d flux; from the Euler derivative of a physically normalized 5d
Maxwell plus Cartan Chern–Simons local action; and from the 4d four-Weyl-fermion
mixed consistent gauge anomaly. The one-color difference is recorded, not erased.
Only the Cartan source triple and the indicated local chart are tested. -/
noncomputable section
namespace AdS5CFT4.Protected.Cartan
open BigOperators Real CartanFlux
/-- Vary the spatial electric potential a(x)+h e(x). At a=P x²/2,
the variation of +|∂a|²/2 is P x e′ (time leg, Lorentzian metric).
This differs from −P e only by an explicit divergence. -/
theorem electric_variation {e:ℝ→ℝ} (P:ℝ) {x:ℝ} (h:DifferentiableAt ℝ e x):
    HasDerivAt (fun s:ℝ=>(deriv (fun y=>P*y^2/2+s*e y) x)^2/2)
      (P*x*deriv e x) 0 ∧
    P*x*deriv e x-deriv (fun y=>P*y*e y) x= -P*e x:=by
  have A:HasDerivAt (fun y:ℝ=>P*y^2/2) (P*x) x:=by
    convert (((hasDerivAt_pow 2 x).const_mul P).div_const 2) using 1 <;> first | rfl | ring
  have B (s:ℝ):deriv (fun y=>P*y^2/2+s*e y) x=P*x+s*deriv e x:=
    (A.fun_add (h.hasDerivAt.const_mul s)).deriv
  constructor
  · simp_rw [B];convert ((((hasDerivAt_id (0:ℝ)).mul_const (deriv e x)).const_add (P*x)).pow 2).div_const 2 using 1 <;>
      first | rfl | simp;ring
  · have D:HasDerivAt (fun t:ℝ=>P*t) P x:=by simpa using (hasDerivAt_id x).const_mul P
    rw [(D.fun_mul h.hasDerivAt).deriv];ring
/-- Explicitly removing the three true local boundary fluxes from the
Maxwell/CS variation leaves the indicated Euler–Lagrange coefficient. -/
theorem action_source (P f q κ:ℝ) (e:ℝ→ℝ→ℝ) {x y:ℝ}
    (ex:DifferentiableAt ℝ (fun z=>e z y) x) (ey:DifferentiableAt ℝ (e x) y):
    (P*x*deriv (fun t=>e t y) x-deriv (fun z=>P*z*e z y) x)
    -κ*(csDensity e (fun t=>f*t) (fun t=>q*t) x y+
        deriv (fun z=>f*z*e z y*deriv (fun t=>q*t) y) x+
        deriv (fun z=>q*z*e x z*deriv (fun t=>f*t) x) y)=
      -(P+3*κ*f*q)*e x y:=by
  rw [(electric_variation P ex).2]
  have B:HasDerivAt (fun t:ℝ=>f*t) f x:=by simpa using (hasDerivAt_id x).const_mul f
  have C:HasDerivAt (fun t:ℝ=>q*t) q y:=by simpa using (hasDerivAt_id y).const_mul q
  rw [three_sources e ex ey B.differentiableAt C.differentiableAt]
  simp only [B.deriv,C.deriv,mul_one];ring
theorem unique_inflow_from_ten {g:ℝ} (hg:g≠0) (x:Sheet) (h:(x 4)^2+(x 5)^2<1) (κ:ℝ):
    (∀ P f q:ℝ, P+3*κ*f*q=0 ↔ dFive (fullFive P f q g) x=0) ↔ κ=1/3:=by
  simp_rw [Maxwell_from_H5 _ _ _ x hg h,←add_eq_zero_iff_eq_neg];exact calibrated κ
theorem matched_anomaly {gs α L G10 G r:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
    (hG:0<G) (hr:0<r) (N:ℕ) (hN:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4) (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G)
    (x:Sheet) (patch:(x 4)^2+(x 5)^2<1):
    (∀ P f q:ℝ, P+3*(1/3:ℝ)*f*q=0 ↔ dFive (fullFive P f q L⁻¹) x=0) ∧
    inflow L G=(N:ℝ)^2/(24*π^2) ∧
    boundaryCoefficient (AdS5CFT4.Gauge.Anomaly.adjointDim N)=((N:ℝ)^2-1)/(24*π^2) ∧
    inflow L G-boundaryCoefficient (AdS5CFT4.Gauge.Anomaly.adjointDim N)=weylUnit:=
  ⟨(unique_inflow_from_ten (inv_ne_zero hl.ne') x patch _).2 rfl,from_flux hg ha hl ht hG hr N flux iib red,
    actual_color N hN,planar_vs_finite hg ha hl ht hG hr N hN flux iib red⟩
end AdS5CFT4.Protected.Cartan
#print axioms AdS5CFT4.Protected.Cartan.action_source
#print axioms AdS5CFT4.Protected.Cartan.matched_anomaly
