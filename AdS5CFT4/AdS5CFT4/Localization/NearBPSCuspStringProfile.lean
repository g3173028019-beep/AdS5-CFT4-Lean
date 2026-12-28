import Mathlib
/-! Selected independently defined BPS open-string saddle in
global AdS₃ × S¹, Drukker–Forini 1105.5144 App.B q=1.
Use a regular half-sheet coordinate u≥0, positive magnitude p
of inverse conserved Hamiltonian. These elementary profiles
do not require the general elliptic solution or its expansion.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.NearBPSCusp.StringBPS
def b(u:ℝ):ℝ:=1+u^2
def a(p u:ℝ):ℝ:=1+u^2+p^2
def d(p:ℝ):ℝ:=sqrt (1+p^2)
lemma b_pos(u:ℝ):0<b u:=by unfold b;positivity
lemma a_pos(p u:ℝ):0<a p u:=by unfold a;positivity
lemma d_pos(p:ℝ):0<d p:=by unfold d;positivity
lemma d_sq(p:ℝ):d p^2=1+p^2:=Real.sq_sqrt (by positivity)
def rho(p u:ℝ):ℝ:=Real.arsinh (sqrt (b u)/p)
def theta(p u:ℝ):ℝ:=Real.arctan (u/d p)/d p
def phi(p u:ℝ):ℝ:=Real.arctan u-theta p u
def R(p u:ℝ):ℝ:=u/(sqrt (b u)*sqrt (a p u))
def thetaVel(p u:ℝ):ℝ:=(a p u)⁻¹
def V(p u:ℝ):ℝ:=p^2/(b u*a p u)
lemma sinh_rho(p u:ℝ):sinh (rho p u)=sqrt (b u)/p:=by unfold rho;rw [Real.sinh_arsinh]
lemma cosh_rho{p:ℝ}(P:0<p)(u:ℝ):cosh (rho p u)=sqrt (a p u)/p:=by
  rw [rho,Real.cosh_arsinh]
  have E:1+(sqrt (b u)/p)^2=a p u/p^2:=by
    rw [div_pow,Real.sq_sqrt (b_pos u).le]
    unfold b a;field_simp [P.ne'];ring
  rw [E,Real.sqrt_div (a_pos _ _).le,Real.sqrt_sq P.le]
theorem actual_rho{p:ℝ}(P:0<p)(u:ℝ):
    HasDerivAt (rho p) (R p u) u:=by
  have B:HasDerivAt b (2*u) u:=by
    unfold b;convert ((hasDerivAt_id u).pow 2).const_add 1 using 1 <;> norm_num [id]
  have S:=(B.sqrt (b_pos u).ne').div_const p
  have J:=(Real.hasDerivAt_arsinh (sqrt (b u)/p)).comp u S
  convert J using 1
  · rfl
  · unfold R
    have E:1+(sqrt (b u)/p)^2=a p u/p^2:=by
      rw [div_pow,Real.sq_sqrt (b_pos u).le]
      unfold b a;field_simp [P.ne'];ring
    rw [E,Real.sqrt_div (a_pos _ _).le,Real.sqrt_sq P.le]
    field_simp [P.ne',show sqrt (a p u)≠0 by positivity [a_pos p u],show sqrt (b u)≠0 by positivity [b_pos u]]
    <;> ring
theorem actual_theta(p u:ℝ):HasDerivAt (theta p) (thetaVel p u) u:=by
  have J:=((Real.hasDerivAt_arctan (u/d p)).comp u ((hasDerivAt_id u).div_const (d p))).div_const (d p)
  convert J using 1
  · rfl
  · unfold thetaVel
    have E:d p^2+u^2=a p u:=by unfold a;rw [d_sq];ring
    field_simp [(d_pos p).ne',(a_pos p u).ne',show d p^2+u^2≠0 by rw [E];exact (a_pos p u).ne']
    rw [E]
theorem actual_phi(p u:ℝ):HasDerivAt (phi p) (V p u) u:=by
  have H:=(Real.hasDerivAt_arctan u).fun_sub (actual_theta p u)
  convert H using 1
  · rfl
  · unfold V thetaVel b a
    field_simp (disch:=positivity)
    <;> ring
lemma theta_limit(p:ℝ):
    Tendsto (theta p) atTop (𝓝 (π/(2*d p))):=by
  have J:=((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp (tendsto_id.atTop_div_const (d_pos p))).div_const (d p)
  convert J using 1
  · rfl
  · ring
lemma phi_limit(p:ℝ):
    Tendsto (phi p) atTop (𝓝 (π/2-π/(2*d p))):=
  (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).sub (theta_limit p)
/-- Physical full angles reconstructed from the two reflected half-sheets. -/
def internalAngle(p:ℝ):ℝ:=2*(π/(2*d p))
def geometricCusp(p:ℝ):ℝ:=π-2*(π/2-π/(2*d p))
theorem bps_angles(p:ℝ):geometricCusp p=internalAngle p ∧ internalAngle p=π/d p:=by
  unfold geometricCusp internalAngle
  constructor <;> ring
#print axioms actual_rho
#print axioms actual_theta
#print axioms actual_phi
#print axioms bps_angles
end AdS5CFT4.Localization.NearBPSCusp.StringBPS
