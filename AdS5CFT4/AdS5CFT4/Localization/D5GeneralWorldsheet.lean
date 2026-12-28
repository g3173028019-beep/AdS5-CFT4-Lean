import AdS5CFT4.Localization.D5Wrapped
import AdS5CFT4.Localization.D5Latitude
/-! # Arbitrary non-diagonal Lorentzian two-surface at fixed D5 electric displacement
The S⁴-wrapped D5 worldvolume has an arbitrary actual Lorentzian
induced two-metric with components h₀₀=−a, h₀₁=h₁₀=c,
h₁₁=b and electric antisymmetric two-form E. The full six-by-six
DBI determinant is evaluated without assuming a diagonal tangent
chart. At fixed polar latitude and fixed electric displacement,
the local Legendre-transformed density is exactly the original
two-surface area times the independent D5 tension. Thus arbitrary
external deformations at this frozen internal branch inherit the
effective Nambu–Goto action, not just the round on-shell disk.
The D5 DBI/WZ action, prescribed RR primitive and charge units
remain explicit physical inputs; general coupled internal modes
are outside the claim.
-/
open Real Set Matrix
noncomputable section
namespace AdS5CFT4.Localization.D5GeneralWorldsheet
open D5Flux
def lorentzGram(a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![-a,c;c,b]
def fluxBlock(a b c E:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![-a,c+E;c-E,b]
def full(a b c E θ A B C:ℝ):Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ:=
  Matrix.fromBlocks (fluxBlock a b c E) 0 0 ((sin θ)^2 •sphereFour A B C)
def area(a b c:ℝ):ℝ:=sqrt (a*b+c^2)
theorem gram_det(a b c:ℝ):-(lorentzGram a b c).det=a*b+c^2:=by rw [lorentzGram,Matrix.det_fin_two];simp;ring
theorem full_det(a b c E θ A B C:ℝ):
    -(full a b c E θ A B C).det=(a*b+c^2-E^2)*(sin θ)^8*(jac A B C)^2:=by
  rw [full,Matrix.det_fromBlocks_zero₂₁,fluxBlock,Matrix.det_fin_two,Matrix.det_smul,four_det]
  simp;ring
theorem density {a b c:ℝ}(P:0<a*b+c^2){e:ℝ}(E:e∈Icc (-1:ℝ) 1)
    (θ A B C:ℝ)(J:0≤jac A B C):
    sqrt (-(full a b c (e*area a b c) θ A B C).det)=
      area a b c*(sin θ)^4*jac A B C*sqrt (1-e^2):=by
  have H:0≤1-e^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr E.2) (show 0≤1+e by linarith [E.1])]
  unfold area
  rw [full_det,mul_pow,sq_sqrt P.le]
  have Q:(a*b+c^2-e^2*(a*b+c^2))*(sin θ)^8*(jac A B C)^2=
    (a*b+c^2)*((sin θ)^4)^2*(jac A B C)^2*(1-e^2):=by ring
  rw [Q,sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_mul P.le,sqrt_sq (by positivity),sqrt_sq J]
-- The angular factor integrates to fourArea, already genuinely evaluated.
-- At physical E=A*e the RR WZ primitive contributes potential θ * E.
def action(θ V E:ℝ):ℝ:=V*dbi θ (E/V)
theorem physical_density {a b c:ℝ}(P:0<a*b+c^2){e:ℝ}(E:e∈Icc (-1:ℝ) 1)
    (θ A B C:ℝ)(J:0≤jac A B C):
    -sqrt (-(full a b c (e*area a b c) θ A B C).det)+potential θ*(e*area a b c)*jac A B C=
      action θ (area a b c) (e*area a b c)*jac A B C:=by
  have V:area a b c≠0:=(sqrt_pos.2 P).ne'
  rw [density P E θ A B C J,action,mul_div_cancel_right₀ _ V]
  unfold dbi;ring
theorem electric_D {θ V E:ℝ}(V0:0<V)(H:E/V∈Ioo (-1:ℝ) 1):
    HasDerivAt (action θ V) (displacement θ (E/V)) E:=by
  have F:HasDerivAt (fun x:ℝ ↦x/V) (1/V) E:=(hasDerivAt_id' E).div_const V
  apply (((dbi_electric_deriv θ H).comp E F).const_mul V).congr_deriv
  field_simp [V0.ne'] <;>ring
theorem routhian_bound {θ V E:ℝ}(V0:0<V)(H:E/V∈Icc (-1:ℝ) 1)(q:ℝ):
    q*E-action θ V E≤V*tension θ q:=by
  have K:=mul_le_mul_of_nonneg_left (legendre_le q θ H) V0.le
  unfold action
  have Q:V*(q*(E/V)-dbi θ (E/V))=q*E-V*dbi θ (E/V):=by field_simp [V0.ne'] <;>ring
  rw [Q] at K
  exact K
theorem routhian_exact {θ V:ℝ}(T:θ∈Ioo (0:ℝ) π)(V0:0<V)(q:ℝ):
    HasDerivAt (action θ V) q (V*field θ q) ∧
    q*(V*field θ q)-action θ V (V*field θ q)=V*tension θ q:=by
  have E:V*field θ q/V=field θ q:=by field_simp [V0.ne']
  have H:=electric_legendre_exact T q
  constructor
  · have K:V*field θ q/V∈Ioo (-1:ℝ) 1:=by rw [E];exact (optimal_field T q).1
    convert electric_D V0 K using 1
    rw [E,H.1]
  · unfold action
    rw [E]
    linear_combination V*H.2
theorem final_latitude {θ V:ℝ}(T:θ∈Ioo (0:ℝ) π)(V0:0<V):
    balance θ*(V*cos θ)-action θ V (V*cos θ)=V*(sin θ)^3:=by
  simpa only [saddle_field T,saddle_tension (Ioo_subset_Icc_self T)] using (routhian_exact T V0 (balance θ)).2
#print axioms full_det
#print axioms physical_density
#print axioms electric_D
#print axioms routhian_exact
#print axioms final_latitude
end AdS5CFT4.Localization.D5GeneralWorldsheet
