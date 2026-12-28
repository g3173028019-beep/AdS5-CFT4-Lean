import AdS5CFT4.Moduli.D3Flux
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
/-! # Wrapped whole-S⁵ D5 baryon vertex and its flux tadpole
This is not the AdS₂×S⁴ antisymmetric Wilson-loop D5. The input is
the ordinary D5 DBI and RR WZ coupling μ₅(2πα′)∫A∧F₅, with endpoint
orientation charge −1 per F1, and the product AdS₅×round-S⁵ metric.
Reuse the independently integrated actual RR flux of D3Flux and the
genuine S⁵ measure, not an assumed number of strings. The bare
static wrapped tension calculation describes the symmetric smeared
branch with canceled local electric source. A localized BIon profile
or all quantum corrections are not claimed. Cf. hep-th/9805112,
hep-th/9806158.
-/
open Real Matrix MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.BaryonVertex
open AdS5CFT4.Moduli
def mu5(α:ℝ):ℝ:=1/((2*π)^5*α^3)
def tension5(gs α:ℝ):ℝ:=mu5 α/gs
def tension1(α:ℝ):ℝ:=1/(2*π*α)
def tadpole(gs α h C r:ℝ):ℝ:=mu5 α*(2*π*α)*magneticFiveFlux gs h C r
theorem tadpole_exact {gs α r:ℝ}(G:0 < gs)(A:0 < α)(R:0 < r)(h:ℝ)(N:ℕ):
    tadpole gs α h (4*π*gs*N*α^2) r=N:=by
  unfold tadpole mu5
  rw [integrated_five_flux _ _ _ R]
  field_simp [G.ne',A.ne',pi_ne_zero] <;>ring
/-- Genuine DBI Gram in any local orthonormal frame of the angular
sphere, with timelike AdS factor and the actual angular tangent Gram. -/
def worldGram (L z:ℝ)(E:Fin 5→D3Transverse):Matrix (Fin 1⊕Fin 5) (Fin 1⊕Fin 5) ℝ:=
  Matrix.fromBlocks (Matrix.of (fun _ _ ↦ -(L^2/z^2))) 0 0 (L^2 • tangentGram E)
theorem det_gram (L z:ℝ)(E:Fin 5→D3Transverse)(O:tangentGram E=1):
    (worldGram L z E).det= -(L^12/z^2):=by
  unfold worldGram
  rw [O,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_one,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
  simp only [Matrix.of_apply];ring
theorem density {L z:ℝ}(P:0 < L)(Z:0 < z)(E:Fin 5→D3Transverse)(O:tangentGram E=1):
    sqrt (-(worldGram L z E).det)=L^6/z:=by
  rw [det_gram _ _ E O,neg_neg,show L^12/z^2=(L^6/z)^2 by ring,Real.sqrt_sq (by positivity)]
def mass(gs α L z:ℝ):ℝ:=∫ω:FiveSphere,tension5 gs α*(L^6/z) ∂sphereMeasure
theorem mass_exact(gs α L z:ℝ):mass gs α L z=tension5 gs α*π^3*L^6/z:=by
  unfold mass;rw [integral_const,smul_eq_mul,fiveSphere_area];ring
theorem ratio {gs α L z:ℝ}(G:0 < gs)(A:0 < α)(Z:0 < z)(N:ℕ)(H:L^4=4*π*gs*N*α^2):
    mass gs α L z=(N:ℝ)*tension1 α*L^2/(4*z):=by
  rw [mass_exact];unfold tension5 tension1 mu5
  rw [show L^6=L^2*L^4 by ring,H]
  field_simp [G.ne',A.ne',Z.ne',pi_ne_zero] <;>ring
def action(N M:ℕ)(a:ℝ):ℝ:=((N:ℝ)-M)*a
theorem stationary(N M:ℕ)(a:ℝ):
    deriv (action N M) a=0↔M=N:=by
  have D:HasDerivAt (action N M) ((N:ℝ)-M) a:=by
    change HasDerivAt (fun a:ℝ ↦((N:ℝ)-M)*a) ((N:ℝ)-M) a
    simpa using (hasDerivAt_id' a).const_mul ((N:ℝ)-M)
  rw [D.deriv,sub_eq_zero]
  constructor <;> intro E <;> exact_mod_cast E.symm
def uniformSource(N M:ℕ)(F:FiveSphere→ℝ):ℝ:=
    ∫ω,F ω*(((N:ℝ)-M)/π^3) ∂sphereMeasure
theorem smeared_stationary(N M:ℕ):
    (∀F:FiveSphere→ℝ,uniformSource N M F=0)↔M=N:=by
  constructor
  · intro H
    have E:=H (fun _ ↦1)
    unfold uniformSource at E
    simp only [one_mul,integral_const,smul_eq_mul,fiveSphere_area] at E
    have P:π^3≠0:=pow_ne_zero _ pi_ne_zero
    field_simp [P] at E
    exact_mod_cast (show (M:ℝ)=N by linarith only [E])
  · rintro rfl F;simp [uniformSource]
#print axioms tadpole_exact
#print axioms density
#print axioms ratio
#print axioms stationary
#print axioms smeared_stationary
end AdS5CFT4.Localization.BaryonVertex
