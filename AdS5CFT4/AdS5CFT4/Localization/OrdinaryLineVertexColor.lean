import AdS5CFT4.Localization.OrdinaryLineVertexCutoff
import AdS5CFT4.Perturbative.CuspColor
/-! Finite-rank relative color contraction at the marked ordinary or
Maldacena Wilson vertex. The relative identity removes the disconnected
line factor; no planar crossing color is substituted. The free
gauge/scalar combined propagator and local vertex-renormalization
identification are physical perturbative inputs. -/
noncomputable section
open Real Matrix
namespace AdS5CFT4.Localization.LineVertex
open AdS5CFT4.Perturbative.NullCusp
def relative{N:ℕ}(A:M N):M N:=sand A-sand (1:M N)*A
theorem relative_actual {N:ℕ}(N0:0<N)(A:M N)(H:A.trace=0):
    relative A=(-(N:ℝ)/2)•A:=by
  unfold relative
  rw [fundamental_color N0,Matrix.smul_mul,Matrix.one_mul]
  ext i j
  simp [sandwich,H,Cf,Matrix.smul_apply,smul_eq_mul]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne']
  ring
theorem abelian_center {N:ℕ}(A:M N)(τ:ℝ):
    (τ • (1:M N))*A*(τ • (1:M N))-
      ((τ • (1:M N))*(τ • (1:M N)))*A=0:=by
  simp [Matrix.smul_mul,Matrix.mul_smul]
def vertex(N:ℕ)(g ζ e L:ℝ)(A:M N):M N:=
  (g^2*ζ*(ζ^2-1)/(4*π^2)*crossed e L)•relative A
theorem vertex_log {N:ℕ}(N0:0<N)(g ζ:ℝ){e L:ℝ}(E:0<e)(EL:e≤L)(A:M N)(H:A.trace=0):
    vertex N g ζ e L A=((g^2*N*ζ*(ζ^2-1)/(8*π^2))*log (e/L))•A:=by
  unfold vertex
  rw [cross_exact E EL,relative_actual N0 A H,smul_smul,show log (e/L)= -log (L/e) by
    rw [Real.log_div (lt_of_lt_of_le E EL).ne' E.ne',Real.log_div E.ne' (lt_of_lt_of_le E EL).ne'];ring]
  congr 1
  ring
theorem same_side_log(lam ζ:ℝ){e L:ℝ}(E:0<e)(EL:e≤L):
    (lam*ζ^3/(8*π^2))*(sameSide e L+sameSide e L-(L/e-1))=
      lam*ζ^3/(8*π^2)*log (e/L):=by
  rw [same_exact E EL]
  rw [Real.log_div (lt_of_lt_of_le E EL).ne' E.ne',Real.log_div E.ne' (lt_of_lt_of_le E EL).ne']
  ring
#print axioms relative_actual
#print axioms vertex_log
#print axioms same_side_log
end AdS5CFT4.Localization.LineVertex
