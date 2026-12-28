import AdS5CFT4.SUSY.HooftLinePatch
import AdS5CFT4.Gauge.Connection
/-! Literal finite-colour background of a half-BPS singular
magnetic line in the chosen Cartan gauge: Φ_6=B/(2r), A_N=B u dφ.
The root magnetic integer is p=b_i−b_j, not b_i itself. The
spectator (opposite R-flavor) original quadratic Higgs Hessian
is ad(Φ_6)^2, and the root angular covariant derivative is
∂φ−i p u; the two terms have exactly the same magnetic charge.
Source Kristjansen--Zarembo 2305.03649 Eq.(4.11). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.HooftLine
open AdS5CFT4.Gauge
abbrev CMat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
variable {N:ℕ}
def B(b:Fin N→ℤ):CMat N:=diagonal fun i=>(b i:ℂ)
def p(b:Fin N→ℤ)(i j:Fin N):ℤ:=b i-b j
theorem actual_root(b:Fin N→ℤ)(X:CMat N)(i j:Fin N):
 bracket (B b) X i j=(p b i j:ℂ)*X i j:=by
 simp [bracket,B,p,diagonal_mul,mul_diagonal];ring
def Phi(b:Fin N→ℤ)(r:ℝ):CMat N:=((1/(2*r):ℝ):ℂ) • B b
def Aφ(b:Fin N→ℤ)(u:ℝ):CMat N:=(u:ℂ) • B b
lemma comm_smul_left(c:ℂ)(A X:CMat N):bracket (c • A) X=c • bracket A X:=by
 simp [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
theorem phi_root(b:Fin N→ℤ)(r:ℝ)(X:CMat N)(i j:Fin N):
 bracket (Phi b r) X i j=((p b i j:ℂ)/(2*(r:ℂ)))*X i j:=by
 rw [Phi,comm_smul_left,Matrix.smul_apply,smul_eq_mul,actual_root]
 push_cast;ring
theorem actual_HiggsHess(b:Fin N→ℤ)(r:ℝ)(X:CMat N)(i j:Fin N):
 bracket (Phi b r) (bracket (Phi b r) X) i j=
 ((p b i j:ℂ)^2/(4*(r:ℂ)^2))*X i j:=by
 rw [phi_root,phi_root]
 by_cases hr:r=0
 · simp [hr]
 · have H:(r:ℂ)≠0:=by exact_mod_cast hr
   field_simp [H] <;>ring
theorem actual_angular_color(b:Fin N→ℤ)(u:ℝ)(X:CMat N)(i j:Fin N):
 ((-Complex.I) • bracket (Aφ b u) X) i j=
 -Complex.I*((north (p b i j) u:ℝ):ℂ)*X i j:=by
 rw [Aφ,comm_smul_left,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,actual_root,north]
 push_cast;ring
def scalarEigen(p:ℤ)(r:ℝ):ℝ:=(p:ℝ)/(2*r)
theorem actual_radial_derivative(p:ℤ){r:ℝ}(hr:r≠0):
 HasDerivAt (scalarEigen p) (-(p:ℝ)/(2*r^2)) r:=by
 unfold scalarEigen
 have E:=((hasDerivAt_const r (p:ℝ)).div ((hasDerivAt_id r).const_mul 2)
   (by simp [hr]))
 convert E using 1
 · rfl
 · simp only [id_eq];field_simp [hr] <;>ring
/-- With metric sphere measure 2 r² du∧dφ, magnetic field p
in the uφ-coordinate plane is p/(2r²) in the orthonormal frame.
This is the negative gradient of the original BPS scalar pole. -/
theorem actual_bogomolny(p:ℤ){r:ℝ}(hr:0<r):
 HasDerivAt (scalarEigen p) (-(deriv (north p) (1/2))/(2*r^2)) r:=by
 rw [(north_curvature p _).deriv]
 exact actual_radial_derivative p hr.ne'
#print axioms actual_root
#print axioms actual_HiggsHess
#print axioms actual_angular_color
#print axioms actual_bogomolny
end AdS5CFT4.SUSY.HooftLine
