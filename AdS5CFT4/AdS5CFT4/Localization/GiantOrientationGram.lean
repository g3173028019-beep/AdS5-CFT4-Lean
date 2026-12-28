import AdS5CFT4.Protected.GiantHHLColumn
import AdS5CFT4.Protected.S5FlavorMeasuredGram
/-! # Maximal linear giant: actual polarized determinant coherent Gram
The normal of a homogeneous linear holomorphic surface is a point of
complex projective two-space. Before identifying the D3 symplectic form,
compute the exact finite N color inner products of the *literal* determinants
of three independent complex matrix scalars. Here the gauge group is U(N).
-/
noncomputable section
open MvPolynomial Finset
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.GiantOrientation
open AdS5CFT4.Protected
open S5Packet WickReal.Frame
abbrev Color (N:ℕ):=Exterior.Edge N
abbrev Mode := Fin 3→ℂ
abbrev Poly3 (N:ℕ):=MvPolynomial (Fin 3×Color N) ℂ

def base(N:ℕ):Exterior.Polys N:=(Exterior.entries N).det
lemma base_minor(N:ℕ):base N=Exterior.minor (univ:Finset (Fin N)):=by
  unfold base Exterior.minor
  have H:=Matrix.det_piecewise_one_eq_submatrix_det (Exterior.entries N) (univ:Finset (Fin N))
  have E:Matrix.of ((Exterior.entries N).row) = Exterior.entries N:=by ext i j;rfl
  simpa only [Finset.piecewise_univ,E] using H
lemma base_degree(N:ℕ):(base N).IsHomogeneous N:=by
  rw [base_minor]
  simpa using GiantHHL.minor_degree (univ:Finset (Fin N))
lemma base_norm(N:ℕ):Gaussian.inner (base N) (base N)=(N.factorial:ℂ):=by
  rw [base_minor,Exterior.minor_inner]
  simp

def coherent(N:ℕ)(a:Mode):Poly3 N:=weightedLift a (base N)
def measuredMatrix{N:ℕ}(a:Mode)(z:Fin 3×Color N→ℂ):Matrix (Fin N) (Fin N) ℂ:=
  Matrix.of (fun i j↦∑ k:Fin 3,a k*z (k,(i,j)))
/-- The coherent polynomial evaluates to the determinant of the actual
linear combination of three independent full color matrices. -/
theorem actual_det{N:ℕ}(a:Mode)(z:Fin 3×Color N→ℂ):
    eval z (coherent N a)=(measuredMatrix a z).det:=by
  rw [coherent,weighted_eval,base,RingHom.map_det]
  congr 1
  ext i j
  simp [Exterior.entries,measuredMatrix]
/-- Exact measured finite-rank kernel, all complex orientations. -/
theorem true_Gram(N:ℕ)(a b:Mode):
    Gaussian.inner (coherent N a) (coherent N b)=(N.factorial:ℂ)*pairing a b^N:=by
  rw [coherent,coherent,actual_weighted_Gram _ _ _ _ N (base_degree N),base_norm,mul_comm]
lemma mode_rescale(N:ℕ)(c:ℂ)(a:Mode):
    coherent N (c • a)=C (c^N)*coherent N a:=by
  apply MvPolynomial.funext
  intro z
  rw [actual_det,map_mul,eval_C,actual_det]
  have E:measuredMatrix (c • a) z=c • measuredMatrix a z:=by
    ext i j
    simp [measuredMatrix,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [E,Matrix.det_smul,Fintype.card_fin]
#print axioms actual_det
#print axioms true_Gram
#print axioms mode_rescale
end AdS5CFT4.Localization.GiantOrientation
