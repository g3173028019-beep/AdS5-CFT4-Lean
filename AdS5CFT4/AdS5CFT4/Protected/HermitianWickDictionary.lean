import AdS5CFT4.Protected.NormalHermiteMeasure
import AdS5CFT4.Protected.HermitianUnitaryFrame
import AdS5CFT4.Protected.TracelessRadical
/-! # Full real Hermitian sphere Gaussian versus the holomorphic adjoint
For all finite ranks and arbitrary multitrace representatives the sphere
side is the real Hermitian Gaussian with *individually normal ordered*
insertions. The SU(N) map first subtracts the trace on both sides; the
unconstrained unitary Schur orthogonal basis is not preserved by this
projection. Path-integral localization and curved-to-flat physics are
separate inputs, not consequences of the probability identities. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.Herm
open MvPolynomial Matrix Finset MeasureTheory
open AdS5CFT4.Protected.WickReal.Frame
open scoped ComplexConjugate Classical
variable {N:ℕ}
def material (u:Edge N→ℝ):Matrix (Fin N) (Fin N) ℂ:=fun i j=>
 if i=j then (u (i,j):ℂ) else if i<j then s*(u (i,j)+Complex.I*u (j,i))
 else s*(u (j,i)-Complex.I*u (i,j))
lemma hermitian(u:Edge N→ℝ):(material u).IsHermitian:=by
 ext i j
 rcases lt_trichotomy i j with h|h|h
 · simp [material,Matrix.conjTranspose_apply,Complex.star_def,map_mul,bars,h,h.ne,h.ne',h.not_gt] <;> ring_nf <;> simp
 · subst j;simp [material,Matrix.conjTranspose_apply,Complex.star_def]
 · simp [material,Matrix.conjTranspose_apply,Complex.star_def,map_mul,bars,h,h.ne,h.ne',h.not_gt] <;> ring_nf <;> simp
lemma crea_pin {κ:Type*}[Fintype κ][DecidableEq κ](i:κ)(v:ℂ):creation (pin i v)=C v*X i:=by
 classical
 unfold creation pin;simp [apply_ite,ite_mul]
lemma crea_add {κ:Type*}[Fintype κ](a b:κ→ℂ):creation (a+b)=creation a+creation b:=by
 simp [creation,add_mul,sum_add_distrib]
lemma coordinate (u:Edge N→ℝ)(e:Edge N):eval (fun j=>(u j:ℂ)) (creation (row e))=material u e.1 e.2:=by
 rcases e with ⟨i,j⟩;unfold row material;simp only [Prod.swap_prod_mk]
 split_ifs <;> simp [crea_pin,crea_add] <;> ring
theorem literal (u:Edge N→ℝ)(p:P (Edge N)):eval (fun j=>(u j:ℂ)) (lift row p)=
 eval (fun j=>material u j.1 j.2) p:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [lift]
 | add a b ha hb=>simp [ha,hb]
 | mul_X a e ha=>rw [map_mul,map_mul,map_mul,ha];simp [lift,coordinate]
def insertion(p:P (Edge N))(u:Edge N→ℝ):ℂ:=wick (lift row p) u
theorem full_hermitian (p q:P (Edge N)):
 (∫u,conj (insertion p u)*insertion q u ∂realEnsemble (Edge N))=Gaussian.inner p q:=by
 exact (all_polynomials _ _).trans (measured_isometry _ (orthogonal_rows N) _ _)
theorem traceless_hermitian (p q:P (Edge N)):
 (∫u,conj (insertion (Traceless.project N p) u)*insertion (Traceless.project N q) u ∂realEnsemble (Edge N))=
 Gaussian.inner (Traceless.project N p) (Traceless.project N q):=full_hermitian (N:=N) (Traceless.project N p) (Traceless.project N q)
theorem traceless_material (p:P (Edge N))(u:Edge N→ℝ):
 eval (fun j=>(u j:ℂ)) (lift row (Traceless.project N p))=
 eval (fun j=>tracelessPart (material u) j.1 j.2) p:=by
 exact (literal u (Traceless.project N p)).trans (Traceless.eval_project p (material u))
end AdS5CFT4.Protected.WickReal.Herm
#print axioms AdS5CFT4.Protected.WickReal.Herm.full_hermitian
#print axioms AdS5CFT4.Protected.WickReal.Herm.traceless_hermitian
#print axioms AdS5CFT4.Protected.WickReal.Herm.traceless_material
