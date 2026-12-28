import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
/-! Arbitrary finite-color classical BMN 1/16-BPS letter source.
Choi--Kim--Lee--Lee--Park arXiv:2304.10155, normalized generic
matrix commutator form of Eq.3.14. Three complex scalars φ_m,
three odd ψ_m and one even f. Qφ=0, Qψ_m=[φ_(m+1),φ_(m+2)],
Qf=Σ[φ_m,ψ_m]. No full interacting 4d quantum construction. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Matrix Finset
open scoped Classical BigOperators
abbrev Fl:=Fin 3
abbrev Ix (N:ℕ):=Fin N×Fin N
abbrev Label (N:ℕ):=Fl×Ix N
abbrev R (N:ℕ):=MvPolynomial (Label N) ℂ
abbrev Mat (N:ℕ):=Matrix (Fin N) (Fin N) (R N)
def φ (N:ℕ) (m:Fl):Mat N:=fun i j=>MvPolynomial.X (m,i,j)
def br {A:Type*}[Ring A] (X Y:A):A:=X*Y-Y*X
def qMat (N:ℕ) (m:Fl):Mat N:=br (φ N (m+1)) (φ N (m+2))
def entry {N:ℕ} (X:Mat N) (p:Ix N):R N:=X p.1 p.2
def unit {N:ℕ} (p:Ix N):Mat N:=Matrix.single p.1 p.2 1
def qPsi (N:ℕ) (j:Label N):R N:=entry (qMat N j.1) j.2
def fCoeff (N:ℕ) (c:Ix N) (j:Label N):R N:=entry (br (φ N j.1) (unit j.2)) c

lemma matrix_expansion {N:ℕ} (X:Mat N):
    ∑p:Ix N,entry X p • unit p=X := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,Fintype.sum_prod_type,entry,unit]
  simp [Matrix.single,ite_smul,ite_mul,ite_and]

lemma f_contraction {N:ℕ} (m:Fl) (c:Ix N) (X:Mat N):
    ∑p:Ix N,entry X p * fCoeff N c (m,p)=entry (br (φ N m) X) c := by
  have E:br (φ N m) (∑p:Ix N,entry X p • unit p)=br (φ N m) X:=by rw [matrix_expansion]
  unfold br at E
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,←sum_sub_distrib,←smul_sub] at E
  have J:=congrArg (fun Y:Mat N=>entry Y c) E
  simpa only [entry,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,fCoeff,br] using J

lemma actual_matrix_jacobi {N:ℕ}:
    ∑m:Fl,br (φ N m) (qMat N m)=0 := by
  rw [Fin.sum_univ_three]
  change br (φ N 0) (br (φ N 1) (φ N 2))+
    br (φ N 1) (br (φ N 2) (φ N 0))+
    br (φ N 2) (br (φ N 0) (φ N 1))=0
  unfold br
  noncomm_ring

theorem genuine_color_nilpotency {N:ℕ} (c:Ix N):
    ∑j:Label N,qPsi N j*fCoeff N c j=0 := by
  rw [Fintype.sum_prod_type]
  change ∑m:Fl,∑p:Ix N,entry (qMat N m) p * fCoeff N c (m,p)=0
  simp_rw [f_contraction]
  change (∑m:Fl,br (φ N m) (qMat N m)) c.1 c.2=0
  rw [actual_matrix_jacobi]
  rfl

theorem qPsi_traceless (N:ℕ) (m:Fl):trace (qMat N m)=0:=by
  unfold qMat br
  rw [trace_sub,trace_mul_comm,sub_self]

theorem fCoeff_traceless (N:ℕ) (j:Label N):
    ∑i:Fin N,fCoeff N (i,i) j=0 := by
  change trace (br (φ N j.1) (unit j.2))=0
  unfold br
  rw [trace_sub,trace_mul_comm,sub_self]

#print axioms genuine_color_nilpotency
#print axioms qPsi_traceless
#print axioms fCoeff_traceless
end AdS5CFT4.SUSY.BMNMatrix
