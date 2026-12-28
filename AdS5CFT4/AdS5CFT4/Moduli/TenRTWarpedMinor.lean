import AdS5CFT4.Gauge.KKNonlinearTCofactor
/-! Selected gauge-free IIB S⁵ uplift: the actual internal fiber
metric uses T⁻¹ on the orthogonal complement of a unit vector Y,
and the exterior warp uses Δ=YᵀTY. Keep dimension-parametric
form to avoid concretely expanding inverse determinant minors.
The cofactor identity is reused from the independent Gauge proof. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT.Warped
open Matrix Finset Real
open scoped Matrix BigOperators

def column {n:ℕ}(O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)(j:Fin (n+1)):Fin (n+1)→ℝ:=fun i=>O i j
def pair {n:ℕ}(T:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)(u v:Fin (n+1)→ℝ):ℝ:=
  ∑i,∑j,u i*T i j*v j

theorem matrix_pair {n:ℕ}(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)(i j:Fin (n+1)):
    (Oᵀ*T*O) i j=pair T (column O i) (column O j):=by
  simp only [Matrix.mul_apply,transpose_apply,pair,column,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem actual_frame {n:ℕ}(O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)(hO:Oᵀ*O=1)
    (i j:Fin (n+1)):
    ∑k,column O i k*column O j k=(if i=j then 1 else 0):=by
  have h:=congrFun (congrFun hO i) j
  simpa [column,Matrix.mul_apply,Matrix.one_apply] using h

def delta {n:ℕ}(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ):ℝ:=(Oᵀ*T*O) 0 0
def fiber {n:ℕ}(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ):Matrix (Fin n) (Fin n) ℝ:=
  (Oᵀ*T⁻¹*O).submatrix Fin.succ Fin.succ

theorem actual_delta {n:ℕ}(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ):
    delta T O=pair T (column O 0) (column O 0):=matrix_pair T O 0 0

theorem actual_fiber {n:ℕ}(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)(i j:Fin n):
    fiber T O i j=pair T⁻¹ (column O i.succ) (column O j.succ):=matrix_pair T⁻¹ O i.succ j.succ

theorem fiber_det {n:ℕ}(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hT:T.det=1)(hO:Oᵀ*O=1):
    (fiber T O).det=delta T O:=
  AdS5CFT4.Gauge.KKNonAbelian.actual_conjugate_minor T O hT hO

/-- Positive original quadratic form implies Δ>0 since the original
unit frame column is nonzero. No diagonal-T restriction. -/
theorem delta_positive {n:ℕ}(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (positive:∀v:Fin (n+1)→ℝ,v≠0→0<pair T v v)(hO:Oᵀ*O=1):
    0<delta T O:=by
  rw [actual_delta]
  apply positive
  intro e
  have h:=actual_frame O hO (0:Fin (n+1)) 0
  rw [e] at h
  simp at h

#print axioms actual_frame
#print axioms actual_delta
#print axioms actual_fiber
#print axioms fiber_det
#print axioms delta_positive
end AdS5CFT4.Moduli.TenRT.Warped
