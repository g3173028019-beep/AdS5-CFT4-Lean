import AdS5CFT4.Moduli.CoulombRRankOne

/-! A separated single eigenvalue and a coincident stack of N eigenvalues
with their actual traceless center removed. For a fixed relative
six-vector this gives the finite-color recoil factor N/(N+1), not
an assertion that a fixed-source probe includes finite-N recoil. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombR
open Matrix Finset
open scoped BigOperators

def stackCoeff(N:ℕ)(a:Fin (N+1)):ℝ:=
  if a=0 then (N:ℝ)/(N+1) else -1/(N+1)
def relativeVacuum(N:ℕ)(v:Fin 6→ℝ):Positions (N+1):=
  fun a I=>stackCoeff N a*v I

theorem coeff_sum (N:ℕ):∑a:Fin (N+1),stackCoeff N a=0:=by
  rw [Fin.sum_univ_succ]
  simp [stackCoeff]
  field_simp [show (N:ℝ)+1≠0 by positivity] <;> ring

theorem coeff_square_sum (N:ℕ):∑a:Fin (N+1),(stackCoeff N a)^2=(N:ℝ)/(N+1):=by
  rw [Fin.sum_univ_succ]
  simp [stackCoeff]
  field_simp [show (N:ℝ)+1≠0 by positivity]
  <;>ring

theorem actual_traceless(N:ℕ)(v:Fin 6→ℝ):
    ∀ I,(diagonalScalars (relativeVacuum N v) I).trace=0:=by
  intro I
  simp only [diagonalScalars,Matrix.trace_diagonal,relativeVacuum,Complex.ofReal_mul,←sum_mul,←Complex.ofReal_sum,coeff_sum,Complex.ofReal_zero,zero_mul]

theorem relative_action(N:ℕ)(A:RGen)(v:Fin 6→ℝ)(a:Fin (N+1))(I:Fin 6):
    action A (relativeVacuum N v) a I=stackCoeff N a*(A.mulVec v I):=by
  unfold action relativeVacuum Matrix.mulVec dotProduct
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem exact_relative_inertia(N:ℕ)(g:ℝ)(A B:RGen)(v:Fin 6→ℝ):
    inertia g (relativeVacuum N v) A B=
      ((N:ℝ)/(N+1))*inertia g (fun _ : Fin 1=>v) A B:=by
  unfold inertia contraction
  simp only [Fin.sum_univ_one,relative_action]
  have E(a:Fin (N+1)):
      (∑I,(stackCoeff N a*(A.mulVec v I))*(stackCoeff N a*(B.mulVec v I)))=
      (stackCoeff N a)^2*(∑I,(A.mulVec v I)*(B.mulVec v I)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro I _
    ring
  simp_rw [E,←sum_mul,coeff_square_sum,action]
  ring

theorem relative_angular_inertia(N:ℕ)(g v:ℝ)(i j:Fin 5):
    inertia g (relativeVacuum N (axial v)) (angularGen i) (angularGen j)=
      if i=j then ((N:ℝ)/(N+1))*(v^2/g^2) else 0:=by
  rw [exact_relative_inertia,angular_inertia]
  split_ifs <;>simp

#print axioms actual_traceless
#print axioms exact_relative_inertia
#print axioms relative_angular_inertia
end AdS5CFT4.Moduli.CoulombR
