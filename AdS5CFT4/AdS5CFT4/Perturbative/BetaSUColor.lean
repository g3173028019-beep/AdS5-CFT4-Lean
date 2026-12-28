import AdS5CFT4.Perturbative.BetaCenterColorLoss
import AdS5CFT4.Localization.BetaSuperpotential

/-! # Actual finite-N two-chiral-line superpotential color contraction

Project both sides of the q-commutator to traceless color. The central
line term is exactly H/N per orientation, while its simultaneous
two-center insertion vanishes for a traceless external color.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BetaFinite
open Matrix
open AdjointBox (M K)
open scoped BigOperators ComplexConjugate
variable {N : ℕ}

def physicalQ (q : ℂ) (A : M N) : K N := proj N * Q q A * proj N

theorem actual_vertex_pair (q : ℂ) (A Y Z : M N) :
    (A*Y*Z-q •(A*Z*Y)).trace = ((A*Y-q •(Y*A))*Z).trace := by
  simp only [sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul]
  rw [Matrix.trace_mul_cycle A Z Y]

theorem actual_traceless_vertex (q : ℂ) (A Y : M N) (hY : Y.trace=0) (i j : Fin N) :
    (physicalQ q A *ᵥ vec Y) (i,j)=
      (A*Y-q •(Y*A)-((A*Y-q •(Y*A)).trace/(N:ℂ)) •(1:M N)) i j := by
  have H : proj N *ᵥ vec Y = vec Y := by
    ext ij
    obtain ⟨i,j⟩ := ij
    rw [actual_proj_matrix]
    simp [vec,hY]
  have G : Q q A *ᵥ vec Y = vec (A*Y-q •(Y*A)) := by
    ext ij
    obtain ⟨i,j⟩ := ij
    exact actual_Q q A Y i j
  rw [physicalQ,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,H,G,actual_proj_matrix]

theorem projected_trace (q : ℂ) (A : M N) (hN : 0<N) :
    hs2 (physicalQ q A) = (proj N * (Q q A)ᴴ * proj N * Q q A).trace := by
  unfold hs2 physicalQ
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,proj_dagger]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (proj N)]
  simp only [←Matrix.mul_assoc]
  rw [proj_square hN,Matrix.mul_assoc (proj N*(Q q A)ᴴ) (proj N) (proj N),proj_square hN]

theorem finite_color (q : ℂ) (A : M N) (hA : A.trace=0) (hN : 0<N) :
    hs2 (physicalQ q A) =
      ((N:ℂ)*(1+conj q*q)-2/(N:ℂ)*((1-q)*conj (1-q))) * hs2 A := by
  rw [projected_trace q A hN]
  have Z : center N*(Q q A)ᴴ*center N=0 := by
    rw [Q_dagger]
    exact center_Q_center (conj q) Aᴴ (by simp [Matrix.trace_conjTranspose,hA])
  have T := actual_ambient_color q A hA
  unfold hs2 at T
  simp only [proj,sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.trace_sub,Z,zero_mul,sub_zero]
  rw [Matrix.trace_mul_cycle (center N) (Q q A)ᴴ (Q q A),center_loss,center_loss_right,T]
  unfold hs2
  ring

#print axioms actual_vertex_pair
#print axioms actual_traceless_vertex
#print axioms finite_color
end AdS5CFT4.Perturbative.BetaFinite
