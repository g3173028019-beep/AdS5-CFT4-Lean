import AdS5CFT4.Protected.GlobalExcitedHamiltonian
/-! True diagonalization of the measured first excited two-state
interaction. Both independent eigenvectors are explicitly checked.
The smaller relative eigenvalue is the ground energy shift itself,
and the other is 4Δ/(2Δ+1); the comparison with the actual conformal
raising descendant is made in the follow-up ambient bridge. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real Matrix Finset

def descVector(Δ:ℝ):Fin 2→ℝ:= ![-sqrt (Δ-1),sqrt Δ]
def primVector(Δ:ℝ):Fin 2→ℝ:= ![sqrt Δ,sqrt (Δ-1)]
def ratio(Δ:ℝ):ℝ:=4*Δ/(2*Δ+1)

theorem measured_eigensystem{Δ:ℝ}(hΔ:2≤Δ):
 shapeMatrix Δ *ᵥ descVector Δ=descVector Δ ∧
 shapeMatrix Δ *ᵥ primVector Δ=ratio Δ•primVector Δ:=by
 have A:0≤Δ:=by linarith
 have B:0≤Δ-1:=by linarith
 have C:2*Δ+1≠0:=by linarith
 have Eq:sqrt (Δ*(Δ-1))=sqrt Δ*sqrt (Δ-1):=sqrt_mul A _
 constructor
 · funext i
   fin_cases i <;>simp [shapeMatrix,descVector,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Eq]
   all_goals field_simp [C]
   all_goals simp [sq_sqrt A,sq_sqrt B] <;> ring
 · funext i
   fin_cases i <;>simp [shapeMatrix,primVector,ratio,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Eq,Pi.smul_apply,smul_eq_mul]
   all_goals field_simp [C]
   all_goals simp [sq_sqrt A,sq_sqrt B] <;> ring

theorem measured_basis_norm{Δ:ℝ}(hΔ:2≤Δ):
 (∑i:Fin 2,descVector Δ i^2)=2*Δ-1 ∧
 (∑i:Fin 2,primVector Δ i^2)=2*Δ-1 ∧
 (∑i:Fin 2,descVector Δ i*primVector Δ i)=0:=by
 have A:0≤Δ:=by linarith
 have B:0≤Δ-1:=by linarith
 norm_num [descVector,primVector,Fin.sum_univ_succ,neg_sq,sq_sqrt A,sq_sqrt B]
 <;>ring_nf <;>simp

theorem distinct_secondary_shift{Δ:ℝ}(hΔ:2≤Δ):1<ratio Δ:=by
 unfold ratio
 apply (lt_div_iff₀ (by linarith:0<2*Δ+1)).mpr
 linarith

#print axioms measured_eigensystem
#print axioms measured_basis_norm
end AdS5CFT4.Protected.GlobalQuartic.Excited
