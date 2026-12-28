import AdS5CFT4.Protected.FtermAmbientIntegerLayer
import AdS5CFT4.Protected.FtermIntegerSpectralGap
import AdS5CFT4.Protected.FtermMeasuredSpectralCeiling
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
noncomputable section
namespace AdS5CFT4.Protected.FtermBound
open Finset MvPolynomial Matrix Gaussian
open AdS5CFT4.Perturbative.HolomorphicFterm
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
lemma scalar_action{κ:Type*}[Fintype κ][DecidableEq κ](x:ℂ)(v:κ→ℂ):(Matrix.scalar κ x)*ᵥv=x•v:=by
 funext d;simp [Matrix.scalar_apply,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul,smul_eq_mul]
lemma actual_ambient_root{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l)(P0:P≠0)(γ:ℂ)(HE:H P=C γ*P):
 Polynomial.IsRoot ((ambientIntMatrix (F:=F) (ι:=ι) l).charpoly.map (Int.castRingHom ℂ)) γ:=by
 rw [←Matrix.charpoly_map,Polynomial.IsRoot,Matrix.eval_charpoly]
 obtain ⟨Z,E⟩:=actual_ambient_eigen P HP P0 γ HE
 apply Matrix.exists_mulVec_eq_zero_iff.mp
 refine ⟨ambientVector (l:=l) P,Z,?_⟩
 rw [sub_mulVec,E,scalar_action,sub_self]
lemma actual_eigen_ceiling{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l)(P0:P≠0)(γ:ℝ)(HE:H P=C (γ:ℂ)*P):
 0≤γ∧γ≤2*(Fintype.card ι:ℝ)*((l-1:ℕ):ℝ)*(l:ℝ):=by
 have E:=actual_spectral_ceiling P HP
 rw [HE,inner_scalarL,Complex.conj_ofReal,Complex.re_ofReal_mul] at E
 have D:=Gaussian.self_pos P P0
 exact ⟨(mul_nonneg_iff_of_pos_right D).mp E.1,le_of_mul_le_mul_right E.2 D⟩
/-- Physical polynomial eigenstate, all ambient monomials for D, actual nonnegative
factorization and nonzero eigenstates supplied by the finite measured spectral theorem. -/
theorem actual_ambient_gap{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l)(P0:P≠0)(γ:ℝ)(HPOS:0<γ)(HE:H P=C (γ:ℂ)*P)
 (lam:AmbientLabel F ι l→ℝ)
 (FACT:(ambientIntMatrix (F:=F) (ι:=ι) l).charpoly.map (Int.castRingHom ℂ)=∏i:AmbientLabel F ι l,(Polynomial.X-Polynomial.C (lam i:ℂ)))
 (EIGEN:∀i,∃R:Poly F ι,R.IsHomogeneous l∧R≠0∧H R=C (lam i:ℂ)*R):
 1≤(max 1 (2*(Fintype.card ι:ℝ)*((l-1:ℕ):ℝ)*(l:ℝ)))^(Fintype.card (AmbientLabel F ι l)-1)*γ:=by
 let M:=max 1 (2*(Fintype.card ι:ℝ)*((l-1:ℕ):ℝ)*(l:ℝ))
 have B (i:AmbientLabel F ι l):0≤lam i∧lam i≤M:=by
  obtain ⟨R,RH,R0,RE⟩:=EIGEN i
  have D:=actual_eigen_ceiling R RH R0 (lam i) RE
  exact ⟨D.1,D.2.trans (le_max_right _ _)⟩
 have K:=actual_ambient_root P HP P0 (γ:ℂ) HE
 rw [FACT,Polynomial.isRoot_prod] at K
 obtain ⟨j,_,HJ⟩:=K
 have E:(γ:ℂ)=(lam j:ℂ):=by simpa [Polynomial.IsRoot,sub_eq_zero] using HJ
 have E0:γ=lam j:=by exact_mod_cast E
 have G:=AdS5CFT4.Protected.FtermIntegerSpectral.actual_finite_rank_gap ((ambientIntMatrix (F:=F) (ι:=ι) l).charpoly) lam (fun i=>(B i).1) M (le_max_left _ _) (fun i=>(B i).2) FACT j (by rwa [←E0])
 simpa only [←E0,M] using G
#print axioms actual_ambient_root
#print axioms actual_eigen_ceiling
#print axioms actual_ambient_gap
end AdS5CFT4.Protected.FtermBound
