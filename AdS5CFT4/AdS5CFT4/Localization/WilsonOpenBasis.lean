import AdS5CFT4.Localization.WilsonOpenStanding
/-! Complete one-impurity spectrum of the Wilson defect open
chain, not only a family of guessed eigenfunctions. The
actual swap-sum operator is linear and symmetric in its tree
Gram, and the finite positive-length standing waves exhaust
the one-particle flavor vector space. -/
noncomputable section
open Finset Module
namespace AdS5CFT4.Localization.WilsonOpen

def hamLin(n:ℕ):Module.End ℝ (Fin (n+1)→ℝ) where
  toFun:=ham
  map_add' v u:=by
    funext i
    unfold ham
    simp only [Pi.add_apply]
    simp_rw [show ∀b:Fin n,v i+u i-(v (edge b i)+u (edge b i))=
      (v i-v (edge b i))+(u i-u (edge b i)) by intro;ring,sum_add_distrib]
  map_smul' c v:=by
    funext i
    unfold ham
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [←mul_sub,←mul_sum]
    rfl

theorem state_nonzero(n:ℕ)(r:Fin (n+1)):standing n r≠0:=by
  intro E
  have H:=congrFun E (0:Fin (n+1))
  exact (standing_nonzero n r).ne' H

theorem eigenvector(n:ℕ)(r:Fin (n+1)):
    Module.End.HasEigenvector (hamLin n) (band (momentum n r)) (standing n r):=by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    funext i
    exact actual_eigen n r i
  · exact state_nonzero n r

theorem band_inj(n:ℕ):Function.Injective (fun r:Fin (n+1)=>band (momentum n r)):=
  StrictMono.injective (fun _ _ E=>distinct_band n E)
theorem independent(n:ℕ):LinearIndependent ℝ (standing n):=
  Module.End.eigenvectors_linearIndependent' (hamLin n) _ (band_inj n) _ (eigenvector n)

def completeBasis(n:ℕ):Basis (Fin (n+1)) ℝ (Fin (n+1)→ℝ):=
  basisOfLinearIndependentOfCardEqFinrank' (standing n) (independent n)
    (by simp [Module.finrank_fintype_fun_eq_card])

theorem complete_basis(n:ℕ)(r:Fin (n+1)):completeBasis n r=standing n r:=by
  simp [completeBasis,coe_basisOfLinearIndependentOfCardEqFinrank']

theorem orthogonal_modes(n:ℕ){r s:Fin (n+1)}(D:r≠s):pair (standing n r) (standing n s)=0:=by
  have H:=ham_symmetric (standing n r) (standing n s)
  unfold pair at H
  simp_rw [actual_eigen,show ∀i:Fin (n+1),band (momentum n r)*standing n r i*standing n s i=
    band (momentum n r)*(standing n r i*standing n s i) by intro;ring,
    show ∀i:Fin (n+1),standing n r i*(band (momentum n s)*standing n s i)=
    band (momentum n s)*(standing n r i*standing n s i) by intro;ring,←mul_sum] at H
  have E:(band (momentum n r)-band (momentum n s))*pair (standing n r) (standing n s)=0:=by
    unfold pair
    linear_combination H
  exact (mul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr (fun Q=>D (band_inj n Q)))

#print axioms eigenvector
#print axioms complete_basis
#print axioms orthogonal_modes
end AdS5CFT4.Localization.WilsonOpen
