import AdS5CFT4.Perturbative.QSCHahnJacobiCount
import Mathlib.Data.Finset.Sort
/-! # Exact ordered real root array of the measured finite-spin polynomial
The n distinct real roots already proved give a genuine order embedding
Fin n → ℝ, exhausting the physical Q roots. Its product factorization
uses the actual monic Jacobi polynomial and nonzero scale, not an
assumption of a complete distinct-root ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial Finset
open scoped BigOperators

def cRoots(n:ℕ):Finset ℂ:=by classical exact (jacPolyC n).roots.toFinset
def rRoots(n:ℕ):Finset ℝ:=by classical exact (cRoots n).image Complex.re

theorem cRoots_iff(n:ℕ)(z:ℂ):z∈cRoots n↔q n z=0:=by
  classical
  unfold cRoots
  rw [Multiset.mem_toFinset,jacPolyC_root_iff]

theorem cRoots_card(n:ℕ):(cRoots n).card=n:=by
  classical
  unfold cRoots
  rw [Multiset.toFinset_card_of_nodup (jac_roots_nodup n),jac_roots_card]

theorem root_re_cast {n:ℕ}{z:ℂ}(H:z∈cRoots n):z=(z.re:ℂ):=by
  apply Complex.ext
  · simp
  · simp [q_root_real ((cRoots_iff n z).mp H)]

theorem root_re_inj(n:ℕ):Set.InjOn Complex.re (cRoots n: Set ℂ):=by
  intro z H w K E
  exact (root_re_cast H).trans ((congrArg Complex.ofReal E).trans (root_re_cast K).symm)

theorem rRoots_card(n:ℕ):(rRoots n).card=n:=by
  classical
  unfold rRoots
  rw [card_image_of_injOn (root_re_inj n),cRoots_card]

theorem rRoots_iff(n:ℕ)(u:ℝ):u∈rRoots n↔q n (u:ℂ)=0:=by
  classical
  unfold rRoots
  rw [mem_image]
  constructor
  · rintro ⟨z,H,E⟩
    have Z:=root_re_cast H
    rw [E] at Z
    rw [←Z]
    exact (cRoots_iff n z).mp H
  · intro H
    exact ⟨(u:ℂ),(cRoots_iff n u).mpr H,Complex.ofReal_re u⟩

def rootOrder(n:ℕ):Fin n↪o ℝ:=(rRoots n).orderEmbOfFin (rRoots_card n)

theorem ordered_root(n:ℕ)(i:Fin n):q n (rootOrder n i:ℂ)=0:=
  (rRoots_iff n _).mp (orderEmbOfFin_mem _ _ i)

theorem rootOrder_strict(n:ℕ):StrictMono (rootOrder n):=(rootOrder n).strictMono

theorem root_product_c(n:ℕ)(z:ℂ):jacValue n z=(∏w∈cRoots n,(z-w)):=by
  classical
  rw [←jacPolyC_eval,(IsAlgClosed.splits (jacPolyC n)).eval_eq_prod_roots_of_monic (jacPolyC_monic n)]
  rw [Finset.prod_eq_multiset_prod]
  unfold cRoots
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (jac_roots_nodup n)]

theorem root_product_r(n:ℕ)(z:ℂ):jacValue n z=(∏u∈rRoots n,(z-(u:ℂ))):=by
  classical
  rw [root_product_c]
  unfold rRoots
  rw [prod_image (root_re_inj n)]
  apply prod_congr rfl
  intro w H
  rw [←root_re_cast H]

theorem q_ordered_product(n:ℕ)(z:ℂ):q n z=jacScale n*(∏i:Fin n,(z-((rootOrder n i:ℝ):ℂ))):=by
  classical
  rw [q_jacobi,root_product_r]
  have E:univ.image (rootOrder n)=rRoots n:=image_orderEmbOfFin_univ _ _
  rw [←E,prod_image (rootOrder n).injective.injOn]

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.q_ordered_product
