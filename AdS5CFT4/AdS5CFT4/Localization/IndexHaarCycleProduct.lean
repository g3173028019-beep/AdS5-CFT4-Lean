import AdS5CFT4.Localization.IndexHaarMomentRule
import AdS5CFT4.Localization.IndexHaarJointMeasure

/-! Closed multiplicity product of the recursively measured stable
Haar moments. The finite partition weight is the usual z_lambda. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset Complex
open scoped ComplexConjugate

noncomputable def cycleFactor (L:List ℕ) (k:ℕ) : ℂ :=
  (k:ℂ)^(L.count k) * ((L.count k).factorial:ℂ)

theorem cycleFactor_cons_ne (L:List ℕ) {i k:ℕ} (h:i≠k) :
    cycleFactor (k::L) i=cycleFactor L i := by
  simp [cycleFactor,List.count_cons,h,Ne.symm h]

theorem cycleFactor_cons_self (L:List ℕ) (k:ℕ) :
    cycleFactor (k::L) k=(k:ℂ)*(L.count k+1:ℕ)*cycleFactor L k := by
  simp [cycleFactor,List.count_cons,Nat.factorial_succ,pow_succ]
  ring

theorem product_with_erase (L:List ℕ) (k:ℕ) :
    (∏ i ∈ L.toFinset, cycleFactor L i)=cycleFactor L k*(∏ i∈L.toFinset.erase k,cycleFactor L i) := by
  by_cases h:k∈L.toFinset
  · exact (mul_prod_erase _ _ h).symm
  · have hm:k∉L := by simpa using h
    have hz : L.count k=0 := List.count_eq_zero_of_not_mem hm
    rw [Finset.erase_eq_self.mpr h]
    simp [cycleFactor,hz]

theorem cycleWeight_product (L:List ℕ) :
    cycleWeight L=∏ k ∈ L.toFinset, cycleFactor L k := by
  induction L with
  | nil => simp [cycleWeight]
  | cons k L ih =>
    rw [cycleWeight,ih,product_with_erase L k,product_with_erase (k::L) k,
      cycleFactor_cons_self]
    have H : ((k::L).toFinset.erase k)=L.toFinset.erase k := by simp
    rw [H]
    have HH : (∏ i∈L.toFinset.erase k,cycleFactor (k::L) i)=
        ∏ i∈L.toFinset.erase k,cycleFactor L i := by
      apply prod_congr rfl
      intro i hi
      exact cycleFactor_cons_ne L (ne_of_mem_erase hi)
    rw [HH]
    ring

theorem stable_haar_joint {N:ℕ} (L R:List ℕ) (hpL:∀ k∈L,0<k) (hpR:∀ k∈R,0<k)
    (hR:R.sum≤N) :
    ordinaryExpect (fun x:Fin N→ℝ=>traceWord L x*conj (traceWord R x)) =
      if L.Perm R then ∏ k∈L.toFinset, (k:ℂ)^(L.count k)*((L.count k).factorial:ℂ) else 0 := by
  rw [ordinary_joint L R hpL hpR hR,momentRule_cycle,cycleWeight_product]
  rfl

#print axioms stable_haar_joint
end AdS5CFT4.Localization.IndexHaarStable
