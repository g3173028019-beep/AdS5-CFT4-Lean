import AdS5CFT4.Localization.IndexHaarFockRecurrence

/-! The actual stable Haar recursion has the cycle-multiplicity pairing
coefficient. Separate finite combinatorics; no invariant-integration
identity is assumed. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset

noncomputable def cycleWeight : List ℕ→ℂ
  | [] => 1
  | k::L => (k:ℂ)*(L.count k+1:ℕ)*cycleWeight L

theorem erase_perm_iff {k:ℕ} {L R:List ℕ} (h:k∈R) :
    L.Perm (R.erase k) ↔ (k::L).Perm R := by
  constructor
  · intro hp
    exact (hp.cons k).trans (List.perm_cons_erase h).symm
  · intro hp
    exact (hp.trans (List.perm_cons_erase h)).cons_inv

theorem momentRule_cycle (L R:List ℕ) :
    momentRule L R=if L.Perm R then cycleWeight L else 0 := by
  induction L generalizing R with
  | nil =>
    cases R <;> simp [momentRule,cycleWeight]
  | cons k L ih =>
    rw [momentRule,ih]
    by_cases hm:k∈R
    · by_cases hp:(k::L).Perm R
      · rw [if_pos hp,if_pos ((erase_perm_iff hm).mpr hp),cycleWeight]
        have H := hp.count_eq k
        rw [← H]
        simp
      · have hp' : ¬L.Perm (R.erase k) := fun h=>hp ((erase_perm_iff hm).mp h)
        simp [hp,hp']
    · have hcount : R.count k=0 := List.count_eq_zero_of_not_mem hm
      have hn : ¬(k::L).Perm R := by
        intro hp
        exact hm (hp.mem_iff.mp (by simp))
      simp [hcount,hn]

#print axioms momentRule_cycle
end AdS5CFT4.Localization.IndexHaarStable
