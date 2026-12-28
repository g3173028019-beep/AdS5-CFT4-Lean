import AdS5CFT4.Localization.IndexHaarFockWords
import AdS5CFT4.Localization.IndexHaarFockAdjoint

/-! The actual joint circular moments satisfy a vacuum annihilation
recurrence throughout every fixed total charge ≤ finite rank. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Complex Finset
open SchurGas
open scoped ComplexConjugate

theorem pair_sub_right {N:ℕ} (Z F G:State N) :
    pair Z (F-G)=pair Z F-pair Z G := by
  have H := pair_add_right Z (F-G) G
  rw [sub_add_cancel] at H
  exact eq_sub_of_add_eq H.symm

theorem comm_pair_right {N k l:ℕ} {F:State N} (hF:F∈good N l) (Z:State N) :
    pair Z (D N k (U N l F)) = pair Z (U N l (D N k F)) +
      (if k=l then (k:ℂ) else 0)*pair Z F := by
  have H : ∀ x,evalWave x (D N k (U N l F)-U N l (D N k F))=
      evalWave x ((if k=l then (k:ℂ) else 0)•F) := by
    intro x
    rw [comm_wave_good hF x,map_smul,smul_eq_mul]
  have H2 := pair_wave_eq_right H Z
  rw [pair_sub_right,pair_smul_right] at H2
  by_cases h:k=l
  · simpa [h,sub_eq_iff_eq_add,mul_comm,add_comm] using H2
  · simpa [h,sub_eq_zero] using H2

theorem lower_word_pair (N k:ℕ) (hk:0<k) (L:List ℕ) (hpos:∀ l∈L,0<l)
    (hL:L.sum≤N) (Z:State N) :
    pair Z (D N k (word N L)) =
      (k:ℂ)*(L.count k:ℂ)*pair Z (word N (L.erase k)) := by
  induction L generalizing Z with
  | nil =>
    have H := pair_wave_eq_right (F:=D N k (vacuum N)) (H:=0)
      (fun x=>by rw [vacuum_lower hk x,map_zero]) Z
    simpa [word] using H
  | cons l L ih =>
    have hl : 0<l := hpos l (by simp)
    have hT : L.sum≤N := by simp only [List.sum_cons] at hL; omega
    have hp : ∀ d∈L,0<d := fun d hd=>hpos d (by simp [hd])
    have hf : word N L∈good N l := by
      apply good_mono (L:=N-L.sum) (K:=l) (by simp only [List.sum_cons] at hL; omega)
      exact word_good N L hp hT
    calc
      _ = pair Z (D N k (U N l (word N L))) := by
        simp only [word,legalU,LinearMap.comp_apply,←pair_UD,pair_clean_right]
      _ = pair Z (U N l (D N k (word N L)))+
          (if k=l then (k:ℂ) else 0)*pair Z (word N L) := comm_pair_right hf Z
      _ = (k:ℂ)*(L.count k:ℂ)*pair Z (word N (l::L.erase k))+
          (if k=l then (k:ℂ) else 0)*pair Z (word N L) := by
        rw [←pair_DU,ih hp hT, pair_DU]
        simp [word,legalU,pair_clean_right]
      _ = _ := by
        by_cases he:k=l
        · subst l
          by_cases hm:k∈L
          · have H := pair_wave_eq_right (fun x=>word_perm_wave (List.perm_cons_erase hm).symm x) Z
            rw [H]
            simp [List.count_cons, Nat.cast_add]
            ring
          · have H0 : L.count k=0 := List.count_eq_zero_of_not_mem hm
            simp [H0,List.count_cons]
        · simp [he, List.count_cons, List.erase_cons_tail, Ne.symm he]

theorem vacuum_pair_self (N:ℕ) : pair (vacuum N) (vacuum N)=1 := by
  rw [vacuum,pair_basis,self_overlap]
  have H : Function.Injective (intTuple (sea N)) := by
    intro i j h
    apply Fin.ext
    exact Int.ofNat_inj.mp h
  simp [H]

theorem vacuum_pair_word (N:ℕ) (L:List ℕ) (hpos:∀ l∈L,0<l) :
    pair (vacuum N) (word N L)=if L=[] then 1 else 0 := by
  cases L with
  | nil => simpa [word] using vacuum_pair_self N
  | cons l L =>
    have hl:=hpos l (by simp)
    rw [word,legalU,LinearMap.comp_apply,pair_clean_right,←pair_DU]
    have H := pair_wave_eq (F:=D N l (vacuum N)) (H:=0)
      (fun x=>by rw [vacuum_lower hl x,map_zero]) (word N L)
    simpa using H

noncomputable def momentRule : List ℕ→List ℕ→ℂ
  | [], R => if R=[] then 1 else 0
  | k::L,R => (k:ℂ)*(R.count k:ℂ)*momentRule L (R.erase k)

theorem erase_sum_le (k : ℕ) (L : List ℕ) : (L.erase k).sum≤L.sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    by_cases he : k=l
    · subst l; simp
    · simp [List.erase_cons_tail,he,Ne.symm he,ih]

theorem actual_word_pair (N:ℕ) (L R:List ℕ) (hL:∀ k∈L,0<k) (hR:∀ k∈R,0<k)
    (hRsum:R.sum≤N) : pair (word N L) (word N R)=momentRule L R := by
  induction L generalizing R with
  | nil => simpa [word,momentRule] using vacuum_pair_word N R hR
  | cons k L ih =>
    have hk:=hL k (by simp)
    have hp : ∀ l∈L,0<l := fun l hl=>hL l (by simp [hl])
    rw [word,legalU,LinearMap.comp_apply,pair_clean_left,pair_UD,
      lower_word_pair N k hk R hR hRsum]
    have hRp : ∀ j∈R.erase k,0<j := fun j hj=>hR j (List.mem_of_mem_erase hj)
    have hRs : (R.erase k).sum≤N := by
      exact le_trans (erase_sum_le k R) hRsum
    rw [ih (R.erase k) hp hRp hRs]
    rfl

#print axioms lower_word_pair
#print axioms actual_word_pair
end AdS5CFT4.Localization.IndexHaarStable
