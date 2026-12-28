import AdS5CFT4.Localization.IndexHaarFockStable

/-! Actual multiwinding trace waves stay in the filled-bottom subspace
throughout the finite stable window, not just at the ground state. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset

theorem good_mono {N L K:ℕ} (h:K≤L) : good N L ≤ good N K := by
  apply Submodule.span_mono
  rintro F ⟨a,ha,hf,rfl⟩
  exact ⟨a,ha,fun m hm=>hf m (lt_of_lt_of_le hm h),rfl⟩

noncomputable def word (N:ℕ) : List ℕ→State N
  | [] => vacuum N
  | l::L => legalU N l (word N L)

theorem word_wave (N:ℕ) (L:List ℕ) (x:Fin N→ℝ) :
    evalWave x (word N L)=(L.map (fun l=>IndexHaar.holD l x)).prod*evalWave x (vacuum N) := by
  induction L with
  | nil => simp [word]
  | cons l L ih => simp [word,legalU_wave,ih,mul_assoc]

theorem word_good (N:ℕ) (L:List ℕ) (hpos:∀ l∈L,0<l) (hL:L.sum≤N) :
    word N L ∈ good N (N-L.sum) := by
  induction L with
  | nil => simpa [word] using vacuum_good N N le_rfl
  | cons l L ih =>
    have hl : 0<l := hpos l (by simp)
    have hT : L.sum≤N := by simp only [List.sum_cons] at hL; omega
    have Hg := ih (fun d hd=>hpos d (by simp [hd])) hT
    have H := legalU_good hl Hg
    simpa only [word,List.sum_cons,Nat.sub_sub,add_comm] using H

theorem word_perm_wave {N:ℕ} {L R:List ℕ} (h:L.Perm R) (x:Fin N→ℝ) :
    evalWave x (word N L)=evalWave x (word N R) := by
  rw [word_wave,word_wave,(h.map (fun l=>IndexHaar.holD l x)).prod_eq]

#print axioms word_good
#print axioms word_perm_wave
end AdS5CFT4.Localization.IndexHaarStable
