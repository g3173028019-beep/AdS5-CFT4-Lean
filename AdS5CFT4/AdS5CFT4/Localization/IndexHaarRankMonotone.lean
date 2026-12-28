import AdS5CFT4.Localization.IndexHaarRankHole
import AdS5CFT4.Localization.IndexHaarCycleProduct

/-! Uniform all-charge diagonal Haar moment bound, from exact isometry
under rank extension and the orthogonal lost-bottom Slater sector.
This does not use large-rank limit interchange. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Complex Finset MeasureTheory
open SchurGas
open scoped ComplexConjugate

theorem word_valid (N:ℕ) (L:List ℕ) (hp:∀ l∈L,0<l) :
    word N L∈good N 0 := by
  induction L with
  | nil => simpa [word] using vacuum_good N 0 (Nat.zero_le N)
  | cons l L ih =>
    have H := legalU_good (hp l (by simp)) (ih (fun k hk=>hp k (by simp [hk])))
    simpa [word] using H

theorem word_embed_diff (N:ℕ) (L:List ℕ) (hp:∀ l∈L,0<l) :
    word (N+1) L-embed (word N L)∈bad (N+1) := by
  induction L with
  | nil => simp [word,embed_vacuum]
  | cons l L ih =>
    have hpT : ∀ k∈L,0<k := fun k hk=>hp k (by simp [hk])
    have HT := ih hpT
    have HA := legalU_bad (l:=l) HT
    have HB := legalU_embed_defect (hp l (by simp)) (word_valid N L hpT)
    have H : word (N+1) (l::L)-embed (word N (l::L)) =
        legalU (N+1) l (word (N+1) L-embed (word N L))+
        (legalU (N+1) l (embed (word N L))-embed (legalU N l (word N L))) := by
      simp only [word,map_sub]
      abel
    rw [H]
    exact (bad _).add_mem HA HB

theorem pair_self_nonneg {N:ℕ} (F:State N) : 0≤(pair F F).re := by
  have H := pair_integral F F
  have hI : 0≤ ∫x,‖evalWave x F‖^2 ∂angles N :=
    integral_nonneg (fun _=>sq_nonneg _)
  have hH : (∫x,((‖evalWave x F‖^2:ℝ):ℂ) ∂angles N)=(N.factorial:ℂ)*pair F F := by
    simpa only [Complex.mul_conj',Complex.ofReal_pow] using H
  rw [integral_complex_ofReal] at hH
  have he := congrArg Complex.re hH
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at he
  have hp : 0 < (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos N
  exact nonneg_of_mul_nonneg_right (he ▸ hI) hp

theorem word_rank_monotone (N:ℕ) (L:List ℕ) (hp:∀ l∈L,0<l) :
    (pair (word N L) (word N L)).re ≤
      (pair (word (N+1) L) (word (N+1) L)).re := by
  let B := word (N+1) L-embed (word N L)
  have Hb : B∈bad (N+1) := word_embed_diff N L hp
  have H : word (N+1) L=embed (word N L)+B := by dsimp [B]; abel
  have H1 := embed_bad_pair (word N L) Hb
  have H2 : pair B (embed (word N L))=0 := by rw [← pair_conj,H1,map_zero]
  have H0 := pair_self_nonneg B
  calc
    _ ≤ (pair (word N L) (word N L)).re+(pair B B).re := le_add_of_nonneg_right H0
    _ = _ := by
      rw [H,pair_add_left,pair_add_right,pair_add_right,embed_pair,H1,H2]
      simp

theorem word_pair_upper (N:ℕ) (L:List ℕ) (hp:∀ l∈L,0<l) :
    (pair (word N L) (word N L)).re ≤ (cycleWeight L).re := by
  have hm : Monotone (fun M:ℕ=>(pair (word M L) (word M L)).re) :=
    monotone_nat_of_le_succ (fun M=>word_rank_monotone M L hp)
  let M := max N L.sum
  have H := hm (le_max_left N L.sum)
  have Hstable := actual_word_pair M L L hp hp (le_max_right N L.sum)
  simp only [momentRule_cycle,List.Perm.refl,ite_true] at Hstable
  exact H.trans_eq (congrArg Complex.re Hstable)

theorem ordinary_word_norm {N:ℕ} (L:List ℕ) :
    ordinaryExpect (fun x:Fin N→ℝ=>traceWord L x*conj (traceWord L x)) =
      pair (word N L) (word N L) := by
  unfold ordinaryExpect
  have H (x:Fin N→ℝ) : ordinaryDensity x*(traceWord L x*conj (traceWord L x)) =
      evalWave x (word N L)*conj (evalWave x (word N L))/(N.factorial:ℂ) := by
    rw [ordinaryDensity_wave,word_wave,map_mul]
    unfold traceWord
    ring
  simp_rw [H]
  rw [integral_div,pair_integral]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero N)

theorem all_rank_diagonal_upper {N:ℕ} (L:List ℕ) (hp:∀ l∈L,0<l) :
    (ordinaryExpect (fun x:Fin N→ℝ=>traceWord L x*conj (traceWord L x))).re ≤
      (∏ k ∈ L.toFinset, (k:ℂ)^(L.count k)*((L.count k).factorial:ℂ)).re := by
  rw [ordinary_word_norm]
  exact (cycleWeight_product L) ▸ word_pair_upper N L hp

#print axioms word_rank_monotone
#print axioms all_rank_diagonal_upper
end AdS5CFT4.Localization.IndexHaarStable
