import AdS5CFT4.Localization.IndexHaarRankEmbed

/-! The lost-bottom sector is orthogonal to every embedded occupation
wave and stays lost under each true positive-winding shift. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Complex Matrix Finset Finsupp
open SchurGas

def noBottom {N:ℕ} (a:Tuple N) : Prop := ∀ i, a i≠0

noncomputable def bad (N:ℕ) : Submodule ℂ (State N) :=
  Submodule.span ℂ {v | ∃ a:Tuple N, Function.Injective a ∧ noBottom a ∧ v=basis a}

theorem bad_basis {N:ℕ} {a:Tuple N} (ha:Function.Injective a) (hb:noBottom a) :
    basis a∈bad N := Submodule.subset_span ⟨a,ha,hb,rfl⟩

theorem noBottom_raise {N:ℕ} {a:Tuple N} (h:noBottom a) (i:Fin N) (l:ℕ) :
    noBottom (raiseAt i l a) := by
  intro j
  by_cases he:j=i
  · subst j; simp [raiseAt,h i]
  · simp [raiseAt,he,h j]

theorem legalU_bad {N l:ℕ} {F:State N} (hF:F∈bad N) : legalU N l F∈bad N := by
  induction hF using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,hb,rfl⟩:=hv
    rw [legalU,LinearMap.comp_apply,U_basis,map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [clean_basis]
    by_cases h:Function.Injective (raiseAt i l a)
    · rw [if_pos h]
      exact bad_basis h (noBottom_raise hb i l)
    · exact if_neg h ▸ (bad N).zero_mem
  | zero => simp
  | add v w hv hw ihv ihw =>
    simpa only [map_add] using (bad N).add_mem ihv ihw
  | smul c v hv ih =>
    simpa only [map_smul] using (bad N).smul_mem c ih

theorem bottom_shift_lost {N l:ℕ} (hl:0<l) (a:Tuple N) :
    noBottom (raiseAt (0:Fin (N+1)) l (extendTuple a)) := by
  intro j
  cases j using Fin.cases
  · simp [raiseAt,hl.ne']
  · rename_i j
    simp [raiseAt]

theorem legalU_embed_defect {N l:ℕ} (hl:0<l) {F:State N} (hF:F∈good N 0) :
    legalU (N+1) l (embed F)-embed (legalU N l F) ∈ bad (N+1) := by
  induction hF using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,hb,rfl⟩:=hv
    rw [embed_basis,legalU,legalU,LinearMap.comp_apply,LinearMap.comp_apply,U_basis,U_basis,map_sum,Fin.sum_univ_succ]
    have H (i:Fin N) :
        clean (basis (raiseAt i.succ l (extendTuple a))) =
          embed (clean (basis (raiseAt i l a))) := by
      rw [extend_raise,clean_basis,clean_basis]
      by_cases H : Function.Injective (raiseAt i l a)
      · simp [H,(extendTuple_injective _).mpr H]
      · have H2 : ¬Function.Injective (extendTuple (raiseAt i l a)) := fun he=>H ((extendTuple_injective _).mp he)
        simp [H,H2]
    simp_rw [H]
    simp only [map_sum,add_sub_cancel_right]
    rw [clean_basis]
    by_cases h:Function.Injective (raiseAt (0:Fin (N+1)) l (extendTuple a))
    · rw [if_pos h]
      exact bad_basis h (bottom_shift_lost hl a)
    · exact if_neg h ▸ (bad (N+1)).zero_mem
  | zero => simp
  | add F G hF hG ihF ihG =>
    simp only [map_add]
    rw [show legalU (N+1) l (embed F)+legalU (N+1) l (embed G)-
        (embed (legalU N l F)+embed (legalU N l G)) =
        (legalU (N+1) l (embed F)-embed (legalU N l F))+
        (legalU (N+1) l (embed G)-embed (legalU N l G)) by abel]
    exact (bad _).add_mem ihF ihG
  | smul c F hF ih =>
    simp only [map_smul,← smul_sub]
    exact (bad _).smul_mem c ih

theorem missing_bottom_pair {N:ℕ} (a:Tuple N) {b:Tuple (N+1)} (h:noBottom b) :
    pair (embed (basis a)) (basis b)=0 := by
  rw [embed_basis,pair_basis]
  apply missing_orbital _ _ (0:Fin (N+1))
  intro j
  simp [intTuple]
  intro H
  exact h j (by exact_mod_cast H.symm)

theorem embed_bad_pair {N:ℕ} (F:State N) {G:State (N+1)} (hG:G∈bad (N+1)) :
    pair (embed F) G=0 := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨b,hb,h,rfl⟩:=hG
    induction F using Finsupp.induction_linear with
    | zero => simp
    | add F H ihF ihH => simp [ihF,ihH]
    | single a c =>
      rw [←Finsupp.smul_single_one]
      change pair (embed (c•basis a)) (basis b)=0
      rw [map_smul,pair_smul_left,missing_bottom_pair a h,mul_zero]
  | zero => simp
  | add F H hF hH ihF ihH => simp [ihF,ihH]
  | smul c F hF ih => simp [ih]

#print axioms legalU_embed_defect
#print axioms embed_bad_pair
end AdS5CFT4.Localization.IndexHaarStable
