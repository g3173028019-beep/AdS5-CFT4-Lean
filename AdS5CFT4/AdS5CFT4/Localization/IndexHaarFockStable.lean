import AdS5CFT4.Localization.IndexHaarFockWave

/-! Filled-sea Pauli stability and the actual circular unweighted
commutator. A total positive charge budget protects the bottom orbitals. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset Finsupp Set

def filled {N:ℕ} (L:ℕ) (a:Tuple N) : Prop :=
  ∀ m<L,∃ i,a i=m

noncomputable def good (N L:ℕ) : Submodule ℂ (State N) :=
  Submodule.span ℂ {v | ∃ a:Tuple N, Function.Injective a ∧ filled L a ∧ v=basis a}

theorem good_basis {N L:ℕ} {a:Tuple N} (ha:Function.Injective a) (hf:filled L a) :
    basis a ∈ good N L := Submodule.subset_span ⟨a,ha,hf,rfl⟩

noncomputable def legalU (N l:ℕ) : State N→ₗ[ℂ] State N := clean.comp (U N l)

theorem legalU_wave {N:ℕ} (l:ℕ) (F:State N) (x:Fin N→ℝ) :
    evalWave x (legalU N l F)=IndexHaar.holD l x*evalWave x F := by
  rw [legalU,LinearMap.comp_apply,clean_wave,U_wave]

theorem filled_raise {N L l:ℕ} (hl:0<l) {a:Tuple N} (hf:filled L a)
    (i:Fin N) (hi:Function.Injective (raiseAt i l a)) :
    filled (L-l) (raiseAt i l a) := by
  intro m hm
  obtain ⟨j,hj⟩ := hf m (by omega)
  by_cases he:j=i
  · subst j
    obtain ⟨s,hs⟩ := hf (m+l) (by omega)
    have hsi : s≠i := by intro h; subst s; omega
    have H : (raiseAt i l a) i=(raiseAt i l a) s := by simp [raiseAt,hj,hs,hsi]
    exact (hsi (hi H).symm).elim
  · exact ⟨j,by simp [raiseAt,he,hj]⟩

theorem legalU_good {N L l:ℕ} (hl:0<l) {F:State N} (hF:F∈good N L) :
    legalU N l F ∈ good N (L-l) := by
  induction hF using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,hf,rfl⟩ := hv
    rw [legalU,LinearMap.comp_apply,U_basis,map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [clean_basis]
    by_cases h:Function.Injective (raiseAt i l a)
    · rw [if_pos h]
      exact good_basis h (filled_raise hl hf i h)
    · exact if_neg h ▸ (good N (L-l)).zero_mem
  | zero => simp
  | add v w hv hw ihv ihw =>
    simpa only [map_add] using (good N (L-l)).add_mem ihv ihw
  | smul c v hv ih =>
    simpa only [map_smul] using (good N (L-l)).smul_mem c ih

theorem filled_count {N k:ℕ} {a:Tuple N} (ha:Function.Injective a) (hf:filled k a) :
    (univ.filter (fun i:Fin N=>a i<k)).card=k := by
  apply (Finset.card_bij (s:=univ.filter (fun i:Fin N=>a i<k))
    (t:=range k) (fun i _=>a i) _ _ _).trans (by simp)
  · intro i hi
    simpa using (Finset.mem_filter.mp hi).2
  · intro i hi j hj he
    exact ha he
  · intro j hj
    obtain ⟨i,hi⟩:=hf j (Finset.mem_range.mp hj)
    exact ⟨i,by simp [hi,Finset.mem_range.mp hj],hi⟩

theorem comm_wave_basis {N:ℕ} {k l:ℕ} (a:Tuple N) (ha:Function.Injective a)
    (hf:filled l a) (x:Fin N→ℝ) :
    evalWave x (D N k (U N l (basis a))-U N l (D N k (basis a))) =
      (if k=l then (k:ℂ) else 0)*evalWave x (basis a) := by
  rw [comm_basis,map_sum]
  by_cases he:k=l
  · subst k
    have H (i:Fin N) : (if a i<l ∧ l≤a i+l then basis (Function.update a i (a i+l-l)) else 0) =
        if a i<l then basis a else 0 := by simp
    simp_rw [H]
    have E (i:Fin N) : evalWave x (if a i<l then basis a else 0) =
        if a i<l then evalWave x (basis a) else 0 := by split_ifs <;> simp
    simp_rw [E]
    rw [←sum_filter,sum_const,nsmul_eq_mul,filled_count ha hf]
    simp
  · rw [if_neg he,zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h:a i<k ∧ k≤a i+l
    · rw [if_pos h]
      have hl : a i+l-k<l := by omega
      obtain ⟨j,hj⟩ := hf _ hl
      have hne:j≠i := by intro hh; subst j; omega
      apply eval_bad
      intro hi
      have H : Function.update a i (a i+l-k) i =
          Function.update a i (a i+l-k) j := by simp [hne,hj]
      exact hne (hi H).symm
    · rw [if_neg h,map_zero]

theorem comm_wave_good {N k l:ℕ} {F:State N} (hF:F∈good N l) (x:Fin N→ℝ) :
    evalWave x (D N k (U N l F)-U N l (D N k F)) =
      (if k=l then (k:ℂ) else 0)*evalWave x F := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨a,ha,hf,rfl⟩ := hF
    exact comm_wave_basis a ha hf x
  | zero => simp
  | add F G hF hG ihF ihG =>
    simp only [map_add,map_sub] at *
    rw [show evalWave x (D N k (U N l F))+evalWave x (D N k (U N l G))-
        (evalWave x (U N l (D N k F))+evalWave x (U N l (D N k G))) =
        (evalWave x (D N k (U N l F))-evalWave x (U N l (D N k F)))+
        (evalWave x (D N k (U N l G))-evalWave x (U N l (D N k G))) by ring,
      ihF,ihG,mul_add]
  | smul c F hF ih =>
    simp only [map_smul,map_sub,smul_eq_mul] at *
    rw [←mul_sub,ih]
    ring

def sea (N:ℕ) : Tuple N := fun i => i.val

noncomputable def vacuum (N:ℕ) : State N := basis (sea N)

theorem sea_injective (N:ℕ) : Function.Injective (sea N) := fun _ _ h => Fin.ext h

theorem vacuum_good (N L:ℕ) (h:L≤N) : vacuum N∈good N L :=
  good_basis (sea_injective N) (fun m hm=>⟨⟨m,by omega⟩,rfl⟩)

theorem vacuum_lower {N k:ℕ} (hk:0<k) (x:Fin N→ℝ) :
    evalWave x (D N k (vacuum N))=0 := by
  rw [vacuum,D_basis,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : k ≤ sea N i
  · rw [if_pos h]
    change k ≤ i.val at h
    let j:Fin N:=⟨i.val-k,by omega⟩
    have hne:j≠i := by intro he; have := congrArg Fin.val he; dsimp [j] at this; omega
    apply eval_bad
    intro hgood
    have H : lowerAt i k (sea N) i=lowerAt i k (sea N) j := by simp [lowerAt,sea,j,hne]
    exact hne (hgood H).symm
  · rw [if_neg h,map_zero]

#print axioms legalU_good
#print axioms comm_wave_good
#print axioms vacuum_lower
end AdS5CFT4.Localization.IndexHaarStable
