import AdS5CFT4.Perturbative.KonishiCrossingMultiplicity

/-! Explicit comparison of two normalization conventions in the
literature: for real orthonormal components the sum with
1/√M has measured squared norm 2, not 1. Its raw overlap is
A√M; the unit radial overlap is A√(M/2). If a symbol A in a
source already absorbs a √2 conversion the numerical convention
changes. We record that conditional conversion, not a claim to
have disproved the paper's physical prediction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiCrossing
open Real

theorem paper_overlap (M : ℕ) (hm:0<M) (c:ℝ) :
    sourceOverlap (paperSinglet M) c=c*sqrt (M:ℝ) := by
  have P:0<(M:ℝ):=by exact_mod_cast hm
  unfold sourceOverlap paperSinglet
  simp_rw [show ∀ i j:Fin M,kr i j/sqrt (M:ℝ)*(c*kr i j)=
    (c/sqrt (M:ℝ))*kr i j^2 by intros;ring,←Finset.mul_sum]
  rw [kr_sq_sum]
  field_simp [(sqrt_pos.2 P).ne']
  rw [sq_sqrt P.le]

theorem conversion (M : ℕ) (hm:0<M) (c:ℝ) :
    sourceOverlap (paperSinglet M) c=sqrt 2*sourceOverlap (singlet M) c := by
  have P:0<(M:ℝ):=by exact_mod_cast hm
  rw [paper_overlap M hm,singlet_overlap M hm,sqrt_mul (by norm_num:0≤(2:ℝ))]
  field_simp [(sqrt_pos.2 P).ne',(sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne']
  rw [sq_sqrt P.le]

theorem source_gap_conversion (k:ℕ) {N:ℝ} (hn:0<N) :
    let J:ℝ:=k+2
    let M:=polarizations k
    sqrt 2*((2*J+radius 0 (-mixingUnit J N M))-(2*J-radius 0 (-mixingUnit J N M)))=
      2*ASource J N*sqrt (M:ℝ) := by
  dsimp only
  have P:1<(k:ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨_,_,E⟩ :=unit_weight_resonance P hn (polarizations k) (multiplicity_pos k)
  rw [E]
  unfold mixingUnit
  calc
    _ = 2*(sqrt 2*sourceOverlap (singlet (polarizations k)) (ASource ((k:ℝ)+2) N)) := by ring
    _ = _ := by rw [←conversion (polarizations k) (multiplicity_pos k),paper_overlap _ (multiplicity_pos k)];ring

#print axioms paper_overlap
#print axioms conversion
#print axioms source_gap_conversion
end AdS5CFT4.Perturbative.KonishiCrossing
