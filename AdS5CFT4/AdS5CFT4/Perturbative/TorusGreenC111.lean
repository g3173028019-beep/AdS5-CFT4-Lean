import AdS5CFT4.Perturbative.TorusGreenCubeLimit
import AdS5CFT4.Perturbative.TorusGreenFiniteCube
/-! Genuine absolutely convergent three-edge torus modular graph
C_{1,1,1}. All lattice sums are over actual integer momentum labels,
and the cubic integral is the actual real L4 Green field. No use
of the modular-graph identity C111=E3+ζ(3). -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex MeasureTheory Filter Finset
open scoped Topology UpperHalfPlane ENNReal
open TorusQuartic

theorem tripleWeight_nonneg(z:ℍ)(p:Triple Labels):
    0≤tripleWeight (realGreenCoeff z) p:=by
  unfold tripleWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (realGreenCoeff_nonneg z _) (realGreenCoeff_nonneg z _))
      (realGreenCoeff_nonneg z _)
  · rfl

theorem tripleCut_mem(s:Finset Labels)(p:Triple Labels):
    p∈tripleCut s ↔ p.1∈s∧p.2.1∈s∧p.2.2∈s:=by
  rcases p with ⟨x,y,w⟩
  simp [tripleCut]

theorem tripleCut_cover(u:Finset (Triple Labels)):
    ∃ s:Finset Labels,u⊆tripleCut s:=by
  refine ⟨u.image Prod.fst ∪ u.image (fun p=>p.2.1) ∪ u.image (fun p=>p.2.2),?_⟩
  intro p hp
  apply (tripleCut_mem _ p).mpr
  exact ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hp)),
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp)),
    mem_union_right _ (mem_image_of_mem _ hp)⟩

theorem tripleCut_mono:Monotone tripleCut:=by
  intro s t h p hp
  have H:=(tripleCut_mem s p).mp hp
  exact (tripleCut_mem t p).mpr ⟨h H.1,h H.2.1,h H.2.2⟩

theorem tripleCut_cofinal:Tendsto tripleCut atTop atTop:=by
  apply tendsto_atTop.2
  intro u
  obtain ⟨s,H⟩:=tripleCut_cover u
  filter_upwards [eventually_ge_atTop s] with t ht
  exact H.trans (tripleCut_mono ht)

theorem actual_triple_tendsto(z:ℍ):
    Tendsto (fun s:Finset Labels=>(∑ p∈tripleCut s,tripleWeight (realGreenCoeff z) p:ℝ))
      atTop (𝓝 (∫ x,(green z x)^3 ∂cell).re):=by
  have H:=green_partial_cube_limit z
  simp_rw [actual_finite_cube] at H
  have R:=(Complex.continuous_re.tendsto _).comp H
  simpa only [Function.comp_def,Complex.ofReal_re] using R

theorem triple_lattice_summable(z:ℍ):
    Summable (tripleWeight (realGreenCoeff z)):=by
  apply summable_of_sum_le (c:=(∫ x,(green z x)^3 ∂cell).re) (fun p=>tripleWeight_nonneg z p)
  intro u
  apply ge_of_tendsto (actual_triple_tendsto z)
  filter_upwards [(tendsto_atTop.1 tripleCut_cofinal) u] with s hs
  exact sum_le_sum_of_subset_of_nonneg hs (fun p hp hn=>tripleWeight_nonneg z p)

def c111(z:ℍ):ℝ:=∑' p:Triple Labels,tripleWeight (realGreenCoeff z) p

theorem actual_c111(z:ℍ):(∫ x,(green z x)^3 ∂cell)=(c111 z:ℂ):=by
  have H:=green_partial_cube_limit z
  simp_rw [actual_finite_cube] at H
  have R:=(Complex.continuous_ofReal.tendsto _).comp
    ((triple_lattice_summable z).hasSum.comp tripleCut_cofinal)
  exact tendsto_nhds_unique H R

theorem c111_nonneg(z:ℍ):0≤c111 z:=tsum_nonneg (tripleWeight_nonneg z)

#print axioms triple_lattice_summable
#print axioms actual_c111
end AdS5CFT4.Perturbative.Torus
