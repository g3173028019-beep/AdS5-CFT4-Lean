import Mathlib
/-! Genuine two-dimensional unit-cell unfolding for arbitrary
measurable nonnegative functions in lifted torus coordinates.
Uses an actual disjoint cover by half-open integer rectangles
and Lebesgue translation for each cell; the resulting identity
allows positive Tonelli before asserting finite Bochner mass. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Function
namespace AdS5CFT4.Localization.CoulombTorus

def unitSquare:Set (ℝ×ℝ):=Ioc 0 1 ×ˢ Ioc 0 1
def integerTile(i:ℤ×ℤ):Set (ℝ×ℝ):=Ioc (i.1:ℝ) (i.1+1) ×ˢ Ioc (i.2:ℝ) (i.2+1)
def translation(i:ℤ×ℤ)(q:ℝ×ℝ):ℝ×ℝ:=q+((i.1:ℝ),(i.2:ℝ))

theorem tile_cover:(⋃i:ℤ×ℤ,integerTile i)=univ:=by
  ext q
  constructor
  · simp
  · intro _
    have A:q.1∈⋃m:ℤ,Ioc (m:ℝ) (m+1):=by rw [iUnion_Ioc_intCast];simp
    have B:q.2∈⋃m:ℤ,Ioc (m:ℝ) (m+1):=by rw [iUnion_Ioc_intCast];simp
    obtain ⟨m,M⟩:=mem_iUnion.mp A
    obtain ⟨n,N⟩:=mem_iUnion.mp B
    exact mem_iUnion.mpr ⟨(m,n),⟨M,N⟩⟩
theorem tile_disjoint:Pairwise (Disjoint on integerTile):=by
  intro i j I
  change Disjoint (integerTile i) (integerTile j)
  rw [Set.disjoint_left]
  intro q Qi Qj
  apply I
  apply Prod.ext
  · by_contra E
    exact (Set.disjoint_left.mp (pairwise_disjoint_Ioc_intCast (α:=ℝ) E) Qi.1 Qj.1)
  · by_contra E
    exact (Set.disjoint_left.mp (pairwise_disjoint_Ioc_intCast (α:=ℝ) E) Qi.2 Qj.2)

theorem tile_measurable(i:ℤ×ℤ):MeasurableSet (integerTile i):=measurableSet_Ioc.prod measurableSet_Ioc
theorem preimage_unit(i:ℤ×ℤ):translation i ⁻¹' integerTile i=unitSquare:=by
  ext q
  simp only [Set.mem_preimage,translation,integerTile,unitSquare,Set.mem_prod,mem_Ioc,Prod.fst_add,Prod.snd_add]
  constructor
  · rintro ⟨⟨A,B⟩,⟨C,D⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨A,B⟩,⟨C,D⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem cell_translation(f:ℝ×ℝ→ℝ≥0∞)(M:Measurable f)(i:ℤ×ℤ):
    (∫⁻q in unitSquare,f (translation i q))=∫⁻q in integerTile i,f q:=by
  have P:MeasurePreserving (translation i) (volume:Measure (ℝ×ℝ)) volume:=
    measurePreserving_add_right volume ((i.1:ℝ),(i.2:ℝ))
  have E:=P.setLIntegral_comp_preimage (tile_measurable i) M
  rw [preimage_unit i] at E
  exact E

theorem positive_unfold(f:ℝ×ℝ→ℝ≥0∞)(M:Measurable f):
    (∫⁻q in unitSquare,∑'i:ℤ×ℤ,f (translation i q))=∫⁻q,f q:=by
  rw [lintegral_tsum (f:=fun (i:ℤ×ℤ) (q:ℝ×ℝ)=>f (translation i q)) (fun i=>(M.comp (by unfold translation;fun_prop)).aemeasurable)]
  simp_rw [cell_translation f M]
  rw [←lintegral_iUnion tile_measurable tile_disjoint,tile_cover,Measure.restrict_univ]

#print axioms tile_disjoint
#print axioms positive_unfold
end AdS5CFT4.Localization.CoulombTorus
