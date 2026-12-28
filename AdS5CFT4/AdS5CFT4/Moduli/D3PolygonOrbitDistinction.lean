import AdS5CFT4.Moduli.D3PolygonDistances
/-! The indistinguishable low multipoles do not merely arise from a
global rotation of a single polygon. Distinct radii identify the two
groups under any origin-preserving Euclidean isometry; their actual
cross-ring W minimum then excludes such an isometry. -/
noncomputable section
open Complex Finset AdS5CFT4.Moduli
open scoped ComplexConjugate BigOperators
namespace AdS5CFT4.Moduli.Polygon
def support(n:ℕ)(ρ R:ℝ)(u:ℂ):Set RealSix:=
 Set.range (ringPos n ρ 1)∪Set.range (ringPos n R u)
theorem no_centered_isometry(n:ℕ)(hn:0<n)(ρ R:ℝ)(hρ:0<ρ)(hR:ρ<R)
 (f:RealSix→RealSix)(h0:f 0=0)
 (hf:∀x y,massSq (f x-f y)=massSq (x-y))
 (hmap:∀x∈support n ρ R 1,f x∈support n ρ R (halfPhase n)):False:=by
 have Rpos:0<R:=hρ.trans hR
 let a:=zeroIndex n hn
 let x:=ringPos n ρ 1 a
 let y:=ringPos n R 1 a
 have hx:massSq (f x)=ρ^2:=by
  have E:=hf x 0
  rw [h0,sub_zero,sub_zero,ring_radius_sq n hn ρ 1 (by simp) a] at E
  exact E
 have hy:massSq (f y)=R^2:=by
  have E:=hf y 0
  rw [h0,sub_zero,sub_zero,ring_radius_sq n hn R 1 (by simp) a] at E
  exact E
 have A:f x∈support n ρ R (halfPhase n):=hmap x (Or.inl ⟨a,rfl⟩)
 have B:f y∈support n ρ R (halfPhase n):=hmap y (Or.inr ⟨a,rfl⟩)
 have Hne:ρ^2≠R^2:=by nlinarith
 obtain ⟨a',ha'⟩:∃a',ringPos n ρ 1 a'=f x:=by
  rcases A with A|A
  · exact A
  · obtain ⟨b,hb⟩:=A
    rw [←hb,ring_radius_sq n hn R _ (half_unit n hn)] at hx
    exact False.elim (Hne hx.symm)
 obtain ⟨b',hb'⟩:∃b',ringPos n R (halfPhase n) b'=f y:=by
  rcases B with B|B
  · obtain ⟨b,hb⟩:=B
    rw [←hb,ring_radius_sq n hn ρ 1 (by simp)] at hy
    exact False.elim (Hne hy)
  · exact B
 have E:=hf x y
 rw [←ha',←hb',aligned_cross_attained n hn ρ R] at E
 exact (ne_of_gt (staggered_cross_strict n hn ρ R hρ Rpos a' b')) E
lemma point_sum_zero(n:ℕ)(hn:1<n)(ρ:ℝ)(u:ℂ)(hu:u*conj u=1):
 (∑a:Fin n,point n ρ u a)=0:=by
 have E:=finite_mixed_moment n (by omega) ρ u hu 1 0 hn (by omega)
 simpa using E
lemma ring_center(n:ℕ)(hn:1<n)(ρ:ℝ)(u:ℂ)(hu:u*conj u=1)(I:Fin 6):
 (∑a:Fin n,ringPos n ρ u a I)=0:=by
 fin_cases I
 · have E:=congrArg Complex.reAddGroupHom (point_sum_zero n hn ρ u hu)
   rw [map_sum,map_zero] at E
   simpa [ringPos,coord] using E
 · have E:=congrArg Complex.imAddGroupHom (point_sum_zero n hn ρ u hu)
   rw [map_sum,map_zero] at E
   simpa [ringPos,coord] using E
 all_goals simp [ringPos,coord]
theorem actual_two_ring_center(n:ℕ)(hn:1<n)(ρ R:ℝ)(u:ℂ)(hu:u*conj u=1):
 centered (bothPos n ρ R u):=by
 intro I
 simp only [bothPos,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right]
 rw [ring_center n hn ρ 1 (by simp),ring_center n hn R u hu,add_zero]
#print axioms no_centered_isometry
#print axioms actual_two_ring_center
end AdS5CFT4.Moduli.Polygon
