import AdS5CFT4.Moduli.CoulombThresholdPolarRead
/-! Finite exact mass-squared weighting of measured cusp coefficients,
including degenerate thresholds. Every actual root belongs to one
threshold and the union of two finite supports is enough for comparison. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Real Finset
open scoped BigOperators
def thresholdSet{ι:Type*}[Fintype ι](m:ι→ℝ):Finset ℝ:=
 univ.image (fun r=>4*(m r)^2)
lemma actual_cusp_moment{ι:Type*}[Fintype ι](m w:ι→ℝ)(T:Finset ℝ)
 (hT:∀r:ι,4*(m r)^2∈T):
 (∑s∈T,(s/4)*weightedAt m w s)=∑r:ι,(m r)^2*w r:=by
 unfold weightedAt
 simp only [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl;intro r _
 rw [sum_eq_single (4*(m r)^2)]
 · simp
 · intro s _ h;simp [show 4*(m r)^2≠s from h.symm]
 · intro H;exact (H (hT r)).elim
theorem mass_moment_from_cusp{ι κ:Type*}[Fintype ι][Fintype κ](m w:ι→ℝ)(n z:κ→ℝ)
 (mp:∀r,0<m r)(np:∀r,0<n r)
 (H:∀s>0,weightedAt m w s=weightedAt n z s):
 (∑r:ι,(m r)^2*w r)=∑r:κ,(n r)^2*z r:=by
 let T:=thresholdSet m∪thresholdSet n
 have Pm(r:ι):4*(m r)^2∈T:=mem_union_left _ (mem_image_of_mem _ (mem_univ r))
 have Pn(r:κ):4*(n r)^2∈T:=mem_union_right _ (mem_image_of_mem _ (mem_univ r))
 have TP(s:ℝ)(hs:s∈T):0<s:=by
  rcases mem_union.mp hs with hs|hs
  · obtain ⟨r,_,rfl⟩:=mem_image.mp hs
    exact mul_pos (by norm_num) (sq_pos_of_pos (mp r))
  · obtain ⟨r,_,rfl⟩:=mem_image.mp hs
    exact mul_pos (by norm_num) (sq_pos_of_pos (np r))
 rw [←actual_cusp_moment m w T Pm,←actual_cusp_moment n z T Pn]
 apply sum_congr rfl;intro s hs
 rw [H s (TP s hs)]
theorem rootD_mass_positive{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)(sep:∀r:RootPair N,rootD x r≠0)
 (r:RootPair N):0<rootMass g x r:=by
 unfold rootMass
 rw [physical_mass_exact gp]
 exact mul_pos gp (sqrt_pos.mpr (mass_pos (sep r)))
def polarMassMoment{N:ℕ}(g:ℝ)(x:Positions N)(u:RealSix):ℝ:=
 ∑r:RootPair N,(rootMass g x r)^2*transverseWeight (rootD x r) u
theorem actual_polarized_moment_eq{N M:ℕ}{g h:ℝ}(gp:0<g)(hp:0<h)(x:Positions N)(y:Positions M)
 (sx:∀r:RootPair N,rootD x r≠0)(sy:∀r:RootPair M,rootD y r≠0)
 (B:RootPair N→FullScalarFrame)(C:RootPair M→FullScalarFrame)
 (hB:framesAdapted x B)(hC:framesAdapted y C)(u:RealSix)(c d:ℝ)
 (E:∀s>0,polarizedSpectrum g x B u c s=polarizedSpectrum h y C u d s):
 polarMassMoment g x u=polarMassMoment h y u:=by
 unfold polarMassMoment
 apply mass_moment_from_cusp _ _ _ _ (rootD_mass_positive gp x sx) (rootD_mass_positive hp y sy)
 intro S HS
 apply unique_weighted_at _ _ _ _ c d _ HS
 intro s S0
 simpa only [actual_polarized_spectrum g x sx B hB,actual_polarized_spectrum h y sy C hC] using E s S0
#print axioms mass_moment_from_cusp
#print axioms actual_polarized_moment_eq
end AdS5CFT4.Moduli.CoulombThreshold
