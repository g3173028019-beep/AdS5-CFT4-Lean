import AdS5CFT4.Protected.GlobalKKCubicResonance
import AdS5CFT4.Protected.GlobalKKZonalTriangle
/-! Full selected zonal scalar cubic resonance selection with no
angular triangle assumption: that condition follows from the actual
measured S³ triple product, or the angular product already vanishes.
Only the selected nonextremal nonderivative scalar vertex assumption
remains, exactly as in the underlying physical radial theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKResonance
open AdS5CFT4.Protected.GlobalCylinder

lemma angularTriple_swap(a b c:ℕ):angularTriple a b c=angularTriple b a c:=by
 unfold angularTriple
 congr 1
 exact intervalIntegral.integral_congr (by intro θ _;ring)

theorem actual_angular_triangle(a b c:Label)(h:angularTriple a.l b.l c.l≠0):
 ∃u,a.l+b.l=c.l+2*u:=by
 by_cases H:b.l≤a.l
 · obtain ⟨u,_,E⟩:=true_nonzero_triangle a.l b.l c.l H h
   exact ⟨u,E⟩
 · have P:angularTriple b.l a.l c.l≠0:=by rw [←angularTriple_swap];exact h
   obtain ⟨u,_,E⟩:=true_nonzero_triangle b.l a.l c.l (by omega) P
   exact ⟨u,by omega⟩

theorem full_zonal_resonance(a b c:Label)(v:ℕ)
 (h:a.Δ+b.Δ=c.Δ+2*((v:ℝ)+1))(L coupling:ℝ)
 (hr:frequency c=frequency a+frequency b):
 coupling*angularTriple a.l b.l c.l*cubicOverlap L a b c=0:=by
 by_cases H:angularTriple a.l b.l c.l=0
 · rw [H,mul_zero,zero_mul]
 · obtain ⟨u,U⟩:=actual_angular_triangle a b c H
   exact selected_full_cubic a b c u v ⟨U,h⟩ L _ _ hr

#print axioms actual_angular_triangle
#print axioms full_zonal_resonance
end AdS5CFT4.Protected.GlobalKKResonance
