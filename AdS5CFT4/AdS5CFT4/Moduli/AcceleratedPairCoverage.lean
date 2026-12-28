import AdS5CFT4.Moduli.AcceleratedPairGeometry
/-! The explicit conformal chart covers exactly the positive-depth
Lorentzian connected semicircle, including x=0. No choices of
a disconnected static-gauge branch are needed. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Set Matrix
lemma ratio_sqrt{q t s:ℝ}(hq:0<q)(hs:0<s)(H:s^2=q^2+t^2):
 sqrt (1+(t/q)^2)=s/q:=by
 have E:1+(t/q)^2=(s/q)^2:=by field_simp [hq.ne'];nlinarith only [H]
 rw [E,Real.sqrt_sq (div_nonneg hs.le hq.le)]
lemma sin_arctan_scaled{q t s:ℝ}(hq:0<q)(hs:0<s)(H:s^2=q^2+t^2):
 sin (arctan (t/q))=t/s:=by
 rw [Real.sin_arctan,ratio_sqrt hq hs H]
 field_simp [hq.ne',hs.ne']
lemma cos_arctan_scaled{q t s:ℝ}(hq:0<q)(hs:0<s)(H:s^2=q^2+t^2):
 cos (arctan (t/q))=q/s:=by
 rw [Real.cos_arctan,ratio_sqrt hq hs H]
 field_simp [hq.ne',hs.ne']
theorem actual_patch_covers{b t x z:ℝ}(hb:0<b)(hz:0<z)(H:x^2+z^2-t^2=b^2):
 ∃τ∈patch,∃σ∈patch,embed b τ σ=![t,x,z]:=by
 let s:=sqrt (x^2+z^2)
 have hs:0<s:=sqrt_pos.mpr (by positivity)
 have Hs:s^2=x^2+z^2:=Real.sq_sqrt (by positivity)
 have Ht:s^2=b^2+t^2:=by linarith
 have Hx:s^2=z^2+x^2:=by linarith
 refine ⟨arctan (t/b),arctan_mem_Ioo _,arctan (x/z),arctan_mem_Ioo _,?_⟩
 unfold embed
 rw [sin_arctan_scaled hb hs Ht,cos_arctan_scaled hb hs Ht,
   sin_arctan_scaled hz hs Hx,cos_arctan_scaled hz hs Hx]
 congr 1 <;>field_simp [hb.ne',hz.ne',hs.ne'] <;>ring
theorem actual_right_boundary(b τ:ℝ):
 embed b τ (π/2)=![b*sin τ/cos τ,b/cos τ,0]:=by
 simp [embed]
theorem actual_left_boundary(b τ:ℝ):
 embed b τ (-(π/2))=![b*sin τ/cos τ,-b/cos τ,0]:=by
 simp [embed]
theorem actual_endpoint_hyperbola{b τ:ℝ}(hb:0<b)(hτ:τ∈patch):
 (embed b τ (π/2) 1)^2-(embed b τ (π/2) 0)^2=b^2 ∧
 (embed b τ (-(π/2)) 1)^2-(embed b τ (-(π/2)) 0)^2=b^2:=by
 have A:=actual_surface b τ (π/2) hτ
 have B:=actual_surface b τ (-(π/2)) hτ
 rw [actual_right_boundary] at A ⊢
 rw [actual_left_boundary] at B ⊢
 simp at A B ⊢
 exact ⟨A,B⟩
#print axioms actual_patch_covers
#print axioms actual_endpoint_hyperbola
end AdS5CFT4.Moduli.AcceleratedPair
