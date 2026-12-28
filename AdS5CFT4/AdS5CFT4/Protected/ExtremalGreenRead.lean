import AdS5CFT4.Protected.ExtremalGreenVertex
import AdS5CFT4.Protected.ExtremalGlobalFlux

/-! # Equality of independently integrated bulk and boundary extremal observables
The two singular KG terms must be combined *before* integration. The
shifted cubic diagram is absolutely integrable and is evaluated on the
entire half-space at the physical integer dimensions (in fact for real
q,r≥2). Its relative sign fixes the inward radial normal used here.
A specified finite boundary coefficient matches the chosen analytic
continuation iff it has the indicated value; integer KK data alone do
not fix that coefficient or the independent operator mixing convention. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Filter Set Witten Witten.Contact
open scoped Topology
theorem integrable_green {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 Integrable (greenVertex q r x y w) (halfSpace 4):=by
 have h:Integrable (fun Z=>(-4*q*r*dist x y^2)*density 1 q r x y w Z) (halfSpace 4):=
   (actual (by norm_num) hq hr hxy hyw hxw).const_mul _
 exact h.congr (height_ae.mono (fun Z hz=>(shifted_vertex x y w hz).symm))
theorem shifted_answer {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 -(∫Z,greenVertex q r x y w Z ∂halfSpace 4)=4*(q+r-2)*residue q r x y w:=by
 have ds:∀ᵐ Z ∂halfSpace 4,greenVertex q r x y w Z=(-4*q*r*dist x y^2)*density 1 q r x y w Z:=
   height_ae.mono (fun Z hz=>shifted_vertex x y w hz)
 rw [integral_congr_ae ds,integral_const_mul]
 have e:=mass_identity (p:=1) (by norm_num) hq hr hxy hyw hxw
 rw [one_mul] at e;rw [e];unfold extended residue
 have hgm:Gamma (1+q+r-2)=(q+r-2)*Gamma (q+r-2):=by
   rw [show 1+q+r-2=(q+r-2)+1 by ring,Gamma_add_one (by linarith)]
 rw [hgm,add_comm 1 r,add_comm 1 q,Gamma_add_one (s:=q) (by linarith),Gamma_add_one (s:=r) (by linarith)]
 norm_num [rpow_neg (dist_nonneg (x:=x) (y:=y)),rpow_two]
 have GQ:Gamma q≠0:=(Gamma_pos_of_pos (show 0<q by linarith)).ne'
 have GR:Gamma r≠0:=(Gamma_pos_of_pos (show 0<r by linarith)).ne'
 have GM:Gamma (q+r)≠0:=(Gamma_pos_of_pos (show 0<q+r by linarith)).ne'
 field_simp [GQ,GR,GM,(dist_pos.mpr hxy).ne',show q≠0 by linarith,show r≠0 by linarith]
theorem inward_equals_minus_volume {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 Tendsto (boundaryRead q r x y w (fun _=>1)) (𝓝[>] 0)
 (𝓝 (-(∫Z,greenVertex q r x y w Z ∂halfSpace 4))):=by
 rw [shifted_answer hq hr hxy hyw hxw]
 simpa using full_boundary hq hr hxy hyw hxw (fun _=>1) measurable_const continuousAt_const
   (B:=1) (fun _=>by norm_num)
theorem scheme_weight_iff {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w)
 (C b:ℝ):
 Tendsto (fun z=>C*boundaryRead q r x y w (fun _=>1) z) (𝓝[>] 0) (𝓝 ((slope 0 q r+b)*residue q r x y w)) ↔
 C=(slope 0 q r+b)/(4*(q+r-2)):=by
 have h:=(inward_equals_minus_volume hq hr hxy hyw hxw).const_mul C
 rw [shifted_answer hq hr hxy hyw hxw,←mul_assoc] at h
 have R:=residue_pos hq hr hyw hxw
 have m:4*(q+r-2)≠0:=by linarith
 constructor
 · intro v;exact (eq_div_iff m).mpr (mul_right_cancel₀ R.ne' (tendsto_nhds_unique h v))
 · intro c;rw [(eq_div_iff m).mp c] at h;exact h
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.inward_equals_minus_volume
#print axioms AdS5CFT4.Protected.Extreme.scheme_weight_iff
