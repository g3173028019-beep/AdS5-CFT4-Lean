import AdS5CFT4.Protected.ExtremalContactAway

/-! # The extremal residual measure is an actual boundary atom
All bounded measurable test functions continuous at the long insertion
are tested against the original positive five-dimensional contact density.
The pole coefficient is a point mass, not a bulk contact interaction or an
arbitrary rearrangement of the symbolic Gamma factors. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Filter Set Witten Witten.Contact
open scoped Topology
lemma near_dist {e:ℝ} (he:0<e) {Z:Point 4} {w:E4} (h:Z∉away (e^2) w):
 dist Z (0,w)<e:=by
 change ¬e^2≤dist Z.2 w^2+Z.1^2 at h
 rw [Prod.dist_eq,max_lt_iff];simp only [Real.dist_eq,sub_zero]
 constructor
 · apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp;rw [sq_abs];linarith [sq_nonneg (dist Z.2 w)]
 · apply (sq_lt_sq₀ dist_nonneg he.le).mp;linarith [sq_nonneg Z.1]
private lemma integral_error {p q r:ℝ} (hp:0<p) (hq:2≤q) (hr:2≤r) {x y w:E4}
 (hxy:x≠y) (hyw:y≠w) (hxw:x≠w) (G:Point 4→ℝ) (hG:Measurable G)
 (B e c:ℝ) (hc:0≤c) (bound:∀Z,|G Z|≤B) (small:∀Z,Z∉away e w→|G Z|≤c):
 |∫Z,G Z*density p q r x y w Z ∂halfSpace 4|≤
 c*(∫Z,density p q r x y w Z ∂halfSpace 4)+B*(∫Z in away e w,density p q r x y w Z ∂halfSpace 4):=by
 let D:=density p q r x y w
 let L:=halfSpace 4
 let S:=away e w
 have hD:Integrable D L:=actual hp hq hr hxy hyw hxw
 have hAD:Integrable (S.indicator D) L:=hD.indicator (away_measurable e w)
 have hi:Integrable (fun Z=>G Z*D Z) L:=hD.bdd_mul hG.aestronglyMeasurable (ae_of_all _ bound)
 have hsum:Integrable (fun Z=>c*D Z+B*S.indicator D Z) L:=(hD.const_mul c).add (hAD.const_mul B)
 have cmp:∀ᵐ Z ∂L,|G Z*D Z|≤c*D Z+B*S.indicator D Z:=by
   filter_upwards [height_ae] with Z hz
   have h0:0≤D Z:=(density_pos hz ..).le
   rw [abs_mul,abs_of_nonneg h0]
   by_cases he:Z∈S
   · rw [Set.indicator_of_mem he];linarith only [mul_le_mul_of_nonneg_right (bound Z) h0,mul_nonneg hc h0]
   · rw [Set.indicator_of_notMem he,mul_zero,add_zero];exact mul_le_mul_of_nonneg_right (small _ he) h0
 calc
  _≤∫Z,|G Z*D Z| ∂L:=abs_integral_le_integral_abs
  _≤∫Z,c*D Z+B*S.indicator D Z ∂L:=integral_mono_ae hi.abs hsum cmp
  _=_:=by rw [integral_add (hD.const_mul c) (hAD.const_mul B),integral_const_mul,integral_const_mul,integral_indicator (away_measurable e w)]
theorem residual_atom {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w)
 (F:Point 4→ℝ) (hF:Measurable F) (atW:ContinuousAt F (0,w)) {B:ℝ} (bound:∀Z,|F Z|≤B):
 Tendsto (fun p=>p*(∫Z,F Z*density p q r x y w Z ∂halfSpace 4)) (𝓝[>] 0)
   (𝓝 (F (0,w)*residue q r x y w)):=by
 let G (Z:Point 4):=F Z-F (0,w)
 let M:=residue q r x y w
 let D:=fun p=>density p q r x y w
 have pos:0<M:=residue_pos hq hr hyw hxw
 have bg (Z:Point 4):|G Z|≤2*B:=by
   have e:=abs_sub (F Z) (F (0,w))
   exact le_trans e (by linarith [bound Z,bound (0,w)])
 have gm:Measurable G:=hF.sub measurable_const
 have base:Tendsto (fun p=>p*(∫Z,D p Z ∂halfSpace 4)) (𝓝[>] 0) (𝓝 M):=mass_residue hq hr hxy hyw hxw
 have err:Tendsto (fun p=>p*(∫Z,G Z*D p Z ∂halfSpace 4)) (𝓝[>] 0) (𝓝 0):=by
   apply Metric.tendsto_nhds.mpr;intro ε hε
   let c:=ε/(2*(M+1))
   have hc:0<c:=div_pos hε (by positivity)
   obtain ⟨e,he,small⟩:=Metric.continuousAt_iff.mp atW c hc
   have lim: Tendsto (fun p=>c*(p*(∫Z,D p Z ∂halfSpace 4))+2*B*(p*(∫Z in away (e^2) w,D p Z ∂halfSpace 4)))
     (𝓝[>] 0) (𝓝 (c*M+2*B*0)):= (base.const_mul c).add ((away_mass hq hr (sq_pos_of_pos he) hxy hyw hxw).const_mul (2*B))
   have cle:c*M+2*B*0<ε:=by
     dsimp [c];rw [mul_zero,add_zero,div_mul_eq_mul_div]
     apply (div_lt_iff₀ (by positivity)).mpr;nlinarith [mul_pos hε pos]
   filter_upwards [lim.eventually (Iio_mem_nhds cle),self_mem_nhdsWithin] with p hup hp
   have cb:=integral_error hp hq hr hxy hyw hxw G gm (2*B) (e^2) c hc.le bg
    (fun Z hz=>by simpa [G,Real.dist_eq] using (small (near_dist he hz)).le)
   rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hp.out]
   exact lt_of_le_of_lt (by nlinarith only [mul_le_mul_of_nonneg_left cb hp.out.le] :
     p*|∫Z,G Z*D p Z ∂halfSpace 4|≤c*(p*(∫Z,D p Z ∂halfSpace 4))+2*B*(p*(∫Z in away (e^2) w,D p Z ∂halfSpace 4))) hup
 have tgt:=err.add (base.const_mul (F (0,w)))
 rw [zero_add] at tgt
 apply tgt.congr';filter_upwards [self_mem_nhdsWithin] with p hp
 have gD:Integrable (D p) (halfSpace 4):=actual hp hq hr hxy hyw hxw
 have hi:Integrable (fun Z=>G Z*D p Z) (halfSpace 4):=gD.bdd_mul gm.aestronglyMeasurable (ae_of_all _ bg)
 have e (Z:Point 4):F Z*D p Z=G Z*D p Z+F (0,w)*D p Z:=by unfold G;ring
 change p*(∫Z,G Z*D p Z ∂halfSpace 4)+F (0,w)*(p*(∫Z,D p Z ∂halfSpace 4))=p*(∫Z,F Z*D p Z ∂halfSpace 4)
 simp_rw [e];rw [integral_add hi (gD.const_mul _),integral_const_mul];ring
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.residual_atom
