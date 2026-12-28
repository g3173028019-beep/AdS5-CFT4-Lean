import AdS5CFT4.SUSY.ADHMOneMoment
/-! Explicit finite-dimensional Kempf–Ness calculation at
k=1, without a postulated stability/real quotient theorem.
A=||I||²>0 on the stable locus, B=||J||²≥0, and the positive
complex-gauge radial parameter is t=|g|². FI ζ>0 selects
exactly one positive t; residual gauge freedom has |g|=1.
At undeformed ζ=0, the J=0 stable complex stratum cannot
meet the zero real level with a nonzero scaling.
-/
noncomputable section
namespace AdS5CFT4.SUSY.ADHMOne
open Real
def radiusScale(A B ζ:ℝ):ℝ:=(ζ+sqrt (ζ^2+4*A*B))/(2*A)
lemma radius_pos{A B ζ:ℝ}(hA:0<A)(hB:0≤B)(hζ:0<ζ):0<radiusScale A B ζ:=by
 unfold radiusScale
 have H:=sqrt_nonneg (ζ^2+4*A*B)
 positivity
lemma level_unique{A B ζ x y:ℝ}(hA:0<A)(hB:0≤B)(hx:0<x)(hy:0<y)
 (eqx:A*x-B/x=ζ)(eqy:A*y-B/y=ζ):x=y:=by
 rcases lt_trichotomy x y with h|h|h
 · have D:B/y≤B/x:=div_le_div_of_nonneg_left hB hx h.le
   linarith [mul_lt_mul_of_pos_left h hA]
 · exact h
 · have D:B/x≤B/y:=div_le_div_of_nonneg_left hB hy h.le
   linarith [mul_lt_mul_of_pos_left h hA]
lemma quadratic_root{A B ζ:ℝ}(hA:0<A)(hB:0≤B):
 A*(radiusScale A B ζ)^2-ζ*radiusScale A B ζ-B=0:=by
 have H:0≤ζ^2+4*A*B:=by positivity
 have D:=Real.sq_sqrt H
 unfold radiusScale
 generalize E:sqrt (ζ^2+4*A*B)=s at *
 field_simp [hA.ne'] <;> nlinarith [D]
lemma radius_level{A B ζ:ℝ}(hA:0<A)(hB:0≤B)(hζ:0<ζ):
 A*radiusScale A B ζ-B/radiusScale A B ζ=ζ:=by
 have p:=radius_pos hA hB hζ
 have Q:=quadratic_root (ζ:=ζ) hA hB
 field_simp [p.ne']
 nlinarith
theorem unique_radius{A B ζ:ℝ}(hA:0<A)(hB:0≤B)(hζ:0<ζ):
 ∃!t:ℝ,0<t∧A*t-B/t=ζ:=by
 refine ⟨radiusScale A B ζ,⟨radius_pos hA hB hζ,radius_level hA hB hζ⟩,?_⟩
 intro t h
 exact level_unique hA hB h.1 (radius_pos hA hB hζ) h.2 (radius_level hA hB hζ)
variable {N:ℕ}
def sizeParam(ζ:ℝ)(d:Data N):ℝ:=radiusScale (length2 d.I) (length2 d.J) ζ
def positiveGauge(ζ:ℝ)(d:Data N):ℂ:=(sqrt (sizeParam ζ d):ℂ)
theorem actual_positive_gauge_sq{ζ:ℝ}(hζ:0<ζ)(d:Data N)(h:stable d):
 Complex.normSq (positiveGauge ζ d)=sizeParam ζ d:=by
 have hp:0<sizeParam ζ d:=radius_pos (stable_pos d h) (length2_nonneg _) hζ
 unfold positiveGauge
 rw [Complex.normSq_ofReal,←pow_two,Real.sq_sqrt hp.le]
theorem actual_stable_to_real{ζ:ℝ}(hζ:0<ζ)(d:Data N)(h:stable d)(c:cLevel d):
 positiveGauge ζ d≠0∧cLevel (scale (positiveGauge ζ d) d)∧rLevel ζ (scale (positiveGauge ζ d) d):=by
 have p:0<sizeParam ζ d:=radius_pos (stable_pos d h) (length2_nonneg _) hζ
 have P:positiveGauge ζ d≠0:=by unfold positiveGauge;exact_mod_cast (Real.sqrt_pos.mpr p).ne'
 refine ⟨P,?_,?_⟩
 · unfold cLevel
   rw [pairing_scale _ P]
   exact c
 · unfold rLevel
   rw [actual_scale_real,actual_positive_gauge_sq hζ d h]
   have E:=radius_level (A:=length2 d.I) (B:=length2 d.J) (ζ:=ζ) (stable_pos d h) (length2_nonneg _) hζ
   unfold sizeParam
   simpa only [mul_comm (radiusScale (length2 d.I) (length2 d.J) ζ) (length2 d.I),div_eq_mul_inv,mul_comm] using E
theorem same_real_radius(d:Data N)(h:stable d)(g h':ℂ)(hg:g≠0)(hh:h'≠0)(ζ:ℝ)
 (E:rLevel ζ (scale g d))(F:rLevel ζ (scale h' d)):Complex.normSq g=Complex.normSq h':=by
 unfold rLevel at E F
 rw [actual_scale_real] at E F
 apply level_unique (A:=length2 d.I) (B:=length2 d.J) (ζ:=ζ)
  (stable_pos d h) (length2_nonneg _)
 · exact Complex.normSq_pos.mpr hg
 · exact Complex.normSq_pos.mpr hh
 · simpa only [div_eq_mul_inv,mul_comm] using E
 · simpa only [div_eq_mul_inv,mul_comm] using F
theorem actual_residual_unitary(d:Data N)(h:stable d)(g h':ℂ)(hg:g≠0)(hh:h'≠0)(ζ:ℝ)
 (E:rLevel ζ (scale g d))(F:rLevel ζ (scale h' d)):
 ∃u:ℂ,Complex.normSq u=1∧scale u (scale g d)=scale h' d:=by
 have P:=same_real_radius d h g h' hg hh ζ E F
 have pg:Complex.normSq g≠0:=(Complex.normSq_pos.mpr hg).ne'
 refine ⟨h'/g,?_,?_⟩
 · rw [Complex.normSq_div,←P,div_self pg]
 · rw [actual_scale_comp,div_mul_cancel₀ _ hg]
theorem zeroFI_no_zeroSection(d:Data N)(h:stable d)(j:d.J=0)(g:ℂ)(hg:g≠0):
 ¬rLevel 0 (scale g d):=by
 intro H
 unfold rLevel at H
 rw [actual_scale_real,j,(length2_faithful _).mpr rfl,mul_zero,sub_zero] at H
 have P:=mul_pos (Complex.normSq_pos.mpr hg) (stable_pos d h)
 exact P.ne' H
theorem zeroFI_includes_origin(b1 b2:ℂ):
 let d:Data N:=⟨b1,b2,0,0⟩
 cLevel d∧rLevel 0 d∧∀g:ℂ,scale g d=d:=by
 dsimp
 simp [cLevel,rLevel,pairing,muR,length2,scale]
 rfl
#print axioms unique_radius
#print axioms actual_stable_to_real
#print axioms actual_residual_unitary
#print axioms zeroFI_no_zeroSection
#print axioms zeroFI_includes_origin
end AdS5CFT4.SUSY.ADHMOne
