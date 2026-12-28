import AdS5CFT4.Protected.ExtremalContactResidue

/-! # No extremal mass can escape away from the long insertion
Away from (0,w), lower its dimension by one. The resulting contact integral
is genuinely non-extremal; the missing kernel factor is uniformly bounded.
This gives a positive integrable majorant for the entire regulator interval
0 ≤ p ≤ 1. Unlike a global pole calculation, this locates the divergent mass. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Filter Set Witten Witten.Contact
open scoped Topology
def factor (Z:Point 4) (x:E4):ℝ:=Z.1/(dist Z.2 x^2+Z.1^2)
def radiusSq (w:E4) (Z:Point 4):ℝ:=dist Z.2 w^2+Z.1^2
def away (e:ℝ) (w:E4):Set (Point 4):={Z|e≤radiusSq w Z}
lemma away_measurable (e:ℝ) (w:E4):MeasurableSet (away e w):=by
 unfold away;exact measurableSet_le measurable_const (by unfold radiusSq;fun_prop)
lemma height_ae:∀ᵐ Z:Point 4 ∂halfSpace 4,0<Z.1:=
 Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
lemma factor_pos {Z:Point 4} (h:0<Z.1) (x:E4):0<factor Z x:=by unfold factor;positivity
lemma density_pos {Z:Point 4} (h:0<Z.1) (p q r:ℝ) (x y w:E4):0<density p q r x y w Z:=by
 unfold density Kraw;positivity
lemma leg_tilt {Z:Point 4} (h:0<Z.1) (p q r:ℝ) (x y w:E4):
 density p q r x y w Z=density 0 q r x y w Z*(factor Z x*factor Z y)^p:=by
 change Z.1^(-(5:ℝ))*(factor Z x)^(p+r)*(factor Z y)^(p+q)*(factor Z w)^(q+r)=
    (Z.1^(-(5:ℝ))*(factor Z x)^(0+r)*(factor Z y)^(0+q)*(factor Z w)^(q+r))*(factor Z x*factor Z y)^p
 rw [rpow_add (factor_pos h x),rpow_add (factor_pos h y),mul_rpow (factor_pos h x).le (factor_pos h y).le]
 simp;ring
lemma whole_envelope {Z:Point 4} (hz:0<Z.1) {p:ℝ} (hp:0≤p) (hp':p≤1)
 (q r:ℝ) (x y w:E4):
 density p q r x y w Z≤density 0 q r x y w Z+density 1 q r x y w Z:=by
 let a:=factor Z x*factor Z y
 have ha:0<a:=mul_pos (factor_pos hz x) (factor_pos hz y)
 have e:a^p≤1+a:=by
   rcases le_total a 1 with h|h
   · linarith [rpow_le_one ha.le h hp]
   · have H:a^p≤a^(1:ℝ):=rpow_le_rpow_of_exponent_le h hp'
     rw [rpow_one] at H;linarith
 rw [leg_tilt hz p,leg_tilt hz 1,rpow_one]
 calc _≤density 0 q r x y w Z*(1+a):=mul_le_mul_of_nonneg_left e (density_pos hz ..).le
      _=_:=by unfold a;ring
def nearData {q r:ℝ} (hq:2≤q) (hr:2≤r):Data 4:=
 ⟨1/2,q-1/2,r-1/2,by norm_num,by linarith,by linarith,by norm_num;linarith⟩
lemma missing_leg {Z:Point 4} (hz:0<Z.1) {q r:ℝ} (hq:2≤q) (hr:2≤r) (x y w:E4):
 density 0 q r x y w Z=fullDensity (nearData hq hr) x y w Z*factor Z w:=by
 change Z.1^(-(5:ℝ))*(factor Z x)^(0+r)*(factor Z y)^(0+q)*(factor Z w)^(q+r)=
 (Z.1^(-((4:ℝ)+1))*(factor Z x)^(1/2+(r-1/2))*(factor Z y)^(1/2+(q-1/2))*(factor Z w)^(q-1/2+(r-1/2)))*factor Z w
 rw [show 1/2+(r-1/2)=r by ring,show 1/2+(q-1/2)=q by ring,
   show q+r=q-1/2+(r-1/2)+1 by ring,rpow_add (factor_pos hz w),rpow_one];norm_num;ring
lemma missing_bound {Z:Point 4} (hz:0<Z.1) {e:ℝ} (he:0<e) {w:E4} (ha:Z∈away e w):
 factor Z w≤1+e⁻¹:=by
 change e≤dist Z.2 w^2+Z.1^2 at ha
 have hd:0<dist Z.2 w^2+Z.1^2:=by positivity
 unfold factor
 apply (div_le_iff₀ hd).mpr
 rcases le_total Z.1 1 with h|h
 · have hi:1≤e⁻¹*(dist Z.2 w^2+Z.1^2):=by
     calc 1=e⁻¹*e:=(inv_mul_cancel₀ he.ne').symm
          _≤_:=mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr he.le)
   nlinarith
 · have hh:Z.1≤dist Z.2 w^2+Z.1^2:=by nlinarith [sq_nonneg (dist Z.2 w),mul_nonneg hz.le (sub_nonneg.mpr h)]
   nlinarith [mul_nonneg (inv_nonneg.mpr he.le) hd.le]
def majorant {q r:ℝ} (hq:2≤q) (hr:2≤r) (e:ℝ) (x y w:E4) (Z:Point 4):ℝ:=
 (1+e⁻¹)*fullDensity (nearData hq hr) x y w Z+density 1 q r x y w Z
lemma majorant_integrable {q r:ℝ} (hq:2≤q) (hr:2≤r) (e:ℝ) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 Integrable (majorant hq hr e x y w) (halfSpace 4):=
 ((full_integrable (nearData hq hr) hxy hyw hxw).const_mul _).add (actual (by norm_num) hq hr hxy hyw hxw)
lemma ref_pos {q r:ℝ} (hq:2≤q) (hr:2≤r) {Z:Point 4} (hz:0<Z.1) (x y w:E4):
 0<fullDensity (nearData hq hr) x y w Z:=by
 unfold fullDensity Kraw;positivity
lemma bound_away {q r p e:ℝ} (hq:2≤q) (hr:2≤r) (he:0<e) (hp:0≤p) (hp':p≤1)
 {Z:Point 4} (hz:0<Z.1) (x y w:E4) (ha:Z∈away e w):
 density p q r x y w Z≤majorant hq hr e x y w Z:=by
 apply (whole_envelope hz hp hp' q r x y w).trans
 unfold majorant;rw [missing_leg hz hq hr]
 nlinarith only [mul_le_mul_of_nonneg_right (missing_bound hz he ha) (ref_pos hq hr hz x y w).le]
theorem away_mass {q r e:ℝ} (hq:2≤q) (hr:2≤r) (he:0<e)
 {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 Tendsto (fun p=>p*(∫Z in away e w,density p q r x y w Z ∂halfSpace 4)) (𝓝[>] 0) (𝓝 0):=by
 let M:=∫Z,majorant hq hr e x y w Z ∂halfSpace 4
 have hi:=majorant_integrable hq hr e hxy hyw hxw
 have pos:0≤ᵐ[halfSpace 4] majorant hq hr e x y w:=by
   filter_upwards [height_ae] with Z hz
   exact add_nonneg (mul_nonneg (by positivity) (ref_pos hq hr hz ..).le) (density_pos hz ..).le
 have ub {p:ℝ} (hp:0<p) (hp':p≤1):
   (∫Z in away e w,density p q r x y w Z ∂halfSpace 4)≤M:=by
   apply le_trans (setIntegral_mono_on_ae (actual hp hq hr hxy hyw hxw).integrableOn hi.integrableOn
     (away_measurable e w) ?_) (setIntegral_le_integral hi pos)
   filter_upwards [height_ae] with Z hz using bound_away hq hr he hp.le hp' hz x y w
 have lower:∀ᶠ p in 𝓝[>] (0:ℝ),0≤p*(∫Z in away e w,density p q r x y w Z ∂halfSpace 4):=by
   filter_upwards [self_mem_nhdsWithin] with p hp
   exact mul_nonneg hp.out.le (integral_nonneg_of_ae (ae_restrict_of_ae (height_ae.mono (fun Z hz=>(density_pos hz ..).le))))
 have upper:∀ᶠ p in 𝓝[>] (0:ℝ),p*(∫Z in away e w,density p q r x y w Z ∂halfSpace 4)≤p*M:=by
   filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with p hp hq'
   exact mul_le_mul_of_nonneg_left (ub hp hq'.le) hp.out.le
 exact squeeze_zero' lower upper (by simpa using (((tendsto_id : Tendsto (fun t:ℝ=>t) (𝓝 0) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).mul_const M))
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.away_mass
