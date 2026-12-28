import AdS5CFT4.Protected.ExtremalSurfaceCurrent

/-! # Strict extremality: independent surface computation of the boundary term
The increasingly thin source kernel with dimension m+1 survives the actual
normal derivatives. Both short-leg derivative terms tend to zero. This is
a direct cutoff computation at m=q+r, not p→0 in the cubic integral.
The coupling multiplying this surface term in a complete IIB boundary
variational principle is left separate. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real Filter MeasureTheory Set Witten Witten.Contact
open scoped Topology
def boundaryRead (q r:ℝ) (x y w:E4) (χ:E4→ℝ) (z:ℝ):ℝ:=∫X,χ X*current q r z x y w X
theorem limit_local {q r e B:ℝ} (hq:2≤q) (hr:2≤r) (he:0<e) (x y w:E4) (hx:w≠x) (hy:w≠y)
 (χ:E4→ℝ) (mχ:Measurable χ) (cχ:ContinuousAt χ w) (bd:∀X,|χ X|≤B)
 (supp:∀X,χ X≠0→e≤dist X x^2 ∧ e≤dist X y^2):
 Tendsto (boundaryRead q r x y w χ) (𝓝[>] 0) (𝓝 (2*(q+r)*kernelMass 4 (q+r+1)*value q r x y w χ)):=by
 let m:=q+r
 let f:=test q r x y χ
 let M:=B*e^(-r)*e^(-q)
 let D:=value q r x y w χ
 have hm:2<m:=by dsimp [m];linarith
 have fmeas (z:ℝ):Measurable (f z):=by unfold f test short;fun_prop
 have b0 (z:ℝ) (hz:0<z) (X:E4):|f z X|≤M:=test_bound (by linarith) (by linarith) he x y χ bd supp z hz X
 have f' (s:E4) (z:ℝ):Measurable (fun X=>f z X*frac z X s):=by apply (fmeas z).mul;unfold frac;fun_prop
 have b' (s:E4) (z:ℝ) (hz:0<z) (X:E4):|f z X*frac z X s|≤M:=by
   rw [abs_mul,abs_of_nonneg (frac_range hz ..).1]
   exact (mul_le_of_le_one_right (abs_nonneg _) (frac_range hz ..).2).trans (b0 z hz X)
 have h0:=moving_source (d:=m+1) (by linarith) w f (fun z _=>fmeas z) b0 (fun u=>moved_test q r x y w u χ cχ hx hy)
 have h' (s:E4) (h:w≠s):Tendsto (fun z=>∫X,boundaryPeak m z w X*(f z X*frac z X s)) (𝓝[>] 0) (𝓝 0):=by
   apply moving_source hm w _ (fun z _=>f' s z) (b' s)
   exact fun u=>by simpa [f] using (moved_test q r x y w u χ cχ hx hy).mul (moved_frac w u s h)
 have lim:=(h0.const_mul (2*m*kernelMass 4 (m+1))).sub ((h' x hx).const_mul (2*r*kernelMass 4 m))
 have H:=lim.sub ((h' y hy).const_mul (2*q*kernelMass 4 m))
 simp only [mul_zero,sub_zero] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 have hi:= (peak_test_integrable (d:=m+1) (by linarith) hz w _ (fmeas _) (b0 z hz)).const_mul (2*m*kernelMass 4 (m+1))
 have hx':=(peak_test_integrable hm hz w _ (f' x z) (b' x z hz)).const_mul (2*r*kernelMass 4 m)
 have hy':=(peak_test_integrable hm hz w _ (f' y z) (b' y z hz)).const_mul (2*q*kernelMass 4 m)
 unfold boundaryRead
 simp_rw [physical_split hm hz x y w χ]
 have triple {a b c:E4→ℝ} (ha:Integrable a) (hb:Integrable b) (hc:Integrable c):
   (∫X,a X-b X-c X)=(∫X,a X)-(∫X,b X)-(∫X,c X):=by
   have hab:Integrable (fun X=>a X-b X):=ha.sub hb
   rw [integral_sub hab hc,integral_sub ha hb]
 rw [triple hi hx' hy',integral_const_mul,integral_const_mul,integral_const_mul]
lemma value_shape (q r:ℝ) (x y w:E4) (χ:E4→ℝ):value q r x y w χ=χ w*shape0 q r x y w:=by
 have e (k d:ℝ) (hd:0≤d):(d^2)^(-k)=d^(-2*k):=by
   rw [←rpow_two d,←rpow_mul hd];ring_nf
 unfold value short shape0;rw [zero_pow (by norm_num:2≠0),add_zero,add_zero,
   e _ _ dist_nonneg,e _ _ dist_nonneg,dist_comm w x,dist_comm w y];ring
lemma flux_residue_factor {m:ℝ} (hm:2<m):2*m*kernelMass 4 (m+1)=4*(m-2)*resC m:=by
 rw [mass_four (by linarith),resC_read hm]
 have a:m≠0:=by linarith
 have b:m-1≠0:=by linarith
 have c:m-2≠0:=by linarith
 rw [show m+1-1=m by ring,show m+1-2=m-1 by ring]
 field_simp [a,b,c];ring
theorem current_matches_atom {q r e B:ℝ} (hq:2≤q) (hr:2≤r) (he:0<e) (x y w:E4) (hx:w≠x) (hy:w≠y)
 (χ:E4→ℝ) (mχ:Measurable χ) (cχ:ContinuousAt χ w) (bd:∀X,|χ X|≤B)
 (supp:∀X,χ X≠0→e≤dist X x^2 ∧ e≤dist X y^2):
 Tendsto (boundaryRead q r x y w χ) (𝓝[>] 0) (𝓝 (4*(q+r-2)*χ w*residue q r x y w)):=by
 have h:=limit_local hq hr he x y w hx hy χ mχ cχ bd supp
 rw [flux_residue_factor (by linarith),value_shape] at h
 convert h using 2 <;> first | rfl | unfold residue;unfold resC shape0;ring
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.current_matches_atom
