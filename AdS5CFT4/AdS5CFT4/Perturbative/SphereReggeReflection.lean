import AdS5CFT4.Perturbative.SphereReggeBeta

/-! Exact physical Regge-sheet reflection for fixed nonintegral
negative transfer t=-b. The fixed-angle reflection identity is used
pointwise with α=b/s,β=(s−b)/s, but NOT its fixed-angle asymptotic.
The Regge Beta limit was derived separately. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter Set
open scoped Topology
open AdS5CFT4.Perturbative.FixedAngle (reflected_amplitude physicalAmplitude betaMass betaD oscillation periodic_abs_sin)

def amplitude (b s:ℝ):ℝ:=
  AdS5CFT4.Localization.VirasoroEuler.amplitude s (-b) (-(s-b))/(s*b*(s-b))

set_option maxHeartbeats 500000 in
theorem reflection {b s:ℝ}(hb:0<b)(hs:b<s)(A:sin (π*s)≠0)(B:sin (π*b)≠0)(C:sin (π*(s-b))≠0):
    amplitude b s=(reggeBeta b s)^2*
      (sin (π*b)*sin (π*(s-b))/(π*s^2*sin (π*s))):=by
  have sp:0<s:=hb.trans hs
  have hα:0<b/s:=div_pos hb sp
  have hβ:0<(s-b)/s:=div_pos (sub_pos.mpr hs) sp
  have hsum:b/s+(s-b)/s=1:=by rw [←add_div];field_simp [sp.ne'] <;>ring
  have P:b/s*s=b:=div_mul_cancel₀ b sp.ne'
  have Q:(s-b)/s*s=s-b:=div_mul_cancel₀ (s-b) sp.ne'
  have hB:sin (π*((b/s)*s))≠0:=by simpa only [P] using B
  have hC:sin (π*(((s-b)/s)*s))≠0:=by simpa only [Q] using C
  have H:=reflected_amplitude hα hβ hsum sp A hB hC
  have E:physicalAmplitude (b/s) ((s-b)/s) s=amplitude b s:=by
    unfold physicalAmplitude amplitude
    rw [P,Q]
  have M:betaMass (b/s) ((s-b)/s) s=reggeBeta b s:=by
    unfold betaMass betaD reggeBeta
    simp only [P,Q]
  have N:FixedAngle.oscillation (b/s) ((s-b)/s) s=sin (π*b)*sin (π*(s-b))/(π*s^2*sin (π*s)):=by
    unfold FixedAngle.oscillation
    rw [P,Q]
  rw [E,M,N] at H
  exact H

/-- The harmless oscillations remain explicit. Every fixed noninteger
transfer with sin(πb)≠0 has a positive sequence with both moving sine
factors bounded away from zero. Choose r=1/2 unless it coincides with a
zero of sin(π(r−b)); then r=1/4 works. -/
theorem phase_exists (b:ℝ):
    ∃ r:ℝ,0<r ∧ r<1 ∧ sin (π*r)≠0 ∧ sin (π*(r-b))≠0:=by
  by_cases h:sin (π*(1/2-b))=0
  · refine ⟨1/4,by norm_num,by norm_num,(sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])).ne',?_⟩
    intro H
    have J:sin (π*(1/2-b)-π*(1/4-b))=0:=by rw [sin_sub,h,H];ring
    rw [show π*(1/2-b)-π*(1/4-b)=π/4 by ring] at J
    have p:=sin_pos_of_pos_of_lt_pi (show 0<π/4 by positivity) (show π/4<π by linarith [pi_pos])
    exact p.ne' J
  · refine ⟨1/2,by norm_num,by norm_num,?_ ,h⟩
    rw [show π*(1/2)=π/2 by ring,sin_pi_div_two];norm_num

def ray (r:ℝ)(n:ℕ):ℝ:=n+r
theorem ray_tendsto(r:ℝ):Tendsto (ray r) atTop atTop:=
  tendsto_atTop_add_const_right atTop r (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem ray_sines (b r:ℝ)(n:ℕ):
    |sin (π*ray r n)|=|sin (π*r)| ∧
      |sin (π*(ray r n-b))|=|sin (π*(r-b))|:=by
  unfold ray
  rw [show (n:ℝ)+r-b=n+(r-b) by ring]
  exact ⟨periodic_abs_sin n r,periodic_abs_sin n (r-b)⟩

def rayConstant (b r:ℝ):ℝ:=|sin (π*b)| * |sin (π*(r-b))|/(π*|sin (π*r)|)

theorem rayConstant_pos {b r:ℝ}(A:sin (π*r)≠0)(B:sin (π*b)≠0)(C:sin (π*(r-b))≠0):
    0<rayConstant b r:=by unfold rayConstant;exact div_pos (mul_pos (abs_pos.mpr B) (abs_pos.mpr C)) (mul_pos pi_pos (abs_pos.mpr A))

theorem scaled_amplitude {b r:ℝ}(hb:0<b)(A:sin (π*r)≠0)(B:sin (π*b)≠0)(C:sin (π*(r-b))≠0)
    (n:ℕ)(hs:b<ray r n):
    (ray r n)^(2+2*b)*|amplitude b (ray r n)|=
      (ray r n^b*reggeBeta b (ray r n))^2*rayConstant b r:=by
  have sp:0<ray r n:=hb.trans hs
  have ⟨F,G⟩:=ray_sines b r n
  have hA:sin (π*ray r n)≠0:=abs_pos.mp (F.symm ▸ abs_pos.mpr A)
  have hC:sin (π*(ray r n-b))≠0:=abs_pos.mp (G.symm ▸ abs_pos.mpr C)
  rw [reflection hb hs hA B hC,abs_mul,abs_div,abs_mul,abs_mul,abs_mul,
    abs_of_pos (sq_pos_of_pos (reggeBeta_pos hb hs)),abs_of_pos pi_pos,abs_of_pos (sq_pos_of_pos sp),F,G,
    rpow_add sp,Real.rpow_two,mul_comm 2 b,Real.rpow_mul sp.le,Real.rpow_two]
  unfold rayConstant
  have H:|sin (π*r)|≠0:=(abs_pos.mpr A).ne'
  field_simp [sp.ne',pi_ne_zero,H]
  <;>ring

theorem true_Regge_limit {b r:ℝ}(hb:0<b)(A:sin (π*r)≠0)(B:sin (π*b)≠0)(C:sin (π*(r-b))≠0):
    Tendsto (fun n:ℕ=>(ray r n)^(2+2*b)*|amplitude b (ray r n)|) atTop
      (𝓝 ((Gamma b)^2*rayConstant b r)):=by
  have L:=((regge_scaled_limit hb).comp (ray_tendsto r)).pow 2 |>.mul_const (rayConstant b r)
  apply L.congr'
  filter_upwards [(ray_tendsto r).eventually_gt_atTop b] with n hn
  exact (scaled_amplitude hb A B C n hn).symm

theorem true_Regge_constant_pos {b r:ℝ}(hb:0<b)(A:sin (π*r)≠0)(B:sin (π*b)≠0)(C:sin (π*(r-b))≠0):
    0<(Gamma b)^2*rayConstant b r:=
  mul_pos (sq_pos_of_pos (Gamma_pos_of_pos hb)) (rayConstant_pos A B C)

#print axioms reflection
#print axioms phase_exists
#print axioms scaled_amplitude
#print axioms true_Regge_limit
end AdS5CFT4.Perturbative.Regge
