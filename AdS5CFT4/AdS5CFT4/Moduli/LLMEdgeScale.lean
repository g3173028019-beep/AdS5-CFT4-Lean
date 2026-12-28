import AdS5CFT4.Moduli.LLMEdgeZoom
/-! Exact scaling identity in the original physical displacement
integrals. The dilated droplet field is not just an auxiliary
rescaled model: it equals the genuine old field at a w,a y with
the correct dimensional connection prefactor. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real Set MeasureTheory
open scoped Topology

theorem kernel_scale {a y:ℝ}(ap:0<a)(yp:0<y)(p:ℂ):
    K (a*y) ((a:ℂ)*p)=K y p/a^2 ∧
      VX (((a:ℂ)*p).re) (((a:ℂ)*p).im) (a*y)=VX p.re p.im y/a^3 ∧
      VY (((a:ℂ)*p).re) (((a:ℂ)*p).im) (a*y)=VY p.re p.im y/a^3:=by
  rw [K_components,K_components]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero]
  have D:den (a*p.re) (a*p.im) (a*y)=a^2*den p.re p.im y:=by unfold den;ring
  have N:=den_pos p.re p.im yp
  unfold green VX VY
  rw [D]
  constructor
  · field_simp [ap.ne',N.ne',pi_ne_zero] <;>ring
  · constructor <;>field_simp [ap.ne',N.ne',pi_ne_zero] <;>ring

theorem seen_scale(E:Edge)(w p:ℂ)(a:ℝ):
    ((a:ℂ)*p)∈seen E.region ((a:ℂ)*w)↔p∈seen (zoom E a) w:=by
  change ((a:ℂ)*w-(a:ℂ)*p)∈E.region↔((a:ℂ)*(w-p))∈E.region
  rw [mul_sub]

theorem scaled_integral(E:Edge)(w:ℂ){a:ℝ}(ap:0<a)(f g:ℂ→ℝ)(c:ℝ)
    (H:∀p:ℂ,f ((a:ℂ)*p)=c*g p):
    (∫p in seen E.region ((a:ℂ)*w),f p)=a^2*c*(∫p in seen (zoom E a) w,g p):=by
  let h:ℂ→ℝ:=(seen E.region ((a:ℂ)*w)).indicator f
  have S:=Measure.integral_comp_smul_of_nonneg (volume:Measure ℂ) h a (hR:=ap.le)
  simp only [Complex.finrank_real_complex,smul_eq_mul] at S
  have E0(p:ℂ):h (a•p)=c*((seen (zoom E a) w).indicator g p):=by
    unfold h
    rw [Complex.real_smul]
    by_cases P:p∈seen (zoom E a) w
    · simp [P,(seen_scale E w p a).mpr P,H p]
    · have Q:((a:ℂ)*p)∉seen E.region ((a:ℂ)*w):=fun R=>P ((seen_scale E w p a).mp R)
      simp [P,Q]
  simp_rw [E0,integral_const_mul,
    integral_indicator (seen_meas (zoom_meas E _) w)] at S
  unfold h at S
  rw [integral_indicator (seen_meas E.meas _)] at S
  field_simp [ap.ne'] at S
  linear_combination -S

theorem actual_zoom_z(E:Edge)(w:ℂ){a y:ℝ}(ap:0<a)(yp:0<y):
    zfield E.region ((a:ℂ)*w) (a*y)=zfield (zoom E a) w y:=by
  unfold zfield filling
  have S:=scaled_integral E w ap (K (a*y)) (K y) (1/a^2)
    (by intro p;rw [(kernel_scale ap yp p).1];ring)
  rw [S]
  field_simp [ap.ne']

theorem actual_zoom_X(E:Edge)(w:ℂ){a y:ℝ}(ap:0<a)(yp:0<y):
    a*fieldX E.region ((a:ℂ)*w) (a*y)=fieldX (zoom E a) w y:=by
  unfold fieldX
  have S:=scaled_integral E w ap (fun p=>VX p.re p.im (a*y)) (fun p=>VX p.re p.im y) (1/a^3)
    (by intro p;rw [(kernel_scale ap yp p).2.1];ring)
  rw [S];field_simp [ap.ne']

theorem actual_zoom_Y(E:Edge)(w:ℂ){a y:ℝ}(ap:0<a)(yp:0<y):
    a*fieldY E.region ((a:ℂ)*w) (a*y)=fieldY (zoom E a) w y:=by
  unfold fieldY
  have S:=scaled_integral E w ap (fun p=>VY p.re p.im (a*y)) (fun p=>VY p.re p.im y) (1/a^3)
    (by intro p;rw [(kernel_scale ap yp p).2.2];ring)
  rw [S];field_simp [ap.ne']

#print axioms kernel_scale
#print axioms scaled_integral
#print axioms actual_zoom_z
#print axioms actual_zoom_X
#print axioms actual_zoom_Y
end AdS5CFT4.Moduli.LLM.HalfPlane
