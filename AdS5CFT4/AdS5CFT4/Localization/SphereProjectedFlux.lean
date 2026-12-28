import AdS5CFT4.Localization.SphereCapGeometry
import AdS5CFT4.Localization.SphereWilsonPeriod
/-! # Actual mean-zero two-dimensional Gaussian flux covariance on S²
The free 2d curvature Gaussian's removed constant mode is represented
by the genuine L² area inner product of projected cap indicator
functions. This is the leading zero-instanton flux covariance; not
an assertion about the interacting 2d YM functional measure. The
independent analytic continuation of the physical coupling
paper normalization g²_2d=−g²_4d/(4π) with curvature-coordinate covariance coefficient 2g²_2d, and Wilson's i² sign are stated when making the
comparison. Cf. arXiv:0707.2699, arXiv:0906.0638.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.SphereProjectedFlux
open SphereWilsonPeriod SphereCapGeometry
abbrev Coord:=ℝ×ℝ
abbrev latMeasure:Measure ℝ:=volume.restrict (Ioo (-1:ℝ) 1)
abbrev φMeasure:Measure ℝ:=volume.restrict (Ioo (0:ℝ) (2*π))
abbrev sphereMeasure:Measure Coord:=latMeasure.prod φMeasure
theorem lat_mass:latMeasure.real univ=2:=by
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,←Measure.real,
    Real.volume_real_Ioo_of_le (by norm_num : (-1:ℝ)≤1)]
  norm_num
theorem φ_mass:φMeasure.real univ=2*π:=DiskPairFarLimit.line_mass (by positivity)
theorem sphere_mass:sphereMeasure.real univ=4*π:=by
  rw [←Set.univ_prod_univ,measureReal_prod_prod,lat_mass,φ_mass]
  ring
def cap(c:ℝ)(p:Coord):ℝ:=(Ioi c).indicator (fun _:ℝ ↦1) p.1
theorem cap_mem(c:ℝ):Measurable (cap c):=(measurable_const.indicator measurableSet_Ioi).comp measurable_fst
theorem cap_nonneg(c:ℝ)(p:Coord):0≤cap c p:=by
  by_cases H:p.1∈Ioi c
  · simp [cap,Set.indicator_of_mem H]
  · simp [cap,Set.indicator_of_notMem H]
theorem cap_le(c:ℝ)(p:Coord):cap c p≤1:=by
  by_cases H:p.1∈Ioi c
  · simp [cap,Set.indicator_of_mem H]
  · simp [cap,Set.indicator_of_notMem H]
theorem cap_i(c:ℝ):Integrable (cap c) sphereMeasure:=by
  apply (integrable_const (1:ℝ)).mono' (cap_mem c).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (cap_nonneg c p)]
  exact cap_le c p
theorem indicator_inter {c:ℝ}(C:-1≤c)(U:c≤1):
    (∫u,(Ioi c).indicator (fun _:ℝ ↦(1:ℝ)) u ∂latMeasure)=1-c:=by
  rw [integral_indicator measurableSet_Ioi,integral_const,smul_eq_mul,mul_one]
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.restrict_apply measurableSet_Ioi,←Measure.real]
  have E:Ioi c ∩ Ioo (-1:ℝ) 1=Ioo c 1:=by
    ext u;constructor
    · intro H;exact ⟨H.1,H.2.2⟩
    · intro H;exact ⟨H.1,⟨C.trans_lt H.1,H.2⟩⟩
  rw [E,Real.volume_real_Ioo_of_le U]
theorem cap_integral {c:ℝ}(C:-1≤c)(U:c≤1):
    (∫p,cap c p ∂sphereMeasure)=2*π*(1-c):=by
  have E:cap c=(fun p:Coord ↦(Ioi c).indicator (fun _:ℝ ↦(1:ℝ)) p.1 * (1:ℝ)):=by ext p;simp [cap]
  rw [E]
  change (∫p:Coord,(Ioi c).indicator (fun _:ℝ ↦(1:ℝ)) p.1*(fun _:ℝ ↦(1:ℝ)) p.2 ∂latMeasure.prod φMeasure)=_
  rw [integral_prod_mul (μ:=latMeasure) (ν:=φMeasure) ((Ioi c).indicator (fun _:ℝ ↦(1:ℝ))) (fun _:ℝ ↦(1:ℝ)),
    indicator_inter C U,integral_const,smul_eq_mul,mul_one,φ_mass]
  ring
theorem cap_product {c d:ℝ}(H:d≤c)(p:Coord):cap c p*cap d p=cap c p:=by
  by_cases P:p.1∈Ioi c
  · have Q:p.1∈Ioi d:=H.trans_lt P
    simp [cap,Set.indicator_of_mem P,Set.indicator_of_mem Q]
  · simp [cap,Set.indicator_of_notMem P]
def capArea(c:ℝ):ℝ:=2*π*(1-c)
def project(c:ℝ)(p:Coord):ℝ:=cap c p-capArea c/(4*π)
def covariance(c d:ℝ):ℝ:=∫p,project c p*project d p ∂sphereMeasure
theorem covariance_exact {c d:ℝ}(C:c∈Icc (-1:ℝ) 1)(D:d∈Icc (-1:ℝ) 1)(H:d≤c):
    covariance c d=capArea c*(2*π*(1+d))/(4*π):=by
  have E:∀p:Coord,project c p*project d p=
    cap c p-(capArea d/(4*π))*cap c p-(capArea c/(4*π))*cap d p+
      (capArea c/(4*π))*(capArea d/(4*π)):=by
    intro p
    unfold project
    rw [sub_mul,mul_sub,mul_sub,cap_product H]
    ring
  unfold covariance
  simp_rw [E]
  have K:Integrable (fun p:Coord ↦capArea d/(4*π)*cap c p) sphereMeasure:=(cap_i c).const_mul _
  have L:Integrable (fun p:Coord ↦capArea c/(4*π)*cap d p) sphereMeasure:=(cap_i d).const_mul _
  have X:Integrable (fun p:Coord ↦cap c p-capArea d/(4*π)*cap c p) sphereMeasure:=(cap_i c).sub K
  have Y:Integrable (fun p:Coord ↦cap c p-capArea d/(4*π)*cap c p-capArea c/(4*π)*cap d p) sphereMeasure:=X.sub L
  rw [integral_add Y (integrable_const _),integral_sub X L,integral_sub (cap_i c) K,
    integral_const_mul,integral_const_mul,cap_integral C.1 C.2,cap_integral D.1 D.2,
    integral_const,smul_eq_mul,sphere_mass]
  unfold capArea
  field_simp [pi_ne_zero] <;>ring
theorem covariance_positive(c:ℝ):0≤covariance c c:=by unfold covariance;exact integral_nonneg (fun p ↦mul_self_nonneg _)
-- 4d gauge+scalar free contraction, restored g4²/(4π²) coupling.
def fourD(g2 a b:ℝ):ℝ:=g2/(4*π^2)*crossKernel a b
-- The analytically continued zero-mode-projected 2d covariance,
-- including the two Wilson i factors. It is a leading weak-order
-- physical identification, not the exact full 2d YM path integral.
def twoD(g2 a b:ℝ):ℝ:=-(2*(-g2/(4*π)))*covariance (cos a) (cos b)
theorem actual_dictionary {a b:ℝ}(A0:a∈Ioo (0:ℝ) π)(B0:b∈Ioo (0:ℝ) π)(H:cos b<cos a)(g2:ℝ):
    fourD g2 a b=twoD g2 a b:=by
  rw [fourD,twoD,actual_area A0 B0 H,covariance_exact ⟨neg_one_le_cos a,cos_le_one a⟩
    ⟨neg_one_le_cos b,cos_le_one b⟩ H.le]
  unfold north south capArea
  field_simp [pi_ne_zero] <;>ring
#print axioms cap_integral
#print axioms covariance_exact
#print axioms covariance_positive
#print axioms actual_dictionary
end AdS5CFT4.Localization.SphereProjectedFlux
