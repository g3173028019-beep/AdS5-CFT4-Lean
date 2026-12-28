import AdS5CFT4.Gauge.ThermalSoftFrullani
import AdS5CFT4.Gauge.ChaosYukawa
/-! Actual coordinate-space sunset from three copies of the already
kernel-checked normalized three-dimensional Yukawa Green function. The
single relative regulator subtraction is performed at the original radial
density, and its convergent integral is evaluated; no finite value is
assigned to either individual UV-divergent diagram. Standard Fourier
convolution of the regulated translationally invariant propagators is the
separate diagrammatic input connecting to the momentum-space sunset. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalSoft
open Real Set Filter MeasureTheory AdS5CFT4.Gauge.Chaos

def sunsetDensity(a b c r:ℝ):ℝ:=4*π*r^2*yukawa a r*yukawa b r*yukawa c r
def relativeSunset(a b c A B C:ℝ):ℝ:=∫r in Ioi (0:ℝ),sunsetDensity a b c r-sunsetDensity A B C r

theorem actual_density(a b c:ℝ){r:ℝ}(h:0<r):
    sunsetDensity a b c r=exp (-(a+b+c)*r)/(16*π^2*r):=by
  unfold sunsetDensity yukawa
  have E:exp (-a*r)*exp (-b*r)*exp (-c*r)=exp (-(a+b+c)*r):=by rw [←exp_add,←exp_add];congr 1;ring
  rw [←E]
  field_simp [Real.pi_ne_zero,h.ne'];ring

theorem actual_difference_density(a b c A B C:ℝ){r:ℝ}(h:0<r):
    sunsetDensity a b c r-sunsetDensity A B C r=(1/(16*π^2))*diffWeight (a+b+c) (A+B+C) r:=by
  rw [actual_density a b c h,actual_density A B C h];unfold diffWeight;ring

theorem actual_relative_sunset {a b c A B C:ℝ}(p:0<a+b+c)(q:0<A+B+C):
    IntegrableOn (fun r=>sunsetDensity a b c r-sunsetDensity A B C r) (Ioi 0) ∧
    relativeSunset a b c A B C=log ((A+B+C)/(a+b+c))/(16*π^2):=by
  have E:(fun r=>sunsetDensity a b c r-sunsetDensity A B C r)=ᵐ[volume.restrict (Ioi 0)]
      (fun r=> (1/(16*π^2))*diffWeight (a+b+c) (A+B+C) r):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr;exact actual_difference_density a b c A B C hr
  obtain ⟨I,L⟩:=frullani p q
  refine ⟨(I.const_mul _).congr E.symm,?_⟩
  unfold relativeSunset
  rw [integral_congr_ae E,integral_const_mul,L];ring

def softSunset(m Λ:ℝ):ℝ:=relativeSunset m m 0 (Λ/2) (Λ/2) 0

theorem soft_sunset {m Λ:ℝ}(mp:0<m)(Lp:0<Λ):softSunset m Λ=log (Λ/(2*m))/(16*π^2):=by
  unfold softSunset
  rw [(actual_relative_sunset (a:=m) (b:=m) (c:=0) (A:=Λ/2) (B:=Λ/2) (C:=0) (by positivity) (by positivity)).2]
  congr 2 <;>ring
#print axioms actual_relative_sunset
#print axioms soft_sunset
end AdS5CFT4.Gauge.ThermalSoft
