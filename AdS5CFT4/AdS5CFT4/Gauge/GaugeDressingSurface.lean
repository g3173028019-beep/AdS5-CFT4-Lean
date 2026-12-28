import AdS5CFT4.Gauge.GaugeDressingCanonical

/-! Equal-time finite UV/IR slab, genuine integrated Gauss constraint
and surface term. Transverse ∂aPiE^a may be nonzero pointwise; its
weighted integral vanishes on periodic transverse slices (or
no-side-flux boundaries) by the ordinary measured divergence theorem.
We verify the one-dimensional endpoint identity used for each axis,
then integrate the actual radial identity against a transverse measure.
The Fubini reordering of smooth periodic fields is mathematical input.
The gauge parameter is radial, Λ=Λ(z); this suffices for the nonlocal
global charge obstruction, not the entire asymptotic gauge algebra.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Dressing
open MeasureTheory Set
open scoped Interval

def radialGeneratorDensity (PiE ρ Λ:ℝ→ℝ)(z:ℝ):ℝ:=
  PiE z*deriv Λ z+Λ z*ρ z

theorem actual_divergence_axis {a b:ℝ}{f d:ℝ→ℝ}
    (D:∀s∈[[a,b]],HasDerivAt f (d s) s)
    (h:IntervalIntegrable d MeasureTheory.volume a b):
    (∫s in a..b,d s)=f b-f a:=
  intervalIntegral.integral_eq_sub_of_hasDerivAt D h

theorem periodic_transverse_flux {a b:ℝ}{f d:ℝ→ℝ}
    (D:∀s∈[[a,b]],HasDerivAt f (d s) s)
    (h:IntervalIntegrable d MeasureTheory.volume a b)(P:f b=f a):
    (∫s in a..b,d s)=0:=by rw [actual_divergence_axis D h,P,sub_self]

theorem actual_radial_gauss {b c:ℝ}{PiE ρ transverse Λ:ℝ→ℝ}
    (G:∀z∈[[b,c]],HasDerivAt PiE (ρ z-transverse z) z)
    (dΛ:∀z∈[[b,c]],DifferentiableAt ℝ Λ z)
    (gI:IntervalIntegrable (radialGeneratorDensity PiE ρ Λ) MeasureTheory.volume b c)
    (tI:IntervalIntegrable (fun z=>Λ z*transverse z) MeasureTheory.volume b c):
    (∫z in b..c,radialGeneratorDensity PiE ρ Λ z)=
      Λ c*PiE c-Λ b*PiE b+∫z in b..c,Λ z*transverse z:=by
  have H(z:ℝ)(hz:z∈[[b,c]]):HasDerivAt (fun z=>Λ z*PiE z)
      (radialGeneratorDensity PiE ρ Λ z-Λ z*transverse z) z:=by
    apply (((dΛ z hz).hasDerivAt).mul (G z hz)).congr_deriv
    unfold radialGeneratorDensity
    ring
  have R:=actual_divergence_axis H (gI.sub tI)
  rw [intervalIntegral.integral_sub gI tI] at R
  linarith

/-- The physical generator differs from the oriented UV/IR flux only by
the measured weighted side divergence. For periodic transverse
coordinates the latter vanishes after reordering the integrals and
applying periodic_transverse_flux to each of the three directions. -/
theorem actual_measured_gauss {X:Type*}[MeasurableSpace X](μ:Measure X)
    {b c:ℝ}{PiE ρ transverse:X→ℝ→ℝ}{Λ:ℝ→ℝ}
    (G:∀x z,z∈[[b,c]]→HasDerivAt (PiE x) (ρ x z-transverse x z) z)
    (dΛ:∀z∈[[b,c]],DifferentiableAt ℝ Λ z)
    (gI:∀x,IntervalIntegrable (radialGeneratorDensity (PiE x) (ρ x) Λ) MeasureTheory.volume b c)
    (tI:∀x,IntervalIntegrable (fun z=>Λ z*transverse x z) MeasureTheory.volume b c)
    (B:Integrable (fun x=>PiE x b) μ)(C:Integrable (fun x=>PiE x c) μ)
    (T:Integrable (fun x=>∫z in b..c,Λ z*transverse x z) μ)
    (side0:(∫x, (∫z in b..c,Λ z*transverse x z) ∂μ)=0):
    (∫x, (∫z in b..c,radialGeneratorDensity (PiE x) (ρ x) Λ z) ∂μ)=
      Λ c*(∫x,PiE x c ∂μ)-Λ b*(∫x,PiE x b ∂μ):=by
  simp_rw [actual_radial_gauss (G _) dΛ (gI _) (tI _)]
  have C1:Integrable (fun x=>Λ c*PiE x c) μ:=C.const_mul _
  have B1:Integrable (fun x=>Λ b*PiE x b) μ:=B.const_mul _
  have X1:Integrable (fun x=>Λ c*PiE x c-Λ b*PiE x b) μ:=C1.sub B1
  rw [integral_add X1 T,integral_sub C1 B1,integral_const_mul,integral_const_mul,side0,add_zero]

def uvCharge {X:Type*}[MeasurableSpace X](μ:Measure X)(PiE:X→ℝ→ℝ)(b:ℝ):ℝ:=
  -(∫x,PiE x b ∂μ)

/-- Positive unit UV constant parameter, zero IR parameter, produces
the outward UV electric flux. Sign follows the true radial orientation,
not an arbitrary declaration of charge. -/
theorem uv_generator {X:Type*}[MeasurableSpace X](μ:Measure X)
    {b c:ℝ}{PiE ρ transverse:X→ℝ→ℝ}{Λ:ℝ→ℝ}
    (G:∀x z,z∈[[b,c]]→HasDerivAt (PiE x) (ρ x z-transverse x z) z)
    (dΛ:∀z∈[[b,c]],DifferentiableAt ℝ Λ z)
    (gI:∀x,IntervalIntegrable (radialGeneratorDensity (PiE x) (ρ x) Λ) MeasureTheory.volume b c)
    (tI:∀x,IntervalIntegrable (fun z=>Λ z*transverse x z) MeasureTheory.volume b c)
    (B:Integrable (fun x=>PiE x b) μ)(C:Integrable (fun x=>PiE x c) μ)
    (T:Integrable (fun x=>∫z in b..c,Λ z*transverse x z) μ)
    (side0:(∫x, (∫z in b..c,Λ z*transverse x z) ∂μ)=0)
    (u:Λ b=1)(i:Λ c=0):
    (∫x, (∫z in b..c,radialGeneratorDensity (PiE x) (ρ x) Λ z) ∂μ)=uvCharge μ PiE b:=by
  rw [actual_measured_gauss μ G dΛ gI tI B C T side0,u,i]
  simp [uvCharge]

#print axioms periodic_transverse_flux
#print axioms actual_radial_gauss
#print axioms uv_generator
end AdS5CFT4.Gauge.Dressing
