import AdS5CFT4.Protected.ChiralTreeNormalization

/-! # All-position, all-null-polarization nonextremal chiral-primary tree correlator
The two factors in the observable below are independent literal integrals:
surface angular measure on S⁵ and bulk measure on Poincaré AdS₅. All source
legs, including dimension two, have their own measured two-point denominator.
This is not a continuation through an extremal divergence. -/
noncomputable section
namespace AdS5CFT4.Protected.ChiralKK
open Real MeasureTheory Witten Witten.Contact RoundFive
def unitWitten (N:ℕ) (d:Charges) (t u v:Six) (x y w:E4):ℂ:=
 ((2*prefactor N*cubicVertex d*(∫Z,threeDensity d x y w Z ∂halfSpace 4)/
  sqrt (twoStrength N d.k₁*twoStrength N d.k₂*twoStrength N d.k₃):ℝ):ℂ)*
 (∫s:S,harmonic t s^d.k₁*harmonic u s^d.k₂*harmonic v s^d.k₃ ∂angular)
theorem normalized_all {N:ℕ} (hN:0<N) (d:Charges) (t u v:Six)
 (ht:scalar t t=0) (hu:scalar u u=0) (hv:scalar v v=0)
 {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 unitWitten N d t u v x y w=
 ((sqrt (sites d)/N*angularShape d.data x y w:ℝ):ℂ)*tensorInvariant t u v d.p d.q d.r:=by
 let B:=sqrt (twoStrength N d.k₁*twoStrength N d.k₂*twoStrength N d.k₃)
 have av:(∫s:S,harmonic t s^d.k₁*harmonic u s^d.k₂*harmonic v s^d.k₃ ∂angular)=
   (sphereTriple d.p d.q d.r:ℂ)*tensorInvariant t u v d.p d.q d.r:=
    all_null t u v ht hu hv d.p d.q d.r
 unfold unitWitten
 rw [(actual_contact d hxy hyw hxw).2,
   av,←unit_three hN d]
 change ((2*prefactor N*cubicVertex d*(sourceProduct d*contactCoefficient d.data*angularShape d.data x y w)/B:ℝ):ℂ)*
    ((sphereTriple d.p d.q d.r:ℂ)*tensorInvariant t u v d.p d.q d.r)=
   ((threeStrength N d/B*angularShape d.data x y w:ℝ):ℂ)*tensorInvariant t u v d.p d.q d.r
 unfold threeStrength
 push_cast;ring
end AdS5CFT4.Protected.ChiralKK
#print axioms AdS5CFT4.Protected.ChiralKK.normalized_all
