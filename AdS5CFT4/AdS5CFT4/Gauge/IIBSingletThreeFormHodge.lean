import AdS5CFT4.Protected.IIBThreeFormProduct
/-! Genuine IIB Hodge star of a three-form external to the changing
round sphere. On a regular conformal chart g5=a²η, s5=b²δ,
g10=e^(−10U/3) g5 ⊕ e^(2U) s5.
The exact old ten-dimensional oriented star of a (3,0) form is
e^(20U/3) *A H₃ ∧ volS. This derives the field-dependent
coefficient multiplying the exterior derivative in the reduced
nonlinear NS/RR equations, not merely the linear KK mass. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm.Hodge
open Finset Real
open scoped BigOperators
open AdS5CFT4.Protected.KK.ThreeForm
abbrev X5:=AdS5CFT4.Protected.KK.ThreeForm.Chart

def warpedA(a U:ℝ):ℝ:=exp (-5*U/3)*a
def warpedS(b U:ℝ):ℝ:=exp U*b

theorem three_star_scale {a:ℝ}(ha:0<a)(U:ℝ):
    hScale (warpedA a U) 3=exp (5*U/3)*hScale a 3:=by
  unfold hScale warpedA
  have p:0<exp (-5*U/3):=exp_pos _
  rw [show exp (5*U/3)=(exp (-5*U/3))⁻¹ by rw [←exp_neg];congr 1;ring]
  field_simp [ha.ne',p.ne']

theorem volume_star_scale(b U:ℝ):
    hScale (warpedS b U) 0=exp (5*U)*hScale b 0:=by
  unfold hScale warpedS
  simp [mul_pow,←exp_natCast_mul] <;>ring_nf

theorem warped_actual_hodge {a b:ℝ}(ha:0<a)(hb:0<b)(U:ℝ)(H:Coeff)(I J:Slot)
    (hi:I.card=2)(hj:J.card=5):
    rawStar (warpedA a U) (warpedS b U) 3 0 H (fun _=>1) I J=
      (exp (20*U/3):ℂ)*starA a 3 H I*starS b 0 (fun _=>1) J:=by
  rw [actual_star_30 (show warpedA a U≠0 from mul_ne_zero (exp_pos _).ne' ha.ne') (show warpedS b U≠0 from mul_ne_zero (exp_pos _).ne' hb.ne') _ _ _ _ hi hj]
  unfold starA starS
  rw [three_star_scale ha,volume_star_scale]
  have E:exp (5*U/3)*exp (5*U)=exp (20*U/3):=by rw [←exp_add];congr 1;ring
  simp only [Complex.ofReal_mul]
  have C:((exp (5*U/3):ℝ):ℂ)*(exp (5*U):ℝ)=((exp (20*U/3):ℝ):ℂ):=by exact_mod_cast E
  calc _=((exp (5*U/3):ℝ):ℂ)*(exp (5*U):ℝ)*
      ((hScale a 3:ℝ):ℂ)*(signA Iᶜ:ℂ)*H Iᶜ*
      ((hScale b 0:ℝ):ℂ)*(signS Jᶜ:ℂ)*1:=by ring
       _=_:=by rw [C];ring

def sphereVolume (b:X5→ℝ):Field:=fun y J=>starS (b y) 0 (fun _=>1) J
def weightedExternalStar(a U φ:X5→ℝ)(sig:ℝ)(H:Field):Field:=
  fun x I=>(exp (sig*φ x+20*U x/3):ℂ)*starA (a x) 3 (H x) I

def originalWeightedHodge(a b U φ:X5→ℝ)(sig:ℝ)(H:Field):Field10:=
  fun x I J=>if I.card=2∧J.card=5 then
    (exp (sig*φ x.1):ℂ)*rawStar (warpedA (a x.1) (U x.1)) (warpedS (b x.2) (U x.1))
      3 0 (H x.1) (fun _=>1) I J else 0

theorem actual_hodge_split(a b U φ:X5→ℝ)(sig:ℝ)(H:Field)
    (ha:∀x,0<a x)(hb:∀y,0<b y):
    originalWeightedHodge a b U φ sig H=
      productField 2 5 (weightedExternalStar a U φ sig H) (sphereVolume b):=by
  funext x I J
  by_cases h:I.card=2∧J.card=5
  · simp only [originalWeightedHodge,productField,h,if_true]
    rw [warped_actual_hodge (ha _) (hb _) _ _ _ _ h.1 h.2]
    unfold weightedExternalStar sphereVolume
    rw [exp_add]
    simp only [Complex.ofReal_mul]
    ring
  · simp [originalWeightedHodge,productField,h]

theorem actual_d_weighted_hodge(a b U φ:X5→ℝ)(sig:ℝ)(H:Field)
    (ha:∀x,0<a x)(hb:∀y,0<b y)(x:ProductChart)(I J:Slot)
    (hA:smoothAt (weightedExternalStar a U φ sig H) x.1)
    (hB:smoothAt (sphereVolume b) x.2):
    d10 (originalWeightedHodge a b U φ sig H) x I J=
      productField 3 5 (d5 (weightedExternalStar a U φ sig H)) (sphereVolume b) x I J:=by
  rw [actual_hodge_split a b U φ sig H ha hb]
  by_cases h:I.card=3∧J.card=5
  · rw [derivative_A 2 5 _ _ _ _ _ h.1 h.2 hA hB]
    simp [productField,h]
  have no:¬(I.card=2∧J.card=6):=by
    intro C
    have Jmax:=Finset.card_le_univ J
    norm_num [C.2] at Jmax
  rw [derivative_other 2 5 _ _ _ _ _ ⟨h,no⟩]
  simp only [productField,h,if_false]

#print axioms warped_actual_hodge
#print axioms actual_hodge_split
#print axioms actual_d_weighted_hodge
end AdS5CFT4.Gauge.IIBProduct.ThreeForm.Hodge
