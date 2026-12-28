import AdS5CFT4.Localization.FiveInstantonLorentz
import AdS5CFT4.Localization.BPSTDictionary
/-! # Integrated finite-energy five-dimensional instanton particle bound
The original spatial gauge curvature is integrated over actual
four-dimensional Euclidean space. For any finite-color magnetic
and electric fields with finite integrated Hamiltonian and measurable
top charge, the Bogomolny inequality implies actual top-charge
integrability and an absolute charge bound. -/
open Real Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.FiveInstanton
open AdS5CFT4.Protected.Witten (E4)
abbrev ElectricField(c:ℕ):=E4→Fin c→Electric
abbrev MagneticField(c:ℕ):=E4→Fin c→Magnetic
def energyAt{c:ℕ}(g:ℝ)(e:Fin c→Electric)(b:Fin c→Magnetic):ℝ:=
    ∑a,energyColor g (e a) (b a)
def chargeAt{c:ℕ}(b:Fin c→Magnetic):ℝ:=∑a,qColor (b a)
def totalEnergy{c:ℕ}(g:ℝ)(e:ElectricField c)(b:MagneticField c):ℝ:=
    ∫x: E4,energyAt g (e x) (b x)
def totalCharge{c:ℕ}(b:MagneticField c):ℝ:=∫x:E4,chargeAt (b x)
theorem energy_nonneg{c:ℕ}{g:ℝ}(hg:g≠0)(e:Fin c→Electric)(b:Fin c→Magnetic):
    0≤energyAt g e b:=by
  unfold energyAt
  apply sum_nonneg;intro a _
  rw [actual_legendre hg];unfold eSq bSq;positivity
theorem positive_color_sum{c:ℕ}{g:ℝ}(hg:g≠0)(e:Fin c→Electric)(b:Fin c→Magnetic):
    (8*π^2/g^2)*chargeAt b≤energyAt g e b:=by
  unfold chargeAt energyAt
  rw [mul_sum]
  exact sum_le_sum (fun a _↦positive_bound hg (e a) (b a))
theorem negative_color_sum{c:ℕ}{g:ℝ}(hg:g≠0)(e:Fin c→Electric)(b:Fin c→Magnetic):
    -(8*π^2/g^2)*chargeAt b≤energyAt g e b:=by
  unfold chargeAt energyAt
  rw [mul_sum]
  exact sum_le_sum (fun a _↦negative_bound hg (e a) (b a))
theorem charge_abs_bound{c:ℕ}{g:ℝ}(hg:g≠0)(e:Fin c→Electric)(b:Fin c→Magnetic):
    |chargeAt b|≤(g^2/(8*π^2))*energyAt g e b:=by
  have G:0<8*π^2/g^2:=by positivity
  apply abs_le.mpr
  constructor
  · have H:=negative_color_sum hg e b
    have E:(8*π^2/g^2)*(-chargeAt b)≤energyAt g e b:=by linarith
    have J: -chargeAt b≤energyAt g e b/(8*π^2/g^2):=(le_div_iff₀ G).2 (by simpa [mul_comm] using E)
    rw [show energyAt g e b/(8*π^2/g^2)=g^2/(8*π^2)*energyAt g e b by field_simp [hg,pi_ne_zero]] at J
    linarith
  · have H:chargeAt b≤energyAt g e b/(8*π^2/g^2):=(le_div_iff₀ G).2 (by simpa [mul_comm] using positive_color_sum hg e b)
    rw [show energyAt g e b/(8*π^2/g^2)=g^2/(8*π^2)*energyAt g e b by field_simp [hg,pi_ne_zero]] at H
    exact H
theorem actual_charge_integrable{c:ℕ}{g:ℝ}(hg:g≠0)(e:ElectricField c)(b:MagneticField c)
    (hE:Integrable (fun x:E4↦energyAt g (e x) (b x)))
    (hb:AEStronglyMeasurable (fun x:E4↦chargeAt (b x))):
    Integrable (fun x:E4↦chargeAt (b x)):=by
  apply (hE.const_mul (g^2/(8*π^2))).mono' hb
  exact Filter.Eventually.of_forall (fun x↦by simpa [Real.norm_eq_abs] using charge_abs_bound hg (e x) (b x))
theorem integrated_bps{c:ℕ}{g:ℝ}(hg:g≠0)(e:ElectricField c)(b:MagneticField c)
    (hE:Integrable (fun x:E4↦energyAt g (e x) (b x)))
    (hb:AEStronglyMeasurable (fun x:E4↦chargeAt (b x))):
    (8*π^2/g^2)*|totalCharge b|≤totalEnergy g e b:=by
  have I:=actual_charge_integrable hg e b hE hb
  unfold totalCharge totalEnergy
  by_cases H:0≤∫x:E4,chargeAt (b x)
  · rw [abs_of_nonneg H,←integral_const_mul]
    exact integral_mono (I.const_mul _) hE (fun x↦positive_color_sum hg (e x) (b x))
  · rw [abs_of_nonpos (le_of_not_ge H),mul_neg,←neg_mul,←integral_const_mul]
    exact integral_mono (I.const_mul _) hE (fun x↦negative_color_sum hg (e x) (b x))
#print axioms actual_charge_integrable
#print axioms integrated_bps
end AdS5CFT4.Localization.FiveInstanton
