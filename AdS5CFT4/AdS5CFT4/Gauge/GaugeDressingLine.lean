import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! At fixed boundary coordinate x and time, a scalar of charge q is
parallel transported to the UV wall by a genuine oriented radial
Wilson integral. Continuous real radial gauge fields and C¹ gauge
parameters suffice. No identification of an undressed point operator
with a local gauge-invariant observable is assumed. The canonical
flux action will be derived in a separate leaf.

Physical conventions Dψ=dψ−iqAψ, δA=dΛ, ψ→exp(iqΛ)ψ.
Kabat–Lifschytz arXiv:1212.3788v2, §2 (radial dressing and Gauss law).
-/
noncomputable section
namespace AdS5CFT4.Gauge.Dressing
open Complex MeasureTheory Set
open scoped Interval

def line (b z:ℝ) (A:ℝ→ℝ):ℝ:=∫ s in b..z,A s
def rotation (q Λ:ℝ):ℂ:=Complex.exp (I*(q*Λ:ℝ))
def dressed (q b z:ℝ)(A:ℝ→ℝ)(ψ:ℂ):ℂ:=
  rotation q (-line b z A)*ψ

theorem rotation_add (q a b:ℝ):rotation q (a+b)=rotation q a*rotation q b:=by
  unfold rotation
  rw [←Complex.exp_add]
  push_cast
  ring

theorem rotation_zero (q:ℝ):rotation q 0=1:=by simp [rotation]

theorem line_gauge {b z:ℝ}{A Λ:ℝ→ℝ}
    (hA:IntervalIntegrable A volume b z)
    (hΛ:∀s∈[[b,z]],DifferentiableAt ℝ Λ s)
    (hD:IntervalIntegrable (deriv Λ) volume b z):
    line b z (fun s=>A s+deriv Λ s)=line b z A+Λ z-Λ b:=by
  unfold line
  rw [intervalIntegral.integral_add hA hD,intervalIntegral.integral_deriv_eq_sub hΛ hD]
  ring

theorem actual_finite_gauge {b z q:ℝ}{A Λ:ℝ→ℝ}
    (hA:IntervalIntegrable A volume b z)
    (hΛ:∀s∈[[b,z]],DifferentiableAt ℝ Λ s)
    (hD:IntervalIntegrable (deriv Λ) volume b z)(ψ:ℂ):
    dressed q b z (fun s=>A s+deriv Λ s) (rotation q (Λ z)*ψ)
      =rotation q (Λ b)*dressed q b z A ψ:=by
  unfold dressed
  rw [line_gauge hA hΛ hD]
  simp only [rotation]
  calc
    _=Complex.exp (I*(q*(-(line b z A+Λ z-Λ b)):ℝ)+I*(q*Λ z:ℝ))*ψ:=by rw [Complex.exp_add];ring
    _=Complex.exp (I*(q*Λ b:ℝ)+I*(q*(-line b z A):ℝ))*ψ:=by congr 2;push_cast;ring
    _=_:=by rw [Complex.exp_add];ring

theorem small_gauge_invariant {b z q:ℝ}{A Λ:ℝ→ℝ}
    (hA:IntervalIntegrable A volume b z)
    (hΛ:∀s∈[[b,z]],DifferentiableAt ℝ Λ s)
    (hD:IntervalIntegrable (deriv Λ) volume b z)
    (h0:Λ b=0)(ψ:ℂ):
    dressed q b z (fun s=>A s+deriv Λ s) (rotation q (Λ z)*ψ)
      =dressed q b z A ψ:=by
  rw [actual_finite_gauge hA hΛ hD,h0,rotation_zero,one_mul]

theorem line_shift {b z:ℝ}{A J:ℝ→ℝ}
    (hA:IntervalIntegrable A volume b z)
    (hJ:IntervalIntegrable J volume b z)(ε:ℝ):
    line b z (fun s=>A s+ε*J s)=line b z A+ε*line b z J:=by
  unfold line
  rw [intervalIntegral.integral_add hA (hJ.const_mul ε),intervalIntegral.integral_const_mul]

theorem phase_jet (q w:ℝ):
    HasDerivAt (fun ε:ℝ=>rotation q (ε*w)) (I*(q*w:ℝ)) 0:=by
  have H:=((((hasDerivAt_id' (0:ℝ)).mul_const w).const_mul q).ofReal_comp.const_mul I).cexp
  unfold rotation
  convert H using 1 <;> simp [mul_assoc]

theorem actual_electric_smear_bracket {b z q:ℝ}{A J:ℝ→ℝ}
    (hA:IntervalIntegrable A volume b z)
    (hJ:IntervalIntegrable J volume b z)(ψ:ℂ):
    HasDerivAt (fun ε:ℝ=>dressed q b z (fun s=>A s+ε*J s) ψ)
      (-I*(q*line b z J:ℝ)*dressed q b z A ψ) 0:=by
  have H: (fun ε:ℝ=>dressed q b z (fun s=>A s+ε*J s) ψ)=
      (fun ε:ℝ=> rotation q (ε*(-line b z J))*dressed q b z A ψ):=by
    funext ε
    unfold dressed
    rw [line_shift hA hJ]
    rw [←mul_assoc,←rotation_add]
    congr 2
    ring
  rw [H]
  apply ((phase_jet q (-line b z J)).mul_const _).congr_deriv
  push_cast
  ring

#print axioms actual_finite_gauge
#print axioms small_gauge_invariant
#print axioms actual_electric_smear_bracket
end AdS5CFT4.Gauge.Dressing
