import AdS5CFT4.Moduli.MultiCenterString
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Electric flux on a D-string. In local string-frame orthonormal units,
write e for the dimensionless electric field and τ = χ+i y with y=1/g_s.
Input: Abelian D1 DBI+axion WZ density with flux normalization p. For q
coherently stacked D1 charge this is the common center-field sector, not a
general proof of non-Abelian bound-state existence. q=0 is the separate F1
sector. The effective tension is *derived* by Legendre maximization. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Set

def d1Density (q : ℤ) (χ y e : ℝ) : ℝ :=
  -(|(q:ℝ)| *y)*Real.sqrt (1-e^2) + (q:ℝ)*χ*e

def fluxHamiltonian (p q : ℤ) (χ y e : ℝ) : ℝ := (p:ℝ)*e - d1Density q χ y e

def stringFactorSq (p q : ℤ) (χ y : ℝ) : ℝ :=
  ((p:ℝ)-(q:ℝ)*χ)^2 + ((q:ℝ)*y)^2

theorem flux_legendre_form (p q : ℤ) (χ y e : ℝ) :
    fluxHamiltonian p q χ y e =
      ((p:ℝ)-(q:ℝ)*χ)*e + (|(q:ℝ)| *y)*Real.sqrt (1-e^2) := by
  unfold fluxHamiltonian d1Density
  ring

/-- The charge p is the canonical momentum of the actual DBI+WZ density.
The axion shift is needed before identifying the physical flux. -/
theorem dbi_momentum (q : ℤ) (χ y : ℝ) {e : ℝ} (he : |e| < 1) :
    HasDerivAt (d1Density q χ y)
      ((q:ℝ)*χ + (|(q:ℝ)| *y)*e/Real.sqrt (1-e^2)) e := by
  have hie := abs_lt.mp he
  have hsq : 0 < 1-e^2 := by nlinarith [mul_pos (sub_pos.mpr hie.2) (sub_pos.mpr hie.1)]
  have d := (((hasDerivAt_const e (1:ℝ)).sub ((hasDerivAt_id e).pow 2)).sqrt hsq.ne').const_mul
    (-(|(q:ℝ)| *y))
  have h := d.add ((hasDerivAt_id e).const_mul ((q:ℝ)*χ))
  convert h using 1
  · rfl
  · have hn : Real.sqrt (1-e^2) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
    norm_num [Pi.sub_apply,Pi.pow_apply,id_eq]
    field_simp
    ring

private theorem legendre_bound (A B e : ℝ) (he : |e| ≤ 1) :
    A*e+B*Real.sqrt (1-e^2) ≤ Real.sqrt (A^2+B^2) := by
  have hei := abs_le.mp he
  have hv : 0 ≤ 1-e^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hei.2) (sub_nonneg.mpr hei.1)]
  have s := Real.sq_sqrt hv
  have sh := Real.sq_sqrt (show 0 ≤ A^2+B^2 by positivity)
  have h : (A*e+B*Real.sqrt (1-e^2))^2 +
      (A*Real.sqrt (1-e^2)-B*e)^2 = A^2+B^2 := by
    calc
      _ = (A^2+B^2)*(e^2+(Real.sqrt (1-e^2))^2) := by ring
      _ = _ := by rw [s]; ring
  nlinarith [sq_nonneg (A*Real.sqrt (1-e^2)-B*e),Real.sqrt_nonneg (A^2+B^2),
    sq_nonneg ((A*e+B*Real.sqrt (1-e^2)) - Real.sqrt (A^2+B^2))]

/-- Exact equality witness in the physical open DBI domain |e|<1
whenever D1 charge is nonzero. -/
private theorem legendre_saturation (A : ℝ) {B : ℝ} (hB : 0 < B) :
    let m := Real.sqrt (A^2+B^2)
    |A/m| < 1 ∧ Real.sqrt (1-(A/m)^2) = B/m ∧ A*(A/m)+B*Real.sqrt (1-(A/m)^2) = m := by
  let m := Real.sqrt (A^2+B^2)
  have hp : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have hm : m^2 = A^2+B^2 := Real.sq_sqrt (by positivity)
  have ha : |A| < m := by nlinarith [sq_abs A,abs_nonneg A]
  have hr : |A/m| < 1 := by rw [abs_div,abs_of_pos hp,div_lt_one hp]; exact ha
  have he : 1-(A/m)^2 = (B/m)^2 := by field_simp; nlinarith
  have hh : Real.sqrt (1-(A/m)^2) = B/m := by rw [he,Real.sqrt_sq (by positivity)]
  refine ⟨hr,hh,?_⟩
  change A*(A/m) + B*Real.sqrt (1-(A/m)^2) = m
  rw [hh]
  field_simp
  nlinarith

theorem dbi_fixed_charge_tension {p q : ℤ} (hq : q ≠ 0) (χ : ℝ) {y : ℝ} (hy : 0 < y) :
    IsGreatest ((fluxHamiltonian p q χ y) '' Ioo (-1:ℝ) 1)
      (Real.sqrt (stringFactorSq p q χ y)) := by
  let A : ℝ := p-q*χ
  let B : ℝ := |(q:ℝ)| *y
  have hb : 0 < B := mul_pos (abs_pos.mpr (by exact_mod_cast hq)) hy
  have heq : stringFactorSq p q χ y = A^2+B^2 := by simp [A,B,stringFactorSq,mul_pow]
  rw [heq]
  obtain ⟨hr,_,hs⟩ := legendre_saturation A hb
  refine ⟨⟨A/Real.sqrt (A^2+B^2),abs_lt.mp hr,?_⟩,?_⟩
  · exact (flux_legendre_form p q χ y _).trans hs
  · rintro _ ⟨e,he,rfl⟩
    rw [flux_legendre_form]
    exact legendre_bound A B e (abs_lt.mpr he).le

/-- The pure F1 electric sector and pure D1 sector at zero axion recover
their different string-frame g_s dependence without extending the
nondegenerate electric-field maximizer to q=0. -/
theorem pure_electric_stringFactor (p : ℤ) (χ y : ℝ) :
    Real.sqrt (stringFactorSq p 0 χ y) = |(p:ℝ)| := by simp [stringFactorSq,Real.sqrt_sq_eq_abs]

theorem pure_magnetic_stringFactor (q : ℤ) {y : ℝ} (hy : 0 < y) :
    Real.sqrt (stringFactorSq 0 q 0 y) = |(q:ℝ)| *y := by
  simp [stringFactorSq,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos hy]

#print axioms dbi_momentum
#print axioms dbi_fixed_charge_tension
end AdS5CFT4.Moduli
