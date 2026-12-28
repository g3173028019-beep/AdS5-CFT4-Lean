import AdS5CFT4.Protected.S5HighestWeight
import AdS5CFT4.Protected.AdSRadialDimension
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The first protected 5/4 bridge, with the physical inputs separated
The same literal SO(2) rotation of two of the six scalar directions acts on a
single SYM trace and on a nonzero wave on the *stipulated* round S⁵ with weight k.
Independently, the projected ten-dimensional equations and the radial standard
boundary condition select mass k(k−4) and exponent Δ=k for this mode.
There is no assertion that the R group manufactures six spacetime dimensions, or
that the linear bulk equations follow from the SYM integral. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Bridge
open Polarization (Axis)
open S5
open scoped ComplexConjugate

/-- The rotation acts actively on both kinds of vector in this statement; there is
no implicit switch from a wave to its pullback by the inverse rotation. -/
def rotateVector (u v : ℝ) (x : Axis→ℝ) : Axis→ℝ :=
  fun i => if i=0 then u*x 0-v*x 1 else if i=1 then v*x 0+u*x 1 else x i

theorem orthogonal (u v : ℝ) (huv : u^2+v^2=1) (x : Axis→ℝ) :
    ∑ i, (rotateVector u v x i)^2 = ∑ i, (x i)^2 := by
  simp [rotateVector,Fin.sum_univ_succ]
  linear_combination (x 0 ^ 2 + x 1 ^ 2)*huv

def rotateSphere (u v : ℝ) (huv : u^2+v^2=1) (x : UnitSphere) : UnitSphere :=
  ⟨rotateVector u v x.val,(orthogonal u v huv x.val).trans x.property⟩

def phase (u v : ℝ) : ℂ := (u:ℂ)+Complex.I*(v:ℂ)

theorem sphere_charge (k : ℕ) (u v : ℝ) (huv : u^2+v^2=1) (x : UnitSphere) :
    restrict (highest k) (rotateSphere u v huv x) =
      phase u v ^ k * restrict (highest k) x := by
  simp [rotateSphere,rotateVector,restrict,highest,lin,phase,← mul_pow]
  congr 1
  linear_combination -((v:ℂ)*(x.val 1:ℂ))*Complex.I_sq

abbrev Color (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
def Z {N : ℕ} (A B : Color N) : Color N := A+Complex.I • B
def single {N : ℕ} (k : ℕ) (A B : Color N) : ℂ := Matrix.trace ((Z A B)^k)

theorem polarized_field {N : ℕ} (u v : ℝ) (A B : Color N) :
    Z ((u:ℂ) • A - (v:ℂ) • B) ((v:ℂ) • A + (u:ℂ) • B) =
      (phase u v) • Z A B := by
  ext i j
  simp [Z,phase,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
  linear_combination -((v:ℂ)*B i j)*Complex.I_sq

theorem cft_charge {N : ℕ} (k : ℕ) (u v : ℝ) (A B : Color N) :
    single k ((u:ℂ) • A-(v:ℂ) • B) ((v:ℂ) • A+(u:ℂ) • B) =
      phase u v ^ k * single k A B := by
  simp only [single,polarized_field,smul_pow,Matrix.trace_smul,smul_eq_mul]

/-- A matched charge and dimension in the chosen supergravity tower, not an
unrestricted operator/state bijection at finite N. For 2≤k≤N the color trace is
primitive by the separately checked SingleTrace.primitive_at_finite_rank theorem. -/
theorem selected_dictionary {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : E →ₗ[ℝ] E} {h b g : E} (k : ℕ) (hk : 2≤k)
    (sol : Linearized D (angular k) h b g) (d : ℝ) (hd : 2≤d)
    (boundary : ∀ z>0, radialBox (fun x : ℝ => x^d) z = light k*z^d) :
    (restrict (highest k) ≠ 0) ∧
    (∀ x, restrict (AdS4CFT3.AngularCasimir.sphereCasimir (highest k)) x =
      (k:ℂ)*((k:ℂ)+4)*restrict (highest k) x) ∧
    (∀ (N : ℕ) (A B : Color N) (x : UnitSphere) (u v : ℝ) (huv : u^2+v^2=1),
      single k ((u:ℂ) • A-(v:ℂ) • B) ((v:ℂ) • A+(u:ℂ) • B) = phase u v^k*single k A B ∧
      restrict (highest k) (rotateSphere u v huv x) = phase u v^k*restrict (highest k) x) ∧
    D (sMode k h b)=light k • sMode k h b ∧ d=(k:ℝ) := by
  obtain ⟨nonzero,eigen⟩ := physical_eigenmode k
  exact ⟨nonzero,eigen,fun _ A B x u v huv => ⟨cft_charge k u v A B,sphere_charge k u v huv x⟩,
     (field_equations sol).1,(standard_light_dimension k hk d hd).mp boundary⟩

end AdS5CFT4.Protected.KK.Bridge
#print axioms AdS5CFT4.Protected.KK.Bridge.sphere_charge
#print axioms AdS5CFT4.Protected.KK.Bridge.cft_charge
#print axioms AdS5CFT4.Protected.KK.Bridge.selected_dictionary
