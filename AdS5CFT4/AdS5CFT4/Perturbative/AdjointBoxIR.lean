import AdS5CFT4.Perturbative.AdjointBoxAmplitude
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Nonplanar one-loop four-gluon collinear double pole cancels

Physical input is the dimensionally regularized zero-mass box's Laurent
form, e.g. hep-th/0505205 appendix B (B1),(B2), using a fixed analytic
continuation of the three logarithms. We encode its two singular terms
without imposing the known cancellation or the remaining pole, and allow
any finite remainder at the origin. Derive the actual punctured complex
limit and compare the subleading-color combination with a single planar box.
No formal nonconvergent termwise expansion is used.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointBox
open Filter Set
open scoped Topology
def singularNumerator (s t Ls Lt e : ℂ) : ℂ :=
  2/(s*t)*(Complex.exp (e*Ls)+Complex.exp (e*Lt))

def allNumerator (s t u Ls Lt Lu e : ℂ) : ℂ :=
  singularNumerator s t Ls Lt e + singularNumerator u t Lu Lt e +
  singularNumerator s u Ls Lu e

theorem numerator_derivative (s t Ls Lt : ℂ) :
    HasDerivAt (singularNumerator s t Ls Lt) (2/(s*t)*(Ls+Lt)) 0 := by
  have P (L : ℂ) : HasDerivAt (fun e : ℂ=>Complex.exp (e*L)) L 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).mul_const L).cexp
  exact ((P Ls).add (P Lt)).const_mul (2/(s*t))

theorem numerator_zero {s t u : ℂ} (hs : s≠0) (ht : t≠0) (hu : u≠0)
    (h : s+t+u=0) (Ls Lt Lu : ℂ) : allNumerator s t u Ls Lt Lu 0=0 := by
  simp [allNumerator,singularNumerator]
  field_simp
  linear_combination 4*h

theorem all_derivative {s t u : ℂ} (hs : s≠0) (ht : t≠0) (hu : u≠0)
    (h : s+t+u=0) (Ls Lt Lu : ℂ) :
    HasDerivAt (allNumerator s t u Ls Lt Lu)
      (-2*(s*Ls+t*Lt+u*Lu)/(s*t*u)) 0 := by
  have H:=((numerator_derivative s t Ls Lt).add (numerator_derivative u t Lu Lt)).add
    (numerator_derivative s u Ls Lu)
  have C : 2/(s*t)*(Ls+Lt)+2/(u*t)*(Lu+Lt)+2/(s*u)*(Ls+Lu) =
      -2*(s*Ls+t*Lt+u*Lu)/(s*t*u) := by
    field_simp
    linear_combination (Ls+Lt+Lu)*h
  rw [C] at H
  exact H

def physicalBox (s t Ls Lt : ℂ) (r : ℂ→ℂ) (e : ℂ) :=
  singularNumerator s t Ls Lt e/e^2+r e

def allBox (s t u Ls Lt Lu : ℂ) (r₁ r₂ r₃ : ℂ→ℂ) (e : ℂ) :=
  physicalBox s t Ls Lt r₁ e+physicalBox u t Lu Lt r₂ e+
  physicalBox s u Ls Lu r₃ e

theorem subleading_single_pole {s t u : ℂ} (hs : s≠0) (ht : t≠0) (hu : u≠0)
    (h : s+t+u=0) (Ls Lt Lu : ℂ) (r₁ r₂ r₃ : ℂ→ℂ) (c₁ c₂ c₃ : ℂ)
    (R₁ : Tendsto r₁ (𝓝[≠] (0:ℂ)) (𝓝 c₁))
    (R₂ : Tendsto r₂ (𝓝[≠] (0:ℂ)) (𝓝 c₂))
    (R₃ : Tendsto r₃ (𝓝[≠] (0:ℂ)) (𝓝 c₃)) :
    Tendsto (fun e => e*allBox s t u Ls Lt Lu r₁ r₂ r₃ e)
      (𝓝[≠] (0:ℂ)) (𝓝 (-2*(s*Ls+t*Lt+u*Lu)/(s*t*u))) := by
  have T := (all_derivative hs ht hu h Ls Lt Lu).tendsto_slope
  have T0 : Tendsto (fun e => allNumerator s t u Ls Lt Lu e/e)
      (𝓝[≠] (0:ℂ)) (𝓝 (-2*(s*Ls+t*Lt+u*Lu)/(s*t*u))) := by
    apply T.congr'
    exact Filter.Eventually.of_forall (fun e=>by
      rw [slope_def_field,numerator_zero hs ht hu h Ls Lt Lu,sub_zero,sub_zero])
  have Z : Tendsto (fun e:ℂ => e) (𝓝[≠] (0:ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have P := T0.add (Z.mul ((R₁.add R₂).add R₃))
  simp only [zero_mul,add_zero] at P
  apply P.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have e0 : e≠0 := he
  unfold allBox physicalBox allNumerator
  field_simp [e0]
  ring

theorem subleading_no_double_pole {s t u : ℂ} (hs : s≠0) (ht : t≠0) (hu : u≠0)
    (h : s+t+u=0) (Ls Lt Lu : ℂ) (r₁ r₂ r₃ : ℂ→ℂ) (c₁ c₂ c₃ : ℂ)
    (R₁ : Tendsto r₁ (𝓝[≠] (0:ℂ)) (𝓝 c₁))
    (R₂ : Tendsto r₂ (𝓝[≠] (0:ℂ)) (𝓝 c₂))
    (R₃ : Tendsto r₃ (𝓝[≠] (0:ℂ)) (𝓝 c₃)) :
    Tendsto (fun e => e^2*allBox s t u Ls Lt Lu r₁ r₂ r₃ e)
      (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  have Z : Tendsto (fun e:ℂ => e) (𝓝[≠] (0:ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have T:=Z.mul (subleading_single_pole hs ht hu h Ls Lt Lu r₁ r₂ r₃ c₁ c₂ c₃ R₁ R₂ R₃)
  simp only [zero_mul] at T
  apply T.congr'
  exact Filter.Eventually.of_forall (fun e=>by ring)

#print axioms subleading_single_pole
#print axioms subleading_no_double_pole
end AdS5CFT4.Perturbative.AdjointBox
