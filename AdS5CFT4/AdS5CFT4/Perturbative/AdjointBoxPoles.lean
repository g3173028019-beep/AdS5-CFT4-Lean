import AdS5CFT4.Perturbative.AdjointBoxIR

/-! # The actual physical trace coefficients have different IR pole orders

In the convention (2.3),(2.7) of arXiv:0809.0376 the common scalar box
weight is 2 i K/N. The color trace was independently evaluated in the
preceding leaves, and the dimensional box singular numerator was analyzed
separately. Here insert the physical weight and retain its normalizations.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointBox
open Filter Set
open scoped Topology

def boxWeights (N : ℕ) (Kf s t u Ls Lt Lu : ℂ) (r₁ r₂ r₃ : ℂ→ℂ)
    (e : ℂ) : Fin 3 → ℂ := fun i => 2*Complex.I*Kf/(N:ℂ) *
      (if i=0 then physicalBox s t Ls Lt r₁ e
      else if i=1 then physicalBox u t Lu Lt r₂ e
      else physicalBox s u Ls Lu r₃ e)

theorem double_coefficient (N : ℕ) (Kf s t u Ls Lt Lu : ℂ) (r₁ r₂ r₃ : ℂ→ℂ)
    (e : ℂ) (i : Fin 3) (hN : 0<N) :
    (N:ℂ)*daughterCoeff (boxWeights N Kf s t u Ls Lt Lu r₁ r₂ r₃ e) i =
      4*Complex.I*Kf*allBox s t u Ls Lt Lu r₁ r₂ r₃ e := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  simp [daughterCoeff,boxWeights,allBox]
  field_simp
  ring

theorem planar_coefficient (N : ℕ) (Kf s t u Ls Lt Lu : ℂ) (r₁ r₂ r₃ : ℂ→ℂ)
    (e : ℂ) (hN : 0<N) :
    (N:ℂ)*boxWeights N Kf s t u Ls Lt Lu r₁ r₂ r₃ e 0 =
      2*Complex.I*Kf*physicalBox s t Ls Lt r₁ e := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  simp [boxWeights]
  field_simp

theorem single_box_double_pole (s t Ls Lt : ℂ) (r : ℂ→ℂ) (c : ℂ)
    (R : Tendsto r (𝓝[≠] (0:ℂ)) (𝓝 c)) :
    Tendsto (fun e=>e^2*physicalBox s t Ls Lt r e)
      (𝓝[≠] (0:ℂ)) (𝓝 (4/(s*t))) := by
  have Z : Tendsto (fun e:ℂ => e) (𝓝[≠] (0:ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have H : Tendsto (singularNumerator s t Ls Lt) (𝓝[≠] (0:ℂ))
      (𝓝 (singularNumerator s t Ls Lt 0)) :=
    (numerator_derivative s t Ls Lt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have P := H.add ((Z.pow 2).mul R)
  rw [show (0:ℂ)^2=0 by norm_num,zero_mul,add_zero] at P
  have C : singularNumerator s t Ls Lt 0=4/(s*t) := by
    simp [singularNumerator];ring
  rw [C] at P
  apply P.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have e0 : e≠0 := he
  unfold physicalBox
  field_simp [e0]

theorem actual_planar_double_pole (N : ℕ) (hN : 0<N) {s t : ℂ}
    (hs : s≠0) (ht : t≠0) (Kf u Ls Lt Lu : ℂ) (hK : Kf≠0)
    (r₁ r₂ r₃ : ℂ→ℂ) (c₁ : ℂ)
    (R₁ : Tendsto r₁ (𝓝[≠] (0:ℂ)) (𝓝 c₁)) :
    let res := 2*Complex.I*Kf*(4/(s*t))
    res≠0 ∧ Tendsto (fun e=>e^2*((N:ℂ)*boxWeights N Kf s t u Ls Lt Lu r₁ r₂ r₃ e 0))
      (𝓝[≠] (0:ℂ)) (𝓝 res) := by
  dsimp
  constructor
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hK)
      (div_ne_zero (by norm_num) (mul_ne_zero hs ht))
  · have H := (single_box_double_pole s t Ls Lt r₁ c₁ R₁).const_mul (2*Complex.I*Kf)
    apply H.congr'
    exact Filter.Eventually.of_forall (fun e=>by
      dsimp only
      rw [planar_coefficient N Kf s t u Ls Lt Lu r₁ r₂ r₃ e hN]
      ring)

theorem actual_subleading_single_pole (N : ℕ) (hN : 0<N) {s t u : ℂ}
    (hs : s≠0) (ht : t≠0) (hu : u≠0) (h : s+t+u=0) (Kf Ls Lt Lu : ℂ)
    (r₁ r₂ r₃ : ℂ→ℂ) (c₁ c₂ c₃ : ℂ) (i : Fin 3)
    (R₁ : Tendsto r₁ (𝓝[≠] (0:ℂ)) (𝓝 c₁))
    (R₂ : Tendsto r₂ (𝓝[≠] (0:ℂ)) (𝓝 c₂))
    (R₃ : Tendsto r₃ (𝓝[≠] (0:ℂ)) (𝓝 c₃)) :
    Tendsto (fun e=>e*((N:ℂ)*daughterCoeff (boxWeights N Kf s t u Ls Lt Lu r₁ r₂ r₃ e) i))
      (𝓝[≠] (0:ℂ)) (𝓝 (4*Complex.I*Kf*(-2*(s*Ls+t*Lt+u*Lu)/(s*t*u)))) := by
  have H := (subleading_single_pole hs ht hu h Ls Lt Lu r₁ r₂ r₃ c₁ c₂ c₃ R₁ R₂ R₃).const_mul (4*Complex.I*Kf)
  apply H.congr'
  exact Filter.Eventually.of_forall (fun e=>by
    dsimp only
    rw [double_coefficient N Kf s t u Ls Lt Lu r₁ r₂ r₃ e i hN]
    ring)

theorem subleading_scale_independence (s t u Ls Lt Lu scale : ℂ) (h : s+t+u=0) :
    s*(Ls+scale)+t*(Lt+scale)+u*(Lu+scale)=s*Ls+t*Lt+u*Lu := by
  linear_combination scale*h

#print axioms actual_planar_double_pole
#print axioms actual_subleading_single_pole
#print axioms subleading_scale_independence
end AdS5CFT4.Perturbative.AdjointBox
