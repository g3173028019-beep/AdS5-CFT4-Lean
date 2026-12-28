import AdS5CFT4.Moduli.D3StringJunctionCornerVariation

/-! Bring the genuine corner criterion back to the original energy set
of nondegenerate curved string embeddings. No zero-length regular
worldsheet is inserted into the set. -/
noncomputable section
namespace AdS5CFT4.Moduli.Junction
open AdS5CFT4.SUSY.IIBSpin
open Set Filter UpperHalfPlane
open scoped BigOperators Topology

theorem noncollapsed_near_corner (a : Fin 3 → D3Transverse)
    (h1 : a 1 ≠ a 0) (h2 : a 2 ≠ a 0) {w : D3Transverse} (wn : w ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Fin 3, a 0+t • w ≠ a i := by
  have C : Continuous (fun t : ℝ ↦ a 0+t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have E1 : ∀ᶠ t : ℝ in 𝓝[>] 0,a 0+t • w ≠ a 1 :=
    (C.continuousAt.eventually_ne (by simpa using h1.symm)).filter_mono nhdsWithin_le_nhds
  have E2 : ∀ᶠ t : ℝ in 𝓝[>] 0,a 0+t • w ≠ a 2 :=
    (C.continuousAt.eventually_ne (by simpa using h2.symm)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,E1,E2] with t (ht:0<t) e1 e2 i
  fin_cases i
  · intro H
    have H' : t • w = 0 := add_left_cancel (show a 0+t • w=a 0+0 by simpa using H)
    exact smul_ne_zero ht.ne' wn H'
  · exact e1
  · exact e2

theorem actual_corner_glb {k : ℕ} (hk : 0 < k) {α hInf : ℝ}
    (hα : 0 < α) (hc : 0 ≤ hInf) (P : Fin k → D3Transverse)
    (Q : Fin k → ℝ) (hQ : ∀ i,0 < Q i)
    (p q : Fin 3 → ℤ) (τ : ℍ) (a : Fin 3 → D3Transverse)
    (h1 : a 1 ≠ a 0) (h2 : a 2 ≠ a 0)
    (hwall : ‖atVertexForce (fun i ↦ junctionTension (p i) (q i) τ) a‖ ≤
      junctionTension (p 0) (q 0) τ) :
    IsGLB (junctionEnergies α hInf P Q p q τ a)
      (stringTension α * weightedLength (fun i ↦ junctionTension (p i) (q i) τ) a (a 0)) := by
  let T := fun i : Fin 3 ↦ junctionTension (p i) (q i) τ
  have Tn : ∀ i,0 ≤ T i := fun _ ↦ Real.sqrt_nonneg _
  have Ts : 0 ≤ stringTension α := inv_nonneg.mpr (stringScale_pos hα).le
  let E := fun K ↦ stringTension α*weightedLength T a K
  have inh (K : D3Transverse) (Kn : ∀ i,K ≠ a i) : E K ∈ junctionEnergies α hInf P Q p q τ a := by
    obtain ⟨e,he,R⟩ := (fixedVertex_minimum hk hα hc P Q hQ p q τ a K Kn).1
    exact ⟨K,e,fun i ↦ ⟨Kn i,he i⟩,R⟩
  change IsGLB _ (E (a 0))
  constructor
  · rintro _ ⟨K,e,he,rfl⟩
    exact (mul_le_mul_of_nonneg_left
      ((corner_global_minimum T Tn a h1 h2 hwall).2 ⟨K,rfl⟩) Ts).trans
      ((fixedVertex_minimum hk hα hc P Q hQ p q τ a K (fun i ↦ (he i).1)).2
        ⟨e,fun i ↦ (he i).2,rfl⟩)
  · intro b hb
    let w := a 1-a 0
    have hn : w ≠ 0 := sub_ne_zero.mpr h1
    have H : ∀ᶠ t : ℝ in 𝓝[>] 0,b ≤ E (a 0+t • w) :=
      (noncollapsed_near_corner a h1 h2 hn).mono fun t ht ↦ hb (inh _ ht)
    have C : Continuous (fun t : ℝ ↦ E (a 0+t • w)) := by
      unfold E weightedLength
      fun_prop
    have L : Tendsto (fun t : ℝ ↦ E (a 0+t • w)) (𝓝[>] 0) (𝓝 (E (a 0))) := by
      have A := C.continuousAt (x:=0)
      simpa using A.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto tendsto_const_nhds L H

/-- The reverse strict inequality gives genuinely attainable energies
strictly below the limiting two-leg value, arbitrarily close to the
corner. The graph remains regular away from the same null-set contacts
already accounted for; it is not the derivative of a surrogate alone. -/
theorem actual_corner_descent_energy {k : ℕ} (hk : 0 < k) {α hInf : ℝ}
    (hα : 0 < α) (hc : 0 ≤ hInf) (P : Fin k → D3Transverse)
    (Q : Fin k → ℝ) (hQ : ∀ i,0 < Q i)
    (p q : Fin 3 → ℤ) (τ : ℍ) (a : Fin 3 → D3Transverse)
    (h1 : a 1 ≠ a 0) (h2 : a 2 ≠ a 0)
    (hwall : junctionTension (p 0) (q 0) τ <
      ‖atVertexForce (fun i ↦ junctionTension (p i) (q i) τ) a‖) :
    ∃ E ∈ junctionEnergies α hInf P Q p q τ a,
      E < stringTension α * weightedLength (fun i ↦ junctionTension (p i) (q i) τ) a (a 0) := by
  let T := fun i : Fin 3 ↦ junctionTension (p i) (q i) τ
  let w := atVertexForce T a
  have Ts : 0 < stringTension α := inv_pos.mpr (stringScale_pos hα)
  have Tn : 0 ≤ T 0 := Real.sqrt_nonneg _
  have wn : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt Tn hwall)
  have H := (noncollapsed_near_corner a h1 h2 wn).and (corner_actual_descent T Tn a h1 h2 hwall)
  obtain ⟨t,Kn,down⟩ := H.exists
  let K := a 0+t • w
  let E := stringTension α*weightedLength T a K
  obtain ⟨e,he,R⟩ := (fixedVertex_minimum hk hα hc P Q hQ p q τ a K Kn).1
  exact ⟨E,⟨K,e,fun i ↦ ⟨Kn i,he i⟩,R⟩,mul_lt_mul_of_pos_left down Ts⟩

#print axioms actual_corner_glb
#print axioms actual_corner_descent_energy
end AdS5CFT4.Moduli.Junction
