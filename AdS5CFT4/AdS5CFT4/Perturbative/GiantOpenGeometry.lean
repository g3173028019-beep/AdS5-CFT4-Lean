import AdS5CFT4.Perturbative.PenroseGlobalFrame
/-! # The actual maximal giant boundary in the Penrose chart

The maximal determinant-Z D3 giant has worldvolume Z=0, a great S³ of
the real unit S⁵. The chosen fast Y orbit is the first coordinate plane
of the *existing* exact global sphere embedding, and the brane-normal
Z plane consists of the next two real coordinates. Under the same
Penrose blowup the two boundary constraints become the corresponding
two Brinkmann transverse coordinates zero.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantOpen
open AdS5CFT4.Moduli Penrose Filter
open scoped Topology

def onBrane (X : D3Transverse) : Prop := X 2=0 ∧ X 3=0

theorem actual_normal_coordinates (ψ θ : ℝ) (k : Four) :
    spherePoint ψ θ k 2=Real.sin θ*k 0 ∧ spherePoint ψ θ k 3=Real.sin θ*k 1 := by
  change rvec 0 (Real.sin θ) k 0 0=Real.sin θ*k 0 ∧
    rvec 0 (Real.sin θ) k 0 1=Real.sin θ*k 1
  simp [rvec]

theorem null_orbit_on_brane (ψ : ℝ) (k : Four) :
    onBrane (spherePoint ψ 0 k) := by
  unfold onBrane
  rw [(actual_normal_coordinates ψ 0 k).1,(actual_normal_coordinates ψ 0 k).2]
  simp

theorem actual_brinkmann_normal (r y : ℝ) (n k : Four) :
    transverse r y n k 4=y*k 0 ∧ transverse r y n k 5=y*k 1 := by
  constructor <;> rfl

theorem actual_boundary_patch (e ψ y : ℝ) (k : Four) (he : 0<e) (hy : 0≤y)
    (h : e*y<Real.pi) :
    onBrane (spherePoint ψ (e*y) k) ↔ y*k 0=0 ∧ y*k 1=0 := by
  unfold onBrane
  rw [(actual_normal_coordinates ψ (e*y) k).1,(actual_normal_coordinates ψ (e*y) k).2]
  by_cases h0 : y=0
  · simp [h0]
  have hs : Real.sin (e*y)≠0 := (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos he (lt_of_le_of_ne hy (Ne.symm h0))) h).ne'
  simp [hs,h0]

/-- Regular continuation of the literal radius-scaled brane-normal
coordinates through the Penrose limit. -/
theorem normal_limit (ψ y : ℝ) (k : Four) (i : Fin 4) :
    Tendsto (fun e : ℝ=>scaled Real.sin e y*k i) (𝓝 0) (𝓝 (y*k i)) := by
  have H := (scaled_cont Real.sin Real.differentiableAt_sin y).tendsto
  have h : scaled Real.sin 0 y=y := by
    simp [scaled,Real.deriv_sin]
  rw [h] at H
  exact H.mul tendsto_const_nhds

#print axioms actual_normal_coordinates
#print axioms actual_boundary_patch
#print axioms normal_limit
end AdS5CFT4.Perturbative.GiantOpen
