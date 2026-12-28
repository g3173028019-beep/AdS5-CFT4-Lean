import AdS5CFT4.Perturbative.ThermalScalarGroundBounds
import Mathlib.Topology.Order.IntermediateValue
/-! # Existence and uniqueness of the actual variational zero
Continuity of the curved radial form infimum follows from monotonicity
and a quantitative multiplicative comparison at positive frequency.
Thus the first onset is an actual unique zero of the variational mass
defect for sufficiently small string length, without assuming attainment
by a normalizable eigenfunction in a larger Sobolev domain.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalScalar
open Real Set Filter
open scoped Topology

theorem bottom_nn (k : ℝ) : 0≤bottom k := by
  apply le_csInf (spectrum_nonempty k)
  rintro _ ⟨f,rfl⟩
  exact rayleigh_nn k f

theorem rayleigh_mono {j k : ℝ} (hj : 0≤j) (hjk : j≤k) (f : RadialCore) :
    rayleigh j f≤rayleigh k f := by
  unfold rayleigh
  apply div_le_div_of_nonneg_right _ f.massP.le
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj hjk _) (potential_nn f))

theorem bottom_mono {j k : ℝ} (hj : 0≤j) (hjk : j≤k) : bottom j≤bottom k := by
  apply le_csInf (spectrum_nonempty k)
  rintro _ ⟨f,rfl⟩
  exact (bottom_le j f).trans (rayleigh_mono hj hjk f)

theorem rayleigh_scale {j k : ℝ} (hj : 0<j) (hjk : j≤k) (f : RadialCore) :
    rayleigh k f≤(k/j)^2*rayleigh j f := by
  unfold rayleigh
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ f.massP.le
  have A : 1≤(k/j)^2 := one_le_pow₀ ((one_le_div hj).mpr hjk)
  have K := mul_le_mul_of_nonneg_right A (add_nonneg (kinetic_nn f) (curved_nn f))
  have P : (k/j)^2*(j^2*potential f)=k^2*potential f := by field_simp [hj.ne'] <;> ring
  rw [mul_add,P]
  simpa only [one_mul] using add_le_add K (le_refl (k^2*potential f))

theorem bottom_scale {j k : ℝ} (hj : 0<j) (hjk : j≤k) :
    bottom k≤(k/j)^2*bottom j := by
  have C : 0<(k/j)^2 := pow_pos (div_pos (hj.trans_le hjk) hj) _
  rw [mul_comm ((k/j)^2)]
  apply (div_le_iff₀ C).mp
  apply le_csInf (spectrum_nonempty j)
  rintro _ ⟨f,rfl⟩
  exact (div_le_iff₀ C).mpr ((bottom_le k f).trans (by simpa only [mul_comm ((k/j)^2)] using rayleigh_scale hj hjk f))

theorem bottom_sandwich {j k : ℝ} (hj : 0<j) (hk : 0<k) :
    min 1 ((k/j)^2)*bottom j≤bottom k ∧
      bottom k≤max 1 ((k/j)^2)*bottom j := by
  by_cases h : j≤k
  · constructor
    · have E : min 1 ((k/j)^2)*bottom j≤bottom j := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 ((k/j)^2)) (bottom_nn j)
      exact E.trans (bottom_mono hj.le h)
    · exact (bottom_scale hj h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (bottom_nn j))
  · have H : k≤j := le_of_not_ge h
    have P := mul_le_mul_of_nonneg_left (bottom_scale hk H) (sq_nonneg (k/j))
    have E : (k/j)^2*((j/k)^2*bottom k)=bottom k := by field_simp [hj.ne',hk.ne'] <;>ring
    rw [E] at P
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (bottom_nn j)).trans P
    · exact (bottom_mono hk.le H).trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 ((k/j)^2)) (bottom_nn j))

theorem bottom_continuousAt {j : ℝ} (hj : 0<j) : ContinuousAt bottom j := by
  let L (k : ℝ) := min 1 ((k/j)^2)*bottom j
  let U (k : ℝ) := max 1 ((k/j)^2)*bottom j
  have CL : Continuous L := by unfold L;fun_prop
  have CU : Continuous U := by unfold U;fun_prop
  have EL : L j=bottom j := by simp [L,hj.ne']
  have EU : U j=bottom j := by simp [U,hj.ne']
  have TL := CL.continuousAt (x:=j)
  have TU := CU.continuousAt (x:=j)
  change Tendsto L (𝓝 j) (𝓝 (L j)) at TL
  change Tendsto U (𝓝 j) (𝓝 (U j)) at TU
  rw [EL] at TL
  rw [EU] at TU
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' TL TU
  · filter_upwards [Ioi_mem_nhds hj] with k hk
    exact (bottom_sandwich hj hk).1
  · filter_upwards [Ioi_mem_nhds hj] with k hk
    exact (bottom_sandwich hj hk).2

def defect (l k : ℝ) := k^2+bottom k-2/l^2

theorem defect_strict {l j k : ℝ} (hj : 0<j) (h : j<k) :
    defect l j<defect l k := by
  unfold defect
  linarith [pow_lt_pow_left₀ h hj.le (by decide : (2:ℕ)≠0),bottom_mono hj.le h.le]

theorem threshold_zero {l : ℝ} (hl : 0<l) (h1 : l<1/2) :
    defect l (threshold l)=0 := by
  have L := lower_pos hl h1
  have U := upper_pos hl
  have B := threshold_bounds hl h1
  have LU := B.1.trans B.2
  have C : ContinuousOn (defect l) (Icc (lowerRoot l) (upperRoot l)) := by
    intro k hk
    have kp := L.trans_le hk.1
    have H : ContinuousAt (defect l) k := ((continuous_id.pow 2).continuousAt.add (bottom_continuousAt kp)).sub continuousAt_const
    exact H.continuousWithinAt
  have LC : defect l (lowerRoot l)≤0 := by
    unfold defect
    linarith [(actual_ground_bounds L).2,lower_eq hl h1]
  have UC : 0≤defect l (upperRoot l) := by
    unfold defect
    linarith [(actual_ground_bounds U).1,upper_eq hl]
  obtain ⟨k,hk,E⟩ := intermediate_value_Icc LU C ⟨LC,UC⟩
  have kp := L.trans_le hk.1
  have N : k∈nonnegativeSet l := by
    refine ⟨kp,?_⟩
    unfold defect at E
    linarith
  have NE : (nonnegativeSet l).Nonempty := ⟨k,N⟩
  have BB : BddBelow (nonnegativeSet l) := by
    refine ⟨0,?_⟩
    intro j hj
    change 0<j ∧ 2/l^2≤j^2+bottom j at hj
    exact hj.1.le
  have H : threshold l=k := by
    apply le_antisymm (csInf_le BB N)
    apply le_csInf NE
    intro j hj
    change 0<j ∧ 2/l^2≤j^2+bottom j at hj
    by_contra hn
    have Z := defect_strict (l:=l) hj.1 (lt_of_not_ge hn)
    unfold defect at E Z
    linarith only [Z,hj.2,E]
  rw [H,E]

theorem unique_variational_zero {l : ℝ} (hl : 0<l) (h1 : l<1/2)
    {k : ℝ} (hk : 0<k) :
    defect l k=0↔k=threshold l := by
  constructor
  · intro E
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have Z := defect_strict (l:=l) hk h
      rw [E,threshold_zero hl h1] at Z
      exact (lt_irrefl _ Z)
    · have Z := defect_strict (l:=l) (threshold_pos hl h1) h
      rw [E,threshold_zero hl h1] at Z
      exact (lt_irrefl _ Z)
  · intro E
    rwa [E,threshold_zero hl h1]

#print axioms bottom_continuousAt
#print axioms threshold_zero
#print axioms unique_variational_zero
end AdS5CFT4.Perturbative.ThermalScalar
