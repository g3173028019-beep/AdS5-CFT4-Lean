import AdS5CFT4.Perturbative.ThermalScalarGaussian
/-! # Ground-form energy sandwich for the true leading curved radial operator

The exact curved term is positive. Actual admissible Gaussian test
function and actual flat completing-square lower bound give 4k ≤ inf E(k)
≤ 4k+6 for *all* k>0. Define the first variational onset of nonnegative
mass; squeeze it between explicit algebraic roots. This is not an
assumption about the existence/shape of an exact curved normal mode.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalScalar
open Real Set

def bottom (k : ℝ) : ℝ := sInf (Set.range (rayleigh k))

theorem rayleigh_nn (k : ℝ) (f : RadialCore) : 0≤rayleigh k f := by
  unfold rayleigh
  exact div_nonneg (add_nonneg (add_nonneg (kinetic_nn f) (curved_nn f))
    (mul_nonneg (sq_nonneg k) (potential_nn f))) f.massP.le

theorem spectrum_nonempty (k : ℝ) : (Set.range (rayleigh k)).Nonempty :=
  ⟨_,⟨gaussCore (by norm_num : (0:ℝ)<1),rfl⟩⟩

theorem spectrum_bdd (k : ℝ) : BddBelow (Set.range (rayleigh k)) := by
  refine ⟨0,?_⟩
  rintro r ⟨f,rfl⟩
  exact rayleigh_nn k f

theorem bottom_le (k : ℝ) (f : RadialCore) : bottom k≤rayleigh k f :=
  csInf_le (spectrum_bdd k) ⟨f,rfl⟩

theorem actual_ground_bounds {k : ℝ} (hk : 0<k) :
    4*k≤bottom k ∧ bottom k≤4*k+6 := by
  constructor
  · apply le_csInf (spectrum_nonempty k)
    rintro _ ⟨f,rfl⟩
    exact actual_curved_lower k f
  · rw [←actual_gaussian_rayleigh hk]
    exact bottom_le k (gaussCore hk)

def upperRoot (l : ℝ) := sqrt (4+2/l^2)-2
def lowerRoot (l : ℝ) := sqrt (2/l^2-2)-2

theorem upper_pos {l : ℝ} (hl : 0<l) : 0<upperRoot l := by
  unfold upperRoot
  apply sub_pos.mpr
  exact (Real.lt_sqrt (by norm_num : 0≤(2:ℝ))).mpr (by linarith [div_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos hl)])

theorem lower_mass_gt {l : ℝ} (hl : 0<l) (h1 : l<1/2) : 4<2/l^2-2 := by
  have L : l^2<1/4 := by nlinarith [sq_nonneg (1/2-l),mul_pos hl (sub_pos.mpr h1)]
  have H : 6<2/l^2 := (lt_div_iff₀ (sq_pos_of_pos hl)).mpr (by linarith)
  linarith

theorem lower_pos {l : ℝ} (hl : 0<l) (h1 : l<1/2) : 0<lowerRoot l := by
  unfold lowerRoot
  apply sub_pos.mpr
  exact (Real.lt_sqrt (by norm_num : 0≤(2:ℝ))).mpr (by linarith [lower_mass_gt hl h1])

theorem upper_eq {l : ℝ} (hl : 0<l) : upperRoot l^2+4*upperRoot l=2/l^2 := by
  unfold upperRoot
  nlinarith only [sq_sqrt (show 0≤4+2/l^2 by positivity)]

theorem lower_eq {l : ℝ} (hl : 0<l) (h1 : l<1/2) : lowerRoot l^2+4*lowerRoot l+6=2/l^2 := by
  unfold lowerRoot
  nlinarith only [sq_sqrt (show 0≤2/l^2-2 by linarith [lower_mass_gt hl h1])]

def nonnegativeSet (l : ℝ) : Set ℝ :=
  {k | 0<k ∧ 2/l^2≤k^2+bottom k}

def threshold (l : ℝ) : ℝ := sInf (nonnegativeSet l)

/-- Upper root is physically nonnegative and the lower root is a
rigorous lower bound of the first variational onset. -/
theorem upper_mem {l : ℝ} (hl : 0<l) : upperRoot l∈nonnegativeSet l := by
  refine ⟨upper_pos hl,?_⟩
  have H := (actual_ground_bounds (upper_pos hl)).1
  linarith only [H,upper_eq hl]

theorem lower_bound_all {l : ℝ} (hl : 0<l) (h1 : l<1/2) {k : ℝ}
    (hk : k∈nonnegativeSet l) : lowerRoot l≤k := by
  change 0<k ∧ 2/l^2≤k^2+bottom k at hk
  have H := (actual_ground_bounds hk.1).2
  by_contra bad
  have h : k<lowerRoot l := lt_of_not_ge bad
  have P : k^2<(lowerRoot l)^2 := pow_lt_pow_left₀ h hk.1.le (by decide)
  linarith only [P,h,hk.2,H,lower_eq hl h1]

theorem threshold_bounds {l : ℝ} (hl : 0<l) (h1 : l<1/2) :
    lowerRoot l≤threshold l ∧ threshold l≤upperRoot l := by
  have N : (nonnegativeSet l).Nonempty := ⟨upperRoot l,upper_mem hl⟩
  constructor
  · exact le_csInf N (fun k hk=>lower_bound_all hl h1 hk)
  · exact csInf_le ⟨lowerRoot l,fun k hk=>lower_bound_all hl h1 hk⟩ (upper_mem hl)

theorem threshold_pos {l : ℝ} (hl : 0<l) (h1 : l<1/2) : 0<threshold l :=
  (lower_pos hl h1).trans_le (threshold_bounds hl h1).1

#print axioms actual_ground_bounds
#print axioms threshold_bounds
end AdS5CFT4.Perturbative.ThermalScalar
