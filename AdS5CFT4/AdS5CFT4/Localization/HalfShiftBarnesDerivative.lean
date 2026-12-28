import AdS5CFT4.Localization.HalfShiftBarnesMode
/-! The actual mass-relative pole logarithm: half of the north-pole
ordered-root denominator weight, after its m=0 value is divided out.
The derivative is summed only after a uniform bound on each bounded
mass interval. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.HalfShiftBarnes
open MassKernel

def dm (j : ℕ) (d y m : ℝ) :=
  logMode j d y-(logMode j d (y+m)+logMode j d (y-m))/2
def sm (j : ℕ) (d y m : ℝ) :=
  (slopeMode j d (y-m)-slopeMode j d (y+m))/2
def km (j : ℕ) (d y m : ℝ) :=
  (mode j d (y-m)+mode j d (y+m))/2

theorem dm_first (j : ℕ) {d : ℝ} (hd:|d|≤1/2) (y m:ℝ) :
    HasDerivAt (dm j d y) (sm j d y m) m := by
  have A:HasDerivAt (fun z:ℝ ↦ y+z) 1 m := (hasDerivAt_id' m).const_add y
  have B:HasDerivAt (fun z:ℝ ↦ y-z) (-1) m := by simpa using (hasDerivAt_id' m).const_sub y
  have D:=((((log_first j hd (y+m)).comp m A).add ((log_first j hd (y-m)).comp m B)).div_const 2).const_sub (logMode j d y)
  apply D.congr_deriv
  unfold sm;ring

theorem sm_second (j : ℕ) {d : ℝ} (hd:|d|≤1/2) (y m:ℝ) :
    HasDerivAt (sm j d y) (km j d y m) m := by
  have A:HasDerivAt (fun z:ℝ ↦ y+z) 1 m := (hasDerivAt_id' m).const_add y
  have B:HasDerivAt (fun z:ℝ ↦ y-z) (-1) m := by simpa using (hasDerivAt_id' m).const_sub y
  have D:=(((log_second j hd (y-m)).comp m B).sub ((log_second j hd (y+m)).comp m A)).div_const 2
  apply D.congr_deriv
  unfold km;ring

theorem km_bound (j : ℕ) {d : ℝ} (hd:|d|≤1/2) (y : ℝ) {R:ℝ} (hr:0≤R)
    {m:ℝ} (hm:|m|≤R) : |km j d y m|≤(5+48*(|y|+R)^2)/(p j)^2 := by
  have U : |y+m|≤|y|+R := (abs_add_le _ _).trans (by linarith)
  have V : |y-m|≤|y|+R := (abs_sub _ _).trans (by linarith)
  have G : (y+m)^2≤(|y|+R)^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) U 2
  have H : (y-m)^2≤(|y|+R)^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) V 2
  unfold km
  rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
  apply (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans
  have A := (mode_bound j hd (y+m)).trans (show (5+48*(y+m)^2)/(p j)^2≤(5+48*(|y|+R)^2)/(p j)^2 by gcongr)
  have B := (mode_bound j hd (y-m)).trans (show (5+48*(y-m)^2)/(p j)^2≤(5+48*(|y|+R)^2)/(p j)^2 by gcongr)
  linarith

@[simp] theorem dm_zero (j:ℕ) (d y:ℝ) : dm j d y 0=0 := by unfold dm;ring
@[simp] theorem sm_zero (j:ℕ) (d y:ℝ) : sm j d y 0=0 := by simp [sm]

theorem sm_bound(j:ℕ){d:ℝ}(hd:|d|≤1/2)(y:ℝ){R:ℝ}(hr:0≤R)
    {m:ℝ}(hm:|m|≤R) : |sm j d y m|≤((5+48*(|y|+R)^2)*R)/(p j)^2 := by
  have T := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦(sm_second j hd y z).hasDerivWithinAt)
    (fun z hz ↦by rw [Real.norm_eq_abs];exact km_bound j hd y hr (abs_le.mpr hz))
    (show (0:ℝ)∈Icc (-R) R by constructor <;> linarith) (abs_le.mp hm)
  simp only [sm_zero,sub_zero,Real.norm_eq_abs] at T
  exact T.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0≤(5+48*(|y|+R)^2)/(p j)^2)).trans_eq (by ring))

def delta (d y m:ℝ) := ∑' j,dm j d y m
def slope (d y m:ℝ) := ∑' j,sm j d y m
def curvature (d y m:ℝ) := ∑' j,km j d y m

theorem delta_first {d:ℝ}(hd:|d|≤1/2)(y m:ℝ):
    HasDerivAt (delta d y) (slope d y m) m := by
  let R := |m|+1
  have hr:0<R:=by unfold R;positivity
  unfold delta slope
  apply hasDerivAt_tsum_of_isPreconnected (t:=Ioo (-R) R) (y₀:=0)
    ((sum_moment (by decide:1<2)).mul_left ((5+48*(|y|+R)^2)*R))
    isOpen_Ioo isPreconnected_Ioo (fun j z _ ↦dm_first j hd y z)
  · intro j z hz
    rw [Real.norm_eq_abs]
    exact (sm_bound j hd y hr.le (abs_le.mpr ⟨hz.1.le,hz.2.le⟩)).trans_eq (by ring)
  · constructor <;> linarith
  · simp
  · exact ⟨by unfold R;linarith [neg_abs_le m],by unfold R;linarith [le_abs_self m]⟩

theorem slope_second {d:ℝ}(hd:|d|≤1/2)(y m:ℝ):
    HasDerivAt (slope d y) (curvature d y m) m := by
  let R := |m|+1
  have hr:0<R:=by unfold R;positivity
  unfold slope curvature
  apply hasDerivAt_tsum_of_isPreconnected (t:=Ioo (-R) R) (y₀:=0)
    ((sum_moment (by decide:1<2)).mul_left (5+48*(|y|+R)^2))
    isOpen_Ioo isPreconnected_Ioo (fun j z _ ↦sm_second j hd y z)
  · intro j z hz
    rw [Real.norm_eq_abs]
    exact (km_bound j hd y hr.le (abs_le.mpr ⟨hz.1.le,hz.2.le⟩)).trans_eq (by ring)
  · constructor <;> linarith
  · simp
  · exact ⟨by unfold R;linarith [neg_abs_le m],by unfold R;linarith [le_abs_self m]⟩

@[simp] theorem delta_zero (d y:ℝ) : delta d y 0=0 := by simp [delta]
@[simp] theorem slope_zero (d y:ℝ) : slope d y 0=0 := by simp [slope]
theorem curvature_zero (d y:ℝ) : curvature d y 0=kernel d y := by
  unfold curvature kernel;apply tsum_congr;intro j;unfold km;simp <;> ring
theorem true_log_hessian {d:ℝ}(hd:|d|≤1/2)(y:ℝ):
    deriv (deriv (delta d y)) 0=kernel d y := by
  rw [show deriv (delta d y)=slope d y from funext (fun m ↦(delta_first hd y m).deriv),
    (slope_second hd y 0).deriv,curvature_zero]
#print axioms true_log_hessian
end AdS5CFT4.Localization.HalfShiftBarnes
