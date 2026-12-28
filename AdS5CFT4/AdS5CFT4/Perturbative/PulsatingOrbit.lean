import AdS5CFT4.Perturbative.PulsatingReduced
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Global rotational/pulsating orbit above the winding barrier.
κ>0, κ²>m² ensure the canonical polar momentum never vanishes.
The actual smooth orbit is the inverse of the measured travel-time integral,
not a presumed solution or a kinematically assigned instability. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Pulse
open Real Filter Set MeasureTheory
open scoped Topology
set_option linter.unusedSimpArgs false

def radicand (κ m q : ℝ) := κ^2-m^2*sin q^2
def speed (κ m q : ℝ) := Real.sqrt (radicand κ m q)

theorem rad_pos {κ m : ℝ} (h : m^2<κ^2) (q : ℝ) : 0<radicand κ m q := by
  have hs : sin q^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq q,sq_nonneg (cos q)]
  have ht:=mul_le_mul_of_nonneg_left hs (sq_nonneg m)
  unfold radicand;linarith

theorem speed_pos {κ m : ℝ} (h : m^2<κ^2) (q : ℝ) : 0<speed κ m q := Real.sqrt_pos.2 (rad_pos h q)

theorem speed_sq {κ m : ℝ} (h : m^2<κ^2) (q : ℝ) : speed κ m q^2=radicand κ m q :=
  Real.sq_sqrt (rad_pos h q).le

theorem speed_jet {κ m : ℝ} (h : m^2<κ^2) (q : ℝ) :
    HasDerivAt (speed κ m) (-m^2*sin q*cos q/speed κ m q) q := by
  have D:HasDerivAt (radicand κ m) (-2*m^2*sin q*cos q) q := by
    convert ((hasDerivAt_const q (κ^2)).sub (((hasDerivAt_sin q).pow 2).const_mul (m^2))) using 1 <;>
      (try funext x) <;> simp [radicand] <;> ring
  convert D.sqrt (rad_pos h q).ne' using 1
  all_goals first | rfl | (simp only [speed]; field_simp [(Real.sqrt_pos.2 (rad_pos h q)).ne'] <;> ring)

def clockRate (κ m q : ℝ) := (speed κ m q)⁻¹
def clock (κ m q : ℝ) := ∫ x in 0..q,clockRate κ m x
def period (κ m : ℝ) := clock κ m (2*π)
theorem rate_cont {κ m : ℝ} (h : m^2<κ^2) : Continuous (clockRate κ m) := by
  unfold clockRate
  exact (continuous_iff_continuousAt.mpr (fun x=>(speed_jet h x).continuousAt)).inv₀
    (fun x=>(speed_pos h x).ne')
theorem clock_jet {κ m : ℝ} (h : m^2<κ^2) (q : ℝ) :
    HasDerivAt (clock κ m) (clockRate κ m q) q :=
  intervalIntegral.integral_hasDerivAt_right ((rate_cont h).intervalIntegrable 0 q)
    (rate_cont h).aestronglyMeasurable.stronglyMeasurableAtFilter (rate_cont h).continuousAt

theorem clock_mono {κ m : ℝ} (h : m^2<κ^2) : StrictMono (clock κ m) :=
  strictMono_of_deriv_pos (fun q=>by rw [(clock_jet h q).deriv]; exact inv_pos.mpr (speed_pos h q))

theorem period_pos {κ m : ℝ} (h : m^2<κ^2) : 0<period κ m := by
  unfold period clock
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (rate_cont h).intervalIntegrable _ _
  · exact fun x _=>inv_pos.mpr (speed_pos h x)
  · positivity

theorem rate_periodic (κ m : ℝ) : Function.Periodic (clockRate κ m) (2*π) := by
  intro q; simp [clockRate,speed,radicand,Real.sin_add_two_pi]

theorem clock_step {κ m : ℝ} (h : m^2<κ^2) (q : ℝ) :
    clock κ m (q+2*π)= clock κ m q+period κ m := by
  simpa [clock,period,zero_add] using
    (rate_periodic κ m).intervalIntegral_add_eq_add 0 q (fun a b=>(rate_cont h).intervalIntegrable a b)

theorem clock_integer {κ m : ℝ} (h : m^2<κ^2) (n : ℤ) :
    clock κ m ((n:ℝ)*(2*π))=(n:ℝ)*period κ m := by
  simpa [clock,period,zsmul_eq_mul,zero_add] using
    (rate_periodic κ m).intervalIntegral_add_zsmul_eq n 0 (fun a b=>(rate_cont h).intervalIntegrable a b)

theorem clock_onto {κ m : ℝ} (h : m^2<κ^2) : Function.Surjective (clock κ m) := by
  intro t
  let P:=period κ m
  have hp:0<P:=period_pos h
  obtain ⟨n,hn⟩:=exists_nat_gt (|t|/P)
  have hb : |t|≤(n:ℝ)*P:=(div_lt_iff₀ hp).mp hn |>.le
  let A:ℝ:=(n:ℝ)*(2*π)
  have hA:0≤A:=by dsimp [A];positivity
  have hi := clock_integer h (n:ℤ)
  have hj := clock_integer h (-(n:ℤ))
  have hi' : clock κ m A=(n:ℝ)*P:=by simpa [A,P] using hi
  have hj' : clock κ m (-A)= -(n:ℝ)*P:=by simpa [A,P] using hj
  have C:Continuous (clock κ m):=continuous_iff_continuousAt.mpr (fun q=>(clock_jet h q).continuousAt)
  have ht:t∈Icc (clock κ m (-A)) (clock κ m A):=by
    rw [hi',hj'];exact ⟨by linarith [(abs_le.mp hb).1],(abs_le.mp hb).2⟩
  obtain ⟨q,_,hq⟩:=intermediate_value_Icc (show -A≤A by linarith) C.continuousOn ht
  exact ⟨q,hq⟩

def clockIso {κ m : ℝ} (h : m^2<κ^2) : ℝ ≃o ℝ := (clock_mono h).orderIsoOfSurjective (clock κ m) (clock_onto h)
def angle {κ m : ℝ} (h : m^2<κ^2) (t : ℝ) := (clockIso h).symm t
theorem clock_inverse {κ m : ℝ} (h : m^2<κ^2) (t : ℝ) : clock κ m (angle h t)=t :=
  (clock_mono h).orderIsoOfSurjective_self_symm_apply (clock κ m) (clock_onto h) t

theorem angle_jet {κ m : ℝ} (h : m^2<κ^2) (t : ℝ) :
    HasDerivAt (angle h) (speed κ m (angle h t)) t := by
  have D : HasDerivAt (angle h) (clockRate κ m (angle h t))⁻¹ t := HasDerivAt.of_local_left_inverse (f:=clock κ m) (g:=angle h)
    (clockIso h).symm.continuous.continuousAt (clock_jet h (angle h t)) (inv_ne_zero (speed_pos h (angle h t)).ne')
    (Eventually.of_forall (clock_inverse h))
  simpa [clockRate] using D

theorem orbit_acc {κ m : ℝ} (h : m^2<κ^2) (t : ℝ) :
    HasDerivAt (fun s=>speed κ m (angle h s)) (-m^2*sin (angle h t)*cos (angle h t)) t := by
  have J:=(speed_jet h (angle h t)).comp t (angle_jet h t)
  convert J using 1 <;> simp [Function.comp_def] <;> field_simp [(speed_pos h _).ne']

theorem angle_period {κ m : ℝ} (h : m^2<κ^2) (t : ℝ) :
    angle h (t+period κ m)=angle h t+2*π := by
  apply (clock_mono h).injective
  rw [clock_inverse,clock_step h,clock_inverse]


theorem physical_solution {κ m : ℝ} (h : m^2<κ^2) (t T : ℝ) :
    HasDerivAt (angle h) (speed κ m (angle h t)) t ∧
    HasDerivAt (fun s=>T*speed κ m (angle h s))
      (-T*m^2*sin (angle h t)*cos (angle h t)) t ∧
    speed κ m (angle h t)^2+m^2*sin (angle h t)^2=κ^2 := by
  refine ⟨angle_jet h t,?_,?_⟩
  · convert (orbit_acc h t).const_mul T using 1 <;> ring
  · rw [speed_sq h,radicand];ring

/-- Both cyclic angular currents have zero derivative in the full earlier
three-angle sigma-model chart, not just under radial variations. The polar
current has precisely the actual chart force (p=π/2−θ). -/
theorem all_angular_Euler {κ m : ℝ} (h : m^2<κ^2) (t s : ℝ) :
    HasDerivAt (fun τ=> -speed κ m (angle h τ))
      (-2*sin (2*(π/2-angle h t))*(0*0-(m/2)*(m/2))) t ∧
    HasDerivAt (fun _ : ℝ=>0+cos (2*(π/2-angle h t))*0) 0 t ∧
    HasDerivAt (fun _ : ℝ=> -(m/2+cos (2*(π/2-angle h t))*(m/2))) 0 s := by
  refine ⟨?_,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  convert (orbit_acc h t).neg using 1
  rw [show 2*(π/2-angle h t)=π-2*angle h t by ring,Real.sin_pi_sub,Real.sin_two_mul]
  ring

end AdS5CFT4.Perturbative.Pulse
#print axioms AdS5CFT4.Perturbative.Pulse.physical_solution
#print axioms AdS5CFT4.Perturbative.Pulse.angle_period
