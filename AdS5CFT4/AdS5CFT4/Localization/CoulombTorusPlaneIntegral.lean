import AdS5CFT4.Localization.CoulombTorusKernelJets
import AdS5CFT4.Localization.CircleImageKernel
/-! Actual zero Fourier mode precursor: integrate the rank-four
p=7 image kernel over the two unwrapped physical flat directions.
Reuse the established true one-dimensional integral recurrence;
derive the exact two-dimensional factor π/(6a^6) rather than
quoting a polar/Gamma transform. The full oblique-cell unfolding
is a separate step. -/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.CoulombTorus
open CircleImageKernel

theorem unit_seven:(∫x:ℝ,unit 7 x)=231*π/1024:=by
  have H1:=integral_recurrence (show 1≤(1:ℝ) by norm_num)
  have H2:=integral_recurrence (show 1≤(2:ℝ) by norm_num)
  have H3:=integral_recurrence (show 1≤(3:ℝ) by norm_num)
  have H4:=integral_recurrence (show 1≤(4:ℝ) by norm_num)
  have H5:=integral_recurrence (show 1≤(5:ℝ) by norm_num)
  have H6:=integral_recurrence (show 1≤(6:ℝ) by norm_num)
  norm_num at H1 H2 H3 H4 H5 H6
  rw [H6,H5,H4,H3,H2,H1,integer_base]
  ring

theorem unit_thirteen_half:(∫x:ℝ,unit (13/2) x)=512/693:=by
  have H3:=integral_recurrence (show 1≤(3/2:ℝ) by norm_num)
  have H5:=integral_recurrence (show 1≤(5/2:ℝ) by norm_num)
  have H7:=integral_recurrence (show 1≤(7/2:ℝ) by norm_num)
  have H9:=integral_recurrence (show 1≤(9/2:ℝ) by norm_num)
  have H11:=integral_recurrence (show 1≤(11/2:ℝ) by norm_num)
  have E3:(3/2:ℝ)+1=5/2:=by norm_num
  have E5:(5/2:ℝ)+1=7/2:=by norm_num
  have E7:(7/2:ℝ)+1=9/2:=by norm_num
  have E9:(9/2:ℝ)+1=11/2:=by norm_num
  have E11:(11/2:ℝ)+1=13/2:=by norm_num
  rw [E3] at H3;rw [E5] at H5;rw [E7] at H7;rw [E9] at H9;rw [E11] at H11
  rw [H11,H9,H7,H5,H3,half_base]
  norm_num

def planeKernel(a:ℝ)(q:ℝ×ℝ):ℝ:=1/(a+q.1^2+q.2^2)^7

theorem plane_slice{a:ℝ}(A:0 < a)(y:ℝ):
    (fun x:ℝ=>planeKernel a (y,x))=kernel 7 (sqrt (a+y^2)):=by
  ext x
  unfold planeKernel kernel
  have P:0≤a+y^2:=by positivity
  rw [sq_sqrt P,show (-7:ℝ)= -(7:ℕ) by norm_num,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div]

theorem plane_slice_integral{a:ℝ}(A:0 < a)(y:ℝ):
    (∫x:ℝ,planeKernel a (y,x))=(231*π/1024)*kernel (13/2) (sqrt a) y:=by
  rw [plane_slice A y,kernel_integral 7 (by positivity),unit_seven]
  unfold kernel
  rw [sq_sqrt A.le,sqrt_eq_rpow,←Real.rpow_mul (by positivity :0≤a+y^2)]
  norm_num
  ring

theorem plane_cont{a:ℝ}(A:0 < a):Continuous (planeKernel a):=by
  have C:Continuous (fun q:ℝ×ℝ=> (a+q.1^2+q.2^2)^7):=by fun_prop
  have N:∀q:ℝ×ℝ,(a+q.1^2+q.2^2)^7≠0:=fun q=>pow_ne_zero 7 (show 0 < a+q.1^2+q.2^2 by positivity).ne'
  exact (continuous_const : Continuous (fun _:ℝ×ℝ=>(1:ℝ))).div C N

theorem plane_integrable{a:ℝ}(A:0 < a):Integrable (planeKernel a):=by
  rw [Measure.volume_eq_prod]
  apply (integrable_prod_iff (plane_cont A).aestronglyMeasurable).2
  constructor
  · apply Filter.Eventually.of_forall
    intro y
    rw [plane_slice A y]
    exact kernel_integrable (by norm_num) (by positivity)
  · have H:Integrable (fun y:ℝ=>(231*π/1024)*kernel (13/2) (sqrt a) y):=
      (kernel_integrable (by norm_num) (sqrt_pos.mpr A)).const_mul _
    refine H.congr (Filter.Eventually.of_forall (fun y=>?_))
    have E:(∫x:ℝ,‖planeKernel a (y,x)‖)=∫x:ℝ,planeKernel a (y,x):=by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change ‖planeKernel a (y,x)‖=planeKernel a (y,x)
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold planeKernel;positivity)]
    change (231*π/1024)*kernel (13/2) (sqrt a) y=∫x:ℝ,‖planeKernel a (y,x)‖
    rw [E,plane_slice_integral A]

theorem actual_plane{a:ℝ}(A:0 < a):
    (∫q:ℝ×ℝ,planeKernel a q)=π/(6*a^6):=by
  have H:=plane_integrable A
  rw [Measure.volume_eq_prod] at H ⊢
  rw [integral_prod _ H]
  simp_rw [plane_slice_integral A]
  rw [integral_const_mul,kernel_integral (13/2) (sqrt_pos.mpr A),unit_thirteen_half,
    sqrt_eq_rpow,←Real.rpow_mul A.le]
  norm_num
  ring

#print axioms plane_integrable
#print axioms actual_plane
end AdS5CFT4.Localization.CoulombTorus
