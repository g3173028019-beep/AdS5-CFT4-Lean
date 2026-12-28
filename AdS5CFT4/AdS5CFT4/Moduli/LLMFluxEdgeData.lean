import AdS5CFT4.Moduli.LLMDiskConvolution
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Edge-uniform control and true height derivatives for the circular
LLM fields. These estimates also handle the endpoint terms of the
RR two-form potential, where the angular gauge connection itself
diverges. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open Real Set Filter
open scoped Topology
def dyZ(a r y:ℝ):ℝ:=2*y*a^2*(y^2-r^2+a^2)/(disc a r y)^3
def slope(a r y:ℝ):ℝ:=y*dyZ a r y
theorem height_jet {a y:ℝ}(ha:0<a)(hy:0<y)(r:ℝ):
    HasDerivAt (diskZ a r) (dyZ a r y) y:=by
  have s:HasDerivAt (fun z:ℝ↦z^2) (2*y) y:=by convert (hasDerivAt_id y).fun_pow 2 using 1 <;>norm_num
  have b:HasDerivAt (B a r) (2*y) y:=by convert ((s.const_add (r^2)).sub_const (a^2)) using 1 <;> rfl
  have q:HasDerivAt (fun z↦(B a r z)^2+4*z^2*a^2) (4*y*B a r y+8*y*a^2) y:=by
    apply ((b.fun_pow 2).fun_add ((s.const_mul 4).mul_const (a^2))).congr_deriv;norm_num;ring
  have d:=disc_pos ha hy r
  have sq:=(discriminant hy a r).2
  have dt:HasDerivAt (disc a r) ((4*y*B a r y+8*y*a^2)/(2*disc a r y)) y:=q.sqrt (by rw [←sq];positivity)
  apply (b.div (dt.const_mul 2) (by positivity)).congr_deriv
  unfold dyZ;norm_num;field_simp;ring_nf;rw [sq];unfold B;ring
theorem slope_bound {a y:ℝ}(ha:0<a)(hy:0<y)(r:ℝ):|slope a r y|≤1/2:=by
  have dp:=disc_pos ha hy r
  have sq:=(discriminant hy a r).2
  have bound:|y^2-r^2+a^2|≤disc a r y:=by
    apply le_of_sq_le_sq _ dp.le
    rw [sq_abs,sq];unfold B;nlinarith only [mul_nonneg (sq_nonneg r) (sq_nonneg y)]
  have low:4*y^2*a^2≤(disc a r y)^2:=by rw [sq];linarith [sq_nonneg (B a r y)]
  unfold slope dyZ;rw [abs_mul,abs_of_pos hy,abs_div,abs_mul,abs_of_pos (by positivity:0<2*y*a^2),abs_of_pos (by positivity:0<(disc a r y)^3)]
  calc
    _≤y*(2*y*a^2*disc a r y/(disc a r y)^3):=by gcongr
    _=2*y^2*a^2/(disc a r y)^2:=by field_simp <;> ring
    _≤1/2:=by field_simp;linarith
theorem slope_off {a r:ℝ}(ha:0<a)(hr:0≤r)(neq:r≠a):
    Tendsto (slope a r) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun y↦y*diskV a r y) (𝓝[>] 0) (𝓝 0):=by
  have n:r^2≠a^2:=fun e↦neq ((sq_eq_sq₀ hr ha.le).mp e)
  have d:disc a r 0≠0:=by simp [disc,B,Real.sqrt_sq_eq_abs,sub_ne_zero.mpr n]
  have dc:Continuous (disc a r):=by unfold disc B;fun_prop
  have s:ContinuousAt (slope a r) 0:=by unfold slope dyZ;fun_prop (disch:=exact pow_ne_zero _ d)
  have v:ContinuousAt (fun y↦y*diskV a r y) 0:=by unfold diskV A;fun_prop (disch:=exact d)
  exact ⟨by simpa [slope] using s.tendsto.mono_left nhdsWithin_le_nhds,
         by simpa using v.tendsto.mono_left nhdsWithin_le_nhds⟩
theorem on_edge {a:ℝ}(ha:0<a):
    Tendsto (diskZ a a) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y↦y*diskV a a y) (𝓝[>] 0) (𝓝 (a/2)) :=by
  have vals{y:ℝ}(hy:0<y):
      diskZ a a y=y/(2*sqrt (y^2+4*a^2)) ∧
      y*diskV a a y=((2*a^2+y^2)/sqrt (y^2+4*a^2)-y)/2:=by
    have bz:B a a y=y^2:=by unfold B;ring
    have az:A a a y=2*a^2+y^2:=by unfold A;ring
    have ss:0<sqrt (y^2+4*a^2):=by positivity
    have dd:disc a a y=y*sqrt (y^2+4*a^2):=by
      unfold disc;rw [bz,show (y^2)^2+4*y^2*a^2=y^2*(y^2+4*a^2) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hy.le]
    rw [diskZ,diskV,bz,az,dd];constructor <;>field_simp <;>ring
  have c0:0<sqrt ((0:ℝ)^2+4*a^2):=by positivity
  have s0:sqrt ((0:ℝ)^2+4*a^2)=2*a:=by rw [show (0:ℝ)^2+4*a^2=(2*a)^2 by ring,sqrt_sq (by positivity)]
  have cz:ContinuousAt (fun y:ℝ↦y/(2*sqrt (y^2+4*a^2))) 0:=by fun_prop (disch:=positivity)
  have cv:ContinuousAt (fun y:ℝ↦((2*a^2+y^2)/sqrt (y^2+4*a^2)-y)/2) 0:=by fun_prop (disch:=positivity)
  constructor
  · have h:Tendsto (fun y:ℝ↦y/(2*sqrt (y^2+4*a^2))) (𝓝[>] 0) (𝓝 0):=by simpa using cz.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (vals hy).1.symm
  · have eq:((2*a^2+(0:ℝ)^2)/sqrt ((0:ℝ)^2+4*a^2)-0)/2=a/2:=by rw [s0];field_simp;ring
    rw [←eq];apply (cv.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (vals hy).2.symm
#print axioms height_jet
#print axioms slope_bound
#print axioms on_edge
end AdS5CFT4.Moduli.LLM.Flux
