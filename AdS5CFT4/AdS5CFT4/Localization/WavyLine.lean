import AdS5CFT4.Localization.WilsonDisk
import AdS5CFT4.Localization.PlanarDefect

/-! # Straight string with a wavy boundary: geometric fluctuation kernel
A circularly polarized real Fourier mode has two independent transverse
components cos (ks), sin (ks). Their squared norm is one: there is no
box-length delta function or spurious factor 1/2. We work per unit line
coordinate length. The zero mode is a translation. -/
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.WavyLine
open WilsonDisk

def point (a k s z f : ℝ) : Point := ![s,a*f*cos (k*s),a*f*sin (k*s),0,z]
def ts (a k s f : ℝ) : Point := ![1,-(a*f*k)*sin (k*s),a*f*k*cos (k*s),0,0]
def tz (a k s d : ℝ) : Point := ![0,a*d*cos (k*s),a*d*sin (k*s),0,1]

theorem tangent_s (a k s z f : ℝ) (i : Fin 5) :
    HasDerivAt (fun u ↦ point a k u z f i) (ts a k s f i) s := by
  have H := (hasDerivAt_id' s).const_mul k
  fin_cases i <;> simp [point,ts]
  · exact hasDerivAt_id _
  · convert ((Real.hasDerivAt_cos _).comp s H).const_mul (a*f) using 1 <;> first | rfl | ring
  · convert ((Real.hasDerivAt_sin _).comp s H).const_mul (a*f) using 1 <;> first | rfl | ring
  all_goals exact hasDerivAt_const _ _

theorem tangent_z (a k s : ℝ) {f : ℝ → ℝ} {z d : ℝ} (h : HasDerivAt f d z) (i : Fin 5) :
    HasDerivAt (fun u ↦ point a k s u (f u) i) (tz a k s d i) z := by
  fin_cases i <;> simp [point,tz]
  · exact hasDerivAt_const _ _
  · exact (h.const_mul a).mul_const _
  · exact (h.const_mul a).mul_const _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_id _

theorem induced_metric (a k s z f d : ℝ) :
    metric (point a k s z f) (ts a k s f) (ts a k s f) = (1+a^2*(k*f)^2)/z^2 ∧
    metric (point a k s z f) (tz a k s d) (tz a k s d) = (1+a^2*d^2)/z^2 ∧
    metric (point a k s z f) (ts a k s f) (tz a k s d) = 0 := by
  simp only [metric,point,ts,tz,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,mul_zero,mul_one,one_mul]
  constructor
  · congr 1
    linear_combination (norm := ring_nf) (a*f*k)^2*(Real.sin_sq_add_cos_sq (k*s))
  constructor
  · congr 1
    linear_combination (norm := ring_nf) (a*d)^2*(Real.sin_sq_add_cos_sq (k*s))
  · ring

/-- Exact amplitude dependence of the true induced area at a radial point. -/
def density (a k z f d : ℝ) := sqrt ((1+a^2*(k*f)^2)*(1+a^2*d^2))/z^2

theorem induced_area (a k s z f d : ℝ) :
    areaElement (point a k s z f) (ts a k s f) (tz a k s d) = density a k z f d := by
  obtain ⟨hs,hz,hm⟩ := induced_metric a k s z f d
  rw [areaElement,hs,hz,hm,zero_pow (by norm_num : 2≠0),sub_zero,div_mul_div_comm,←sq]
  rw [sqrt_div (by positivity),sqrt_sq (sq_nonneg z)]; rfl

/-- The regular decaying Jacobi profile with f(ε)=1 at the physical rim. -/
def base (k z : ℝ) := (1+k*z)*exp (-(k*z))
def radial (k ε z : ℝ) := base k z/base k ε
def radialD (k ε z : ℝ) := (-k^2*z)*exp (-(k*z))/base k ε
def radialDD (k ε z : ℝ) := (k^3*z-k^2)*exp (-(k*z))/base k ε

theorem radial_deriv (k ε z : ℝ) : HasDerivAt (radial k ε) (radialD k ε z) z := by
  have h := (hasDerivAt_id' z).const_mul k
  apply ((((h.const_add 1).fun_mul h.neg.exp).div_const (base k ε))).congr_deriv
  simp [radialD];ring

theorem radial_second (k ε z : ℝ) : HasDerivAt (radialD k ε) (radialDD k ε z) z := by
  have h := (hasDerivAt_id' z).const_mul k
  apply (((((hasDerivAt_id' z).const_mul (-k^2)).fun_mul h.neg.exp).div_const (base k ε))).congr_deriv
  simp [radialDD];ring

theorem radial_ode (k ε z : ℝ) :
    z*radialDD k ε z - 2*radialD k ε z - z*k^2*radial k ε z = 0 := by
  unfold radialDD radialD radial base;ring

theorem base_pos {k ε : ℝ} (hk : 0≤k) (he : 0≤ε) : 0<base k ε := by unfold base;positivity

theorem normalized_boundary {k ε : ℝ} (hk : 0≤k) (he : 0≤ε) :
    radial k ε ε=1 := div_self (base_pos hk he).ne'

def energy (k ε z : ℝ) := ((k*radial k ε z)^2+(radialD k ε z)^2)/z^2

/-- Canonical radial momentum times boundary displacement in the
positive quadratic fluctuation action. Its derivative is the bulk energy. -/
def flux (k ε z : ℝ) := radial k ε z*radialD k ε z/z^2

theorem flux_deriv (k ε : ℝ) {z : ℝ} (hz : 0<z) : HasDerivAt (flux k ε) (energy k ε z) z := by
  have D := (((radial_deriv k ε z).fun_mul (radial_second k ε z)).div
    ((hasDerivAt_id' z).pow 2) (pow_ne_zero _ hz.ne'))
  apply D.congr_deriv
  unfold energy
  simp only [Pi.pow_apply,id_eq]
  have de : radialDD k ε z = 2*radialD k ε z/z+k^2*radial k ε z := by
    field_simp [hz.ne']
    nlinarith only [radial_ode k ε z]
  rw [de]
  field_simp [hz.ne'] <;> ring

theorem flux_infinity {k : ℝ} (hk : 0<k) (ε : ℝ) : Tendsto (flux k ε) atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  have H := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).add (tendsto_const_nhds (x:=k))).mul (ht.pow 2)
  have K := H.const_mul (-k^2/(base k ε)^2)
  simp only [zero_add,zero_pow (by norm_num : 2≠0),mul_zero] at K
  apply K.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  simp only [Function.comp_apply, id_eq,flux,radial,radialD]
  unfold base
  field_simp [hz.ne']

theorem energy_integral {k ε : ℝ} (hk : 0<k) (he : 0<ε) :
    IntegrableOn (energy k ε) (Ioi ε) ∧
    (∫ z in Ioi ε, energy k ε z) = k^2/(ε*(1+k*ε)) := by
  have hd (z : ℝ) (hz : z∈Ici ε) := flux_deriv k ε (he.trans_le hz)
  have hp (z : ℝ) (_ : z∈Ioi ε) : 0≤energy k ε z := by unfold energy; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp (flux_infinity hk ε),?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (flux_infinity hk ε),zero_sub]
  rw [flux,normalized_boundary hk.le he.le,one_mul,radialD,base]
  field_simp [he.ne', (exp_pos (-(k*ε))).ne', (show (1+k*ε)≠0 by positivity)]

#print axioms energy_integral
end AdS5CFT4.Localization.WavyLine
