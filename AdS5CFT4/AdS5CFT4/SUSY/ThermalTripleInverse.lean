import AdS5CFT4.SUSY.ThermalTripleFourier
/-! Genuine inverse of the ordered (phase-sensitive) thermal three-point
spectral measure. Every exact pair of transition frequencies is extracted
by the same rectangular two-time Cesàro average. Equal-gap degeneracy is
retained; no individual triple matrix element or positive measure is
asserted. A fixed-frequency fiber can be unsmeared by an exact known
Boltzmann factor, without claiming unsmeared whole trace convergence. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open Real Complex Filter Set MeasureTheory intervalIntegral
open scoped Topology
open AdS5CFT4.SUSY.ThermalLehmann (atomAverage actual_atom_limit atomAverage_norm)

def selected(d:Data)(ν μ:ℝ)(p:Triple):ℂ:=
  if gap1 d p=ν ∧ gap2 d p=μ then weight d p else 0

lemma actual_cell_limit(d:Data)(ν μ:ℝ)(p:Triple):
    Tendsto (averageCell d ν μ p) atTop (𝓝 (selected d ν μ p)):=by
  have E:=((actual_atom_limit (gap1 d p-ν)).const_mul (weight d p)).mul
    (actual_atom_limit (gap2 d p-μ))
  have W:weight d p*(if gap1 d p-ν=0 then 1 else 0)*
      (if gap2 d p-μ=0 then 1 else 0)=selected d ν μ p:=by
    unfold selected
    by_cases G:gap1 d p=ν <;> by_cases H:gap2 d p=μ <;> simp [G,H,sub_eq_zero]
  change Tendsto (averageCell d ν μ p) atTop _ at E
  rwa [W] at E

lemma average_bound(d:Data)(ν μ T:ℝ)(p:Triple)(hT:0<T):‖averageCell d ν μ p T‖≤‖weight d p‖:=by
  unfold averageCell
  simp only [norm_mul]
  calc
    _≤‖weight d p‖*‖atomAverage (gap1 d p-ν) T‖:=
      mul_le_of_le_one_right (by positivity) (atomAverage_norm _ hT)
    _≤_:=mul_le_of_le_one_right (norm_nonneg _) (atomAverage_norm _ hT)

theorem actual_double_frequency_limit(d:Data)(ν μ:ℝ):
    Tendsto (doubleAverage d ν μ) atTop (𝓝 (∑'p,selected d ν μ p)):=by
  have E:=tendsto_tsum_of_dominated_convergence (actual_weight_abs_summable d)
    (fun p=>actual_cell_limit d ν μ p)
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
        intro p;exact average_bound d ν μ T p hT)
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (actual_double_average d ν μ T hT).symm

def Fiber(d:Data)(ν μ:ℝ):Type:={p:Triple//gap1 d p=ν ∧ gap2 d p=μ}

def spectralWeight(d:Data)(ν μ:ℝ):ℂ:=∑'p:Fiber d ν μ,weight d p.val

theorem actual_double_frequency_weight(d:Data)(ν μ:ℝ):
    Tendsto (doubleAverage d ν μ) atTop (𝓝 (spectralWeight d ν μ)):=by
  have H:=actual_double_frequency_limit d ν μ
  have E:spectralWeight d ν μ=∑'p,selected d ν μ p:=by
    unfold spectralWeight selected
    change (∑'p:({p:Triple|gap1 d p=ν ∧ gap2 d p=μ}:Set Triple),weight d p.val)=_
    exact (tsum_subtype {p:Triple|gap1 d p=ν ∧ gap2 d p=μ} (weight d)).trans
      (tsum_congr fun p=>by simp [Set.indicator])
  rwa [←E] at H

def rawWeight(d:Data)(p:Triple):ℂ:=(Real.exp (-d.beta*d.energy p.1):ℂ)*cycle d.A d.B d.C p/(partition d:ℂ)

lemma actual_raw_fiber_factor(d:Data)(ν μ:ℝ)(p:Fiber d ν μ):
    rawWeight d p.val=(Real.exp ((d.beta/3)*(2*ν+μ)):ℂ)*weight d p.val:=by
  unfold rawWeight
  rw [actual_weight_read]
  have J:d.energy p.val.2.1=d.energy p.val.1+ν:=by
    have E:=p.property.1
    dsimp [gap1] at E
    linarith
  have K:d.energy p.val.2.2=d.energy p.val.1+ν+μ:=by
    have E:=p.property.2
    dsimp [gap2] at E
    linarith
  have X:Real.exp ((d.beta/3)*(2*ν+μ))*
      Real.exp (-(d.beta/3)*(d.energy p.val.1+d.energy p.val.2.1+d.energy p.val.2.2))=
      Real.exp (-d.beta*d.energy p.val.1):=by
    rw [←Real.exp_add,J,K]
    congr 1;ring
  rw [←mul_div_assoc,←mul_assoc,←Complex.ofReal_mul,X]

def rawSpectralWeight(d:Data)(ν μ:ℝ):ℂ:=∑'p:Fiber d ν μ,rawWeight d p.val

theorem actual_raw_fiber_absolute(d:Data)(ν μ:ℝ):
    Summable (fun p:Fiber d ν μ=>‖rawWeight d p.val‖):=by
  simp_rw [actual_raw_fiber_factor d ν μ,norm_mul]
  exact ((actual_weight_abs_summable d).subtype _).mul_left _

theorem actual_raw_fiber_read(d:Data)(ν μ:ℝ):
    rawSpectralWeight d ν μ=(Real.exp ((d.beta/3)*(2*ν+μ)):ℂ)*spectralWeight d ν μ:=by
  unfold rawSpectralWeight spectralWeight
  simp_rw [actual_raw_fiber_factor d ν μ,tsum_mul_left]

theorem actual_raw_double_inverse(d:Data)(ν μ:ℝ):
    Tendsto (fun T=>(Real.exp ((d.beta/3)*(2*ν+μ)):ℂ)*doubleAverage d ν μ T)
      atTop (𝓝 (rawSpectralWeight d ν μ)):=by
  rw [actual_raw_fiber_read]
  exact (actual_double_frequency_weight d ν μ).const_mul _

#print axioms actual_double_frequency_weight
#print axioms actual_raw_fiber_absolute
#print axioms actual_raw_double_inverse
end AdS5CFT4.SUSY.ThermalTriple
