import AdS5CFT4.Perturbative.KonishiSOvResonantAtom

/-! Genuine convergent side of the first-resonance asymptotic atom.
The full real-axis radial integral and scaling are proved for
ε≤0; no assertion of ordinary convergence of the charge sum at ε=0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open MeasureTheory Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def radialAtom(ε h u:ℝ):ℝ:=(radialSq h u)^(ε-1)
def radialMass(ε h:ℝ):ℝ:=∫u:ℝ,radialAtom ε h u

theorem radialAtom_nonneg(ε h u:ℝ):0≤radialAtom ε h u:=by unfold radialAtom radialSq;positivity
theorem radialAtom_cont(ε:ℝ){h:ℝ}(H:0<h):Continuous (radialAtom ε h):=by
  unfold radialAtom
  exact Continuous.rpow_const (by unfold radialSq;fun_prop) (fun u=>Or.inl (radial_pos H u).ne')

theorem base_radial_bound{ε:ℝ}(E:ε≤0)(u:ℝ):
    radialAtom ε 1 u≤1/(1+u^2):=by
  have R:1≤radialSq 1 u:=by unfold radialSq;norm_num;positivity
  unfold radialAtom
  have H:=Real.rpow_le_rpow_of_exponent_le R (show ε-1≤-1 by linarith)
  simpa [Real.rpow_neg_one,radialSq,add_comm,one_div] using H

theorem base_radial_L1{ε:ℝ}(E:ε≤0):Integrable (radialAtom ε 1):=by
  apply lorentz_mass_L1.mono' (radialAtom_cont ε (by norm_num:0<(1:ℝ))).aestronglyMeasurable
  exact ae_of_all _ (fun u=>by rw [Real.norm_of_nonneg (radialAtom_nonneg _ _ _)];exact base_radial_bound E _)

theorem radial_scale{h:ℝ}(H:0<h)(ε u:ℝ):
    radialAtom ε h u=h^(2*ε-2)*radialAtom ε 1 (h⁻¹*u):=by
  unfold radialAtom
  have T:radialSq h u=h^2*radialSq 1 (h⁻¹*u):=by unfold radialSq;field_simp [H.ne'] <;>ring
  rw [T,Real.mul_rpow (sq_nonneg h) (by unfold radialSq;positivity),
    ←Real.rpow_natCast,←Real.rpow_mul H.le]
  congr 2
  push_cast;ring

theorem radialAtom_L1{ε h:ℝ}(E:ε≤0)(H:0<h):Integrable (radialAtom ε h):=by
  change Integrable (fun u:ℝ=>radialAtom ε h u)
  simp_rw [radial_scale H]
  exact ((base_radial_L1 E).comp_mul_left' (inv_ne_zero H.ne')).const_mul _

theorem radial_mass_scale{h:ℝ}(H:0<h)(ε:ℝ):
    radialMass ε h=h^(2*ε-1)*radialMass ε 1:=by
  unfold radialMass
  simp_rw [radial_scale H]
  rw [integral_const_mul,Measure.integral_comp_mul_left (radialAtom ε 1) h⁻¹,
    inv_inv,abs_of_pos H,smul_eq_mul]
  rw [show 2*ε-1=(2*ε-2)+1 by ring,Real.rpow_add H,Real.rpow_one]
  ring

theorem radialBase_zero:radialMass 0 1=π:=by
  have H:=MagnonRep.Mirror.positive_period (Konishi.actual_moments (h:=1) (by norm_num)).1
    (fun u=>by unfold Konishi.moment;positivity)
  have E:(∫u:ℝ,Konishi.moment 1 1 u)=π:=by
    have J:2*π≠0:=by positivity
    apply (div_left_inj₀ J).mp
    rw [H.2]
    field_simp [Real.pi_ne_zero]
  unfold radialMass
  convert E using 1
  congr 1
  funext u
  simp [radialAtom,radialSq,Konishi.moment,Real.rpow_neg_one,one_div]

theorem radialBase_limit:
    Tendsto (fun ε:ℝ=>radialMass ε 1) (𝓝[<] 0) (𝓝 π):=by
  rw [←radialBase_zero]
  unfold radialMass
  apply tendsto_integral_filter_of_dominated_convergence (fun u:ℝ=>1/(1+u^2))
  · exact Eventually.of_forall (fun ε=>(radialAtom_cont ε (by norm_num:0<(1:ℝ))).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with ε E
    exact ae_of_all _ (fun u=>by rw [Real.norm_of_nonneg (radialAtom_nonneg _ _ _)];exact base_radial_bound (le_of_lt E) _)
  · exact lorentz_mass_L1
  · apply ae_of_all;intro u
    have J:Continuous (fun ε:ℝ=>radialAtom ε 1 u):=by
      unfold radialAtom
      exact continuous_const_rpow (radial_pos (by norm_num) u).ne' |>.comp (continuous_id.sub continuous_const)
    exact J.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

#print axioms radial_mass_scale
#print axioms radialBase_limit
end AdS5CFT4.Perturbative.KonishiSOv
