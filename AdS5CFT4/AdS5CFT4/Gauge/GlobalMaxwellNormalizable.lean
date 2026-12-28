import AdS5CFT4.Gauge.GlobalMaxwellScalarPotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! Actual boundary branch and finite radial Sturm norm for the
global vector and longitudinal-charge towers. At the origin the
polynomial factor tends to one; at the UV the vector potential
vanishes linearly in 1−x and the reconstructed scalar-type temporal
potential vanishes, while the charge need not vanish. For the vector
the Sturm weight is electricAngular; for the scalar charge it is
1/magneticRadial. Neither is the scalar KG measure. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalMaxwell
open Real Set Filter Polynomial MeasureTheory
open scoped Topology Polynomial
open AdS4CFT3.GlobalSpectrum (prefactor logPrefactor)
open AdS5CFT4.Moduli.GlobalKG (normalized_mode)
theorem actual_vector_profile (l n:ℕ)(x:ℝ):
    mode false l n x=x^(((l+1:ℕ):ℝ)/2)*(1-x)*(P false l n).eval x:=by
  unfold mode I
  simp only [indicialD,indicialL,Bool.false_eq_true,ite_false,prefactor]
  norm_num
theorem actual_scalar_profile (l n:ℕ)(x:ℝ):
    mode true l n x=x^(((l+2:ℕ):ℝ)/2)*(P true l n).eval x:=by
  unfold mode I
  simp [indicialD,indicialL,prefactor]
theorem actual_origin (s:Bool)(l n:ℕ):
    Tendsto (fun x=>mode s l n x/x^((indicialL s l:ℝ)/2))
      (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have C:ContinuousAt (fun x:ℝ=>(1-x)^(indicialD s/2)*(P s l n).eval x) 0:=by
    apply ContinuousAt.mul
    · exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num:(1:ℝ)-0≠0))
    · exact (P s l n).differentiable.continuous.continuousAt
  have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [sub_zero,one_rpow,one_mul,←Polynomial.coeff_zero_eq_eval_zero,P,normalized_mode] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold mode I prefactor
  have xp:0<x:=hx
  field_simp [(rpow_pos_of_pos xp _).ne']
  rfl
theorem actual_UV_vector_ratio (l n:ℕ):
    Tendsto (fun x=>mode false l n x/(1-x)) (𝓝[<] (1:ℝ)) (𝓝 ((P false l n).eval 1)):=by
  have C:ContinuousAt (fun x:ℝ=>x^(((l+1:ℕ):ℝ)/2)*(P false l n).eval x) 1:=
    (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul (P false l n).differentiable.continuous.continuousAt
  have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simp only [one_rpow,one_mul] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [actual_vector_profile]
  have hx':x<1:=hx
  field_simp [(sub_pos.mpr hx').ne']
theorem actual_UV_vector (l n:ℕ):
    Tendsto (mode false l n) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:ContinuousAt (mode false l n) 1:=by
    rw [funext (actual_vector_profile l n)]
    exact ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul
      (continuousAt_const.sub continuousAt_id)).mul (P false l n).differentiable.continuous.continuousAt
  have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simpa [actual_vector_profile] using E
theorem actual_UV_charge (l n:ℕ):
    Tendsto (mode true l n) (𝓝[<] (1:ℝ)) (𝓝 ((P true l n).eval 1)):=by
  have C:ContinuousAt (mode true l n) 1:=by
    rw [funext (actual_scalar_profile l n)]
    exact (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul (P true l n).differentiable.continuous.continuousAt
  have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simpa [actual_scalar_profile] using E
theorem actual_scalar_D_formula (l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    deriv (mode true l n) x=x^(((l+2:ℕ):ℝ)/2)*
      ((P true l n).derivative.eval x+((l+2:ℕ):ℝ)/(2*x)*(P true l n).eval x):=by
  rw [(actual_mode_first true l n xp xh).deriv]
  simp [modeD, I,A,prefactor,logPrefactor,indicialD,indicialL]
theorem actual_UV_Et {L lam:ℝ}(lp:0<L)(hp:0<lam)(l n:ℕ):
    Tendsto (Et L lam (mode true l n)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let D:=fun x:ℝ=>x^(((l+2:ℕ):ℝ)/2)*
      ((P true l n).derivative.eval x+((l+2:ℕ):ℝ)/(2*x)*(P true l n).eval x)
  have C:ContinuousAt D 1:=by
    unfold D
    apply (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul
    apply (P true l n).derivative.differentiable.continuous.continuousAt.add
    apply (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (show (2:ℝ)*1≠0 by norm_num)).mul
    exact (P true l n).differentiable.continuous.continuousAt
  have E:Tendsto (deriv (mode true l n)) (𝓝[<] (1:ℝ)) (𝓝 (D 1)):=by
    apply (C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with x hx xp
    exact (actual_scalar_D_formula l n xp hx).symm
  have J:ContinuousAt (fun x:ℝ=>2*(1-x)) 1:=by fun_prop
  have K:=((J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).mul E).div_const (lam*L)
  simp only [sub_self,mul_zero,zero_mul,zero_div] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (actual_Et lp hp hx (mode true l n)).symm

/-- The actual compact radial weights of the two selected
Sturm–Liouville equations. -/
def vectorNormDensity(L:ℝ)(l n:ℕ)(x:ℝ):ℝ:=electricAngular L x*(mode false l n x)^2
def scalarNormDensity(L:ℝ)(l n:ℕ)(x:ℝ):ℝ:=(mode true l n x)^2/magneticRadial L x

lemma square_half_pow {x:ℝ}(xp:0<x)(a:ℕ):
    (x^((a:ℝ)/2))^2=x^a:=by
  rw [pow_two,←rpow_add xp,show (a:ℝ)/2+(a:ℝ)/2=(a:ℝ) by ring,rpow_natCast]
theorem vector_norm_exact {L x:ℝ}(xp:0<x)(xh:x<1)(l n:ℕ):
    vectorNormDensity L l n x=L/2*x^(l+1)*(1-x)*((P false l n).eval x)^2:=by
  rw [vectorNormDensity,actual_vector_profile,mul_pow,mul_pow,square_half_pow xp]
  unfold electricAngular
  field_simp [(sub_pos.mpr xh).ne'] <;>ring
theorem scalar_norm_exact {L x:ℝ}(lp:0<L)(xp:0<x)(l n:ℕ):
    scalarNormDensity L l n x=x^(l+1)*((P true l n).eval x)^2/(2*L):=by
  rw [scalarNormDensity,actual_scalar_profile,mul_pow,square_half_pow xp]
  unfold magneticRadial
  rw [show l+2=l+1+1 by omega,pow_succ]
  field_simp [xp.ne',lp.ne'] <;>ring
theorem physical_finite_norm {L:ℝ}(lp:0<L)(l n:ℕ):
    IntegrableOn (vectorNormDensity L l n) (Ioo (0:ℝ) 1) ∧
    IntegrableOn (scalarNormDensity L l n) (Ioo (0:ℝ) 1):=by
  have Cv:Continuous (fun x:ℝ=>L/2*x^(l+1)*(1-x)*((P false l n).eval x)^2):=by
    exact (((continuous_const.mul (continuous_id.pow _)).mul (continuous_const.sub continuous_id)).mul
      ((P false l n).differentiable.continuous.pow 2))
  have Cs:Continuous (fun x:ℝ=>x^(l+1)*((P true l n).eval x)^2/(2*L)):=by
    exact ((continuous_id.pow _).mul ((P true l n).differentiable.continuous.pow 2)).div_const _
  exact ⟨Cv.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr_fun
      (fun x hx=>(vector_norm_exact (L:=L) hx.1 hx.2 l n).symm) measurableSet_Ioo,
    Cs.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr_fun
      (fun x hx=>(scalar_norm_exact lp hx.1 l n).symm) measurableSet_Ioo⟩
#print axioms actual_origin
#print axioms actual_UV_vector
#print axioms actual_UV_Et
#print axioms physical_finite_norm
end AdS5CFT4.Gauge.GlobalMaxwell
