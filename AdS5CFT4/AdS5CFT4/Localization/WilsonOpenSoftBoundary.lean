import AdS5CFT4.Localization.WilsonOpenSoftRat
import AdS5CFT4.Localization.WilsonOpenBoundary
import AdS5CFT4.Localization.WilsonBoundaryPhysicalWeakFold
/-! The cubic soft physical reflection phase from the actual
finite-g circle measure, not from Taylor differentiating its
strong-coupling limit. The half-turn cancellation leaves exactly
the first even harmonic and a uniformly bounded residual. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep BoundaryDressing
open CurvatureContour (z z_cont circle_int)
open CurvatureNotebookBessel (z_half circle_shift_integral)
open SchurGas (circle circle_mass)
open CuspLaurent (char_shift)
local notation "posZero" => 𝓝[>] (0:ℝ)

def foldDisk(a:ℂ)(t:ℝ):ℂ:=z t^2*a^2/(1-z t^2*a^2)
def moment(g:ℝ):ℝ:=(∫t,z t^2*L g t ∂circle).re

lemma foldDen_bound{r:ℝ}{a:ℂ}(A:‖a‖≤r)(t:ℝ):1-r^2≤‖1-z t^2*a^2‖:=by
  have H:=norm_sub_norm_le (1:ℂ) (z t^2*a^2)
  rw [norm_one,norm_mul,norm_pow,norm_pow,z_norm,one_pow,one_mul] at H
  linarith [pow_le_pow_left₀ (norm_nonneg _) A 2]
lemma foldDen_ne{a:ℂ}(A:‖a‖<1)(t:ℝ):1-z t^2*a^2≠0:=by
  have H:=foldDen_bound (le_refl ‖a‖) t
  have U:0<1-‖a‖^2:=by nlinarith [mul_pos (sub_pos.mpr A) (show 0<1+‖a‖ by positivity)]
  exact norm_pos_iff.mp (U.trans_le H)

lemma foldDisk_source{a:ℂ}(A:‖a‖<1)(t:ℝ):
    foldDisk a t=(diskKernel a t+diskKernel a (t+1/2))/2:=by
  have U:=disk_denom_ne A le_rfl t
  have V:=disk_denom_ne A le_rfl (t+1/2)
  rw [z_half,neg_mul,sub_neg_eq_add] at V
  unfold foldDisk diskKernel
  rw [z_half,neg_mul,sub_neg_eq_add]
  field_simp [U,V,foldDen_ne A t]
  ring

lemma diskP_fold(g:ℝ){a:ℂ}(A:‖a‖<1):diskP g a=∫t,foldDisk a t*L g t ∂circle:=by
  have P:Function.Periodic (fun t=>diskKernel a t*L g t) 1:=by
    intro t
    change diskKernel a (t+1)*L g (t+1)=diskKernel a t*L g t
    unfold diskKernel z
    rw [char_shift,L_periodic]
  have U:Continuous (fun t=>z t*a):=z_cont.mul continuous_const
  have C:Continuous (fun t=>diskKernel a t*L g t):=by
    unfold diskKernel
    exact (U.div (continuous_const.sub U) (disk_denom_ne A le_rfl)).mul (L_cont g)
  have J:Integrable (fun t=>diskKernel a (t+1/2)*L g (t+1/2)) circle:=
    circle_int _ (C.comp (continuous_id.add continuous_const))
  unfold diskP
  have E(t:ℝ):foldDisk a t*L g t=(diskKernel a t*L g t+diskKernel a (t+1/2)*L g (t+1/2))/2:=by
    rw [foldDisk_source A,L_half];ring
  simp_rw [E]
  rw [integral_div,integral_add (disk_int g A) J,circle_shift_integral _ P]
  ring

def softDensity(g p t:ℝ):ℂ:=z t^2*L g t/((1-z t^2*(invPlus g p)^2)*(1-z t^2*(invMinus g p)^2))
def softInt(g p:ℝ):ℂ:=∫t,softDensity g p t ∂circle

lemma diskP_pair_exact(g p:ℝ):
    diskP g (invPlus g p)-diskP g (invMinus g p)=((invPlus g p)^2-(invMinus g p)^2)*softInt g p:=by
  let a:=invPlus g p
  let b:=invMinus g p
  have A:‖a‖<1:=(invplus_rad g p).trans_lt (rad_lt g)
  have B:‖b‖<1:=(invminus_rad g p).trans_lt (rad_lt g)
  rw [diskP_fold g A,diskP_fold g B]
  have U(x:ℂ)(X:‖x‖<1):Integrable (fun t=>foldDisk x t*L g t) circle:=by
    apply circle_int
    have C:Continuous (fun t=>z t^2*x^2):=(z_cont.pow 2).mul continuous_const
    unfold foldDisk
    exact (C.div (continuous_const.sub C) (foldDen_ne X)).mul (L_cont g)
  rw [←integral_sub (U a A) (U b B),softInt,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t=>by
    change foldDisk a t*L g t-foldDisk b t*L g t=(a^2-b^2)*softDensity g p t
    unfold foldDisk softDensity
    change _=(a^2-b^2)*(z t^2*L g t/((1-z t^2*a^2)*(1-z t^2*b^2)))
    field_simp [foldDen_ne A t,foldDen_ne B t]
    ring)

lemma boundary_soft_exact(g p:ℝ):
    boundary g p= -2*amplitude g p^2*Real.sin p*(softInt g p).re:=by
  have E:(invPlus g p)^2-(invMinus g p)^2=
      -(2*amplitude g p^2*Real.sin p:ℝ)*I:=by
    change ((amplitude g p:ℂ)*phase (-(p/2)))^2-((amplitude g p:ℂ)*phase (p/2))^2=_
    rw [mul_pow,mul_pow,phase_nat_power,phase_nat_power,show ((2:ℕ):ℝ)*(-(p/2))= -p by norm_num;ring,show ((2:ℕ):ℝ)*(p/2)=p by norm_num;ring]
    rw [Perturbative.BetheFiniteG.phase_components_real,Perturbative.BetheFiniteG.phase_components_real,Real.sin_neg,Real.cos_neg]
    push_cast;ring
  unfold boundary
  rw [diskP_pair_exact,E,Complex.mul_im,Complex.mul_re,Complex.mul_im]
  simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

lemma softDensity_meas(g p:ℝ):Measurable (softDensity g p):=by
  have C:Continuous (fun t=>1-z t^2*(invPlus g p)^2):=continuous_const.sub ((z_cont.pow 2).mul continuous_const)
  have D:Continuous (fun t=>1-z t^2*(invMinus g p)^2):=continuous_const.sub ((z_cont.pow 2).mul continuous_const)
  unfold softDensity
  exact (((z_cont.pow 2).mul (L_cont g)).measurable.div (C.mul D).measurable)

lemma softDensity_bound(g p t:ℝ):‖softDensity g p t‖≤4*π*|g|/(ratGap g)^2:=by
  have X:=foldDen_bound (invplus_rad g p) t
  have Y:=foldDen_bound (invminus_rad g p) t
  change ratGap g≤_ at X Y
  have U:ratGap g^2≤‖1-z t^2*(invPlus g p)^2‖*‖1-z t^2*(invMinus g p)^2‖:=by
    simpa only [pow_two] using mul_le_mul X Y (ratGap_pos g).le (norm_nonneg _)
  unfold softDensity
  rw [norm_div,norm_mul,norm_mul,norm_pow,z_norm,one_pow,one_mul]
  exact (div_le_div_of_nonneg_right (L_bound g t) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity [ratGap_pos g]) U)

lemma softDensity_point(g t:ℝ):Tendsto (fun p=>softDensity g p t) posZero (𝓝 (z t^2*L g t)):=by
  have D:Tendsto (fun p:ℝ=>p) posZero (𝓝 0):=nhdsWithin_le_nhds
  have A:Tendsto (invPlus g) posZero (𝓝 0):=by
    have B:Continuous (fun p:ℝ=>phase (-(p/2))):=by unfold phase;fun_prop
    have H:=((Complex.continuous_ofReal.continuousAt.tendsto.comp (amplitude_lim g)).mul (B.continuousAt.tendsto.comp D))
    change Tendsto (fun p:ℝ=>(amplitude g p:ℂ)*phase (-(p/2))) posZero (𝓝 0)
    simpa only [Complex.ofReal_zero,zero_mul,Function.comp_def] using H
  have B:Tendsto (invMinus g) posZero (𝓝 0):=by
    have C:=Complex.continuous_conj.continuousAt.tendsto.comp A
    have E:(fun p=>conj (invPlus g p))=invMinus g:=funext (fun p=>(invminus_conj g p).symm)
    change Tendsto (fun p=>conj (invPlus g p)) posZero (𝓝 (conj (0:ℂ))) at C
    rwa [E,map_zero] at C
  have X:=((A.pow 2).const_mul (z t^2)).const_sub 1
  have Y:=((B.pow 2).const_mul (z t^2)).const_sub 1
  have H:= (tendsto_const_nhds (x:=z t^2*L g t) (f:=posZero)).div (X.mul Y) (by simp)
  simp only [zero_pow (by norm_num:2≠0),mul_zero,sub_zero,mul_one,div_one] at H
  exact H

lemma softInt_limit(g:ℝ):Tendsto (softInt g) posZero (𝓝 (∫t,z t^2*L g t ∂circle)):=by
  unfold softInt
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _:ℝ=>4*π*|g|/(ratGap g)^2)
  · exact Eventually.of_forall (fun p=>(softDensity_meas g p).aestronglyMeasurable)
  · exact Eventually.of_forall (fun p=>Eventually.of_forall (softDensity_bound g p))
  · exact integrable_const _
  · exact Eventually.of_forall (softDensity_point g)

theorem actual_boundary_soft(g:ℝ):Tendsto (fun p=>boundary g p/p^3) posZero (𝓝 (-2*g^2*moment g)):=by
  have H:=(((amplitude_soft g).pow 2).mul sin_soft).const_mul (-2)
  have J:=H.mul (Complex.continuous_re.continuousAt.tendsto.comp (softInt_limit g))
  simp only [mul_one] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with p P
  rw [boundary_soft_exact]
  change -2*((amplitude g p/p)^2*(Real.sin p/p))*(softInt g p).re=_
  have P0:0<p:=P
  field_simp [ne_of_gt P0] <;>ring

#print axioms boundary_soft_exact
#print axioms actual_boundary_soft
end AdS5CFT4.Localization.WilsonOpen
