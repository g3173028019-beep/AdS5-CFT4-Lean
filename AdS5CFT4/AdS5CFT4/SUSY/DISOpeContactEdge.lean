import AdS5CFT4.SUSY.DISOpeNullJet
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
/-! Physical warning at the double-trace contact threshold. The actual
ordinary Euclidean Riesz Fourier coefficient with external Δ=2 and
0<a=2−τ/2<1 is positive after stripping the common spin phases.
As τ approaches four from below the Fourier coefficient vanishes
linearly in a. A nonzero position OPE weight need not be nonzero in a
forward dispersion moment; no distributional value is assigned at a=0. -/
noncomputable section
namespace AdS5CFT4.SUSY.DIS
open Real Set Filter
open scoped Topology

def contactRegular(a:ℝ)(n:ℕ):ℝ:=
  Real.pi^2*Real.Gamma (2-a+n)/Real.Gamma (a+1)*(1/4:ℝ)^(a-2)

lemma actual_contact_regular_read(a:ℝ)(A:0<a)(B:a<2)(n:ℕ):
    tensorOPECoeff a n/a=contactRegular a n:=by
  rw [actual_tensorOPECoeff_gamma a B]
  unfold contactRegular
  rw [Real.Gamma_add_one A.ne']
  ring

lemma actual_Gamma_cont_pos(t:ℝ)(T:0<t):ContinuousAt Real.Gamma t:=
  (Real.differentiableAt_Gamma (fun m=>by linarith [Nat.cast_nonneg (α:=ℝ) m])).continuousAt

lemma actual_contact_regular_cont(n:ℕ):ContinuousAt (contactRegular · n) 0:=by
  have A:ContinuousAt (fun a:ℝ=>2-a+(n:ℝ)) 0:=by fun_prop
  have B:ContinuousAt (fun a:ℝ=>a+1) 0:=by fun_prop
  have C:ContinuousAt (fun a:ℝ=>a-2) 0:=by fun_prop
  have D:ContinuousAt (fun a:ℝ=>Real.Gamma (2-a+n)) 0:=by
    have E:ContinuousAt Real.Gamma ((fun a:ℝ=>2-a+(n:ℝ)) 0):=by
      simpa using actual_Gamma_cont_pos (2+(n:ℝ)) (by positivity)
    exact ContinuousAt.comp' (f:=fun a:ℝ=>2-a+(n:ℝ)) E A
  have E:ContinuousAt (fun a:ℝ=>Real.Gamma (a+1)) 0:=by
    have J:ContinuousAt Real.Gamma ((fun a:ℝ=>a+1) 0):=by
      simpa using actual_Gamma_cont_pos (1:ℝ) (by norm_num)
    exact ContinuousAt.comp' (f:=fun a:ℝ=>a+1) J B
  have F:ContinuousAt (fun a:ℝ=>(1/4:ℝ)^(a-2)) 0:=
    (continuousAt_const_rpow (by norm_num : (1/4:ℝ)≠0)).comp C
  unfold contactRegular
  exact ((continuousAt_const.mul D).div E (by norm_num [Real.Gamma_one])).mul F

lemma actual_contact_regular_zero(n:ℕ):contactRegular 0 n=16*Real.pi^2*Real.Gamma (2+n):=by
  unfold contactRegular
  simp only [sub_zero,zero_add,Real.Gamma_one,div_one]
  rw [show (0-2:ℝ)= -2 by ring,rpow_neg (by norm_num : (0:ℝ)≤1/4),show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast]
  norm_num
  ring

theorem actual_tensorOPECoeff_contact_slope(n:ℕ):
    Tendsto (fun a:ℝ=>tensorOPECoeff a n/a) (𝓝[>] (0:ℝ))
      (𝓝 (16*Real.pi^2*Real.Gamma (2+n))) :=by
  have L:=(actual_contact_regular_cont n).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  rw [actual_contact_regular_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<2 by norm_num)] with a ha
  exact (actual_contact_regular_read a ha.1 ha.2 n).symm

theorem actual_tensorOPECoeff_contact_vanish(n:ℕ):
    Tendsto (tensorOPECoeff · n) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:Tendsto (fun a:ℝ=>a) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have L:=A.mul (actual_tensorOPECoeff_contact_slope n)
  rw [zero_mul] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have H:0<a:=ha
  field_simp [H.ne']

lemma actual_twist_to_contact:Tendsto (fun tau:ℝ=>2-tau/2) (𝓝[<] (4:ℝ)) (𝓝[>] (0:ℝ)):=by
  apply tendsto_inf.mpr
  constructor
  · have A:ContinuousAt (fun tau:ℝ=>2-tau/2) 4:=by fun_prop
    convert A.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (4:ℝ)≤𝓝 4) using 1 <;> norm_num
  · apply tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin] with tau ht
    change 0<2-tau/2
    linarith [show tau<4 from ht]

theorem actual_twist_four_Fourier_contact_edge(n:ℕ):
    Tendsto (fun tau:ℝ=>tensorOPECoeff (2-tau/2) n) (𝓝[<] (4:ℝ)) (𝓝 0):=
  (actual_tensorOPECoeff_contact_vanish n).comp actual_twist_to_contact

#print axioms actual_tensorOPECoeff_contact_slope
#print axioms actual_twist_four_Fourier_contact_edge
end AdS5CFT4.SUSY.DIS
