import AdS5CFT4.Moduli.D3MagneticOpenSpectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.LHopital

/-! Common physical Abel regulator of shifted oscillator frequencies.
A complex bosonic pair has positive half energies of n+ν,n+1−ν;
an NS fermionic pair has negative half energies of n+1/2±ν.
Before taking any limit, the exact ordinary convergent sums combine.
Their finite difference is computed by literal derivative jets. -/
noncomputable section
namespace AdS5CFT4.Moduli.OpenMagnetic
open Real Filter Set
open scoped Topology

def towerNum(a q:ℝ):ℝ:=q^a*(a+(1-a)*q)
def tower(a q:ℝ):ℝ:=towerNum a q/(1-q)^2

theorem actual_tower_sum(a:ℝ){q:ℝ}(qp:0<q)(q1:q<1):
    HasSum (fun n:ℕ=>((n:ℝ)+a)*q^((n:ℝ)+a)) (tower a q):=by
  have C:‖q‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos qp] using q1
  have J:=((hasSum_coe_mul_geometric_of_norm_lt_one C).add
    ((hasSum_geometric_of_lt_one qp.le q1).mul_left a)).mul_right (q^a)
  convert J using 1
  · funext n
    rw [Real.rpow_add qp,Real.rpow_natCast]
    ring
  · unfold tower towerNum
    field_simp [(sub_pos.mpr q1).ne']
    ring

def towerD(a q:ℝ):ℝ:=a*q^(a-1)*(a+(1-a)*q)+(1-a)*q^a
def towerDD(a q:ℝ):ℝ:=a*(a-1)*q^(a-2)*(a+(1-a)*q)+2*a*(1-a)*q^(a-1)

theorem tower_num_jet(a:ℝ){q:ℝ}(qp:0<q):HasDerivAt (towerNum a) (towerD a q) q:=by
  have A:HasDerivAt (fun q=>q^a) (a*q^(a-1)) q:=Real.hasDerivAt_rpow_const (Or.inl qp.ne')
  have B:HasDerivAt (fun q=>a+(1-a)*q) (1-a) q:=by
    simpa using ((hasDerivAt_id q).const_mul (1-a)).const_add a
  apply (A.mul B).congr_deriv
  unfold towerD
  ring

theorem tower_second_jet(a:ℝ){q:ℝ}(qp:0<q):HasDerivAt (towerD a) (towerDD a q) q:=by
  have A:HasDerivAt (fun q=>q^(a-1)) ((a-1)*q^((a-1)-1)) q:=Real.hasDerivAt_rpow_const (Or.inl qp.ne')
  have B:HasDerivAt (fun q=>a+(1-a)*q) (1-a) q:=by
    simpa using ((hasDerivAt_id q).const_mul (1-a)).const_add a
  have C:HasDerivAt (fun q=>q^a) (a*q^(a-1)) q:=Real.hasDerivAt_rpow_const (Or.inl qp.ne')
  apply (((A.const_mul a).mul B).add (C.const_mul (1-a))).congr_deriv
  unfold towerDD
  rw [show a-1-1=a-2 by ring]
  ring

def pairNum(ν q:ℝ):ℝ:=(towerNum ν q+towerNum (1-ν) q-
    towerNum (1/2+ν) q-towerNum (1/2-ν) q)/2
def pairD(ν q:ℝ):ℝ:=(towerD ν q+towerD (1-ν) q-
    towerD (1/2+ν) q-towerD (1/2-ν) q)/2
def pairDD(ν q:ℝ):ℝ:=(towerDD ν q+towerDD (1-ν) q-
    towerDD (1/2+ν) q-towerDD (1/2-ν) q)/2
def pairReg(ν q:ℝ):ℝ:=(tower ν q+tower (1-ν) q-
    tower (1/2+ν) q-tower (1/2-ν) q)/2

theorem pair_reg_eq(ν q:ℝ):pairReg ν q=pairNum ν q/(1-q)^2:=by
  unfold pairReg tower pairNum
  ring

theorem pair_jet(ν:ℝ){q:ℝ}(qp:0<q):HasDerivAt (pairNum ν) (pairD ν q) q:=
  ((((tower_num_jet ν qp).add (tower_num_jet (1-ν) qp)).sub
    (tower_num_jet (1/2+ν) qp)).sub (tower_num_jet (1/2-ν) qp)).div_const 2

theorem pair_D_jet(ν:ℝ){q:ℝ}(qp:0<q):HasDerivAt (pairD ν) (pairDD ν q) q:=
  ((((tower_second_jet ν qp).add (tower_second_jet (1-ν) qp)).sub
    (tower_second_jet (1/2+ν) qp)).sub (tower_second_jet (1/2-ν) qp)).div_const 2

theorem pairNum_one(ν:ℝ):pairNum ν 1=0:=by simp [pairNum,towerNum]
theorem pairD_one(ν:ℝ):pairD ν 1=0:=by simp [pairD,towerD]
theorem pairDD_one(ν:ℝ):pairDD ν 1=ν-1/4:=by simp [pairDD,towerDD];ring

theorem pairDD_cont(ν:ℝ):ContinuousAt (pairDD ν) 1:=by
  unfold pairDD towerDD
  fun_prop (disch:=norm_num)

theorem actual_pair_zero_point(ν:ℝ):
    Tendsto (pairReg ν) (𝓝[<]1) (𝓝 (ν/2-1/8)):=by
  have P:Tendsto (pairD ν) (𝓝[<]1) (𝓝 0):=by
    simpa [pairD_one] using (pair_D_jet ν (by norm_num:0<(1:ℝ))).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have N:Tendsto (pairNum ν) (𝓝[<]1) (𝓝 0):=by
    simpa [pairNum_one] using (pair_jet ν (by norm_num:0<(1:ℝ))).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have C:Tendsto (fun q:ℝ=> -2*(1-q)) (𝓝[<]1) (𝓝 0):=by
    have H:ContinuousAt (fun q:ℝ=> -2*(1-q)) 1:=by fun_prop
    simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have D:Tendsto (fun q:ℝ=>(1-q)^2) (𝓝[<]1) (𝓝 0):=by
    have H:ContinuousAt (fun q:ℝ=>(1-q)^2) 1:=by fun_prop
    simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have B:Tendsto (fun q=>pairD ν q/(-2*(1-q))) (𝓝[<]1) (𝓝 (ν/2-1/8)):=by
    apply HasDerivAt.lhopital_zero_nhdsLT (f':=pairDD ν) (g':=fun _=>2)
    · filter_upwards [Ioo_mem_nhdsLT (show 0<(1:ℝ) by norm_num)] with q hq
      exact pair_D_jet ν hq.1
    · filter_upwards with q
      apply (((hasDerivAt_id q).const_sub 1).const_mul (-2)).congr_deriv
      norm_num
    · filter_upwards;norm_num
    · exact P
    · exact C
    · have H:=((pairDD_cont ν).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).div_const 2
      rw [pairDD_one,show (ν-1/4)/2=ν/2-1/8 by ring] at H
      exact H
  have L:Tendsto (fun q=>pairNum ν q/(1-q)^2) (𝓝[<]1) (𝓝 (ν/2-1/8)):=by
    apply HasDerivAt.lhopital_zero_nhdsLT (f':=pairD ν) (g':=fun q=>-2*(1-q))
    · filter_upwards [Ioo_mem_nhdsLT (show 0<(1:ℝ) by norm_num)] with q hq
      exact pair_jet ν hq.1
    · filter_upwards with q
      apply ((hasDerivAt_id q).const_sub 1).pow 2 |>.congr_deriv
      norm_num
    · filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ))] with q hq
      exact mul_ne_zero (by norm_num) (sub_pos.mpr hq).ne'
    · exact N
    · exact D
    · exact B
  exact L.congr (fun q=>(pair_reg_eq ν q).symm)

def NSReg(ν q:ℝ):ℝ:=pairReg ν q+3*pairReg 0 q
theorem true_NS_zero_point(ν:ℝ):
    Tendsto (NSReg ν) (𝓝[<]1) (𝓝 (-1/2+ν/2)):=by
  have L:=(actual_pair_zero_point ν).add ((actual_pair_zero_point 0).const_mul 3)
  rw [show ν/2-1/8+3*(0/2-1/8)= -1/2+ν/2 by ring] at L
  exact L

#print axioms actual_tower_sum
#print axioms actual_pair_zero_point
#print axioms true_NS_zero_point
end AdS5CFT4.Moduli.OpenMagnetic
