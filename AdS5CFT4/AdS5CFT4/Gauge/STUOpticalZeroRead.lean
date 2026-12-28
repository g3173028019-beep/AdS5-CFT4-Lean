import AdS5CFT4.Gauge.STUOpticalZeroReference
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter Matrix Finset AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators
set_option maxHeartbeats 400000

def zeroRead(Q:Charge)(j:CVec)(i:Fin 3):ℂ:= -(sqrt (Q i):ℂ)*overlapC Q j

theorem opt_static_seed(P:STUOptical.Params)(j:CVec):STUOptical.seed P 0 j=j:=by
  unfold STUOptical.seed
  rw [(STUOptical.Volterra.center (STUOptical.input P)).2.2,Ring.inverse_one]
  rfl
theorem opt_static_W(P:STUOptical.Params)(j:CVec)(u:ℝ):STUOptical.Wv P 0 j u=j∧STUOptical.Wd P 0 j u=0:=by
  constructor
  · funext i
    unfold STUOptical.Wv STUOptical.Y
    rw [(STUOptical.Volterra.center (STUOptical.input P)).1]
    simp [BulkSound.extn]
  · funext i
    unfold STUOptical.Wd
    rw [(STUOptical.Volterra.center (STUOptical.input P)).1]
    simp [BulkSound.extn]
theorem opt_static_fields(P:STUOptical.Params)(j:CVec)(u:ℝ):
    STUOptical.rawA P 0 j u=STUOptical.cs P u *ᵥ j∧STUOptical.rawD P 0 j u=STUOptical.cd P u *ᵥ j:=by
  unfold STUOptical.rawA STUOptical.rawD
  rw [(opt_static_W P j u).1,(opt_static_W P j u).2,Matrix.mulVec_zero,add_zero]
  exact ⟨rfl,rfl⟩
theorem opt_zero_raw_momentum(P:STUOptical.Params)(j:CVec){u:ℝ}(hu:0<u)(i:Fin 3):
    efMomentum P.Q P.h 0 (zeroOldMode P j).a (zeroOldMode P j).da u i=
      (STUOptical.b P i:ℂ)*overlapC P.Q j*((STUOptical.G P 1*u^4/STUOptical.G P u-1:ℝ):ℂ):=by
  change (K P.Q P.h u i:ℂ)*STUOptical.rawD P 0 (STUOptical.seed P 0 j) u i-0*(α P.Q P.h u i:ℂ)*STUOptical.rawA P 0 (STUOptical.seed P 0 j) u i=_
  rw [opt_static_seed,(opt_static_fields P j u).2]
  simp only [zero_mul,sub_zero]
  unfold STUOptical.cd STUOptical.cmat Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  have C (l:Fin 3):(K P.Q P.h u i:ℂ)*(STUOptical.SD P u i l:ℂ)=((STUOptical.b P i*STUOptical.b P l*(STUOptical.G P 1*u^4/STUOptical.G P u-1):ℝ):ℂ):=by
    exact_mod_cast STUOptical.KSD P hu i l
  simp_rw [←mul_assoc,C]
  unfold overlapC STUOptical.b
  simp only [Fin.sum_univ_three]
  push_cast;ring

theorem actual_zero_static_data(P:STUOptical.Params)(j:CVec):
    ∃D:OpticalUVData (allCanonical (zeroOldIngoing P j) P.hp P.qp P.temp),D.src=j∧D.resp=zeroRead P.Q j:=by
  let m:=zeroOldMode P j
  let U:=zeroOldIngoing P j
  obtain ⟨D⟩:=actual_optical_uv_data (allCanonical U P.hp P.qp P.temp) P.hp P.qp P.temp
  refine ⟨D,?_,?_⟩
  · funext i
    have H:IsUnit (STUOptical.Volterra.source (STUOptical.input P) 0):=by rw [(STUOptical.Volterra.center (STUOptical.input P)).2.2];exact isUnit_one
    have A0:m.a 0 i=j i:=STUOptical.actual_source P H j i
    have A:Tendsto (fun u=>m.a u i) (𝓝[>] (0:ℝ)) (𝓝 (j i)):=by
      rw [←A0]
      exact (STUOptical.rawA_cont P 0 (STUOptical.seed P 0 j) i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have L:=optical_actual_ef_source (ingoingEF U P.hp P.qp P.temp) P.hp P.qp P.temp D i
    change Tendsto (fun u=>m.a u i) _ _ at L
    exact tendsto_nhds_unique L A
  · funext i
    have G0:STUOptical.G P 0=1:=by unfold STUOptical.G STUTensor.g;simp
    have Gc:Tendsto (STUOptical.G P) (𝓝[>] (0:ℝ)) (𝓝 1):=by rw [←G0];exact (STUOptical.Gcont P).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have X:Tendsto (fun u:ℝ=>u) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    have Y:=(((X.pow 4).const_mul (STUOptical.G P 1)).div Gc one_ne_zero).sub_const 1
    simp only [zero_pow (by decide:4≠0),mul_zero,zero_div,zero_sub] at Y
    have Z:Tendsto (fun u:ℝ=>((STUOptical.G P 1*u^4/STUOptical.G P u-1:ℝ):ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (-1:ℂ)):=by
      simpa only [Complex.ofReal_neg,Complex.ofReal_one,Function.comp_def,Pi.div_apply] using Complex.continuous_ofReal.continuousAt.tendsto.comp Y
    have R:=Z.const_mul ((STUOptical.b P i:ℂ)*overlapC P.Q j)
    have E0:(STUOptical.b P i:ℂ)*overlapC P.Q j*(-1)=zeroRead P.Q j i:=by unfold zeroRead STUOptical.b;ring
    rw [E0] at R
    have J:Tendsto (fun u=>(allCanonical U P.hp P.qp P.temp).J u i) (𝓝[>] (0:ℝ)) (𝓝 (zeroRead P.Q j i)):=by
      apply R.congr'
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u hu
      have H:efMomentum P.Q P.h 0 (ingoingEF U P.hp P.qp P.temp).a (ingoingEF U P.hp P.qp P.temp).da u i=(U.state u).2 i:=opt_momentum_read P.hp P.qp P.temp hu 0 (U.state u) i
      have E:(allCanonical U P.hp P.qp P.temp).J u i=efMomentum P.Q P.h 0 m.a m.da u i:=by
        change multiplier P.Q P.h 0 u*efMomentum P.Q P.h 0 (ingoingEF U P.hp P.qp P.temp).a (ingoingEF U P.hp P.qp P.temp).da u i=_
        rw [H]
        change multiplier P.Q P.h 0 u*efMomentum P.Q P.h 0 m.a m.da u i=_
        simp [multiplier]
      exact (E.trans (opt_zero_raw_momentum P j hu.1 i)).symm
    have F:=D.momentumLimit i
    simp only [zero_pow (by decide:2≠0),zero_mul,smul_zero,sub_zero] at F
    exact tendsto_nhds_unique F J
#print axioms opt_zero_raw_momentum
#print axioms actual_zero_static_data
end AdS5CFT4.Gauge.STUOpticalAll
