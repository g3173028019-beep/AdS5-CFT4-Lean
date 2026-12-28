import AdS5CFT4.Gauge.BulkSoundEFProfileTransform
import AdS5CFT4.Gauge.BulkSoundMetricMode
/-! Apply the generic actual regular EF profile transform to the
independently verified acoustic Evans master. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex Real Filter Set
open scoped Topology
def efMaster(c q:ℂ)(r:ℝ):ℂ:=transformProfile (c*q) (regMode c q) r
def efMasterD(c q:ℂ)(r:ℝ):ℂ:=transformProfileD (c*q) (regMode c q) (regModeD c q) r

theorem actual_EF_master_jet {r:ℝ}(rp:0<r)(c q:ℂ):
    HasDerivAt (efMaster c q) (efMasterD c q r) r:=
  actual_transform_jet rp (c*q) (reg_diff c q (1/r^2))

theorem actual_EF_master_D_cont(c q:ℂ):ContinuousAt (efMasterD c q) 1:=by
  have R:ContinuousAt (regMode c q) (1:ℝ):=(reg_diff c q 1).continuousAt
  have Q:Continuous (normalY c q):=continuous_iff_continuousAt.mpr (fun t=>(y_der c q t).continuousAt)
  have D:Continuous (regModeD c q):=by
    unfold regModeD
    exact ((continuous_const.mul continuous_ofReal).mul Q).add
      ((continuous_ofReal.pow 2).mul (ext_cont _))
  exact actual_transform_D_cont (c*q) R D.continuousAt

theorem true_master_pullback {r:ℝ}(rp:1<r)(c q:ℂ):
    efMaster c q r=
      4*Complex.exp (-I*(c*q)*(efClock (1/r):ℂ))*metricMode c q (1/r^2):=by
  have hx:1/r∈Ioo (0:ℝ) 1:=⟨one_div_pos.mpr (by linarith),(div_lt_one (by linarith)).mpr rp⟩
  have P:=actual_ingoing_EF_phase hx (c*q)
  rw [show (1/r)^2=1/r^2 by ring] at P
  unfold efMaster transformProfile metricMode
  rw [←P]
  ring

theorem actual_EF_master_horizon(c q:ℂ):efMaster c q 1=4*regularPhase (c*q) 1:=by
  simp [efMaster,transformProfile,(physical_endpoints c q).2.1]

theorem actual_EF_matching_C1 {c q:ℂ}(hn:(recoverMatrix 1 (sPar c q) (pPar q)).det≠0)
    {R:ℝ}(rp:1<R){Y:ℝ→V}
    (matchODE:∀r∈Ioc (1:ℝ) R,
      HasDerivAt Y (slope r (sPar c q) (pPar q) (efMasterD c q r) (Y r)) r):
    ∃ Y1:V,Tendsto Y (𝓝[>] 1) (𝓝 Y1)∧
      Tendsto (fun r=>deriv Y r) (𝓝[>] 1)
        (𝓝 (slope 1 (sPar c q) (pPar q) (efMasterD c q 1) Y1))∧
      HasDerivWithinAt (fun r=>if r=1 then Y1 else Y r)
        (slope 1 (sPar c q) (pPar q) (efMasterD c q 1) Y1) (Ici 1) 1:=
  actual_recover_C1_limit hn ((actual_EF_master_D_cont c q).tendsto.mono_left nhdsWithin_le_nhds) rp matchODE

#print axioms actual_EF_master_jet
#print axioms true_master_pullback
#print axioms actual_EF_matching_C1
end AdS5CFT4.Gauge.BulkSound.EF
