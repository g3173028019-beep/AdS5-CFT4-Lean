import AdS5CFT4.Gauge.ThermalGravitinoPolarization
import AdS5CFT4.Gauge.ThermalDilatinoUV
/-! Actual original static transverse RS mode, not just the known
spin-1/2 coefficient. Each literal vector-spinor component has
its true ordinary derivative; all original RS rows including
time/radial vanish. The independent spin-frame boost acts in
the (t,r) plane and leaves the two physical transverse vector
indices unchanged. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalGravitino
open Matrix Complex Filter Finset AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix gamma)
open ThermalDilatino (mass ψ dψ actual_spinor_jet actual_original_static regularSpinor regular_horizon)
open AdS5CFT4.Moduli.Black (lapse lapseD)
open scoped Topology BigOperators

def physicalMode(L H r:ℝ)(w:V):VectorSpin:=polar (ψ L H r w)
def radialModeD(L H r:ℝ)(w:V):VectorSpin:=polar (dψ L H r w)
theorem actual_mode_jet {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(w:V)(a:Ix)(j:Spin):
    HasDerivAt (fun t=>physicalMode L H t w a j) (radialModeD L H r w a j) r:=by
  unfold physicalMode radialModeD polar
  split_ifs
  · exact actual_spinor_jet hl hh hr w j
  · unfold Matrix.mulVec dotProduct
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(actual_spinor_jet hl hh hr w i).const_mul (P j i))
  · exact hasDerivAt_const _ _
theorem physical_static_RS {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(w:V)
    (hw:gamma 0*ᵥw=w)(a:Ix):
    originalRS (mass L:ℂ) a (physicalMode L H r w)
      (physicalJet L (lapse L H r) r (lapseD L H r)
        (fourierJet 0 0 (physicalMode L H r w)
          (fun b j=>deriv (fun t=>physicalMode L H t w b j) r)) (physicalMode L H r w))=0:=by
  have E:(fun b j=>deriv (fun t=>physicalMode L H t w b j) r)=radialModeD L H r w:=by
    funext b j;exact (actual_mode_jet hl hh hr w b j).deriv
  have P:=polar_selected (ψ L H r w)
  have D:=polar_selected (dψ L H r w)
  rw [E]
  unfold physicalMode radialModeD
  rw [true_original_transverse _ _ _ _ _ _ _ P D]
  have F:=ThermalDilatino.exterior_positive hl hh hr
  have Z:(fun j=>deriv (fun t=>ψ L H t w j) r)=dψ L H r w:=by
    funext j;exact (actual_spinor_jet hl hh hr w j).deriv
  have Y:=actual_original_static hl hh hr w hw
  rw [Z] at Y
  rw [polar_radial hl F (hh.trans hr),Y]
  simp [polar]

lemma P_spinBoost(t:ℂ):ThermalDilatino.boost t*P=P*ThermalDilatino.boost t:=by
  have H:ThermalDilatino.B*P=P*ThermalDilatino.B:=by
    unfold ThermalDilatino.B
    rw [mul_assoc,P_time,←mul_assoc,P_radial,mul_assoc]
  unfold ThermalDilatino.boost ThermalDilatino.bp ThermalDilatino.bm
  simp only [add_mul,sub_mul,mul_add,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,H]
def vectorBoost (A B C D:ℂ)(a b:Ix):ℂ:=
    if a=0 then if b=0 then A else if b=4 then B else 0
    else if a=4 then if b=0 then C else if b=4 then D else 0
    else if a=b then 1 else 0
theorem boost_no_transverse_mix(A B C D:ℂ)(v:V)(a:Ix):
    (∑b:Ix,vectorBoost A B C D a b • polar v b)=polar v a:=by
  fin_cases a <;>simp [Fin.sum_univ_five,vectorBoost,polar]

def physicalRegular(L H r:ℝ)(w:V):VectorSpin:=polar (regularSpinor L H r w)
theorem actual_spin_regular_binding(L H r:ℝ)(w:V)(a:Ix):
    ThermalDilatino.boost (ThermalDilatino.fourth (lapse L H r):ℂ)*ᵥphysicalMode L H r w a=
        physicalRegular L H r w a:=by
  unfold physicalMode physicalRegular polar regularSpinor
  split_ifs
  · rfl
  · rw [Matrix.mulVec_mulVec,P_spinBoost,←Matrix.mulVec_mulVec]
  · simp

theorem actual_regular_vector(L H r:ℝ)(w:V)(A B C D:ℂ)(a:Ix):
    (∑b:Ix,vectorBoost A B C D a b •
      (ThermalDilatino.boost (ThermalDilatino.fourth (lapse L H r):ℂ)*ᵥphysicalMode L H r w b))=
      physicalRegular L H r w a:=by
  simp_rw [actual_spin_regular_binding]
  exact boost_no_transverse_mix _ _ _ _ _ _

theorem regular_vector_horizon {L H:ℝ}(hl:0<L)(hh:0<H)(w:V)
    (hw:gamma 0*ᵥw=w)(a:Ix)(j:Spin):
    Tendsto (fun r=>physicalRegular L H r w a j) (𝓝[>] H)
      (𝓝 (polar (fun i=>((ThermalDilatino.outer L H*(3*L/(4*H)):ℝ):ℂ)*
        (w i-ThermalDilatino.timeFlip w i)+(ThermalDilatino.outer L H:ℂ)*
          (w i+ThermalDilatino.timeFlip w i)) a j)):=by
  unfold physicalRegular polar
  split_ifs
  · exact regular_horizon hl hh w hw j
  · unfold Matrix.mulVec dotProduct
    exact tendsto_finsetSum _ (fun i _=>(regular_horizon hl hh w hw i).const_mul (P j i))
  · exact tendsto_const_nhds
#print axioms actual_mode_jet
#print axioms physical_static_RS
#print axioms actual_regular_vector
#print axioms regular_vector_horizon
end AdS5CFT4.Gauge.ThermalGravitino
