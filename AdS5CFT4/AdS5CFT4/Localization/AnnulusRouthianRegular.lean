import AdS5CFT4.Localization.AnnulusRouthianPoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A regular s derivative through both UV and turning endpoints.
Unlike the raw differentiated area, this rationalized Routhian jet
extends continuously to u=0,1 at every interior parameter s. -/
namespace AdS5CFT4.Localization.AnnulusRouthian
open Real Set Filter MeasureTheory AnnulusSaddle AnnulusLimits
open scoped Topology
noncomputable section

def AX(s u:ℝ):ℝ := sqrt (A s u)*(-s*u^2/A s u)
def BX(s u:ℝ):ℝ := sqrt (B s u)*(-s*u^2/C s u)
def denR(s u:ℝ):ℝ := s*sqrt (A s u)*(sqrt (A s u)+sqrt (B s u))
def denD(s u:ℝ):ℝ := sqrt (A s u)*(sqrt (A s u)+sqrt (B s u))+
  s*AX s u*(sqrt (A s u)+sqrt (B s u))+s*sqrt (A s u)*(AX s u+BX s u)
def rJet(s u:ℝ):ℝ :=
  (2*s*u^2*denR s u+(1-s^2)*u^2*denD s u)/(denR s u)^2

theorem den_pos {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Icc (0:ℝ) 1) : 0<denR s u := by
  have PA:=sqrt_pos.2 (Apos S U)
  unfold denR
  exact mul_pos (mul_pos S.1 PA) (add_pos_of_pos_of_nonneg PA (sqrt_nonneg _))

theorem regular_deriv {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t=>R t u) (rJet s u) s := by
  have PA:=A_closed (Ioo_subset_Icc_self S) U
  have PB:=B_closed (Ioo_subset_Icc_self S) U
  have PC:=Cpos (u:=u) (Ioo_subset_Icc_self S)
  have N:=((((hasDerivAt_id' s).pow 2).const_sub (1:ℝ)).neg).mul_const (u^2)
  have D:=((hasDerivAt_id' s).mul (sqrtA_s_log PA)).mul ((sqrtA_s_log PA).add (sqrtB_s_log PB PC))
  have DD : HasDerivAt (fun t=>denR t u) (denD s u) s := by
    convert D using 1
    · rfl
    · unfold denD AX BX
      simp only [Pi.mul_apply,Pi.add_apply,mul_one,one_mul,id_eq]
      ring
  have NN : HasDerivAt (fun t=>-(1-t^2)*u^2) (2*s*u^2) s := by
    convert N using 1 <;> simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,id_eq,neg_neg]
  convert NN.div DD (den_pos S ⟨U.1.le,U.2.le⟩).ne' using 1
  · rfl
  · unfold rJet
    ring

theorem jet_eq {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    rJet s u=RS s u := by
  rw [←(regular_deriv S U).deriv,(RS_deriv S U).deriv]

theorem jet_contOn {l h:ℝ} (L:0<l) (H:h<1) :
    ContinuousOn (fun p:ℝ×ℝ=>rJet p.1 p.2) (Icc l h ×ˢ Icc (0:ℝ) 1) := by
  let K:Set (ℝ×ℝ):=Icc l h ×ˢ Icc 0 1
  have hS (p:ℝ×ℝ) (hp:p∈K) : p.1∈Ioo (0:ℝ) 1 := ⟨L.trans_le hp.1.1,hp.1.2.trans_lt H⟩
  have hA:Continuous (fun p:ℝ×ℝ=>A p.1 p.2):=by unfold A;fun_prop
  have hB:Continuous (fun p:ℝ×ℝ=>B p.1 p.2):=by unfold B;fun_prop
  have hC:Continuous (fun p:ℝ×ℝ=>C p.1 p.2):=by unfold C;fun_prop
  have hSA := Real.continuous_sqrt.comp hA
  have hSB := Real.continuous_sqrt.comp hB
  have hAX:ContinuousOn (fun p:ℝ×ℝ=>AX p.1 p.2) K := by
    unfold AX
    exact hSA.continuousOn.mul ((by fun_prop : Continuous (fun p:ℝ×ℝ=> -p.1*p.2^2)).continuousOn.div
      hA.continuousOn (fun p hp=>(Apos (hS p hp) hp.2).ne'))
  have hBX:ContinuousOn (fun p:ℝ×ℝ=>BX p.1 p.2) K := by
    unfold BX
    exact hSB.continuousOn.mul ((by fun_prop : Continuous (fun p:ℝ×ℝ=> -p.1*p.2^2)).continuousOn.div
      hC.continuousOn (fun p hp=>(Cpos (u:=p.2) (Ioo_subset_Icc_self (hS p hp))).ne'))
  have hD:Continuous (fun p:ℝ×ℝ=>denR p.1 p.2) := by unfold denR A B;fun_prop
  have hdD:ContinuousOn (fun p:ℝ×ℝ=>denD p.1 p.2) K := by
    unfold denD
    exact (hSA.continuousOn.mul (hSA.add hSB).continuousOn).add
      ((continuous_fst.continuousOn.mul hAX).mul (hSA.add hSB).continuousOn) |>.add
      ((continuous_fst.continuousOn.mul hSA.continuousOn).mul (hAX.add hBX))
  unfold rJet
  exact (((by fun_prop : Continuous (fun p:ℝ×ℝ=>2*p.1*p.2^2)).continuousOn.mul hD.continuousOn).add
    ((by fun_prop : Continuous (fun p:ℝ×ℝ=>(1-p.1^2)*p.2^2)).continuousOn.mul hdD)).div
      (hD.pow 2).continuousOn (fun p hp=>pow_ne_zero _ (den_pos (hS p hp) hp.2).ne')

theorem compact_jet_bound {l h:ℝ} (L:0<l) (H:h<1) :
    ∃M:ℝ,∀s∈Icc l h,∀u∈Icc (0:ℝ) 1,‖rJet s u‖≤M := by
  have C := (jet_contOn L H).norm
  have K := (isCompact_Icc (a:=l) (b:=h)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  obtain ⟨M,hM⟩ := (K.image_of_continuousOn C).bddAbove
  exact ⟨M,fun s S u U=>hM ⟨(s,u),⟨S,U⟩,rfl⟩⟩

theorem rJet_measurable (s:ℝ) : Measurable (rJet s) := by
  unfold rJet denR denD AX BX A B C
  fun_prop

theorem R_measurable (s:ℝ) : Measurable (R s) := by unfold R A B;fun_prop

theorem integral_R_deriv {s:ℝ} (S:s∈Ioo (0:ℝ) 1) :
    Integrable (rJet s) m ∧ HasDerivAt (fun t=>∫u in Ioo (0:ℝ) 1,R t u) (∫u in Ioo (0:ℝ) 1,rJet s u) s := by
  let l:=s/2
  let h:=(1+s)/2
  have L:0<l:=by dsimp [l];linarith [S.1]
  have H:h<1:=by dsimp [h];linarith [S.2]
  have E:s∈Ioo l h:=⟨by dsimp [l];linarith [S.1],by dsimp [h];linarith [S.2]⟩
  obtain ⟨M,hM⟩:=compact_jet_bound L H
  have hI : Integrable (fun _:ℝ=>M) m := integrable_const _ 
  have D : ∀ᵐu ∂m,∀t∈Icc l h,‖rJet t u‖≤M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
    intro t T
    exact hM t T u (Ioo_subset_Icc_self U)
  have DD : ∀ᵐu ∂m,∀t∈Icc l h,HasDerivAt (fun v=>R v u) (rJet t u) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
    intro t T
    exact regular_deriv ⟨L.trans_le T.1,T.2.trans_lt H⟩ U
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m)
    (Icc_mem_nhds E.1 E.2) (Eventually.of_forall (fun t=>(R_measurable t).aestronglyMeasurable))
    (R_i S) (rJet_measurable s).aestronglyMeasurable D hI DD)

#print axioms jet_eq
#print axioms integral_R_deriv
end
end AdS5CFT4.Localization.AnnulusRouthian
