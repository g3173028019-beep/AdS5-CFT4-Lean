import AdS5CFT4.Perturbative.QSCParameterHighCharts
import AdS5CFT4.Perturbative.QSCKonishiHighHolomorphic

/-! A genuine common summable defect majorant gives
joint continuity in physical rapidity and all actual
source parameters of the constructed upper mixed Q.
This is not pointwise convergence with a separate,
uncontrolled parameter-dependent constant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem U_continuousOn {A:Type*}[TopologicalSpace A]{K:Set A}
    (p r:A  →  Vec4)(P:ContinuousOn p K)(R:ContinuousOn r K):
    ContinuousOn (fun x  =>  U (p x) (r x)) K:=by
  have V:ContinuousOn (fun x  =>  vecMulVec (p x) (r x)) K:=by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (continuousOn_pi.mp P i).mul (continuousOn_pi.mp R j)
  exact continuousOn_const.add V

theorem param_transfer_cont {X:KinParameterData E}(ρ:ℝ)(ρ0:0<ρ)(R:ρ≤X.radius):
    ContinuousOn (fun q:E × ℂ  =>  zTransfer (physicalPChart (X.p q.1)) (physicalRChart (X.r q.1)) q.2)
      (paramHigh E ρ):=by
  let v:E × ℂ  →  E × ℂ:=fun q  =>  (q.1,q.2+((1/2:ℝ):ℂ)*I)
  have V:Continuous v:=paramUp_continuous (1/2)
  have M:MapsTo v (paramHigh E ρ) (paramHigh E ρ):=paramHigh_up_map ρ (1/2) (by norm_num)
  have P:= (param_physP_continuous X ρ ρ0 R).comp V.continuousOn M
  have Q:= (param_physR_continuous X ρ ρ0 R).comp V.continuousOn M
  have A:=U_continuousOn _ _ P Q
  convert A using 1
  funext q
  unfold zTransfer v
  congr 3 <;> push_cast <;> ring

theorem param_defect_cont {X:KinParameterData E}(S:FamilyMatrixSeed X 16)(B:FamilySeedBounds S)(n:ℕ):
    ContinuousOn (fun q:E × ℂ  =>  (S.at q.1).defects q.2 n) (paramHigh E B.radius):=by
  let K:=paramHigh E B.radius
  let F:E × ℂ → Mat4:=fun q => (S.at q.1).full q.2
  have A:ContinuousOn F K:=param_full_continuous S B.radius
  have N:∀q∈K,det (F q)≠0:=by
    intro q Q
    have H:High (B.allBounds q.1).radius q.2:=by rw [B.radiusEq];exact Q.2
    exact high_full_seed_det (S.at q.1) (B.allBounds q.1) q.2 H
  have I0:ContinuousOn (fun q => (F q)⁻¹) K:=matrix_inverse_on _ K F A N
  let T:E × ℂ → Mat4:=fun q => zTransfer (physicalPChart (X.p q.1)) (physicalRChart (X.r q.1)) q.2
  have TC:ContinuousOn T K:=param_transfer_cont (X:=X) B.radius B.radiusPos B.radiusWithin.le
  let shift:E × ℂ → E × ℂ:=fun q => (q.1,q.2+I)
  have shiftC:Continuous shift:=continuous_fst.prodMk (continuous_snd.add continuous_const)
  have shiftM:MapsTo shift K K:=by
    intro q Q
    exact ⟨Set.mem_univ _,by simpa using high_up B.radius q.2 Q.2 1 (by norm_num)⟩
  have S2:ContinuousOn (F ∘ shift) K:=A.comp shiftC.continuousOn shiftM
  have J0:ContinuousOn (fun q => (F q)⁻¹*T q) K:=I0.mul TC
  have J1:ContinuousOn (fun q => (F q)⁻¹*T q*(F ∘ shift) q) K:=J0.mul S2
  have J:ContinuousOn (fun q => (F q)⁻¹*T q*(F ∘ shift) q-1) K:=J1.sub continuousOn_const
  let V:E × ℂ → E × ℂ:=fun q => (q.1,rising q.2 n)
  have VC:Continuous V:=by simpa [V,rising] using paramUp_continuous (E:=E) (n:ℝ)
  have M:MapsTo V K K:=fun q Q => ⟨Set.mem_univ _,high_rising B.radius _ Q.2 n⟩
  have L:=J.comp VC.continuousOn M
  exact L

theorem param_ordered_cont {X:KinParameterData E}(S:FamilyMatrixSeed X 16)(B:FamilySeedBounds S)(n:ℕ):
    ContinuousOn (fun q:E × ℂ  =>  ordered ((S.at q.1).defects q.2) n) (paramHigh E B.radius):=by
  induction n with
  | zero  =>  exact continuousOn_const
  | succ n ih  =>  
    change ContinuousOn (fun q:E × ℂ  =>  ordered ((S.at q.1).defects q.2) n*(1+(S.at q.1).defects q.2 n)) _
    exact ih.mul (continuousOn_const.add (param_defect_cont S B n))

theorem param_ordered_uniform {X:KinParameterData E}(S:FamilyMatrixSeed X 16)(B:FamilySeedBounds S)
    (N:∀x w,X.r x w⬝ᵥX.p x w=0):
    TendstoUniformlyOn (fun (n:ℕ) (q:E × ℂ)  =>  ordered ((S.at q.1).defects q.2) n)
      (fun q:E × ℂ  =>  orderedLimit ((S.at q.1).defects q.2)) atTop (paramHigh E B.radius):=by
  apply ordered_uniform _ (fun n  =>  B.cap^2*towerMajor n) (towerMajor_sum.mul_left _) _
  intro q Q n
  have H:High (B.allBounds q.1).radius q.2:=by rw [B.radiusEq];exact Q.2
  have A:=actual_orbit_defect_uniform (S.at q.1) (B.allBounds q.1) (X.dimLow q.1) (X.dimHigh q.1) (N q.1) q.2 H n
  rw [B.capEq] at A
  exact A

theorem param_highQ_cont {X:KinParameterData E}(S:FamilyMatrixSeed X 16)(B:FamilySeedBounds S)
    (N:∀x w,X.r x w⬝ᵥX.p x w=0):
    ContinuousOn (fun q:E × ℂ  =>  (S.at q.1).highQ q.2) (paramHigh E B.radius):=
  (param_full_continuous S B.radius).mul
    ((param_ordered_uniform S B N).continuousOn (Eventually.of_forall (param_ordered_cont S B)).frequently)

#print axioms param_ordered_uniform
#print axioms param_highQ_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
