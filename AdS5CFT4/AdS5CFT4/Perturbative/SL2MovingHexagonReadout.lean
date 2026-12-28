import AdS5CFT4.Perturbative.SL2MovingHexagonFactor
import AdS5CFT4.Perturbative.SL2MovingGaudinDeterminant

/-! On-shell two-magnon asymptotic hexagon readout along one real
SL2 integer-mode state. This instantiates the previously verified
four-partition and normalized measure formulas in the actual
physical momentum variables. The dynamical hexagon prescription
and no-mirror approximation are physical inputs, not theorems of
an exact interacting finite-length correlation function. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex Set BES MagnonRep

def measureMom(g p:ℝ):ℝ:=(1-‖invPlus g p‖^2)^2/‖1-(invPlus g p)^2‖^2

def pairPartitionMom(g p:ℝ)(l:ℕ):ℂ:=
  hMom g (p,-p)*(1+phase p^l*phase (-p)^l)-phase (-p)^l-factorSL2 g (p,-p)*phase p^l

def actualOnshellPart(g p:ℝ)(L l:ℕ):ℂ:=
  2*hMom g (p,-p)-phase (-p)^l-phase (-p)^L*phase p^l

theorem partition_on_shell(g p:ℝ)(L l:ℕ)(H:rootSL2 g L p):
    pairPartitionMom g p l=actualOnshellPart g p L l:=by
  have A:phase p^l*phase (-p)^l=1:=by rw [←mul_pow,H.2.2,one_pow]
  have B:phase p^L*phase (-p)^L=1:=by rw [←mul_pow,H.2.2,one_pow]
  have C:factorSL2 g (p,-p)=phase (-p)^L:=by
    calc
      _= (phase p^L*phase (-p)^L)*factorSL2 g (p,-p):=by rw [B,one_mul]
      _=phase (-p)^L*(phase p^L*factorSL2 g (p,-p)):=by ring
      _=_:=by rw [H.1,mul_one]
  unfold pairPartitionMom actualOnshellPart
  rw [A,C]
  ring

theorem measure_mom_cont(G:ℝ)(branch:ℝ→ℝ)(C:ContinuousOn branch (Icc (-G) G))
    (P:∀g∈Icc (-G) G,branch g∈pairChart G):
    ContinuousOn (fun g=>measureMom g (branch g)) (Icc (-G) G):=by
  have A:=branch_invP_cont G branch C
  unfold measureMom
  apply ((continuousOn_const.sub (A.norm.pow 2)).pow 2).div
    ((continuousOn_const.sub (A.pow 2)).norm.pow 2)
  intro g Hg
  have T:‖invPlus g (branch g)‖≤1/2:=
    (invPlus_modulus g (branch g)).trans_le (amp_small_chart (abs_le.mpr Hg) (pairChart_closed_bound (P g Hg)))
  have N:1-(invPlus g (branch g))^2≠0:=by rw [pow_two];exact allZ_ne T T
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr N)

theorem measure_mom_nonnegative(g p:ℝ):0 ≤ measureMom g p:=by unfold measureMom;positivity

theorem actual_part_cont(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)(L l:ℕ)
    (C:ContinuousOn branch (Icc (-G) G))
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G)
    (R:∀g∈Icc (-G) G,rootSL2 g L (branch g)):
    ContinuousOn (fun g=>pairPartitionMom g (branch g) l) (Icc (-G) G):=by
  have A:=h_physical_branch_cont G G0 branch C P
  have B:=physical_phase_cont.comp_continuousOn C.neg
  have D:=physical_phase_cont.comp_continuousOn C
  have U:ContinuousOn (fun g=>actualOnshellPart g (branch g) L l) (Icc (-G) G):=
    ((A.const_mul 2).sub (B.pow l)).sub ((B.pow L).mul (D.pow l))
  exact U.congr (fun g Hg=>partition_on_shell g (branch g) L l (R g Hg))

def weightMom(g p:ℝ)(L l:ℕ):ℝ:=measureMom g p*measureMom g (-p)*‖pairPartitionMom g p l‖^2/sl2Det g p L

theorem actual_two_state_weight_cont(G:ℝ)(G0:0≤G)(branch:ℝ→ℝ)(L l:ℕ)
    (C:ContinuousOn branch (Icc (-G) G))
    (P:∀g∈Icc (-G) G,0<branch g ∧ branch g∈pairChart G)
    (R:∀g∈Icc (-G) G,rootSL2 g L (branch g))(K:capSL2 G<(L:ℝ)):
    ContinuousOn (fun g=>weightMom g (branch g) L l) (Icc (-G) G) ∧
      ∀g∈Icc (-G) G,0≤weightMom g (branch g) L l:=by
  have M:=measure_mom_cont G branch C (fun g Hg=>(P g Hg).2)
  have N:=measure_mom_cont G (fun g=>-branch g) C.neg (fun g Hg=>(opposite_chart (P g Hg).2).2)
  have A:=actual_part_cont G G0 branch L l C P R
  refine ⟨((M.mul N).mul (A.norm.pow 2)).div (actual_SL2_det_cont G G0 branch L C P)
    (fun g Hg=>(actual_SL2_det_positive G G0 branch L P K g Hg).ne'),?_⟩
  intro g Hg
  unfold weightMom
  exact div_nonneg (mul_nonneg (mul_nonneg (measure_mom_nonnegative _ _) (measure_mom_nonnegative _ _)) (sq_nonneg _))
    (actual_SL2_det_positive G G0 branch L P K g Hg).le

#print axioms partition_on_shell
#print axioms actual_two_state_weight_cont
end AdS5CFT4.Perturbative.BetheFiniteG
