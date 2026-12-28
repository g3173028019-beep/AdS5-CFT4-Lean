import AdS5CFT4.Perturbative.SL2GeneralYangYangTails
import AdS5CFT4.Perturbative.SL2GeneralYangYangAction
import AdS5CFT4.Perturbative.SL2GeneralBetheTargets
import Mathlib.Topology.MetricSpace.Bounded
/-! # Coercive genuine finite-size noncompact Bethe action.
For an arbitrary admissible ordered target baseline plus offsets
with uniform margin |a_i|≤L/2−δ (δ>0), prove a global linear
coercivity inequality on every real root array, including unsorted
and colliding configurations. Thus a real global minimizer exists;
no separation assumption or pre-existing Bethe solution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.General
open AdS5CFT4.Perturbative.QSC.Hahn
open Real Finset Set

theorem absSum_nonneg {n:ℕ}(r:Fin n→ℝ):0≤absSum r:=sum_nonneg fun _ _=>abs_nonneg _
theorem pairAbs_nonneg {n:ℕ}(r:Fin n→ℝ):0≤pairAbs r:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>abs_nonneg _

theorem actual_action_coercive {n L:ℕ}(HL:2≤L)(a:Fin n→ℝ){δ:ℝ}(D:0 < δ)
    (A:∀i,|a i|≤(L:ℝ)/2-δ):
    ∃C≥0,∀r:Fin n→ℝ,(π*δ/2)*absSum r-C≤action L (target a) r:=by
  let η:=min (π/4) (π*δ/(2*((L:ℝ)+n+1)))
  have E:0 < η:=lt_min (by positivity) (by positivity)
  have E0:η < π/2:=(min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨C1,C1P,H1⟩:=primitive_global_linear_lower (c:=1) (by norm_num) E E0
  obtain ⟨C2,C2P,H2⟩:=primitive_global_linear_lower (c:=2) (by norm_num) E E0
  let C:ℝ:=(L:ℝ)*n*C2+(1/2)*(n:ℝ)*n*C1
  have CP:0≤C:=by dsimp [C];positivity
  have Tη:η*2*((L:ℝ)+n+1)≤π*δ:=by
    have U:η≤π*δ/(2*((L:ℝ)+n+1)):=min_le_right _ _
    have F:0 < 2*((L:ℝ)+n+1):=by positivity
    have T:=(le_div_iff₀ F).mp U
    linarith
  have E1:η*((L:ℝ)+n)≤π*δ/2:=by nlinarith only [Tη,E.le]
  refine ⟨C,CP,?_⟩
  intro r
  have bare:(π/2-η)*absSum r-(n:ℝ)*C2≤∑i,atanPrimitive 2 (r i):=by
    have U:=sum_le_sum (s:=(univ:Finset (Fin n))) (fun i _=>H2 (r i))
    simpa only [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,absSum] using U
  have pair:(π/2-η)*pairAbs r-(n:ℝ)*n*C1≤∑i,∑j,atanPrimitive 1 (r i-r j):=by
    have U:=sum_le_sum (s:=(univ:Finset (Fin n))) (fun i _=>
      sum_le_sum (s:=(univ:Finset (Fin n))) (fun j _=>H1 (r i-r j)))
    simpa only [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pairAbs,mul_assoc] using U
  have B0:=mul_le_mul_of_nonneg_left bare (Nat.cast_nonneg L:0≤(L:ℝ))
  have B1:=mul_le_mul_of_nonneg_left pair (show (0:ℝ)≤1/2 by norm_num)
  have T:=target_bound L a r δ A
  have P0:=mul_le_mul_of_nonneg_left (pair_abs_bound r) (show 0≤η/2 by positivity)
  have M0:=mul_le_mul_of_nonneg_right E1 (absSum_nonneg r)
  rw [action_expanded]
  dsimp [C]
  nlinarith only [B0,B1,T,P0,M0]

theorem continuous_primitive(c:ℝ)(C:c≠0):Continuous (atanPrimitive c):=
  (show Differentiable ℝ (atanPrimitive c) from fun x=>(atanPrimitive_jet C x).differentiableAt).continuous

theorem action_continuous {n:ℕ}(L:ℕ)(b:Fin n→ℝ):Continuous (action L b):=by
  have H1:=continuous_primitive 1 (by norm_num)
  have H2:=continuous_primitive 2 (by norm_num)
  rw [show action L b=(fun r:Fin n→ℝ=>(L:ℝ)*(∑i,atanPrimitive 2 (r i))+
    (1/2)*(∑i,∑j,atanPrimitive 1 (r i-r j))-∑i,b i*r i) from funext (action_expanded L b)]
  fun_prop

theorem action_zero {n:ℕ}(L:ℕ)(b:Fin n→ℝ):action L b 0=0:=by
  rw [action_expanded]
  simp [atanPrimitive]

theorem actual_minimizer {n L:ℕ}(HL:2≤L)(a:Fin n→ℝ){δ:ℝ}(D:0 < δ)
    (A:∀i,|a i|≤(L:ℝ)/2-δ):
    ∃r:Fin n→ℝ,∀s,action L (target a) r≤action L (target a) s:=by
  obtain ⟨C,CP,H⟩:=actual_action_coercive HL a D A
  let M:=C/(π*δ/2)
  have P:0 < π*δ/2:=by positivity
  have K:IsCompact (Set.pi (Set.univ:Set (Fin n)) (fun _=>Icc (-M) M)):=
    isCompact_univ_pi fun _=>isCompact_Icc
  apply (action_continuous L (target a)).exists_forall_le_of_isBounded (0:Fin n→ℝ)
  apply K.isBounded.subset
  intro r Hr
  rw [action_zero] at Hr
  change action L (target a) r≤0 at Hr
  have B:absSum r≤M:=(le_div_iff₀ P).mpr (by linarith [H r])
  intro i _
  have I:|r i|≤absSum r:=single_le_sum (fun i _=>abs_nonneg (r i)) (mem_univ i)
  exact abs_le.mp (I.trans B)
end AdS5CFT4.Perturbative.SL2.General
#print axioms AdS5CFT4.Perturbative.SL2.General.actual_action_coercive
#print axioms AdS5CFT4.Perturbative.SL2.General.actual_minimizer
