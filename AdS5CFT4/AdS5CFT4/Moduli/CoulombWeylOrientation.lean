import AdS5CFT4.Moduli.StretchedString
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.WeylOrientation
open Real Set
open scoped InnerProductSpace

def circleDirection(n v:D3Transverse)(t:ℝ):D3Transverse:=cos t • n+sin t • v
lemma circle_direction_cont(n v:D3Transverse):Continuous (circleDirection n v):=by unfold circleDirection;fun_prop
lemma circle_direction_zero(n v:D3Transverse):circleDirection n v 0=n:=by simp [circleDirection]
lemma circle_direction_pi(n v:D3Transverse):circleDirection n v π= -n:=by simp [circleDirection,neg_one_smul]
lemma circle_direction_norm{n v:D3Transverse}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0)(t:ℝ):
 ‖circleDirection n v t‖=1:=by
 have H:‖circleDirection n v t‖^2=1:=by
  unfold circleDirection
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,orth,hn,hv]
  simp only [Real.norm_eq_abs,mul_one,mul_zero,add_zero,sq_abs]
  exact cos_sq_add_sin_sq t
 nlinarith [norm_nonneg (circleDirection n v t)]
theorem no_periodic_orientation{n v:D3Transverse}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0)
 (f:ℝ→D3Transverse)(C:ContinuousOn f (Icc (0:ℝ) π))
 (pick:∀t∈Icc (0:ℝ) π,f t=circleDirection n v t ∨ f t= -circleDirection n v t)(closed:f 0=f π):False:=by
 let S(t:ℝ):ℝ:=inner ℝ (f t) (circleDirection n v t)
 have SC:ContinuousOn S (Icc (0:ℝ) π):=C.inner (circle_direction_cont n v).continuousOn
 have P(t:ℝ)(ht:t∈Icc (0:ℝ) π):S t=1 ∨ S t= -1:=by
  rcases pick t ht with H|H
  · left;unfold S;rw [H,real_inner_self_eq_norm_sq,circle_direction_norm hn hv orth];norm_num
  · right;unfold S;rw [H,inner_neg_left,real_inner_self_eq_norm_sq,circle_direction_norm hn hv orth];norm_num
 have endSign:S π= -S 0:=by
  unfold S
  rw [←closed,circle_direction_pi,circle_direction_zero,inner_neg_right]
 have h0:(0:ℝ)∈Icc (0:ℝ) π:=⟨le_rfl,pi_pos.le⟩
 rcases P 0 h0 with E|E
 · have Eπ:S π= -1:=by linarith
   obtain ⟨t,ht,H⟩:=intermediate_value_Icc' pi_pos.le SC (show (0:ℝ)∈Icc (S π) (S 0) by rw [E,Eπ];norm_num)
   rcases P t ht with K|K <;>linarith
 · have Eπ:S π=1:=by linarith
   obtain ⟨t,ht,H⟩:=intermediate_value_Icc pi_pos.le SC (show (0:ℝ)∈Icc (S 0) (S π) by rw [E,Eπ];norm_num)
   rcases P t ht with K|K <;>linarith
#print axioms circle_direction_norm
#print axioms no_periodic_orientation
end AdS5CFT4.Moduli.WeylOrientation
