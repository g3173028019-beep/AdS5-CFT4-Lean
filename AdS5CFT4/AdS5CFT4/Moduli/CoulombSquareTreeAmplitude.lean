import AdS5CFT4.Moduli.CoulombSquareTreeKinematics
/-! Exact selected real four-W ordered tree amplitudes in the
noncolliding square vacuum. Legs 2,3 have physical common
external y polarization, leg 4 a physical internal A
polarization perpendicular to its own B charge. Compare leg
1 positive longitudinal versus its parallel eaten scalar. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal.Square
open Gauge ScalarPhoton Real Finset
open scoped BigOperators

theorem gold_current12(E k:ℝ):
    sewCurrent (P E k) (Q E k) scalarA transY=transY:=by
  unfold sewCurrent
  simp only [dot10_add_left,dot10_smul_left]
  norm_num [dot10,weight10,eta,P,Q,scalarA,transY,packCov,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_succ]

theorem common_current34(E k:ℝ):
    sewCurrent (R E k) (S E k) transY scalarA=(2:ℝ) • transY:=by
  unfold sewCurrent
  simp only [dot10_add_left,dot10_smul_left]
  norm_num [dot10,weight10,eta,R,S,transY,scalarA,packCov,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_succ]

theorem common_current23(E k:ℝ):
    sewCurrent (Q E k) (R E k) transY transY=Q E k-R E k:=by
  unfold sewCurrent
  simp only [dot10_add_left,dot10_smul_left]
  norm_num [dot10,weight10,eta,Q,R,transY,packCov,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_succ]

theorem gold_current41(E k:ℝ):
    sewCurrent (S E k) (P E k) scalarA scalarA=S E k-P E k+scalarA:=by
  unfold sewCurrent
  simp only [dot10_add_left,dot10_smul_left]
  norm_num [dot10,weight10,eta,S,P,scalarA,packCov,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_succ]
  <;>module

theorem long_current12(E k:ℝ):
    sewCurrent (P E k) (Q E k) (longitudinal E k) transY=(-4*E*k) • transY:=by
  unfold sewCurrent
  simp only [dot10_add_left,dot10_smul_left]
  norm_num [dot10,weight10,eta,P,Q,longitudinal,transY,packCov,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_succ]
  <;>module

theorem long_current41(E k:ℝ):
    sewCurrent (S E k) (P E k) scalarA (longitudinal E k)=
      (2:ℝ) • longitudinal E k-(2*E*k) • scalarA:=by
  unfold sewCurrent
  simp only [dot10_add_left,dot10_smul_left]
  norm_num [dot10,weight10,eta,S,P,scalarA,longitudinal,packCov,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_succ]
  <;>module

def goldAmplitude(E k:ℝ):ℝ:=
    orderedTree (P E k) (Q E k) (R E k) (S E k) scalarA transY transY scalarA

def longAmplitude(E k:ℝ):ℝ:=
    orderedTree (P E k) (Q E k) (R E k) (S E k) (longitudinal E k) transY transY scalarA

theorem gold_exact(E k:ℝ):
    goldAmplitude E k=2/(-4*E^2+2)+(4*E^2+2*k^2-1)/(2*k^2+2)-1:=by
  unfold goldAmplitude orderedTree
  rw [gold_current12,common_current34,common_current23,gold_current41,
    (square_denom E k).1,(square_denom E k).2]
  unfold orderedContact
  simp only [dot10_add_right,dot10_sub_left,dot10_sub_right,dot10_smul_right]
  norm_num [dot10,weight10,eta,P,Q,R,S,scalarA,transY,packCov,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_succ]
  <;>ring

theorem long_exact(E k:ℝ):
    longAmplitude E k=(-8*E*k)/(-4*E^2+2)+(-8*E*k)/(2*k^2+2):=by
  unfold longAmplitude orderedTree
  rw [long_current12,common_current34,common_current23,long_current41,
    (square_denom E k).1,(square_denom E k).2]
  unfold orderedContact
  simp only [dot10_add_right,dot10_sub_left,dot10_sub_right,dot10_smul_left,dot10_smul_right]
  norm_num [dot10,weight10,eta,P,Q,R,S,scalarA,longitudinal,transY,packCov,Fintype.sum_sum_type,
    Fin.sum_univ_four,Fin.sum_univ_succ]
  <;>ring

theorem gold_simplified {E k:ℝ}(shell:E^2=1+k^2):
    goldAmplitude E k=2-1/(1+2*k^2)-3/(2*(1+k^2)):=by
  rw [gold_exact,shell]
  have h:0<1+2*k^2:=by positivity
  have h2:0<1+k^2:=by positivity
  rw [show -4*(1+k^2)+2= -2*(1+2*k^2) by ring,show 2*k^2+2=2*(1+k^2) by ring]
  field_simp [h.ne',h2.ne'] <;>ring

theorem long_simplified {E k:ℝ}(Ep:0<E)(shell:E^2=1+k^2):
    longAmplitude E k= -4*(k/E)*k^2/(1+2*k^2):=by
  rw [long_exact,shell]
  have h:0<1+2*k^2:=by positivity
  have h2:0<1+k^2:=by positivity
  rw [show -4*(1+k^2)+2= -2*(1+2*k^2) by ring,show 2*k^2+2=2*(1+k^2) by ring]
  field_simp [h.ne',h2.ne',Ep.ne']
  <;>rw [shell]
  <;>ring

#print axioms gold_exact
#print axioms long_exact
#print axioms gold_simplified
#print axioms long_simplified
end AdS5CFT4.Moduli.CoulombLongitudinal.Square
