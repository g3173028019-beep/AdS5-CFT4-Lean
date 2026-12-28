import AdS5CFT4.SUSY.RadialConformalPhysical

/-! Actual compact weights and both highest conditions for
the two translation combinations whose norms were measured.
This distinguishes the selected divergence component from
an arbitrary linear combination of four vector descendants. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialConformal
open SharedGrading
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable (R:Rep V)

lemma J_on_P(s:Bool)(i j:Fin 2)(w:V):
 J R s (P R i j w)=
 (if s then (if j=1 then P R i 0 w else 0) else (if i=1 then P R 0 j w else 0))+
 P R i j (J R s w):=sub_eq_iff_eq_add.mp (JP R s i j w)

lemma Z_on_P(s:Bool)(i j:Fin 2)(w:V):
 Z R s (P R i j w)-P R i j (Z R s w)=
  (sgn (if s then j else i)/2) • P R i j w:=by
 have E:=evalLaw R (.Z s) (.P i j) w
 simpa [mat,spin_P,Z,P] using E.symm

variable {R}{w:V}{d e f:ℝ}
lemma E_P_weight(h:WeightVec R w d e f)(i j:Fin 2):
 Eop R (P R i j w)=((d+1:ℝ):ℂ) • P R i j w:=by
 have A:=EP R i j w
 rw [h.en,map_smul] at A
 rw [sub_eq_iff_eq_add.mp A]
 push_cast;module

lemma east_P_weight(h:WeightVec R w d e f)(i j:Fin 2):
 Z R false (P R i j w)=((e:ℂ)+sgn i/2) • P R i j w:=by
 have A:=Z_on_P R false i j w
 rw [h.east,map_smul] at A
 rw [sub_eq_iff_eq_add.mp A]
 simp only [Bool.false_eq_true,ite_false,ite_true]
 module
lemma west_P_weight(h:WeightVec R w d e f)(i j:Fin 2):
 Z R true (P R i j w)=((f:ℂ)+sgn j/2) • P R i j w:=by
 have A:=Z_on_P R true i j w
 rw [h.west,map_smul] at A
 rw [sub_eq_iff_eq_add.mp A]
 simp only [Bool.false_eq_true,ite_false,ite_true]
 module

variable (p:Primary R w d e f)
include p
theorem one_both_highest(s:Bool):J R s (oneLow R w e)=0:=by
 unfold oneLow
 rw [map_sub,map_smul,J_on_P,J_on_P]
 cases s <;>
 norm_num [p.upper,J_east_L p,J_west_otherL p,map_zero,map_smul] <;>push_cast <;>module
theorem mixed_both_highest(s:Bool):J R s (bothLow R w e f)=0:=by
 unfold bothLow
 rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,
  J_on_P,J_on_P,J_on_P,J_on_P]
 cases s <;>
 norm_num [p.upper,J_east_L p,J_west_L p,J_east_otherL p,J_west_otherL p,
   J_east_bothL p,J_west_bothL p,map_zero,map_smul] <;>push_cast <;>module

theorem one_energy:Eop R (oneLow R w e)=((d+1:ℝ):ℂ) • oneLow R w e:=by
 unfold oneLow
 rw [map_sub,map_smul,E_P_weight p.toWeightVec,E_P_weight (loweredEast p)]
 module
theorem one_east:Z R false (oneLow R w e)=((e-1/2:ℝ):ℂ) • oneLow R w e:=by
 unfold oneLow
 rw [map_sub,map_smul,east_P_weight p.toWeightVec,east_P_weight (loweredEast p)]
 norm_num [sgn]
 push_cast;module
theorem one_west:Z R true (oneLow R w e)=((f+1/2:ℝ):ℂ) • oneLow R w e:=by
 unfold oneLow
 rw [map_sub,map_smul,west_P_weight p.toWeightVec,west_P_weight (loweredEast p)]
 norm_num [sgn]
 push_cast;module

theorem mixed_energy:Eop R (bothLow R w e f)=((d+1:ℝ):ℂ) • bothLow R w e f:=by
 unfold bothLow
 rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,
  E_P_weight p.toWeightVec,E_P_weight (loweredEast p),
  E_P_weight (loweredWest p),E_P_weight (loweredBoth p)]
 module
theorem mixed_east:Z R false (bothLow R w e f)=((e-1/2:ℝ):ℂ) • bothLow R w e f:=by
 unfold bothLow
 rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,
  east_P_weight p.toWeightVec,east_P_weight (loweredEast p),
  east_P_weight (loweredWest p),east_P_weight (loweredBoth p)]
 norm_num [sgn]
 push_cast;module
theorem mixed_west:Z R true (bothLow R w e f)=((f-1/2:ℝ):ℂ) • bothLow R w e f:=by
 unfold bothLow
 rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,
  west_P_weight p.toWeightVec,west_P_weight (loweredEast p),
  west_P_weight (loweredWest p),west_P_weight (loweredBoth p)]
 norm_num [sgn]
 push_cast;module

#print axioms one_both_highest
#print axioms mixed_both_highest
#print axioms one_energy
#print axioms one_east
#print axioms one_west
#print axioms mixed_energy
#print axioms mixed_east
#print axioms mixed_west
end AdS5CFT4.SUSY.RadialConformal
