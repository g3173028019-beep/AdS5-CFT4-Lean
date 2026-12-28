import AdS5CFT4.Perturbative.FourMassCutDerivative

/-! Explicit nondegenerate four-mass Lorentz geometry.
All four adjacent distances and opposite channels are
nonzero, and the complete cut fiber is two distinct
real loop momenta. Their true Jacobian signs differ;
this illustrates, but does not assume, generic
complexified two-sheet behavior or a physical contour. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourMass
open Matrix Finset
open scoped BigOperators

def cornerEx:Fin 4→V ℝ:=![![-1,-1,0,0],![-1,1,0,0],![-1,0,-1,0],![-1,0,0,-1]]
def loopOther:V ℝ:=![-2,0,0,0]

theorem both_real_cuts:
    onCut cornerEx 0 ∧ onCut cornerEx loopOther:=by
  constructor <;>intro i <;>fin_cases i <;>
    norm_num [cornerEx,loopOther,sq,dot,sign,Fin.sum_univ_four,Pi.sub_apply]

theorem full_selected_cut_fiber(l:V ℝ):
    onCut cornerEx l ↔ l=0 ∨ l=loopOther:=by
  constructor
  · intro C
    have A:=C 0
    have B:=C 1
    have D:=C 2
    have E:=C 3
    norm_num [cornerEx,sq,dot,sign,Fin.sum_univ_four,Pi.sub_apply] at A B D E
    have X:l 1=0:=by linear_combination (1/4:ℝ)*(A-B)
    have Y:l 2=0:=by linear_combination (1/2:ℝ)*(D-A)+X
    have Z:l 3=0:=by linear_combination (1/2:ℝ)*(E-A)+X
    rw [X,Y,Z] at A
    have T:l 0*(l 0+2)=0:=by linear_combination -A
    rcases mul_eq_zero.mp T with H|H
    · left;funext i;fin_cases i <;>simp [H,X,Y,Z]
    · right;have H0:l 0= -2:=by linarith
      funext i;fin_cases i <;>simp [loopOther,H0,X,Y,Z]
  · rintro (rfl|rfl)
    · exact both_real_cuts.1
    · exact both_real_cuts.2

theorem measured_ex_channels:
    a cornerEx=4 ∧ b cornerEx=2 ∧ c cornerEx=2 ∧ d cornerEx=2 ∧
    sInv cornerEx=2 ∧ tInv cornerEx=2:=by
  norm_num [a,b,c,d,sInv,tInv,cornerEx,dist,sq,dot,sign,Fin.sum_univ_four,Pi.sub_apply]

theorem example_delta:delta cornerEx= -4:=by
  unfold delta u v
  rw [measured_ex_channels.1,measured_ex_channels.2.1,
    measured_ex_channels.2.2.1,measured_ex_channels.2.2.2.1,
    measured_ex_channels.2.2.2.2.1,measured_ex_channels.2.2.2.2.2]
  norm_num

theorem ex_preserves_orientation:
    (J cornerEx 0).det=32 ∧ (J cornerEx loopOther).det= -32:=by
  rw [exact_J_det,exact_J_det]
  rw [Matrix.det_succ_row_zero,Matrix.det_succ_row_zero]
  norm_num [Y,cornerEx,loopOther,Matrix.det_fin_three,Fin.sum_univ_succ,Fin.succAbove,Pi.zero_apply]

#print axioms full_selected_cut_fiber
#print axioms example_delta
#print axioms ex_preserves_orientation
end AdS5CFT4.Perturbative.FourMass
