import AdS5CFT4.Perturbative.QSCResonantSourceVariation
import AdS5CFT4.Perturbative.QSCKonishiLeftRightSource

/-! Actual symplectic pairing of two genuine finite
QQ seeds. The rank-one symmetric transfer term
cancels exactly between the two columns, leaving
only the analytic residuals. This is the physical
compatibility tying coincident opposite-charge
resonances, not an imposed diagonal constraint. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

def columnPair(x y:Vec4):ℂ:=chiAction x⬝ᵥy

theorem columnPair_skew(x y:Vec4):columnPair x y= -columnPair y x:=by
  simp [columnPair,chiAction,dotProduct,Fin.sum_univ_four]
  ring
theorem columnPair_add_left(x y z:Vec4):columnPair (x+y) z=columnPair x z+columnPair y z:=by
  simp [columnPair,chiAction,dotProduct,Fin.sum_univ_four,Pi.add_apply];ring
theorem columnPair_add_right(x y z:Vec4):columnPair x (y+z)=columnPair x y+columnPair x z:=by
  simp [columnPair,chiAction,dotProduct,Fin.sum_univ_four,Pi.add_apply];ring
theorem columnPair_smul_left(c:ℂ)(x y:Vec4):columnPair (c • x) y=c*columnPair x y:=by
  simp [columnPair,chiAction,dotProduct,Fin.sum_univ_four,Pi.smul_apply,smul_eq_mul];ring
theorem columnPair_smul_right(c:ℂ)(x y:Vec4):columnPair x (c • y)=c*columnPair x y:=by
  simp [columnPair,chiAction,dotProduct,Fin.sum_univ_four,Pi.smul_apply,smul_eq_mul];ring

theorem columnPair_midpoint(A B C D:Vec4):
    columnPair A C-columnPair B D=
      (columnPair (A-B) (C+D)+columnPair (A+B) (C-D))/2:=by
  simp [columnPair,chiAction,dotProduct,Fin.sum_univ_four,Pi.add_apply,Pi.sub_apply];ring

theorem columnPair_rank_cancel(p x y:Vec4)(c:ℂ):
    columnPair ((c*columnPair p x) • p) y+
      columnPair x ((c*columnPair p y) • p)=0:=by
  rw [columnPair_smul_left,columnPair_smul_right,columnPair_skew x p]
  ring

theorem columnPair_residual(p A B C D R S:Vec4)(w t:ℂ)
    (H:A-B=(w/2*(columnPair p (A+B))) • p+t • R)
    (J:C-D=(w/2*(columnPair p (C+D))) • p+t • S):
    columnPair A C-columnPair B D=
      t*((columnPair R (C+D)+columnPair (A+B) S)/2):=by
  rw [columnPair_midpoint,H,J,
    columnPair_add_left ((w/2*columnPair p (A+B)) • p) (t • R) (C+D),
    columnPair_add_right (A+B) ((w/2*columnPair p (C+D)) • p) (t • S)]
  simp only [columnPair_smul_left,columnPair_smul_right]
  have V:=columnPair_rank_cancel p (A+B) (C+D) (w/2)
  simp only [columnPair_smul_left,columnPair_smul_right] at V
  linear_combination V/2

theorem columnSeed_midpoint_equation {p:ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S:ColumnSeed p (fun w=>chiAction (p w)) m h v k)(w:ℂ):
    shiftedField (fun a=>h-m a) S.B (-I/2) w-shiftedField (fun a=>h-m a) S.B (I/2) w=
      (w/2*columnPair (p w) (evenShiftSum m h S.B w)) • p w+w^(2*k+1) • S.rem w:=by
  funext a
  have J:=S.factor w a
  unfold actualResidual symResidual at J
  change shiftedField (fun a=>h-m a) S.B (-I/2) w a-shiftedField (fun a=>h-m a) S.B (I/2) w a=
    (w/2*columnPair (p w) (evenShiftSum m h S.B w))*p w a+w^(2*k+1)*S.rem w a
  unfold columnPair evenShiftSum dotProduct
  simp only [Pi.add_apply]
  linear_combination J

theorem actualPair_residual {p:ℂ→Vec4}{m:Vec4}{h h':ℂ}{v v':Vec4}{k:ℕ}
    (S:ColumnSeed p (fun w=>chiAction (p w)) m h v k)
    (T:ColumnSeed p (fun w=>chiAction (p w)) m h' v' k)(w:ℂ):
    columnPair (shiftedField (fun a=>h-m a) S.B (-I/2) w)
      (shiftedField (fun a=>h'-m a) T.B (-I/2) w)-
    columnPair (shiftedField (fun a=>h-m a) S.B (I/2) w)
      (shiftedField (fun a=>h'-m a) T.B (I/2) w)=
      w^(2*k+1)*((columnPair (S.rem w) (evenShiftSum m h' T.B w)+
        columnPair (evenShiftSum m h S.B w) (T.rem w))/2):=
  columnPair_residual _ _ _ _ _ _ _ _ _ (columnSeed_midpoint_equation S w) (columnSeed_midpoint_equation T w)

#print axioms actualPair_residual
end AdS5CFT4.Perturbative.QSC.MixedQ
