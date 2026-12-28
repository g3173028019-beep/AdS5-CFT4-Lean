import AdS5CFT4.Gauge.RNSphereJTConnectionJets
/-! Actual reduced EH density in general two-variable conformal
base and the true radial total derivative/Gibbons-Hawking term.
The constant Vol(S³)=2π² is a separately measured round volume.
All formulas here are before that overall normalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real Finset
open KerrHopf (wedge)
open scoped BigOperators

def volume(A U:ℝ):ℝ:=(exp A)^2*(exp U)^3
def reducedEH(L A U Ut Ux Att Axx:ℝ):ℝ:=
  (exp U)^3*(2*(Att-Axx)+6*(-Ut^2+Ux^2))+
    (exp A)^2*(6*exp U+12*(exp U)^3/L^2)
def work(U Ud:ℝ):ℝ:=6*(exp U)^3*Ud

theorem actual_work_jet {U Ud:ℝ→ℝ}{q Udd:ℝ}(DU:HasDerivAt U (Ud q) q)
    (D:HasDerivAt Ud Udd q):
    HasDerivAt (fun q=>work (U q) (Ud q))
      (6*(exp (U q))^3*(3*(Ud q)^2+Udd)) q:=by
  unfold work
  apply ((((DU.exp).fun_pow 3).const_mul 6).mul D).congr_deriv
  ring

theorem density_reduction(L A U At Ax Ut Ux Att Axt Utt Uxt Atx Axx Utx Uxx:ℝ):
    volume A U*(scalar (point A U At Ax Ut Ux)
      (frameD0 A U At Ax Ut Ux Att Axt Utt Uxt)
      (frameD1 A U At Ax Ut Ux Atx Axx Utx Uxx)+12/L^2)-
      6*(exp U)^3*(3*Ut^2+Utt)+6*(exp U)^3*(3*Ux^2+Uxx)=
    reducedEH L A U Ut Ux Att Axx:=by
  rw [actual_conformal_curvature]
  unfold volume reducedEH
  simp only [exp_neg]
  field_simp [(exp_pos A).ne',(exp_pos U).ne']
  ring

theorem actual_radial_extrinsic(C:Coeff):(∑a:Ix,conn C a a 1)=C.a1+3*C.u1:=by
  norm_num [conn,comm,dFrame,wedge,sign,Fin.sum_univ_succ]
  ring

theorem actual_GHY_reduction(A U At Ax Ut Ux:ℝ):
    2*exp A*(exp U)^3*(∑a:Ix,conn (point A U At Ax Ut Ux) a a 1)-work U Ux=
      2*(exp U)^3*Ax:=by
  rw [actual_radial_extrinsic]
  unfold point work
  rw [exp_neg]
  field_simp [(exp_pos A).ne']
  ring

#print axioms actual_work_jet
#print axioms density_reduction
#print axioms actual_radial_extrinsic
#print axioms actual_GHY_reduction
end AdS5CFT4.Gauge.RNSphereJT
