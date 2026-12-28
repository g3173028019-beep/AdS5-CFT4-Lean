import AdS5CFT4.Moduli.STUStress
/-! Supersymmetric planar holographic renormalization for unequal STU
charges. The finite scalar counterterm is the conventional local
superpotential W=ΣX_i/L (Mas hep-th/0601144 eq.2.15); verify its
actual zero-sum scalar directional derivative and Hamilton–Jacobi
identity. Independently compute the metric's outward extrinsic
curvature and genuine Brown–York energy/pressure. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Ix
open scoped BigOperators
def superW(L:ℝ)(ell:Charge):ℝ:=(exp (ell 0)+exp (ell 1)+exp (ell 2))/L
def meanX(ell:Charge):ℝ:=(exp (ell 0)+exp (ell 1)+exp (ell 2))/3
def gradW(L:ℝ)(ell:Charge)(i:Fin 3):ℝ:=(exp (ell i)-meanX ell)/L
theorem superW_jet(L:ℝ)(ell v:Charge)(sum0:v 0+v 1+v 2=0):
    HasDerivAt (fun t=>superW L (fun i=>ell i+t*v i))
      (gradW L ell 0*v 0+gradW L ell 1*v 1+gradW L ell 2*v 2) 0:=by
  have d(i:Fin 3):HasDerivAt (fun t=>exp (ell i+t*v i)) (exp (ell i)*v i) 0:=by
    apply (((((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (ell i)).exp)).congr_deriv
    simp
  apply ((((d 0).add (d 1)).add (d 2)).div_const L).congr_deriv
  unfold gradW meanX
  linear_combination (exp (ell 0)+exp (ell 1)+exp (ell 2))/(3*L)*sum0
theorem HJ_counterterm {L:ℝ}(lp:0<L)(ell:Charge)(sum0:ell 0+ell 1+ell 2=0):
    2*(gradW L ell 0^2+gradW L ell 1^2+gradW L ell 2^2)-4/3*(superW L ell)^2=
      -4/L^2*(exp (-ell 0)+exp (-ell 1)+exp (-ell 2)):=by
  have e01:exp (ell 0)*exp (ell 1)=exp (-ell 2):=by rw [←exp_add];congr 1;linarith
  have e02:exp (ell 0)*exp (ell 2)=exp (-ell 1):=by rw [←exp_add];congr 1;linarith
  have e12:exp (ell 1)*exp (ell 2)=exp (-ell 0):=by rw [←exp_add];congr 1;linarith
  unfold gradW meanX superW
  rw [←e01,←e02,←e12]
  field_simp [lp.ne'] <;>ring
-- Outward unit normal n_r=exp V. The cutoff has no radial tangent.
def extrinsic(U V W DU DV DW:ℝ)(i j:Ix):ℝ:=
  if i=Ix.r ∨ j=Ix.r then 0 else -exp V*symbols U V W DU DV DW Ix.r i j
def extrTrace(U V W DU DV DW:ℝ):ℝ:=
  sum5 (fun i=>sum5 (fun j=>inverse U V W i j*extrinsic U V W DU DV DW i j))
theorem extrinsic_components(U V W DU DV DW:ℝ)(i j:Ix):
    extrinsic U V W DU DV DW i j=
      match i with | .t=>exp (-V)*DU*metric U V W i j
                   | .r=>0
                   | .x _=>exp (-V)*DW*metric U V W i j:=by
  have u:exp V*exp (2*(U-V))=exp (-V)*exp (2*U):=by
    rw [←exp_add,←exp_add];congr 1;ring
  have w:exp V*exp (2*(W-V))=exp (-V)*exp (2*W):=by
    rw [←exp_add,←exp_add];congr 1;ring
  cases i <;>cases j <;>simp [extrinsic,symbols,metric] <;>try split_ifs
  all_goals try ring
  all_goals try ring_nf
  all_goals ring_nf at u w
  all_goals try rw [show W*2-V*2= -(V*2)+W*2 by ring]
  all_goals first
    | (linear_combination DU*u;done)
    | (linear_combination -DU*u;done)
    | (linear_combination DW*w;done)
    | (linear_combination -DW*w;done)
theorem true_extrTrace(U V W DU DV DW:ℝ):
    extrTrace U V W DU DV DW=exp (-V)*(DU+3*DW):=by
  unfold extrTrace
  simp only [extrinsic_components,sum5,inverse,metric]
  simp [ite_mul,mul_ite]
  have u:exp (-2*U)*exp (2*U)=1:=exp_cancel U
  have w:exp (-2*W)*exp (2*W)=1:=exp_cancel W
  ring_nf
  ring_nf at u w
  linear_combination exp (-V)*DU*u+3*exp (-V)*DW*w
def BrownYork(G U V W DU DV DW ct:ℝ)(i j:Ix):ℝ:=
  (extrTrace U V W DU DV DW*metric U V W i j-extrinsic U V W DU DV DW i j-ct*metric U V W i j)/(8*π*G)
theorem true_BY_energy(G U V W DU DV DW ct:ℝ):
    BrownYork G U V W DU DV DW ct t t/exp (2*U)=
      (ct-3*exp (-V)*DW)/(8*π*G):=by
  unfold BrownYork
  rw [true_extrTrace,extrinsic_components]
  simp only [metric]
  field_simp [(exp_pos _).ne'] <;>ring
theorem true_BY_pressure(G U V W DU DV DW ct:ℝ)(i:Fin 3):
    BrownYork G U V W DU DV DW ct (x i) (x i)/exp (2*W)=
      (exp (-V)*(DU+2*DW)-ct)/(8*π*G):=by
  unfold BrownYork
  rw [true_extrTrace,extrinsic_components]
  simp [metric]
  field_simp [(exp_pos _).ne'] <;>ring
#print axioms superW_jet
#print axioms HJ_counterterm
#print axioms true_extrTrace
#print axioms true_BY_energy
#print axioms true_BY_pressure
end AdS5CFT4.Moduli.STU
