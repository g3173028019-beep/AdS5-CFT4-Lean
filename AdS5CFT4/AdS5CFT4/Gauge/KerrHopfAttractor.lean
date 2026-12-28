import AdS5CFT4.Gauge.KerrHopfRouthian
/-! Fixed charge two-dimensional potential from the actual reduced
static EH action. Its ordinary derivatives and the physical
near-horizon attractor equations are checked without assuming
the extremal throat radii solve a guessed potential. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHopf
open Real
def pot(L Q U V:ℝ):ℝ:=
  8*exp V-2*exp (-2*U+3*V)+12/L^2*exp (2*U+V)-Q^2/2*exp (-2*U-3*V)
def potU(L Q U V:ℝ):ℝ:=
  4*exp (-2*U+3*V)+24/L^2*exp (2*U+V)+Q^2*exp (-2*U-3*V)
def potV(L Q U V:ℝ):ℝ:=
  8*exp V-6*exp (-2*U+3*V)+12/L^2*exp (2*U+V)+3*Q^2/2*exp (-2*U-3*V)
theorem pot_from_reduction(L Q U V:ℝ):
    dilaton U V*(8*exp (-2*U)-2*exp (2*V-4*U)+12/L^2)-Q^2/(2*dilaton U V*exp (2*V))=
    pot L Q U V:=by
  unfold dilaton pot
  have A:exp (2*U+V)*exp (-2*U)=exp V:=by rw [←exp_add];congr 1;ring
  have B:exp (2*U+V)*exp (2*V-4*U)=exp (-2*U+3*V):=by rw [←exp_add];congr 1;ring
  have D:exp (-2*U-3*V)=1/(exp (2*U+V)*exp (2*V)):=by
    rw [←exp_add,one_div,←exp_neg]
    congr 1
    ring
  rw [show exp (2*U+V)*(8*exp (-2*U)-2*exp (2*V-4*U)+12/L^2)=
    8*(exp (2*U+V)*exp (-2*U))-2*(exp (2*U+V)*exp (2*V-4*U))+12/L^2*exp (2*U+V) by ring,A,B,D]
  ring
theorem potU_jet(L Q U V:ℝ):HasDerivAt (fun U=>pot L Q U V) (potU L Q U V) U:=by
  have X:=hasDerivAt_id' U
  have A:=hasDerivAt_const U (8*exp V)
  have B:=(((X.const_mul (-2)).add_const (3*V)).exp).const_mul 2
  have C:=(((X.const_mul 2).add_const V).exp).const_mul (12/L^2)
  have D:=(((X.const_mul (-2)).sub_const (3*V)).exp).const_mul (Q^2/2)
  apply (((A.sub B).add C).sub D).congr_deriv
  unfold potU
  norm_num
  ring
theorem potV_jet(L Q U V:ℝ):HasDerivAt (pot L Q U) (potV L Q U V) V:=by
  have X:=hasDerivAt_id' V
  have A:=X.exp.const_mul 8
  have B:=(((X.const_mul 3).const_add (-2*U)).exp).const_mul 2
  have C:HasDerivAt (fun t=>exp (2*U+t)) (exp (2*U+V)) V:=by simpa using (X.const_add (2*U)).exp
  have D:=(((X.const_mul 3).const_sub (-2*U)).exp).const_mul (Q^2/2)
  have E:HasDerivAt (fun t=>exp (-2*U-3*t)) (exp (-2*U-3*V)*(-3)) V:=by simpa using ((X.const_mul 3).const_sub (-2*U)).exp
  apply (((A.sub B).add (C.const_mul (12/L^2))).sub (E.const_mul (Q^2/2))).congr_deriv
  unfold potV
  norm_num
  ring
def potN(L Q2 x y:ℝ):ℝ:=8/x-2*y/x^2+12/L^2-Q2/(2*x^2*y^2)
def potUN(L Q2 x y:ℝ):ℝ:=4*y/x^2+24/L^2+Q2/(x^2*y^2)
def potVN(L Q2 x y:ℝ):ℝ:=8/x-6*y/x^2+12/L^2+3*Q2/(2*x^2*y^2)
theorem actual_normalized_pots(L Q U V:ℝ):
    pot L Q U V/dilaton U V=potN L (Q^2) (exp (2*U)) (exp (2*V)) ∧
    potU L Q U V/dilaton U V=potUN L (Q^2) (exp (2*U)) (exp (2*V)) ∧
    potV L Q U V/dilaton U V=potVN L (Q^2) (exp (2*U)) (exp (2*V)):=by
  have H:exp (2*U+V)=exp (2*U)*exp V:=exp_add _ _
  have E:exp (-2*U+3*V)= exp V*exp (2*V)/exp (2*U):=by
    rw [←exp_add,←exp_sub];congr 1;ring
  have D:exp (-2*U-3*V)=1/(exp (2*U)*exp V*(exp (2*V))):=by
    rw [←exp_add,←exp_add,one_div,←exp_neg];congr 1;ring
  have X:(exp (2*U))≠0:=(exp_pos _).ne'
  have Y:(exp (2*V))≠0:=(exp_pos _).ne'
  have Z:(exp V)≠0:=(exp_pos _).ne'
  unfold pot potU potV dilaton potN potUN potVN
  have V2:exp (2*V)=(exp V)^2:=by rw [←Real.exp_natCast_mul];norm_num
  rw [H,E,D,V2]
  constructor
  · field_simp [X,Y,Z] <;>ring
  constructor
  · field_simp [X,Y,Z] <;>ring
  · field_simp [X,Y,Z] <;>ring
theorem actual_attractor {L u w:ℝ}(hl:0<L)(hu:0<u)(he:AdS5CFT4.Moduli.EqualSpin.nonext u w=0):
    potN L ((throatQ L u w)^2) (throatX L u) (throatY L u)=0 ∧
    potUN L ((throatQ L u w)^2) (throatX L u) (throatY L u)=4/throatR2Sq L u ∧
    potVN L ((throatQ L u w)^2) (throatX L u) (throatY L u)=2/throatR2Sq L u:=by
  rw [throatQsq hl hu he]
  unfold potN potUN potVN throatX throatY throatR2Sq KerrExtreme.fiberSq KerrExtreme.radiusSq KerrExtreme.jSq
  refine ⟨?_,?_,?_⟩ <;>field_simp [hl.ne',hu.ne',show u+1≠0 by positivity,show 3*u+1≠0 by positivity] <;>ring
#print axioms potU_jet
#print axioms potV_jet
#print axioms actual_attractor
end AdS5CFT4.Gauge.KerrHopf
