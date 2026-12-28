import AdS5CFT4.Gauge.VaidyaKGGeometry
/-! Actual real standing-wave quadrature pair in the original
AdS5 Vaidya scalar action. The two fields Φ(v,r)cos(kx) and
Φ(v,r)sin(kx) have exactly the same summed kinetic contraction
as one Fourier amplitude, with a true k² transverse term and
no spatial averaging or assumed equation of motion. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Matrix
open AdS5CFT4.Gauge.CartanChiral (Idx Pnt spaceD)
open AdS5CFT4.Gauge.Vaidya (f fr fv)
def cosineMode (φ:ℝ→ℝ→ℝ)(k:ℝ)(P:Pnt):ℝ:=φ (P 0) (P 1)*cos (k*P 2)
def sineMode (φ:ℝ→ℝ→ℝ)(k:ℝ)(P:Pnt):ℝ:=φ (P 0) (P 1)*sin (k*P 2)
def cosJet (φ a b k x:ℝ):Idx→ℝ:=![a*cos (k*x),b*cos (k*x),-k*φ*sin (k*x),0,0]
def sinJet (φ a b k x:ℝ):Idx→ℝ:=![a*sin (k*x),b*sin (k*x),k*φ*cos (k*x),0,0]
theorem actual_cos_jet {φ:ℝ→ℝ→ℝ}{P:Pnt}{a b:ℝ}(k:ℝ)
    (A:HasDerivAt (fun v=>φ v (P 1)) a (P 0))(B:HasDerivAt (φ (P 0)) b (P 1))(i:Idx):
    spaceD (cosineMode φ k) P i=cosJet (φ (P 0) (P 1)) a b k (P 2) i:=by
  have C:HasDerivAt (fun x:ℝ=>φ (P 0) (P 1)*cos (k*x)) (-k*φ (P 0) (P 1)*sin (k*P 2)) (P 2):=by
    apply ((((hasDerivAt_id' (P 2)).const_mul k).cos).const_mul (φ (P 0) (P 1))).congr_deriv
    ring
  fin_cases i <;>norm_num [spaceD,cosineMode,cosJet,Function.update_apply,(A.mul_const _).deriv,(B.mul_const _).deriv,C.deriv,deriv_const]
theorem actual_sin_jet {φ:ℝ→ℝ→ℝ}{P:Pnt}{a b:ℝ}(k:ℝ)
    (A:HasDerivAt (fun v=>φ v (P 1)) a (P 0))(B:HasDerivAt (φ (P 0)) b (P 1))(i:Idx):
    spaceD (sineMode φ k) P i=sinJet (φ (P 0) (P 1)) a b k (P 2) i:=by
  have C:HasDerivAt (fun x:ℝ=>φ (P 0) (P 1)*sin (k*x)) (k*φ (P 0) (P 1)*cos (k*P 2)) (P 2):=by
    apply ((((hasDerivAt_id' (P 2)).const_mul k).sin).const_mul (φ (P 0) (P 1))).congr_deriv
    ring
  fin_cases i <;>norm_num [spaceD,sineMode,sinJet,Function.update_apply,(A.mul_const _).deriv,(B.mul_const _).deriv,C.deriv,deriv_const]
def rawSquare (L m r M2 value:ℝ)(j:Idx→ℝ):ℝ:=
  -(sqrt (-(g L m r).det))/2*((∑i:Idx,∑l:Idx,gi L m r i l*j i*j l)+M2*value^2)
def action (L m r k M2 value a b:ℝ):ℝ:=
  -weight L r/2*(2*a*b+f L m r*b^2+massTerm L r k M2*value^2)
theorem quadrature_density {L m r:ℝ}(lp:0<L)(rp:0<r)(M2 k value a b x:ℝ):
    rawSquare L m r M2 (value*cos (k*x)) (cosJet value a b k x)+
    rawSquare L m r M2 (value*sin (k*x)) (sinJet value a b k x)=
    action L m r k M2 value a b:=by
  unfold rawSquare action
  rw [actual_volume lp rp]
  simp_rw [actual_gi]
  norm_num [Fin.sum_univ_succ,cosJet,sinJet,massTerm]
  have E:cos (k*x)^2+sin (k*x)^2=1:=cos_sq_add_sin_sq _
  linear_combination (-weight L r/2*(2*a*b+f L m r*b^2+(M2+L^2/r^2*k^2)*value^2))*E
def originalAction (L M2:ℝ)(mass:ℝ→ℝ)(φ:Pnt→ℝ)(P:Pnt):ℝ:=
  rawSquare L (mass (P 0)) (P 1) M2 (φ P) (fun i=>spaceD φ P i)
theorem true_mode_action {L M2 k:ℝ}{mass:ℝ→ℝ}{φ:ℝ→ℝ→ℝ}{P:Pnt}{a b:ℝ}(lp:0<L)(rp:0<P 1)
    (A:HasDerivAt (fun v=>φ v (P 1)) a (P 0))(B:HasDerivAt (φ (P 0)) b (P 1)):
    originalAction L M2 mass (cosineMode φ k) P+originalAction L M2 mass (sineMode φ k) P=
      action L (mass (P 0)) (P 1) k M2 (φ (P 0) (P 1)) a b:=by
  unfold originalAction cosineMode sineMode
  change rawSquare L (mass (P 0)) (P 1) M2 (φ (P 0) (P 1)*cos (k*P 2)) (fun i=>spaceD (cosineMode φ k) P i)+
    rawSquare L (mass (P 0)) (P 1) M2 (φ (P 0) (P 1)*sin (k*P 2)) (fun i=>spaceD (sineMode φ k) P i)=_
  simp_rw [actual_cos_jet k A B,actual_sin_jet k A B]
  exact quadrature_density lp rp M2 k _ _ _ _
def momentumV (L r b:ℝ):ℝ:=-weight L r*b
def momentumR (L m r a b:ℝ):ℝ:=-weight L r*(a+f L m r*b)
def force (L r k M2 value:ℝ):ℝ:=-weight L r*massTerm L r k M2*value
theorem actual_variation (L m r k M2 value a b q qv qr:ℝ):
    HasDerivAt (fun η=>action L m r k M2 (value+η*q) (a+η*qv) (b+η*qr))
      (force L r k M2 value*q+momentumV L r b*qv+momentumR L m r a b*qr) 0:=by
  unfold action force momentumV momentumR
  have J(v s:ℝ):HasDerivAt (fun η:ℝ=>v+η*s) s 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const s).const_add v
  have P:=((J a qv).const_mul 2).fun_mul (J b qr)
  have Q:=((J b qr).pow 2).const_mul (f L m r)
  have R:=((J value q).pow 2).const_mul (massTerm L r k M2)
  apply (((P.fun_add Q).fun_add R).const_mul (-weight L r/2)).congr_deriv
  simp only [zero_mul,add_zero]
  ring
#print axioms true_mode_action
#print axioms actual_variation
end AdS5CFT4.Gauge.VaidyaKG
