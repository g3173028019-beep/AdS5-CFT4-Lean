import AdS5CFT4.Gauge.CartanChiralForms
/-! Actual Maxwell quadratic contraction in the STU geometry with
the Cartan scalar kinetic factor X₁⁻². Evaluate from both inverse
metrics of the original STU line element; the radial and transverse
response coefficients are not introduced as arbitrary transport fits. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real AdS5CFT4.Moduli.STU
def slot (i:Idx):Ix:=![Ix.t,Ix.r,Ix.x 0,Ix.x 1,Ix.x 2] i
def inv5 (U V W:ℝ) (i j:Idx):ℝ:=inverse U V W (slot i) (slot j)
def diagInv (U V W:ℝ) (i:Idx):ℝ:=
  if i=0 then -exp (-2*U) else if i=1 then exp (-2*V) else exp (-2*W)
theorem inverse_diagonal (U V W:ℝ) (i j:Idx):
    inv5 U V W i j=if i=j then diagInv U V W i else 0:=by
  fin_cases i <;>fin_cases j <;>rfl
def raiseTwo (U V W:ℝ) (F:Two) (i j:Idx):ℝ:=
  ∑a:Idx,∑b:Idx,inv5 U V W i a*inv5 U V W j b*F a b
theorem raiseTwo_actual (U V W:ℝ) (F:Two) (i j:Idx):
    raiseTwo U V W F i j=diagInv U V W i*diagInv U V W j*F i j:=by
  unfold raiseTwo
  simp_rw [inverse_diagonal]
  simp [ite_mul,mul_ite,Finset.sum_ite_eq]
def rawWeight (U V W χ:ℝ):ℝ:=volume U V W*exp (-2*χ)
def radialK (U V W χ:ℝ):ℝ:=rawWeight U V W χ*exp (-2*V)*exp (-2*W)
def transverseK (U V W χ:ℝ):ℝ:=rawWeight U V W χ*exp (-2*W)*exp (-2*W)
def originalMaxwell (U V W χ:ℝ) (F:Two):ℝ:=
  -(rawWeight U V W χ)/4*(∑i:Idx,∑j:Idx,F i j*raiseTwo U V W F i j)
theorem original_response_kinetic (U V W χ p s:ℝ):
    originalMaxwell U V W χ (responseForm p s)=
      -radialK U V W χ*p^2/2-transverseK U V W χ*s^2/2:=by
  unfold originalMaxwell radialK transverseK
  simp_rw [raiseTwo_actual]
  norm_num [Fin.sum_univ_succ,diagInv,responseForm,ePair]
  ring
theorem actual_kinetic_density {a:ℝ→ℝ→ℝ} {P:Pnt} {p s:ℝ}
    (Ar:HasDerivAt (fun t=>a t (P 2)) p (P 1)) (Ax:HasDerivAt (a (P 1)) s (P 2))
    (U V W χ:ℝ):
    originalMaxwell U V W χ (exterior (A1 a) P)=
      -radialK U V W χ*p^2/2-transverseK U V W χ*s^2/2:=by
  have E:exterior (A1 a) P=responseForm p s:=by funext i j;exact A1_exterior Ar Ax i j
  rw [E,original_response_kinetic]
theorem K_positive (U V W χ:ℝ):0<radialK U V W χ:=by unfold radialK rawWeight volume;positivity [exp_pos]
theorem radialK_exp (U V W χ:ℝ):radialK U V W χ=exp (U-V+W-2*χ):=by
  unfold radialK rawWeight volume
  rw [←exp_add,←exp_add,←exp_add]
  congr 1;ring
theorem STU_radialK {Q:Charge} {M L r:ℝ} (lp:0<L) (rp:0<r) (qp:∀i,0≤Q i)
    (dp:0<D Q M r) (i:Fin 3):
    radialK (U Q M L r) (V Q M L r) (W Q L r) (lX Q i r)=
      D Q M r*(B Q r i)^2/(L^3*r*P Q r):=by
  rw [radialK_exp]
  unfold U V W lX
  rw [show log (D Q M r)/2-log L-log (P Q r)/3-
    (-log (D Q M r)/2+log L+log r+log (P Q r)/6)+
      (log (P Q r)/6-log L)-2*(log (P Q r)/3-log (B Q r i))=
    log (D Q M r)+2*log (B Q r i)-(3*log L+log r+log (P Q r)) by ring]
  rw [exp_sub,exp_add,exp_add,exp_add,exp_log dp,exp_log rp,exp_log (Ppos rp qp)]
  have E:exp (2*log (B Q r i))=(B Q r i)^2:=by rw [two_mul,exp_add,exp_log (Bpos rp qp i),pow_two]
  have F:exp (3*log L)=L^3:=by
    calc _=exp (log L)^3:=by rw [←exp_natCast_mul];norm_num
         _=_:=by rw [exp_log lp]
  rw [E,F]
#print axioms original_response_kinetic
#print axioms actual_kinetic_density
#print axioms STU_radialK
end AdS5CFT4.Gauge.CartanChiral
