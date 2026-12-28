import AdS5CFT4.Perturbative.GKPLameModes

/-! The positive periodic dn solution gives an actual
ground-state transform on the entire real C¹ periodic
test class. This excludes a lower eigenvalue in the
selected self-adjoint transverse sector without claiming
the complete Bloch/periodic multiplicity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real MeasureTheory Set Filter
open scoped Topology Interval

def logDeriv(p:Modulus)(x:ℝ):ℝ:=deriv (dn p) x/dn p x

theorem logder_jet(p:Modulus)(x:ℝ):
    HasDerivAt (logDeriv p) (potential p x-p.k^2-logDeriv p x^2) x:=by
  have D:HasDerivAt (dn p) (deriv (dn p) x) x:=by
    rw [(dn_jet p x).deriv]
    exact dn_jet p x
  have J:=(dn_second p x).div D (dn_pos p x).ne'
  have E:potential p x-p.k^2-logDeriv p x^2=
      (((potential p x-p.k^2)*dn p x*dn p x-deriv (dn p) x*deriv (dn p) x)/dn p x^2):=by
    unfold logDeriv
    field_simp [(dn_pos p x).ne']
    <;> ring
  rw [E]
  exact J

theorem logder_period(p:Modulus)(x:ℝ):logDeriv p (x+halfPeriod p)=logDeriv p x:=by
  unfold logDeriv
  rw [(dn_jet p _).deriv,(dn_jet p x).deriv,sn_antiperiod,cn_antiperiod,dn_period]
  ring

def shiftedEnergy(p:Modulus)(f v:ℝ→ℝ)(x:ℝ):ℝ:=
  v x^2+(potential p x-p.k^2)*f x^2
def squareEnergy(p:Modulus)(f v:ℝ→ℝ)(x:ℝ):ℝ:=(v x-logDeriv p x*f x)^2
def boundaryDeriv(p:Modulus)(f v:ℝ→ℝ)(x:ℝ):ℝ:=
  (potential p x-p.k^2-logDeriv p x^2)*f x^2+logDeriv p x*(2*f x*v x)

theorem boundary_derivative(p:Modulus){f v:ℝ→ℝ}(F:∀x,HasDerivAt f (v x) x)(x:ℝ):
    HasDerivAt (fun y=>logDeriv p y*f y^2) (boundaryDeriv p f v x) x:=by
  convert (logder_jet p x).mul ((F x).pow 2) using 1
  unfold boundaryDeriv
  norm_num

theorem square_identity(p:Modulus)(f v:ℝ→ℝ)(x:ℝ):
    shiftedEnergy p f v x=squareEnergy p f v x+boundaryDeriv p f v x:=by
  unfold shiftedEnergy squareEnergy boundaryDeriv
  ring

theorem ground_form_identity(p:Modulus){f v:ℝ→ℝ}(F:∀x,HasDerivAt f (v x) x)
    (V:Continuous v)(P:f (halfPeriod p)=f 0):
    (∫x in 0..halfPeriod p,shiftedEnergy p f v x)=(∫x in 0..halfPeriod p,squareEnergy p f v x):=by
  have C:Continuous f:=continuous_iff_continuousAt.mpr (fun x=>(F x).continuousAt)
  have W:Continuous (logDeriv p):=continuous_iff_continuousAt.mpr (fun x=>(logder_jet p x).continuousAt)
  have U:Continuous (potential p):=continuous_const.mul
    ((continuous_iff_continuousAt.mpr (fun x=>(sn_jet p x).continuousAt)).pow 2)
  have A:Continuous (squareEnergy p f v):=by
    unfold squareEnergy
    exact (V.sub (W.mul C)).pow 2
  have B:Continuous (boundaryDeriv p f v):=by
    unfold boundaryDeriv
    exact (((U.sub continuous_const).sub (W.pow 2)).mul (C.pow 2)).add
      (W.mul ((continuous_const.mul C).mul V))
  simp_rw [square_identity]
  rw [intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=halfPeriod p)
      (fun x _=>boundary_derivative p F x) (B.intervalIntegrable _ _)]
  have J:=logder_period p 0
  rw [zero_add] at J
  rw [P,J,sub_self,add_zero]

theorem ground_form_nonneg(p:Modulus){f v:ℝ→ℝ}(F:∀x,HasDerivAt f (v x) x)
    (V:Continuous v)(P:f (halfPeriod p)=f 0):
    0≤∫x in 0..halfPeriod p,shiftedEnergy p f v x:=by
  rw [ground_form_identity p F V P]
  exact intervalIntegral.integral_nonneg_of_forall (half_period_pos p).le (fun x=>sq_nonneg _)

theorem dn_ground_saturates(p:Modulus):
    (∫x in 0..halfPeriod p,shiftedEnergy p (dn p) (deriv (dn p)) x)=0:=by
  have V:Continuous (deriv (dn p)):=continuous_iff_continuousAt.mpr (fun x=>(dn_second p x).continuousAt)
  have P:=dn_period p 0
  rw [zero_add] at P
  have F(x:ℝ):HasDerivAt (dn p) (deriv (dn p) x) x:=by rw [(dn_jet p x).deriv];exact dn_jet p x
  rw [ground_form_identity p F V P]
  have E:squareEnergy p (dn p) (deriv (dn p))=fun _=>0:=by
    funext x
    unfold squareEnergy logDeriv
    rw [div_mul_cancel₀ _ (dn_pos p x).ne',sub_self,zero_pow]
    norm_num
  rw [E]
  simp

#print axioms ground_form_identity
#print axioms ground_form_nonneg
#print axioms dn_ground_saturates
end AdS5CFT4.Perturbative.GKP.Lame
