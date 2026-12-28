import AdS5CFT4.Protected.EinsteinShearGreen
/-! # A closed propagating Einstein shear shape in two transverse boundary coordinates
H=zψ conjugates the shear equation to an auxiliary hyperbolic-three scalar
at mass²=3. The geodesic expression e^(−2ℓ)/sinhℓ is an ordinary function of
x=coshℓ>1. Both derivatives and the differential equation are checked. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearChord
open Real MeasureTheory Filter Set
open scoped Topology
def d (x:ℝ):=√(x^2-1)
def F (x:ℝ):=(2*x^2-1)/d x-2*x
def F₁ (x:ℝ):=(2*x^3-3*x)/(d x)^3-2
def F₂ (x:ℝ):=3/(d x)^5
lemma dp {x:ℝ} (h:1<x):0<d x:=sqrt_pos.mpr (by nlinarith)
lemma dsq {x:ℝ} (h:1≤x):d x^2=x^2-1:=sq_sqrt (by nlinarith)
lemma times {x:ℝ} (h:1≤x):(x-d x)*(x+d x)=1:=by nlinarith only [dsq h]
lemma from_geodesic {x:ℝ} (h:1<x):F x=1/(d x*(x+d x)^2):=by
  have D:=dp h;have T:=times h.le;have Q:=dsq h.le
  have K:(2*x^2-1)-2*x*d x=(x-d x)^2:=by nlinarith only [Q]
  unfold F
  calc _=((2*x^2-1)-2*x*d x)/d x:=by field_simp [D.ne']
       _=(x-d x)^2/d x:=by rw [K]
       _=_:=by field_simp [D.ne',show x+d x≠0 by linarith];nlinarith only [congrArg (fun z:ℝ=>z^2) T]
lemma Fpos {x:ℝ} (h:1<x):0<F x:=by
  rw [from_geodesic h];have D:=dp h
  exact one_div_pos.mpr (mul_pos D (sq_pos_of_pos (by linarith)))
lemma dd {x:ℝ} (h:1<x):HasDerivAt d (x/d x) x:=by
  have H:=((hasDerivAt_pow 2 x).sub_const 1).sqrt (by dsimp;nlinarith : (fun y:ℝ=>y^2-1) x≠0)
  unfold d;convert H using 1 <;> first | rfl | (dsimp;ring)
theorem fprime {x:ℝ} (h:1<x):HasDerivAt F (F₁ x) x:=by
  have H:=((((hasDerivAt_pow 2 x).const_mul 2).sub_const 1).div (dd h) (dp h).ne').sub ((hasDerivAt_id x).const_mul 2)
  apply H.congr_deriv;unfold F₁;simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [(dp h).ne'];nlinarith only [congrArg (fun t:ℝ=>4*x*t) (dsq h.le)]
theorem fsecond {x:ℝ} (h:1<x):HasDerivAt F₁ (F₂ x) x:=by
  have H:=((((hasDerivAt_pow 3 x).const_mul 2).sub ((hasDerivAt_id x).const_mul 3)).div ((dd h).pow 3) (pow_ne_zero 3 (dp h).ne')).sub_const 2
  apply H.congr_deriv;unfold F₂;simp only [Pi.pow_apply,Pi.sub_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [(dp h).ne'];ring_nf
  nlinarith [dsq h.le,congrArg (fun t:ℝ=>t^2) (dsq h.le),congrArg (fun t:ℝ=>x^2*t) (dsq h.le),congrArg (fun t:ℝ=>x^2*t^2) (dsq h.le)]
theorem homogeneous {x:ℝ} (h:1<x):(x^2-1)*F₂ x+3*x*F₁ x-3*F x=0:=by
  unfold F F₁ F₂;field_simp [(dp h).ne'];ring_nf
  nlinarith [dsq h.le,congrArg (fun t:ℝ=>t^2) (dsq h.le),congrArg (fun t:ℝ=>x^2*t) (dsq h.le),
    congrArg (fun t:ℝ=>x^2*t^2) (dsq h.le),congrArg (fun t:ℝ=>x^4*t) (dsq h.le)]
end AdS5CFT4.Protected.Witten.ShearChord
#print axioms AdS5CFT4.Protected.Witten.ShearChord.homogeneous
