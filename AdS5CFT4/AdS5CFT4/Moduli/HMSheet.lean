import AdS5CFT4.Moduli.HMTurning
/-! A regular spacelike profile in the black-hole interior and across the
future horizon. No division by the blackening lapse at the horizon and
no absolute-value cusp at the turn: S(a,y) is the *signed* radial momentum. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real Filter Set Black Trailing
open scoped Topology
def areaElement (a y:ℝ):ℝ:=2*(depth a y)^4/tipD a y
def clockElement (a y:ℝ):ℝ:=areaElement a y/(S a y+eng a)
def chart (a y:ℝ):Prop:=0<S a y+eng a
theorem right_chart {a:ℝ}(h:a∈Ioo critical 1){y:ℝ}(hy:0≤y):chart a y:=
  add_pos_of_nonneg_of_pos (mul_nonneg hy (tipD_pos h.1 y).le) (eng_pos h)
theorem area_pos {a:ℝ}(h:critical<a)(y:ℝ):0<areaElement a y:=by unfold areaElement;positivity [tipD_pos h y,depth_pos h y]
theorem curve_regular {a:ℝ}(h:a∈Ioo critical 1){y:ℝ}(ch:chart a y):
    action ((depth a y)^2) (unscaledF (depth a y)) (clockElement a y) (2*y)=areaElement a y ∧
    pClock ((depth a y)^2) (unscaledF (depth a y)) (clockElement a y) (2*y)=eng a ∧
    pRadius ((depth a y)^2) (unscaledF (depth a y)) (clockElement a y) (2*y)=(depth a y)^4/(S a y+eng a):=by
  let x:=depth a y;let s:=S a y;let u:=eng a;let d:=areaElement a y;let F:=unscaledF x
  have px:0<x:=depth_pos h.1 y;have pd:0<d:=area_pos h.1 y;have H:0<s+u:=ch
  have e:s^2=u^2+(x^2)^2*F:=by
    rw [signed_identity h y];change u^2+x^6-x^2=u^2+(x^2)^2*(x^2-1/x^2);field_simp [px.ne'] <;> ring
  have ⟨n,_,v,r⟩:=oriented_branch (sq_pos_of_pos px) H e
  have eq:2*y=d*(s/(x^2)^2):=by
    dsimp [d,s,x,areaElement,S];field_simp [(depth_pos h.1 y).ne',(tipD_pos h.1 y).ne'] <;> ring
  have nf:normF F (d/(s+u)) (2*y)=d^2/(x^2)^2:=by
    rw [eq,show normF F (d/(s+u)) (d*(s/(x^2)^2))=d^2*normF F (1/(s+u)) (s/(x^2)^2) by unfold normF;ring,n];ring
  have root:sqrt (normF F (d/(s+u)) (2*y))=d/x^2:=by rw [nf,sqrt_div (sq_nonneg _),sqrt_sq pd.le,sqrt_sq (sq_nonneg _)]
  change action (x^2) F (d/(s+u)) (2*y)=d ∧ pClock (x^2) F (d/(s+u)) (2*y)=u ∧ pRadius (x^2) F (d/(s+u)) (2*y)=x^4/(s+u)
  simp only [action,pClock,pRadius,root];rw [eq];constructor
  · field_simp [px.ne']
  · constructor
    · field_simp [px.ne',pd.ne',H.ne'];nlinarith only [e]
    · field_simp [px.ne',pd.ne',H.ne'] <;> ring
theorem actual_radius_deriv (a y:ℝ):HasDerivAt (depth a) (2*y) y:=by apply (((hasDerivAt_id y).pow 2).const_add a).congr_deriv;simp
theorem signed_diff {a:ℝ}(h:a∈Ioo critical 1)(y:ℝ):DifferentiableAt ℝ (S a) y:=by
  unfold S tipD;apply DifferentiableAt.mul differentiableAt_id;apply DifferentiableAt.sqrt _ (d_positive h.1 y).ne';unfold d2 depth;fun_prop
theorem signed_deriv {a:ℝ}(h:a∈Ioo critical 1)(y:ℝ):HasDerivAt (S a) ((6*(depth a y)^5-2*(depth a y))/tipD a y) y:=by
  have pos:=tipD_pos h.1 y
  by_cases n:y=0
  · subst y;have q:DifferentiableAt ℝ (tipD a) 0:=by
      apply DifferentiableAt.sqrt _ (d_positive h.1 0).ne';unfold d2 depth;fun_prop
    apply ((hasDerivAt_id 0).mul q.hasDerivAt).congr_deriv
    have R:tipD a 0^2=d2 a 0:=sq_sqrt (d_positive h.1 0).le
    simp only [id_eq,zero_mul,add_zero,one_mul];field_simp [pos.ne'];rw [R];simp [d2,eps,depth];ring
  · let z:=deriv (S a) y
    have ss:=((signed_diff h y).hasDerivAt).pow 2
    have dx:=actual_radius_deriv a y
    have D:=((((dx.pow 6).const_add ((eng a)^2)).sub (dx.pow 2)))
    have funs : (fun t=>(S a t)^2)=fun t=>eng a^2+(depth a t)^6-(depth a t)^2:=funext (signed_identity h)
    have Z:=ss.unique (D.congr_of_eventuallyEq (Filter.Eventually.of_forall (signed_identity h)))
    apply (signed_diff h y).hasDerivAt.congr_deriv
    change 2*(S a y)^(2-1)*deriv (S a) y=_ at Z
    simp only [Nat.reduceSub,pow_one,S] at Z;dsimp at Z;field_simp [pos.ne'];apply mul_left_cancel₀ n
    linear_combination Z/2
#print axioms curve_regular
#print axioms signed_deriv
end AdS5CFT4.Moduli.HM
