import AdS5CFT4.Moduli.RGFGPWSuperpotential
/-! Exact FGPW two-active-field first-order phase plane, not a
numerically chosen interpolation. T=ρ⁶ and cCoord=cosh(2χ).
The region 1≤T≤2, 1≤cCoord≤(3T−1)/(T+1) has strictly inward
upper edge and no extra stationary points. Existence of the
regular heteroclinic is not inferred from these local signs. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.FGPW
open Real
def T(x:ℝ):ℝ:=R x^3
def cCoord(y:ℝ):ℝ:=cosh y
def tSpeed(L x y:ℝ):ℝ:=R x^2/L*(T x*(cCoord y-3)+(cCoord y+1))
def cSpeed(L x y:ℝ):ℝ:=(T x-2)/(L*R x)*(cCoord y^2-1)
theorem exact_phase {L u:ℝ}{X Y:ℝ→ℝ}(lp:0<L)
    (dx:HasDerivAt X (Ux L (X u) (Y u)) u)(dy:HasDerivAt Y (Uy L (X u) (Y u)) u):
    HasDerivAt (fun t=>T (X t)) (tSpeed L (X u) (Y u)) u ∧
    HasDerivAt (fun t=>cCoord (Y t)) (cSpeed L (X u) (Y u)) u:=by
  have sp:0<sqrt (6:ℝ):=by positivity
  have ss:(sqrt (6:ℝ))^2=6:=by norm_num
  have rp:=Rpos (X u)
  constructor
  · apply ((((R_jet (X u)).pow 3).comp u dx)).congr_deriv
    unfold tSpeed T cCoord Ux
    try simp only [Pi.pow_apply]
    field_simp [lp.ne',sp.ne',rp.ne']
    ring_nf;rw [ss];ring
  · apply ((hasDerivAt_cosh (Y u)).comp u dy).congr_deriv
    unfold cSpeed T cCoord Uy
    have e:sinh (Y u)^2=cosh (Y u)^2-1:=by nlinarith [cosh_sq_sub_sinh_sq (Y u)]
    rw [←e]
    field_simp [lp.ne',rp.ne'] <;>ring
def roof(t:ℝ):ℝ:=(3*t-1)/(t+1)
def region(x y:ℝ):Prop:=1≤T x∧T x≤2∧1≤cCoord y∧cCoord y≤roof (T x)
theorem phase_signs {L x y:ℝ}(lp:0<L)(h:region x y):
    tSpeed L x y≤0 ∧ cSpeed L x y≤0:=by
  obtain ⟨a,b,c,d⟩:=h
  have tp:0<T x+1:=by linarith
  unfold roof at d
  have tt:= (le_div_iff₀ tp).mp d
  constructor
  · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    nlinarith only [tt]
  · apply mul_nonpos_of_nonpos_of_nonneg
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity [Rpos x])
    · nlinarith only [c,sq_nonneg (cCoord y-1)]
theorem strict_interior {L x y:ℝ}(lp:0<L)(a:1<T x)(b:T x<2)(c:1<cCoord y)(d:cCoord y<roof (T x)):
    tSpeed L x y<0 ∧ cSpeed L x y<0:=by
  have tp:0<T x+1:=by linarith
  unfold roof at d
  have tt:= (lt_div_iff₀ tp).mp d
  constructor
  · apply mul_neg_of_pos_of_neg (by positivity [Rpos x])
    nlinarith only [tt]
  · apply mul_neg_of_neg_of_pos
    · exact div_neg_of_neg_of_pos (by linarith) (by positivity [Rpos x])
    · nlinarith only [c,sq_nonneg (cCoord y-1)]
theorem roof_jet {t:ℝ}(tp: -1<t):HasDerivAt roof (4/(t+1)^2) t:=by
  apply ((((hasDerivAt_id t).const_mul 3).sub_const 1).div ((hasDerivAt_id t).add_const 1) (show t+1≠0 by linarith)).congr_deriv
  simp only [id_eq];field_simp [show t+1≠0 by linarith] <;>ring
theorem upper_inward {L u:ℝ}{X Y:ℝ→ℝ}(lp:0<L)
    (dx:HasDerivAt X (Ux L (X u) (Y u)) u)(dy:HasDerivAt Y (Uy L (X u) (Y u)) u)
    (a:1<T (X u))(b:T (X u)<2)(edge:cCoord (Y u)=roof (T (X u))):
    HasDerivAt (fun t=>cCoord (Y t)-roof (T (X t))) (cSpeed L (X u) (Y u)) u ∧
      cSpeed L (X u) (Y u)<0:=by
  have tp:0<T (X u)+1:=by linarith
  have q:=exact_phase lp dx dy
  have tzero:tSpeed L (X u) (Y u)=0:=by unfold tSpeed;rw [edge,roof];field_simp [tp.ne'];ring
  constructor
  · simpa [tzero] using q.2.fun_sub ((roof_jet (show -1<T (X u) by linarith)).comp u q.1)
  · have c:1<cCoord (Y u):=by
      rw [edge,roof,lt_div_iff₀ tp];nlinarith
    apply mul_neg_of_neg_of_pos
    · exact div_neg_of_neg_of_pos (by linarith) (by positivity [Rpos (X u)])
    · nlinarith only [c,sq_nonneg (cCoord (Y u)-1)]
theorem only_phase_fixed_points {L x y:ℝ}(lp:0<L)(h:region x y)(tz:tSpeed L x y=0)(cz:cSpeed L x y=0):
    (T x=1∧cCoord y=1)∨(T x=2∧cCoord y=5/3):=by
  obtain ⟨a,b,c,d⟩:=h
  unfold tSpeed at tz
  unfold cSpeed at cz
  have tt: T x*(cCoord y-3)+(cCoord y+1)=0:=(mul_eq_zero.mp tz).resolve_left (ne_of_gt (by positivity [Rpos x]))
  have cc:(T x-2=0)∨(cCoord y^2-1=0):=by
    rcases mul_eq_zero.mp cz with e|e
    · exact Or.inl ((div_eq_zero_iff.mp e).resolve_right (ne_of_gt (by positivity [Rpos x])))
    · exact Or.inr e
  rcases cc with e|e
  · have t:T x=2:=by linarith
    rw [t] at tt
    exact Or.inr ⟨t,by linarith⟩
  · have k:cCoord y=1:=by nlinarith [c,e]
    rw [k] at tt
    exact Or.inl ⟨by linarith,k⟩
#print axioms exact_phase
#print axioms upper_inward
#print axioms only_phase_fixed_points
end AdS5CFT4.Moduli.RGWall.FGPW
