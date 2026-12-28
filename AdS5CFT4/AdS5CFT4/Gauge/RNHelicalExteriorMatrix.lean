import AdS5CFT4.Gauge.RNHelicalExteriorRows
/-! True constant real symmetric system from ξ=ψ−6qu²φ
and ξ=√3 k W, k≠0. The actual u² source-free UV shape
removes the common potential 2 Bd/u. Minimal gauged α=1/2√3. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelicalExterior
open Real Complex Set
def A(q k:ℝ):ℝ:=8*(1+q^2)-4*q*k
def b(q k:ℝ):ℝ:=2*Real.sqrt 3*q*k
def rescale(k:ℝ):ℝ:=Real.sqrt 3*k
theorem rescale_ne{k:ℝ}(hk:k≠0):rescale k≠0:=by
  unfold rescale
  exact mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hk
theorem minimalCS:8*Real.sqrt 3*(1/(2*Real.sqrt 3))=4:=by
  have N:Real.sqrt (3:ℝ)≠0:=Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [N] <;>ring
def base(q k u:ℝ)(s U DU DDU:ℂ):ℂ:=
  (B q u:ℝ)*DDU+(Bd q u+3*B q u/u:ℝ)*DU-(s^2/(B q u:ℂ)+(k^2:ℝ))*U
def smfirst(q k u:ℝ)(s X DX DDX Y:ℂ):ℂ:=
  base q k u s X DX DDX-(u^2:ℝ)*((A q k:ℝ)*X+(b q k:ℝ)*Y)
def smsecond(q k u:ℝ)(s X Y DY DDY:ℂ):ℂ:=
  base q k u s Y DY DDY-(u^2:ℝ)*(b q k:ℝ)*X
def l0(u:ℝ)(U:ℂ):ℂ:=(u^2:ℝ)*U
def l1(u:ℝ)(U DU:ℂ):ℂ:=(u^2:ℝ)*DU+(2*u:ℝ)*U
def l2(u:ℝ)(U DU DDU:ℂ):ℂ:=(u^2:ℝ)*DDU+(4*u:ℝ)*DU+2*U
theorem lift_jets{U DU:ℝ→ℂ}{DDU:ℂ}{u:ℝ}(D:HasDerivAt U (DU u) u)
    (F:HasDerivAt DU DDU u):
    HasDerivAt (fun t=>l0 t (U t)) (l1 u (U u) (DU u)) u ∧
    HasDerivAt (fun t=>l1 t (U t) (DU t)) (l2 u (U u) (DU u) DDU) u:=by
  have P:= (hasDerivAt_pow 2 u).ofReal_comp
  have J:=((hasDerivAt_id' u).const_mul 2).ofReal_comp
  refine ⟨?_,?_⟩
  · apply (P.fun_mul D).congr_deriv
    unfold l1
    norm_num;push_cast;ring
  · apply ((P.fun_mul F).add (J.fun_mul D)).congr_deriv
    unfold l2
    norm_num;push_cast;ring
theorem lift_first(q k:ℝ){u:ℝ}(hu:0<u)(s X DX DDX Y:ℂ):
    first q k (1/(2*Real.sqrt 3)) u (Complex.I*s)
      (l0 u X) (l1 u X DX) (l2 u X DX DDX) ((rescale k:ℝ)*l0 u Y)
      = (u^2:ℝ)*smfirst q k u s X DX DDX Y:=by
  unfold first rad l0 l1 l2 smfirst base A b rescale
  rw [show 8*Real.sqrt 3*(1/(2*Real.sqrt 3))=4 from minimalCS]
  push_cast
  rw [mul_pow,Complex.I_sq]
  unfold Bd
  push_cast
  field_simp [ofReal_ne_zero.mpr hu.ne'];ring
theorem lift_second(q k:ℝ){u:ℝ}(hu:0<u)(s X Y DY DDY:ℂ):
    second q k u (Complex.I*s)
      (l0 u X) ((rescale k:ℝ)*l0 u Y) ((rescale k:ℝ)*l1 u Y DY)
      ((rescale k:ℝ)*l2 u Y DY DDY) =
      ((rescale k*u^2:ℝ):ℂ)*smsecond q k u s X Y DY DDY:=by
  have E:(Real.sqrt (3:ℝ):ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(3:ℝ))
  unfold second rad l0 l1 l2 smsecond base b rescale
  push_cast
  rw [mul_pow,Complex.I_sq]
  unfold Bd
  push_cast
  field_simp [ofReal_ne_zero.mpr hu.ne']
  ring_nf
  rw [E]
  ring
#print axioms lift_jets
#print axioms lift_first
#print axioms lift_second
end AdS5CFT4.Gauge.RNHelicalExterior
