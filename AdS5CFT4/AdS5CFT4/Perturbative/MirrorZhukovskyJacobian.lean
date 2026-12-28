import AdS5CFT4.Perturbative.MirrorZhukovskyChart
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Actual finite-g Jacobian between real mirror momentum and rescaled
spectral rapidity, including positive derivative at zero and at every
finite real momentum. The exact change of variables uses the previously
proved globally bijective physical sheet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorZhukovsky
open Real Set MeasureTheory
open MagnonRep.Mirror (massRadius radius_pos radius_square)
set_option backward.isDefEq.respectTransparency false

def d(Q:ℕ)(v:ℝ):ℝ:=(Q:ℝ)^2+v^2

def scale(G:ℝ)(Q:ℕ)(v:ℝ):ℝ:=Real.sqrt (1/G^2+4/d Q v)

def jac(G:ℝ)(Q:ℕ)(v:ℝ):ℝ:=(1/G^2+4*(Q:ℝ)^2/(d Q v)^2)/scale G Q v

theorem d_pos {Q:ℕ}(J:0<Q)(v:ℝ):0<d Q v:=by
  have Q0:0<(Q:ℝ):=by exact_mod_cast J
  unfold d
  positivity

theorem scale_pos {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):0<scale G Q v:=by
  unfold scale
  positivity [d_pos J v]

theorem scale_sq {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):
    scale G Q v^2=1/G^2+4/d Q v:=by
  unfold scale
  exact Real.sq_sqrt (by positivity [d_pos J v])

theorem actual_scale {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):
    uSpec G Q v=v*scale G Q v:=by
  have R:=radius_pos J v
  have A:(2*Real.cosh (h G Q v)/massRadius Q v)^2=1/G^2+4/d Q v:=by
    rw [div_pow,mul_pow,Real.cosh_sq,h_sinh]
    have D:=radius_square Q v
    change massRadius Q v^2=d Q v at D
    calc
      _=1/G^2+4/massRadius Q v^2:=by field_simp [H.ne',R.ne'] <;>ring
      _=_:=by rw [D]
  unfold scale
  rw [←A,Real.sqrt_sq (by positivity)]
  unfold uSpec
  ring

theorem jac_pos {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):0<jac G Q v:=by
  unfold jac
  positivity [scale_pos H J v,d_pos J v]

theorem actual_jacobian {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):
    HasDerivAt (uSpec G Q) (jac G Q v) v:=by
  have D0:0<d Q v:=d_pos J v
  have P:0<1/G^2+4/d Q v:=by positivity
  have S:=scale_pos H J v
  have D:HasDerivAt (d Q) (2*v) v:=by
    unfold d
    simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,id_eq,mul_one]
      using ((hasDerivAt_id v).pow 2).const_add ((Q:ℝ)^2)
  have K:HasDerivAt (fun x=>1/G^2+4/d Q x) ((0*d Q v-4*(2*v))/(d Q v)^2) v:=
    (((hasDerivAt_const v (4:ℝ)).div D D0.ne').const_add (1/G^2))
  have B:HasDerivAt (fun x=>1/G^2+4/d Q x) (-8*v/(d Q v)^2) v:=by
    convert K using 1 <;>ring
  have C:HasDerivAt (scale G Q) (1/(2*scale G Q v)*(-8*v/(d Q v)^2)) v:=
    (Real.hasDerivAt_sqrt P.ne').comp v B
  have F:HasDerivAt (fun x=>x*scale G Q x)
      (1*scale G Q v+v*(1/(2*scale G Q v)*(-8*v/(d Q v)^2))) v:=
    (hasDerivAt_id v).mul C
  have E:1*scale G Q v+v*(1/(2*scale G Q v)*(-8*v/(d Q v)^2))=jac G Q v:=by
    unfold jac
    apply (eq_div_iff S.ne').2
    calc
      _=scale G Q v^2-4*v^2/(d Q v)^2:=by field_simp [S.ne',D0.ne'] <;>ring
      _=_:=by rw [scale_sq H J];field_simp [H.ne',D0.ne'];unfold d;ring
  rw [E] at F
  rw [show uSpec G Q=(fun x=>x*scale G Q x) from funext (actual_scale H J)]
  exact F

theorem actual_measure {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(f:ℝ→ℝ):
    (∫u:ℝ,f u)=∫v:ℝ,jac G Q v*f (uSpec G Q v):=by
  have E:(uSpec G Q) '' (univ:Set ℝ)=univ:=by
    ext u
    constructor
    · intro _;trivial
    · intro _
      obtain ⟨v,V⟩:=u_surj H J u
      exact ⟨v,mem_univ _,V⟩
  have T:=integral_image_eq_integral_abs_deriv_smul (s:=univ) (f:=uSpec G Q)
    MeasurableSet.univ (fun v _=>(actual_jacobian H J v).hasDerivWithinAt)
    (fun _ _ _ _ E => (u_bijective H J).injective E) f
  rw [E,setIntegral_univ,setIntegral_univ] at T
  rw [T]
  apply integral_congr_ae
  filter_upwards with v
  rw [abs_of_pos (jac_pos H J v),smul_eq_mul]

#print axioms actual_jacobian
#print axioms actual_measure
end AdS5CFT4.Perturbative.MirrorZhukovsky
