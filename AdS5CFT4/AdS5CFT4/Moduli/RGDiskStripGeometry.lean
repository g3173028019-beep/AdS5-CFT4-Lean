import AdS5CFT4.Moduli.RGDiskTTNorm
import Mathlib.LinearAlgebra.Matrix.Notation
/-! Actual conformal-metric strip graph in the n=2 Coulomb disk wall.
Coordinate z is the same physical Liouville coordinate as the TT norm.
We retain the induced three-dimensional spatial Gram and the true
conserved x-momentum of its RT density. -/
noncomputable section
set_option maxRecDepth 4000
namespace AdS5CFT4.Moduli.RGWall.Disk.CB.Strip
open Real Matrix Set
open scoped BigOperators
def warp3(L a z:ℝ):ℝ:=exp (3*AC L a z)
def stripTangent(p:ℝ):Matrix (Fin 3) (Fin 5) ℝ:=
  !![0,p,0,0,1;0,0,1,0,0;0,0,0,1,0]
def conformalMetric(L a z:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  Matrix.diagonal (fun i=>if i=0 then -exp (2*AC L a z) else exp (2*AC L a z))
def gram(L a z p:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  stripTangent p * conformalMetric L a z * (stripTangent p)ᵀ
def density(L a z p:ℝ):ℝ:=sqrt (gram L a z p).det
theorem actual_gram(L a z p:ℝ):
    gram L a z p=Matrix.diagonal ![exp (2*AC L a z)*(1+p^2),exp (2*AC L a z),exp (2*AC L a z)]:=by
  ext i j
  unfold gram conformalMetric
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  fin_cases i <;>fin_cases j <;>
    norm_num [stripTangent,Matrix.diagonal_apply,Fin.ext_iff] <;>ring
theorem true_density(L a z p:ℝ):density L a z p=warp3 L a z*sqrt (1+p^2):=by
  rw [density,actual_gram,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  have h:exp (2*AC L a z)=exp (AC L a z)^2:=by rw [two_mul,exp_add,pow_two]
  have e:exp (3*AC L a z)=exp (AC L a z)^3:=by rw [←exp_nat_mul];norm_num
  rw [h,warp3,e]
  calc
    _=sqrt ((exp (AC L a z)^3)^2*(1+p^2)):=by congr 1;ring
    _=_:=by rw [sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
theorem momentum(L a z p:ℝ):HasDerivAt (density L a z) (warp3 L a z*p/sqrt (1+p^2)) p:=by
  rw [funext (true_density L a z)]
  apply ((((hasDerivAt_pow 2 p).const_add 1).sqrt (show 1+p^2≠0 by positivity)).const_mul (warp3 L a z)).congr_deriv
  field_simp [(sqrt_pos.mpr (show 0<1+p^2 by positivity)).ne'] <;>ring
theorem AC1_posderiv {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):0<AC2 L a z:=by
  unfold AC2
  have sp:=sinh_pos_iff.mpr (mul_pos (kpos lp ap) zp)
  positivity [kpos lp ap]
theorem AC1_increasing {L a:ℝ}(lp:0<L)(ap:0<a):StrictMonoOn (AC1 L a) (Ioi 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro z hz;exact (AC1_jet lp ap hz).continuousAt.continuousWithinAt
  · intro z hz
    have hp:0<z:=by simpa using hz
    rw [(AC1_jet lp ap hp).deriv];exact AC1_posderiv lp ap hp
theorem AC1_negative_bound {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    2*k L a < -3*AC1 L a z:=by
  have tp:=mul_pos (kpos lp ap) zp
  have sp:=sinh_pos_iff.mpr tp
  have cp:=cosh_pos (k L a*z)
  have s_lt_c:sinh (k L a*z)<cosh (k L a*z):=by
    have e:=cosh_sq_sub_sinh_sq (k L a*z)
    nlinarith [sq_nonneg (cosh (k L a*z)-sinh (k L a*z))]
  have h1: sinh (k L a*z)/(cosh (k L a*z))<1:=(div_lt_iff₀ cp).mpr (by simpa using s_lt_c)
  have h2:1<cosh (k L a*z)/sinh (k L a*z):=(lt_div_iff₀ sp).mpr (by simpa using s_lt_c)
  have e:k L a*(sinh (k L a*z)/(3*cosh (k L a*z))-cosh (k L a*z)/sinh (k L a*z))=
      k L a/3*(sinh (k L a*z)/cosh (k L a*z)-3*(cosh (k L a*z)/sinh (k L a*z))) :=by ring
  unfold AC1;rw [e]
  have val:sinh (k L a*z)/cosh (k L a*z)-3*(cosh (k L a*z)/sinh (k L a*z))< -2:=by linarith
  nlinarith [mul_lt_mul_of_pos_left val (kpos lp ap)]
def ratioExponent(L a s t:ℝ):ℝ:=3*(AC L a (s-t)-AC L a s)
theorem exponential_bound {L a s t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t)(ts:t<s):
    2*k L a*t<ratioExponent L a s t:=by
  let P:=fun z:ℝ=> -3*AC L a z-2*k L a*z
  have d(z:ℝ)(zp:0<z):HasDerivAt P (-3*AC1 L a z-2*k L a) z:=by
    apply ((((AC_jet lp ap zp).const_mul (-3)).sub ((hasDerivAt_id z).const_mul (2*k L a)))).congr_deriv
    ring
  have inc:StrictMonoOn P (Ioi 0):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro z hz;exact (d z hz).continuousAt.continuousWithinAt
    · intro z hz
      have hp:0<z:=by simpa using hz
      rw [(d z hp).deriv];linarith [AC1_negative_bound lp ap hp]
  have e:=inc (show s-t∈Ioi (0:ℝ) from sub_pos.mpr ts) (show s∈Ioi (0:ℝ) from tp.trans ts) (sub_lt_self s tp)
  unfold P ratioExponent at *
  linarith
theorem exponent_decreasing {L a t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t):
    StrictAntiOn (fun s=>ratioExponent L a s t) (Ioi t):=by
  have d(s:ℝ)(ts:t<s):HasDerivAt (fun s=>ratioExponent L a s t)
      (3*(AC1 L a (s-t)-AC1 L a s)) s:=by
    apply (((((AC_jet lp ap (sub_pos.mpr ts)).comp s ((hasDerivAt_id s).sub_const t)).sub
      (AC_jet lp ap (tp.trans ts))).const_mul 3)).congr_deriv
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi t)
  · intro s hs;exact (d s hs).continuousAt.continuousWithinAt
  · intro s hs
    have ts:t<s:=by simpa using hs
    rw [(d s ts).deriv]
    have e:=AC1_increasing lp ap (show s-t∈Ioi (0:ℝ) from sub_pos.mpr ts) (show s∈Ioi (0:ℝ) from tp.trans ts) (sub_lt_self s tp)
    linarith
def kernel(L a s t:ℝ):ℝ:=1/sqrt (exp (2*ratioExponent L a s t)-1)
def capKernel(L a t:ℝ):ℝ:=1/sqrt (exp (4*k L a*t)-1)
theorem true_turning_slope {L a s t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t)(ts:t<s):
    deriv (density L a (s-t)) (kernel L a s t)=warp3 L a s:=by
  have D:=exponential_bound lp ap tp ts
  have dp:0<ratioExponent L a s t:=by linarith [mul_pos (kpos lp ap) tp]
  let u:=exp (ratioExponent L a s t)
  have up:1<u:=one_lt_exp_iff.mpr dp
  have m:0<u^2-1:=by nlinarith
  have e:exp (2*ratioExponent L a s t)=u^2:=by dsimp [u];rw [two_mul,exp_add,pow_two]
  have w:warp3 L a (s-t)=warp3 L a s*u:=by
    unfold warp3 u ratioExponent
    rw [←exp_add];congr 1;ring
  rw [(momentum _ _ _ _).deriv,kernel,e,w]
  have root:sqrt (1+(1/sqrt (u^2-1))^2)=u/sqrt (u^2-1):=by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_pow,div_pow,sq_sqrt m.le]
    field_simp [m.ne'];ring
  rw [root]
  field_simp [(sqrt_pos.mpr m).ne',(lt_trans zero_lt_one up).ne'] <;>ring
theorem kernel_bound {L a s t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t)(ts:t<s):
    0<kernel L a s t ∧ kernel L a s t<capKernel L a t:=by
  have d:=exponential_bound lp ap tp ts
  have v:0<exp (4*k L a*t)-1:=sub_pos.mpr (one_lt_exp_iff.mpr (by positivity [kpos lp ap]))
  have e:exp (4*k L a*t)-1<exp (2*ratioExponent L a s t)-1:=by
    apply sub_lt_sub_right
    apply exp_lt_exp.mpr
    linarith
  unfold kernel capKernel
  exact ⟨by positivity [v.trans e],one_div_lt_one_div_of_lt (sqrt_pos.mpr v) ((sqrt_lt_sqrt_iff v.le).mpr e)⟩
#print axioms true_density
#print axioms true_turning_slope
#print axioms kernel_bound
#print axioms exponent_decreasing
end AdS5CFT4.Moduli.RGWall.Disk.CB.Strip
