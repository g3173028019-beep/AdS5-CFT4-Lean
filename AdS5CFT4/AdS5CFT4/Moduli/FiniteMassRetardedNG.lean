import AdS5CFT4.Moduli.D3Throat
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Actual transverse linear response of the finite-endpoint
straight F1 in the D3 AdS5 throat. The boundary position is held
at z=z_m>0. Derive the small transverse quadratic action from
the original Lorentzian induced determinant with true derivative jets. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteMassResponse
open Matrix Real Filter
open scoped Topology BigOperators

def flatEta:Matrix (Fin 3) (Fin 3) ℝ:=diagonal ![-1,1,1]
def tangent(e p q:ℝ):Matrix (Fin 2) (Fin 3) ℝ:=!![1,0,e*p;0,1,e*q]
def gram(L z e p q:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  (L^2/z^2) • (tangent e p q*flatEta*(tangent e p q)ᵀ)

theorem actual_gram(L z e p q:ℝ):
    gram L z e p q=(L^2/z^2)•!![-1+e^2*p^2,e^2*p*q;e^2*p*q,1+e^2*q^2]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [gram,tangent,flatEta,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_succ]
    <;> ring_nf <;> simp

theorem actual_det(L z e p q:ℝ):
    -(gram L z e p q).det=(L^2/z^2)^2*(1+e^2*(q^2-p^2)):=by
  rw [actual_gram,Matrix.det_smul,Matrix.det_fin_two]
  norm_num
  ring

def rawNG(T L z e p q:ℝ):ℝ:= -T*sqrt (-(gram L z e p q).det)
def quadratic(T L z p q:ℝ):ℝ:=T*L^2/(2*z^2)*(p^2-q^2)

theorem actual_NG(T L z e p q:ℝ):
    rawNG T L z e p q= -T*(L^2/z^2)*sqrt (1+e^2*(q^2-p^2)):=by
  rw [rawNG,actual_det,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  ring

theorem actual_small_transverse {e:ℝ}(he:e≠0)(T L z p q:ℝ)
    (h:0≤1+e^2*(q^2-p^2)):
    (rawNG T L z e p q-rawNG T L z 0 p q)/e^2=
      (T*L^2/z^2)*(p^2-q^2)/(sqrt (1+e^2*(q^2-p^2))+1):=by
  have H:=sq_sqrt h
  have E:sqrt (1+e^2*(q^2-p^2))-1=
      e^2*(q^2-p^2)/(sqrt (1+e^2*(q^2-p^2))+1):=by
    apply (eq_div_iff (by positivity:sqrt (1+e^2*(q^2-p^2))+1≠0)).mpr
    nlinarith
  simp only [actual_NG,zero_pow (by decide:2≠0),zero_mul,add_zero,sqrt_one,mul_one]
  calc
    _= -(T*L^2/z^2)*(sqrt (1+e^2*(q^2-p^2))-1)/e^2:=by ring
    _=_:=by rw [E];field_simp [he,show sqrt (1+e^2*(q^2-p^2))+1≠0 by positivity];ring

theorem true_quadratic_limit (T L z p q:ℝ):
    Tendsto (fun e:ℝ=>(rawNG T L z e p q-rawNG T L z 0 p q)/e^2)
      (𝓝[≠] 0) (𝓝 (quadratic T L z p q)):=by
  have A:Continuous (fun e:ℝ=>1+e^2*(q^2-p^2)):=by fun_prop
  have C:Continuous (fun e:ℝ=>(T*L^2/z^2)*(p^2-q^2)/(sqrt (1+e^2*(q^2-p^2))+1)):=
    continuous_const.div (A.sqrt.add_const 1) (fun e=>ne_of_gt (add_pos_of_nonneg_of_pos (sqrt_nonneg _) zero_lt_one))
  have H:(fun e:ℝ=>(T*L^2/z^2)*(p^2-q^2)/(sqrt (1+e^2*(q^2-p^2))+1)) 0=quadratic T L z p q:=by
    norm_num [quadratic];ring
  have B:∀ᶠ e:ℝ in 𝓝 (0:ℝ),0<1+e^2*(q^2-p^2):=
    A.continuousAt (x:=0) (Ioi_mem_nhds (show 0<1+(0:ℝ)^2*(q^2-p^2) by norm_num))
  have J:=C.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
  change (T*L^2/z^2)*(p^2-q^2)/(sqrt (1+(0:ℝ)^2*(q^2-p^2))+1)=quadratic T L z p q at H
  rw [H] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin,B.filter_mono nhdsWithin_le_nhds] with e he hB
  exact (actual_small_transverse he T L z p q hB.le).symm

theorem actual_quadratic_variation(T L z p q dp dq:ℝ):
    HasDerivAt (fun e:ℝ=>quadratic T L z (p+e*dp) (q+e*dq))
      (T*L^2/z^2*(p*dp-q*dq)) 0:=by
  have P:=(((hasDerivAt_id' (0:ℝ)).mul_const dp).const_add p).pow 2
  have Q:=(((hasDerivAt_id' (0:ℝ)).mul_const dq).const_add q).pow 2
  apply ((P.sub Q).const_mul (T*L^2/(2*z^2))).congr_deriv
  simp
  ring

-- Variation with z_m the lower radial endpoint: the string term
-- is +T L² X_z/z_m². Its negative is the balancing applied force.
def stringForce(T L z q:ℝ):ℝ:=T*L^2/z^2*q

theorem actual_radial_divergence {Q:ℝ→ℝ}{z q1:ℝ}(zp:0<z)(h:HasDerivAt Q q1 z):
    HasDerivAt (fun t=>Q t/t^2) ((q1-2*Q z/z)/z^2) z:=by
  apply (h.div (hasDerivAt_pow 2 z) (pow_ne_zero _ zp.ne')).congr_deriv
  field_simp [zp.ne'];ring

#print axioms actual_det
#print axioms true_quadratic_limit
#print axioms actual_quadratic_variation
#print axioms actual_radial_divergence
end AdS5CFT4.Moduli.FiniteMassResponse
