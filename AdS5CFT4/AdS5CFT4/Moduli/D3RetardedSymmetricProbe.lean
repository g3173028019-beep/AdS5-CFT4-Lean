import Mathlib
noncomputable section
open Matrix Real MeasureTheory
open scoped Interval
namespace AdS5CFT4.Moduli.D3RetardedSymmetric
abbrev V:=Fin 4→ℝ
abbrev F:=Matrix (Fin 5) (Fin 4) ℝ
abbrev G:=Matrix (Fin 4) (Fin 4) ℝ

def embed(x v n:ℝ→V)(A k τ z:ℝ):V:=x τ+z•(A•v τ+k•n τ)
theorem radial_jet(x v n:ℝ→V)(A k τ z:ℝ):HasDerivAt (embed x v n A k τ) (A•v τ+k•n τ) z:=by
  convert (hasDerivAt_const z (x τ)).add ((hasDerivAt_id z).smul_const (A•v τ+k•n τ)) using 1
  · rfl
  · simp
theorem proper_time_jet(x v n:ℝ→V)(A k τ z an:ℝ)(a:V)
    (X:HasDerivAt x (v τ) τ)(W:HasDerivAt v a τ)(P:HasDerivAt n (an•v τ) τ):
    HasDerivAt (fun t=>embed x v n A k t z) ((1+k*z*an)•v τ+(A*z)•a) τ:=by
  apply (X.add (((W.const_smul A).add (P.const_smul k)).const_smul z)).congr_deriv
  module

def tangent(A k z an ath ap s:ℝ):F:=!![1+k*z*an,A,0,0;A*z*an,k,0,0;A*z*ath,0,k*z,0;A*z*ap,0,0,k*z*s;0,1,0,0]
def gram(F0:F):G:=Matrix.of fun i j=>∑a:Fin 5,(if a=0 then -1 else 1)*F0 a i*F0 a j
def ef(h c u v a b:ℝ):G:=!![h,c,u,v;c,0,0,0;u,0,a,0;v,0,0,b]
theorem actual_Gram(A k z an ath ap s:ℝ)(H:A^2=1+k^2):
    gram (tangent A k z an ath ap s)=ef (-(1+k*z*an)^2+A^2*z^2*(an^2+ath^2+ap^2)) (-A)
      (A*k*z^2*ath) (A*k*z^2*ap*s) (k^2*z^2) (k^2*z^2*s^2):=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [gram,tangent,ef,Fin.sum_univ_succ] <;> try ring <;> nlinarith only [H]

def BI(h c u v a b e x y:ℝ):G:=!![h,c+e,u+x,v+y;c-e,0,0,0;u-x,0,a,0;v-y,0,0,b]
theorem actual_induced_det(h c u v a b:ℝ):-(ef h c u v a b).det=c^2*a*b:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [ef,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ];ring
theorem actual_DBI_det(h c u v a b e x y:ℝ):-(BI h c u v a b e x y).det=(c^2-e^2)*a*b:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [BI,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ];ring

def lag(T c a b e:ℝ):ℝ:=-T*sqrt ((c^2-e^2)*a*b)
theorem actual_radial_derivative(T c a b e:ℝ)(P:0<(c^2-e^2)*a*b):
    HasDerivAt (lag T c a b) (T*e*a*b/sqrt ((c^2-e^2)*a*b)) e:=by
  have J:=(((hasDerivAt_pow 2 e).const_sub (c^2)).mul_const a).mul_const b
  apply ((J.sqrt P.ne').const_mul (-T)).congr_deriv
  field_simp [(sqrt_pos.mpr P).ne'] <;>ring

theorem bpsRad(A L k z s:ℝ)(H:A^2=1+k^2):
    ((-(L^2*A/z^2))^2-(L^2/z^2)^2)*(L^2*k^2)*(L^2*k^2*s^2)=(L^4*k^3*s/z^2)^2:=by
  calc _=(L^2/z^2)^2*(A^2-1)*(L^2*k^2)^2*s^2:=by ring
    _=_:=by rw [H];ring

theorem actual_BPS_det(A L k z s h u v x y:ℝ)(H:A^2=1+k^2):
    -(BI h (-(L^2*A/z^2)) u v (L^2*k^2) (L^2*k^2*s^2) (L^2/z^2) x y).det=(L^4*k^3*s/z^2)^2:=by
  rw [actual_DBI_det,bpsRad A L k z s H]

theorem actual_BPS_flux {A L k z s:ℝ}(L0:0<L)(k0:0<k)(z0:0<z)(s0:0<s)(H:A^2=1+k^2)(T:ℝ):
    HasDerivAt (lag T (-(L^2*A/z^2)) (L^2*k^2) (L^2*k^2*s^2)) (T*L^2*k*s) (L^2/z^2):=by
  have E:=bpsRad A L k z s H
  have P:0< (L^4*k^3*s/z^2)^2:=by positivity
  apply (actual_radial_derivative T _ _ _ _ (by rwa [E])).congr_deriv
  rw [E,sqrt_sq (by positivity)]
  field_simp [L0.ne',k0.ne',z0.ne',s0.ne'] <;>ring

def sphereFlux(α T L k:ℝ):ℝ:=∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,2*π*α*T*L^2*k*sin θ
theorem measured_flux(α T L k:ℝ):sphereFlux α T L k=8*π^2*α*T*L^2*k:=by
  unfold sphereFlux
  simp_rw [intervalIntegral.integral_const_mul,integral_sin]
  norm_num [intervalIntegral.integral_const,smul_eq_mul] <;>ring

theorem physical_charge {α L N T k K:ℝ}(L0:0<L)(H:T*L^4=N/(2*π^2))(C:4*N*α*k=K*L^2):sphereFlux α T L k=K:=by
  rw [measured_flux]
  have P:2*π^2*L^4≠0:=by positivity
  have E:T=N/(2*π^2*L^4):= (eq_div_iff P).2 (by
    calc T*(2*π^2*L^4)=2*π^2*(T*L^4):=by ring
         _=N:=by rw [H];field_simp [pi_ne_zero])
  rw [E]
  calc _=4*N*α*k/L^2:=by field_simp [L0.ne',pi_ne_zero];ring
       _=K:=by rw [C];field_simp [L0.ne']

def ntime(c:Fin 3→ℝ)(θ φ:ℝ):ℝ:=c 0*sin θ*cos φ+c 1*sin θ*sin φ+c 2*cos θ
def fan(A k γ:ℝ)(c:Fin 3→ℝ):ℝ:=∫θ in (0:ℝ)..π,∫φ in (0:ℝ)..2*π,sin θ*(A*γ+k*ntime c θ φ)

theorem measured_fan(A k γ:ℝ)(c:Fin 3→ℝ):fan A k γ c=4*π*A*γ:=by
  have E(θ:ℝ):(∫φ in (0:ℝ)..2*π,sin θ*(A*γ+k*ntime c θ φ))=2*π*sin θ*(A*γ+k*c 2*cos θ):=by
    let P:ℝ→ℝ:=fun φ=>sin θ*((A*γ+k*c 2*cos θ)*φ+k*c 0*sin θ*sin φ-k*c 1*sin θ*cos φ)
    have J(φ:ℝ):HasDerivAt P (sin θ*(A*γ+k*ntime c θ φ)) φ:=by
      apply (((((hasDerivAt_id φ).const_mul (A*γ+k*c 2*cos θ)).add
        ((hasDerivAt_sin φ).const_mul (k*c 0*sin θ))).sub ((hasDerivAt_cos φ).const_mul (k*c 1*sin θ))).const_mul (sin θ)).congr_deriv
      unfold ntime;ring
    have Q:Continuous (fun φ=>sin θ*(A*γ+k*ntime c θ φ)):=by unfold ntime;fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _=>J φ) (Q.intervalIntegrable ..)]
    simp [P,sin_two_pi,cos_two_pi] <;>ring
  unfold fan;simp_rw [E]
  let Q:ℝ→ℝ:=fun θ=>2*π*(-A*γ*cos θ+k*c 2*(sin θ)^2/2)
  have J(θ:ℝ):HasDerivAt Q (2*π*sin θ*(A*γ+k*c 2*cos θ)) θ:=by
    convert ((((hasDerivAt_cos θ).const_mul (-A*γ)).add (((hasDerivAt_sin θ).pow 2).const_mul (k*c 2/2))).const_mul (2*π)) using 1
    · funext θ;unfold Q;dsimp;ring
    · norm_num;ring
  have C:Continuous (fun θ=>2*π*sin θ*(A*γ+k*c 2*cos θ)):=by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>J θ) (C.intervalIntegrable ..)]
  simp [Q] <;>ring

def radiation(N A k γ a2:ℝ)(c:Fin 3→ℝ):ℝ:=N*k/(2*π^2)*γ*a2*fan A k γ c
theorem actual_radiation(N k γ a2:ℝ)(c:Fin 3→ℝ):radiation N (sqrt (1+k^2)) k γ a2 c=
    2*N*k*sqrt (1+k^2)/π*γ^2*a2:=by
  unfold radiation;rw [measured_fan];field_simp [pi_ne_zero] <;>ring
#print axioms radial_jet
#print axioms proper_time_jet
#print axioms actual_Gram
#print axioms actual_DBI_det
#print axioms actual_BPS_flux
#print axioms measured_flux
#print axioms physical_charge
#print axioms measured_fan
#print axioms actual_radiation
end AdS5CFT4.Moduli.D3RetardedSymmetric
