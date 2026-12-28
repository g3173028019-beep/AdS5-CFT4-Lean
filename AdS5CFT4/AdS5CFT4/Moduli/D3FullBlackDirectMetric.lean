import AdS5CFT4.Moduli.D3FullBlackPhysicalInner
import AdS5CFT4.Moduli.D3VolumeBlackRadialRow
/-! Direct harmonic-radius geometry, with no change of
coordinate in the original Ricci contraction. It represents
the same true nonextremal full D3 metric, now suited to the
radial/time/space equations in addition to the internal row.
The graph sphere is the genuine round S5 at the chart origin.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real VolumeWarp VolumeWarp.BlackDiag Localized Ix
def directWarp (L C B z:ℝ):V:=fun i=>match i with
  | r=>log (L/z)+U L C z-log (blackf B z)/2
  | x k=>log (z/L)-U L C z+(if k=0 then log (blackf B z)/2 else 0)
  | s _=>log L+U L C z
def p (C z:ℝ):ℝ:=C/(z*(z^4+C))
def q (B z:ℝ):ℝ:=2*B/(z*(z^4-B))
def directD (C B z:ℝ):V:=fun i=>match i with
  | r=> -p C z-q B z
  | x k=>p C z+(if k=0 then q B z else 0)
  | s _=>1/z-p C z
def dp (C z:ℝ):ℝ:=-C*(5*z^4+C)/(z^2*(z^4+C)^2)
def dq (B z:ℝ):ℝ:=-2*B*(5*z^4-B)/(z^2*(z^4-B)^2)
def directDD (C B z:ℝ):V:=fun i=>match i with
  | r=> -dp C z-dq B z
  | x k=>dp C z+(if k=0 then dq B z else 0)
  | s _=> -1/z^2-dp C z
theorem blackf_pos {B z:ℝ}(zp:0<z)(h:B<z^4):0<blackf B z:=
  sub_pos.mpr ((div_lt_one (pow_pos zp 4)).mpr h)
theorem q_jet {B z:ℝ}(zp:0<z)(h:B<z^4):HasDerivAt (q B) (dq B z) z:=by
  unfold q dq
  have J:HasDerivAt (fun z=>z*(z^4-B)) _ z:=
    (hasDerivAt_id z).fun_mul ((hasDerivAt_pow 4 z).sub_const B)
  apply ((hasDerivAt_const z (2*B)).div J (mul_ne_zero zp.ne' (sub_pos.mpr h).ne')).congr_deriv
  simp only [Pi.div_apply,id_eq]
  field_simp [zp.ne',(sub_pos.mpr h).ne'] <;>ring
theorem p_jet {C z:ℝ}(Cp:0<C)(zp:0<z):HasDerivAt (p C) (dp C z) z:=by
  unfold p dp
  have J:HasDerivAt (fun z=>z*(z^4+C)) _ z:=
    (hasDerivAt_id z).fun_mul ((hasDerivAt_pow 4 z).add_const C)
  apply ((hasDerivAt_const z C).div J (by positivity)).congr_deriv
  simp only [Pi.div_apply,id_eq]
  field_simp [zp.ne',show z^4+C≠0 by positivity] <;>ring
theorem f_jet {B z:ℝ}(zp:0<z):HasDerivAt (blackf B) (4*B/z^5) z:=by
  unfold blackf
  apply (((hasDerivAt_const z B).div (hasDerivAt_pow 4 z) (pow_ne_zero 4 zp.ne')).const_sub 1).congr_deriv
  field_simp [zp.ne'] <;>ring
theorem f_log_jet {B z:ℝ}(zp:0<z)(h:B<z^4):
    HasDerivAt (fun t=>log (blackf B t)/2) (q B z) z:=by
  apply (((f_jet zp).log (blackf_pos zp h).ne').div_const 2).congr_deriv
  unfold q blackf
  field_simp [zp.ne',(sub_pos.mpr h).ne'] <;>ring
theorem out_jet {L C z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z):
    HasDerivAt (fun t=>log (t/L)-U L C t) (p C z) z:=by
  apply ((((hasDerivAt_id z).div_const L).log (show z/L≠0 by positivity)).sub (U_jet lp Cp zp)).congr_deriv
  unfold p
  simp only [Pi.div_apply,id_eq]
  field_simp [lp.ne',zp.ne',show z^4+C≠0 by positivity] <;>ring
theorem rad_base_jet {L C z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z):
    HasDerivAt (fun t=>log (L/t)+U L C t) (-p C z) z:=by
  apply ((((hasDerivAt_const z L).div (hasDerivAt_id z) zp.ne').log (show L/z≠0 by positivity)).add
    (U_jet lp Cp zp)).congr_deriv
  unfold p
  simp only [Pi.div_apply,id_eq]
  field_simp [lp.ne',zp.ne',show z^4+C≠0 by positivity] <;>ring
theorem sphere_base_jet {L C z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z):
    HasDerivAt (fun t=>log L+U L C t) (1/z-p C z) z:=by
  apply ((U_jet lp Cp zp).const_add (log L)).congr_deriv
  unfold p
  field_simp [zp.ne',show z^4+C≠0 by positivity] <;>ring
theorem direct_warp_jet {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(h:B<z^4)(i:Ix):
    HasDerivAt (fun w=>directWarp L C B w i) (directD C B z i) z:=by
  cases i with
  | r => exact (rad_base_jet lp Cp zp).sub (f_log_jet zp h)
  | x k =>
    by_cases e:k=0
    · simp only [directWarp,directD,if_pos e]
      exact (out_jet lp Cp zp).add (f_log_jet zp h)
    · simpa only [directWarp,directD,if_neg e,add_zero] using out_jet lp Cp zp
  | s _ => exact sphere_base_jet lp Cp zp
theorem direct_warp_second {C B z:ℝ}(Cp:0<C)(zp:0<z)(h:B<z^4)(i:Ix):
    HasDerivAt (fun w=>directD C B w i) (directDD C B z i) z:=by
  cases i with
  | r => exact ((p_jet Cp zp).neg).sub (q_jet zp h)
  | x k =>
    by_cases e:k=0
    · simp only [directD,directDD,if_pos e]
      exact (p_jet Cp zp).add (q_jet zp h)
    · simpa only [directD,directDD,if_neg e,add_zero] using p_jet Cp zp
  | s k =>
    unfold directD directDD
    apply (((hasDerivAt_const z 1).div (hasDerivAt_id z) zp.ne').sub (p_jet Cp zp)).congr_deriv
    simp [id_eq]
theorem radial_E_exact {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(h:B<z^4):
    E (directWarp L C B z r)=sqrt (H C z)/blackf B z:=by
  unfold E directWarp
  rw [show 2*(log (L/z)+U L C z-log (blackf B z)/2)=
    2*log (L/z)+2*U L C z-log (blackf B z) by ring,exp_sub,exp_add,
    show exp (2*log (L/z))=(L/z)^2 by rw [show (2:ℝ)=(2:ℕ) by norm_num,exp_natCast_mul,exp_log (by positivity)],
    exp_log (blackf_pos zp h),Hsqrt lp Cp zp]
  ring
theorem external_E_exact {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(h:B<z^4)(i:Fin 4):
    E (directWarp L C B z (x i))=(sqrt (H C z))⁻¹*(if i=0 then blackf B z else 1):=by
  unfold E directWarp
  have eq:exp (2*(log (z/L)-U L C z))=(sqrt (H C z))⁻¹:=by
    rw [show 2*(log (z/L)-U L C z)=2*log (z/L)-2*U L C z by ring,exp_sub,
      show exp (2*log (z/L))=(z/L)^2 by rw [show (2:ℝ)=(2:ℕ) by norm_num,exp_natCast_mul,exp_log (by positivity)],
      Hsqrt lp Cp zp]
    field_simp [lp.ne',zp.ne',(exp_pos (2*U L C z)).ne'] <;>ring
  by_cases e:i=0
  · simp only [if_pos e,←eq]
    rw [show 2*(log (z/L)-U L C z+log (blackf B z)/2)=2*(log (z/L)-U L C z)+log (blackf B z) by ring,
      exp_add,exp_log (blackf_pos zp h)]
  · simpa only [if_neg e,add_zero,mul_one] using eq
theorem sphere_E_exact {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(i:Fin 5):
    E (directWarp L C B z (s i))=z^2*sqrt (H C z):=by
  unfold E directWarp
  rw [show 2*(log L+U L C z)=2*log L+2*U L C z by ring,exp_add,
    show exp (2*log L)=L^2 by rw [show (2:ℝ)=(2:ℕ) by norm_num,exp_natCast_mul,exp_log lp],
    Hsqrt lp Cp zp]
  field_simp [zp.ne']
#print axioms direct_warp_jet
#print axioms direct_warp_second
#print axioms radial_E_exact
#print axioms external_E_exact
#print axioms sphere_E_exact
end AdS5CFT4.Moduli.FullBlackD3
