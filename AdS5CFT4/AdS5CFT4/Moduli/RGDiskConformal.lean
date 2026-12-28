import AdS5CFT4.Moduli.RGDiskWallSolution
import AdS5CFT4.Moduli.RGShearEinstein
/-! True conformal radial coordinate for n=2 Coulomb disk wall.
The actual proper coordinate and canonical scalar are already
constructed. The TT Schrödinger potential has a positive common
gap threshold, differing from the GPPZ discrete tower. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB
open Real Filter Set
open scoped Topology
def k(L a:ℝ):ℝ:=a/L^2
def xc(L a z:ℝ):ℝ:=exp (-2/3*log (cosh (k L a*z)))
def AC(L a z:ℝ):ℝ:=log (a/L)+log (cosh (k L a*z))/3-log (sinh (k L a*z))
def AC1(L a z:ℝ):ℝ:=k L a*(sinh (k L a*z)/(3*cosh (k L a*z))-cosh (k L a*z)/sinh (k L a*z))
def AC2(L a z:ℝ):ℝ:=k L a^2*(1/(3*cosh (k L a*z)^2)+1/sinh (k L a*z)^2)
theorem kpos {L a:ℝ}(lp:0<L)(ap:0<a):0<k L a:=by unfold k;positivity
theorem xc_pos(L a z:ℝ):0<xc L a z:=exp_pos _
theorem xc_lt {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):xc L a z<1:=by
  unfold xc;rw [←exp_zero,exp_lt_exp]
  have c:1<cosh (k L a*z):=one_lt_cosh.mpr (mul_pos (kpos lp ap) zp).ne'
  have p:=log_pos c
  linarith
theorem xc_cube(L a z:ℝ):xc L a z^3=1/cosh (k L a*z)^2:=by
  unfold xc
  rw [←exp_nat_mul]
  norm_num
  rw [show -(3*((2/3:ℝ)*log (cosh (k L a*z))))= -(2*log (cosh (k L a*z))) by ring]
  rw [exp_neg,two_mul,exp_add,exp_log (cosh_pos _),pow_two]
theorem xc_jet(L a z:ℝ):
    HasDerivAt (xc L a) (-(2/3)*k L a*xc L a z*sinh (k L a*z)/cosh (k L a*z)) z:=by
  apply ((((((hasDerivAt_id z).const_mul (k L a)).cosh).log (cosh_pos _).ne').const_mul (-2/3)).exp).congr_deriv
  unfold xc;simp only [id_eq];ring
theorem actual_warp_conformal {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    warp L a (xc L a z)=AC L a z:=by
  let t:=k L a*z
  have tp:0<t:=mul_pos (kpos lp ap) zp
  have sp:0<sinh t:=sinh_pos_iff.mpr tp
  have cp:=cosh_pos t
  have gap:1-xc L a z^3=(sinh t)^2/(cosh t)^2:=by
    rw [xc_cube];change 1-1/cosh t^2=_;field_simp [cp.ne'];nlinarith [cosh_sq_sub_sinh_sq t]
  unfold warp AC
  rw [gap,log_div (sq_pos_of_pos sp).ne' (sq_pos_of_pos cp).ne',log_pow,log_pow]
  unfold xc;rw [log_exp];dsimp [t];ring
theorem conformal_lapse {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    HasDerivAt (fun t=>proper L (xc L a t)) (-exp (AC L a z)) z:=by
  have tp:0<k L a*z:=mul_pos (kpos lp ap) zp
  have sp:=sinh_pos_iff.mpr tp
  have cp:=cosh_pos (k L a*z)
  have gap:1-xc L a z^3=sinh (k L a*z)^2/cosh (k L a*z)^2:=by
    rw [xc_cube];field_simp [cp.ne'];nlinarith [cosh_sq_sub_sinh_sq (k L a*z)]
  apply ((proper_jet lp (xc_pos L a z).le (xc_lt lp ap zp)).comp z (xc_jet L a z)).congr_deriv
  have e:exp (AC L a z)=a/L*(xc L a z*cosh (k L a*z))/sinh (k L a*z):=by
    rw [←actual_warp_conformal lp ap zp]
    unfold warp
    rw [exp_sub,exp_add,exp_log (by positivity :0<a/L),exp_log (xc_pos L a z),gap]
    have k1:exp (log (sinh (k L a*z)^2/cosh (k L a*z)^2)/2)=sinh (k L a*z)/cosh (k L a*z):=by
      rw [log_div (sq_pos_of_pos sp).ne' (sq_pos_of_pos cp).ne',log_pow,log_pow]
      norm_num
      rw [show (2*log (sinh (k L a*z))-2*log (cosh (k L a*z)))/2=
          log (sinh (k L a*z))-log (cosh (k L a*z)) by ring,
        exp_sub,exp_log sp,exp_log cp]
    rw [k1];field_simp [sp.ne',cp.ne'] <;> ring
  rw [gap,e];unfold k;field_simp [lp.ne',sp.ne',cp.ne'] <;>ring
theorem AC_jet {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):HasDerivAt (AC L a) (AC1 L a z) z:=by
  have tp:0<k L a*z:=mul_pos (kpos lp ap) zp
  have sc:=sinh_pos_iff.mpr tp
  have c:=cosh_pos (k L a*z)
  have d:=(((((hasDerivAt_id z).const_mul (k L a)).cosh).log c.ne').div_const 3).const_add (log (a/L))
  apply (d.sub ((((hasDerivAt_id z).const_mul (k L a)).sinh).log sc.ne')).congr_deriv
  unfold AC1;simp only [id_eq];ring
theorem AC1_jet {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):HasDerivAt (AC1 L a) (AC2 L a z) z:=by
  have tp:0<k L a*z:=mul_pos (kpos lp ap) zp
  have sp:=sinh_pos_iff.mpr tp
  have cp:=cosh_pos (k L a*z)
  have ch:=((hasDerivAt_id z).const_mul (k L a)).cosh
  have sh:=((hasDerivAt_id z).const_mul (k L a)).sinh
  apply (((sh.div (ch.const_mul 3) (mul_ne_zero (by norm_num) cp.ne')).sub (ch.div sh sp.ne')).const_mul (k L a)).congr_deriv
  unfold AC2;simp only [id_eq];field_simp [cp.ne',sp.ne']
  have e:=cosh_sq_sub_sinh_sq (k L a*z)
  linear_combination k L a^2*(sinh (k L a*z)^2+3*cosh (k L a*z)^2)*e
def schrodinger(L a z:ℝ):ℝ:=3/2*AC2 L a z+9/4*AC1 L a z^2
theorem actual_schrodinger {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    schrodinger L a z=k L a^2*(1+15/(4*sinh (k L a*z)^2)+1/(4*cosh (k L a*z)^2)):=by
  have tp:0<k L a*z:=mul_pos (kpos lp ap) zp
  have sp:=sinh_pos_iff.mpr tp
  have cp:=cosh_pos (k L a*z)
  have e:=cosh_sq_sub_sinh_sq (k L a*z)
  unfold schrodinger AC1 AC2;field_simp [sp.ne',cp.ne'];ring_nf
  ring_nf at e
  linear_combination 18*k L a^2*(9*cosh (k L a*z)^2-sinh (k L a*z)^2)*e
theorem strict_gap {L a z:ℝ}(lp:0<L)(ap:0<a)(zp:0<z):
    k L a^2<schrodinger L a z:=by
  rw [actual_schrodinger lp ap zp]
  have h:k L a^2>0:=by positivity [kpos lp ap]
  have sp:=sinh_pos_iff.mpr (mul_pos (kpos lp ap) zp)
  have cp:=cosh_pos (k L a*z)
  have e:0<15/(4*sinh (k L a*z)^2)+1/(4*cosh (k L a*z)^2):=by positivity
  nlinarith only [mul_pos h e]
theorem tail_gap {L a:ℝ}(lp:0<L)(ap:0<a):
    Tendsto (schrodinger L a) atTop (𝓝 (k L a^2)):=by
  have t:Tendsto (fun z:ℝ=>k L a*z) atTop atTop:=(tendsto_const_mul_atTop_of_pos (kpos lp ap)).mpr tendsto_id
  have en:Tendsto (fun z:ℝ=>exp (-(k L a*z))) atTop (𝓝 0):=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)
  have ep:=tendsto_exp_atTop.comp t
  have S:Tendsto (fun z:ℝ=>sinh (k L a*z)) atTop atTop:=by
    have h:=(ep.atTop_add en.neg).atTop_mul_const (show 0<(1:ℝ)/2 by norm_num)
    simpa [sinh_eq,sub_eq_add_neg,div_eq_mul_inv,mul_comm,Function.comp_def] using h
  have C:Tendsto (fun z:ℝ=>cosh (k L a*z)) atTop atTop:=by
    have h:=(ep.atTop_add en).atTop_mul_const (show 0<(1:ℝ)/2 by norm_num)
    simpa [cosh_eq,div_eq_mul_inv,mul_comm,Function.comp_def] using h
  have si:=tendsto_inv_atTop_zero.comp S
  have ci:=tendsto_inv_atTop_zero.comp C
  have p:=( ((si.pow 2).const_mul (15/4)).add ((ci.pow 2).const_mul (1/4))).const_add 1
  have ans:=p.const_mul (k L a^2)
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero,mul_one] at ans
  apply ans.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with z zp
  rw [actual_schrodinger lp ap zp];simp only [Function.comp_apply,div_eq_mul_inv,mul_inv_rev,inv_pow];ring
#print axioms actual_warp_conformal
#print axioms conformal_lapse
#print axioms actual_schrodinger
#print axioms strict_gap
#print axioms tail_gap
end AdS5CFT4.Moduli.RGWall.Disk.CB
