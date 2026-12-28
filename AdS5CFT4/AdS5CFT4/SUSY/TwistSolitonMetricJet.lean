import AdS5CFT4.SUSY.TwistSolitonTip
/-! Actual first and second radial derivatives of the five-dimensional
spatial soliton metric factor and diagonal R connection. The mass
coefficient is negative in the cigar function; this is not the
timelike electrically charged RN black brane. -/
noncomputable section
open Real Filter Topology
namespace AdS5CFT4.SUSY.SpatialSoliton
def DK(L r0 r:ℝ):ℝ:=2*r/L^2+4*r0^6/(L^2*r^5)
def DDK(L r0 r:ℝ):ℝ:=2/L^2-20*r0^6/(L^2*r^6)
def DA(L Q r:ℝ):ℝ:= -2*Q^3*L^4/r^3
lemma expanded{L r0 r:ℝ}(hL:L≠0)(hr:r≠0):
 K L r0 r=r^2/L^2-r0^6/(L^2*r^4):=by
 unfold K f
 field_simp [hL,hr] <;>ring
theorem actual_DK{L r0 r:ℝ}(hL:0<L)(hr:0<r):
 HasDerivAt (K L r0) (DK L r0 r) r:=by
 have E:HasDerivAt (fun t:ℝ=>t^2/L^2-r0^6/(L^2*t^4)) (DK L r0 r) r:=by
  have D:=(((hasDerivAt_id' r).pow 2).div_const (L^2)).sub
      ((((hasDerivAt_id' r).pow 4).const_mul (L^2)).inv (mul_ne_zero (pow_ne_zero _ hL.ne') (pow_ne_zero _ hr.ne')) |>.const_mul (r0^6))
  convert D using 1
  · funext t; simp [Pi.pow_apply,Pi.inv_apply,Pi.sub_apply,div_eq_mul_inv] <;>ring
  · unfold DK
    simp only [Pi.pow_apply,Pi.inv_apply,id_eq,Nat.cast_ofNat]
    field_simp [hL.ne',hr.ne'] <;>ring
 apply E.congr_of_eventuallyEq
 filter_upwards [Ioi_mem_nhds hr] with t ht
 exact expanded (r0:=r0) hL.ne' (ne_of_gt ht)
theorem actual_DDK{L r0 r:ℝ}(hL:0<L)(hr:0<r):
 HasDerivAt (DK L r0) (DDK L r0 r) r:=by
 have D:=(((hasDerivAt_id' r).const_mul 2).div_const (L^2)).add
     ((((hasDerivAt_id' r).pow 5).const_mul (L^2)).inv (mul_ne_zero (pow_ne_zero _ hL.ne') (pow_ne_zero _ hr.ne')) |>.const_mul (4*r0^6))
 convert D using 1
 · funext t; simp [DK,Pi.pow_apply,Pi.inv_apply,Pi.add_apply,div_eq_mul_inv] <;>ring
 · unfold DDK;simp only [Pi.pow_apply,Pi.inv_apply,id_eq,Nat.cast_ofNat];field_simp [hL.ne',hr.ne'] <;>ring
theorem actual_DA(L Q:ℝ){r:ℝ}(hr:0<r):HasDerivAt (A L Q) (DA L Q r) r:=by
 have D:=((((hasDerivAt_id' r).pow 2).inv (pow_ne_zero _ hr.ne')).const_mul (Q^3*L^4)).sub_const Q
 convert D using 1
 · funext t;simp [A,Pi.pow_apply,Pi.inv_apply,div_eq_mul_inv] <;>ring
 · unfold DA;simp only [Pi.pow_apply,Pi.inv_apply,id_eq,Nat.cast_ofNat];field_simp [hr.ne'] <;>ring
/-- Diagonal metric in coordinates t,x1,x2,φ,r. -/
def gDiag(L r k:ℝ)(i:Fin 5):ℝ:=![-r^2/L^2,r^2/L^2,r^2/L^2,k,1/k] i
def dgDiag(L r k kp:ℝ)(i:Fin 5):ℝ:=![-2*r/L^2,2*r/L^2,2*r/L^2,kp,-kp/k^2] i
def ddgDiag(L r k kp kpp:ℝ)(i:Fin 5):ℝ:=
 ![-2/L^2,2/L^2,2/L^2,kpp,2*kp^2/k^3-kpp/k^2] i
theorem metric_dg{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q<r)(i:Fin 5):
 HasDerivAt (fun t:ℝ=>gDiag L t (K L (r0 L Q) t) i)
 (dgDiag L r (K L (r0 L Q) r) (DK L (r0 L Q) r) i) r:=by
 have H0:0<r0 L Q:=by unfold r0;positivity
 have HR:=lt_trans H0 hr
 have HK:0<K L (r0 L Q) r:=by unfold K;exact mul_pos (by positivity) (f_pos H0 hr)
 have D:=actual_DK (r0:=r0 L Q) hL HR
 fin_cases i
 · simpa [gDiag,dgDiag,mul_assoc,Pi.neg_apply,neg_div] using ((((hasDerivAt_id' r).pow 2).div_const (L^2)).fun_neg)
 · simpa [gDiag,dgDiag,mul_assoc] using (((hasDerivAt_id' r).pow 2).div_const (L^2))
 · simpa [gDiag,dgDiag,mul_assoc] using (((hasDerivAt_id' r).pow 2).div_const (L^2))
 · simpa [gDiag,dgDiag] using D
 · simpa [gDiag,dgDiag,one_div,Pi.inv_apply] using D.fun_inv HK.ne'
theorem metric_ddg{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q<r)(i:Fin 5):
 HasDerivAt (fun t:ℝ=>dgDiag L t (K L (r0 L Q) t) (DK L (r0 L Q) t) i)
 (ddgDiag L r (K L (r0 L Q) r) (DK L (r0 L Q) r) (DDK L (r0 L Q) r) i) r:=by
 have H0:0<r0 L Q:=by unfold r0;positivity
 have HR:=lt_trans H0 hr
 have HK:0<K L (r0 L Q) r:=by unfold K;exact mul_pos (by positivity) (f_pos H0 hr)
 have D:=actual_DK (r0:=r0 L Q) hL HR
 have E:=actual_DDK (r0:=r0 L Q) hL HR
 fin_cases i
 · simpa [dgDiag,ddgDiag] using (((hasDerivAt_id' r).const_mul (-2)).div_const (L^2))
 · simpa [dgDiag,ddgDiag] using (((hasDerivAt_id' r).const_mul 2).div_const (L^2))
 · simpa [dgDiag,ddgDiag] using (((hasDerivAt_id' r).const_mul 2).div_const (L^2))
 · simpa [dgDiag,ddgDiag] using E
 · have H:=E.neg.div (D.pow 2) (pow_ne_zero _ HK.ne')
   convert H using 1
   · rfl
   · change 2*DK L (r0 L Q) r^2/K L (r0 L Q) r^3-DDK L (r0 L Q) r/K L (r0 L Q) r^2=_
     simp only [Pi.pow_apply,Pi.neg_apply]
     field_simp [HK.ne'] <;>ring
#print axioms actual_DK
#print axioms actual_DDK
#print axioms actual_DA
#print axioms metric_dg
#print axioms metric_ddg
end AdS5CFT4.SUSY.SpatialSoliton
