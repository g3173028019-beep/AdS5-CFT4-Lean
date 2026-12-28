import AdS5CFT4.Moduli.TrailingHorizon
/-! Two null eikonal lines along x^-=(t−x¹)/√2, with x^+ fixed.
Their stationary spacelike worldsheet has a flat planar optical length
functional in a radial coordinate of *finite* extent. Both target
tangents are contracted with the original ingoing black D3 metric. -/
noncomputable section
namespace AdS5CFT4.Moduli.Lightlike
open Matrix Finset Real Black Trailing Set
def along(a:ℝ):Black.Ix→ℝ
 | .v=>a | .r=>0 | .x i=>if i=0 then -a else 0
def side(F p b:ℝ):Black.Ix→ℝ
 | .v=>b/F | .r=>b | .x i=>if i=1 then p else 0
def pulled(L H r a p b:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=fun i j=>
  G L H r (![along a,side (lapse L H r) p b] i) (![along a,side (lapse L H r) p b] j)
theorem pull_components {L H r:ℝ}(nz:lapse L H r≠0)(a p b:ℝ):
    pulled L H r a p b=!![a^2*(B L r-lapse L H r),0;0,B L r*p^2+b^2/lapse L H r]:=by
  ext i j;fin_cases i <;>fin_cases j <;> simp [pulled,G,sum5,metric,along,side,B,Fin.sum_univ_succ] <;> field_simp [nz] <;> ring
def density(L H r p b:ℝ):ℝ:=sqrt (pulled L H r (1/sqrt 2) p b).det
def prefactor(L H:ℝ):ℝ:=H^2/(sqrt 2*L^2)
def inverseRoot(t:ℝ):ℝ:=1/sqrt (1-t^4)
def opticalWeight(L H t:ℝ):ℝ:=L^2/H*inverseRoot t
theorem in_exterior {L H r:ℝ}(hL:0<L)(hH:0<H)(ext:H<r):0<lapse L H r:=by
  have rr:=hH.trans ext;unfold lapse;apply div_pos _ (sq_pos_of_pos hL)
  apply sub_pos.mpr;apply (div_lt_iff₀ (sq_pos_of_pos rr)).mpr
  calc H^4<r^4:=pow_lt_pow_left₀ ext hH.le (by decide)
       _=_:=by ring
theorem optical_pull {L H t:ℝ}(hL:0<L)(hH:0<H)(ht:t∈Ioo (0:ℝ) 1)(p b:ℝ):
    density L H (H/t) p (-H/t^2*b)=prefactor L H*sqrt (p^2+(opticalWeight L H t*b)^2):=by
  have ext:H<H/t:=(lt_div_iff₀ ht.1).mpr (by nlinarith [mul_pos hH (sub_pos.mpr ht.2)])
  have f:=in_exterior hL hH ext;have tr:0<1-t^4:=sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide))
  have n2:=sqrt_pos_of_pos (by norm_num:0<(2:ℝ))
  have pr:0<prefactor L H:=by unfold prefactor;positivity
  have fv:lapse L H (H/t)=H^2*(1-t^4)/(L^2*t^2):=by unfold lapse;field_simp [ht.1.ne',hH.ne',hL.ne'] <;> ring
  have bv:B L (H/t)=H^2/(t^2*L^2):=by unfold B;ring
  have dv:B L (H/t)-lapse L H (H/t)=H^2*t^2/L^2:=by rw [fv,bv];field_simp [hL.ne',ht.1.ne'] <;> ring
  have P:(1/sqrt 2)^2*(B L (H/t)-lapse L H (H/t))*B L (H/t)=(prefactor L H)^2:=by
    rw [dv,bv,prefactor];field_simp [ht.1.ne',hL.ne',n2.ne'] <;> ring
  have R:(1/sqrt 2)^2*(B L (H/t)-lapse L H (H/t))*(H/t^2)^2/lapse L H (H/t)=
      (prefactor L H)^2*(opticalWeight L H t)^2:=by
    rw [dv,fv,prefactor,opticalWeight,inverseRoot];simp only [mul_pow,div_pow,one_pow,sq_sqrt tr.le]
    field_simp [hH.ne',ht.1.ne',hL.ne',tr.ne',n2.ne'] <;> ring
  have det:(pulled L H (H/t) (1/sqrt 2) p (-H/t^2*b)).det=
      (prefactor L H)^2*(p^2+(opticalWeight L H t*b)^2):=by
    rw [pull_components f.ne',Matrix.det_fin_two_of]
    calc _=((1/sqrt 2)^2*(B L (H/t)-lapse L H (H/t))*B L (H/t))*p^2+
        ((1/sqrt 2)^2*(B L (H/t)-lapse L H (H/t))*(H/t^2)^2/lapse L H (H/t))*b^2:=by ring
         _=_:=by rw [P,R];ring
  rw [density,det,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,abs_of_pos pr]
/-- A constant-radius strip is available to the *single*-exterior variational
problem: this shows why selecting the doubled horizon-joining eikonal sector
is not the assertion that a long string dominates every possible contour. -/
theorem constant_radius {L H r:ℝ}(hL:0<L)(hH:0<H)(ext:H<r)(p:ℝ):
    density L H r p 0=prefactor L H*|p|:=by
  have rr:=hH.trans ext
  have k:0<H/r:=div_pos hH rr
  have u:H/r<1:=(div_lt_one rr).mpr ext
  have e:=optical_pull hL hH (show H/r∈Ioo (0:ℝ) 1 from ⟨k,u⟩) p 0
  rw [show H/(H/r)=r by field_simp [hH.ne',rr.ne']] at e;simpa [sqrt_sq_eq_abs] using e
#print axioms pull_components
#print axioms optical_pull
end AdS5CFT4.Moduli.Lightlike
