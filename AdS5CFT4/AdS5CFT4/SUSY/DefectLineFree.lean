import AdS5CFT4.SUSY.DefectLineCrossing
/-! Actual three Wick contractions of the independent free
D1 scalar at the leading strong-coupling worldsheet point,
with complex SO(5) null polarizations. The free bulk fields
and their Gaussian Wick rule are physical input
(arXiv:1806.01862 §3.3, arXiv:2103.10440 §III);
full cross-ratio dependence follows algebraically, not
from a dynamical tree-contact approximation. -/
noncomputable section
open BigOperators Real Set
namespace AdS5CFT4.SUSY.DefectLine

abbrev Times:=Fin 4→ℝ
abbrev Pol:=Fin 4→Fin 5→ℂ
def dt(t:Times)(i j:Fin 4):ℂ:=(t i:ℂ)-(t j:ℂ)
def yy(Y:Pol)(i j:Fin 4):ℂ:=∑a:Fin 5,Y i a*Y j a
def two(t:Times)(Y:Pol)(i j:Fin 4):ℂ:=yy Y i j/(dt t i j)^2
def wick(t:Times)(Y:Pol):ℂ:=
 two t Y 0 1*two t Y 2 3+two t Y 0 2*two t Y 1 3+two t Y 0 3*two t Y 1 2
def timeX(t:Times):ℂ:=dt t 0 1*dt t 2 3/(dt t 0 2*dt t 1 3)
def polX(Y:Pol):ℂ:=yy Y 0 1*yy Y 2 3/(yy Y 0 2*yy Y 1 3)
def polY(Y:Pol):ℂ:=yy Y 0 3*yy Y 1 2/(yy Y 0 2*yy Y 1 3)

lemma true_time_relation(t:Times)(h02:dt t 0 2≠0)(h13:dt t 1 3≠0):
 1-timeX t=dt t 0 3*dt t 1 2/(dt t 0 2*dt t 1 3):=by
 unfold timeX
 field_simp [h02,h13]
 unfold dt;ring
lemma time_ratio(t:Times)(h02:dt t 0 2≠0)(h13:dt t 1 3≠0)(h03:dt t 0 3≠0)(h12:dt t 1 2≠0):
 timeX t/(1-timeX t)=dt t 0 1*dt t 2 3/(dt t 0 3*dt t 1 2):=by
 rw [true_time_relation t h02 h13]
 unfold timeX
 field_simp [h02,h13,h03,h12]
 <;>ring

theorem normalized_wick(t:Times)(Y:Pol)(ht:∀i j:Fin 4,i≠j→dt t i j≠0)
 (h01:yy Y 0 1≠0)(h23:yy Y 2 3≠0)(h02:yy Y 0 2≠0)(h13:yy Y 1 3≠0):
 wick t Y/(two t Y 0 1*two t Y 2 3)=1+(timeX t)^2/polX Y+
 (timeX t/(1-timeX t))^2*polY Y/polX Y:=by
 have hk(i j:Fin 4)(h:i≠j):dt t i j≠0:=ht i j h
 have P:two t Y 0 1*two t Y 2 3≠0:=
  mul_ne_zero (div_ne_zero h01 (pow_ne_zero 2 (hk 0 1 (by decide))))
   (div_ne_zero h23 (pow_ne_zero 2 (hk 2 3 (by decide))))
 have R1:two t Y 0 2*two t Y 1 3/(two t Y 0 1*two t Y 2 3)=(timeX t)^2/polX Y:=by
  unfold two timeX polX
  field_simp [h01,h23,h02,h13,hk 0 1 (by decide),hk 2 3 (by decide),hk 0 2 (by decide),hk 1 3 (by decide)]
  <;>ring
 have R2:two t Y 0 3*two t Y 1 2/(two t Y 0 1*two t Y 2 3)=
     (timeX t/(1-timeX t))^2*polY Y/polX Y:=by
  rw [time_ratio t (hk 0 2 (by decide)) (hk 1 3 (by decide)) (hk 0 3 (by decide)) (hk 1 2 (by decide))]
  unfold two polX polY
  field_simp [h01,h23,h02,h13,hk 0 1 (by decide),hk 2 3 (by decide),hk 0 3 (by decide),hk 1 2 (by decide)]
  <;>ring
 rw [wick,add_div,add_div,div_self P,R1,R2]

def free0(x:ℝ):ℝ:=1+(x/(1-x))^2
def free1(x:ℝ):ℝ:= -(x/(1-x))^2
def free2(x:ℝ):ℝ:=x^2+(x/(1-x))^2
def freeF(x:ℝ):ℝ:=x-x^2/(1-x)
theorem free_read(x z w:ℝ):
 A free0 free1 free2 x z w=1+x^2*(z⁻¹*w⁻¹)+(x/(1-x))^2*((1-z⁻¹)*(1-w⁻¹)):=by
 unfold A free0 free1 free2;ring
theorem free_top{x:ℝ}(hx:x≠0)(h1:x≠1):topo free0 free1 free2 x=3:=by
 unfold topo A free0 free1 free2
 field_simp [hx,sub_ne_zero.mpr h1.symm]
 <;>ring
theorem free_reduced{x:ℝ}(h1:x≠1):reduced free0 free1 x=freeF x:=by
 unfold reduced free0 free1 freeF
 field_simp [sub_ne_zero.mpr h1.symm]
 <;>ring
theorem free_jet{x:ℝ}(h1:x≠1):
 HasDerivAt freeF (1-(2*x-x^2)/(1-x)^2) x:=by
 have T:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by
  convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1
  · rfl
  · norm_num
 have H:=(hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div T (sub_ne_zero.mpr h1.symm))
 convert H using 1
 · rfl
 · simp only [id_eq,Pi.pow_apply,Nat.reduceSub,pow_one]
   field_simp [sub_ne_zero.mpr h1.symm]
   <;>ring

theorem free_Ward_reconstruction{x:ℝ}(hx:x≠0)(h1:x≠1)(z w:ℝ):
 A free0 free1 free2 x z w=solved 3 freeF x z w:=by
 rw [solved,(free_jet h1).deriv]
 unfold freeF A free0 free1 free2
 field_simp [hx,sub_ne_zero.mpr h1.symm]
 <;>ring
theorem free_crossing_at{x:ℝ}(hx:x∈Ioo (0:ℝ) 1):CrossAt free0 free1 free2 x:=by
 apply (cross_coeff_iff _ _ _ x).mpr
 unfold CrossCoeffs free0 free1 free2
 have h1:1-x≠0:=sub_ne_zero.mpr hx.2.ne'
 have h2:1-(1-x)≠0:=by rw [sub_sub_cancel];exact hx.1.ne'
 constructor
 · field_simp [hx.1.ne',h1,h2];ring
 · constructor <;>field_simp [hx.1.ne',h1,h2] <;>ring

#print axioms normalized_wick
#print axioms free_top
#print axioms free_Ward_reconstruction
#print axioms free_crossing_at
end AdS5CFT4.SUSY.DefectLine
