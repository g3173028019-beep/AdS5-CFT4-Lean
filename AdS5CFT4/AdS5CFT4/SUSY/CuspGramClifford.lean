import AdS5CFT4.SUSY.DInstantonEuclideanSlash
import AdS5CFT4.SUSY.ZaremboCalibration

/-! Generalized Euclidean Maldacena–Wilson cusp. Both tangents and
both independent internal unit scalar couplings are actual real
vectors in the ten-label Clifford space: four external Euclidean
axes and six scalar labels. The latter are NOT additional spacetime
directions. Reuse the general real dot-product lemmas from the
independent Zarembo calibration, not its fixed contour isometry.
Primary arXiv:1203.1913 (generalized cusp) and hep-th/0205160.
We work with the complexified local Poincaré seed only. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.WilsonCusp
open IIBSpin EuInstanton
open ZaremboCalibration (dot dot_comm dot_add dot_sub dot_smul dot_sub_right dot_smul_right dot_nonneg dot_zero)
abbrev X:=I10→ℝ
abbrev V:=S32→ℂ

def extAxis:I10→Bool:=Sum.elim (fun i=>decide (i.val<4)) (fun _=>false)
def supported(b:Bool)(x:X):Prop:=∀i,extAxis i≠b→x i=0
lemma cross_dot {x n:X}(hx:supported true x)(hn:supported false n):dot x n=0:=by
 unfold dot
 apply Finset.sum_eq_zero
 intro i hi
 cases E:extAxis i
 · rw [hx i (by simp [E]),zero_mul]
 · rw [hn i (by simp [E]),mul_zero]
lemma dot_add_right(x y z:X):dot x (y+z)=dot x y+dot x z:=by
 rw [dot_comm x,dot_add,dot_comm y x,dot_comm z x]
lemma norm_dot(x:X):euNorm x=dot x x:=by simp [euNorm,dot,pow_two]
lemma slash_add(x y:X):slash (x+y)=slash x+slash y:=by
 unfold slash
 simp only [Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]
lemma slash_sub(x y:X):slash (x-y)=slash x-slash y:=by
 unfold slash
 simp only [Pi.sub_apply,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib]
lemma slash_scale(a:ℝ)(x:X):slash (a • x)=(a:ℂ) • slash x:=by
 unfold slash
 simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.smul_sum,smul_smul]
lemma slash_sq(x:X):slash x*slash x=(dot x x:ℂ) • (1:M32):=by rw [slash_square,norm_dot]
theorem slash_cliff(x y:X):slash x*slash y+slash y*slash x=(2*(dot x y:ℂ)) • (1:M32):=by
 calc
  _=slash (x+y)*slash (x+y)-slash x*slash x-slash y*slash y:=by rw [slash_add];noncomm_ring
  _=_:=by
   rw [slash_sq,slash_sq,slash_sq,dot_add,dot_add_right,dot_add_right,dot_comm y x]
   push_cast
   module
lemma slash_anti {x y:X}(h:dot x y=0):slash x*slash y= -(slash y*slash x):=by
 have E:=slash_cliff x y
 rw [h,Complex.ofReal_zero,mul_zero,zero_smul] at E
 exact eq_neg_of_add_eq_zero_left E
lemma slash_chiral(x:X):chirality*slash x= -(slash x*chirality):=by
 unfold slash EuInstanton.EΓ
 simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,chirality_anti10,smul_neg,Finset.sum_neg_distrib]

def gate(t n:X):M32:=Complex.I • slash t+slash n
lemma gate_sub(t u n m:X):gate (t-u) (n-m)=gate t n-gate u m:=by
 unfold gate
 rw [slash_sub,slash_sub,smul_sub]
 abel
lemma gate_scale(a:ℝ)(t n:X):gate (a • t) (a • n)=(a:ℂ) • gate t n:=by
 unfold gate
 rw [slash_scale,slash_scale,smul_add,smul_comm]
lemma generic_anticomm {A:Type*}[Ring A][Algebra ℂ A](T U R S:A)(a b:ℂ)
 (h1:T*U+U*T=(2*a) • (1:A))(h2:R*S+S*R=(2*b) • (1:A))
 (h3:T*S+S*T=0)(h4:U*R+R*U=0):
 (Complex.I • T+R)*(Complex.I • U+S)+(Complex.I • U+S)*(Complex.I • T+R)=(2*(b-a)) • (1:A):=by
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 calc
  _= -(T*U+U*T)+(R*S+S*R)+Complex.I • (T*S+S*T)+Complex.I • (U*R+R*U):=by
   simp only [smul_add,neg_add,smul_smul,Complex.I_mul_I,neg_one_smul];abel
  _=_:=by rw [h1,h2,h3,h4,smul_zero,add_zero,add_zero,←neg_smul,←add_smul];congr 1;ring

theorem actual_gate_anticomm {t u n m:X}(ht:supported true t)(hu:supported true u)
 (hn:supported false n)(hm:supported false m):
 gate t n*gate u m+gate u m*gate t n=
 (2*((dot n m:ℂ)-(dot t u:ℂ))) • (1:M32):=by
 have A:=slash_cliff t m
 have B:=slash_cliff u n
 rw [cross_dot ht hm,Complex.ofReal_zero,mul_zero,zero_smul] at A
 rw [cross_dot hu hn,Complex.ofReal_zero,mul_zero,zero_smul] at B
 exact generic_anticomm _ _ _ _ _ _ (slash_cliff t u) (slash_cliff n m) A B

theorem common_necessary {t u n m:X}(ht:supported true t)(hu:supported true u)
 (hn:supported false n)(hm:supported false m){v:V}(hv:v≠0)
 (h1:gate t n*ᵥ v=0)(h2:gate u m*ᵥ v=0):dot t u=dot n m:=by
 have E:=congrArg (fun A:M32=>A*ᵥ v) (actual_gate_anticomm ht hu hn hm)
 rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,h1,h2,
  Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero,Matrix.smul_mulVec,Matrix.one_mulVec] at E
 have H:(2*((dot n m:ℂ)-(dot t u:ℂ)))=0:=(smul_eq_zero.mp E.symm).resolve_right hv
 have J:(dot n m:ℂ)-(dot t u:ℂ)=0:=(mul_eq_zero.mp H).resolve_left (by norm_num)
 exact_mod_cast (sub_eq_zero.mp J).symm
#print axioms slash_cliff
#print axioms slash_chiral
#print axioms actual_gate_anticomm
#print axioms common_necessary
end AdS5CFT4.SUSY.WilsonCusp
