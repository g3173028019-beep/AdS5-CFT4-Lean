import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! The literal 4+6 conformal distance and twelve-dimensional
null-cone embedding of the hidden ten-dimensional generating
function (Caron-Huot–Trinh, arXiv:1809.09173, §5, eqs.5.9–12).
We use complexification to accommodate null six-vector R-symmetry
polarizations. The Lorentzian real slice of the embedding pairing
has two times: the four-dimensional Lorentzian quadratic form and
one additional null pair. No physical new 10D boundary CFT assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Finset
open scoped Classical
abbrev X4:=Fin 4→ℂ
abbrev Y6:=Fin 6→ℂ
abbrev V10:=X4×Y6
abbrev W12 := Prod ℂ (Prod ℂ V10)

def eta(i:Fin 4):ℂ:=if i=0 then -1 else 1
def b4(x z:X4):ℂ:=∑i:Fin 4,eta i*x i*z i
def b6(y t:Y6):ℂ:=∑i:Fin 6,y i*t i
def b10(v w:V10):ℂ:=b4 v.1 w.1+b6 v.2 w.2/2
def q10(v:V10):ℂ:=b10 v v
def q4(x z:X4):ℂ:=b4 (x-z) (x-z)
def yNull(y:Y6):Prop:=b6 y y=0

def lift10(x:X4)(y:Y6)(a:ℂ):V10:=(x,a • y)
def lift12(v:V10):W12:=(1,q10 v,v)
def wPair(v w:W12):ℂ:= -(v.1*w.2.1+v.2.1*w.1)/2+b10 v.2.2 w.2.2

lemma b4_sym(x z:X4):b4 x z=b4 z x:=by
 unfold b4
 apply sum_congr rfl
 intro i _;ring
lemma b6_sym(y t:Y6):b6 y t=b6 t y:=by
 unfold b6
 apply sum_congr rfl
 intro i _;ring
lemma b6_scale(y t:Y6)(a b:ℂ):b6 (a • y) (b • t)=a*b*b6 y t:=by
 unfold b6
 rw [mul_sum]
 apply sum_congr rfl
 intro i _
 simp [Pi.smul_apply,smul_eq_mul];ring
lemma actual_distance10(v w:V10):q10 (v-w)=q10 v+q10 w-2*b10 v w:=by
 have E(x z:X4):b4 (x-z) (x-z)=b4 x x+b4 z z-2*b4 x z:=by
  unfold b4
  simp only [Pi.sub_apply]
  have H(i:Fin 4):eta i*(x i-z i)*(x i-z i)=eta i*x i*x i+eta i*z i*z i-2*(eta i*x i*z i):=by ring
  simp only [H,sum_add_distrib,sum_sub_distrib,←mul_sum]
 have F(y t:Y6):b6 (y-t) (y-t)=b6 y y+b6 t t-2*b6 y t:=by
  unfold b6
  simp only [Pi.sub_apply]
  have H(i:Fin 6):(y i-t i)*(y i-t i)=y i*y i+t i*t i-2*(y i*t i):=by ring
  simp only [H,sum_add_distrib,sum_sub_distrib,←mul_sum]
 unfold q10 b10
 change b4 (v.1-w.1) (v.1-w.1)+b6 (v.2-w.2) (v.2-w.2)/2=_
 rw [E,F]
 ring

theorem hidden_pair_distance(x z:X4)(y t:Y6)(a b:ℂ)(Y:yNull y)(T:yNull t):
 q10 (lift10 x y a-lift10 z t b)=q4 x z-a*b*b6 y t:=by
 have E:b6 (a • y) (b • t)=a*b*b6 y t:=b6_scale y t a b
 have Ya:b6 (a • y) (a • y)=0:=by rw [b6_scale,show b6 y y=0 from Y,mul_zero]
 have Tb:b6 (b • t) (b • t)=0:=by rw [b6_scale,show b6 t t=0 from T,mul_zero]
 have F(y t:Y6):b6 (y-t) (y-t)=b6 y y+b6 t t-2*b6 y t:=by
  unfold b6
  simp only [Pi.sub_apply]
  have H(i:Fin 6):(y i-t i)*(y i-t i)=y i*y i+t i*t i-2*(y i*t i):=by ring
  simp only [H,sum_add_distrib,sum_sub_distrib,←mul_sum]
 change q4 x z+b6 (a • y-b • t) (a • y-b • t)/2=_
 rw [F,Ya,Tb,E]
 ring

theorem actual_null(v:V10):wPair (lift12 v) (lift12 v)=0:=by simp [wPair,lift12,q10]
theorem actual_embedding_pair(v w:V10):(-2:ℂ)*wPair (lift12 v) (lift12 w)=q10 (v-w):=by
 rw [actual_distance10]
 simp [wPair,lift12,q10];ring
theorem actual_hidden_embedding_distance(x z:X4)(y t:Y6)(a b:ℂ)(Y:yNull y)(T:yNull t):
 (-2:ℂ)*wPair (lift12 (lift10 x y a)) (lift12 (lift10 z t b))=q4 x z-a*b*b6 y t:=by
 rw [actual_embedding_pair,hidden_pair_distance _ _ _ _ _ _ Y T]

def distance(w:Fin 4→W12)(i j:Fin 4):ℂ:=(-2:ℂ)*wPair (w i) (w j)
def crossU(w:Fin 4→W12):ℂ:=distance w 0 1*distance w 2 3/(distance w 0 2*distance w 1 3)
def crossV(w:Fin 4→W12):ℂ:=distance w 0 3*distance w 1 2/(distance w 0 2*distance w 1 3)
def scalarFour(G:ℂ→ℂ→ℂ)(w:Fin 4→W12):ℂ:=G (crossU w) (crossV w)/(distance w 0 1*distance w 2 3)^4

def pairIsometry(f:W12→W12):Prop:=∀v w,wPair (f v) (f w)=wPair v w

theorem hidden_distance_covariance(f:W12→W12)(H:pairIsometry f)(w:Fin 4→W12)(G:ℂ→ℂ→ℂ):
 (∀i j,distance (f ∘ w) i j=distance w i j) ∧
 crossU (f ∘ w)=crossU w ∧ crossV (f ∘ w)=crossV w ∧ scalarFour G (f ∘ w)=scalarFour G w:=by
 have D(i j:Fin 4):distance (f ∘ w) i j=distance w i j:=by unfold distance;rw [Function.comp_apply,Function.comp_apply,H]
 have U:crossU (f ∘ w)=crossU w:=by simp [crossU,D]
 have V:crossV (f ∘ w)=crossV w:=by simp [crossV,D]
 exact ⟨D,U,V,by simp [scalarFour,U,V,D]⟩

lemma b4_scale(x z:X4)(a b:ℂ):b4 (a • x) (b • z)=a*b*b4 x z:=by
 unfold b4
 rw [mul_sum]
 apply sum_congr rfl
 intro i _
 simp [Pi.smul_apply,smul_eq_mul];ring

theorem signature_null_pair(w:W12):
 wPair w w= -((w.1+w.2.1)/2)^2+((w.1-w.2.1)/2)^2+b10 w.2.2 w.2.2:=by
 unfold wPair;ring

theorem actual_wPair_rescale(v w:W12)(r s:ℂ):wPair (r • v) (s • w)=r*s*wPair v w:=by
 change -(r*v.1*(s*w.2.1)+r*v.2.1*(s*w.1))/2+b10 (r • v.2.2) (s • w.2.2)=_
 unfold b10 wPair
 change _=_
 -- Re-fold the left scalar components after unfolding the RHS.
 simp [b10,b4_scale,b6_scale,smul_eq_mul]
 ring

def rescale(w:Fin 4→W12)(r:Fin 4→ℂ):Fin 4→W12:=fun i=>r i • w i

lemma actual_scaled_distance(w:Fin 4→W12)(r:Fin 4→ℂ)(i j:Fin 4):
 distance (rescale w r) i j=r i*r j*distance w i j:=by
 unfold distance rescale
 rw [actual_wPair_rescale]
 ring

theorem projective_weights(w:Fin 4→W12)(r:Fin 4→ℂ)(R:∀i,r i≠0)
 (A:distance w 0 2≠0)(B:distance w 1 3≠0)
 (C:distance w 0 1≠0)(D:distance w 2 3≠0)(G:ℂ→ℂ→ℂ):
 crossU (rescale w r)=crossU w ∧ crossV (rescale w r)=crossV w ∧
 scalarFour G (rescale w r)=scalarFour G w/(r 0*r 1*r 2*r 3)^4:=by
 have U:crossU (rescale w r)=crossU w:=by
  unfold crossU
  simp_rw [actual_scaled_distance]
  field_simp [R,A,B] <;>ring
 have V:crossV (rescale w r)=crossV w:=by
  unfold crossV
  simp_rw [actual_scaled_distance]
  field_simp [R,A,B] <;>ring
 refine ⟨U,V,?_⟩
 rw [scalarFour,scalarFour,U,V,actual_scaled_distance,actual_scaled_distance]
 field_simp [R,C,D] <;>ring

#print axioms projective_weights
#print axioms actual_hidden_embedding_distance
#print axioms hidden_distance_covariance
end AdS5CFT4.Protected.HiddenTen
