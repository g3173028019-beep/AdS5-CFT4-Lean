import AdS5CFT4.Protected.ShapeTensorCurve
/-! Two actual real-parameter derivative jets of complex scalar
curve contractions. Their first and second derivatives are carried
by HasDerivAt, so the traced rough Laplacian is an actual geodesic
second derivative, not a formal copied harmonic eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor
open Finset Real
structure CurveJet where
 f:ℝ→ℂ
 d:ℝ→ℂ
 dd:ℝ→ℂ
 first:∀t,HasDerivAt f (d t) t
 second:∀t,HasDerivAt d (dd t) t
def trigJet(a b c:ℂ):CurveJet where
 f t:=a+b*(cos t:ℂ)+c*(sin t:ℂ)
 d t:= -b*(sin t:ℂ)+c*(cos t:ℂ)
 dd t:= -b*(cos t:ℂ)-c*(sin t:ℂ)
 first t:=by
   have B:HasDerivAt (fun t:ℝ=>(cos t:ℂ)) (-(sin t:ℂ)) t:=by simpa using (hasDerivAt_cos t).ofReal_comp
   have C:HasDerivAt (fun t:ℝ=>(sin t:ℂ)) (cos t:ℂ) t:=(hasDerivAt_sin t).ofReal_comp
   convert ((B.const_mul b).const_add a).add (C.const_mul c) using 1 <;>ring
 second t:=by
   have B:HasDerivAt (fun t:ℝ=>(cos t:ℂ)) (-(sin t:ℂ)) t:=by simpa using (hasDerivAt_cos t).ofReal_comp
   have C:HasDerivAt (fun t:ℝ=>(sin t:ℂ)) (cos t:ℂ) t:=(hasDerivAt_sin t).ofReal_comp
   convert (C.const_mul (-b)).add (B.const_mul c) using 1 <;>ring
def jetMul(J K:CurveJet):CurveJet where
 f t:=J.f t*K.f t
 d t:=J.d t*K.f t+J.f t*K.d t
 dd t:=J.dd t*K.f t+2*J.d t*K.d t+J.f t*K.dd t
 first t:=by convert (J.first t).mul (K.first t) using 1 <;>ring
 second t:=by convert ((J.second t).mul (K.first t)).add ((J.first t).mul (K.second t)) using 1 <;>ring
def jetPow(J:CurveJet)(n:ℕ):CurveJet where
 f t:=J.f t^n
 d t:=(n:ℂ)*J.f t^(n-1)*J.d t
 dd t:=(n:ℂ)*((n-1:ℕ):ℂ)*J.f t^(n-2)*(J.d t)^2+(n:ℂ)*J.f t^(n-1)*J.dd t
 first t:=by convert (J.first t).pow n using 1 <;>ring
 second t:=by
   rcases n with _|_ |n
   · simp;exact hasDerivAt_const t 0
   · simpa using J.second t
   · have H:=(((J.first t).pow (n+1)).const_mul ((n:ℂ)+2)).mul (J.second t)
     convert H using 1
     · funext r
       simp only [Pi.mul_apply,Pi.pow_apply,Nat.succ_sub_one,Nat.cast_succ]
       ring
     · simp only [Pi.pow_apply,Nat.succ_sub_one,Nat.cast_succ,show n.succ.succ-2=n by omega,show n+2-2=n by omega,show 2+n-2=n by omega]
       ring
lemma jet_first_read(J:CurveJet)(t:ℝ):deriv J.f t=J.d t:=(J.first t).deriv
lemma jet_second_read(J:CurveJet)(t:ℝ):deriv (deriv J.f) t=J.dd t:=by
 rw [show deriv J.f=J.d by funext t;exact jet_first_read J t,(J.second t).deriv]
def yJet(x e:V):CurveJet:=trigJet 0 (Y x) (Y e)
def wJet(x e a:V):CurveJet:=trigJet ((realDot a e:ℂ)*W x e) (W x a-(realDot a e:ℂ)*W x e) (W e a)
def tensor(q:ℕ)(x a b:V):ℂ:=Y x^q*W x a*W x b
def tensorJet(q:ℕ)(x e a b:V):CurveJet:=jetMul (jetMul (jetPow (yJet x e) q) (wJet x e a)) (wJet x e b)
lemma tensor_curve_read(q:ℕ)(x e a b:V)(t:ℝ):
 (tensorJet q x e a b).f t=tensor q (curve x e t) (parallel x e a t) (parallel x e b t):=by
 unfold tensorJet jetMul jetPow tensor yJet wJet trigJet
 simp [Y_curve,W_parallel_curve,mul_comm]
lemma tensor_jet_d(q:ℕ)(x e a b:V):
 (tensorJet q x e a b).d 0=(q:ℂ)*Y x^(q-1)*Y e*W x a*W x b+
 Y x^q*(W e a*W x b+W x a*W e b):=by
 simp [tensorJet,jetMul,jetPow,yJet,wJet,trigJet,sin_zero,cos_zero];ring
lemma tensor_jet_dd(q:ℕ)(x e a b:V):
 (tensorJet q x e a b).dd 0=
 (q:ℂ)*((q-1:ℕ):ℂ)*Y x^(q-2)*Y e^2*W x a*W x b-
 (q:ℂ)*Y x^(q-1)*Y x*W x a*W x b+
 2*(q:ℂ)*Y x^(q-1)*Y e*(W e a*W x b+W x a*W e b)+
 Y x^q*((-W x a+(realDot a e:ℂ)*W x e)*W x b+
   2*W e a*W e b+W x a*(-W x b+(realDot b e:ℂ)*W x e)):=by
 simp [tensorJet,jetMul,jetPow,yJet,wJet,trigJet,sin_zero,cos_zero];ring
theorem geodesic_first(q:ℕ)(x e a b:V):
 deriv (fun t=>tensor q (curve x e t) (parallel x e a t) (parallel x e b t)) 0=
 (q:ℂ)*Y x^(q-1)*Y e*W x a*W x b+
 Y x^q*(W e a*W x b+W x a*W e b):=by
 rw [show (fun t=>tensor q (curve x e t) (parallel x e a t) (parallel x e b t))=(tensorJet q x e a b).f by funext t;exact (tensor_curve_read q x e a b t).symm]
 rw [jet_first_read,tensor_jet_d]
theorem geodesic_second(q:ℕ)(x e a b:V):
 deriv (deriv (fun t=>tensor q (curve x e t) (parallel x e a t) (parallel x e b t))) 0=
 (tensorJet q x e a b).dd 0:=by
 rw [show (fun t=>tensor q (curve x e t) (parallel x e a t) (parallel x e b t))=(tensorJet q x e a b).f by funext t;exact (tensor_curve_read q x e a b t).symm]
 exact jet_second_read _ _
end AdS5CFT4.Protected.ShapeTensor
#print axioms AdS5CFT4.Protected.ShapeTensor.geodesic_first
#print axioms AdS5CFT4.Protected.ShapeTensor.geodesic_second
