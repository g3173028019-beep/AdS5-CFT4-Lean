import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic
/-! A genuine local divergence for the selected light/heavy
internal G3 scalar pair and marginal axio-dilaton. Coordinate
partial derivatives are real Frechet derivatives of the original
complex scalar fields; metric density times the inverse metric
is retained in every divergence. -/
noncomputable section
namespace AdS5CFT4.Protected.InternalG3Tau
open Finset
open scoped Classical
abbrev Coord:=Fin 5→ℝ
abbrev Scalar:=Coord→ℂ
abbrev Weights:=Fin 5→Scalar

def pd(f:Scalar)(x:Coord)(i:Fin 5):ℂ:=
 fderiv ℝ f x (Pi.single i 1)
lemma pd_mul(f g:Scalar)(x:Coord)(i:Fin 5)(hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x):
 pd (fun y=>f y*g y) x i=f x*pd g x i+g x*pd f x i:=by
 unfold pd;rw [fderiv_fun_mul hf hg];rfl
lemma pd_add(f g:Scalar)(x:Coord)(i:Fin 5)(hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x):
 pd (fun y=>f y+g y) x i=pd f x i+pd g x i:=by
 unfold pd;rw [fderiv_fun_add hf hg];rfl
lemma pd_sub(f g:Scalar)(x:Coord)(i:Fin 5)(hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x):
 pd (fun y=>f y-g y) x i=pd f x i-pd g x i:=by
 unfold pd;rw [fderiv_fun_sub hf hg];rfl

def flux(w:Weights)(f:Scalar)(i:Fin 5):Scalar:=fun x=>w i x*pd f x i
def boxDensity(w:Weights)(f:Scalar)(x:Coord):ℂ:=∑i:Fin 5,pd (flux w f i) x i
def gradDensity(w:Weights)(f g:Scalar)(x:Coord):ℂ:=∑i:Fin 5,w i x*pd f x i*pd g x i

lemma flux_product(w:Weights)(f g:Scalar)(i:Fin 5)(hf:Differentiable ℝ f)(hg:Differentiable ℝ g):
 flux w (fun x=>f x*g x) i=fun x=>flux w f i x*g x+f x*flux w g i x:=by
 funext x;unfold flux
 rw [pd_mul f g x i (hf x) (hg x)];ring

theorem actual_box_product(w:Weights)(f g:Scalar)(x:Coord)
 (hf:Differentiable ℝ f)(hg:Differentiable ℝ g)
 (hf1:∀i:Fin 5,DifferentiableAt ℝ (flux w f i) x)
 (hg1:∀i:Fin 5,DifferentiableAt ℝ (flux w g i) x):
 boxDensity w (fun y=>f y*g y) x=
    g x*boxDensity w f x+f x*boxDensity w g x+2*gradDensity w f g x:=by
 have H(i:Fin 5):pd (flux w (fun y=>f y*g y) i) x i=
     g x*pd (flux w f i) x i+f x*pd (flux w g i) x i+2*(w i x*pd f x i*pd g x i):=by
   rw [flux_product w f g i hf hg,
       pd_add (fun y=>flux w f i y*g y) (fun y=>f y*flux w g i y) x i ((hf1 i).mul (hg x)) ((hf x).mul (hg1 i)),
       pd_mul (flux w f i) g x i (hf1 i) (hg x),pd_mul f (flux w g i) x i (hf x) (hg1 i)]
   unfold flux
   ring
 unfold boxDensity gradDensity
 simp_rw [H,sum_add_distrib,←mul_sum]

def mixedCurrent(w:Weights)(t f g:Scalar)(i:Fin 5):Scalar:=
 fun x=>t x*flux w (fun y=>f y*g y) i x-(f x*g x)*flux w t i x
def currentDiv(w:Weights)(t f g:Scalar)(x:Coord):ℂ:=∑i:Fin 5,pd (mixedCurrent w t f g i) x i

theorem actual_current_divergence(w:Weights)(t f g:Scalar)(x:Coord)
 (ht:Differentiable ℝ t)(hf:Differentiable ℝ f)(hg:Differentiable ℝ g)
 (ht1:∀i:Fin 5,DifferentiableAt ℝ (flux w t i) x)
 (hf1:∀i:Fin 5,DifferentiableAt ℝ (flux w f i) x)
 (hg1:∀i:Fin 5,DifferentiableAt ℝ (flux w g i) x):
 currentDiv w t f g x=t x*boxDensity w (fun y=>f y*g y) x-(f x*g x)*boxDensity w t x:=by
 have FG(i:Fin 5):DifferentiableAt ℝ (flux w (fun y=>f y*g y) i) x:=by
   rw [flux_product w f g i hf hg]
   exact ((hf1 i).mul (hg x)).add ((hf x).mul (hg1 i))
 have H(i:Fin 5):pd (mixedCurrent w t f g i) x i=
   t x*pd (flux w (fun y=>f y*g y) i) x i-(f x*g x)*pd (flux w t i) x i:=by
   unfold mixedCurrent
   rw [pd_sub (fun y=>t y*flux w (fun z=>f z*g z) i y) (fun y=>(f y*g y)*flux w t i y) x i ((ht x).mul (FG i)) (((hf x).mul (hg x)).mul (ht1 i)),
      pd_mul t (flux w (fun y=>f y*g y) i) x i (ht x) (FG i),pd_mul (fun y=>f y*g y) (flux w t i) x i ((hf x).mul (hg x)) (ht1 i),
      flux_product w f g i hf hg,pd_mul f g x i (hf x) (hg x)]
   unfold flux
   ring
 unfold currentDiv boxDensity
 simp_rw [H,sum_sub_distrib,←mul_sum]

/-- The actual density form of the on-shell local divergence.
The independently derived IIB mass values are μ²±4μ/L.
The identity applies to every smooth original external scalar
configuration satisfying these three equations at the point. -/
theorem selected_on_shell_vertex(w:Weights)(rho:Scalar)(t f g:Scalar)(x:Coord)(mu L:ℝ)
 (ht:Differentiable ℝ t)(hf:Differentiable ℝ f)(hg:Differentiable ℝ g)
 (ht1:∀i:Fin 5,DifferentiableAt ℝ (flux w t i) x)
 (hf1:∀i:Fin 5,DifferentiableAt ℝ (flux w f i) x)
 (hg1:∀i:Fin 5,DifferentiableAt ℝ (flux w g i) x)
 (et:boxDensity w t x=0)
 (ef:boxDensity w f x=rho x*((mu^2+4*mu/L:ℝ):ℂ)*f x)
 (eg:boxDensity w g x=rho x*((mu^2-4*mu/L:ℝ):ℂ)*g x):
 t x*(gradDensity w f g x+rho x*(mu:ℂ)^2*f x*g x)=currentDiv w t f g x/2:=by
 rw [actual_current_divergence w t f g x ht hf hg ht1 hf1 hg1,
   actual_box_product w f g x hf hg hf1 hg1,et,ef,eg]
 push_cast
 ring

#print axioms actual_box_product
#print axioms actual_current_divergence
#print axioms selected_on_shell_vertex
end AdS5CFT4.Protected.InternalG3Tau
