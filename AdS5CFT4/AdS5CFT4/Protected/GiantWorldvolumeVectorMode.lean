import AdS4CFT3.RoundCoframe
import Mathlib

/-! Actual coexact vector mode construction for every positive
integer curl frequency on S³. Reuse ONLY the three minimal 4/3
mathematical modules: the genuine exterior curl/coframe and true
quaternion polynomial mode directional derivatives. No ABJM
physical weight or old full Hilbert eigenspectrum is imported.
The degree n polynomial selects curl +(n+2); in the coexact vector
notation l=n+1 this is +(l+1), l≥1. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open AdS4CFT3.OneLoop.Frame
open Quaternion Complex Finset
open scoped Quaternion Topology Classical

abbrev VecField:=Fin 3→H→ℂ

def bodyCurl(A:VecField):VecField:=fun i q=>cartCurl (fun j=>A j q) (fun j k=>E j (A k) q) i

def bodyDiv(A:VecField)(q:H):ℂ:=∑i:Fin 3,E i (A i) q

theorem actual_bodyCurl(A:VecField){q:H}(hq:‖q‖=1)(hA:∀i,DifferentiableAt ℝ (A i) q):
 (fun i=>bodyCurl A i q)=geoCurl (fromCart A) q:=by
 have hn:q≠0:=by intro h;rw [h,norm_zero] at hq;norm_num at hq
 exact (fromCart_curl hn hA).symm

lemma E_scale(c:ℂ)(i:Fin 3){f:H→ℂ}{q:H}(h:DifferentiableAt ℝ f q):
 E i (fun r=>c*f r) q=c*E i f q:=by
 unfold E
 rw [(h.hasFDerivAt.const_mul c).fderiv]
 simp

def scaleVec(c:ℂ)(A:VecField):VecField:=fun i q=>c*A i q

theorem actual_curl_scale(c:ℂ)(A:VecField)(hA:∀i q,DifferentiableAt ℝ (A i) q):
 bodyCurl (scaleVec c A)=scaleVec c (bodyCurl A):=by
 funext i q
 have Z(j k:Fin 3):E j (scaleVec c A k) q=c*E j (A k) q:=E_scale _ _ (hA k q)
 fin_cases i <;>simp [bodyCurl,scaleVec,cartCurl,Z] <;>ring

theorem actual_div_scale(c:ℂ)(A:VecField)(q:H)(hA:∀i,DifferentiableAt ℝ (A i) q):
 bodyDiv (scaleVec c A) q=c*bodyDiv A q:=by
 unfold bodyDiv
 have Z(i:Fin 3):E i (scaleVec c A i) q=c*E i (A i) q:=E_scale _ _ (hA i)
 simp_rw [Z,←mul_sum]

def seedOrbital(n:ℕ)(x y:ℂ):H→ℂ:=mode x y 0 n

def positiveVec(n:ℕ)(x y:ℂ):VecField:=fun i q=>![1,-Complex.I,0] i*seedOrbital n x y q

lemma seed_diff(n:ℕ)(x y:ℂ)(q:H):DifferentiableAt ℝ (seedOrbital n x y) q:=
 ((aCL x y).differentiableAt.pow 0).mul ((bCL x y).differentiableAt.pow n)
lemma positive_vec_diff(n:ℕ)(x y:ℂ)(i:Fin 3)(q:H):DifferentiableAt ℝ (positiveVec n x y i) q:=
 (seed_diff n x y q).const_mul _

theorem actual_positive_curl_eigen(n:ℕ)(x y:ℂ):
 bodyCurl (positiveVec n x y)=scaleVec ((n:ℂ)+2) (positiveVec n x y):=by
 funext i q
 obtain ⟨h0,h1,h2⟩:=mode_ladders x y 0 n q
 simp only [Nat.cast_zero,zero_mul,zero_add,zero_sub,zero_pow] at h0 h1 h2
 change E 0 (seedOrbital n x y) q=_ at h0
 change E 1 (seedOrbital n x y) q=_ at h1
 change E 2 (seedOrbital n x y) q=_ at h2
 have Z(a b:Fin 3):E a (positiveVec n x y b) q=(![1,-Complex.I,0]:Fin 3→ℂ) b*E a (seedOrbital n x y) q:=E_scale _ _ (seed_diff n x y q)
 unfold seedOrbital at h0 h1 h2
 fin_cases i <;>simp [positiveVec,bodyCurl,scaleVec,cartCurl,Z,h0,h1,h2,seedOrbital] <;>
  ring_nf <;>try simp [Complex.I_sq] <;>ring

theorem actual_positive_div_zero(n:ℕ)(x y:ℂ)(q:H):bodyDiv (positiveVec n x y) q=0:=by
 obtain ⟨h0,h1,h2⟩:=mode_ladders x y 0 n q
 simp only [Nat.cast_zero,zero_mul,zero_add,zero_sub] at h0 h1 h2
 change E 0 (seedOrbital n x y) q=_ at h0
 change E 1 (seedOrbital n x y) q=_ at h1
 change E 2 (seedOrbital n x y) q=_ at h2
 have Z(a b:Fin 3):E a (positiveVec n x y b) q=(![1,-Complex.I,0]:Fin 3→ℂ) b*E a (seedOrbital n x y) q:=E_scale _ _ (seed_diff n x y q)
 simp [bodyDiv,Fin.sum_univ_three,Z,h0,h1,h2] <;>ring

theorem actual_seed_value(n:ℕ):positiveVec n 0 1 0 (1:H)=1:=by
 have B:bCL 0 1 (1:H)=0*(-Complex.I*((1:H).imI:ℂ)-(1:H).imJ)+1*(((1:H).re:ℂ)+Complex.I*(1:H).imK):=rfl
 unfold positiveVec seedOrbital mode
 rw [B]
 simp

theorem actual_positive_geometric(n:ℕ)(x y:ℂ){q:H}(hq:‖q‖=1):
 geoCurl (fromCart (positiveVec n x y)) q=fun i=>((n:ℂ)+2)*positiveVec n x y i q:=by
 rw [←actual_bodyCurl _ hq (fun i=>positive_vec_diff n x y i q),actual_positive_curl_eigen]
 rfl

theorem actual_positive_curl_square(n:ℕ)(x y:ℂ):
 bodyCurl (bodyCurl (positiveVec n x y))=scaleVec (((n:ℂ)+2)^2) (positiveVec n x y):=by
 rw [actual_positive_curl_eigen,actual_curl_scale _ _ (positive_vec_diff n x y),actual_positive_curl_eigen]
 funext i q;unfold scaleVec;ring

#print axioms actual_bodyCurl
#print axioms actual_positive_curl_eigen
#print axioms actual_positive_div_zero
#print axioms actual_seed_value
#print axioms actual_positive_geometric
end AdS5CFT4.Protected.GiantFluct
