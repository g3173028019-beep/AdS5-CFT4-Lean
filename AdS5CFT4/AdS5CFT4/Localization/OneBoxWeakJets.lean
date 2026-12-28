import AdS5CFT4.Localization.OneBoxMeasured
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! # Real scaling derivatives of the entire one-box integrand
The weak-coupling parameter acts by scaling every measured Cartan entry.
All first and second derivatives are taken before averaging. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.OneBox

def profile1(x:ℝ):ℝ:=2*x/(1+x^2)^2
def profile2(x:ℝ):ℝ:=2*(1-3*x^2)/(1+x^2)^3

theorem profile_d1(x:ℝ):HasDerivAt profile (profile1 x) x:=by
  unfold profile profile1
  have H:=((hasDerivAt_id' x).pow 2).div (((hasDerivAt_id' x).pow 2).const_add 1) (by
    change (1:ℝ)+x^2≠0;positivity)
  convert H using 1
  simp
  field_simp
  ring

theorem profile_d2(x:ℝ):HasDerivAt profile1 (profile2 x) x:=by
  unfold profile1 profile2
  have H:=((hasDerivAt_id' x).const_mul 2).div ((((hasDerivAt_id' x).pow 2).const_add 1).pow 2) (by
    change ((1:ℝ)+x^2)^2≠0;positivity)
  convert H using 1
  simp
  field_simp
  ring

def g(a u s:ℝ):ℝ:=profile (u-s*a)
def g1(a u s:ℝ):ℝ:= -a*profile1 (u-s*a)
def g2(a u s:ℝ):ℝ:= a^2*profile2 (u-s*a)

theorem g_d1(a u s:ℝ):HasDerivAt (g a u) (g1 a u s) s:=by
  have H:HasDerivAt (fun t:ℝ↦u-t*a) (-a) s:=by simpa using (((hasDerivAt_id' s).mul_const a).const_sub u)
  change HasDerivAt (profile ∘ fun t:ℝ↦u-t*a) (g1 a u s) s
  exact ((profile_d1 (u-s*a)).comp s H).congr_deriv (by unfold g1;ring)

theorem g_d2(a u s:ℝ):HasDerivAt (g1 a u) (g2 a u s) s:=by
  have H:HasDerivAt (fun t:ℝ↦u-t*a) (-a) s:=by simpa using (((hasDerivAt_id' s).mul_const a).const_sub u)
  change HasDerivAt (fun t:ℝ↦ -a*(profile1 ∘ fun z:ℝ↦u-z*a) t) (g2 a u s) s
  exact (((profile_d2 (u-s*a)).comp s H).const_mul (-a)).congr_deriv (by unfold g2;ring)

def product{N:ℕ}(a:cartan N)(u:ℝ)(S:Finset (Fin N))(s:ℝ):ℝ:=∏i∈S,g (a i) u s
def product1{N:ℕ}(a:cartan N)(u:ℝ)(S:Finset (Fin N))(s:ℝ):ℝ:=
  ∑i∈S,product a u (S.erase i) s*g1 (a i) u s
def product2{N:ℕ}(a:cartan N)(u:ℝ)(S:Finset (Fin N))(s:ℝ):ℝ:=
  ∑i∈S,(product1 a u (S.erase i) s*g1 (a i) u s+
    product a u (S.erase i) s*g2 (a i) u s)

theorem product_d1{N:ℕ}(a:cartan N)(u:ℝ)(S:Finset (Fin N))(s:ℝ):
    HasDerivAt (product a u S) (product1 a u S s) s:=by
  have H:=HasDerivAt.fun_finsetProd (u:=S) (fun i _↦g_d1 (a i) u s)
  change HasDerivAt (fun t:ℝ↦∏i∈S,g (a i) u t) (∑i∈S,(∏j∈S.erase i,g (a j) u s)*g1 (a i) u s) s
  simpa only [smul_eq_mul] using H

theorem product_d2{N:ℕ}(a:cartan N)(u:ℝ)(S:Finset (Fin N))(s:ℝ):
    HasDerivAt (product1 a u S) (product2 a u S s) s:=by
  have H:=HasDerivAt.fun_sum (u:=S)
    (fun i _↦(product_d1 a u (S.erase i) s).mul (g_d2 (a i) u s))
  change HasDerivAt (fun t:ℝ↦∑i∈S,product a u (S.erase i) t*g1 (a i) u t) (product2 a u S s) s
  exact H

def weak0{N:ℕ}(s:ℝ)(p:cartan N×ℝ):ℝ:=jointKernel N s p
def weak1{N:ℕ}(s:ℝ)(p:cartan N×ℝ):ℝ:= -(product1 p.1 p.2 univ s)
def weak2{N:ℕ}(s:ℝ)(p:cartan N×ℝ):ℝ:= -(product2 p.1 p.2 univ s)

theorem weak_d1{N:ℕ}(p:cartan N×ℝ)(s:ℝ):
    HasDerivAt (fun t:ℝ↦weak0 t p) (weak1 s p) s:=by
  simpa [weak0,weak1,jointKernel,positiveKernel,product,scaled,g] using
    (product_d1 p.1 p.2 univ s).const_sub 1

theorem weak_d2{N:ℕ}(p:cartan N×ℝ)(s:ℝ):
    HasDerivAt (fun t:ℝ↦weak1 t p) (weak2 s p) s:=by
  exact (product_d2 p.1 p.2 univ s).neg

#print axioms weak_d2
end AdS5CFT4.Localization.OneBox
