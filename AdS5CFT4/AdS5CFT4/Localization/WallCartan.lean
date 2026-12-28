import AdS5CFT4.Localization.WallHyper
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
/-! # Self-dual Lebesgue measure on the *traceless* Cartan
A Weyl denominator times a class-function packet is alternating. The
reduced wall kernel is the alternating Fourier sum; the Weyl average
and its transform act on the genuine (N−1)-dimensional Cartan, not a
formal delta at total trace zero. -/
open Real Matrix Finset MeasureTheory
open scoped FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
namespace AdS5CFT4.Localization.WallCartan
open WallHyper
abbrev V (n:ℕ):=EuclideanSpace ℝ (Fin n)
def tr (n:ℕ):V n→ₗ[ℝ]ℝ where
 toFun x:=∑ i,x i
 map_add' x y:=by simp [sum_add_distrib]
 map_smul' a x:=by simp [Finset.mul_sum]
abbrev C (n:ℕ):=LinearMap.ker (tr n)
def coord {n:ℕ}(x:C n):WallHyper.E n:=fun i ↦x.val i
theorem tracefree {n:ℕ}(x:C n):∑i,coord x i=0:=x.property
def relabel {n:ℕ}(p:Equiv.Perm (Fin n)):V n≃ₗᵢ[ℝ]V n:=LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p.symm
theorem relabel_at {n:ℕ}(p:Equiv.Perm (Fin n))(x:V n)(i:Fin n):relabel p x i=x (p i):=rfl
def move {n:ℕ}(p:Equiv.Perm (Fin n))(x:C n):C n:=⟨relabel p x.val,by
  change (∑i, x.val (p i))=0;rw [Equiv.sum_comp p];exact x.property⟩
def weyl {n:ℕ}(p:Equiv.Perm (Fin n)):C n≃ₗᵢ[ℝ]C n where
 toFun:=move p
 invFun:=move p.symm
 left_inv x:=by apply Subtype.ext;ext i;change x.val (p (p.symm i))=x.val i;rw [p.apply_symm_apply]
 right_inv x:=by apply Subtype.ext;ext i;change x.val (p.symm (p i))=x.val i;rw [p.symm_apply_apply]
 map_add' x y:=by apply Subtype.ext;exact (relabel p).map_add _ _
 map_smul' a x:=by apply Subtype.ext;exact (relabel p).map_smul _ _
 norm_map' x:=(relabel p).norm_map x.val
theorem at_weyl {n:ℕ}(p:Equiv.Perm (Fin n))(x:C n)(i:Fin n):
    coord (weyl p x) i=coord x (p i):=rfl
abbrev eps {n:ℕ}(p:Equiv.Perm (Fin n)):ℂ:=((p.sign:ℤ):ℂ)
def Alt {n:ℕ}(f:C n→ℂ):=∀p:Equiv.Perm (Fin n),∀x,f (weyl p x)=eps p*f x
def chi {n:ℕ}(x y:C n):ℂ:=Complex.exp (((2*π*(inner ℝ x y):ℝ):ℂ)*Complex.I)
theorem chi_norm {n:ℕ}(x y:C n):‖chi x y‖=1:=Complex.norm_exp_ofReal_mul_I _
theorem chi_cont {n:ℕ}(m:C n):Continuous (fun x:C n ↦chi x m):=by unfold chi;fun_prop
theorem fourier {n:ℕ}(f:C n→ℂ)(m:C n):
    (∫x:C n,chi x m*f x)=𝓕⁻ f m:=by rw [Real.fourierInv_eq'];rfl
theorem material {n:ℕ}(x m:C n)(p:Equiv.Perm (Fin n)):
    (∏i,phase (coord x (p i)) (coord m i))=chi (weyl p x) m:=by
  unfold phase chi AdS4CFT3.Oscillatory.char;rw [←Complex.exp_sum];congr 1
  have I:inner ℝ (weyl p x) m =∑i,coord x (p i)*coord m i:=by
    change inner ℝ (weyl p x).val m.val= _;rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl;intro i _
    change coord m i*coord x (p i)=_;ring
  rw [I];push_cast;unfold q;push_cast;rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _;ring
def kernel {n:ℕ}(m x:C n):=(Matrix.of (fun i j:Fin n ↦phase (coord x j) (coord m i))).det
theorem expansion {n:ℕ}(m x:C n):
    kernel m x=∑p:Equiv.Perm (Fin n),eps p*chi (weyl p x) m:=by
  rw [kernel,←Matrix.det_transpose,Matrix.det_apply'];apply Finset.sum_congr rfl
  intro p _;exact congrArg (fun z:ℂ ↦eps p*z) (material x m p)
#print axioms expansion
end AdS5CFT4.Localization.WallCartan
