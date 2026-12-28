import AdS5CFT4.Localization.CuspLaurentContour
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! Actual deformed-Bessel Fourier moment and the original
near-BPS QSC Laurent determinant in Giombi--Komatsu §5.3.
Integrating its last row is legitimate: that row is a linear
map on a finite-dimensional space and its actual compact
circle integrand is L1. No fitted Laurent coefficients. -/
noncomputable section
open Complex MeasureTheory Finset Matrix Set
namespace AdS5CFT4.Localization.CuspLaurent
open SchurGas

def factor(g:ℝ):ℂ:=2*Real.pi*(g:ℂ)
def bessel(g a:ℝ)(n:ℤ):ℂ:=∫u,char (-n) u*Complex.sinh (2*Real.pi*(g:ℂ)*wave u)*
    Complex.exp ((a:ℂ)*variableX g u) ∂circle
lemma factor_ne_zero{g:ℝ}(G:g≠0):factor g≠0:=mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr G)
theorem fourier_moment{g:ℝ}(G:g≠0)(a:ℝ)(n:ℤ):
    bessel g a n=factor g*moment g a (1-n):=by
  unfold bessel moment
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold density
  rw [show char (-n) u=char (1-n) u*char (-1) u by rw [←char_add];congr 1;ring]
  change _=factor g*(char (1-n) u*(char (-1) u*Complex.sinh (2*Real.pi*(g:ℂ)*wave u)*
    Complex.exp ((a:ℂ)*variableX g u)/factor g))
  field_simp [factor_ne_zero G]

def toeplitz(n:ℕ)(I:ℤ→ℂ):Matrix (Fin n) (Fin n) ℂ:=fun i j↦I ((i.val:ℤ)+1-j.val)
def M(n:ℕ)(g a:ℝ):ℂ:=(toeplitz n (bessel g a)).det
def rowDet(n:ℕ)(I:ℤ→ℂ):(Fin (n+1)→ℂ)→ₗ[ℂ]ℂ where
  toFun v:=((toeplitz (n+1) I).updateRow (Fin.last n) v).det
  map_add' v w:=det_updateRow_add _ _ v w
  map_smul' c v:=by rw [det_updateRow_smul];rfl
def rawP(L:ℕ)(g a:ℝ)(u:ℝ):ℂ:=
    rowDet (2*L) (bessel g a) (fun j↦char ((j.val:ℤ)-L) u)
def P(L:ℕ)(g a:ℝ)(u:ℝ):ℂ:=rawP L g a u/M (2*L) g a
def movingRow(L:ℕ)(g a:ℝ)(k:ℤ)(u:ℝ):Fin (2*L+1)→ℂ:=
    fun j↦char k u*density g a u*char ((j.val:ℤ)-L) u

lemma movingRow_i(L:ℕ)(g a:ℝ)(k:ℤ):Integrable (movingRow L g a k) circle:=by
  have C:Continuous (movingRow L g a k):=by
    unfold movingRow density variableX minusWave wave
    fun_prop
  unfold circle
  apply IntegrableOn.mono_set (C.continuousOn.integrableOn_compact isCompact_Icc) Ioc_subset_Icc_self
lemma row_integral(L:ℕ)(g a:ℝ)(k:ℤ):
    (∫u,movingRow L g a k u ∂circle)=fun j↦moment g a (k+j.val-L):=by
  ext j
  let f: (Fin (2*L+1)→ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have H:=f.integral_comp_comm (movingRow_i L g a k)
  change (∫u,movingRow L g a k u j ∂circle)=(∫u,movingRow L g a k u ∂circle) j at H
  rw [←H]
  unfold movingRow moment
  apply integral_congr_ae
  filter_upwards with u
  rw [show (k+(j.val:ℤ)-L)=k+((j.val:ℤ)-L) by ring,char_add]
  ring
theorem physical_row_integral(L:ℕ)(g a:ℝ)(k:ℤ):
    (∫u,char k u*density g a u*rawP L g a u ∂circle)=
      rowDet (2*L) (bessel g a) (fun j↦moment g a (k+j.val-L)):=by
  let F: (Fin (2*L+1)→ℂ)→L[ℂ]ℂ:=(rowDet (2*L) (bessel g a)).toContinuousLinearMap
  have E(u:ℝ):char k u*density g a u*rawP L g a u=F (movingRow L g a k u):=by
    unfold rawP movingRow F
    change _=rowDet (2*L) (bessel g a) ((char k u*density g a u)•(fun j↦char ((j.val:ℤ)-L) u))
    rw [map_smul,smul_eq_mul]
  simp_rw [E]
  rw [F.integral_comp_comm (movingRow_i L g a k),row_integral]
  rfl
lemma moment_row{g:ℝ}(G:g≠0)(a:ℝ)(L:ℕ)(k:ℤ):
    (fun j:Fin (2*L+1)↦moment g a (k+j.val-L))=
      (factor g)⁻¹•(fun j↦bessel g a ((L:ℤ)-k+1-j.val)):=by
  ext j
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [fourier_moment G a,show 1-((L:ℤ)-k+1-j.val)=k+(j.val:ℤ)-L by ring,
    ←mul_assoc,inv_mul_cancel₀ (factor_ne_zero G),one_mul]
theorem physical_det_integral{g:ℝ}(G:g≠0)(a:ℝ)(L:ℕ)(k:ℤ):
    (∫u,char k u*density g a u*rawP L g a u ∂circle)=
      (factor g)⁻¹*rowDet (2*L) (bessel g a) (fun j↦bessel g a ((L:ℤ)-k+1-j.val)):=by
  rw [physical_row_integral,moment_row G,map_smul,smul_eq_mul]
#print axioms fourier_moment
#print axioms physical_det_integral
end AdS5CFT4.Localization.CuspLaurent
