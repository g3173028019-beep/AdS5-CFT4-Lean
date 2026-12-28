import AdS5CFT4.Localization.CuspLaurentDeterminant
/-! Actual Eq.(5.27-29) determinant orthogonality.
For the original compact contour and finite Laurent determinant
P_L, multiplication by z^k replaces the last row by the
deformed-Bessel row L-k+1. Every row lies among the original
rows when -L<k≤L, forcing the determinant to vanish. Only
k=−L contributes to the same-charge norm. The denominator
nonvanishing is stated; no universal claim for complex angle. -/
noncomputable section
open MeasureTheory Complex Matrix Finset Set
namespace AdS5CFT4.Localization.CuspLaurent
open SchurGas
lemma repeated_row(L:ℕ)(I:ℤ→ℂ)(k:ℤ)(lo:-(L:ℤ)<k)(hi:k≤L):
    rowDet (2*L) I (fun j↦I ((L:ℤ)-k+1-j.val))=0:=by
  let r:Fin (2*L+1):=⟨((L:ℤ)-k).toNat,by omega⟩
  have R:(r.val:ℤ)=(L:ℤ)-k:=Int.toNat_of_nonneg (by omega)
  have N:r≠Fin.last (2*L):=by
    intro H
    have E:=congrArg Fin.val H
    simp only [Fin.val_last] at E
    omega
  unfold rowDet
  apply det_zero_of_row_eq N
  funext j
  rw [updateRow_ne N,updateRow_self]
  unfold toeplitz
  rw [R]
lemma final_row(L:ℕ)(I:ℤ→ℂ):
    rowDet (2*L) I (fun j↦I ((L:ℤ)-(-(L:ℤ))+1-j.val))=(toeplitz (2*L+1) I).det:=by
  have E:(fun j:Fin (2*L+1)↦I ((L:ℤ)-(-(L:ℤ))+1-j.val))=
      toeplitz (2*L+1) I (Fin.last (2*L)):=by
    funext j
    simp [toeplitz,Fin.val_last]
    congr 1
    omega
  rw [E]
  exact congrArg Matrix.det (updateRow_eq_self _ _)
theorem actual_orthog{g:ℝ}(G:g≠0)(a:ℝ)(L:ℕ)(k:ℤ)(lo:-(L:ℤ)<k)(hi:k≤L):
    (∫u,char k u*density g a u*rawP L g a u ∂circle)=0:=by
  rw [physical_det_integral G,repeated_row L _ k lo hi,mul_zero]
theorem actual_last_moment{g:ℝ}(G:g≠0)(a:ℝ)(L:ℕ):
    (∫u,char (-(L:ℤ)) u*density g a u*rawP L g a u ∂circle)=
      (factor g)⁻¹*M (2*L+1) g a:=by
  rw [physical_det_integral G,final_row]
  rfl
def unitRow(n:ℕ)(j:Fin (n+1)):Fin (n+1)→ℂ:=fun i↦if i=j then 1 else 0
def coefficient(L:ℕ)(g a:ℝ)(j:Fin (2*L+1)):ℂ:=rowDet (2*L) (bessel g a) (unitRow (2*L) j)
theorem actual_laurent(L:ℕ)(g a:ℝ)(u:ℝ):
    rawP L g a u=∑j:Fin (2*L+1),coefficient L g a j*char ((j.val:ℤ)-L) u:=by
  unfold rawP coefficient
  have E:(fun j:Fin (2*L+1)↦char ((j.val:ℤ)-L) u)=
      ∑j:Fin (2*L+1),char ((j.val:ℤ)-L) u•unitRow (2*L) j:=by
    ext i
    simp [unitRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [E,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm]
lemma char_raw_i(L:ℕ)(g a:ℝ)(k:ℤ):Integrable (fun u↦char k u*density g a u*rawP L g a u) circle:=by
  have C:Continuous (fun u↦char k u*density g a u*rawP L g a u):=by
    have H:Continuous (rawP L g a):=by
      unfold rawP
      exact (rowDet (2*L) (bessel g a)).toContinuousLinearMap.continuous.comp (continuous_pi (fun j↦char_cont _))
    unfold density variableX minusWave wave
    fun_prop
  unfold circle
  exact IntegrableOn.mono_set (C.continuousOn.integrableOn_compact isCompact_Icc) Ioc_subset_Icc_self
theorem raw_inner{g:ℝ}(G:g≠0)(a:ℝ)(L M:ℕ)(B:M<L):
    (∫u,density g a u*rawP L g a u*rawP M g a u ∂circle)=0:=by
  have E(u:ℝ):density g a u*rawP L g a u*rawP M g a u=
      ∑j:Fin (2*M+1),coefficient M g a j*(char ((j.val:ℤ)-M) u*density g a u*rawP L g a u):=by
    rw [actual_laurent M,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [E]
  rw [integral_finsetSum _ (fun j _↦(char_raw_i L g a ((j.val:ℤ)-M)).const_mul _)]
  apply sum_eq_zero
  intro j _
  rw [integral_const_mul,actual_orthog G a L _ (by omega) (by omega),mul_zero]
theorem raw_norm{g:ℝ}(G:g≠0)(a:ℝ)(L:ℕ):
    (∫u,density g a u*rawP L g a u*rawP L g a u ∂circle)=
      coefficient L g a 0*(factor g)⁻¹*M (2*L+1) g a:=by
  have E(u:ℝ):density g a u*rawP L g a u*rawP L g a u=
      ∑j:Fin (2*L+1),coefficient L g a j*(char ((j.val:ℤ)-L) u*density g a u*rawP L g a u):=by
    calc _=density g a u*rawP L g a u*(∑j:Fin (2*L+1),coefficient L g a j*char ((j.val:ℤ)-L) u):=congrArg (fun v↦density g a u*rawP L g a u*v) (actual_laurent L g a u)
         _=_:=by rw [mul_sum];apply sum_congr rfl;intro j _;ring
  simp_rw [E]
  rw [integral_finsetSum _ (fun j _↦(char_raw_i L g a ((j.val:ℤ)-L)).const_mul _)]
  rw [sum_eq_single 0]
  · rw [integral_const_mul]
    simpa only [Fin.val_zero,Nat.cast_zero,zero_sub,mul_assoc] using congrArg (fun v↦coefficient L g a 0*v) (actual_last_moment G a L)
  · intro j _ J
    have H:0<j.val:=Nat.pos_of_ne_zero (fun z↦J (Fin.ext z))
    rw [integral_const_mul,actual_orthog G a L _ (by omega) (by omega),mul_zero]
  · simp
#print axioms actual_orthog
#print axioms raw_inner
#print axioms raw_norm
end AdS5CFT4.Localization.CuspLaurent
