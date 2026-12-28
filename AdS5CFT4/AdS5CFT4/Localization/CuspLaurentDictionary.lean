import AdS5CFT4.Localization.CuspLaurentPolynomial
import AdS5CFT4.Localization.CuspLaurentColumn
/-! Complete selected arbitrary finite charge localization/QSC
polynomial dictionary at all parameters where the given
bilinear Gram and QSC Toeplitz denominator are nondegenerate.
The physical generalized cusp and QSC identifications are
external inputs. The mathematical equality is proved from
actual moment integrals, all lower Laurent orthogonality,
and the literal finite determinant interpolation. -/
noncomputable section
open Complex MeasureTheory Polynomial Finset
namespace AdS5CFT4.Localization.CuspLaurent
open SchurGas

lemma localized_row{g:ℝ}(G:g≠0)(a:ℝ)(p:Polynomial ℂ)(L:ℕ)
    (D:p.natDegree≤L)(O:∀d<L,read g a 0 (p*X^d)=0)(i:Fin (2*L)):
    ∑j:Fin (2*L+1),localCoeff g L p j*bessel g a ((i.val:ℤ)+1-j.val)=0:=by
  let k:ℤ:=(L:ℤ)-i.val
  have kl:-(L:ℤ)<k:=by dsimp [k];have X:=i.isLt;omega
  have kh:k≤L:=by dsimp [k];omega
  have R:=actual_localization_window G a p L O kl kh
  have E (u:ℝ):char k u*density g a u*p.eval (variableX g u)=
    ∑j:Fin (2*L+1),localCoeff g L p j*(char (k+j.val-L) u*density g a u):=by
    rw [local_laurent g L p D,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show k+(j.val:ℤ)-L=k+((j.val:ℤ)-(L:ℤ)) by ring,char_add]
    ring
  unfold read at R
  simp_rw [E] at R
  rw [integral_finsetSum _ (fun j _↦by
    have H:=read_int g a (k+j.val-L) 1
    simp only [eval_one,mul_one] at H
    exact H.const_mul _)] at R
  simp_rw [integral_const_mul] at R
  change (∑j:Fin (2*L+1),localCoeff g L p j*moment g a (k+j.val-L))=0 at R
  calc
    _ = factor g*(∑j:Fin (2*L+1),localCoeff g L p j*moment g a (k+j.val-L)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [fourier_moment G a,show 1-((i.val:ℤ)+1-j.val)=k+j.val-L by unfold k;ring]
      ring
    _ = 0 := by rw [R,mul_zero]

theorem all_charge_dictionary{g:ℝ}(G:g≠0)(a:ℝ)(p:Polynomial ℂ)(L:ℕ)
    (D:p.natDegree≤L)(P0:p.coeff L=1)
    (O:∀d<L,read g a 0 (p*X^d)=0)(M0:M (2*L) g a≠0)(u:ℝ):
    (g:ℂ)^L*P L g a u=p.eval (variableX g u):=by
  let c:Fin (2*L+1)→ℂ:=fun j↦localCoeff g L p j/(g:ℂ)^L
  have G0:((g:ℂ)^L)≠0:=pow_ne_zero _ (Complex.ofReal_ne_zero.mpr G)
  have C:c (Fin.last (2*L))=1:=by
    unfold c localCoeff
    rw [Fin.val_last,lift_leading L p P0,div_self G0]
  have R : ∀ i : Fin (2*L),∑j:Fin (2*L+1),c j*bessel g a ((i.val:ℤ)+1-j.val)=0:=by
    intro i
    have E (j:Fin (2*L+1)):c j*bessel g a ((i.val:ℤ)+1-j.val)=
        ((g:ℂ)^L)⁻¹*(localCoeff g L p j*bessel g a ((i.val:ℤ)+1-j.val)):=by unfold c;ring
    simp_rw [E,←mul_sum]
    rw [localized_row G a p L D O i,mul_zero]
  have H:=determinant_interpolation (2*L) (bessel g a) c (fun j↦char ((j.val:ℤ)-L) u) C R
  have F:(∑j:Fin (2*L+1),c j*char ((j.val:ℤ)-L) u)=p.eval (variableX g u)/(g:ℂ)^L:=by
    have E (j:Fin (2*L+1)):c j*char ((j.val:ℤ)-L) u=
        ((g:ℂ)^L)⁻¹*(localCoeff g L p j*char ((j.val:ℤ)-L) u):=by unfold c;ring
    simp_rw [E,←mul_sum]
    rw [←local_laurent g L p D u]
    ring
  unfold P rawP
  rw [H,F,←M]
  field_simp [G0,M0]
#print axioms localized_row
#print axioms all_charge_dictionary
end AdS5CFT4.Localization.CuspLaurent
