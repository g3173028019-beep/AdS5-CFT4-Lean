import AdS5CFT4.Protected.SPOChargeBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff

/-! Exact finite-N Hilbert coefficient of the actual traceless
half-BPS polynomial space. At a fixed charge J, all occupation
variables can be truncated at J; the finite generating polynomial
has the same J coefficient as the formal product
∏_{p=2}^N (1−q^p)^{-1}. The relation to the dimension is now through
the literal measured multiparticle SPO basis, not assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open Finset
open scoped Classical

abbrev BoundedChargeLabel(r J:ℕ):=
 {m:Fin r→Fin (J+1)//(∑i:Fin r,(i.val+2)*(m i).val)=J}

def chargeLabelBounded(r J:ℕ):ChargeLabel r J≃BoundedChargeLabel r J where
 toFun m:=⟨chargeLabelEmbedding r J m,m.property⟩
 invFun m:=⟨Finsupp.equivFunOnFinite.symm (fun i=>(m.val i).val),by
  change (∑i:Fin r,(i.val+2)*(m.val i).val)=J
  exact m.property⟩
 left_inv m:=by
  apply Subtype.ext;ext i
  rfl
 right_inv m:=by
  apply Subtype.ext;funext i;apply Fin.ext
  rfl

def finiteHilbert(r J:ℕ):Polynomial ℕ:=
 ∏i:Fin r,∑m:Fin (J+1),Polynomial.X^((i.val+2)*m.val)

theorem exact_hilbert_coefficient(r J:ℕ):
 Module.finrank ℂ (actualChargeSpace r J)=(finiteHilbert r J).coeff J:=by
 rw [actual_charge_dimension,Nat.card_congr (chargeLabelBounded r J)]
 unfold finiteHilbert
 rw [Fintype.prod_sum,Polynomial.finsetSum_coeff]
 simp_rw [Finset.prod_pow_eq_pow_sum,Polynomial.coeff_X_pow]
 rw [Finset.sum_boole]
 rw [Nat.card_eq_fintype_card]
 rw [Fintype.card_subtype]
 congr 1
 ext m
 simp [eq_comm]

#print axioms chargeLabelBounded
#print axioms exact_hilbert_coefficient
end AdS5CFT4.Protected.SingleParticle
