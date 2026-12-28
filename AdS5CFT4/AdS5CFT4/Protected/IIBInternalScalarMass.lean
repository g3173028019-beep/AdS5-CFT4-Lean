import AdS5CFT4.Protected.IIBInternalProduct
import AdS5CFT4.Protected.IIBThreeFormMass
/-! Genuine reduction of the internal complex two-form into an AdS5
scalar. A signed internal curl eigenvalue *dω=iµ ω produces
m²=µ²+4µ/L via the actual electric self-dual RR five-form.
This is different from the external 2-form signed mass equation.
The selected angular curl mode is supplied separately. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
def scalarMass(mu L:ℝ):ℝ:=mu^2+4*mu/L
lemma d5_degree_congr(p:ℕ)(A B:Field)(x:Chart)(I:Slot)(hi:I.card=p+1)
 (H:∀y J,J.card=p→A y J=B y J):
 d5 A x I=d5 B x I:=by
 unfold d5;apply sum_congr rfl;intro i h
 have E:(fun y=>A y (I.erase i))=(fun y=>B y (I.erase i)):=by
   funext y;apply H;rw [card_erase_of_mem h,hi];omega
 rw [E]
/-- The signed internal first-order curl equation gives the
second angular derivative exactly, using Euclidean star square
and actual differentiability (not a separately assumed eigenvalue). -/
theorem internal_curl_squared{L:ℝ}(hL:0<L)(mu:ℝ)(W:Field)(y:Chart)(J:Slot)(hj:J.card=3)
 (hW:smoothAt W y)
 (mode:∀x K,K.card=2→starFieldS L 3 (d5 W) x K=Complex.I*(mu:ℂ)*W x K):
 d5 W y J=Complex.I*(mu:ℂ)*starFieldS L 2 W y J ∧
 d5 (starFieldS L 3 (d5 W)) y J= -(mu:ℂ)^2*starFieldS L 2 W y J:=by
 have A:=mode y Jᶜ (by simp [card_compl,hj])
 have B:=sphere_star_square (positive_s hL y).ne' (d5 W y) J hj
 change (hScale (sScale L y) 2:ℂ)*(signS Jᶜ:ℂ)*starFieldS L 3 (d5 W) y Jᶜ=d5 W y J at B
 rw [A] at B
 have E:d5 W y J=Complex.I*(mu:ℂ)*starFieldS L 2 W y J:=by
   unfold starFieldS starS
   linear_combination -B
 refine ⟨E,?_⟩
 have F:d5 (starFieldS L 3 (d5 W)) y J=d5 (cscale (Complex.I*(mu:ℂ)) W) y J:=
   d5_degree_congr 2 _ _ _ _ hj (fun x K h=>mode x K h)
 rw [F,d5_scale _ _ _ _ hW,E]
 linear_combination ((mu:ℂ)^2*starFieldS L 2 W y J)*Complex.I_mul_I
lemma scalar_top(L:ℝ)(phi:Chart→ℂ)(x:Chart):
 starFieldA L 0 (scalarForm phi) x univ=(((aScale L x)^5:ℝ):ℂ)*phi x:=by
 unfold starFieldA starA hScale scalarForm yField
 rw [compl_univ]
 norm_num [signA,sort5]
theorem scalar_reduced{L:ℝ}(hL:0<L)(mu:ℝ)(phi:Chart→ℂ)(W:Field)(x:ProductChart)
 (hAD:smoothAt (starFieldA L 1 (d5 (scalarForm phi))) x.1)
 (hAS:smoothAt (starFieldA L 0 (scalarForm phi)) x.1)
 (hSW:smoothAt (starFieldS L 2 W) x.2)
 (hSD:smoothAt (starFieldS L 3 (d5 W)) x.2)
 (hW:smoothAt W x.2)(J:Slot)(hj:J.card=3)
 (mode:∀y K,K.card=2→starFieldS L 3 (d5 W) y K=Complex.I*(mu:ℂ)*W y K)
 (hn:starFieldS L 2 W x.2 J≠0)
 (eom:d10 (internalStar L phi W) x univ J=Complex.I*rrElectricWedge L phi W x J):
 d5 (starFieldA L 1 (d5 (scalarForm phi))) x.1 univ=
 (scalarMass mu L:ℂ)*starFieldA L 0 (scalarForm phi) x.1 univ:=by
 obtain ⟨H,D⟩:=internal_curl_squared hL mu W x.2 J hj hW mode
 rw [(differentiated_internal_star L phi W x hAD hAS hSW hSD univ J).1 (by simp) hj,
   electric_read L phi W x J hj,H,D,scalar_top] at eom
 apply mul_right_cancel₀ hn
 rw [scalar_top];unfold scalarMass
 push_cast at eom ⊢
 linear_combination eom-(4/(L:ℂ))*(mu:ℂ)*(aScale L x.1:ℂ)^5*phi x.1*starFieldS L 2 W x.2 J*Complex.I_mul_I
theorem internal_tower{L:ℝ}(hL:0<L)(k:ℕ)(mu:ℝ)(h:mu*L=(k:ℝ)+2∨mu*L= -((k:ℝ)+2)):
 L^2*scalarMass mu L=((k:ℝ)+2)*((k:ℝ)+6)∨L^2*scalarMass mu L=((k:ℝ)+2)*((k:ℝ)-2):=by
 have E:L^2*scalarMass mu L=(mu*L)^2+4*(mu*L):=by unfold scalarMass;field_simp [hL.ne'] <;>ring
 rw [E]
 rcases h with h|h
 · left;rw [h];ring
 · right;rw [h];ring
/-- Standard scalar AdS5 branch, after the genuine mass readout. -/
theorem internal_dimension{k:ℕ}(hk:0<k)(L mu d:ℝ)(hd:2≤d)
 (mass:L^2*scalarMass mu L=((k:ℝ)+2)*((k:ℝ)+6)∨L^2*scalarMass mu L=((k:ℝ)+2)*((k:ℝ)-2))
 (indicial:d*(d-4)=L^2*scalarMass mu L):
 d=(k:ℝ)+6∨d=(k:ℝ)+2:=by
 rcases mass with mass|mass
 · have E:(d-((k:ℝ)+6))*(d+((k:ℝ)+2))=0:=by linear_combination indicial+mass
   rcases mul_eq_zero.mp E with H|H
   · left;linarith
   · have K:0<(k:ℝ):=by exact_mod_cast hk
     exfalso;linarith
 · have E:(d-((k:ℝ)+2))*(d+((k:ℝ)-2))=0:=by linear_combination indicial+mass
   rcases mul_eq_zero.mp E with H|H
   · right;linarith
   · have K:0<(k:ℝ):=by exact_mod_cast hk
     exfalso;linarith
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.internal_curl_squared
#print axioms AdS5CFT4.Protected.KK.ThreeForm.scalar_reduced
#print axioms AdS5CFT4.Protected.KK.ThreeForm.internal_tower
