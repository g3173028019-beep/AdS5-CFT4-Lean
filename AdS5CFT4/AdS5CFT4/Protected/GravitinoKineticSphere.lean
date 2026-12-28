import AdS5CFT4.Protected.GravitinoTenProduct
import AdS5CFT4.SUSY.SchurKillingTenBilinear
import AdS5CFT4.Moduli.D3Newton

/-! Genuine zero-mode kinetic normalization of the external gravitino.
The original physical ten-dimensional Clifford bilinear on the chiral
product ψ_A=left(η_S⊗ψ_A) is used, with the original Dirac adjoint
and external antisymmetric triple Γ. The selected spherical Killing
spinor has constant physical norm in its positive-half extrinsic frame
and is measured with the true geometric S5 measure π³, not a probability
measure. Independent original action input is the unsymmetrized IIB
first-order kinetic convention with common 1/(16πG10) coefficient
(Arutyunov–Frolov hep-th/9811106v3, eqs. 2.3, 5.6; their common factor is
suppressed in the displayed quadratic sector after 2.3). -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin AdS5CFT4.SUSY.SpinBilinear AdS5CFT4.Moduli Matrix MeasureTheory Set
open scoped BigOperators Kronecker
lemma original_triple_pair(u v α β:V4)(a b c:I):
    pair (left (tens u α)) (left (tens v β))
      (diracH10*tenThree (Sum.inl a) (Sum.inl b) (Sum.inl c))=
      pair u v (1:M)*pair α β (diracH*gamma3 a b c):=by
  rw [←right_mul,triple_AAA]
  have H:pair (left (tens u α)) (right (tens v (gamma3 a b c *ᵥβ))) diracH10=
      pair (left (tens u α)) (diracH10 *ᵥright (tens v (gamma3 a b c *ᵥβ))) 1:=by
    rw [right_mul,one_mul]
  rw [H,diracH10,oddA_right,pair_left_block]
  have E:((1:M32).submatrix Sum.inl Sum.inl)=(1:M16):=by ext i j;simp [Matrix.one_apply]
  rw [E]
  have F:(1:M16)=(1:M) ⊗ₖ (1:M):=by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases A:i=k <;>by_cases B:j=l <;>simp [Matrix.one_apply,Prod.ext_iff,A,B]
  rw [F,pair_kron,right_mul,right_mul,one_mul]
/-- Original ten-dimensional external kinetic slot in the positive-half
sphere spinor frame. The true sphere overlap theorem identifies the
actual internal spinor inner product, including at every patch seam
where that extrinsic trivialization applies. -/
def pointKineticDensity(L G10:ℝ)(u v α β:V4)(a b c:I)(s:FiveSphere):ℂ:=
    ((L^5/(16*Real.pi*G10):ℝ):ℂ)*
    pair (sphereSeed u (fun i=>s.val i)) (sphereSeed v (fun i=>s.val i)) 1*
    pair α β (diracH*gamma3 a b c)
theorem kinetic_density_is_original(L G10:ℝ)(u v α β:V4)(a b c:I)(s:FiveSphere):
    pointKineticDensity L G10 u v α β a b c s=
    ((L^5/(16*Real.pi*G10):ℝ):ℂ)*pair (left (tens u α)) (left (tens v β))
      (diracH10*tenThree (Sum.inl a) (Sum.inl b) (Sum.inl c)):=by
  unfold pointKineticDensity
  rw [sphere_overlap,original_triple_pair];ring
theorem measured_kinetic(L G10:ℝ)(u v α β:V4)(a b c:I):
    (∫s:FiveSphere,pointKineticDensity L G10 u v α β a b c s ∂sphereMeasure)=
    ((Real.pi^3*L^5/(16*Real.pi*G10):ℝ):ℂ)*pair u v (1:M)*pair α β (diracH*gamma3 a b c):=by
  unfold pointKineticDensity
  simp_rw [sphere_overlap]
  rw [integral_const,fiveSphere_area,Complex.real_smul]
  push_cast;ring
lemma actual_unit_seed_exists:∃u:V4,pair u u (1:M)=1:=by
  let u:V4:=Pi.single (Sum.inl (0:AdS5CFT4.SUSY.SchurKK.Two)) 1
  refine ⟨u,?_⟩
  simp [u,pair,Matrix.one_apply,Pi.single_apply,ite_mul,mul_ite]
/-- For the unit physical S5 seed and original first-order normalization,
angular integration gives the same 5d Newton coefficient as the
independently measured Einstein–Hilbert zero mode. -/
theorem unit_kinetic_EH{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)(eh:EHZeroModeMatches L G10 G5)
    (u α β:V4)(hu:pair u u (1:M)=1)(a b c:I):
    (∫s:FiveSphere,pointKineticDensity L G10 u u α β a b c s ∂sphereMeasure)=
    ((1/(16*Real.pi*G5):ℝ):ℂ)*pair α β (diracH*gamma3 a b c):=by
  rw [measured_kinetic,hu,mul_one]
  have E:Real.pi^3*L^5/(16*Real.pi*G10)=1/(16*Real.pi*G5):=by
    have H:=eh 1
    rw [reducedEH_density,mul_one] at H
    exact H
  rw [E]
#print axioms original_triple_pair
#print axioms measured_kinetic
#print axioms actual_unit_seed_exists
#print axioms unit_kinetic_EH
end AdS5CFT4.Protected.Gravitino
