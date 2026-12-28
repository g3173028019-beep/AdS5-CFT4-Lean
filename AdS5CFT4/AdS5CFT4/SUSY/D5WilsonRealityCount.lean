import AdS5CFT4.SUSY.D5WilsonSeedCount
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
/-! Source harmonic degeneracy I=2, J=2, K=4, with the
physical Majorana condition pairing the J=1 and J=2 sectors
(Yamaguchi hep-th/0603208 §2.1 and A.3–5). Its detailed
phase conventions are not reconstructed here. For any real
linear reality prescription expressing the second J half in
terms of the first (in particular the actual antilinear
Majorana exchange), the paired graph has exactly the real
dimension of the first half. Together with the independent
coefficient-space solution this gives 32 before κ and 16
after κ, conditional only on this explicit source harmonic
and conjugacy input.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.D5Wilson

abbrev HalfModes:=Fin 2×Fin 4→ℂ
abbrev UnprojHalfModes:=HalfModes×HalfModes
section Pair
variable {X:Type*}[AddCommGroup X][Module ℝ X]
def paired(C:X→ₗ[ℝ]X):Submodule ℝ (X×X) where
 carrier:={p|p.2=C p.1}
 zero_mem':=by change 0=C 0;rw [map_zero]
 add_mem':=by
  intro a b ha hb
  change a.2+b.2=C (a.1+b.1)
  rw [map_add,←show a.2=C a.1 from ha,←show b.2=C b.1 from hb]
 smul_mem':=by
  intro r a ha
  change r • a.2=C (r • a.1)
  rw [map_smul,←show a.2=C a.1 from ha]
def pairedEquiv(C:X→ₗ[ℝ]X):X≃ₗ[ℝ]paired C where
 toFun x:=⟨(x,C x),rfl⟩
 invFun p:=p.val.1
 left_inv:=fun _=>rfl
 right_inv:=by
  intro p;apply Subtype.ext;apply Prod.ext
  · rfl
  · change C p.val.1=p.val.2
    exact p.property.symm
 map_add':=by
  intro a b;apply Subtype.ext;apply Prod.ext
  · rfl
  · change C (a+b)=C a+C b
    exact C.map_add a b
 map_smul':=by
  intro r a;apply Subtype.ext;apply Prod.ext
  · rfl
  · change C (r • a)=r • C a
    exact C.map_smul r a
end Pair
theorem halfModes_real_dim:Module.finrank ℝ HalfModes=16:=by
 rw [Module.finrank_pi_fintype]
 norm_num [Complex.finrank_real_complex,Fintype.card_prod]
theorem physical_after_kappa(C:HalfModes→ₗ[ℝ]HalfModes):
 Module.finrank ℝ (paired C)=16:=by
 rw [←LinearEquiv.finrank_eq (pairedEquiv C),halfModes_real_dim]
theorem physical_before_kappa(C:UnprojHalfModes→ₗ[ℝ]UnprojHalfModes):
 Module.finrank ℝ (paired C)=32:=by
 rw [←LinearEquiv.finrank_eq (pairedEquiv C),Module.finrank_prod,halfModes_real_dim]
#print axioms physical_after_kappa
#print axioms physical_before_kappa
end AdS5CFT4.SUSY.D5Wilson
