import AdS5CFT4.SUSY.SchurD3KappaParallel
import AdS5CFT4.SUSY.TwistSpatialQuotient
/-! Full half-BPS branch of the genuine parallel D3 κ-projection
on the earlier packed 32-real-supercharge IIB Killing solution.
No symmetry counting by projectors without a proven solution family:
every preserved seed parameter is realized, and the necessary test
at any positive radius excludes the entire conformal half. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
open SpatialTwist

lemma pPlus_idem(a:V4):pPlus (pPlus a)=pPlus a:=by
 unfold pPlus at ⊢
 -- use the actual radial projector eigen equation instead of expanding Γ entries
 change (1/2:ℝ) • (pPlus a+rGamma *ᵥ pPlus a)=pPlus a
 rw [pPlus_eig];module
lemma pPlus_seedWave(a:V4)(x:Boundary)(z:ℝ):
 pPlus (seedWave a x z)=(z^(1/2:ℝ):ℝ) • pPlus a:=by
 unfold seedWave wave
 rw [plus_add,plus_rsmul,plus_rsmul,pPlus_idem,plus_add,
     plus_minus _ (pMinus_eig a),plus_minus _ (bx_flip x (pPlus a) (pPlus_eig a)),
     add_zero,smul_zero,add_zero]
theorem seed_radial_minus_iff(a:V4)(x:Boundary){z:ℝ}(hz:0<z):
 rGamma *ᵥ seedWave a x z= -seedWave a x z ↔ pPlus a=0:=by
 rw [←plus_zero_iff,pPlus_seedWave]
 have H:0<z^(1/2:ℝ):=Real.rpow_pos_of_pos hz _
 exact ⟨fun E=>(smul_eq_zero.mp E).resolve_left H.ne',fun E=>by rw [E,smul_zero]⟩
lemma packed_entry(f:V16)(x:Boundary)(z:ℝ)(i j:SchurKK.Spin):
 packed f x z (Sum.inl (i,j))=seedWave (seedRow f i) x z j:=by
 unfold packed
 simp [left,tens,sphereBasis,Finset.sum_apply,ite_mul]
lemma packed_right_zero(f:V16)(x:Boundary)(z:ℝ)(p:S16):packed f x z (Sum.inr p)=0:=by
 simp [packed,left,Finset.sum_apply]
lemma kappa_packed_entry{L z:ℝ}(hL:0<L)(hz:0<z)(f:V16)(x:Boundary)(i j:SchurKK.Spin):
 (d3kappa L z *ᵥ packed f x z) (Sum.inl (i,j))=
  -(rGamma *ᵥ seedWave (seedRow f i) x z) j:=by
 unfold packed
 rw [Matrix.mulVec_sum]
 simp_rw [d3_actual_action hL hz]
 rcases i with i|i<;>fin_cases i<;>simp [left,tens,sphereBasis,Finset.sum_apply,Pi.neg_apply,ite_mul]
lemma kappa_packed_right_zero{L z:ℝ}(hL:0<L)(hz:0<z)(f:V16)(x:Boundary)(p:S16):
 (d3kappa L z *ᵥ packed f x z) (Sum.inr p)=0:=by
 unfold packed
 rw [Matrix.mulVec_sum]
 simp_rw [d3_actual_action hL hz]
 simp [left,Finset.sum_apply,Pi.neg_apply]
theorem packed_kappa_iff{L z:ℝ}(hL:0<L)(hz:0<z)(f:V16)(x:Boundary):
 d3kappa L z *ᵥ packed f x z=packed f x z ↔ ∀i,pPlus (seedRow f i)=0:=by
 constructor
 · intro E i
   apply (seed_radial_minus_iff (seedRow f i) x hz).mp
   ext j
   have H:=congrFun E (Sum.inl (i,j))
   rw [kappa_packed_entry hL hz,packed_entry] at H
   simpa using congrArg Neg.neg H
 · intro E
   ext p;rcases p with p|p
   · rcases p with ⟨i,j⟩
     rw [kappa_packed_entry hL hz,packed_entry,
         (seed_radial_minus_iff (seedRow f i) x hz).mpr (E i)]
     simp
   · rw [kappa_packed_right_zero hL hz,packed_right_zero]
abbrev D3HalfData:=SchurKK.Spin×Fin 2→ℂ
def halfSeed(f:D3HalfData):V16:=fun ij=>minusSeed (fun j=>f (ij.1,j)) ij.2
theorem halfSeed_row(f:D3HalfData)(i:SchurKK.Spin):
 seedRow (halfSeed f) i=minusSeed (fun j=>f (i,j)):=rfl
theorem halfSeed_inj:Function.Injective halfSeed:=by
 intro f g H
 ext ⟨i,j⟩
 exact congrFun H (i,Sum.inl j)
theorem every_preserved_seed{L z:ℝ}(hL:0<L)(hz:0<z)(f:V16)(x:Boundary):
 d3kappa L z *ᵥ packed f x z=packed f x z ↔∃u:D3HalfData,f=halfSeed u:=by
 rw [packed_kappa_iff hL hz]
 constructor
 · intro E
   refine ⟨fun p=> f (p.1,Sum.inl p.2),?_⟩
   ext ⟨i,j⟩
   obtain ⟨u,U⟩:∃u:Fin 2→ℂ,seedRow f i=minusSeed u:=(minusSeed_complete _).mp (E i)
   have H:(fun k:Fin 2=>f (i,Sum.inl k))=u:=by
    ext k
    exact congrFun U (Sum.inl k)
   change seedRow f i j=minusSeed (fun k=>f (i,Sum.inl k)) j
   rw [U,H]
 · rintro ⟨u,rfl⟩ i
   rw [halfSeed_row,plus_zero_iff]
   exact minusSeed_eig _
theorem every_radius_and_point{L z:ℝ}(hL:0<L)(hz:0<z)
 (f:V16)(x:Boundary)(h:d3kappa L z *ᵥ packed f x z=packed f x z):
 ∀w:Boundary,∀r:ℝ,0<r→d3kappa L r *ᵥ packed f w r=packed f w r:=by
 have E:∀i,pPlus (seedRow f i)=0:=(packed_kappa_iff hL hz f x).mp h
 intro w r hr
 exact (packed_kappa_iff hL hr f w).mpr E
theorem half_real_dim:Module.finrank ℝ D3HalfData=16:=by
 rw [Module.finrank_pi_fintype]
 norm_num [Complex.finrank_real_complex,Fintype.card_prod,Fintype.card_sum]
#print axioms packed_kappa_iff
#print axioms every_preserved_seed
#print axioms every_radius_and_point
#print axioms half_real_dim
end AdS5CFT4.SUSY.IIBSpin
