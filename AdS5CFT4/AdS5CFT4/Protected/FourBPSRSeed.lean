import AdS5CFT4.Protected.FourBPSWordR
/-! Actual highest half-BPS Z^⊗4 and its annihilating labels.
This is the original free singleton matter seed, rather than
an assumed highest-weight representation vector. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
open scoped TensorProduct

lemma local_Q_seed(i:Fin 2)(a:Fin 4)(h:a∉zOcc.2):Q i a (basis zOcc)=0:=by
 unfold Q
 rw [Module.End.mul_apply]
 exact (congrArg (bCreate (.inl i)) (fAnnih_basis_absent a zOcc.1 zOcc.2 h)).trans (map_zero _)
lemma local_B_seed(i:Fin 2)(a:Fin 4)(h:a∈zOcc.2):Qbar i a (basis zOcc)=0:=by
 unfold Qbar
 rw [Module.End.mul_apply,fCreate_basis,fermSign_present a _ h,zero_smul,map_zero]
lemma local_R_seed(a b:Fin 4)(h:a<b):R a b (basis zOcc)=0:=by
 unfold R
 rw [if_neg h.ne]
 change fCreate a (fAnnih b (basis zOcc))-0=0
 rw [sub_zero]
 by_cases H:b∈zOcc.2
 · have A:a∈zOcc.2:=by
     fin_cases a <;>fin_cases b <;>simp [zOcc] at h H ⊢
   have T:a∈zOcc.2.erase b:=mem_erase.mpr ⟨h.ne,A⟩
   rw [fAnnih_basis_present b _ _ H,map_smul,fCreate_basis,fermSign_present a _ T,zero_smul,smul_zero]
 · rw [fAnnih_basis_absent b _ _ H,map_zero]

lemma odd_seed_zero(A:Op)(h:A (basis zOcc)=0):wordOdd 4 A fourPrimary=0:=by
 unfold wordOdd fourPrimary
 simp only [LinearMap.sum_apply]
 apply sum_eq_zero;intro j _
 rw [wordBasis_read]
 unfold oddSite
 rw [PiTensorProduct.map_tprod]
 apply (PiTensorProduct.tprod ℂ).map_coord_zero j
 simp [oddFamily_here,p0,h]

lemma even_seed_zero(A:Op)(h:A (basis zOcc)=0):wordEven 4 A fourPrimary=0:=by
 unfold wordEven fourPrimary
 simp only [LinearMap.sum_apply]
 apply sum_eq_zero;intro j _
 rw [wordBasis_read]
 unfold site
 rw [PiTensorProduct.map_tprod]
 apply (PiTensorProduct.tprod ℂ).map_coord_zero j
 simp [siteFamily_here,p0,h]

theorem left_seed_inactive(i:Fin 2)(a:Fin 4)(h:a∉zOcc.2):LQ i a fourPrimary=0:=
 odd_seed_zero _ (local_Q_seed i a h)
theorem bar_seed_inactive(i:Fin 2)(a:Fin 4)(h:a∈zOcc.2):BQ i a fourPrimary=0:=
 odd_seed_zero _ (local_B_seed i a h)
theorem highest_R_seed(a b:Fin 4)(h:a<b):WR a b fourPrimary=0:=
 even_seed_zero _ (local_R_seed a b h)

#print axioms left_seed_inactive
#print axioms bar_seed_inactive
#print axioms highest_R_seed
end AdS5CFT4.Protected.FourBPS
