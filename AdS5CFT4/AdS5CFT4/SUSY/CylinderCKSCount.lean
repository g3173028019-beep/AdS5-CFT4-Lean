import AdS5CFT4.SUSY.CylinderCKS
/-! Independent full 32 real seed directions of the actual
cylinder conformal Killing spinors. Both families are in
the same left frame, so their initial ε and η are compared
at the same physical point. This proves actual injective
solution data, not uniqueness of arbitrary PDE solutions. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix BigOperators Dyon Quaternion
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion
abbrev Seeds:=MWfixed×MWfixed
lemma left_real_smul(a:ℝ)(v:V16):left (a • v)=a • left v:=by
 ext p;cases p <;>simp [left]
def realSeed:MWfixed→ₗ[ℝ]V32 where
 toFun u:=left u.val
 map_add' u v:=by exact left_add _ _
 map_smul' a u:=by exact left_real_smul _ _
lemma realSeed_inj:Function.Injective realSeed:=by
 intro u v h
 apply Subtype.ext
 exact left_inj_real h
def totalEps(R t:ℝ)(p:Seeds)(q:H):V32:=epsLeft R t (realSeed p.1) q+epsRight R t (realSeed p.2) q
def totalEta(R t:ℝ)(p:Seeds)(q:H):V32:=etaLeft R t (realSeed p.1) q+etaRight R t (realSeed p.2) q
def seedData(R:ℝ):Seeds→ₗ[ℝ]V32×V32 where
 toFun p:=(realSeed p.1+realSeed p.2,alphaR R • (vol*ᵥ (realSeed p.2-realSeed p.1)))
 map_add' p q:=by
  ext 
  · simp [LinearMap.map_add,Prod.fst_add] <;>abel
  · simp [LinearMap.map_add,Matrix.mulVec_sub,Matrix.mulVec_add,smul_add,smul_sub] <;>abel
 map_smul' a p:=by
  change ((realSeed (a • p.1)+realSeed (a • p.2),alphaR R • (vol*ᵥ (realSeed (a • p.2)-realSeed (a • p.1)))):V32×V32)=
    a • (realSeed p.1+realSeed p.2,alphaR R • (vol*ᵥ (realSeed p.2-realSeed p.1)))
  simp [Matrix.mulVec_sub,Matrix.mulVec_smul,smul_add,smul_sub,smul_comm (alphaR R) a]
lemma seed_data_true(R:ℝ)(p:Seeds):seedData R p=(totalEps R 0 p 1,totalEta R 0 p 1):=by
 apply Prod.ext
 · simp [seedData,totalEps,epsLeft,epsRight,wave_zero,rightLin_identity]
 · simp only [seedData,totalEta,etaLeft,etaRight,epsLeft,epsRight,wave_zero,rightLin_identity,
   Matrix.mulVec_sub,smul_sub]
   have E:alphaL R= -alphaR R:=by unfold alphaL alphaR;ring
   change alphaR R • (vol*ᵥ realSeed p.2)-alphaR R • (vol*ᵥ realSeed p.1)=alphaL R • (vol*ᵥ realSeed p.1)+alphaR R • (vol*ᵥ realSeed p.2)
   rw [E,neg_smul];abel
lemma vol_injective:Function.Injective (fun v:V32=>vol*ᵥ v):=by
 intro v w h
 have E:=congrArg (fun x:V32=>vol*ᵥ x) h
 simp only [Matrix.mulVec_mulVec,vol_sq,Matrix.neg_mulVec,Matrix.one_mulVec,neg_inj] at E
 exact E
theorem seed_data_inj(R:ℝ)(h:R≠0):Function.Injective (seedData R):=by
 intro p q E
 have A:=congrArg Prod.fst E
 have B:=congrArg Prod.snd E
 change realSeed p.1+realSeed p.2=realSeed q.1+realSeed q.2 at A
 change alphaR R • (vol*ᵥ (realSeed p.2-realSeed p.1))=alphaR R • (vol*ᵥ (realSeed q.2-realSeed q.1)) at B
 have a:alphaR R≠0:=by unfold alphaR;exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) h)
 have D:=vol_injective (smul_right_injective V32 a B)
 have P:(2:ℝ) • realSeed p.1=(2:ℝ) • realSeed q.1:=by
  calc
   _=(realSeed p.1+realSeed p.2)-(realSeed p.2-realSeed p.1):=by module
   _=(realSeed q.1+realSeed q.2)-(realSeed q.2-realSeed q.1):=by rw [A,D]
   _=_:=by module
 have F:=realSeed_inj (smul_right_injective V32 (by norm_num:(2:ℝ)≠0) P)
 have G:realSeed p.2=realSeed q.2:=by rw [F] at A;exact add_left_cancel A
 exact Prod.ext F (realSeed_inj G)
theorem actual_32_seed_data(R:ℝ)(h:R≠0):Module.finrank ℝ (LinearMap.range (seedData R))=32:=by
 rw [←(LinearEquiv.ofInjective (seedData R) (seed_data_inj R h)).finrank_eq]
 unfold Seeds
 rw [Module.finrank_prod,MWfixed_real_dim]
#print axioms seed_data_true
#print axioms seed_data_inj
#print axioms actual_32_seed_data
end AdS5CFT4.SUSY.IIBSpin.Cylinder
