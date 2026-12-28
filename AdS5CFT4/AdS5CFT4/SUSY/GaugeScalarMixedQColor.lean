import AdS5CFT4.SUSY.GaugeScalarMixedDoubleQ
import AdS5CFT4.SUSY.GaugeScalarMixedPhysical
/-! Finite-color genuine matrix readout of the selected
two-Q descendant. The bilinear is the actual trace of
an exterior-valued gauge-invariant matrix product. The
relative minus is read from CAR and the true Q action,
independent of the anomalous matrix eigenvector. -/
noncomputable section
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open Singleton Matrix Finset
open SL2Finite (Ix Mat)
open SL21Finite (Ext χ)
open Singleton.Stress (oddTwo)
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
lemma zu_ne:zOcc≠uOcc:=by intro H;have E:=congrArg Prod.snd H;exact (by decide :({2,3}:Finset (Fin 4))≠{2}) E
lemma zv_ne:zOcc≠vOcc:=by intro H;have E:=congrArg Prod.snd H;exact (by decide :({2,3}:Finset (Fin 4))≠{3}) E
lemma zf_ne:zOcc≠fieldOcc:=by intro H;have E:=congrArg Prod.snd H;exact (by decide :({2,3}:Finset (Fin 4))≠∅) E
lemma uv_ne:uOcc≠vOcc:=by intro H;have E:=congrArg Prod.snd H;exact (by decide :({2}:Finset (Fin 4))≠{3}) E
lemma uf_ne:uOcc≠fieldOcc:=by intro H;have E:=congrArg Prod.snd H;exact (by decide :({2}:Finset (Fin 4))≠∅) E
lemma vf_ne:vOcc≠fieldOcc:=by intro H;have E:=congrArg Prod.snd H;exact (by decide :({3}:Finset (Fin 4))≠∅) E
def zM(N:ℕ):Mat N (Ext N):=projected (fun p=>evLetter (1,p))
def fM(N:ℕ):Mat N (Ext N):=projected (fun p=>evLetter (0,p))
def uM(N:ℕ):Mat N (Ext N):=projected (fun p=>χ (0,p))
def vM(N:ℕ):Mat N (Ext N):=projected (fun p=>χ (1,p))
def matrixRead(N:ℕ):Fock→ₗ[ℂ] Mat N (Ext N):=
 (coordinate zOcc).smulRight (ε • zM N)+
 (coordinate uOcc).smulRight (uM N)+
 (coordinate vOcc).smulRight (vM N)+
 (coordinate fieldOcc).smulRight (fM N)
lemma read_z(N:ℕ):matrixRead N Zletter=zM N:=by
 rw [z_basis,map_smul]
 simp [matrixRead,LinearMap.smulRight_apply,coord_read,zu_ne,zv_ne,zf_ne,smul_smul,eps_sq]
lemma read_u(N:ℕ):matrixRead N Uletter=uM N:=by
 rw [u_basis]
 simp [matrixRead,LinearMap.smulRight_apply,coord_read,zu_ne.symm,uv_ne,uf_ne]
lemma read_v(N:ℕ):matrixRead N Vletter=vM N:=by
 rw [v_basis]
 simp [matrixRead,LinearMap.smulRight_apply,coord_read,zv_ne.symm,uv_ne.symm,vf_ne]
lemma read_f(N:ℕ):matrixRead N Fletter=fM N:=by
 rw [f_basis]
 simp [matrixRead,LinearMap.smulRight_apply,coord_read,zf_ne.symm,uf_ne.symm,vf_ne.symm]
def bilinearRead(N:ℕ):Fock→ₗ[ℂ] Fock→ₗ[ℂ] Ext N where
 toFun u:=
  {toFun:=fun v=>trace (matrixRead N u*matrixRead N v)
   map_add':=by intro v w;simp [map_add,Matrix.mul_add,Matrix.trace_add]
   map_smul':=by intro c v;simp [map_smul,mul_smul_comm,Matrix.trace_smul]}
 map_add' u v:=by
  apply LinearMap.ext;intro w
  change trace (matrixRead N (u+v)*matrixRead N w)=_
  rw [map_add,Matrix.add_mul,Matrix.trace_add]
  rfl
 map_smul' c u:=by
  apply LinearMap.ext;intro w
  change trace (matrixRead N (c•u)*matrixRead N w)=_
  rw [map_smul,smul_mul_assoc,Matrix.trace_smul]
  rfl
def physicalRead(N:ℕ):DoubleFock→ₗ[ℂ] Ext N:=TensorProduct.lift (bilinearRead N)
lemma pair_read(N:ℕ)(x y:Fock):physicalRead N (x ⊗ₜ[ℂ] y)=trace (matrixRead N x*matrixRead N y):=by simp [physicalRead,bilinearRead]
lemma zf_trace(N:ℕ):trace (zM N*fM N)=gaugeScalar N:=by
 rw [zM,fM,projected_trace,←trace_even_swap N];rfl
lemma vu_trace(N:ℕ):trace (vM N*uM N)= -fermPair N:=by
 rw [vM,uM,projected_trace,←trace_odd_swap N,tracePair,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro p _
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro q _
 simp [rawPair,odPair,smul_neg]
theorem actual_Q_descendant(N:ℕ):
 physicalRead N (oddTwo (Q 0 3) (oddTwo (Q 0 2) (Zletter ⊗ₜ[ℂ] Zletter)))=(2:ℂ) • protectedPair N:=by
 rw [actual_two_Q,map_add,map_sub,map_add,pair_read,pair_read,pair_read,pair_read,read_f,read_z,read_v,read_u,←show gaugeScalar N=trace (fM N*zM N) from true_gauge_trace N,
  ←show fermPair N=trace (uM N*vM N) from true_fermion_trace N,zf_trace,vu_trace,protectedPair]
 module
theorem descendant_zero_H{N:ℕ}(hN:2≤N):
 let x:=physicalRead N (oddTwo (Q 0 3) (oddTwo (Q 0 2) (Zletter ⊗ₜ[ℂ] Zletter)))
 x≠0 ∧ Hmixed x=0:=by
 dsimp
 rw [actual_Q_descendant,Hmixed_scale,(selected_spectrum (by omega :0<N)).1,smul_zero]
 exact ⟨smul_ne_zero (by norm_num) (actual_nonzero_eigen hN).1,rfl⟩
#print axioms actual_Q_descendant
#print axioms descendant_zero_H
end AdS5CFT4.SUSY.GaugeScalarMixed
