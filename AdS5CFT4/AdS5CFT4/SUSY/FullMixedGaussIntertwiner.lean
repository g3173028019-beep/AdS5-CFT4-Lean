import AdS5CFT4.SUSY.FullMixedColorPair
import AdS5CFT4.SUSY.FullMixedIntertwiner
import AdS5CFT4.SUSY.FullMixedSU
/-! Whole finite-color Gauss covariance by the independent
finite pair-matrix intertwiner route. This avoids the
earlier pending expanded four-sum elaboration: use actual
adjoint/dual color pair action and the verified original
color density intertwiner in the common normal-order lemma. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix color)
lemma Gauss_pair_create{K L N:ℕ}(a b:Fin N)(u:LPair K L)(r:CPair N):
 comm (G a b) (pairCreate (u,r))=∑x:CPair N,gPair a b x r • pairCreate (u,x):=by
 change comm (G a b) (Cmat u.1 r.1*Cmat u.2 r.2)=_
 rw [comm_mulR,GC_read,GC_read]
 have E:=gPair_read a b r (fun x=>pairCreate (u,x))
 change (∑x:CPair N,gPair a b x r • pairCreate (u,x))=
   rotate a b (fun x=>Cmat u.1 x*Cmat u.2 r.2) r.1+
   rotate a b (fun x=>Cmat u.1 r.1*Cmat u.2 x) r.2 at E
 rw [rot_left,rot_right] at E
 exact E.symm
lemma Gauss_pair_remove{K L N:ℕ}(a b:Fin N)(v:LPair K L)(r:CPair N):
 comm (G a b) (pairRemove (v,r))= -(∑x:CPair N,gPair a b r x • pairRemove (v,x)):=by
 change comm (G a b) (Amat v.2 r.2*Amat v.1 r.1)=_
 rw [comm_mulR,GA_read,GA_read]
 have E:(∑x:CPair N,gPair a b r x • pairRemove (v,x))=
  rotate b a (fun x=>Amat v.2 r.2*Amat v.1 x) r.1+
  rotate b a (fun x=>Amat v.2 x*Amat v.1 r.1) r.2:=by
  simp_rw [gPair_transpose a b r]
  exact gPair_read b a r (fun x=>pairRemove (v,x))
 rw [rot_right,rot_left] at E
 rw [E]
 apply LinearMap.ext;intro w
 simp only [LinearMap.neg_apply,Module.End.mul_apply,map_neg,LinearMap.add_apply]
 abel
lemma color_vertex_read{K L N:ℕ}(u v:LPair K L):
 Intertwiner.vertex colorDensity (fun r:CPair N=>pairCreate (u,r)) (fun s=>pairRemove (v,s))=
 contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2):=by
 unfold Intertwiner.vertex contract
 rw [Fintype.sum_prod_type]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 rw [Fintype.sum_prod_type]
 apply Finset.sum_congr rfl;intro p _
 apply Finset.sum_congr rfl;intro q _
 simp only [colorDensity,pairCreate,pairRemove,first,second,Cmat,Amat,mul_assoc]
theorem actual_G_contract_v2{K L N:ℕ}(a b:Fin N)(u v:LPair K L):
 G a b*contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2)=
 contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2)*G a b:=by
 rw [←color_vertex_read]
 exact Intertwiner.true_intertwiner (G a b) (fun r=>pairCreate (u,r)) (fun s=>pairRemove (v,s))
  colorDensity (gPair a b) (fun _=>1)
  (fun r=>by simpa [comm] using Gauss_pair_create a b u r)
  (fun s=>by simpa [comm] using Gauss_pair_remove a b v s)
  (fun _ _ _=>one_mul _) (true_color_intertwiner a b)
theorem actual_G_H_v2{K L N:ℕ}(a b:Fin N)(h:LPair K L→LPair K L→ℂ):
 G a b*H h=H h*G a b:=by
 rw [by_letters]
 apply LinearMap.ext;intro w
 simp only [Module.End.mul_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
 apply Finset.sum_congr rfl;intro u _
 apply Finset.sum_congr rfl;intro v _
 exact congrArg (((-1/(2*(N:ℂ))) * h u v) • ·) (LinearMap.congr_fun (actual_G_contract_v2 a b u v) w)
theorem actual_G_Hsu{K L N:ℕ}(a b:Fin N)(h:LPair K L→LPair K L→ℂ):
 G a b*Hsu h=Hsu h*G a b:=by
 rw [actual_SU_source]
 exact actual_G_H_v2 a b h
theorem actual_singlet_preserved{K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(w:Mix K L N)
 (S:∀a b:Fin N,G a b w=0):
 ∀a b:Fin N,G a b (Hsu h w)=0:=by
 intro a b
 have E:=LinearMap.congr_fun (actual_G_Hsu a b h) w
 change G a b (Hsu h w)=Hsu h (G a b w) at E
 rw [S,map_zero] at E
 exact E
#print axioms actual_G_contract_v2
#print axioms actual_G_H_v2
#print axioms actual_singlet_preserved
end AdS5CFT4.SUSY.FullMixed
