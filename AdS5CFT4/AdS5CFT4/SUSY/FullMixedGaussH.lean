import AdS5CFT4.SUSY.FullMixedGaussWord
/-! Pending global assembly of the already proved four-leg color
cancellation and actual word covariance. This file is not claimed
checked: local bounded attempts reached the heartbeat limit. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix color)
set_option maxHeartbeats 500000
theorem word_sum_read{K L N:ℕ}(a b:Fin N)(u v:LPair K L):
 comm (G a b) (contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2))=
 contract color (rotate a b (Cmat u.1)) (Cmat u.2) (Amat v.1) (Amat v.2)+
 contract color (Cmat u.1) (rotate a b (Cmat u.2)) (Amat v.1) (Amat v.2)-
 contract color (Cmat u.1) (Cmat u.2) (rotate b a (Amat v.1)) (Amat v.2)-
 contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (rotate b a (Amat v.2)):=by
 unfold contract
 simp_rw [comm_sumR,comm_smulR,comm_word]
 apply LinearMap.ext;intro w
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,
  ←Finset.sum_add_distrib,←Finset.sum_sub_distrib,smul_add,smul_sub]
 abel
theorem actual_G_contract{K L N:ℕ}(a b:Fin N)(u v:LPair K L):
 comm (G a b) (contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2))=0:=by
 rw [word_sum_read,contract_color_cancel]
theorem actual_G_H{K L N:ℕ}(a b:Fin N)(h:LPair K L→LPair K L→ℂ):
 G a b*H h=H h*G a b:=by
 have E:comm (G a b) (H h)=0:=by
  rw [by_letters]
  simp_rw [comm_sumR,comm_smulR,actual_G_contract,smul_zero,Finset.sum_const_zero]
 apply LinearMap.ext;intro w
 have J:=LinearMap.congr_fun E w
 change G a b (H h w)-H h (G a b w)=0 at J
 exact sub_eq_zero.mp J
theorem physical_Gauss{K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(w:Mix K L N)
 (S:∀a b:Fin N,G a b w=0):
 ∀a b:Fin N,G a b (H h w)=0:=by
 intro a b
 have E:=LinearMap.congr_fun (actual_G_H a b h) w
 change G a b (H h w)=H h (G a b w) at E
 rw [S,map_zero] at E
 exact E
#print axioms actual_G_contract
#print axioms by_letters
#print axioms physical_Gauss
end AdS5CFT4.SUSY.FullMixed
