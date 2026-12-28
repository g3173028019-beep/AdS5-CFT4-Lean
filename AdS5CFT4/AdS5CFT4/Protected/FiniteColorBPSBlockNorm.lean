import AdS5CFT4.Protected.FiniteColorBPSBlockSource
import AdS5CFT4.Protected.BPSProductRayleighNorm
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.SUSY.FullMixed (Label gram gram_zero_left)
open AdS5CFT4.Perturbative.BargmannTransport (gaussian_rename_isometry)
open scoped Classical BigOperators
variable {p q N:ℕ}
def bpsJointEmbed(N:ℕ):(Fin 2×BPSEdge N)↪(Label 2 0×BPSEdge N) where
 toFun x:=(Sum.inl x.1,x.2)
 inj':=by
   rintro ⟨a,e⟩ ⟨b,f⟩ H
   exact Prod.ext (Sum.inl.inj (congrArg Prod.fst H)) (congrArg (fun x : Label 2 0 × BPSEdge N => x.2) H)
lemma bps_joint_read(F G:MvPolynomial (BPSEdge N) ℂ):
 rename (bpsJointEmbed N) (BPSProductGradient.state F G)=bpsTag N (Sum.inl 0) F*bpsTag N (Sum.inl 1) G:=by
 unfold BPSProductGradient.state BPSProductGradient.tag bpsTag
 simp only [map_mul,rename_rename]
 rfl
theorem actual_bps_block_factor(N:ℕ)(s:P (p+1))(t:P (q+1)):
 Gaussian.inner (literalPacket N (bpsBlockLabel p q) (bpsBlockCoeff s t)) (literalPacket N (bpsBlockLabel p q) (bpsBlockCoeff s t))=
 Gaussian.inner (bpsColorTrace N s) (bpsColorTrace N s)*Gaussian.inner (bpsColorTrace N t) (bpsColorTrace N t):=by
 rw [actual_bps_block_packet,←bps_joint_read,gaussian_rename_isometry,BPSProductGradient.actual_norm]
lemma bps_external_eval(N:ℕ){n:ℕ}(s:P n):
 eval (fun _:BPSEdge N=>(1:ℂ)) (bpsColorTrace N s)=(N:ℂ)^n:=by
 simp [bpsColorTrace,Fintype.card_fun]
lemma bps_external_nonzero(hN:0<N){n:ℕ}(s:P n):bpsColorTrace N s≠0:=by
 intro Z
 have H:=bps_external_eval N s
 rw [Z,map_zero] at H
 exact (pow_ne_zero n (show (N:ℂ)≠0 by exact_mod_cast hN.ne')) H.symm
def bpsExternalNorm(N:ℕ){n:ℕ}(s:P n):ℝ:=(Gaussian.inner (bpsColorTrace N s) (bpsColorTrace N s)).re
lemma bps_external_norm_pos(hN:0<N){n:ℕ}(s:P n):0<bpsExternalNorm N s:=Gaussian.self_pos _ (bps_external_nonzero hN s)
def bpsFixedSource(N:ℕ)(s:P (p+1))(t:P (q+1)):ScalarPhysicalSpan N (bpsBlockLabel p q):=
 ⟨scalarFockPacket N (bpsBlockLabel p q) (bpsBlockCoeff s t),⟨bpsBlockCoeff s t,rfl⟩⟩
theorem actual_bps_fixed_source_norm(N:ℕ)(s:P (p+1))(t:P (q+1)):
 (gram (bpsFixedSource N s t).val (bpsFixedSource N s t).val).re=bpsExternalNorm N s*bpsExternalNorm N t:=by
 change (gram (scalarFockPacket N (bpsBlockLabel p q) (bpsBlockCoeff s t)) (scalarFockPacket N (bpsBlockLabel p q) (bpsBlockCoeff s t))).re=_
 rw [actual_scalar_fock_packet,actual_bps_block_factor]
 unfold bpsExternalNorm
 simp only [Gaussian.inner_norm,Complex.ofReal_re,←Complex.ofReal_mul]
lemma actual_bps_fixed_source_nonzero(hN:0<N)(s:P (p+1))(t:P (q+1)):bpsFixedSource N s t≠0:=by
 intro Z
 have H:=actual_bps_fixed_source_norm N s t
 have E:(bpsFixedSource N s t).val=0:=congrArg Subtype.val Z
 rw [E,gram_zero_left,Complex.zero_re] at H
 exact (mul_pos (bps_external_norm_pos hN s) (bps_external_norm_pos hN t)).ne' H.symm
#print axioms actual_bps_block_factor
#print axioms bps_external_nonzero
#print axioms actual_bps_fixed_source_norm
#print axioms actual_bps_fixed_source_nonzero
end AdS5CFT4.Protected.MultiFlavorJM
