import AdS5CFT4.Protected.InvariantGradientFourBridge
/-! The true rank N²−1 adjoint projector saturates the one-cross
four-point color sewing at all charges, including finite-N overlaps
between distinct same-charge external operator states. -/
noncomputable section
namespace AdS5CFT4.Protected.InvariantGradient
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P centerDeriv)
open AdS5CFT4.Protected.SingleParticle (invariantU)
open scoped Classical
variable {N:ℕ}
def δ(i j:Edge N):ℂ:=if i=j then 1 else 0
def τ(i:Edge N):ℂ:=if i.1=i.2 then 1 else 0
def proj(i j:Edge N):ℂ:=δ i j-τ i*τ j/(N:ℂ)

lemma τ_square(i:Edge N):τ i^2=τ i:=by unfold τ;split_ifs <;>norm_num
lemma τ_mass:∑i:Edge N,τ i=(N:ℂ):=by
 unfold τ
 rw [Fintype.sum_prod_type]
 simp
lemma delta_mass(i:Edge N):∑j:Edge N,δ i j=1:=by simp [δ]
lemma delta_trace(i:Edge N):∑j:Edge N,δ i j*τ j=τ i:=by simp [δ]
lemma proj_sym(i j:Edge N):proj i j=proj j i:=by
 unfold proj δ
 by_cases H:i=j
 · rw [H]
 · simp [H,Ne.symm H,mul_comm]

lemma projector_row(hN:0<N)(i:Edge N):
 ∑j:Edge N,proj i j*proj j i=1-τ i/(N:ℂ):=by
 have Z:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have A(j:Edge N):proj i j*proj j i=
   δ i j-2*(τ i/(N:ℂ))*(δ i j*τ j)+(τ i/(N:ℂ))^2*τ j:=by
   rw [←proj_sym i j,proj,pow_two]
   have H:δ i j*δ i j=δ i j:=by unfold δ;split_ifs <;>norm_num
   have K:τ j*τ j=τ j:=by rw [←pow_two,τ_square]
   linear_combination (norm:=ring_nf) H+ (τ i/(N:ℂ))^2*K
 simp_rw [A,sum_add_distrib,sum_sub_distrib,←mul_sum,delta_mass,delta_trace,τ_mass]
 rw [show (τ i/(N:ℂ))^2=τ i/(N:ℂ)^2 by rw [div_pow,τ_square]]
 have E:=τ_square i
 field_simp [Z]
 rw [τ_square]
 ring

lemma projector_total(hN:0<N):
 (∑e:PairE N,proj e.1 e.2*proj e.2 e.1)=(N:ℂ)^2-1:=by
 rw [Fintype.sum_prod_type]
 simp_rw [projector_row hN,sum_sub_distrib,div_eq_mul_inv,←sum_mul,τ_mass]
 have Z:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 simp [Fintype.card_prod,Fintype.card_fin,Z,pow_two]

lemma physical_proj{p:ℕ}(hN:2≤N)(F G:P N)(HF:F.IsHomogeneous p)(HG:G.IsHomogeneous p)
 (IF:invariantU F)(IG:invariantU G)(CG:centerDeriv G=0)(i j:Edge N):
 g F G i.1 i.2 j.1 j.2=aRead (p:=p) F G*proj i j:=by
 rw [physical_projector hN F G HF HG IF IG CG]
 unfold proj δ τ
 by_cases A:i=j
 · subst j
   by_cases B:i.1=i.2 <;>simp [B] <;>ring
 · have B:¬(i.1=j.1∧i.2=j.2):=fun H=>A (Prod.ext H.1 H.2)
   simp only [A,B,if_false,zero_sub]
   split_ifs <;>simp_all

theorem physical_single_cross{p q:ℕ}(hN:2≤N)(F G H K:P N)
 (HF:F.IsHomogeneous p)(HG:G.IsHomogeneous p)(HH:H.IsHomogeneous q)(HK:K.IsHomogeneous q)
 (IF:invariantU F)(IG:invariantU G)(IH:invariantU H)(IK:invariantU K)
 (CG:centerDeriv G=0)(CK:centerDeriv K=0):
 innerPacket (left F H) (right G K)=
  (p:ℂ)*(q:ℂ)/((N:ℂ)^2-1)*Gaussian.inner F G*Gaussian.inner H K:=by
 rw [actual_one_exchange]
 simp_rw [physical_proj hN F G HF HG IF IG CG,physical_proj hN H K HH HK IH IK CK]
 have E(e:PairE N):
  aRead (p:=p) F G*proj e.1 e.2*(aRead (p:=q) H K*proj e.2 e.1)=
  (aRead (p:=p) F G*aRead (p:=q) H K)*(proj e.1 e.2*proj e.2 e.1):=by ring
 simp_rw [E,←mul_sum,projector_total (by omega :0<N),aRead]
 have Z:(N:ℂ)^2-1≠0:=by
   have S:(2:ℝ)≤N:=by exact_mod_cast hN
   exact_mod_cast (show (N:ℝ)^2-1≠0 by nlinarith)
 field_simp [Z] <;>ring

#print axioms projector_total
#print axioms physical_single_cross
end AdS5CFT4.Protected.InvariantGradient
