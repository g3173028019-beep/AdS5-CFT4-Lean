import AdS5CFT4.Protected.InvariantGradientColorShape
/-! Ward classification and normalization of the actual traceless
color-gradient Gram. The two allowed matrix-unit tensors are derived,
then the center-ground condition and measured Euler identity fix
their coefficients independently at each finite rank N≥2. -/
noncomputable section
namespace AdS5CFT4.Protected.InvariantGradient
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P centerDeriv)
open AdS5CFT4.Protected.SingleParticle (invariantU)
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def c(B:Block N)(a b:Fin N):ℂ:=D B a b
def d(B:Block N)(a b:Fin N):ℂ:=D B a a-c B a b

theorem block_shape(B:Block N)(W:Law B)(a b:Fin N)(H:a≠b)(u v k l:Fin N):
 B u v k l=(if u=k∧v=l then d B a b else 0)+(if u=v∧k=l then c B a b else 0):=by
 by_cases U:u=v
 · subst v
   by_cases K:k=l
   · subst l
     by_cases A:u=k
     · subst k
       simp [d,c]
       change D B u u=D B a a
       exact diag_equal B W u a
     · simp [A,d,c]
       change D B u k=D B a b
       exact cross_common B W u k a b A H
   · have A:¬(u=k∧u=l):=fun t=>K (t.1.symm.trans t.2)
     simp [A,K,diag_off_zero B W u k l K]
 · by_cases K:u=k∧v=l
   · obtain ⟨rfl,rfl⟩:=K
     simp [U,d,c]
     change E B u v=D B a a-D B a b
     rw [off_diag_right B W v u (Ne.symm U),diag_equal B W u a,cross_common B W u v a b U H]
   · simp [K,U,off_only B W u v k l U K]

theorem center_row(B:Block N)(W:Law B)(a b:Fin N)(H:a≠b)
 (C:∑j:Fin N,B a a j j=0):
 d B a b+(N:ℂ)*c B a b=0:=by
 simp_rw [block_shape B W a b H] at C
 simpa [sum_add_distrib,Fintype.card_fin,nsmul_eq_mul] using C

theorem total_shape(B:Block N)(W:Law B)(a b:Fin N)(H:a≠b):
 (∑u:Fin N,∑v:Fin N,B u v u v)=(N:ℂ)^2*d B a b+(N:ℂ)*c B a b:=by
 simp_rw [block_shape B W a b H]
 simp [sum_add_distrib,Fintype.card_fin,nsmul_eq_mul,pow_two,eq_comm,mul_assoc]

lemma center_gram(F G:P N)(a:Fin N)(H:centerDeriv G=0):
 ∑j:Fin N,g F G a a j j=0:=by
 unfold g
 rw [←inner_sum_right univ _ (fun j:Fin N=>pderiv (j,j) G)]
 change Gaussian.inner _ (centerDeriv G)=0
 rw [H]
 simp [Gaussian.inner_coeff]

lemma actual_trace_euler{p:ℕ}(F G:P N)(H:F.IsHomogeneous p):
 (∑u:Fin N,∑v:Fin N,g F G u v u v)=(p:ℂ)*Gaussian.inner F G:=by
 have R:(∑e:Fin N×Fin N,X e*pderiv e F)=C (p:ℂ)*F:=by
   simpa [nsmul_eq_mul] using H.sum_X_mul_pderiv
 have K:(∑e:Fin N×Fin N,g F G e.1 e.2 e.1 e.2)=∑u:Fin N,∑v:Fin N,g F G u v u v:=
   Fintype.sum_prod_type _
 rw [←K]
 change ∑e:Fin N×Fin N,Gaussian.inner (pderiv e F) (pderiv e G)=_
 simp_rw [←actual_adjoint,←inner_sum_left]
 rw [R,inner_scalarL]
 simp

def aRead{p:ℕ}(F G:P N):ℂ:=(p:ℂ)*Gaussian.inner F G/((N:ℂ)^2-1)

theorem physical_projector{p:ℕ}(hN:2≤N)(F G:P N)
 (HF:F.IsHomogeneous p)(HG:G.IsHomogeneous p)(IF:invariantU F)(IG:invariantU G)
 (CG:centerDeriv G=0)(u v k l:Fin N):
 g F G u v k l=aRead (p:=p) F G*
  ((if u=k∧v=l then 1 else 0)-(if u=v∧k=l then (N:ℂ)⁻¹ else 0)):=by
 let a:Fin N:=⟨0,by omega⟩
 let b:Fin N:=⟨1,by omega⟩
 have AB:a≠b:=by intro E;have X:=congrArg Fin.val E;norm_num [a,b] at X
 have W:Law (g F G):=invariant_gradient_Ward F G HF HG IF IG
 have C:=center_row (g F G) W a b AB (center_gram F G a CG)
 have T:=total_shape (g F G) W a b AB
 rw [actual_trace_euler F G HF] at T
 have NN:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have NN2:(N:ℂ)^2-1≠0:=by
   have R:(2:ℝ)≤N:=by exact_mod_cast hN
   exact_mod_cast (show (N:ℝ)^2-1≠0 by nlinarith)
 have DA:d (g F G) a b=aRead (p:=p) F G:=by
   unfold aRead
   apply (eq_div_iff NN2).mpr
   linear_combination -T-C
 have CA:c (g F G) a b= -(aRead (p:=p) F G)*(N:ℂ)⁻¹:=by
   rw [←DA]
   have R: c (g F G) a b= -d (g F G) a b/(N:ℂ):=by apply (eq_div_iff NN).mpr;linear_combination C
   simpa [div_eq_mul_inv] using R
 rw [block_shape _ W a b AB,DA,CA]
 split_ifs <;>ring

#print axioms block_shape
#print axioms physical_projector
end AdS5CFT4.Protected.InvariantGradient
