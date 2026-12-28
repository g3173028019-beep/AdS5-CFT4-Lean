import AdS5CFT4.Protected.GiantLightPairProductLaw
/-! The original partially correlated light matrix t Z+s Y with
an independently measured Y. Its quadratic trace has precisely
three independent Y-degree packets, 0,1,2. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.LightPair
open Finset MvPolynomial Exterior MeasureTheory
open AdS5CFT4.Protected.TraceSplit (tr tr_two lap)
open AdS5CFT4.Protected.GiantHHL.Color
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {N:ℕ}

abbrev Pieces(N:ℕ):=Option (Option (Edge N))

def leftPacket(F:Polys N)(t s:ℝ):Pieces N→Polys N
 | none=>C ((t:ℂ)^2)*(tr N 2*F)
 | some none=>C ((s:ℂ)^2)*F
 | some (some e)=>C (2*(t:ℂ)*s)*(X e*F)

def rightPacket(N:ℕ):Pieces N→Polys N
 | none=>1
 | some none=>tr N 2
 | some (some e)=>X (e.2,e.1)

def actualCorrelated(F:Polys N)(t s:ℝ)(x:PairChart N):ℂ:=
 eval x.1 F*eval (fun e=>(t:ℂ)*x.1 e+(s:ℂ)*x.2 e) (tr N 2)

theorem true_correlated_packet(F:Polys N)(t s:ℝ)(x:PairChart N):
 actualCorrelated F t s x=packet (leftPacket F t s) (rightPacket N) x:=by
 unfold actualCorrelated packet
 rw [Fintype.sum_option]
 simp_rw [Fintype.sum_option]
 simp only [leftPacket,rightPacket,wavePair,map_mul,eval_C,eval_X,map_one,mul_one,tr_two,map_sum]
 have E(i j:Fin N):((t:ℂ)*x.1 (i,j)+(s:ℂ)*x.2 (i,j))*
    ((t:ℂ)*x.1 (j,i)+(s:ℂ)*x.2 (j,i))=
   (t:ℂ)^2*(x.1 (i,j)*x.1 (j,i))+(s:ℂ)^2*(x.2 (i,j)*x.2 (j,i))+
   (t:ℂ)*(s:ℂ)*(x.1 (i,j)*x.2 (j,i))+(t:ℂ)*(s:ℂ)*(x.1 (j,i)*x.2 (i,j)):=by ring
 simp_rw [E,sum_add_distrib,←mul_sum]
 have H:(∑i:Fin N,∑j:Fin N,x.1 (j,i)*x.2 (i,j))=
    ∑i:Fin N,∑j:Fin N,x.1 (i,j)*x.2 (j,i):=sum_comm
 rw [H]
 simp only [Fintype.sum_prod_type]
 have K:(∑i:Fin N,∑j:Fin N,2*(t:ℂ)*s*(x.1 (i,j)*eval x.1 F)*x.2 (j,i))=
  2*(t:ℂ)*s*eval x.1 F*(∑i:Fin N,∑j:Fin N,x.1 (i,j)*x.2 (j,i)):=by
   simp_rw [mul_sum]
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
 rw [K]
 ring

lemma pair_degree_orthogonal(F G:Polys N){i j:ℕ}(hF:F.IsHomogeneous i)(hG:G.IsHomogeneous j)(hne:i≠j):Gaussian.inner F G=0:=by
 rw [Gaussian.inner_coeff]
 apply sum_eq_zero;intro d hd
 have D:d.degree=i:=by by_contra H;exact (mem_support_iff.mp hd) (hF.coeff_eq_zero H)
 rw [hG.coeff_eq_zero (by rw [D];exact hne),mul_zero,zero_mul]

lemma trace2_hom(N:ℕ):(tr N 2).IsHomogeneous 2:=by
 rw [tr_two]
 exact IsHomogeneous.sum _ _ _ (fun i _=>IsHomogeneous.sum _ _ _ (fun j _=>
    (isHomogeneous_X ℂ (i,j)).mul (isHomogeneous_X ℂ (j,i))))

lemma one_norm(N:ℕ):Gaussian.inner (1:Polys N) 1=1:=by
 simp [Gaussian.inner_coeff,Gaussian.multiplicity]

lemma coordinate_inner(e f:Edge N):
 Gaussian.inner (X e:Polys N) (X f)=(if e=f then 1 else 0):=by
 rw [show (X e:Polys N)=X e*1 by simp,actual_adjoint,pderiv_X]
 by_cases h:e=f
 · subst f;simp [Pi.single_apply,one_norm]
 · simp [Pi.single_apply,h,Ne.symm h,Gaussian.inner_coeff]

lemma right_gram(i j:Pieces N):
 Gaussian.inner (rightPacket N i) (rightPacket N j)=
 (if i=j then (match i with | none=>1 | some none=>2*(N:ℂ)^2 | some (some _)=>1) else 0):=by
 rcases i with _|(_|e) <;>rcases j with _|(_|f)
 · simp [rightPacket,one_norm]
 · exact pair_degree_orthogonal _ _ (isHomogeneous_one _ _) (trace2_hom N) (by decide)
 · exact pair_degree_orthogonal _ _ (isHomogeneous_one _ _) (isHomogeneous_X ℂ _) (by decide)
 · exact pair_degree_orthogonal _ _ (trace2_hom N) (isHomogeneous_one _ _) (by decide)
 · change traceGram N 2=2*(N:ℂ)^2;exact norm2 N
 · exact pair_degree_orthogonal _ _ (trace2_hom N) (isHomogeneous_X ℂ _) (by decide)
 · exact pair_degree_orthogonal _ _ (isHomogeneous_X ℂ _) (isHomogeneous_one _ _) (by decide)
 · exact pair_degree_orthogonal _ _ (isHomogeneous_X ℂ _) (trace2_hom N) (by decide)
 · simp [rightPacket,coordinate_inner,Prod.ext_iff,and_comm]

#print axioms true_correlated_packet
#print axioms right_gram
end AdS5CFT4.Protected.GiantHHL.LightPair
