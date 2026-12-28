import AdS5CFT4.Protected.MonicSPOCoordinates
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Actual finite-rank multiparticle SPO basis and its measured
Gram matrix. The basis is the monomial basis transported through
the genuine triangular invariant-ring isomorphism. It is complete
but is deliberately **not** assumed orthogonal. Every nonzero
finite packet has strictly positive original complex-matrix
Gaussian self-pairing. The physical degree is the weighted charge. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset Module
open AdS5CFT4.Protected.TraceSplit (P)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open scoped Classical ComplexConjugate

abbrev ParticleLabel(r:ℕ):=Fin r→₀ℕ
def actualSPOBasis(r:ℕ):Basis (ParticleLabel r) ℂ (centeredInv (r+1)):=
 (MvPolynomial.basisMonomials (Fin r) ℂ).map (actualSPORingEquiv r).toLinearEquiv

def multiSPO(r:ℕ)(m:ParticleLabel r):P (r+1):=(actualSPOBasis r m).val

theorem literal_multiSPO(r:ℕ)(m:ParticleLabel r):
 multiSPO r m=∏i:Fin r,(projectedSingle (r+1) (i.val+2))^(m i):=by
 unfold multiSPO actualSPOBasis
 rw [Basis.map_apply,MvPolynomial.coe_basisMonomials]
 change (spoEval r (monomial m 1)).val=_
 rw [spoEval,aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun i=>pow_zero _)]
 simp [actualParticle]

def particleCharge(r:ℕ)(m:ParticleLabel r):ℕ:=∑i:Fin r,(i.val+2)*m i

theorem actual_multiparticle_charge(r:ℕ)(m:ParticleLabel r):
 (multiSPO r m).IsHomogeneous (particleCharge r m):=by
 rw [literal_multiSPO]
 unfold particleCharge
 exact IsHomogeneous.prod univ _ _ (fun i _=>(projected_homogeneous (r+1) (i.val+2)).pow (m i))

def multiPacket(r:ℕ)(c:ParticleLabel r→₀ℂ):P (r+1):=
 ((actualSPOBasis r).repr.symm c).val

theorem actual_packet_sum(r:ℕ)(c:ParticleLabel r→₀ℂ):
 multiPacket r c=∑m∈c.support,C (c m)*multiSPO r m:=by
 unfold multiPacket
 rw [Basis.repr_symm_apply,Finsupp.linearCombination_apply,Finsupp.sum]
 change (centeredInv (r+1)).val (∑m∈c.support,c m • actualSPOBasis r m)=_
 rw [map_sum]
 apply sum_congr rfl;intro m hm
 rw [map_smul]
 change c m • (actualSPOBasis r m).val=C (c m)*(actualSPOBasis r m).val
 rw [smul_eq_C_mul]

theorem multi_packet_injective(r:ℕ):Function.Injective (multiPacket r):=by
 intro c d H
 apply (actualSPOBasis r).repr.symm.injective
 exact Subtype.ext H

lemma multi_packet_zero(r:ℕ):multiPacket r 0=0:=by simp [multiPacket]

theorem actual_packet_complete(r:ℕ)(F:P (r+1))(hF:F∈centeredInv (r+1)):
 ∃!c:ParticleLabel r→₀ℂ,multiPacket r c=F:=by
 let inv: centeredInv (r+1):=⟨F,hF⟩
 refine ⟨(actualSPOBasis r).repr inv,?_,?_⟩
 · simp [multiPacket,inv]
 · intro c hc
   apply multi_packet_injective r
   rw [hc]
   simp [multiPacket,inv]

def multiparticleGram(r:ℕ)(m n:ParticleLabel r):ℂ:=Gaussian.inner (multiSPO r m) (multiSPO r n)
def packetGram(r:ℕ)(c:ParticleLabel r→₀ℂ):ℂ:=
 ∑m∈c.support,∑n∈c.support,conj (c m)*c n*multiparticleGram r m n

theorem actual_packet_gram(r:ℕ)(c:ParticleLabel r→₀ℂ):
 packetGram r c=Gaussian.inner (multiPacket r c) (multiPacket r c):=by
 unfold packetGram multiparticleGram
 rw [actual_packet_sum]
 simp_rw [inner_sum_left,inner_sum_right,inner_scalarL,inner_scalarR]
 apply sum_congr rfl;intro m hm
 apply sum_congr rfl;intro n hn
 ring

theorem actual_multiparticle_Gram_positive(r:ℕ)(c:ParticleLabel r→₀ℂ)(hc:c≠0):
 0<(packetGram r c).re:=by
 rw [actual_packet_gram]
 apply Gaussian.self_pos
 intro H
 apply hc
 apply multi_packet_injective r
 rw [H,multi_packet_zero]

#print axioms literal_multiSPO
#print axioms actual_multiparticle_charge
#print axioms actual_packet_complete
#print axioms actual_multiparticle_Gram_positive
end AdS5CFT4.Protected.SingleParticle
