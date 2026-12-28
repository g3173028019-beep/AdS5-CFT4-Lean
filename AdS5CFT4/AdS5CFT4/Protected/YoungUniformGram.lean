import AdS5CFT4.Protected.YoungContentEnvelope
import AdS5CFT4.Protected.SingleParticleRiesz
/-! Operator-form bounds on the original measured Gaussian Gram
over the full fixed-charge N² matrix trace subspace. The
comparison norm is explicitly the Euclidean norm of the true
Young coordinates. It is not silently identified with a Hall
or planar trace metric or an SU(N) Schur basis. -/
noncomputable section
namespace AdS5CFT4.Protected.YoungUniform
open Finset Complex MvPolynomial
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels)
open AdS5CFT4.Protected AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Moduli.LLM.Edge (field)
open AdS5CFT4.Moduli.LLM.Radial (all_young_gram)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate

def packet(N J:ℕ)(c:Labels N J→ℂ):AdS5CFT4.Protected.TraceSplit.P N:=
 ∑m:Labels N J,C (c m)*field m.val

theorem actual_packet_gram(N J:ℕ)(c:Labels N J→ℂ):
 (Gaussian.inner (packet N J c) (packet N J c)).re=
 ∑m:Labels N J,normSq (c m)*realWeight m.val:=by
 have G:Gaussian.inner (packet N J c) (packet N J c)=
   ∑m:Labels N J,(normSq (c m):ℂ)*AdS5CFT4.Moduli.LLM.Radial.contentNorm m.val:=by
   unfold packet
   simp_rw [inner_sum_left,inner_sum_right,inner_scalarL,inner_scalarR,all_young_gram]
   apply sum_congr rfl
   intro m _
   rw [sum_eq_single m]
   · simp only [if_true,←mul_assoc,←normSq_eq_conj_mul_self]
   · intro n _ H
     have A:m.val≠n.val:=fun e=>H (Subtype.ext e.symm)
     simp [A]
   · simp
 rw [G,Complex.re_sum]
 simp_rw [actual_real_weight,←Complex.ofReal_mul,Complex.ofReal_re]

def referenceNorm(N J:ℕ)(c:Labels N J→ℂ):ℝ:=∑m:Labels N J,normSq (c m)
def normalizedGram(N J:ℕ)(c:Labels N J→ℂ):ℝ:=
 (Gaussian.inner (packet N J c) (packet N J c)).re/(N:ℝ)^J

theorem actual_gram_bounds{N J:ℕ}(hN:0<N)(h:J≤N)(c:Labels N J→ℂ):
 normalizedLower N J*referenceNorm N J c≤normalizedGram N J c∧
 normalizedGram N J c≤normalizedUpper N J*referenceNorm N J c:=by
 unfold normalizedGram referenceNorm
 rw [actual_packet_gram,Finset.sum_div,mul_sum,mul_sum]
 constructor
 · apply sum_le_sum;intro m _
   rw [mul_comm (normalizedLower N J),mul_div_assoc]
   exact mul_le_mul_of_nonneg_left (normalized_weights hN h m.val m.property).1 (normSq_nonneg _)
 · apply sum_le_sum;intro m _
   rw [mul_comm (normalizedUpper N J),mul_div_assoc]
   exact mul_le_mul_of_nonneg_left (normalized_weights hN h m.val m.property).2 (normSq_nonneg _)

theorem entire_operator_sector{N J:ℕ}(hN:0<N)(h:J≤N)(F:Hom N J):
 let c:=fun m=>(exactBasis N J).repr F m
 normalizedLower N J*referenceNorm N J c≤(Gaussian.inner F.val F.val).re/(N:ℝ)^J∧
 (Gaussian.inner F.val F.val).re/(N:ℝ)^J≤normalizedUpper N J*referenceNorm N J c:=by
 dsimp
 rw [exact_decomposition N J F]
 exact actual_gram_bounds hN h _

#print axioms actual_packet_gram
#print axioms entire_operator_sector
end AdS5CFT4.Protected.YoungUniform
