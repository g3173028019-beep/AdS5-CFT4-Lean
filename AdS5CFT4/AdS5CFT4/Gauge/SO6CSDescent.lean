import AdS5CFT4.Gauge.SO6CSCurrentJet
import AdS5CFT4.Gauge.SO6CSVariation
import AdS5CFT4.Gauge.SO6CSGaugeJet
import AdS5CFT4.Gauge.SO6CSBoundaryJet
/-! Exact non-Abelian gauge variation is a boundary divergence. This is
the local consistent descent, represented as the four-form
3 Tr(Λ F∧F)−Θ[A,DΛ]. It need not coincide pointwise with a covariant
boundary anomaly current or with a different exact-form representative.
The physical charge and Newton normalization are handled separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix
open scoped BigOperators

theorem trace_alt_mul(X:Mat)(f:Perm→Mat):
    (X*alt f).trace=trAlt (fun σ=>X*f σ):=by
  unfold trAlt alt
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul]
theorem trAlt_sum {ι:Type*}[Fintype ι](f:ι→Perm→Mat):
    (∑i:ι,trAlt (f i))=trAlt (fun σ=>∑i:ι,f i σ):=by
  unfold trAlt alt
  rw [Finset.sum_comm]
  simp only [Matrix.trace_sum,Finset.smul_sum]
theorem current_pairing(A B:One)(P:Two):
    (∑i:Ix,(B i*current A P i).trace)=w122 B (F A P) (F A P)/4:=by
  unfold current
  simp only [Matrix.mul_smul,Matrix.trace_smul,trace_alt_mul,smul_eq_mul]
  rw [←Finset.mul_sum,trAlt_sum]
  have E:(fun σ:Perm=>∑i:Ix,B i*(if σ 0=i then
    F A P (σ 1) (σ 2)*F A P (σ 3) (σ 4) else 0))=
    (fun σ=>B (σ 0)*F A P (σ 1) (σ 2)*F A P (σ 3) (σ 4)):=by
    funext σ
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.mul_assoc]
  rw [E]
  unfold w122
  ring

def fluxDerivative(A:One)(P:Two)(Q:Three)(Λ:Mat)(dΛ:One)(a i:Ix):ℂ:=
  (dΛ a*current A P i+Λ*currentJet A P Q a i).trace

theorem true_fluxDerivative {A:ℝ→One}{P:ℝ→Two}{Q:Three}{Λ:ℝ→Mat}{dΛ:One}{t:ℝ}{a:Ix}
    (hA:∀j,Jet (fun s=>A s j) (P t a j) t)
    (hP:∀j k,Jet (fun s=>P s j k) (Q a j k) t)
    (hΛ:Jet Λ (dΛ a) t)(i:Ix):
    HasDerivAt (fun s=>(Λ s*current (A s) (P s) i).trace)
      (fluxDerivative (A t) (P t) Q (Λ t) dΛ a i) t:=
    jet_trace (jet_mul hΛ (current_actualJet hA hP i))

theorem trace_covPair(X Λ I dΛ dI:Mat):
    (dΛ*I+Λ*dI).trace=
      ((dΛ+comm X Λ)*I+Λ*(dI+comm X I)).trace:=by
  have E:(dΛ+comm X Λ)*I+Λ*(dI+comm X I)=dΛ*I+Λ*dI+comm X (Λ*I):=by
    unfold comm;noncomm_ring
  rw [E]
  simp only [comm,Matrix.trace_add,Matrix.trace_sub]
  rw [Matrix.trace_mul_comm X (Λ*I),sub_self,add_zero]

theorem gauge_bulk_divergence(A:One)(P:Two)(Q:Three)(Λ:Mat)(dΛ:One)
    (sym:∀i j k,Q i j k=Q j i k):
    (∑i:Ix,fluxDerivative A P Q Λ dΛ i i)=
      w122 (gaugeDelta A Λ dΛ) (F A P) (F A P)/4:=by
  unfold fluxDerivative
  -- Supply the local connection for each index, then sum the actual
  -- covariant divergence instead of assuming conservation.
  have E:∑i:Ix,(dΛ i*current A P i+Λ*currentJet A P Q i i).trace=
    ∑i:Ix,((gaugeDelta A Λ dΛ i)*current A P i+
      Λ*(currentJet A P Q i i+comm (A i) (current A P i))).trace:=by
    apply Finset.sum_congr rfl
    intro i _
    exact trace_covPair (A i) Λ (current A P i) (dΛ i) (currentJet A P Q i i)
  rw [E]
  simp only [Matrix.trace_add,Finset.sum_add_distrib]
  rw [current_pairing]
  have K:(∑i:Ix,(Λ*(currentJet A P Q i i+comm (A i) (current A P i))).trace)=
      (Λ*(∑i:Ix,(currentJet A P Q i i+comm (A i) (current A P i)))).trace:=by
    rw [Matrix.mul_sum,Matrix.trace_sum]
  rw [K,actual_cov_divergence A P Q sym,mul_zero,Matrix.trace_zero,add_zero]

/-- Actual gauge variation of the local CS density. The result is the
ordinary divergence of 3 Λ F²−Θ in the true chiral matrix source, i.e.
consistent local descent. The bulk gauge variation has vanished, not
the boundary anomaly. -/
theorem actual_gauge_descent {A:ℝ→One}{P:ℝ→Two}{t:ℝ}
    (Λ:Mat)(dΛ:One)(ddΛ:Two)(Q:Three)
    (hA:∀i,Jet (fun s=>A s i) (gaugeDelta (A t) Λ dΛ i) t)
    (hP:∀i j,Jet (fun s=>P s i j) (gaugeDeltaJet (A t) (P t) Λ dΛ ddΛ i j) t)
    (sym:∀i j k,Q i j k=Q j i k):
    HasDerivAt (fun s=>csDensity (A s) (P s))
      (3*(∑i:Ix,fluxDerivative (A t) (P t) Q Λ dΛ i i)
        -dTheta (A t) (gaugeDelta (A t) Λ dΛ) (P t)
          (gaugeDeltaJet (A t) (P t) Λ dΛ ddΛ) Q) t:=by
  rw [gauge_bulk_divergence (A t) (P t) Q Λ dΛ sym]
  exact true_CS_variation hA hP Q sym
#print axioms current_pairing
#print axioms gauge_bulk_divergence
#print axioms actual_gauge_descent
end AdS5CFT4.Gauge.SO6CS
