import AdS5CFT4.Moduli.D3GlobalProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Euclidean Einstein–Hilbert and outward Gibbons–Hawking terms at
finite cutoff. Both volume forms come from actual diagonal Gram
determinants; K is the metric trace of the outward normal Lie derivative.
Neither a thermodynamic energy nor an entropy formula is used. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global
open Matrix MeasureTheory Filter Set
open scoped BigOperators Interval Topology

def eGram (L m u : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  diagonal ![F L m u,(F L m u)⁻¹,u^2,u^2,u^2]
def edgeCoeff (L m u : ℝ) : Fin 4→ℝ := ![F L m u,u^2,u^2,u^2]
def edgeGram (L m u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := diagonal (edgeCoeff L m u)
def traceK (L m u : ℝ) := Real.sqrt (F L m u)/2 * ∑i : Fin 4,
  deriv (fun v ↦ edgeCoeff L m v i) u / edgeCoeff L m u i

theorem determinants {L m u : ℝ} (hu : 0<u) (hf : 0<F L m u) :
    Real.sqrt (eGram L m u).det=u^3 ∧
    Real.sqrt (edgeGram L m u).det=Real.sqrt (F L m u)*u^3 := by
  have e : (eGram L m u).det=(u^3)^2 := by
    simp [eGram,det_diagonal,Fin.prod_univ_succ,hf.ne']; ring
  have b : (edgeGram L m u).det=F L m u*(u^3)^2 := by
    simp [edgeGram,edgeCoeff,det_diagonal,Fin.prod_univ_succ] <;> ring <;> simp
  rw [e,b,Real.sqrt_mul hf.le,Real.sqrt_sq (by positivity)]
  exact ⟨rfl,rfl⟩

theorem extrinsic_integrand {L m u : ℝ} (hu : 0<u) (hf : 0<F L m u) :
    Real.sqrt (edgeGram L m u).det*traceK L m u
       = u^3*FD L m u/2+3*u^2*F L m u := by
  have du : deriv (fun v : ℝ ↦ v^2) u =2*u := by
    simpa using ((hasDerivAt_id u).pow 2).deriv
  rw [(determinants hu hf).2]
  simp [traceK,Fin.sum_univ_succ,edgeCoeff,(dF L m hu).deriv,du]
  have hs := Real.sq_sqrt hf.le
  field_simp [hu.ne',hf.ne']
  ring_nf
  rw [hs]
  ring

def EUaction (L G β m lo c : ℝ) (scalar : ℝ→ℝ) :=
  -(β*(2*Real.pi^2))/(16*Real.pi*G) *
    (∫ u in lo..c, (scalar u+12/L^2)*Real.sqrt (eGram L m u).det) -
  (β*(2*Real.pi^2))/(8*Real.pi*G)*Real.sqrt (edgeGram L m c).det*traceK L m c

theorem finite_EU_action {L G β m lo c : ℝ} (hL : 0<L) (hG : 0<G)
    (hlo : 0≤lo) (hc : lo<c) (hf : ∀u>lo,0<F L m u) (sc : ℝ→ℝ)
    (hsc : ∀u>lo,sc u= -20/L^2) :
    EUaction L G β m lo c sc=β*(2*Real.pi^2)/(8*Real.pi*G)*
      ((c^4-lo^4)/L^2-(c^3*FD L m c/2+3*c^2*F L m c)) := by
  have hi : (∫u in lo..c, (sc u+12/L^2)*Real.sqrt (eGram L m u).det) =
      (-8/L^2)*((c^4-lo^4)/4) := by
    calc
      _ = ∫u in lo..c, (-8/L^2)*u^3 := by
        apply intervalIntegral.integral_congr_Ioo_of_le hc.le
        intro u h
        dsimp only
        rw [hsc _ h.1,(determinants (hlo.trans_lt h.1) (hf _ h.1)).1]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_pow]; norm_num
  unfold EUaction
  rw [hi]
  have hk := extrinsic_integrand (hlo.trans_lt hc) (hf _ hc)
  rw [show β*(2*Real.pi^2)/(8*Real.pi*G)*Real.sqrt (edgeGram L m c).det*traceK L m c=
        β*(2*Real.pi^2)/(8*Real.pi*G)*(c^3*FD L m c/2+3*c^2*F L m c) by
          rw [mul_assoc,hk] ]
  field_simp
  <;> ring

theorem outside_pos {L H u : ℝ} (hL : 0<L) (hH : 0<H) (hu : H<u) : 0<F L (mass L H) u := by
  have hp := hH.trans hu
  have e : F L (mass L H) u=(u-H)*(u+H)*(1+(u^2+H^2)/L^2)/u^2 := by
    unfold F mass; field_simp; ring
  rw [e]
  have := sub_pos.mpr hu; positivity

theorem thermal_pos (L : ℝ) {u : ℝ} (h : 0<u) : 0<F L 0 u := by
  simp only [F,zero_div,sub_zero]; positivity

#print axioms extrinsic_integrand
#print axioms finite_EU_action
end AdS5CFT4.Moduli.Global
