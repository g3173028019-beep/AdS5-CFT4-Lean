import AdS5CFT4.Gauge.ChaosEFActual
import AdS5CFT4.Gauge.ChaosShockFront
/-! # One special frequency, two independent five-dimensional measurements
The genuine Lorentzian vv Einstein row and the independently glued null
shock predict the same imaginary wave number. The theorem is about a
loss of rank and a classical shell; it does not posit a quantum OTOC. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos
open Complex Real AdS4CFT3.Planar.Hor
def shat (L H:ℝ) (ω:ℂ):= -I*ω*(L:ℂ)^2/(H:ℂ)
def qhat (L H:ℝ) (k:ℂ):= I*k*(L:ℂ)^2/(H:ℂ)
theorem shock_star {L H:ℝ} (hl:0<L) (hh:0<H) (k:ℂ) (wave:k=I*screen L H ∨ k= -I*screen L H):
    shat L H (I*kap L H)=2 ∧ (qhat L H k)^2=6:=by
  have l:((L:ℂ))≠0:=ofReal_ne_zero.mpr hl.ne'
  have h:((H:ℂ))≠0:=ofReal_ne_zero.mpr hh.ne'
  have sq:((√(6:ℝ):ℝ):ℂ)^2=6:=by exact_mod_cast Real.sq_sqrt (by norm_num:(0:ℝ)≤6)
  constructor
  · unfold shat kap;push_cast;field_simp [l,h];ring_nf;simp [I_sq] <;>ring
  · rcases wave with rfl|rfl <;>unfold qhat screen <;>push_cast <;>field_simp [l,h] <;>ring_nf <;>simp [sq,I_sq,I_pow_four] <;>ring
/-- The full finite-amplitude metric family, not a master denominator,
has a zero first variation for *every* horizon metric perturbation. -/
theorem original_rank_zero {L H:ℝ} (hl:0<L) (hh:0<H) (k:ℂ) (wave:k=I*screen L H ∨ k= -I*screen L H)
    (A:Sound) (Y:RJ) (p:A.p=4) (b:A.b= -4) (freq:A.s=shat L H (I*kap L H)) (mom:A.q=qhat L H k):
    HasDerivAt (nonlinearEinstein A Y) 0 0:=by
  obtain ⟨s,q⟩:=shock_star hl hh k wave
  have z:correctedRow A.s A.q A.h.v A.x.v (A.t.v+A.u.v+Y.v)=0:=(rank_loss (show A.s≠0 by rw [freq,s];norm_num)).2
    ⟨freq.trans s,by rw [mom,q]⟩ _ _ _
  simpa only [z,mul_zero] using original_horizon_row A Y p b
/-- Pure momentum and pure frequency detunings impose inequivalent
horizon conditions. A=1,X=0,Tr=3/2 distinguishes them. -/
theorem different_rays {q:ℂ} (Q:q^2=6):
   HasDerivAt (fun z:ℂ=>correctedRow 2 (q+z) 1 0 (3/2)) (-2*q) 0 ∧
   HasDerivAt (fun z:ℂ=>correctedRow (2+z) q 1 0 (3/2)) 0 0 ∧ -2*q≠0:=by
  refine ⟨?_,?_,?_⟩
  · simpa using tangent_row Q 0 1 1 0 (3/2)
  · convert tangent_row Q 1 0 1 0 (3/2) using 1 <;>norm_num
  · apply mul_ne_zero (by norm_num);rintro rfl;norm_num at Q
#print axioms original_rank_zero
#print axioms different_rays
end AdS5CFT4.Gauge.Chaos
