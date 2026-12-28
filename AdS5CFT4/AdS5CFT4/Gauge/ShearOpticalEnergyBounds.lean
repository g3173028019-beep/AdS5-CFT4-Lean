import AdS5CFT4.Gauge.ShearOpticalEnergyPotential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
/-! # Actual normalizable/ingoing falloffs imply finite optical energy.
The UV f tensor branch gives squared powers x⁵ and x³, whereas the
upper-half-plane future horizon phase decays exponentially. The true
potential's x⁻² growth is integrable with those physical falloffs. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Stability
open Real Set Filter MeasureTheory
open scoped Topology
theorem envelope_integrable {F:ℝ→ℝ} {δ R K0 K1 b:ℝ}
    (C:ContinuousOn F (Ioi 0)) (p:0<δ) (q:δ≤R) (k:0<b)
    (U:∀x∈Ioo 0 δ,‖F x‖≤K0)
    (H:∀x∈Ioi R,‖F x‖≤K1*Real.exp (-b*x)):
    IntegrableOn F (Ioi 0) volume:=by
  have d:Ioo (0:ℝ) δ⊆Ioi 0:=fun _ h=>h.1
  have I1:IntegrableOn F (Ioo 0 δ) volume:=by
    have c:IntegrableOn (fun _:ℝ=>K0) (Ioo 0 δ):=integrableOn_const measure_Ioo_lt_top.ne
    exact c.mono' ((C.mono d).aestronglyMeasurable measurableSet_Ioo) (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx;exact U x hx)
  have e:Icc δ R⊆Ioi (0:ℝ):=fun _ h=>p.trans_le h.1
  have I2:IntegrableOn F (Icc δ R) volume:=ContinuousOn.integrableOn_compact isCompact_Icc (C.mono e)
  have f:Ioi R⊆Ioi (0:ℝ):=fun _ h=>(p.trans_le q).trans h
  have I3:IntegrableOn F (Ioi R) volume:=by
    have c:IntegrableOn (fun x:ℝ=>K1*Real.exp (-b*x)) (Ioi R):=(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr k) R).const_mul _
    exact c.mono' ((C.mono f).aestronglyMeasurable measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact H x hx)
  have eq:(Ioo (0:ℝ) δ∪Icc δ R)∪Ioi R=Ioi 0:=by
    ext x;constructor
    · rintro ((h|h)|h)
      · exact d h
      · exact e h
      · exact f h
    · intro h
      by_cases H:x<δ
      · exact Or.inl (Or.inl ⟨h,H⟩)
      · by_cases G:x≤R
        · exact Or.inl (Or.inr ⟨le_of_not_gt H,G⟩)
        · exact Or.inr (lt_of_not_ge G)
  rw [←eq];exact (I1.union I2).union I3
theorem energy_integrable {ω:ℂ} (h:0<ω.im) (M:Mode ω):
    IntegrableOn (normField M) (Ioi (0:ℝ)) ∧ IntegrableOn (normMom M) (Ioi (0:ℝ)) ∧
    IntegrableOn (normPot M) (Ioi (0:ℝ)):=by
  obtain ⟨C,δ,c,p,δb,UV⟩:=M.uv
  obtain ⟨K,R,k,Rb,IR⟩:=M.ir
  have e:δ≤R:=by linarith
  have Rpos:0<R:=by linarith
  have b:0<2*ω.im:=by positivity
  have D:=energy_cont M
  have FF:∀x∈Ioo (0:ℝ) δ,‖normField M x‖≤C:=by
    intro x hx
    have x1:x≤1:=by linarith [hx.2]
    have q:x^5≤1:=by simpa using pow_le_pow_left₀ hx.1.le x1 5
    unfold normField
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (UV x hx).1.trans (mul_le_of_le_one_right c.le q)
  have PP:∀x∈Ioo (0:ℝ) δ,‖normMom M x‖≤C:=by
    intro x hx
    have x1:x≤1:=by linarith [hx.2]
    have q:x^3≤1:=by simpa using pow_le_pow_left₀ hx.1.le x1 3
    unfold normMom
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (UV x hx).2.trans (mul_le_of_le_one_right c.le q)
  have VV:∀x∈Ioo (0:ℝ) δ,‖normPot M x‖≤24*C:=by
    intro x hx
    unfold normPot normField
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (potential_nonneg hx.1) (sq_nonneg _))]
    have A:=potential_UV_bound hx.1 (hx.2.le.trans δb)
    have Q:V x*‖M.ψ x‖^2≤(24/x^2)*(C*x^5):=mul_le_mul A (UV x hx).1 (sq_nonneg _) (by positivity)
    have q:x^3≤1:=by simpa using pow_le_pow_left₀ hx.1.le (show x≤1 by linarith [hx.2]) 3
    calc _≤_:=Q
      _=24*C*x^3:=by field_simp [hx.1.ne'] <;>ring
      _≤24*C:=mul_le_of_le_one_right (mul_nonneg (by norm_num) c.le) q
  have Ffar:∀x∈Ioi R,‖normField M x‖≤K*Real.exp (-(2*ω.im)*x):=by
    intro x hx;unfold normField;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa [neg_mul] using (IR x hx).1
  have Pfar:∀x∈Ioi R,‖normMom M x‖≤K*Real.exp (-(2*ω.im)*x):=by
    intro x hx;unfold normMom;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa [neg_mul] using (IR x hx).2
  have Vfar:∀x∈Ioi R,‖normPot M x‖≤(6/(σ R)^2*K)*Real.exp (-(2*ω.im)*x):=by
    intro x hx
    have xx:R<x:=hx
    unfold normPot normField
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (potential_nonneg (Rpos.trans xx)) (sq_nonneg _))]
    have X:=potential_far_bound Rpos xx.le
    exact (mul_le_mul X (IR x hx).1 (sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact ⟨envelope_integrable D.1 p e b FF Ffar,envelope_integrable D.2.1 p e b PP Pfar,
    envelope_integrable D.2.2 p e b VV Vfar⟩
#print axioms energy_integrable
end AdS5CFT4.Gauge.ShearSpectral.Stability

