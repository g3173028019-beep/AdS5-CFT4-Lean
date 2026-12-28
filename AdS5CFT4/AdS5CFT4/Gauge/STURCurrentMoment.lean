import AdS5CFT4.Gauge.RCurrentOPEBessel
/-! The leading dimension-two scalar contribution in the transverse
R-current thermal OPE requires the x³, not x⁵, Bessel moment. Its value
is derived directly from the true unit UV Schwinger profile. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrent
open Real Filter Set MeasureTheory AdS4CFT3.DistantDiskFLM.DiracBessel
open AdS5CFT4.Gauge.RCurrentOPE
open scoped Topology

def raw (x : ℝ) : ℝ := -(P x)^2-P x*Q x
def prim (x : ℝ) : ℝ := if x≤0 then -1 else raw x
def weight (x : ℝ) : ℝ := x^3*((bessel 0 x)^2+(bessel 1 x)^2)

theorem actual_jet {x : ℝ}(hx:0<x) : HasDerivAt raw (weight x) x := by
  obtain ⟨p,q⟩:=pq_jet hx
  apply (((p.pow 2).neg).sub (p.mul q)).congr_deriv
  unfold P Q weight
  norm_num
  field_simp [hx.ne'] <;> ring

theorem prim_jet {x:ℝ}(hx:0<x) : HasDerivAt prim (weight x) x :=by
  apply (actual_jet hx).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with t ht
  simp [prim,not_le.mpr ht]

theorem UV : ContinuousWithinAt prim (Ici 0) 0 :=by
  have E : Tendsto raw (𝓝[>] 0) (𝓝 (-1)) :=by
    unfold raw
    simpa using ((UV_P.pow 2).neg.sub (UV_P.mul UV_Q))
  have S:Ici (0:ℝ)=insert 0 (Ioi 0):=by
    ext x;simp only [mem_Ici,mem_insert_iff,mem_Ioi];constructor
    · intro h;rcases h.eq_or_lt with h|h;exact Or.inl h.symm;exact Or.inr h
    · rintro (h|h) <;>linarith
  rw [S,continuousWithinAt_insert_self]
  change Tendsto prim (𝓝[>] 0) (𝓝 (prim 0))
  rw [show prim 0=(-1:ℝ) by norm_num [prim]]
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  simp [prim,not_le.mpr ht]

theorem IR : Tendsto prim atTop (𝓝 0) :=by
  have p : Tendsto P atTop (𝓝 0):=by simpa using IR_P 0
  have q : Tendsto Q atTop (𝓝 0):=by simpa using IR_Q 0
  have E : Tendsto raw atTop (𝓝 0):=by
    unfold raw;simpa using ((p.pow 2).neg.sub (p.mul q))
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [prim,not_le.mpr ht]

theorem true_moment : IntegrableOn weight (Ioi (0:ℝ)) ∧
    (∫x in Ioi (0:ℝ),weight x)=1 :=by
  have pos:∀x∈Ioi (0:ℝ),0≤weight x:=by
    intro x hx; unfold weight; exact mul_nonneg (pow_nonneg hx.le _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have H:=integrableOn_Ioi_deriv_of_nonneg UV (fun _ hx=>prim_jet hx) pos IR
  refine ⟨H,?_⟩
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto UV (fun _ hx=>prim_jet hx) H IR
  norm_num [prim] at E
  exact E
#print axioms actual_jet
#print axioms true_moment
end AdS5CFT4.Gauge.STURCurrent
